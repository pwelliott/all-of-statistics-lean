/-
Copyright (c) 2026 All of Statistics Formalization Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: All of Statistics Formalization Contributors
-/
module

public import AllOfStatistics.Ch06_Models
public import Mathlib.Probability.StrongLaw
public import TauCeti.Probability.Cdf.KolmogorovDist
public import TauCeti.Probability.Process.EmpiricalMeasure

import AllOfStatistics.Ch04_Inequalities
import TauCeti.Probability.Cdf.Polya

/-!
# Chapter 7: Estimating the CDF and Statistical Functionals

Formalization of the empirical cumulative distribution function (ECDF), its pointwise
properties, uniform convergence (Glivenko–Cantelli), finite-sample exponential concentration
(Dvoretzky–Kiefer–Wolfowitz), and plug-in estimators of statistical functionals from Chapter 7
of Larry Wasserman's *All of Statistics*.

## Main definitions

* `AllOfStatistics.Ch07.empiricalCDF`: empirical CDF of the first `n + 1` observations of a
  process `X : ℕ → Ω → ℝ`, defined as `ProbabilityTheory.cdf` of
  `TauCeti.Probability.empiricalMeasure`.
* `AllOfStatistics.Ch07.finiteEmpiricalCDF`: empirical CDF of a nonempty finite sample
  `x : κ → ℝ`, defined via `TauCeti.Probability.empiricalMeasureOfFintype`.
* `AllOfStatistics.Ch07.quantileGrid`: finite quantile grid `(0, K)` controlling the
  Kolmogorov distance to an arbitrary probability measure `ν` (possibly with atoms).
* `AllOfStatistics.Ch07.plugInFunctional` and `AllOfStatistics.Ch07.linearFunctional`:
  plug-in estimator `T(F̂)` and linear statistical functional `∫ r dν` (§7.7–7.9).

## Main results

* `AllOfStatistics.Ch07.finiteEmpiricalCDF_apply` and `AllOfStatistics.Ch07.empiricalCDF_apply`:
  explicit indicator-sum formulas for the empirical CDF.
* `AllOfStatistics.Ch07.measurable_kolmogorovDist_empirical`: measurability of the Kolmogorov
  distance between the empirical measure and any target measure `ν`.
* `AllOfStatistics.Ch07.integral_empiricalCDF_eq_cdf`,
  `AllOfStatistics.Ch07.variance_empiricalCDF`, `AllOfStatistics.Ch07.mse_empiricalCDF`,
  `AllOfStatistics.Ch07.empiricalCDF_weakly_consistent`,
  `AllOfStatistics.Ch07.empiricalCDF_tendsto_ae`, and
  `AllOfStatistics.Ch07.empiricalCDF_pointwise_properties`: Wasserman Theorem 7.3 (unbiasedness,
  exact variance `F(t)(1 - F(t)) / (n + 1)`, exact MSE, weak and strong consistency).
* `AllOfStatistics.Ch07.glivenko_cantelli` and
  `AllOfStatistics.Ch07.glivenko_cantelli_tendstoInMeasure`: Wasserman Theorem 7.4
  (Glivenko–Cantelli uniform convergence a.e. and in probability for arbitrary laws on `ℝ`).
* `AllOfStatistics.Ch07.dkw_inequality_finite` and `AllOfStatistics.Ch07.dkw_inequality`:
  quantitative Hoeffding-grid Dvoretzky–Kiefer–Wolfowitz concentration bound
  `ℙ(d_K(F̂, ν) > ε) ≤ (8 / ε) * exp(-m ε² / 2)` for arbitrary laws `ν` (Wasserman §7.5).
* `AllOfStatistics.Ch07.plugIn_linearFunctional_eq`,
  `AllOfStatistics.Ch07.plugIn_linearFunctional_unbiased`, and
  `AllOfStatistics.Ch07.plugIn_linearFunctional_variance`: linearity, unbiasedness, and
  variance `|κ|⁻¹ Var_ν(r)` of plug-in estimators for linear functionals (§7.7–7.9).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace AllOfStatistics.Ch07

/-- The **empirical cumulative distribution function (ECDF)** of the first `n + 1` observations
of `X : ℕ → Ω → ℝ` at sample point `ω : Ω` (Wasserman, Definition 7.1):
`F̂ₙ(t) = (n + 1)⁻¹ ∑_{i=0}^{n} 1_{Xᵢ(ω) ≤ t}`. -/
noncomputable def empiricalCDF {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    StieltjesFunction ℝ :=
  ProbabilityTheory.cdf (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure ℝ)

/-- The **finite-sample empirical CDF** of a nonempty finite sample `x : κ → ℝ`:
`F̂(t) = |κ|⁻¹ ∑_{i : κ} 1_{xᵢ ≤ t}`. -/
noncomputable def finiteEmpiricalCDF {κ : Type*} [Fintype κ] [Nonempty κ] (x : κ → ℝ) :
    StieltjesFunction ℝ :=
  ProbabilityTheory.cdf (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ)

/-- Evaluation formula for the finite-sample empirical CDF:
`finiteEmpiricalCDF x t = |κ|⁻¹ * ∑ i, 1_{Iic t}(x i)`. -/
theorem finiteEmpiricalCDF_apply {κ : Type*} [Fintype κ] [Nonempty κ] (x : κ → ℝ) (t : ℝ) :
    finiteEmpiricalCDF x t =
      ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i, (Set.Iic t).indicator (1 : ℝ → ℝ) (x i) := by
  rw [finiteEmpiricalCDF, ProbabilityTheory.cdf_eq_real, measureReal_def,
    TauCeti.Probability.empiricalMeasureOfFintype_apply measurableSet_Iic,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_sum]
  · congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hxi : x i ∈ Set.Iic t <;> simp [hxi]
  · intro i _
    by_cases hxi : x i ∈ Set.Iic t <;> simp [hxi]

/-- Evaluation formula for the sequential empirical CDF:
`empiricalCDF X n ω t = (n + 1)⁻¹ * ∑ i ∈ Finset.range (n + 1), 1_{Iic t}(X i ω)`. -/
theorem empiricalCDF_apply {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) (t : ℝ) :
    empiricalCDF X n ω t =
      ((n + 1 : ℕ) : ℝ)⁻¹ *
        ∑ i ∈ Finset.range (n + 1), (Set.Iic t).indicator (1 : ℝ → ℝ) (X i ω) := by
  rw [empiricalCDF, ProbabilityTheory.cdf_eq_real, measureReal_def,
    TauCeti.Probability.empiricalMeasure_apply_toReal measurableSet_Iic]

/-- `empiricalCDF X n ω` is the finite-sample empirical CDF of the prefix
`fun i : Fin (n + 1) ↦ X i ω`. -/
theorem empiricalCDF_eq_finiteEmpiricalCDF {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    empiricalCDF X n ω = finiteEmpiricalCDF (fun i : Fin (n + 1) ↦ X i ω) := by
  refine StieltjesFunction.ext fun t ↦ ?_
  rw [empiricalCDF_apply, finiteEmpiricalCDF_apply, Fintype.card_fin,
    Fin.sum_univ_eq_sum_range fun i ↦ (Set.Iic t).indicator (1 : ℝ → ℝ) (X i ω)]

/-- Each pointwise evaluation `ω ↦ empiricalCDF X n ω t` is measurable when `X 0, …, X n` are
measurable. -/
theorem measurable_empiricalCDF_apply {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    {n : ℕ} (hX : ∀ i ∈ Finset.range (n + 1), Measurable (X i)) (t : ℝ) :
    Measurable fun ω ↦ empiricalCDF X n ω t := by
  simp_rw [empiricalCDF_apply]
  have hind : Measurable ((Set.Iic t).indicator (1 : ℝ → ℝ)) :=
    measurable_one.indicator measurableSet_Iic
  exact (Finset.measurable_sum _ fun i hi ↦ hind.comp (hX i hi)).const_mul _

/-- Measurability of the Kolmogorov distance `sup_t |F̂ₙ(t) - F_ν(t)|` between the empirical
measure of `X 0, …, X n` and an arbitrary reference measure `ν : Measure ℝ`. -/
theorem measurable_kolmogorovDist_empirical {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (n : ℕ) (ν : Measure ℝ) :
    Measurable fun ω ↦
      ProbabilityTheory.kolmogorovDist
        (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure ℝ) ν :=
  ProbabilityTheory.measurable_kolmogorovDist
    (fun q ↦ measurable_empiricalCDF_apply (fun i _ ↦ hX i) (q : ℝ))
    (fun _ ↦ measurable_const)

private lemma integrable_indicator_Iic {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : AEMeasurable X μ) (t : ℝ) :
    Integrable (fun ω ↦ (Set.Iic t).indicator (1 : ℝ → ℝ) (X ω)) μ := by
  have hind : Measurable ((Set.Iic t).indicator (1 : ℝ → ℝ)) :=
    measurable_one.indicator measurableSet_Iic
  refine Integrable.of_bound (hind.comp_aemeasurable hX).aestronglyMeasurable 1 ?_
  refine Eventually.of_forall fun ω ↦ ?_
  by_cases h : X ω ∈ Set.Iic t <;> simp [h]

private lemma integral_indicator_Iic_eq_cdf {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : AEMeasurable X μ) (t : ℝ) :
    ∫ ω, (Set.Iic t).indicator (1 : ℝ → ℝ) (X ω) ∂μ = ProbabilityTheory.cdf (μ.map X) t := by
  have hind : Measurable ((Set.Iic t).indicator (1 : ℝ → ℝ)) :=
    measurable_one.indicator measurableSet_Iic
  rw [← integral_map hX hind.aestronglyMeasurable, integral_indicator_one measurableSet_Iic,
    ← ProbabilityTheory.cdf_eq_real]

/-- **Pointwise unbiasedness of the empirical CDF** (Wasserman, Theorem 7.3):
If `X : ℕ → Ω → ℝ` are identically distributed under a probability measure `μ`, then for every
`n : ℕ` and `t : ℝ`, `𝔼[F̂ₙ(t)] = F(t)`. -/
theorem integral_empiricalCDF_eq_cdf {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (n : ℕ) (t : ℝ) :
    ∫ ω, empiricalCDF X n ω t ∂μ = ProbabilityTheory.cdf (μ.map (X 0)) t := by
  simp_rw [empiricalCDF_apply]
  have hind : Measurable ((Set.Iic t).indicator (1 : ℝ → ℝ)) :=
    measurable_one.indicator measurableSet_Iic
  rw [integral_const_mul,
    integral_finsetSum _ fun i _ ↦ integrable_indicator_Iic (hident i).aemeasurable_fst t]
  have hid (i : ℕ) :
      ∫ ω, (Set.Iic t).indicator (1 : ℝ → ℝ) (X i ω) ∂μ =
        ProbabilityTheory.cdf (μ.map (X 0)) t := by
    have heq :
        ∫ ω, (Set.Iic t).indicator (1 : ℝ → ℝ) (X i ω) ∂μ =
          ∫ ω, (Set.Iic t).indicator (1 : ℝ → ℝ) (X 0 ω) ∂μ :=
      ((hident i).comp hind).integral_eq
    rw [heq, integral_indicator_Iic_eq_cdf (hident 0).aemeasurable_snd t]
  simp_rw [hid, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hpos : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  rw [← mul_assoc, inv_mul_cancel₀ hpos, one_mul]

/-- **Pointwise strong consistency of the empirical CDF** (Wasserman, Theorem 7.3 / SLLN):
For pairwise independent, identically distributed real random variables `X : ℕ → Ω → ℝ` under a
probability measure `μ`, `F̂ₙ(t) → F(t)` almost surely as `n → ∞` for each `t : ℝ`. -/
theorem empiricalCDF_tendsto_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) (t : ℝ) :
    ∀ᵐ ω ∂μ,
      Filter.Tendsto (fun n ↦ empiricalCDF X n ω t) Filter.atTop
        (𝓝 (ProbabilityTheory.cdf (μ.map (X 0)) t)) := by
  let g : ℝ → ℝ := (Set.Iic t).indicator (1 : ℝ → ℝ)
  have hg : Measurable g := measurable_one.indicator measurableSet_Iic
  let Y : ℕ → Ω → ℝ := fun k ω ↦ g (X k ω)
  have hint0 : Integrable (Y 0) μ :=
    integrable_indicator_Iic (hident 0).aemeasurable_snd t
  have hindepY : Pairwise fun i j ↦ IndepFun (Y i) (Y j) μ :=
    fun i j hij ↦ (hindep hij).comp hg hg
  have hidentY : ∀ i, IdentDistrib (Y i) (Y 0) μ μ :=
    fun i ↦ (hident i).comp hg
  have hslln := ProbabilityTheory.strong_law_ae_real Y hint0 hindepY hidentY
  have hmean : μ[Y 0] = ProbabilityTheory.cdf (μ.map (X 0)) t :=
    integral_indicator_Iic_eq_cdf (hident 0).aemeasurable_snd t
  filter_upwards [hslln] with ω hω
  rw [hmean] at hω
  have hshift := hω.comp (Filter.tendsto_add_atTop_nat 1)
  refine hshift.congr fun n ↦ ?_
  simp only [Function.comp_apply, empiricalCDF_apply, div_eq_inv_mul, Y, g]

section PointwiseProperties

open Function
open scoped ENNReal ProbabilityTheory

private lemma memLp_indicator_Iic {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : AEMeasurable X μ) (t : ℝ)
    (p : ℝ≥0∞) :
    MemLp (fun ω ↦ (Set.Iic t).indicator (1 : ℝ → ℝ) (X ω)) p μ := by
  have hind : Measurable ((Set.Iic t).indicator (1 : ℝ → ℝ)) :=
    measurable_one.indicator measurableSet_Iic
  refine MemLp.of_bound (hind.comp_aemeasurable hX).aestronglyMeasurable 1 ?_
  refine Eventually.of_forall fun ω ↦ ?_
  by_cases h : X ω ∈ Set.Iic t <;> simp [h]

private lemma memLp_indicator_Iio {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : AEMeasurable X μ) (t : ℝ)
    (p : ℝ≥0∞) :
    MemLp (fun ω ↦ (Set.Iio t).indicator (1 : ℝ → ℝ) (X ω)) p μ := by
  have hind : Measurable ((Set.Iio t).indicator (1 : ℝ → ℝ)) :=
    measurable_one.indicator measurableSet_Iio
  refine MemLp.of_bound (hind.comp_aemeasurable hX).aestronglyMeasurable 1 ?_
  refine Eventually.of_forall fun ω ↦ ?_
  by_cases h : X ω ∈ Set.Iio t <;> simp [h]

private lemma variance_indicator_Iic {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : AEMeasurable X μ) (t : ℝ) :
    Var[fun ω ↦ (Set.Iic t).indicator (1 : ℝ → ℝ) (X ω); μ] =
      ProbabilityTheory.cdf (μ.map X) t * (1 - ProbabilityTheory.cdf (μ.map X) t) := by
  let Y : Ω → ℝ := fun ω ↦ (Set.Iic t).indicator (1 : ℝ → ℝ) (X ω)
  have hY2 : MemLp Y 2 μ := memLp_indicator_Iic hX t 2
  have hsq : (Y ^ 2 : Ω → ℝ) = Y := by
    ext ω
    by_cases h : X ω ∈ Set.Iic t <;> simp [Y, h]
  rw [ProbabilityTheory.variance_eq_sub hY2, hsq]
  change μ[Y] - (μ[Y]) ^ 2 =
    ProbabilityTheory.cdf (μ.map X) t * (1 - ProbabilityTheory.cdf (μ.map X) t)
  rw [show μ[Y] = ProbabilityTheory.cdf (μ.map X) t from integral_indicator_Iic_eq_cdf hX t]
  ring

private lemma memLp_finiteEmpiricalCDF {κ Ω : Type*} [Fintype κ] [Nonempty κ]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : κ → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) μ) (t : ℝ) (p : ℝ≥0∞) :
    MemLp (fun ω ↦ finiteEmpiricalCDF (fun i ↦ X i ω) t) p μ := by
  simp_rw [finiteEmpiricalCDF_apply]
  exact (memLp_finsetSum _ fun i _ ↦ memLp_indicator_Iic (hX i) t p).const_mul _

/-- **Pointwise unbiasedness of the finite-sample empirical CDF** (Wasserman, Theorem 7.3):
if `X : κ → Ω → ℝ` are identically distributed under a probability measure `μ`, then for every
`t : ℝ`, `𝔼[finiteEmpiricalCDF (X · ω) t] = F(t)`. -/
theorem integral_finiteEmpiricalCDF_eq_cdf {κ Ω : Type*} [Fintype κ] [Nonempty κ]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : κ → Ω → ℝ} {i₀ : κ} (hident : ∀ i, IdentDistrib (X i) (X i₀) μ μ) (t : ℝ) :
    ∫ ω, finiteEmpiricalCDF (fun i ↦ X i ω) t ∂μ =
      ProbabilityTheory.cdf (μ.map (X i₀)) t := by
  simp_rw [finiteEmpiricalCDF_apply]
  have hind : Measurable ((Set.Iic t).indicator (1 : ℝ → ℝ)) :=
    measurable_one.indicator measurableSet_Iic
  rw [integral_const_mul,
    integral_finsetSum _ fun i _ ↦ integrable_indicator_Iic (hident i).aemeasurable_fst t]
  have hid (i : κ) :
      ∫ ω, (Set.Iic t).indicator (1 : ℝ → ℝ) (X i ω) ∂μ =
        ProbabilityTheory.cdf (μ.map (X i₀)) t := by
    have heq :
        ∫ ω, (Set.Iic t).indicator (1 : ℝ → ℝ) (X i ω) ∂μ =
          ∫ ω, (Set.Iic t).indicator (1 : ℝ → ℝ) (X i₀ ω) ∂μ :=
      ((hident i).comp hind).integral_eq
    rw [heq, integral_indicator_Iic_eq_cdf (hident i₀).aemeasurable_snd t]
  simp_rw [hid, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hpos : ((Fintype.card κ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← mul_assoc, inv_mul_cancel₀ hpos, one_mul]

/-- **Pointwise variance of the finite-sample empirical CDF** (Wasserman, Theorem 7.3):
for pairwise independent, identically distributed real observations `X : κ → Ω → ℝ`,
`Var(F̂(t)) = F(t)(1 - F(t)) / |κ|`. -/
theorem variance_finiteEmpiricalCDF {κ Ω : Type*} [Fintype κ] [Nonempty κ]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : κ → Ω → ℝ} {i₀ : κ}
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (hident : ∀ i, IdentDistrib (X i) (X i₀) μ μ) (t : ℝ) :
    Var[fun ω ↦ finiteEmpiricalCDF (fun i ↦ X i ω) t; μ] =
      ProbabilityTheory.cdf (μ.map (X i₀)) t *
        (1 - ProbabilityTheory.cdf (μ.map (X i₀)) t) / (Fintype.card κ : ℝ) := by
  let g : ℝ → ℝ := (Set.Iic t).indicator (1 : ℝ → ℝ)
  have hg : Measurable g := measurable_one.indicator measurableSet_Iic
  let Y : κ → Ω → ℝ := fun i ω ↦ g (X i ω)
  have hY_mem (i : κ) : MemLp (Y i) 2 μ := memLp_indicator_Iic (hident i).aemeasurable_fst t 2
  have hindepY : (↑(Finset.univ : Finset κ) : Set κ).Pairwise fun i j ↦ Y i ⟂ᵢ[μ] Y j :=
    fun i _ j _ hij ↦ (hindep hij).comp hg hg
  have hvar_sum : Var[∑ i : κ, Y i; μ] = ∑ i : κ, Var[Y i; μ] :=
    IndepFun.variance_sum (fun i _ ↦ hY_mem i) hindepY
  have hvar_eq (i : κ) :
      Var[Y i; μ] =
        ProbabilityTheory.cdf (μ.map (X i₀)) t *
          (1 - ProbabilityTheory.cdf (μ.map (X i₀)) t) := by
    rw [variance_indicator_Iic (hident i).aemeasurable_fst t, (hident i).map_eq]
  have hfn :
      (fun ω ↦ finiteEmpiricalCDF (fun i ↦ X i ω) t) =
        fun ω ↦ ((Fintype.card κ : ℕ) : ℝ)⁻¹ * (∑ i : κ, Y i) ω := by
    ext ω
    simp [finiteEmpiricalCDF_apply, Y, g]
  have hcard : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc
    Var[fun ω ↦ finiteEmpiricalCDF (fun i ↦ X i ω) t; μ]
      = ((Fintype.card κ : ℝ)⁻¹) ^ 2 * Var[∑ i : κ, Y i; μ] := by
        rw [hfn]
        exact ProbabilityTheory.variance_const_mul _ _ μ
    _ = ((Fintype.card κ : ℝ)⁻¹) ^ 2 *
          ((Fintype.card κ : ℝ) *
            (ProbabilityTheory.cdf (μ.map (X i₀)) t *
              (1 - ProbabilityTheory.cdf (μ.map (X i₀)) t))) := by
        rw [hvar_sum, Finset.sum_congr rfl fun i _ ↦ hvar_eq i,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = ProbabilityTheory.cdf (μ.map (X i₀)) t *
          (1 - ProbabilityTheory.cdf (μ.map (X i₀)) t) / (Fintype.card κ : ℝ) := by
        field_simp

/-- **Pointwise variance of the empirical CDF** (Wasserman, Theorem 7.3):
for pairwise independent, identically distributed real random variables `X : ℕ → Ω → ℝ`,
`Var(F̂ₙ(t)) = F(t)(1 - F(t)) / (n + 1)` (where `empiricalCDF X n` averages `n + 1`
observations `X 0, …, X n`). -/
theorem variance_empiricalCDF {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) (n : ℕ) (t : ℝ) :
    Var[fun ω ↦ empiricalCDF X n ω t; μ] =
      ProbabilityTheory.cdf (μ.map (X 0)) t *
        (1 - ProbabilityTheory.cdf (μ.map (X 0)) t) / ((n + 1 : ℕ) : ℝ) := by
  have hfn :
      (fun ω ↦ empiricalCDF X n ω t) =
        fun ω ↦ finiteEmpiricalCDF (fun i : Fin (n + 1) ↦ X i ω) t := by
    ext ω
    rw [empiricalCDF_eq_finiteEmpiricalCDF]
  rw [hfn]
  have hvar :=
    variance_finiteEmpiricalCDF (κ := Fin (n + 1)) (i₀ := (0 : Fin (n + 1)))
      (fun _ _ hij ↦ hindep (Fin.val_ne_of_ne hij)) (fun i ↦ hident i) t
  simpa only [Fintype.card_fin, Fin.coe_ofNat_eq_mod, Nat.zero_mod] using hvar

/-- **Pointwise MSE of the finite-sample empirical CDF** (Wasserman, Theorem 7.3):
for pairwise independent, identically distributed real observations `X : κ → Ω → ℝ`,
`MSE(F̂(t)) = F(t)(1 - F(t)) / |κ|`. -/
theorem mse_finiteEmpiricalCDF {κ Ω : Type*} [Fintype κ] [Nonempty κ]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : κ → Ω → ℝ} {i₀ : κ}
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (hident : ∀ i, IdentDistrib (X i) (X i₀) μ μ) (t : ℝ) :
    AllOfStatistics.Ch06.mse μ (fun ω ↦ finiteEmpiricalCDF (fun i ↦ X i ω) t)
        (ProbabilityTheory.cdf (μ.map (X i₀)) t) =
      ProbabilityTheory.cdf (μ.map (X i₀)) t *
        (1 - ProbabilityTheory.cdf (μ.map (X i₀)) t) / (Fintype.card κ : ℝ) := by
  have hmem : MemLp (fun ω ↦ finiteEmpiricalCDF (fun i ↦ X i ω) t) 2 μ :=
    memLp_finiteEmpiricalCDF (fun i ↦ (hident i).aemeasurable_fst) t 2
  rw [AllOfStatistics.Ch06.mse_eq_bias_sq_add_variance hmem, AllOfStatistics.Ch06.bias,
    integral_finiteEmpiricalCDF_eq_cdf hident t, sub_self, sq, zero_mul, zero_add,
    variance_finiteEmpiricalCDF hindep hident t]

/-- **Pointwise MSE of the empirical CDF** (Wasserman, Theorem 7.3):
for pairwise independent, identically distributed real random variables `X : ℕ → Ω → ℝ`,
`𝔼[(F̂ₙ(t) - F(t))²] = F(t)(1 - F(t)) / (n + 1)`. -/
theorem mse_empiricalCDF {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) (n : ℕ) (t : ℝ) :
    AllOfStatistics.Ch06.mse μ (fun ω ↦ empiricalCDF X n ω t)
        (ProbabilityTheory.cdf (μ.map (X 0)) t) =
      ProbabilityTheory.cdf (μ.map (X 0)) t *
        (1 - ProbabilityTheory.cdf (μ.map (X 0)) t) / ((n + 1 : ℕ) : ℝ) := by
  have hmem : MemLp (fun ω ↦ empiricalCDF X n ω t) 2 μ := by
    have hfn :
        (fun ω ↦ empiricalCDF X n ω t) =
          fun ω ↦ finiteEmpiricalCDF (fun i : Fin (n + 1) ↦ X i ω) t := by
      ext ω
      rw [empiricalCDF_eq_finiteEmpiricalCDF]
    rw [hfn]
    exact memLp_finiteEmpiricalCDF (κ := Fin (n + 1)) (fun i ↦ (hident i).aemeasurable_fst) t 2
  rw [AllOfStatistics.Ch06.mse_eq_bias_sq_add_variance hmem, AllOfStatistics.Ch06.bias,
    integral_empiricalCDF_eq_cdf hident n t, sub_self, sq, zero_mul, zero_add,
    variance_empiricalCDF hindep hident n t]

/-- Integral form of `mse_empiricalCDF`:
`∫ ω, (F̂ₙ(t) - F(t))² ∂μ = F(t)(1 - F(t)) / (n + 1)`. -/
theorem mse_empiricalCDF_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) (n : ℕ) (t : ℝ) :
    ∫ ω, (empiricalCDF X n ω t - ProbabilityTheory.cdf (μ.map (X 0)) t) ^ 2 ∂μ =
      ProbabilityTheory.cdf (μ.map (X 0)) t *
        (1 - ProbabilityTheory.cdf (μ.map (X 0)) t) / ((n + 1 : ℕ) : ℝ) :=
  mse_empiricalCDF hindep hident n t

/-- **Pointwise weak consistency of the empirical CDF** (Wasserman, Theorem 7.3):
for pairwise independent, identically distributed real random variables `X : ℕ → Ω → ℝ`,
`F̂ₙ(t) → F(t)` in probability (`IsWeaklyConsistent` / `TendstoInMeasure`) for each `t : ℝ`. -/
theorem empiricalCDF_weakly_consistent {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) (t : ℝ) :
    AllOfStatistics.Ch06.IsWeaklyConsistent μ (fun n ω ↦ empiricalCDF X n ω t)
      (ProbabilityTheory.cdf (μ.map (X 0)) t) := by
  refine AllOfStatistics.Ch06.isWeaklyConsistent_of_mse_tendsto_zero ?_ ?_
  · intro n
    have hfn :
        (fun ω ↦ empiricalCDF X n ω t) =
          fun ω ↦ finiteEmpiricalCDF (fun i : Fin (n + 1) ↦ X i ω) t := by
      ext ω
      rw [empiricalCDF_eq_finiteEmpiricalCDF]
    rw [hfn]
    exact memLp_finiteEmpiricalCDF (κ := Fin (n + 1)) (fun i ↦ (hident i).aemeasurable_fst) t 2
  · simp_rw [mse_empiricalCDF hindep hident _ t]
    exact tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))

/-- Explicit `TendstoInMeasure` form of `empiricalCDF_weakly_consistent`. -/
theorem empiricalCDF_tendstoInMeasure {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) (t : ℝ) :
    TendstoInMeasure μ (fun n ω ↦ empiricalCDF X n ω t) Filter.atTop
      (fun _ ↦ ProbabilityTheory.cdf (μ.map (X 0)) t) :=
  empiricalCDF_weakly_consistent hindep hident t

/-- **Pointwise properties of the empirical CDF** (Wasserman, Theorem 7.3):
for pairwise independent, identically distributed real random variables `X : ℕ → Ω → ℝ` and
any `t : ℝ`, `F̂ₙ(t)` is unbiased for `F(t)`, has variance and MSE equal to
`F(t)(1 - F(t)) / (n + 1)`, and converges to `F(t)` both in probability and almost surely. -/
theorem empiricalCDF_pointwise_properties {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) (t : ℝ) :
    (∀ n, ∫ ω, empiricalCDF X n ω t ∂μ = ProbabilityTheory.cdf (μ.map (X 0)) t) ∧
      (∀ n, Var[fun ω ↦ empiricalCDF X n ω t; μ] =
        ProbabilityTheory.cdf (μ.map (X 0)) t *
          (1 - ProbabilityTheory.cdf (μ.map (X 0)) t) / ((n + 1 : ℕ) : ℝ)) ∧
      (∀ n, AllOfStatistics.Ch06.mse μ (fun ω ↦ empiricalCDF X n ω t)
          (ProbabilityTheory.cdf (μ.map (X 0)) t) =
        ProbabilityTheory.cdf (μ.map (X 0)) t *
          (1 - ProbabilityTheory.cdf (μ.map (X 0)) t) / ((n + 1 : ℕ) : ℝ)) ∧
      AllOfStatistics.Ch06.IsWeaklyConsistent μ (fun n ω ↦ empiricalCDF X n ω t)
        (ProbabilityTheory.cdf (μ.map (X 0)) t) ∧
      (∀ᵐ ω ∂μ,
        Filter.Tendsto (fun n ↦ empiricalCDF X n ω t) Filter.atTop
          (𝓝 (ProbabilityTheory.cdf (μ.map (X 0)) t))) :=
  ⟨fun n ↦ integral_empiricalCDF_eq_cdf hident n t,
    fun n ↦ variance_empiricalCDF hindep hident n t,
    fun n ↦ mse_empiricalCDF hindep hident n t,
    empiricalCDF_weakly_consistent hindep hident t,
    empiricalCDF_tendsto_ae hindep hident t⟩

end PointwiseProperties

section GlivenkoCantelli

open Function

/-- Finite quantile grid `(Finset.Ioo 0 K).image (fun j ↦ ν.quantile (j / K))` used to reduce
the uniform Kolmogorov distance `d_K(μ, ν)` to finitely many pointwise checks, even when `ν`
has atoms. -/
noncomputable def quantileGrid (ν : Measure ℝ) (K : ℕ) : Finset ℝ :=
  (Finset.Ioo 0 K).image fun j : ℕ ↦ ν.quantile ((j : ℝ) / (K : ℝ))

lemma card_quantileGrid_le (ν : Measure ℝ) (K : ℕ) :
    (quantileGrid ν K).card ≤ K - 1 := by
  refine Finset.card_image_le.trans ?_
  rw [Nat.card_Ioo]
  omega

/-- **Deterministic Finite-Grid Control of the Kolmogorov Distance (Arbitrary Laws)**
(Wasserman, Theorem 7.4 core lemma):
for any probability measure `ν` on `ℝ` (possibly with atoms!) and `K > 0`, if another
probability measure `μ` satisfies both `|cdf μ t - cdf ν t| ≤ δ` and
`|leftLim (cdf μ) t - leftLim (cdf ν) t| ≤ δ` on the finite grid `quantileGrid ν K`, then
`kolmogorovDist μ ν ≤ δ + 1 / K`. -/
theorem kolmogorovDist_le_add_of_quantileGrid {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {K : ℕ} (hK : 0 < K) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ t ∈ quantileGrid ν K,
      |ProbabilityTheory.cdf μ t - ProbabilityTheory.cdf ν t| ≤ δ ∧
        |leftLim (ProbabilityTheory.cdf μ) t - leftLim (ProbabilityTheory.cdf ν) t| ≤ δ) :
    ProbabilityTheory.kolmogorovDist μ ν ≤ δ + 1 / (K : ℝ) := by
  rcases Nat.lt_or_ge K 2 with hK2 | hK2
  · have hK1 : K = 1 := by omega
    subst hK1
    refine ProbabilityTheory.kolmogorovDist_le fun t ↦ ?_
    have h1 : |ProbabilityTheory.cdf μ t - ProbabilityTheory.cdf ν t| ≤ 1 :=
      ProbabilityTheory.abs_cdf_sub_cdf_le_one μ ν t
    norm_num
    linarith
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  let A (t : ℝ) : Finset ℕ := (Finset.Ioo 0 K).filter fun j ↦ ν.quantile ((j : ℝ) / (K : ℝ)) ≤ t
  refine ProbabilityTheory.kolmogorovDist_le fun t ↦ abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · by_cases hA : (A t).Nonempty
    · set j := (A t).max' hA
      have hj_mem : j ∈ A t := Finset.max'_mem (A t) hA
      have hj_Ioo : j ∈ Finset.Ioo 0 K := (Finset.mem_filter.mp hj_mem).left
      have hj_le : ν.quantile ((j : ℝ) / (K : ℝ)) ≤ t := (Finset.mem_filter.mp hj_mem).right
      have hj_pos : 0 < j := (Finset.mem_Ioo.mp hj_Ioo).left
      have hj_lt : j < K := (Finset.mem_Ioo.mp hj_Ioo).right
      have hj0 : 0 < (j : ℝ) / (K : ℝ) := div_pos (Nat.cast_pos.mpr hj_pos) hKpos
      have hj1 : (j : ℝ) / (K : ℝ) < 1 :=
        (div_lt_one hKpos).mpr (Nat.cast_lt.mpr hj_lt)
      have hcdf_j : (j : ℝ) / (K : ℝ) ≤ ProbabilityTheory.cdf ν t :=
        (Measure.le_cdf_quantile ν hj1).trans ((ProbabilityTheory.cdf ν).mono hj_le)
      by_cases hj_top : j + 1 = K
      · have hK_eq : (j : ℝ) / (K : ℝ) = 1 - 1 / (K : ℝ) := by
          have hj_real : (j : ℝ) = (K : ℝ) - 1 := by
            have : (j + 1 : ℕ) = K := hj_top
            have : (j : ℝ) + 1 = (K : ℝ) := by exact_mod_cast this
            linarith
          rw [hj_real]
          field_simp
        have hμ_le : ProbabilityTheory.cdf μ t ≤ 1 := ProbabilityTheory.cdf_le_one μ t
        linarith
      · have hj1_Ioo : j + 1 ∈ Finset.Ioo 0 K := Finset.mem_Ioo.mpr ⟨by omega, by omega⟩
        have hj1_not : j + 1 ∉ A t := fun hmem ↦
          Nat.not_succ_le_self j (Finset.le_max' (A t) (j + 1) hmem)
        have ht_lt : t < ν.quantile (((j + 1 : ℕ) : ℝ) / (K : ℝ)) := by
          by_contra! hle
          exact hj1_not (Finset.mem_filter.mpr ⟨hj1_Ioo, hle⟩)
        have hj1_pos : 0 < ((j + 1 : ℕ) : ℝ) / (K : ℝ) :=
          div_pos (Nat.cast_pos.mpr (Nat.succ_pos j)) hKpos
        have hq_mem : ν.quantile (((j + 1 : ℕ) : ℝ) / (K : ℝ)) ∈ quantileGrid ν K :=
          Finset.mem_image_of_mem _ hj1_Ioo
        have hleft_diff :=
          (abs_le.mp (h _ hq_mem).right).right
        have hleft_ν :
            leftLim (ProbabilityTheory.cdf ν) (ν.quantile (((j + 1 : ℕ) : ℝ) / (K : ℝ))) ≤
              ((j + 1 : ℕ) : ℝ) / (K : ℝ) := by
          rw [Measure.leftLim_cdf]
          exact Measure.measureReal_Iio_quantile_le ν hj1_pos
        have hμ_left :
            ProbabilityTheory.cdf μ t ≤
              leftLim (ProbabilityTheory.cdf μ) (ν.quantile (((j + 1 : ℕ) : ℝ) / (K : ℝ))) := by
          rw [ProbabilityTheory.cdf_eq_real, Measure.leftLim_cdf]
          exact measureReal_mono (Set.Iic_subset_Iio.mpr ht_lt)
        have hstep : ((j + 1 : ℕ) : ℝ) / (K : ℝ) - (j : ℝ) / (K : ℝ) = 1 / (K : ℝ) := by
          rw [← sub_div]
          push_cast
          ring
        linarith
    · have h1_Ioo : 1 ∈ Finset.Ioo 0 K := Finset.mem_Ioo.mpr ⟨one_pos, hK2⟩
      have h1_not : 1 ∉ A t := fun hmem ↦ hA ⟨1, hmem⟩
      have ht_lt : t < ν.quantile ((1 : ℝ) / (K : ℝ)) := by
        by_contra! hle
        exact h1_not (Finset.mem_filter.mpr ⟨h1_Ioo, by simpa using hle⟩)
      have h1_pos : 0 < (1 : ℝ) / (K : ℝ) := div_pos one_pos hKpos
      have hq_mem : ν.quantile ((1 : ℝ) / (K : ℝ)) ∈ quantileGrid ν K :=
        Finset.mem_image.mpr ⟨1, h1_Ioo, by simp⟩
      have hleft_diff := (abs_le.mp (h _ hq_mem).right).right
      have hleft_ν :
          leftLim (ProbabilityTheory.cdf ν) (ν.quantile ((1 : ℝ) / (K : ℝ))) ≤
            (1 : ℝ) / (K : ℝ) := by
        rw [Measure.leftLim_cdf]
        exact Measure.measureReal_Iio_quantile_le ν h1_pos
      have hμ_left :
          ProbabilityTheory.cdf μ t ≤
            leftLim (ProbabilityTheory.cdf μ) (ν.quantile ((1 : ℝ) / (K : ℝ))) := by
        rw [ProbabilityTheory.cdf_eq_real, Measure.leftLim_cdf]
        exact measureReal_mono (Set.Iic_subset_Iio.mpr ht_lt)
      have hν_nonneg : 0 ≤ ProbabilityTheory.cdf ν t := ProbabilityTheory.cdf_nonneg ν t
      linarith
  · by_cases hA : (A t).Nonempty
    · set j := (A t).max' hA
      have hj_mem : j ∈ A t := Finset.max'_mem (A t) hA
      have hj_Ioo : j ∈ Finset.Ioo 0 K := (Finset.mem_filter.mp hj_mem).left
      have hj_le : ν.quantile ((j : ℝ) / (K : ℝ)) ≤ t := (Finset.mem_filter.mp hj_mem).right
      have hj_pos : 0 < j := (Finset.mem_Ioo.mp hj_Ioo).left
      have hj_lt : j < K := (Finset.mem_Ioo.mp hj_Ioo).right
      have hj1 : (j : ℝ) / (K : ℝ) < 1 :=
        (div_lt_one hKpos).mpr (Nat.cast_lt.mpr hj_lt)
      have hq_mem : ν.quantile ((j : ℝ) / (K : ℝ)) ∈ quantileGrid ν K :=
        Finset.mem_image_of_mem _ hj_Ioo
      have hcdf_diff := (abs_le.mp (h _ hq_mem).left).left
      have hμ_ge :
          ProbabilityTheory.cdf μ (ν.quantile ((j : ℝ) / (K : ℝ))) ≤
            ProbabilityTheory.cdf μ t :=
        (ProbabilityTheory.cdf μ).mono hj_le
      have hν_ge :
          (j : ℝ) / (K : ℝ) ≤ ProbabilityTheory.cdf ν (ν.quantile ((j : ℝ) / (K : ℝ))) :=
        Measure.le_cdf_quantile ν hj1
      by_cases hj_top : j + 1 = K
      · have hK_eq : (j : ℝ) / (K : ℝ) = 1 - 1 / (K : ℝ) := by
          have hj_real : (j : ℝ) = (K : ℝ) - 1 := by
            have : (j + 1 : ℕ) = K := hj_top
            have : (j : ℝ) + 1 = (K : ℝ) := by exact_mod_cast this
            linarith
          rw [hj_real]
          field_simp
        have hν_le : ProbabilityTheory.cdf ν t ≤ 1 := ProbabilityTheory.cdf_le_one ν t
        linarith
      · have hj1_Ioo : j + 1 ∈ Finset.Ioo 0 K := Finset.mem_Ioo.mpr ⟨by omega, by omega⟩
        have hj1_not : j + 1 ∉ A t := fun hmem ↦
          Nat.not_succ_le_self j (Finset.le_max' (A t) (j + 1) hmem)
        have ht_lt : t < ν.quantile (((j + 1 : ℕ) : ℝ) / (K : ℝ)) := by
          by_contra! hle
          exact hj1_not (Finset.mem_filter.mpr ⟨hj1_Ioo, hle⟩)
        have hj1_pos : 0 < ((j + 1 : ℕ) : ℝ) / (K : ℝ) :=
          div_pos (Nat.cast_pos.mpr (Nat.succ_pos j)) hKpos
        have hj1_lt1 : ((j + 1 : ℕ) : ℝ) / (K : ℝ) < 1 :=
          (div_lt_one hKpos).mpr (Nat.cast_lt.mpr (by omega))
        have hν_lt : ProbabilityTheory.cdf ν t < ((j + 1 : ℕ) : ℝ) / (K : ℝ) :=
          (Measure.lt_quantile_iff ν hj1_pos hj1_lt1).mp ht_lt
        have hstep : ((j + 1 : ℕ) : ℝ) / (K : ℝ) - (j : ℝ) / (K : ℝ) = 1 / (K : ℝ) := by
          rw [← sub_div]
          push_cast
          ring
        linarith
    · have h1_Ioo : 1 ∈ Finset.Ioo 0 K := Finset.mem_Ioo.mpr ⟨one_pos, hK2⟩
      have h1_not : 1 ∉ A t := fun hmem ↦ hA ⟨1, hmem⟩
      have ht_lt : t < ν.quantile ((1 : ℝ) / (K : ℝ)) := by
        by_contra! hle
        exact h1_not (Finset.mem_filter.mpr ⟨h1_Ioo, by simpa using hle⟩)
      have h1_pos : 0 < (1 : ℝ) / (K : ℝ) := div_pos one_pos hKpos
      have h1_lt1 : (1 : ℝ) / (K : ℝ) < 1 :=
        (div_lt_one hKpos).mpr (by exact_mod_cast hK2)
      have hν_lt : ProbabilityTheory.cdf ν t < (1 : ℝ) / (K : ℝ) :=
        (Measure.lt_quantile_iff ν h1_pos h1_lt1).mp ht_lt
      have hμ_nonneg : 0 ≤ ProbabilityTheory.cdf μ t := ProbabilityTheory.cdf_nonneg μ t
      linarith

/-- **Existence of a finite control grid for the Kolmogorov distance (arbitrary laws)**:
even when `cdf ν` has jumps, for every `ε > 0` there is a finite set `s : Finset ℝ` such that
bounding both `|cdf μ t - cdf ν t| ≤ δ` and `|leftLim (cdf μ) t - leftLim (cdf ν) t| ≤ δ`
on `s` forces `kolmogorovDist μ ν ≤ δ + ε`. -/
theorem exists_finset_kolmogorovDist_le_add_general {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset ℝ, ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] {δ : ℝ}, 0 ≤ δ →
      (∀ t ∈ s,
        |ProbabilityTheory.cdf μ t - ProbabilityTheory.cdf ν t| ≤ δ ∧
          |leftLim (ProbabilityTheory.cdf μ) t - leftLim (ProbabilityTheory.cdf ν) t| ≤ δ) →
      ProbabilityTheory.kolmogorovDist μ ν ≤ δ + ε := by
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
  refine ⟨quantileGrid ν (K + 1), fun μ _ δ hδ h ↦ ?_⟩
  have h1 := kolmogorovDist_le_add_of_quantileGrid (μ := μ) (ν := ν) K.succ_pos hδ h
  have hK' : 1 / ((K + 1 : ℕ) : ℝ) ≤ ε := by exact_mod_cast hK.le
  linarith

private lemma leftLim_empiricalCDF_eq {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) (t : ℝ) :
    leftLim (empiricalCDF X n ω) t =
      ((n + 1 : ℕ) : ℝ)⁻¹ *
        ∑ i ∈ Finset.range (n + 1), (Set.Iio t).indicator (1 : ℝ → ℝ) (X i ω) := by
  rw [empiricalCDF, Measure.leftLim_cdf, measureReal_def,
    TauCeti.Probability.empiricalMeasure_apply_toReal measurableSet_Iio]

private lemma integrable_indicator_Iio {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : AEMeasurable X μ) (t : ℝ) :
    Integrable (fun ω ↦ (Set.Iio t).indicator (1 : ℝ → ℝ) (X ω)) μ := by
  have hind : Measurable ((Set.Iio t).indicator (1 : ℝ → ℝ)) :=
    measurable_one.indicator measurableSet_Iio
  refine Integrable.of_bound (hind.comp_aemeasurable hX).aestronglyMeasurable 1 ?_
  refine Eventually.of_forall fun ω ↦ ?_
  by_cases h : X ω ∈ Set.Iio t <;> simp [h]

private lemma integral_indicator_Iio_eq_leftLim_cdf {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : AEMeasurable X μ) (t : ℝ) :
    ∫ ω, (Set.Iio t).indicator (1 : ℝ → ℝ) (X ω) ∂μ =
      leftLim (ProbabilityTheory.cdf (μ.map X)) t := by
  have hind : Measurable ((Set.Iio t).indicator (1 : ℝ → ℝ)) :=
    measurable_one.indicator measurableSet_Iio
  have : IsProbabilityMeasure (μ.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
  rw [← integral_map hX hind.aestronglyMeasurable, integral_indicator_one measurableSet_Iio,
    Measure.leftLim_cdf]

private lemma leftLim_empiricalCDF_tendsto_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) (t : ℝ) :
    ∀ᵐ ω ∂μ,
      Filter.Tendsto (fun n ↦ leftLim (empiricalCDF X n ω) t) Filter.atTop
        (𝓝 (leftLim (ProbabilityTheory.cdf (μ.map (X 0))) t)) := by
  let g : ℝ → ℝ := (Set.Iio t).indicator (1 : ℝ → ℝ)
  have hg : Measurable g := measurable_one.indicator measurableSet_Iio
  let Y : ℕ → Ω → ℝ := fun k ω ↦ g (X k ω)
  have hint0 : Integrable (Y 0) μ :=
    integrable_indicator_Iio (hident 0).aemeasurable_snd t
  have hindepY : Pairwise fun i j ↦ IndepFun (Y i) (Y j) μ :=
    fun i j hij ↦ (hindep hij).comp hg hg
  have hidentY : ∀ i, IdentDistrib (Y i) (Y 0) μ μ :=
    fun i ↦ (hident i).comp hg
  have hslln := ProbabilityTheory.strong_law_ae_real Y hint0 hindepY hidentY
  have hmean : μ[Y 0] = leftLim (ProbabilityTheory.cdf (μ.map (X 0))) t :=
    integral_indicator_Iio_eq_leftLim_cdf (hident 0).aemeasurable_snd t
  filter_upwards [hslln] with ω hω
  rw [hmean] at hω
  have hshift := hω.comp (Filter.tendsto_add_atTop_nat 1)
  refine hshift.congr fun n ↦ ?_
  simp only [Function.comp_apply, leftLim_empiricalCDF_eq, div_eq_inv_mul, Y, g]

/-- **Glivenko–Cantelli Theorem** (Wasserman, Theorem 7.4):
for pairwise independent real random variables `X : ℕ → Ω → ℝ` with common distribution
`ν` (arbitrary, possibly with atoms!), the Kolmogorov distance between the empirical measure
`empiricalMeasure (fun i ↦ X i ω) n` and `ν` converges to `0` almost surely as `n → ∞`. -/
theorem glivenko_cantelli {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ν : Measure ℝ} {X : ℕ → Ω → ℝ}
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (hX : ∀ i, HasLaw (X i) ν μ) :
    ∀ᵐ ω ∂μ,
      Filter.Tendsto
        (fun n ↦
          ProbabilityTheory.kolmogorovDist
            (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure ℝ) ν)
        Filter.atTop (𝓝 0) := by
  have : IsProbabilityMeasure ν := (hX 0).isProbabilityMeasure_iff.mp inferInstance
  have hident : ∀ i, IdentDistrib (X i) (X 0) μ μ := fun i ↦
    ⟨(hX i).aemeasurable, (hX 0).aemeasurable, (hX i).map_eq.trans (hX 0).map_eq.symm⟩
  have hmap0 : μ.map (X 0) = ν := (hX 0).map_eq
  let s : ℕ → Finset ℝ := fun k ↦ quantileGrid ν (k + 2)
  have hs_ae (k : ℕ) :
      ∀ᵐ ω ∂μ, ∀ t ∈ s k,
        Filter.Tendsto (fun n ↦ empiricalCDF X n ω t) Filter.atTop
            (𝓝 (ProbabilityTheory.cdf ν t)) ∧
          Filter.Tendsto (fun n ↦ leftLim (empiricalCDF X n ω) t) Filter.atTop
            (𝓝 (leftLim (ProbabilityTheory.cdf ν) t)) := by
    have hpt (t : s k) :
        ∀ᵐ ω ∂μ,
          Filter.Tendsto (fun n ↦ empiricalCDF X n ω t.val) Filter.atTop
              (𝓝 (ProbabilityTheory.cdf ν t.val)) ∧
            Filter.Tendsto (fun n ↦ leftLim (empiricalCDF X n ω) t.val) Filter.atTop
              (𝓝 (leftLim (ProbabilityTheory.cdf ν) t.val)) := by
      have h1 := empiricalCDF_tendsto_ae hindep hident t.val
      have h2 := leftLim_empiricalCDF_tendsto_ae hindep hident t.val
      rw [hmap0] at h1 h2
      exact h1.and h2
    filter_upwards [ae_all_iff.mpr hpt] with ω hω t ht
    exact hω ⟨t, ht⟩
  filter_upwards [ae_all_iff.mpr hs_ae] with ω hω
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε)
  have hev :
      ∀ᶠ n in Filter.atTop, ∀ t ∈ s k,
        |empiricalCDF X n ω t - ProbabilityTheory.cdf ν t| ≤ ε / 4 ∧
          |leftLim (empiricalCDF X n ω) t - leftLim (ProbabilityTheory.cdf ν) t| ≤ ε / 4 := by
    refine (Filter.eventually_all_finset (s k)).mpr fun t ht ↦ ?_
    have ht_lim := hω k t ht
    have h1 :
        ∀ᶠ n in Filter.atTop,
          |empiricalCDF X n ω t - ProbabilityTheory.cdf ν t| ≤ ε / 4 :=
      ((Metric.tendsto_nhds.mp ht_lim.left) (ε / 4) (by positivity)).mono
        fun _ hi ↦ (Real.dist_eq _ _ ▸ hi).le
    have h2 :
        ∀ᶠ n in Filter.atTop,
          |leftLim (empiricalCDF X n ω) t - leftLim (ProbabilityTheory.cdf ν) t| ≤ ε / 4 :=
      ((Metric.tendsto_nhds.mp ht_lim.right) (ε / 4) (by positivity)).mono
        fun _ hi ↦ (Real.dist_eq _ _ ▸ hi).le
    exact h1.and h2
  filter_upwards [hev] with n hn
  have hk_le : 1 / ((k + 2 : ℕ) : ℝ) ≤ ε / 2 := by
    have : 1 / ((k + 2 : ℕ) : ℝ) ≤ 1 / ((k : ℝ) + 1) := by
      gcongr
      norm_cast
      omega
    exact this.trans hk.le
  have hgrid :=
    kolmogorovDist_le_add_of_quantileGrid
      (μ := (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure ℝ))
      (ν := ν) (K := k + 2) (by omega) (δ := ε / 4) (by positivity) hn
  rw [Real.dist_0_eq_abs, abs_of_nonneg (ProbabilityTheory.kolmogorovDist_nonneg _ _)]
  linarith

/-- **Glivenko–Cantelli Theorem (`IdentDistrib` form)** (Wasserman, Theorem 7.4):
for pairwise independent, identically distributed real random variables `X : ℕ → Ω → ℝ`,
`kolmogorovDist (empiricalMeasure (X · ω) n) (μ.map (X 0)) → 0` almost surely. -/
theorem glivenko_cantelli_identDistrib {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) :
    ∀ᵐ ω ∂μ,
      Filter.Tendsto
        (fun n ↦
          ProbabilityTheory.kolmogorovDist
            (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure ℝ)
            (μ.map (X 0)))
        Filter.atTop (𝓝 0) :=
  glivenko_cantelli hindep fun i ↦
    ⟨(hident i).aemeasurable_fst, (hident i).map_eq.trans (by rfl)⟩

/-- **Glivenko–Cantelli Theorem for continuous limiting distributions** (via Pólya's grid):
when `cdf ν` is continuous, convergence on `TauCeti.Probability.Cdf.Polya`'s quantile grid
suffices without needing left limits. -/
theorem glivenko_cantelli_of_continuous {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ν : Measure ℝ} {X : ℕ → Ω → ℝ}
    (hν : Continuous (ProbabilityTheory.cdf ν))
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (hX : ∀ i, HasLaw (X i) ν μ) :
    ∀ᵐ ω ∂μ,
      Filter.Tendsto
        (fun n ↦
          ProbabilityTheory.kolmogorovDist
            (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure ℝ) ν)
        Filter.atTop (𝓝 0) := by
  have hident : ∀ i, IdentDistrib (X i) (X 0) μ μ := fun i ↦
    ⟨(hX i).aemeasurable, (hX 0).aemeasurable, (hX i).map_eq.trans (hX 0).map_eq.symm⟩
  have hmap0 : μ.map (X 0) = ν := (hX 0).map_eq
  choose s hs using fun k : ℕ ↦
    ProbabilityTheory.exists_finset_kolmogorovDist_le_add hν
      (ε := 1 / ((k + 1 : ℕ) : ℝ)) (by positivity)
  have hs_ae (k : ℕ) :
      ∀ᵐ ω ∂μ, ∀ t ∈ s k,
        Filter.Tendsto (fun n ↦ empiricalCDF X n ω t) Filter.atTop
          (𝓝 (ProbabilityTheory.cdf ν t)) := by
    have hpt (t : s k) :
        ∀ᵐ ω ∂μ,
          Filter.Tendsto (fun n ↦ empiricalCDF X n ω t.val) Filter.atTop
            (𝓝 (ProbabilityTheory.cdf ν t.val)) := by
      simpa [hmap0] using empiricalCDF_tendsto_ae hindep hident t.val
    filter_upwards [ae_all_iff.mpr hpt] with ω hω t ht
    exact hω ⟨t, ht⟩
  filter_upwards [ae_all_iff.mpr hs_ae] with ω hω
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε)
  have hev :
      ∀ᶠ n in Filter.atTop, ∀ t ∈ s k,
        |empiricalCDF X n ω t - ProbabilityTheory.cdf ν t| ≤ ε / 4 := by
    refine (Filter.eventually_all_finset (s k)).mpr fun t ht ↦ ?_
    exact ((Metric.tendsto_nhds.mp (hω k t ht)) (ε / 4) (by positivity)).mono
      fun _ hi ↦ (Real.dist_eq _ _ ▸ hi).le
  filter_upwards [hev] with n hn
  have hk' : 1 / ((k + 1 : ℕ) : ℝ) ≤ ε / 2 := by exact_mod_cast hk.le
  have hbound :=
    hs k (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure ℝ)
      (by positivity) hn
  rw [Real.dist_0_eq_abs, abs_of_nonneg (ProbabilityTheory.kolmogorovDist_nonneg _ _)]
  linarith

/-- Almost-everywhere measurability of the empirical Kolmogorov distance under `AEMeasurable`
observations. -/
theorem aemeasurable_kolmogorovDist_empirical {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) μ) (n : ℕ) (ν : Measure ℝ) :
    AEMeasurable
      (fun ω ↦
        ProbabilityTheory.kolmogorovDist
          (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure ℝ) ν)
      μ := by
  let Y : ℕ → Ω → ℝ := fun i ↦ (hX i).mk (X i)
  have hYm : ∀ i, Measurable (Y i) := fun i ↦ (hX i).measurable_mk
  have hYae : ∀ i : Fin (n + 1), X i =ᵐ[μ] Y i := fun i ↦ (hX i).ae_eq_mk
  have hae :
      (fun ω ↦
        ProbabilityTheory.kolmogorovDist
          (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure ℝ) ν) =ᵐ[μ]
      fun ω ↦
        ProbabilityTheory.kolmogorovDist
          (TauCeti.Probability.empiricalMeasure (fun i ↦ Y i ω) n : Measure ℝ) ν := by
    filter_upwards [ae_all_iff.mpr hYae] with ω hω
    have heq :
        TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n =
          TauCeti.Probability.empiricalMeasure (fun i ↦ Y i ω) n := by
      apply ProbabilityMeasure.toMeasure_injective
      simp only [TauCeti.Probability.empiricalMeasure_toMeasure]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' : i < n + 1 := Finset.mem_range.mp hi
      rw [hω ⟨i, hi'⟩]
    rw [heq]
  exact (measurable_kolmogorovDist_empirical hYm n ν).aemeasurable.congr hae.symm

/-- **Glivenko–Cantelli Theorem (Convergence in Probability)** (Wasserman, Theorem 7.4):
the Kolmogorov distance `kolmogorovDist (empiricalMeasure (X · ω) n) ν` converges to `0` in
measure (`TendstoInMeasure`). -/
theorem glivenko_cantelli_tendstoInMeasure {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ν : Measure ℝ} {X : ℕ → Ω → ℝ}
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (hX : ∀ i, HasLaw (X i) ν μ) :
    TendstoInMeasure μ
      (fun n ω ↦
        ProbabilityTheory.kolmogorovDist
          (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure ℝ) ν)
      Filter.atTop 0 :=
  AllOfStatistics.Ch05.tendstoInMeasure_of_tendsto_ae
    (fun n ↦ (aemeasurable_kolmogorovDist_empirical (fun i ↦ (hX i).aemeasurable) n ν)
      |>.aestronglyMeasurable)
    (glivenko_cantelli hindep hX)

end GlivenkoCantelli

section DKWInequality

open Function
open scoped ENNReal

private lemma hoeffding_empiricalCDF_pointwise {κ Ω : Type*} [Fintype κ] [Nonempty κ]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure ℝ}
    [IsProbabilityMeasure ν] {X : κ → Ω → ℝ} (hindep : iIndepFun X μ)
    (hX : ∀ i, HasLaw (X i) ν μ) (t : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    μ.real {ω | δ ≤
        |ProbabilityTheory.cdf
            (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) t -
          ProbabilityTheory.cdf ν t|} ≤
      2 * Real.exp (-2 * (Fintype.card κ : ℝ) * δ ^ 2) := by
  let e : Fin (Fintype.card κ) ≃ κ := (Fintype.equivFin κ).symm
  let g : ℝ → ℝ := (Set.Iic t).indicator (1 : ℝ → ℝ)
  have hg : Measurable g := measurable_one.indicator measurableSet_Iic
  let Y : Fin (Fintype.card κ) → Ω → ℝ := fun j ω ↦ g (X (e j) ω)
  have hindep_fin : iIndepFun (fun j ↦ X (e j)) μ := hindep.precomp e.injective
  have hindepY : iIndepFun Y μ := hindep_fin.comp (fun _ ↦ g) (fun _ ↦ hg)
  have hYm : ∀ j, AEMeasurable (Y j) μ := fun j ↦
    hg.comp_aemeasurable (hX (e j)).aemeasurable
  have hYbd : ∀ j, ∀ᵐ ω ∂μ, Y j ω ∈ Set.Icc (0 : ℝ) 1 := fun j ↦
    Eventually.of_forall fun ω ↦ by
      by_cases h : X (e j) ω ∈ Set.Iic t <;> simp [Y, g, h]
  have hYmean : ∀ j, μ[Y j] = ProbabilityTheory.cdf ν t := fun j ↦ by
    change ∫ ω, g (X (e j) ω) ∂μ = ProbabilityTheory.cdf ν t
    rw [integral_indicator_Iic_eq_cdf (hX (e j)).aemeasurable t, (hX (e j)).map_eq]
  have hset :
      {ω | δ ≤
          |ProbabilityTheory.cdf
              (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) t -
            ProbabilityTheory.cdf ν t|} =
        {ω | δ ≤
          |((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ j : Fin (Fintype.card κ), Y j ω -
            ProbabilityTheory.cdf ν t|} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    have hcdf :
        ProbabilityTheory.cdf
            (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) t =
          ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ j : Fin (Fintype.card κ), Y j ω := by
      change finiteEmpiricalCDF (fun i ↦ X i ω) t = _
      rw [finiteEmpiricalCDF_apply]
      congr 1
      exact (e.sum_comp fun i ↦ g (X i ω)).symm
    rw [hcdf]
  rw [hset]
  have hhoeff :=
    AllOfStatistics.Ch04.hoeffding_inequality_mean_const_mean Fintype.card_pos hindepY hYm
      hYbd hYmean hδ
  simpa using hhoeff

private lemma hoeffding_leftLim_empiricalCDF_pointwise {κ Ω : Type*} [Fintype κ] [Nonempty κ]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure ℝ}
    [IsProbabilityMeasure ν] {X : κ → Ω → ℝ} (hindep : iIndepFun X μ)
    (hX : ∀ i, HasLaw (X i) ν μ) (t : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    μ.real {ω | δ ≤
        |leftLim (ProbabilityTheory.cdf
            (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ)) t -
          leftLim (ProbabilityTheory.cdf ν) t|} ≤
      2 * Real.exp (-2 * (Fintype.card κ : ℝ) * δ ^ 2) := by
  let e : Fin (Fintype.card κ) ≃ κ := (Fintype.equivFin κ).symm
  let g : ℝ → ℝ := (Set.Iio t).indicator (1 : ℝ → ℝ)
  have hg : Measurable g := measurable_one.indicator measurableSet_Iio
  let Y : Fin (Fintype.card κ) → Ω → ℝ := fun j ω ↦ g (X (e j) ω)
  have hindep_fin : iIndepFun (fun j ↦ X (e j)) μ := hindep.precomp e.injective
  have hindepY : iIndepFun Y μ := hindep_fin.comp (fun _ ↦ g) (fun _ ↦ hg)
  have hYm : ∀ j, AEMeasurable (Y j) μ := fun j ↦
    hg.comp_aemeasurable (hX (e j)).aemeasurable
  have hYbd : ∀ j, ∀ᵐ ω ∂μ, Y j ω ∈ Set.Icc (0 : ℝ) 1 := fun j ↦
    Eventually.of_forall fun ω ↦ by
      by_cases h : X (e j) ω ∈ Set.Iio t <;> simp [Y, g, h]
  have hYmean : ∀ j, μ[Y j] = leftLim (ProbabilityTheory.cdf ν) t := fun j ↦ by
    change ∫ ω, g (X (e j) ω) ∂μ = leftLim (ProbabilityTheory.cdf ν) t
    rw [integral_indicator_Iio_eq_leftLim_cdf (hX (e j)).aemeasurable t, (hX (e j)).map_eq]
  have hset :
      {ω | δ ≤
          |leftLim (ProbabilityTheory.cdf
              (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ)) t -
            leftLim (ProbabilityTheory.cdf ν) t|} =
        {ω | δ ≤
          |((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ j : Fin (Fintype.card κ), Y j ω -
            leftLim (ProbabilityTheory.cdf ν) t|} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    have hleft :
        leftLim (ProbabilityTheory.cdf
            (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ)) t =
          ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ j : Fin (Fintype.card κ), Y j ω := by
      rw [Measure.leftLim_cdf, measureReal_def,
        TauCeti.Probability.empiricalMeasureOfFintype_apply measurableSet_Iio,
        ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_sum]
      · congr 1
        rw [← e.sum_comp fun i ↦ ((Set.Iio t).indicator (1 : ℝ → ℝ≥0∞) (X i ω)).toReal]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases h : X (e j) ω ∈ Set.Iio t <;> simp [Y, g, h]
      · intro i _
        by_cases h : X i ω ∈ Set.Iio t <;> simp [h]
    rw [hleft]
  rw [hset]
  have hhoeff :=
    AllOfStatistics.Ch04.hoeffding_inequality_mean_const_mean Fintype.card_pos hindepY hYm
      hYbd hYmean hδ
  simpa using hhoeff

/-- **Dvoretzky–Kiefer–Wolfowitz (DKW) Inequality (Finite-Sample Hoeffding-Net Form)**
(Wasserman, §7.5):
for independent, identically distributed real random variables `X : κ → Ω → ℝ` with arbitrary
common distribution `ν` (possibly with atoms) and any `ε > 0`,
`ℙ(d_K(F̂, ν) > ε) ≤ (8 / ε) * exp(-|κ| * ε² / 2)`.

*Remark*: Massart's optimal constant gives `2 * exp(-2 |κ| ε²)` without the `8 / ε` grid factor
and with exponent `-2 |κ| ε²`; the present theorem establishes the explicit Hoeffding union-bound
rate `O(ε⁻¹) * exp(-|κ| ε² / 2)` via a finite `ε / 2` quantile partition grid. -/
theorem dkw_inequality_finite {κ Ω : Type*} [Fintype κ] [Nonempty κ]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure ℝ}
    {X : κ → Ω → ℝ} (hindep : iIndepFun X μ) (hX : ∀ i, HasLaw (X i) ν μ)
    {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ε < ProbabilityTheory.kolmogorovDist
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) ν} ≤
      (8 / ε) * Real.exp (-(Fintype.card κ : ℝ) * ε ^ 2 / 2) := by
  have : IsProbabilityMeasure ν :=
    (hX (Classical.arbitrary κ)).isProbabilityMeasure_iff.mp inferInstance
  rcases le_or_gt 1 ε with hε1 | hε1
  · have hempty :
        {ω | ε < ProbabilityTheory.kolmogorovDist
            (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) ν} =
          ∅ := Set.eq_empty_of_forall_notMem fun ω hω ↦
      (ProbabilityTheory.kolmogorovDist_le_one _ _).not_gt (hε1.trans_lt hω)
    rw [hempty, measureReal_empty]
    positivity
  let K : ℕ := ⌈2 / ε⌉₊
  have h2ε : 2 < 2 / ε := by
    rw [lt_div_iff₀ hε]
    linarith
  have hK_real : 2 / ε ≤ (K : ℝ) := Nat.le_ceil _
  have hK_ge2 : 2 ≤ K := by
    have : (2 : ℝ) < (K : ℝ) := h2ε.trans_le hK_real
    exact_mod_cast this.le
  have hK_pos : 0 < K := by omega
  have h1K : 1 / (K : ℝ) ≤ ε / 2 := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hK_pos)]
    have hK_mul : 2 ≤ ε * (K : ℝ) := (div_le_iff₀' hε).mp hK_real
    linarith
  let s : Finset ℝ := quantileGrid ν K
  have hsub :
      {ω | ε < ProbabilityTheory.kolmogorovDist
          (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) ν} ⊆
        ⋃ t ∈ s,
          ({ω | ε / 2 ≤
              |ProbabilityTheory.cdf
                  (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ)
                  t -
                ProbabilityTheory.cdf ν t|} ∪
            {ω | ε / 2 ≤
              |leftLim (ProbabilityTheory.cdf
                  (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ))
                  t -
                leftLim (ProbabilityTheory.cdf ν) t|}) := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_union]
    by_contra hnot
    push Not at hnot
    have hgrid :
        ∀ t ∈ s,
          |ProbabilityTheory.cdf
              (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) t -
            ProbabilityTheory.cdf ν t| ≤ ε / 2 ∧
          |leftLim (ProbabilityTheory.cdf
              (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ)) t -
            leftLim (ProbabilityTheory.cdf ν) t| ≤ ε / 2 :=
      fun t ht ↦ ⟨(hnot t ht).left.le, (hnot t ht).right.le⟩
    have hdist :=
      kolmogorovDist_le_add_of_quantileGrid
        (μ := (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ))
        (ν := ν) hK_pos (by positivity) hgrid
    have hlt :
        ε < ProbabilityTheory.kolmogorovDist
          (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) ν := hω
    linarith
  have hunion :
      μ.real {ω | ε < ProbabilityTheory.kolmogorovDist
          (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) ν} ≤
        ∑ t ∈ s,
          (μ.real {ω | ε / 2 ≤
              |ProbabilityTheory.cdf
                  (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ)
                  t -
                ProbabilityTheory.cdf ν t|} +
            μ.real {ω | ε / 2 ≤
              |leftLim (ProbabilityTheory.cdf
                  (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ))
                  t -
                leftLim (ProbabilityTheory.cdf ν) t|}) := by
    refine (measureReal_mono hsub (measure_ne_top μ _)).trans ?_
    refine (measureReal_biUnion_finset_le s _).trans ?_
    exact Finset.sum_le_sum fun t _ ↦ measureReal_union_le _ _
  have hterm (t : ℝ) :
      μ.real {ω | ε / 2 ≤
          |ProbabilityTheory.cdf
              (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) t -
            ProbabilityTheory.cdf ν t|} +
        μ.real {ω | ε / 2 ≤
          |leftLim (ProbabilityTheory.cdf
              (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ)) t -
            leftLim (ProbabilityTheory.cdf ν) t|} ≤
        4 * Real.exp (-(Fintype.card κ : ℝ) * ε ^ 2 / 2) := by
    have h1 := hoeffding_empiricalCDF_pointwise hindep hX t (δ := ε / 2) (by positivity)
    have h2 := hoeffding_leftLim_empiricalCDF_pointwise hindep hX t (δ := ε / 2) (by positivity)
    have hexp :
        -2 * (Fintype.card κ : ℝ) * (ε / 2) ^ 2 = -(Fintype.card κ : ℝ) * ε ^ 2 / 2 := by
      ring
    rw [hexp] at h1 h2
    linarith
  have hcard_le : (s.card : ℝ) ≤ 2 / ε := by
    have hs1 : (s.card : ℝ) ≤ ((K - 1 : ℕ) : ℝ) := by exact_mod_cast card_quantileGrid_le ν K
    have hK1 : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hKlt : (K : ℝ) < 2 / ε + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  calc
    μ.real {ω | ε < ProbabilityTheory.kolmogorovDist
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) ν}
      ≤ ∑ _t ∈ s, 4 * Real.exp (-(Fintype.card κ : ℝ) * ε ^ 2 / 2) :=
        hunion.trans (Finset.sum_le_sum fun t _ ↦ hterm t)
    _ = (s.card : ℝ) * (4 * Real.exp (-(Fintype.card κ : ℝ) * ε ^ 2 / 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 / ε) * (4 * Real.exp (-(Fintype.card κ : ℝ) * ε ^ 2 / 2)) := by
        gcongr
    _ = (8 / ε) * Real.exp (-(Fintype.card κ : ℝ) * ε ^ 2 / 2) := by ring

/-- **Dvoretzky–Kiefer–Wolfowitz (DKW) Inequality (Sequential Empirical Measure)**
(Wasserman, §7.5):
for mutually independent, identically distributed real random variables `X : ℕ → Ω → ℝ` with
arbitrary common distribution `ν` and any `ε > 0`,
`ℙ(d_K(F̂ₙ, ν) > ε) ≤ (8 / ε) * exp(-(n + 1) ε² / 2)`. -/
theorem dkw_inequality {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ν : Measure ℝ} {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X μ) (hX : ∀ i, HasLaw (X i) ν μ)
    (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ε < ProbabilityTheory.kolmogorovDist
        (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure ℝ) ν} ≤
      (8 / ε) * Real.exp (-((n + 1 : ℕ) : ℝ) * ε ^ 2 / 2) := by
  have hindep_fin : iIndepFun (fun i : Fin (n + 1) ↦ X i) μ :=
    hindep.precomp Fin.val_injective
  have hbound :=
    dkw_inequality_finite (κ := Fin (n + 1)) hindep_fin (fun i ↦ hX i) hε
  have heq (ω : Ω) :
      TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n =
        TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin (n + 1) ↦ X i ω) := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [TauCeti.Probability.empiricalMeasure_toMeasure,
      TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, Fintype.card_fin]
    exact (Fin.sum_univ_eq_sum_range
      (fun i ↦ (((n + 1 : ℕ) : ℝ≥0∞)⁻¹ • Measure.dirac (X i ω))) (n + 1)).symm
  simp_rw [heq]
  simpa only [Fintype.card_fin] using hbound

/-- **DKW Bound Vanishes Asymptotically (Non-Vacuity)**:
for every `ε > 0`, the upper bound `(8 / ε) * exp(-(n + 1) ε² / 2)` converges to `0` as `n → ∞`,
and in particular drops strictly below `1` for sufficiently large `n`. -/
theorem dkw_inequality_tendsto_zero {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto
      (fun n : ℕ ↦ (8 / ε) * Real.exp (-((n + 1 : ℕ) : ℝ) * ε ^ 2 / 2))
      Filter.atTop (𝓝 0) := by
  have hrate : 0 < ε ^ 2 / 2 := by positivity
  have hexp :
      Filter.Tendsto
        (fun n : ℕ ↦ Real.exp (-((n + 1 : ℕ) : ℝ) * ε ^ 2 / 2))
        Filter.atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    have hnat : Filter.Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    have hmul := hnat.atTop_mul_const hrate
    have hneg := Filter.tendsto_neg_atTop_atBot.comp hmul
    refine hneg.congr fun n ↦ ?_
    simp only [Function.comp_apply]
    ring
  simpa using (tendsto_const_nhds (x := 8 / ε)).mul hexp

end DKWInequality

section StatisticalFunctionals

/-- **Plug-in estimator** `T(F̂)` of a statistical functional `T : Measure α → β` evaluated at
a nonempty finite sample `x : κ → α` (Wasserman, Definition 7.7). -/
noncomputable def plugInFunctional {κ α β : Type*} [Fintype κ] [Nonempty κ]
    [MeasurableSpace α] (T : Measure α → β) (x : κ → α) : β :=
  T (TauCeti.Probability.empiricalMeasureOfFintype x : Measure α)

/-- **Linear statistical functional** `T_r(ν) = ∫ r dν` (Wasserman, Definition 7.8). -/
noncomputable def linearFunctional {α : Type*} [MeasurableSpace α]
    (r : α → ℝ) (ν : Measure α) : ℝ :=
  ∫ x, r x ∂ν

/-- **Plug-in evaluation for a linear statistical functional** (Wasserman, §7.7–7.9):
when singletons are measurable in `α` (e.g., `α = ℝ`), the plug-in estimator `T_r(F̂)` equals
the sample average `|κ|⁻¹ * ∑ i, r (x i)`. -/
theorem plugIn_linearFunctional_eq {κ α : Type*} [Fintype κ] [Nonempty κ]
    [MeasurableSpace α] [MeasurableSingletonClass α] (r : α → ℝ) (x : κ → α) :
    plugInFunctional (linearFunctional r) x =
      ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i, r (x i) := by
  rw [plugInFunctional, linearFunctional,
    ← ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
    TauCeti.Probability.toFiniteMeasure_empiricalMeasureOfFintype,
    TauCeti.Probability.integral_empiricalFiniteMeasure_of_measurableSingletonClass r,
    smul_eq_mul]

/-- **Plug-in evaluation for a strongly measurable linear functional** (without
`MeasurableSingletonClass`). -/
theorem plugIn_linearFunctional_eq_of_stronglyMeasurable {κ α : Type*} [Fintype κ] [Nonempty κ]
    [MeasurableSpace α] {r : α → ℝ} (hr : StronglyMeasurable r) (x : κ → α) :
    plugInFunctional (linearFunctional r) x =
      ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i, r (x i) := by
  rw [plugInFunctional, linearFunctional,
    TauCeti.Probability.integral_empiricalMeasureOfFintype hr, smul_eq_mul]

/-- **Unbiasedness of the sample average for a linear functional** (Wasserman, §7.8–7.9):
if `X : κ → Ω → α` are identically distributed with law `ν` and `Integrable r ν`, then
`𝔼[|κ|⁻¹ ∑ i, r(Xᵢ)] = linearFunctional r ν`. -/
theorem integral_sampleAverage_comp_eq_linearFunctional {κ α Ω : Type*} [Fintype κ] [Nonempty κ]
    [MeasurableSpace α] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure α} {X : κ → Ω → α} (hX : ∀ i, HasLaw (X i) ν μ)
    {r : α → ℝ} (hr : Integrable r ν) :
    ∫ ω, ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i, r (X i ω) ∂μ = linearFunctional r ν := by
  have hint (i : κ) : Integrable (fun ω ↦ r (X i ω)) μ := (hX i).integrable_comp hr
  rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hint i]
  have hid (i : κ) : ∫ ω, r (X i ω) ∂μ = linearFunctional r ν := by
    rw [linearFunctional]
    exact (hX i).integral_comp hr.aestronglyMeasurable
  simp_rw [hid, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : ((Fintype.card κ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← mul_assoc, inv_mul_cancel₀ hcard, one_mul]

/-- **Unbiasedness of the plug-in estimator of a linear functional** (Wasserman, §7.8–7.9):
when singletons are measurable (e.g., `α = ℝ`), `𝔼[plugInFunctional (linearFunctional r) X] =
linearFunctional r ν`. -/
theorem plugIn_linearFunctional_unbiased {κ α Ω : Type*} [Fintype κ] [Nonempty κ]
    [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure α}
    {X : κ → Ω → α} (hX : ∀ i, HasLaw (X i) ν μ)
    {r : α → ℝ} (hr : Integrable r ν) :
    ∫ ω, plugInFunctional (linearFunctional r) (fun i ↦ X i ω) ∂μ =
      linearFunctional r ν := by
  simp_rw [plugIn_linearFunctional_eq]
  exact integral_sampleAverage_comp_eq_linearFunctional hX hr

section PlugInVariance

open scoped ProbabilityTheory

/-- **Variance of the sample average for a linear functional** (Wasserman, §7.8–7.9):
if `X : κ → Ω → α` are pairwise independent with law `ν` and `MemLp r 2 ν`, then
`Var(|κ|⁻¹ ∑ i, r(Xᵢ)) = |κ|⁻¹ * Var_ν(r)`. -/
theorem variance_sampleAverage_comp {κ α Ω : Type*} [Fintype κ] [Nonempty κ]
    [MeasurableSpace α] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure α} {X : κ → Ω → α}
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (hX : ∀ i, HasLaw (X i) ν μ) {r : α → ℝ} (hr : MemLp r 2 ν) :
    Var[fun ω ↦ ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i, r (X i ω); μ] =
      ((Fintype.card κ : ℕ) : ℝ)⁻¹ * Var[r; ν] := by
  let r' : α → ℝ := hr.aestronglyMeasurable.mk r
  have hr'_meas : Measurable r' := hr.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hrr' : r =ᵐ[ν] r' := hr.aestronglyMeasurable.ae_eq_mk
  obtain ⟨s, hs_sub, hs_meas, hs_null⟩ := exists_measurable_superset_of_null hrr'
  have hae (i : κ) : (fun ω ↦ r (X i ω)) =ᵐ[μ] (fun ω ↦ r' (X i ω)) := by
    refine ae_iff.mpr (measure_mono_null (t := X i ⁻¹' s) (fun _ hω ↦ hs_sub hω) ?_)
    rw [← Measure.map_apply_of_aemeasurable (hX i).aemeasurable hs_meas, (hX i).map_eq, hs_null]
  let Y : κ → Ω → ℝ := fun i ω ↦ r (X i ω)
  have hY_mem (i : κ) : MemLp (Y i) 2 μ := (hX i).memLp_comp hr
  have hindepY : (↑(Finset.univ : Finset κ) : Set κ).Pairwise fun i j ↦ Y i ⟂ᵢ[μ] Y j := by
    intro i _ j _ hij
    exact ((hindep hij).comp hr'_meas hr'_meas).congr (hae i).symm (hae j).symm
  have hvar_sum : Var[∑ i : κ, Y i; μ] = ∑ i : κ, Var[Y i; μ] :=
    IndepFun.variance_sum (fun i _ ↦ hY_mem i) hindepY
  have hvar_eq (i : κ) : Var[Y i; μ] = Var[r; ν] := by
    change Var[r ∘ X i; μ] = Var[r; ν]
    have hrm : AEMeasurable r (μ.map (X i)) :=
      (hX i).map_eq.symm ▸ hr.aestronglyMeasurable.aemeasurable
    rw [← (hX i).map_eq, ProbabilityTheory.variance_map hrm (hX i).aemeasurable]
  have hfn :
      (fun ω ↦ ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i, r (X i ω)) =
        fun ω ↦ ((Fintype.card κ : ℕ) : ℝ)⁻¹ * (∑ i : κ, Y i) ω := by
    ext ω
    simp [Y]
  have hcard : ((Fintype.card κ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc
    Var[fun ω ↦ ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i, r (X i ω); μ]
      = (((Fintype.card κ : ℕ) : ℝ)⁻¹) ^ 2 * Var[∑ i : κ, Y i; μ] := by
        rw [hfn]
        exact ProbabilityTheory.variance_const_mul _ _ μ
    _ = (((Fintype.card κ : ℕ) : ℝ)⁻¹) ^ 2 * (((Fintype.card κ : ℕ) : ℝ) * Var[r; ν]) := by
        rw [hvar_sum, Finset.sum_congr rfl fun i _ ↦ hvar_eq i,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = ((Fintype.card κ : ℕ) : ℝ)⁻¹ * Var[r; ν] := by
        field_simp

/-- **Variance of the plug-in estimator of a linear functional** (Wasserman, §7.8–7.9):
when singletons are measurable (e.g., `α = ℝ`), `Var(T_r(F̂)) = |κ|⁻¹ * Var_ν(r)`. -/
theorem plugIn_linearFunctional_variance {κ α Ω : Type*} [Fintype κ] [Nonempty κ]
    [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure α}
    {X : κ → Ω → α} (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (hX : ∀ i, HasLaw (X i) ν μ) {r : α → ℝ} (hr : MemLp r 2 ν) :
    Var[fun ω ↦ plugInFunctional (linearFunctional r) (fun i ↦ X i ω); μ] =
      ((Fintype.card κ : ℕ) : ℝ)⁻¹ * Var[r; ν] := by
  simp_rw [plugIn_linearFunctional_eq]
  exact variance_sampleAverage_comp hindep hX hr

end PlugInVariance

end StatisticalFunctionals

end AllOfStatistics.Ch07
