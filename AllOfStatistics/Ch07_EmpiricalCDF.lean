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
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Cdf.Polya
import TauCeti.Probability.Distributions.Uniform.Basic
import TauCeti.Probability.Quantile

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
* `AllOfStatistics.Ch07.dkw_massart_finite`, `AllOfStatistics.Ch07.dkw_massart`, and
  `AllOfStatistics.Ch07.dkw_massart_confidence_band`: Massart (1990) sharp
  Dvoretzky–Kiefer–Wolfowitz inequality `ℙ(d_K(F̂, ν) > ε) ≤ 2 exp(-2 m ε²)` for arbitrary
  laws `ν` (Wasserman §7.5), built via the quantitative Hoeffding-grid helpers
  `dkw_inequality_finite` and `dkw_inequality`.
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

section MassartDKW

open scoped ENNReal

private lemma finiteEmpiricalCDF_nonneg {κ : Type*} [Fintype κ] [Nonempty κ]
    (x : κ → ℝ) (t : ℝ) : 0 ≤ finiteEmpiricalCDF x t :=
  cdf_nonneg _ t

private lemma finiteEmpiricalCDF_le_one {κ : Type*} [Fintype κ] [Nonempty κ]
    (x : κ → ℝ) (t : ℝ) : finiteEmpiricalCDF x t ≤ 1 :=
  cdf_le_one _ t

private lemma log_one_add_le_simpson {w : ℝ} (hw : 0 ≤ w) :
    Real.log (1 + w) ≤ (w / 6) * (1 + 4 / (1 + w / 2) + 1 / (1 + w)) := by
  let g : ℝ → ℝ := fun t ↦
    (t / 6) * (1 + 4 / (1 + t / 2) + 1 / (1 + t)) - Real.log (1 + t)
  let g' : ℝ → ℝ := fun t ↦ t ^ 4 / (6 * (2 + t) ^ 2 * (1 + t) ^ 2)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) w, HasDerivAt g (g' t) t := by
    intro t ht
    rw [Set.uIcc_of_le hw] at ht
    have ht0 : 0 ≤ t := ht.1
    have h1 : (0 : ℝ) < 1 + t := by linarith
    have h2 : (0 : ℝ) < 2 + t := by linarith
    have h12 : (0 : ℝ) < 1 + t / 2 := by linarith
    have hd1 : HasDerivAt (fun s : ℝ ↦ s / 6) (1 / 6) t :=
      (hasDerivAt_id t).div_const 6
    have hd_a : HasDerivAt (fun s : ℝ ↦ 1 + s / 2) (1 / 2) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_add ((hasDerivAt_id t).div_const 2)
    have hd_b : HasDerivAt (fun s : ℝ ↦ 4 / (1 + s / 2))
        (-4 * (1 / 2) / (1 + t / 2) ^ 2) t := by
      simpa using (hasDerivAt_const t (4 : ℝ)).fun_div hd_a h12.ne'
    have hd_c : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id t)
    have hd_d : HasDerivAt (fun s : ℝ ↦ 1 / (1 + s)) (-1 / (1 + t) ^ 2) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_div hd_c h1.ne'
    have hd_sum : HasDerivAt (fun s : ℝ ↦ 1 + 4 / (1 + s / 2) + 1 / (1 + s))
        (0 + (-4 * (1 / 2) / (1 + t / 2) ^ 2) + (-1 / (1 + t) ^ 2)) t :=
      ((hasDerivAt_const t (1 : ℝ)).fun_add hd_b).fun_add hd_d
    have hd_mul := hd1.mul hd_sum
    have hd_log : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 / (1 + t)) t := by
      simpa using hd_c.log h1.ne'
    have hd_sub := hd_mul.fun_sub hd_log
    convert hd_sub using 1
    dsimp only [g']
    have h12ne : (1 + t / 2 : ℝ) ≠ 0 := h12.ne'
    have h1ne : (1 + t : ℝ) ≠ 0 := h1.ne'
    have h2ne : (2 + t : ℝ) ≠ 0 := h2.ne'
    field_simp
    ring
  have hcont : ContinuousOn g' (Set.uIcc (0 : ℝ) w) := by
    refine ContinuousOn.div (continuousOn_id.pow 4)
      ((continuousOn_const.mul ((continuousOn_const.add continuousOn_id).pow 2)).mul
        ((continuousOn_const.add continuousOn_id).pow 2)) fun t ht ↦ ?_
    rw [Set.uIcc_of_le hw] at ht
    have ht0 : 0 ≤ t := ht.1
    positivity
  have hftc : ∫ t in (0 : ℝ)..w, g' t = g w - g 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..w, g' t := by
    refine intervalIntegral.integral_nonneg hw fun t ht ↦ ?_
    dsimp only [g']
    positivity
  have hg0 : g 0 = 0 := by simp [g]
  have hgw : 0 ≤ g w := by linarith
  dsimp only [g] at hgw
  linarith

private lemma neg_log_one_sub_le_simpson {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    -Real.log (1 - z) ≤ z * (12 - 12 * z + z ^ 2) / (6 * (1 - z) * (2 - z)) := by
  have h1z : 0 < 1 - z := sub_pos.mpr hz1
  have h2z : 0 < 2 - z := by linarith
  let w : ℝ := z / (1 - z)
  have hw : 0 ≤ w := div_nonneg hz0 h1z.le
  have h1w : 1 + w = (1 - z)⁻¹ := by
    dsimp only [w]
    field_simp
    ring
  have hlog : Real.log (1 + w) = -Real.log (1 - z) := by
    rw [h1w, Real.log_inv]
  have hsim := log_one_add_le_simpson hw
  rw [hlog] at hsim
  have hrhs : (w / 6) * (1 + 4 / (1 + w / 2) + 1 / (1 + w)) =
      z * (12 - 12 * z + z ^ 2) / (6 * (1 - z) * (2 - z)) := by
    dsimp only [w]
    have h1 : 1 - z ≠ 0 := h1z.ne'
    have h2 : 2 - z ≠ 0 := h2z.ne'
    have h3 : 1 + z / (1 - z) / 2 = (2 - z) / (2 * (1 - z)) := by field_simp; ring
    have h4 : 1 + z / (1 - z) = 1 / (1 - z) := by field_simp; ring
    rw [h3, h4]
    field_simp
    ring
  linarith

private lemma massart_generator_ineq {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    6 * y * (3 * x - 2 * y) / (2 + x) ^ 2 +
      x * (Real.exp (-(6 * y * (3 + y) / (2 + x) ^ 2)) - 1) ≤ 0 := by
  have hD : 0 < (2 + x) ^ 2 := by positivity
  by_cases hxy : 3 * x ≤ 2 * y
  · have h1 : 6 * y * (3 * x - 2 * y) / (2 + x) ^ 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (by linarith)) hD.le
    have h2 : Real.exp (-(6 * y * (3 + y) / (2 + x) ^ 2)) - 1 ≤ 0 := by
      have hle : -(6 * y * (3 + y) / (2 + x) ^ 2) ≤ 0 :=
        neg_nonpos.mpr (by positivity : 0 ≤ 6 * y * (3 + y) / (2 + x) ^ 2)
      have : Real.exp (-(6 * y * (3 + y) / (2 + x) ^ 2)) ≤ Real.exp 0 :=
        Real.exp_le_exp.mpr hle
      simpa using this
    nlinarith
  · push Not at hxy
    set D : ℝ := (2 + x) ^ 2
    set P : ℝ := 6 * y * (3 * x - 2 * y)
    set Q : ℝ := x * D
    set u_num : ℝ := 6 * y * (3 + y)
    set u : ℝ := u_num / D
    have hP : 0 < P := by
      dsimp only [P]
      have : 0 < 3 * x - 2 * y := by linarith
      positivity
    have hQ : 0 < Q := by positivity
    have hQP : 0 < Q - P := by
      have hid : Q - P =
          12 * (y - 3 * x / 4) ^ 2 + x * ((x - 11 / 8) ^ 2 + 135 / 64) := by
        dsimp only [Q, P, D]; ring
      rw [hid]
      positivity
    have h2QP : 0 < 2 * Q - P := by linarith
    set z : ℝ := P / Q
    have hz0 : 0 ≤ z := div_nonneg hP.le hQ.le
    have hz1 : z < 1 := (div_lt_one hQ).mpr (by linarith)
    have h1z : 1 - z = (Q - P) / Q := by dsimp only [z]; field_simp
    have h2z : 2 - z = (2 * Q - P) / Q := by dsimp only [z]; field_simp
    have h1z_pos : 0 < 1 - z := sub_pos.mpr hz1
    have hnum_nonneg :
        0 ≤ 6 * x * u_num * (Q - P) * (2 * Q - P) -
          P * (12 * Q ^ 2 - 12 * P * Q + P ^ 2) := by
      let A_poly : ℝ := (x / 2) * (48 * (x - 1) ^ 2 + 9 * x + 36 * x ^ 3)
      let B_poly : ℝ := -9 * x ^ 3 * (x - 1) * (3 * x + 5)
      let diff_x : ℝ := 3 * (32 - 20 * x - 2 * x ^ 2) ^ 2 + 2 * x ^ 2 * (6 * x ^ 2 - 7) ^ 2 +
        75 * x ^ 2 * (x - 1) ^ 2 * (x + 2) + 28 * x ^ 2 + 156 * x ^ 5
      have hA_pos : 0 < A_poly := by dsimp only [A_poly]; positivity
      have hid :
          4 * A_poly *
              (6 * x * u_num * (Q - P) * (2 * Q - P) -
                P * (12 * Q ^ 2 - 12 * P * Q + P ^ 2)) =
            72 * y ^ 2 *
              (4 * A_poly * ((3 / 2) * (4 * y ^ 2 - 3 * x * y) ^ 2 +
                  18 * x * (2 * y ^ 2 + (2 - 3 * x) * y + x * (x - 1)) ^ 2) +
                (2 * A_poly * y + B_poly) ^ 2 + x ^ 3 * (x - 1) ^ 2 * diff_x) := by
        dsimp only [A_poly, B_poly, diff_x, Q, P, D, u_num]
        ring
      have hrhs_nonneg :
          0 ≤ 72 * y ^ 2 *
            (4 * A_poly * ((3 / 2) * (4 * y ^ 2 - 3 * x * y) ^ 2 +
                18 * x * (2 * y ^ 2 + (2 - 3 * x) * y + x * (x - 1)) ^ 2) +
              (2 * A_poly * y + B_poly) ^ 2 + x ^ 3 * (x - 1) ^ 2 * diff_x) := by
        dsimp only [diff_x]
        positivity
      nlinarith
    have hsim_le_u : z * (12 - 12 * z + z ^ 2) / (6 * (1 - z) * (2 - z)) ≤ u := by
      have hlhs : z * (12 - 12 * z + z ^ 2) / (6 * (1 - z) * (2 - z)) =
          P * (12 * Q ^ 2 - 12 * P * Q + P ^ 2) / (6 * Q * (Q - P) * (2 * Q - P)) := by
        rw [h1z, h2z]
        dsimp only [z]
        have hQne : Q ≠ 0 := hQ.ne'
        have hQPne : Q - P ≠ 0 := hQP.ne'
        have h2QPne : 2 * Q - P ≠ 0 := h2QP.ne'
        field_simp
      have hrhs : u = 6 * x * u_num * (Q - P) * (2 * Q - P) /
          (6 * Q * (Q - P) * (2 * Q - P)) := by
        have hden : 6 * x * (Q - P) * (2 * Q - P) ≠ 0 := by positivity
        calc u = u_num / D := rfl
          _ = u_num * (6 * x * (Q - P) * (2 * Q - P)) /
                (D * (6 * x * (Q - P) * (2 * Q - P))) := (mul_div_mul_right u_num D hden).symm
          _ = 6 * x * u_num * (Q - P) * (2 * Q - P) /
                (6 * Q * (Q - P) * (2 * Q - P)) := by
              rw [show Q = x * D from rfl]; ring
      rw [hlhs, hrhs]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hlog_le_u : -Real.log (1 - z) ≤ u :=
      (neg_log_one_sub_le_simpson hz0 hz1).trans hsim_le_u
    have hexp_le : Real.exp (-u) ≤ 1 - z := by
      have : -u ≤ Real.log (1 - z) := by linarith
      calc Real.exp (-u) ≤ Real.exp (Real.log (1 - z)) := Real.exp_le_exp.mpr this
        _ = 1 - z := Real.exp_log h1z_pos
    have hmul : x * (Real.exp (-u) - 1) ≤ -x * z := by nlinarith
    have hxz : x * z = P / D := by
      dsimp only [z, Q]
      have hxne : x ≠ 0 := hx.ne'
      have hDne : D ≠ 0 := hD.ne'
      field_simp
    linarith

private noncomputable def massartExp (n : ℕ) (ε : ℝ) (k : ℕ) (r : ℝ) : ℝ :=
  Real.exp (-(6 * (n : ℝ) * ε * (r + ε - (k : ℝ) / n)) / (2 * r + (k : ℝ) / n))

private noncomputable def massartPhi (n : ℕ) (ε : ℝ) (k : ℕ) (r : ℝ) : ℝ :=
  if r ≤ (k : ℝ) / n - ε then 1 else massartExp n ε k r

private lemma massartExp_pos (n : ℕ) (ε : ℝ) (k : ℕ) (r : ℝ) : 0 < massartExp n ε k r :=
  Real.exp_pos _

private lemma massartPhi_pos (n : ℕ) (ε : ℝ) (k : ℕ) (r : ℝ) : 0 < massartPhi n ε k r := by
  unfold massartPhi
  split_ifs
  · exact zero_lt_one
  · exact massartExp_pos n ε k r

private lemma massartExp_eq_one_at_hit (n : ℕ) (ε : ℝ) (k : ℕ) :
    massartExp n ε k ((k : ℝ) / n - ε) = 1 := by
  unfold massartExp
  have hnum : (k : ℝ) / n - ε + ε - (k : ℝ) / n = 0 := by ring
  rw [hnum, mul_zero, neg_zero, zero_div, Real.exp_zero]

private lemma massartExp_self_one {n : ℕ} (hn : 0 < n) (ε : ℝ) :
    massartExp n ε n 1 = Real.exp (-2 * (n : ℝ) * ε ^ 2) := by
  unfold massartExp
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  congr 1
  field_simp
  ring

private lemma hasDerivAt_pow_mul_massartExp {n : ℕ} (hn : 0 < n) {ε : ℝ} {k : ℕ} (hk : 1 ≤ k)
    {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt (fun t ↦ t ^ k * massartExp n ε k t)
      (r ^ (k - 1) * massartExp n ε k r *
        ((k : ℝ) - 6 * (n : ℝ) * ε * r * (3 * ((k : ℝ) / n) - 2 * ε) /
          (2 * r + (k : ℝ) / n) ^ 2)) r := by
  set p : ℝ := (k : ℝ) / n
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hp_pos : 0 < p := div_pos hk_pos hn_pos
  have hden_pos : 0 < 2 * r + p := by linarith
  have hnum_d : HasDerivAt (fun t ↦ -(6 * (n : ℝ) * ε * (t + ε - p)))
      (-(6 * (n : ℝ) * ε)) r := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t + ε - p) 1 r :=
      ((hasDerivAt_id r).add_const ε).sub_const p
    simpa using (h1.const_mul (6 * (n : ℝ) * ε)).fun_neg
  have hden_d : HasDerivAt (fun t ↦ 2 * t + p) 2 r := by
    simpa using ((hasDerivAt_id r).const_mul 2).add_const p
  have hq_d := hnum_d.fun_div hden_d hden_pos.ne'
  have hq_val :
      (-(6 * (n : ℝ) * ε) * (2 * r + p) - -(6 * (n : ℝ) * ε * (r + ε - p)) * 2) /
          (2 * r + p) ^ 2 =
        -(6 * (n : ℝ) * ε * (3 * p - 2 * ε) / (2 * r + p) ^ 2) := by
    field_simp
    ring
  rw [hq_val] at hq_d
  have hexp_d : HasDerivAt (massartExp n ε k)
      (massartExp n ε k r * -(6 * (n : ℝ) * ε * (3 * p - 2 * ε) / (2 * r + p) ^ 2)) r := by
    unfold massartExp
    simpa only [p, neg_div] using hq_d.exp
  have hpow_d : HasDerivAt (fun t : ℝ ↦ t ^ k) ((k : ℝ) * r ^ (k - 1)) r :=
    hasDerivAt_pow k r
  have hprod := hpow_d.fun_mul hexp_d
  convert hprod using 1
  have hrk : r ^ k = r ^ (k - 1) * r := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
  rw [hrk]
  ring

private lemma massart_deriv_ge {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) {k : ℕ} (hk : 1 ≤ k)
    {r : ℝ} (hr : 0 < r) :
    ((k : ℝ) * r ^ (k - 1)) * massartExp n ε (k - 1) r ≤
      r ^ (k - 1) * massartExp n ε k r *
        ((k : ℝ) - 6 * (n : ℝ) * ε * r * (3 * ((k : ℝ) / n) - 2 * ε) /
          (2 * r + (k : ℝ) / n) ^ 2) := by
  set p : ℝ := (k : ℝ) / n
  set q : ℝ := ((k - 1 : ℕ) : ℝ) / n
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hp_pos : 0 < p := div_pos hk_pos hn_pos
  have hq_nonneg : 0 ≤ q := div_nonneg (Nat.cast_nonneg _) hn_pos.le
  have hpq : p - q = 1 / (n : ℝ) := by
    dsimp only [p, q]
    rw [Nat.cast_sub hk, Nat.cast_one]
    ring
  have hden_p : 0 < 2 * r + p := by linarith
  have hden_q : 0 < 2 * r + q := by linarith
  have hden_le : 2 * r + q ≤ 2 * r + p := by
    have : 0 ≤ p - q := by rw [hpq]; positivity
    linarith
  have hdiff_exp :
      -(6 * (n : ℝ) * ε * (r + ε - q)) / (2 * r + q) -
          (-(6 * (n : ℝ) * ε * (r + ε - p)) / (2 * r + p)) ≤
        -(6 * ε * (3 * r + ε) / (2 * r + p) ^ 2) := by
    have hstep1 :
        -(6 * (n : ℝ) * ε * (r + ε - q)) / (2 * r + q) -
            (-(6 * (n : ℝ) * ε * (r + ε - p)) / (2 * r + p)) =
          -(6 * (n : ℝ) * ε * (p - q) * (3 * r + ε) / ((2 * r + p) * (2 * r + q))) := by
      have hp' : 2 * r + p ≠ 0 := hden_p.ne'
      have hq' : 2 * r + q ≠ 0 := hden_q.ne'
      field_simp
      ring
    rw [hstep1, hpq]
    have hcancel :
        -(6 * (n : ℝ) * ε * (1 / (n : ℝ)) * (3 * r + ε) / ((2 * r + p) * (2 * r + q))) =
          -(6 * ε * (3 * r + ε) / ((2 * r + p) * (2 * r + q))) := by
      have hn' : (n : ℝ) ≠ 0 := hn_pos.ne'
      have hp' : 2 * r + p ≠ 0 := hden_p.ne'
      have hq' : 2 * r + q ≠ 0 := hden_q.ne'
      field_simp
    rw [hcancel, neg_le_neg_iff]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_left hden_le hden_p.le
  have hratio : massartExp n ε (k - 1) r / massartExp n ε k r ≤
      Real.exp (-(6 * ε * (3 * r + ε) / (2 * r + p) ^ 2)) := by
    unfold massartExp
    rw [← Real.exp_sub]
    exact Real.exp_le_exp.mpr hdiff_exp
  have hgen := massart_generator_ineq (x := p / r) (y := ε / r)
    (div_pos hp_pos hr) (div_pos hε hr)
  have hu_eq : 6 * (ε / r) * (3 + ε / r) / (2 + p / r) ^ 2 =
      6 * ε * (3 * r + ε) / (2 * r + p) ^ 2 := by
    have hr' : r ≠ 0 := hr.ne'
    have hden' : 2 * r + p ≠ 0 := hden_p.ne'
    field_simp
  have hA_eq : 6 * (ε / r) * (3 * (p / r) - 2 * (ε / r)) / (2 + p / r) ^ 2 =
      6 * ε * (3 * p - 2 * ε) / (2 * r + p) ^ 2 := by
    have hr' : r ≠ 0 := hr.ne'
    have hden' : 2 * r + p ≠ 0 := hden_p.ne'
    field_simp
  rw [hu_eq, hA_eq] at hgen
  have hgen_mul :
      6 * (n : ℝ) * ε * r * (3 * p - 2 * ε) / (2 * r + p) ^ 2 +
        (k : ℝ) * (Real.exp (-(6 * ε * (3 * r + ε) / (2 * r + p) ^ 2)) - 1) ≤ 0 := by
    have hnr : 0 < (n : ℝ) * r := mul_pos hn_pos hr
    have hscaled := mul_nonpos_of_nonneg_of_nonpos hnr.le hgen
    have hlhs :
        (n : ℝ) * r * (6 * ε * (3 * p - 2 * ε) / (2 * r + p) ^ 2 +
            p / r * (Real.exp (-(6 * ε * (3 * r + ε) / (2 * r + p) ^ 2)) - 1)) =
          6 * (n : ℝ) * ε * r * (3 * p - 2 * ε) / (2 * r + p) ^ 2 +
            (k : ℝ) * (Real.exp (-(6 * ε * (3 * r + ε) / (2 * r + p) ^ 2)) - 1) := by
      dsimp only [p]
      have hn' : (n : ℝ) ≠ 0 := hn_pos.ne'
      have hr' : r ≠ 0 := hr.ne'
      field_simp
    linarith
  have hstep : (k : ℝ) * (massartExp n ε (k - 1) r / massartExp n ε k r) ≤
      (k : ℝ) - 6 * (n : ℝ) * ε * r * (3 * p - 2 * ε) / (2 * r + p) ^ 2 := by
    have hk_rat : (k : ℝ) * (massartExp n ε (k - 1) r / massartExp n ε k r) ≤
        (k : ℝ) * Real.exp (-(6 * ε * (3 * r + ε) / (2 * r + p) ^ 2)) :=
      mul_le_mul_of_nonneg_left hratio hk_pos.le
    linarith
  have hm_pos : 0 < r ^ (k - 1) * massartExp n ε k r :=
    mul_pos (pow_pos hr _) (massartExp_pos n ε k r)
  have hfinal := mul_le_mul_of_nonneg_left hstep hm_pos.le
  have hlhs_eq :
      r ^ (k - 1) * massartExp n ε k r *
          ((k : ℝ) * (massartExp n ε (k - 1) r / massartExp n ε k r)) =
        (k : ℝ) * r ^ (k - 1) * massartExp n ε (k - 1) r := by
    have hne : massartExp n ε k r ≠ 0 := (massartExp_pos n ε k r).ne'
    field_simp
  linarith

private def massartEvent (n : ℕ) (ε : ℝ) (k : ℕ) (s : ℝ) : Set (Fin k → ℝ) :=
  {v | (∀ i, v i ∈ Set.Ioo 0 s) ∧
    ∃ j : Fin k, ((Finset.univ.filter fun i ↦ v i ≤ v j).card : ℝ) / (n : ℝ) - v j > ε}

private lemma measurableSet_massartEvent (n : ℕ) (ε : ℝ) (k : ℕ) (s : ℝ) :
    MeasurableSet (massartEvent n ε k s) := by
  have heq_set : massartEvent n ε k s =
      (Set.univ.pi fun _ : Fin k ↦ Set.Ioo (0 : ℝ) s) ∩
        ⋃ j : Fin k, {v : Fin k → ℝ |
          ε < ((Finset.univ.filter fun i ↦ v i ≤ v j).card : ℝ) / (n : ℝ) - v j} := by
    ext v
    simp only [massartEvent, Set.mem_inter_iff, Set.mem_univ_pi, Set.mem_iUnion,
      Set.mem_ofPred_eq, gt_iff_lt]
  rw [heq_set]
  refine (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).inter ?_
  refine MeasurableSet.iUnion fun j ↦ ?_
  have hcard_meas : Measurable fun v : Fin k → ℝ ↦
      ((Finset.univ.filter fun i ↦ v i ≤ v j).card : ℝ) := by
    have heq : (fun v : Fin k → ℝ ↦ ((Finset.univ.filter fun i ↦ v i ≤ v j).card : ℝ)) =
        fun v ↦
          ∑ i : Fin k, ({w : Fin k → ℝ | w i ≤ w j}).indicator
            (1 : (Fin k → ℝ) → ℝ) v := by
      ext v
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases h : v i ≤ v j <;> simp [h]
    rw [heq]
    refine Finset.measurable_sum _ fun i _ ↦ ?_
    exact measurable_one.indicator (measurableSet_le (measurable_pi_apply i)
      (measurable_pi_apply j))
  exact measurableSet_lt measurable_const
    ((hcard_meas.div_const (n : ℝ)).sub (measurable_pi_apply j))

private noncomputable def massartVol (n : ℕ) (ε : ℝ) (k : ℕ) (s : ℝ) : ℝ :=
  (Measure.pi fun _ : Fin k ↦ (volume : Measure ℝ)).real (massartEvent n ε k s)

private lemma massartVol_zero (n : ℕ) (ε : ℝ) (s : ℝ) : massartVol n ε 0 s = 0 := by
  have hempty : massartEvent n ε 0 s = ∅ := by
    ext v
    simp only [massartEvent, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    rintro _ ⟨j, _⟩
    exact Fin.elim0 j
  simp [massartVol, hempty]

private lemma massartEvent_subset_box (n : ℕ) (ε : ℝ) (k : ℕ) (s : ℝ) :
    massartEvent n ε k s ⊆ Set.univ.pi fun _ : Fin k ↦ Set.Ioo (0 : ℝ) s :=
  fun _ hv i _ ↦ hv.1 i

private lemma massartVol_le_pow (n : ℕ) (ε : ℝ) (k : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    massartVol n ε k s ≤ s ^ k := by
  have hbox_meas :
      (Measure.pi fun _ : Fin k ↦ (volume : Measure ℝ))
        (Set.univ.pi fun _ : Fin k ↦ Set.Ioo (0 : ℝ) s) = ENNReal.ofReal (s ^ k) := by
    rw [Measure.pi_pi]
    simp only [Real.volume_Ioo, sub_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.ofReal_pow hs]
  have hbox_ne :
      (Measure.pi fun _ : Fin k ↦ (volume : Measure ℝ))
        (Set.univ.pi fun _ : Fin k ↦ Set.Ioo (0 : ℝ) s) ≠ ⊤ := by
    rw [hbox_meas]; exact ENNReal.ofReal_ne_top
  calc massartVol n ε k s
      ≤ (Measure.pi fun _ : Fin k ↦ (volume : Measure ℝ)).real
          (Set.univ.pi fun _ : Fin k ↦ Set.Ioo (0 : ℝ) s) :=
        measureReal_mono (massartEvent_subset_box n ε k s) hbox_ne
    _ = s ^ k := by
        rw [measureReal_def, hbox_meas, ENNReal.toReal_ofReal (pow_nonneg hs k)]

private lemma massartVol_nonneg (n : ℕ) (ε : ℝ) (k : ℕ) (s : ℝ) : 0 ≤ massartVol n ε k s :=
  measureReal_nonneg

private lemma massartVol_mono (n : ℕ) (ε : ℝ) (k : ℕ) : Monotone (massartVol n ε k) := by
  intro s₁ s₂ hle
  rcases le_or_gt s₂ 0 with hs₂ | hs₂
  · have h1 : massartEvent n ε k s₁ = ∅ := by
      ext v
      simp only [massartEvent, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hv ⟨j, _⟩
      have := hv j
      linarith [this.1, this.2]
    simp [massartVol, h1, measureReal_nonneg]
  · have hsub : massartEvent n ε k s₁ ⊆ massartEvent n ε k s₂ := fun v hv ↦
      ⟨fun i ↦ ⟨(hv.1 i).1, (hv.1 i).2.trans_le hle⟩, hv.2⟩
    have hfin : (Measure.pi fun _ : Fin k ↦ (volume : Measure ℝ)) (massartEvent n ε k s₂) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (measure_mono (massartEvent_subset_box n ε k s₂))
      rw [Measure.pi_pi]
      simp only [Real.volume_Ioo, sub_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
    exact measureReal_mono hsub hfin

private lemma measure_pi_eq_coord_zero {k : ℕ} {i j : Fin (k + 1)} (hij : i ≠ j) :
    (Measure.pi fun _ : Fin (k + 1) ↦ (volume : Measure ℝ)) {v | v i = v j} = 0 := by
  obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hij.symm
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) i
  have hmp :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ (volume : Measure ℝ)) i).symm
  have hmeas : MeasurableSet {v : Fin (k + 1) → ℝ | v i = v j} :=
    measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)
  rw [← hmp.map_eq, Measure.map_apply e.symm.measurable hmeas,
    Measure.prod_apply_symm (e.symm.measurable hmeas)]
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  refine Eventually.of_forall fun w ↦ ?_
  have hset : (fun r ↦ (r, w)) ⁻¹' (e.symm ⁻¹' {v | v i = v j}) = {w j'} := by
    ext r
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff, e,
      MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply]
    rw [← hj', Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  change (volume : Measure ℝ) ((fun r ↦ (r, w)) ⁻¹' (e.symm ⁻¹' {v | v i = v j})) = 0
  rw [hset, Real.volume_singleton]

private lemma massartVol_succ_eq (n : ℕ) (ε : ℝ) (k : ℕ) {s : ℝ}
    (hs : max 0 (((k + 1 : ℕ) : ℝ) / n - ε) < s) :
    massartVol n ε (k + 1) s =
      (max 0 (((k + 1 : ℕ) : ℝ) / n - ε)) ^ (k + 1) +
        ∫ r in (max 0 (((k + 1 : ℕ) : ℝ) / n - ε))..s,
          ((k + 1 : ℕ) : ℝ) * massartVol n ε k r := by
  set a : ℝ := max 0 (((k + 1 : ℕ) : ℝ) / n - ε)
  have ha0 : 0 ≤ a := le_max_left _ _
  have hs0 : 0 < s := ha0.trans_lt hs
  let μkp1 := Measure.pi fun _ : Fin (k + 1) ↦ (volume : Measure ℝ)
  let μk := Measure.pi fun _ : Fin k ↦ (volume : Measure ℝ)
  let E := massartEvent n ε (k + 1) s
  let cone : Fin (k + 1) → Set (Fin (k + 1) → ℝ) := fun j ↦ {v | ∀ i, i ≠ j → v i < v j}
  let ties : Set (Fin (k + 1) → ℝ) :=
    ⋃ p : {p : Fin (k + 1) × Fin (k + 1) // p.1 ≠ p.2},
      {v : Fin (k + 1) → ℝ | v p.val.1 = v p.val.2}
  have hties_zero : μkp1 ties = 0 :=
    measure_iUnion_null fun p ↦ measure_pi_eq_coord_zero p.property
  have hcone_meas (j : Fin (k + 1)) : MeasurableSet (cone j) := by
    have heq : cone j =
        ⋂ (i : Fin (k + 1)), if i = j then Set.univ else {v | v i < v j} := by
      ext v
      simp only [cone, Set.mem_ofPred_eq, Set.mem_iInter]
      constructor
      · intro hv i; split_ifs with h <;> [trivial; exact hv i h]
      · intro hv i hij; simpa [hij] using hv i
    rw [heq]
    refine MeasurableSet.iInter fun i ↦ ?_
    split_ifs
    · exact MeasurableSet.univ
    · exact measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)
  have hcone_disj : Pairwise fun j₁ j₂ ↦ Disjoint (cone j₁ ∩ E) (cone j₂ ∩ E) := by
    intro j₁ j₂ hne
    refine Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
    exact lt_asymm (hv₁.1 j₂ hne.symm) (hv₂.1 j₁ hne)
  have hae_eq : (E : Set (Fin (k + 1) → ℝ)) =ᵐ[μkp1] ⋃ j : Fin (k + 1), cone j ∩ E := by
    have hnot_ties : ∀ᵐ v ∂μkp1, v ∉ ties := by
      rw [ae_iff]; simpa using hties_zero
    filter_upwards [hnot_ties] with v hv
    simp only [Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro hvE
      obtain ⟨j, -, hjmax⟩ := Finset.exists_max_image Finset.univ v Finset.univ_nonempty
      refine ⟨j, fun i hij ↦ lt_of_le_of_ne (hjmax i (Finset.mem_univ i)) fun heq ↦ hv ?_, hvE⟩
      exact Set.mem_iUnion.mpr ⟨⟨(i, j), hij⟩, heq⟩
    · rintro ⟨_, _, hvE⟩; exact hvE
  have hE_meas : μkp1 E = ∑ j : Fin (k + 1), μkp1 (cone j ∩ E) := by
    rw [measure_congr hae_eq,
      measure_iUnion hcone_disj fun j ↦ (hcone_meas j).inter (measurableSet_massartEvent _ _ _ _),
      tsum_fintype]
  let sliceFun : ℝ → ℝ := fun r ↦
    if r ∈ Set.Ioo 0 s then (if r < a then r ^ k else massartVol n ε k r) else 0
  have hslice_meas : Measurable sliceFun := by
    have hm1 : Measurable (fun r : ℝ ↦ r ^ k) := measurable_id.pow_const k
    have hm2 : Measurable (massartVol n ε k) := (massartVol_mono n ε k).measurable
    exact (Measurable.ite (measurableSet_Iio (a := a)) hm1 hm2).ite measurableSet_Ioo
      measurable_const
  have hslice_nonneg : ∀ r, 0 ≤ sliceFun r := by
    intro r
    dsimp only [sliceFun]
    split_ifs with h1 h2
    · exact pow_nonneg h1.1.le k
    · exact massartVol_nonneg n ε k r
    · exact le_rfl
  have hcone_eval (j : Fin (k + 1)) :
      μkp1 (cone j ∩ E) = ∫⁻ r, ENNReal.ofReal (sliceFun r) ∂volume := by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) j
    have hmp :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ (volume : Measure ℝ)) j).symm
    have hS : MeasurableSet (cone j ∩ E) :=
      (hcone_meas j).inter (measurableSet_massartEvent n ε (k + 1) s)
    dsimp only [μkp1]
    rw [← hmp.map_eq, Measure.map_apply e.symm.measurable hS,
      Measure.prod_apply (e.symm.measurable hS)]
    refine lintegral_congr fun r ↦ ?_
    dsimp only [sliceFun]
    split_ifs with hr1 hr2
    · have hfiber : Prod.mk r ⁻¹' (e.symm ⁻¹' (cone j ∩ E)) =
          Set.univ.pi fun _ : Fin k ↦ Set.Ioo (0 : ℝ) r := by
        ext w
        simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_univ_pi, Set.mem_Ioo,
          e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply]
        constructor
        · rintro ⟨hcone, hE⟩ m
          refine ⟨by simpa [Fin.insertNth_apply_succAbove] using (hE.1 (j.succAbove m)).1, ?_⟩
          have := hcone (j.succAbove m) (j.succAbove_ne m)
          simpa [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] using this
        · intro hw
          let g : Fin (k + 1) → ℝ := Fin.insertNth (α := fun _ ↦ ℝ) j r w
          have hcone : g ∈ cone j := by
            intro i hij
            obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hij
            simpa [g, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] using (hw m).2
          refine ⟨hcone, ?_, ?_⟩
          · intro i
            refine Fin.succAboveCases (α := fun i ↦ g i ∈ Set.Ioo 0 s) j ?_ ?_ i
            · simpa [g, Fin.insertNth_apply_same] using hr1
            · intro m
              simpa [g, Fin.insertNth_apply_succAbove] using
                Set.mem_Ioo.mpr ⟨(hw m).1, (hw m).2.trans hr1.2⟩
          · refine ⟨j, ?_⟩
            have hfilt :
                Finset.univ.filter (fun i : Fin (k + 1) ↦ g i ≤ g j) = Finset.univ := by
              refine Finset.filter_true_of_mem fun i _ ↦ ?_
              by_cases hij : i = j
              · subst hij; exact le_rfl
              · exact (hcone i hij).le
            rw [hfilt, Finset.card_univ, Fintype.card_fin]
            change ((k + 1 : ℕ) : ℝ) / n - g j > ε
            rw [show g j = r from by
              dsimp only [g]; exact Fin.insertNth_apply_same (α := fun _ ↦ ℝ) j r w]
            have hra : r < ((k + 1 : ℕ) : ℝ) / n - ε := by
              have hmax : a = ((k + 1 : ℕ) : ℝ) / n - ε :=
                max_eq_right (by
                  by_contra hlt
                  push Not at hlt
                  have : a = 0 := max_eq_left hlt.le
                  linarith [hr1.1])
              rwa [← hmax]
            linarith
      rw [hfiber, Measure.pi_pi]
      simp only [Real.volume_Ioo, sub_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ENNReal.ofReal_pow hr1.1.le]
    · have hfiber : Prod.mk r ⁻¹' (e.symm ⁻¹' (cone j ∩ E)) = massartEvent n ε k r := by
        ext w
        simp only [Set.mem_preimage, Set.mem_inter_iff, e,
          MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply]
        have hrge : ((k + 1 : ℕ) : ℝ) / n - ε ≤ r := (le_max_right _ _).trans (not_lt.mp hr2)
        let g : Fin (k + 1) → ℝ := Fin.insertNth (α := fun _ ↦ ℝ) j r w
        have hcard_eq (l' : Fin k) (hlr : w l' < r) :
            (Finset.univ.filter fun i : Fin (k + 1) ↦ g i ≤ g (j.succAbove l')).card =
              (Finset.univ.filter fun m : Fin k ↦ w m ≤ w l').card := by
          have hmap :
              Finset.univ.filter (fun i : Fin (k + 1) ↦ g i ≤ g (j.succAbove l')) =
                (Finset.univ.filter fun m : Fin k ↦ w m ≤ w l').map
                  (Fin.succAboveEmb j) := by
            ext i
            refine Fin.succAboveCases
              (α := fun i ↦
                i ∈ Finset.univ.filter (fun i ↦ g i ≤ g (j.succAbove l')) ↔
                  i ∈ (Finset.univ.filter fun m : Fin k ↦ w m ≤ w l').map
                    (Fin.succAboveEmb j))
              j ?_ ?_ i
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
                Fin.succAboveEmb_apply, g, Fin.insertNth_apply_same,
                Fin.insertNth_apply_succAbove]
              constructor
              · intro hle; exact absurd hle (not_le.mpr hlr)
              · rintro ⟨m, _, hm⟩; exact absurd hm (j.succAbove_ne m)
            · intro m
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
                Fin.succAboveEmb_apply, g, Fin.insertNth_apply_succAbove]
              constructor
              · intro hm; exact ⟨m, hm, rfl⟩
              · rintro ⟨m', hm', heq⟩
                exact (Fin.succAbove_right_injective heq) ▸ hm'
          rw [hmap, Finset.card_map]
        constructor
        · rintro ⟨hcone, hE⟩
          have hw_box : ∀ m : Fin k, w m ∈ Set.Ioo 0 r := fun m ↦
            ⟨by simpa [Fin.insertNth_apply_succAbove] using (hE.1 (j.succAbove m)).1,
              by simpa [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] using
                hcone (j.succAbove m) (j.succAbove_ne m)⟩
          refine ⟨hw_box, ?_⟩
          obtain ⟨l, hl⟩ := hE.2
          by_cases hlj : l = j
          · have hcard_le :
                ((Finset.univ.filter fun i : Fin (k + 1) ↦ g i ≤ g l).card : ℝ) ≤
                  (k + 1 : ℕ) := by
              exact_mod_cast (Finset.card_filter_le _ _).trans_eq
                (by simp : (Finset.univ : Finset (Fin (k + 1))).card = k + 1)
            change ((Finset.univ.filter fun i : Fin (k + 1) ↦ g i ≤ g l).card : ℝ) / n - g l > ε
              at hl
            have hgl : g l = r := by
              rw [hlj]; dsimp only [g]; exact Fin.insertNth_apply_same (α := fun _ ↦ ℝ) j r w
            rw [hgl] at hl hcard_le
            have : ((Finset.univ.filter fun i : Fin (k + 1) ↦ g i ≤ r).card : ℝ) / n ≤
                ((k + 1 : ℕ) : ℝ) / n :=
              div_le_div_of_nonneg_right hcard_le (Nat.cast_nonneg n)
            linarith
          · obtain ⟨l', rfl⟩ := Fin.exists_succAbove_eq hlj
            refine ⟨l', ?_⟩
            have hce := hcard_eq l' (hw_box l').2
            change ((Finset.univ.filter fun i : Fin (k + 1) ↦
                g i ≤ g (j.succAbove l')).card : ℝ) / n - g (j.succAbove l') > ε at hl
            have hgs : g (j.succAbove l') = w l' := by
              dsimp only [g]; exact Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ) j r w l'
            rw [hce, hgs] at hl
            exact hl
        · intro hw
          have hcone : g ∈ cone j := by
            intro i hij
            obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hij
            simpa [g, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] using (hw.1 m).2
          refine ⟨hcone, ?_, ?_⟩
          · intro i
            refine Fin.succAboveCases (α := fun i ↦ g i ∈ Set.Ioo 0 s) j ?_ ?_ i
            · simpa [g, Fin.insertNth_apply_same] using hr1
            · intro m
              simpa [g, Fin.insertNth_apply_succAbove] using
                Set.mem_Ioo.mpr ⟨(hw.1 m).1, (hw.1 m).2.trans hr1.2⟩
          · obtain ⟨l', hl'⟩ := hw.2
            refine ⟨j.succAbove l', ?_⟩
            have hce := hcard_eq l' (hw.1 l').2
            change ((Finset.univ.filter fun i : Fin (k + 1) ↦
                g i ≤ g (j.succAbove l')).card : ℝ) / n - g (j.succAbove l') > ε
            have hgs : g (j.succAbove l') = w l' := by
              dsimp only [g]; exact Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ) j r w l'
            rw [hce, hgs]
            exact hl'
      rw [hfiber]
      have hfin : μk (massartEvent n ε k r) ≠ ⊤ := by
        refine ne_top_of_le_ne_top ?_ (measure_mono (massartEvent_subset_box n ε k r))
        rw [Measure.pi_pi]
        simp only [Real.volume_Ioo, sub_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
      rw [massartVol, measureReal_def, ENNReal.ofReal_toReal hfin]
    · have hfiber : Prod.mk r ⁻¹' (e.symm ⁻¹' (cone j ∩ E)) = ∅ := by
        ext w
        simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false,
          e, MeasurableEquiv.piFinSuccAbove_symm_apply]
        rintro ⟨_, hE⟩
        exact hr1 (by simpa using hE.1 j)
      rw [hfiber, measure_empty, ENNReal.ofReal_zero]
  have hslice_int : Integrable sliceFun volume := by
    have hbd : ∀ r, ‖sliceFun r‖ ≤ (Set.Ioo (0 : ℝ) s).indicator (fun _ ↦ s ^ k) r := by
      intro r
      rw [Real.norm_of_nonneg (hslice_nonneg r)]
      dsimp only [sliceFun]
      rw [Set.indicator_apply]
      split_ifs with h1 h2
      · exact pow_le_pow_left₀ h1.1.le h1.2.le k
      · exact (massartVol_le_pow n ε k h1.1.le).trans (pow_le_pow_left₀ h1.1.le h1.2.le k)
      · exact le_rfl
    have hdom : Integrable ((Set.Ioo (0 : ℝ) s).indicator (fun _ ↦ s ^ k)) volume :=
      (integrableOn_const
        (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)).integrable_indicator
        measurableSet_Ioo
    exact hdom.mono' hslice_meas.aestronglyMeasurable (Eventually.of_forall hbd)
  have hlint_toReal :
      (∫⁻ r, ENNReal.ofReal (sliceFun r) ∂volume).toReal = ∫ r, sliceFun r ∂volume :=
    (integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hslice_nonneg)
      hslice_meas.aestronglyMeasurable).symm
  have hvol_eq : massartVol n ε (k + 1) s = ((k + 1 : ℕ) : ℝ) * ∫ r, sliceFun r ∂volume := by
    rw [massartVol, measureReal_def, hE_meas]
    simp_rw [hcone_eval, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ENNReal.toReal_mul, ENNReal.toReal_natCast, hlint_toReal]
  have hint_split :
      ∫ r, sliceFun r ∂volume =
        (∫ r in (0 : ℝ)..a, r ^ k) + ∫ r in a..s, massartVol n ε k r := by
    have hsupp : ∫ r, sliceFun r ∂volume = ∫ r in Set.Ioo (0 : ℝ) s, sliceFun r := by
      rw [← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
      rw [Set.indicator_apply]
      split_ifs with h
      · rfl
      · dsimp only [sliceFun]; rw [ite_eq_right (fun hbad ↦ absurd hbad h)]
    rw [hsupp, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs0.le]
    have h_int_0a : IntervalIntegrable sliceFun volume 0 a := hslice_int.intervalIntegrable
    have h_int_as : IntervalIntegrable sliceFun volume a s := hslice_int.intervalIntegrable
    rw [← intervalIntegral.integral_add_adjacent_intervals h_int_0a h_int_as]
    congr 1
    · refine intervalIntegral.integral_congr_ae ?_
      have ha_ae : ∀ᵐ r ∂volume, r ≠ a := ae_iff.mpr (by simp)
      filter_upwards [ha_ae] with r hra hr
      rw [Set.uIoc_of_le ha0] at hr
      have hr_oo : r ∈ Set.Ioo 0 s := ⟨hr.1, hr.2.trans_lt hs⟩
      have hr_lt : r < a := lt_of_le_of_ne hr.2 hra
      dsimp only [sliceFun]
      rw [ite_eq_left hr_oo, ite_eq_left hr_lt]
    · refine intervalIntegral.integral_congr_ae ?_
      have hs_ae : ∀ᵐ r ∂volume, r ≠ s := ae_iff.mpr (by simp)
      filter_upwards [hs_ae] with r hrs hr
      rw [Set.uIoc_of_le hs.le] at hr
      have hr_oo : r ∈ Set.Ioo 0 s := ⟨ha0.trans_lt hr.1, lt_of_le_of_ne hr.2 hrs⟩
      have hr_not : ¬(r < a) := not_lt.mpr hr.1.le
      dsimp only [sliceFun]
      rw [ite_eq_left hr_oo, ite_eq_right (fun hbad ↦ absurd hbad hr_not)]
  have hpow_int : ((k + 1 : ℕ) : ℝ) * (∫ r in (0 : ℝ)..a, r ^ k) = a ^ (k + 1) := by
    rw [← intervalIntegral.integral_const_mul]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun r : ℝ ↦ r ^ (k + 1)) (f' := fun r : ℝ ↦ ((k + 1 : ℕ) : ℝ) * r ^ k)
      (fun r _ ↦ by simpa using hasDerivAt_pow (k + 1) r)
      (Continuous.intervalIntegrable (by fun_prop) 0 a)
    rw [hftc, zero_pow (Nat.succ_ne_zero k), sub_zero]
  rw [hvol_eq, hint_split, mul_add, hpow_int, intervalIntegral.integral_const_mul]

private lemma volume_massartEvent_le {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) :
    ∀ k : ℕ, ∀ s : ℝ, 0 < s → massartVol n ε k s ≤ s ^ k * massartPhi n ε k s := by
  intro k
  induction k with
  | zero =>
    intro s _
    rw [massartVol_zero, pow_zero, one_mul]
    exact (massartPhi_pos n ε 0 s).le
  | succ k ih =>
    intro s hs
    set a : ℝ := max 0 (((k + 1 : ℕ) : ℝ) / n - ε)
    by_cases hsa : s ≤ a
    · have hle_hit : s ≤ ((k + 1 : ℕ) : ℝ) / n - ε := by
        have ha_eq : a = ((k + 1 : ℕ) : ℝ) / n - ε := by
          dsimp only [a]
          exact max_eq_right (by
            by_contra hlt; push Not at hlt
            have h0 : a = 0 := max_eq_left hlt.le
            linarith)
        linarith
      rw [massartPhi, ite_eq_left hle_hit, mul_one]
      exact massartVol_le_pow n ε (k + 1) hs.le
    · push Not at hsa
      have hgt_hit : ¬(s ≤ ((k + 1 : ℕ) : ℝ) / n - ε) :=
        not_le.mpr ((le_max_right _ _).trans_lt hsa)
      rw [massartPhi, ite_eq_right (fun hbad ↦ absurd hbad hgt_hit), massartVol_succ_eq n ε k hsa]
      cases k with
      | zero =>
        change a ^ 1 + ∫ r in a..s, ((1 : ℕ) : ℝ) * massartVol n ε 0 r ≤
          s ^ 1 * massartExp n ε 1 s
        simp only [pow_one, massartVol_zero, mul_zero, intervalIntegral.integral_zero, add_zero]
        by_cases ha0 : a = 0
        · rw [ha0]
          exact mul_nonneg hs.le (massartExp_pos n ε 1 s).le
        · have ha_pos : 0 < a := lt_of_le_of_ne (le_max_left _ _) (Ne.symm ha0)
          have ha_eq : a = ((1 : ℕ) : ℝ) / n - ε :=
            max_eq_right (by
              by_contra hlt; push Not at hlt
              exact ha0 (max_eq_left hlt.le))
          have hfa : a * massartExp n ε 1 a = a := by
            have hhit : massartExp n ε 1 a = 1 := by
              rw [ha_eq]
              exact massartExp_eq_one_at_hit n ε 1
            rw [hhit, mul_one]
          let f' : ℝ → ℝ := fun r ↦
            r ^ (1 - 1) * massartExp n ε 1 r *
              ((1 : ℝ) - 6 * (n : ℝ) * ε * r * (3 * ((1 : ℝ) / n) - 2 * ε) /
                (2 * r + (1 : ℝ) / n) ^ 2)
          have hf'_cont : ContinuousOn f' (Set.uIcc a s) := by
            have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
            have hden : ∀ r ∈ Set.uIcc a s, 2 * r + (1 : ℝ) / n ≠ 0 := fun r hr ↦ by
              rw [Set.uIcc_of_le hsa.le] at hr
              have := ha_pos.le.trans hr.1
              positivity
            have hcont_den : ContinuousOn (fun r : ℝ ↦ 2 * r + (1 : ℝ) / n) (Set.uIcc a s) :=
              (continuousOn_const.mul continuousOn_id).add continuousOn_const
            have hcont_exp : ContinuousOn (massartExp n ε 1) (Set.uIcc a s) := by
              refine Real.continuous_exp.comp_continuousOn ?_
              exact ContinuousOn.div
                (continuousOn_const.mul ((continuousOn_id.add continuousOn_const).sub
                  continuousOn_const)).neg
                (by simpa using hcont_den) (fun r hr ↦ by simpa using hden r hr)
            refine ((continuousOn_id.pow _).mul hcont_exp).mul ?_
            exact continuousOn_const.sub (ContinuousOn.div
              ((continuousOn_const.mul continuousOn_id).mul continuousOn_const)
              (hcont_den.pow 2) fun r hr ↦ pow_ne_zero 2 (hden r hr))
          have hftc : ∫ r in a..s, f' r =
              s * massartExp n ε 1 s - a * massartExp n ε 1 a := by
            have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
              (fun r hr ↦ by
                rw [Set.uIcc_of_le hsa.le] at hr
                simpa [f'] using hasDerivAt_pow_mul_massartExp hn (k := 1) le_rfl
                  (ha_pos.le.trans hr.1))
              hf'_cont.intervalIntegrable
            simpa only [pow_one] using h
          have hf'_nonneg : 0 ≤ ∫ r in a..s, f' r := by
            refine intervalIntegral.integral_nonneg hsa.le fun r hr ↦ ?_
            have hr_pos : 0 < r := ha_pos.trans_le hr.1
            have hge := massart_deriv_ge hn hε (k := 1) le_rfl hr_pos
            have hpos : 0 ≤ ((1 : ℕ) : ℝ) * r ^ (1 - 1) * massartExp n ε (1 - 1) r := by
              have := (massartExp_pos n ε (1 - 1) r).le
              positivity
            simpa [f'] using hpos.trans hge
          linarith
      | succ m =>
        let k' : ℕ := m + 1
        let f' : ℝ → ℝ := fun r ↦
          r ^ k' * massartExp n ε (k' + 1) r *
            (((k' + 1 : ℕ) : ℝ) -
              6 * (n : ℝ) * ε * r * (3 * (((k' + 1 : ℕ) : ℝ) / n) - 2 * ε) /
                (2 * r + ((k' + 1 : ℕ) : ℝ) / n) ^ 2)
        have ha0 : 0 ≤ a := le_max_left _ _
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        have hf'_cont : ContinuousOn f' (Set.uIcc a s) := by
          have hden : ∀ r ∈ Set.uIcc a s, 2 * r + ((k' + 1 : ℕ) : ℝ) / n ≠ 0 := fun r hr ↦ by
            rw [Set.uIcc_of_le hsa.le] at hr
            have := ha0.trans hr.1
            positivity
          have hcont_den :
              ContinuousOn (fun r : ℝ ↦ 2 * r + ((k' + 1 : ℕ) : ℝ) / n) (Set.uIcc a s) :=
            (continuousOn_const.mul continuousOn_id).add continuousOn_const
          have hcont_exp : ContinuousOn (massartExp n ε (k' + 1)) (Set.uIcc a s) := by
            refine Real.continuous_exp.comp_continuousOn ?_
            exact ContinuousOn.div
              (continuousOn_const.mul ((continuousOn_id.add continuousOn_const).sub
                continuousOn_const)).neg
              (by simpa using hcont_den) hden
          refine ((continuousOn_id.pow _).mul hcont_exp).mul ?_
          exact continuousOn_const.sub (ContinuousOn.div
            ((continuousOn_const.mul continuousOn_id).mul continuousOn_const)
            (hcont_den.pow 2) fun r hr ↦ pow_ne_zero 2 (hden r hr))
        have hvol_int : IntervalIntegrable (fun r ↦ ((k' + 1 : ℕ) : ℝ) * massartVol n ε k' r)
            volume a s := by
          refine IntervalIntegrable.const_mul ?_ _
          have hdom : IntegrableOn (fun _ : ℝ ↦ s ^ k') (Set.Icc a s) volume :=
            integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
          have hint_on : IntegrableOn (massartVol n ε k') (Set.Icc a s) volume := by
            refine hdom.mono' (massartVol_mono n ε k').measurable.aestronglyMeasurable.restrict
              ((ae_restrict_iff' measurableSet_Icc).mpr (.of_forall fun r hr ↦ ?_))
            rw [Real.norm_of_nonneg (massartVol_nonneg n ε k' r)]
            exact (massartVol_le_pow n ε k' (ha0.trans hr.1)).trans
              (pow_le_pow_left₀ (ha0.trans hr.1) hr.2 k')
          exact (intervalIntegrable_iff_integrableOn_Icc_of_le hsa.le).mpr hint_on
        have hmono :
            ∫ r in a..s, ((k' + 1 : ℕ) : ℝ) * massartVol n ε k' r ≤ ∫ r in a..s, f' r := by
          refine intervalIntegral.integral_mono_ae_restrict hsa.le hvol_int
            hf'_cont.intervalIntegrable ?_
          have ha_ae : ∀ᵐ r ∂(volume.restrict (Set.Icc a s)), r ≠ a :=
            ae_restrict_of_ae (ae_iff.mpr (by simp))
          filter_upwards [ae_restrict_mem measurableSet_Icc, ha_ae] with r hr hra
          have hr_gt_a : a < r := lt_of_le_of_ne hr.1 (Ne.symm hra)
          have hr_pos : 0 < r := ha0.trans_lt hr_gt_a
          have hih := ih r hr_pos
          have hr_gt_k' : ¬(r ≤ (k' : ℝ) / n - ε) := by
            have hlt : (k' : ℝ) / n - ε < ((k' + 1 : ℕ) : ℝ) / n - ε := by
              have : (k' : ℝ) < ((k' + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self k'
              have := div_lt_div_of_pos_right this hn_pos
              linarith
            have ha_right : ((k' + 1 : ℕ) : ℝ) / n - ε ≤ a := by
              dsimp only [a, k']; exact le_max_right _ _
            linarith
          rw [massartPhi, ite_eq_right (fun hbad ↦ absurd hbad hr_gt_k')] at hih
          have h1 : ((k' + 1 : ℕ) : ℝ) * massartVol n ε k' r ≤
              ((k' + 1 : ℕ) : ℝ) * (r ^ k' * massartExp n ε k' r) :=
            mul_le_mul_of_nonneg_left hih (by positivity)
          have h2 := massart_deriv_ge hn hε (k := k' + 1) (Nat.succ_le_succ (Nat.zero_le k')) hr_pos
          have h2' : ((k' + 1 : ℕ) : ℝ) * (r ^ k' * massartExp n ε k' r) ≤ f' r := by
            simpa [f', mul_assoc] using h2
          exact h1.trans h2'
        have hftc : ∫ r in a..s, f' r =
            s ^ (k' + 1) * massartExp n ε (k' + 1) s -
              a ^ (k' + 1) * massartExp n ε (k' + 1) a :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun r hr ↦ by
              rw [Set.uIcc_of_le hsa.le] at hr
              simpa [f'] using hasDerivAt_pow_mul_massartExp hn (k := k' + 1)
                (Nat.succ_le_succ (Nat.zero_le k')) (ha0.trans hr.1))
            hf'_cont.intervalIntegrable
        have ha_cancel : a ^ (k' + 1) * massartExp n ε (k' + 1) a = a ^ (k' + 1) := by
          by_cases ha_eq0 : a = 0
          · rw [ha_eq0, zero_pow (Nat.succ_ne_zero k'), zero_mul]
          · have ha_pos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha_eq0)
            have ha_eq : a = ((k' + 1 : ℕ) : ℝ) / n - ε := by
              dsimp only [a, k']
              exact max_eq_right (by
                by_contra hlt; push Not at hlt
                exact ha_eq0 (by dsimp only [a, k']; exact max_eq_left hlt.le))
            rw [ha_eq, massartExp_eq_one_at_hit n ε (k' + 1), mul_one]
        change a ^ (k' + 1) + ∫ r in a..s, ((k' + 1 : ℕ) : ℝ) * massartVol n ε k' r ≤
          s ^ (k' + 1) * massartExp n ε (k' + 1) s
        linarith

private lemma measurable_iSup_sub_cdf {κ : Type*} [Fintype κ] [Nonempty κ] (ν : Measure ℝ) :
    Measurable fun u : κ → ℝ ↦
      ⨆ t : ℝ, (finiteEmpiricalCDF u t - ProbabilityTheory.cdf ν t) := by
  have heq : (fun u : κ → ℝ ↦ ⨆ t : ℝ, (finiteEmpiricalCDF u t - ProbabilityTheory.cdf ν t)) =
      fun u ↦ ⨆ q : ℚ, (finiteEmpiricalCDF u (q : ℝ) - ProbabilityTheory.cdf ν (q : ℝ)) := by
    ext u
    have hbddR : BddAbove (Set.range fun t : ℝ ↦
        finiteEmpiricalCDF u t - ProbabilityTheory.cdf ν t) :=
      ⟨1, by rintro _ ⟨t, rfl⟩; linarith [finiteEmpiricalCDF_le_one u t, cdf_nonneg ν t]⟩
    have hbddQ : BddAbove (Set.range fun q : ℚ ↦
        finiteEmpiricalCDF u (q : ℝ) - ProbabilityTheory.cdf ν (q : ℝ)) :=
      ⟨1, by
        rintro _ ⟨q, rfl⟩
        linarith [finiteEmpiricalCDF_le_one u (q : ℝ), cdf_nonneg ν (q : ℝ)]⟩
    refine le_antisymm (ciSup_le fun t ↦ ?_) (ciSup_le fun q ↦ le_ciSup hbddR (q : ℝ))
    obtain ⟨seq, -, hgt, htend⟩ := Real.exists_seq_rat_strictAnti_tendsto t
    have hrc : ContinuousWithinAt
        (fun s ↦ finiteEmpiricalCDF u s - ProbabilityTheory.cdf ν s) (Set.Ici t) t :=
      ((finiteEmpiricalCDF u).right_continuous t).sub ((ProbabilityTheory.cdf ν).right_continuous t)
    exact le_of_tendsto'
      (hrc.tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨htend, Eventually.of_forall fun m ↦ (hgt m).le⟩))
      fun m ↦ le_ciSup hbddQ (seq m)
  rw [heq]
  refine Measurable.iSup fun q ↦ ?_
  refine Measurable.sub ?_ measurable_const
  simp_rw [finiteEmpiricalCDF_apply]
  exact (Finset.measurable_sum _ fun i _ ↦
    (measurable_one.indicator measurableSet_Iic).comp (measurable_pi_apply i)).const_mul _

private lemma measurable_iSup_cdf_sub {κ : Type*} [Fintype κ] [Nonempty κ] (ν : Measure ℝ) :
    Measurable fun u : κ → ℝ ↦
      ⨆ t : ℝ, (ProbabilityTheory.cdf ν t - finiteEmpiricalCDF u t) := by
  have heq : (fun u : κ → ℝ ↦ ⨆ t : ℝ, (ProbabilityTheory.cdf ν t - finiteEmpiricalCDF u t)) =
      fun u ↦ ⨆ q : ℚ, (ProbabilityTheory.cdf ν (q : ℝ) - finiteEmpiricalCDF u (q : ℝ)) := by
    ext u
    have hbddR : BddAbove (Set.range fun t : ℝ ↦
        ProbabilityTheory.cdf ν t - finiteEmpiricalCDF u t) :=
      ⟨1, by rintro _ ⟨t, rfl⟩; linarith [cdf_le_one ν t, finiteEmpiricalCDF_nonneg u t]⟩
    have hbddQ : BddAbove (Set.range fun q : ℚ ↦
        ProbabilityTheory.cdf ν (q : ℝ) - finiteEmpiricalCDF u (q : ℝ)) :=
      ⟨1, by
        rintro _ ⟨q, rfl⟩
        linarith [cdf_le_one ν (q : ℝ), finiteEmpiricalCDF_nonneg u (q : ℝ)]⟩
    refine le_antisymm (ciSup_le fun t ↦ ?_) (ciSup_le fun q ↦ le_ciSup hbddR (q : ℝ))
    obtain ⟨seq, -, hgt, htend⟩ := Real.exists_seq_rat_strictAnti_tendsto t
    have hrc : ContinuousWithinAt
        (fun s ↦ ProbabilityTheory.cdf ν s - finiteEmpiricalCDF u s) (Set.Ici t) t :=
      ((ProbabilityTheory.cdf ν).right_continuous t).sub ((finiteEmpiricalCDF u).right_continuous t)
    exact le_of_tendsto'
      (hrc.tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨htend, Eventually.of_forall fun m ↦ (hgt m).le⟩))
      fun m ↦ le_ciSup hbddQ (seq m)
  rw [heq]
  refine Measurable.iSup fun q ↦ ?_
  refine Measurable.sub measurable_const ?_
  simp_rw [finiteEmpiricalCDF_apply]
  exact (Finset.measurable_sum _ fun i _ ↦
    (measurable_one.indicator measurableSet_Iic).comp (measurable_pi_apply i)).const_mul _

private lemma uniformMeasure_zero_one_eq_restrict_Ioo :
    TauCeti.Probability.uniformMeasure (0 : ℝ) 1 = volume.restrict (Set.Ioo (0 : ℝ) 1) := by
  rw [TauCeti.Probability.uniformMeasure_eq_smul]
  norm_num
  exact MeasureTheory.restrict_Ioo_eq_restrict_Ioc.symm

private lemma map_one_sub_uniformMeasure_zero_one :
    (TauCeti.Probability.uniformMeasure (0 : ℝ) 1).map (fun x : ℝ ↦ 1 - x) =
      TauCeti.Probability.uniformMeasure (0 : ℝ) 1 := by
  rw [uniformMeasure_zero_one_eq_restrict_Ioo]
  have hpre : (fun x : ℝ ↦ 1 - x) ⁻¹' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Ioo]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hmeas : Measurable (fun x : ℝ ↦ (1 : ℝ) - x) := by fun_prop
  calc (volume.restrict (Set.Ioo (0 : ℝ) 1)).map (fun x : ℝ ↦ 1 - x)
      = (volume.restrict ((fun x : ℝ ↦ 1 - x) ⁻¹' Set.Ioo (0 : ℝ) 1)).map
          (fun x : ℝ ↦ 1 - x) := by rw [hpre]
    _ = (volume.map (fun x : ℝ ↦ 1 - x)).restrict (Set.Ioo (0 : ℝ) 1) :=
        (Measure.restrict_map hmeas measurableSet_Ioo).symm
    _ = volume.restrict (Set.Ioo (0 : ℝ) 1) := by
        rw [(volume.measurePreserving_sub_left (1 : ℝ)).map_eq]

private lemma dkw_one_sided_upper_uniform_pi {n : ℕ} [NeZero n] (hn : 0 < n)
    {ε : ℝ} (hε : 0 < ε) :
    (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure (0 : ℝ) 1).real
        {u | ε < ⨆ t : ℝ, (finiteEmpiricalCDF u t -
          ProbabilityTheory.cdf (TauCeti.Probability.uniformMeasure (0 : ℝ) 1) t)} ≤
      Real.exp (-2 * (n : ℝ) * ε ^ 2) := by
  let U := TauCeti.Probability.uniformMeasure (0 : ℝ) 1
  have hbdd (u : Fin n → ℝ) :
      BddAbove (Set.range fun t : ℝ ↦ finiteEmpiricalCDF u t - ProbabilityTheory.cdf U t) :=
    ⟨1, by rintro _ ⟨t, rfl⟩; linarith [finiteEmpiricalCDF_le_one u t, cdf_nonneg U t]⟩
  rcases le_or_gt 1 ε with hε1 | hε1
  · have hempty :
        {u : Fin n → ℝ | ε <
          ⨆ t : ℝ, (finiteEmpiricalCDF u t - ProbabilityTheory.cdf U t)} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun u hu ↦ ?_
      have hle1 : ⨆ t : ℝ, (finiteEmpiricalCDF u t - ProbabilityTheory.cdf U t) ≤ 1 :=
        ciSup_le fun t ↦ by linarith [finiteEmpiricalCDF_le_one u t, cdf_nonneg U t]
      linarith [show ε < ⨆ t : ℝ, (finiteEmpiricalCDF u t - ProbabilityTheory.cdf U t) from hu]
    rw [hempty, measureReal_empty]
    exact (Real.exp_pos _).le
  have hprod :
      (Measure.pi fun _ : Fin n ↦ U) =
        (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)).restrict
          (Set.univ.pi fun _ : Fin n ↦ Set.Ioo (0 : ℝ) 1) := by
    simp_rw [U, uniformMeasure_zero_one_eq_restrict_Ioo]
    exact (Measure.restrict_pi_pi _ _).symm
  have hsub :
      {u : Fin n → ℝ | ε <
          ⨆ t : ℝ, (finiteEmpiricalCDF u t - ProbabilityTheory.cdf U t)} ∩
          (Set.univ.pi fun _ : Fin n ↦ Set.Ioo (0 : ℝ) 1) ⊆
        massartEvent n ε n 1 := by
    rintro u ⟨hu, hbox⟩
    have hu_in : ∀ i : Fin n, u i ∈ Set.Ioo (0 : ℝ) 1 := fun i ↦ hbox i (Set.mem_univ i)
    refine ⟨hu_in, ?_⟩
    obtain ⟨t, ht⟩ := (lt_ciSup_iff (hbdd u)).mp hu
    have ht_lt1 : t < 1 := by
      by_contra hge; push Not at hge
      have hnot : ¬(t ≤ 0) := by linarith
      have hc : ProbabilityTheory.cdf U t = 1 := by
        rw [TauCeti.Probability.cdf_uniformMeasure zero_lt_one,
          ite_eq_right (fun hbad ↦ absurd hbad hnot), ite_eq_left hge]
      have hf : finiteEmpiricalCDF u t ≤ 1 := finiteEmpiricalCDF_le_one u t
      linarith
    have ht_ge0 : 0 ≤ t := by
      by_contra hlt; push Not at hlt
      have hf0 : finiteEmpiricalCDF u t = 0 := by
        rw [finiteEmpiricalCDF_apply]
        have hzero : ∀ i : Fin n, (Set.Iic t).indicator (1 : ℝ → ℝ) (u i) = 0 := fun i ↦
          Set.indicator_of_notMem (by simp [Set.mem_Iic]; linarith [(hu_in i).1]) _
        simp [hzero]
      have hc0 : ProbabilityTheory.cdf U t = 0 := by
        rw [TauCeti.Probability.cdf_uniformMeasure zero_lt_one, ite_eq_left hlt.le]
      linarith
    have hc_eq : ProbabilityTheory.cdf U t = t := by
      rw [TauCeti.Probability.cdf_uniformMeasure zero_lt_one]
      split_ifs with h1 h2
      · linarith
      · linarith
      · simp
    have hf_eq : finiteEmpiricalCDF u t =
        ((Finset.univ.filter fun i : Fin n ↦ u i ≤ t).card : ℝ) / (n : ℝ) := by
      rw [finiteEmpiricalCDF_apply, Fintype.card_fin, Finset.card_filter, Nat.cast_sum,
        div_eq_inv_mul]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases h : u i ≤ t <;> simp [h]
    rw [hc_eq, hf_eq] at ht
    have hne : (Finset.univ.filter fun i : Fin n ↦ u i ≤ t).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div] at ht
      linarith
    obtain ⟨j, hj_mem, hj_max⟩ := Finset.exists_max_image _ u hne
    have huj_le : u j ≤ t := (Finset.mem_filter.mp hj_mem).2
    have hcard_le :
        (Finset.univ.filter fun i : Fin n ↦ u i ≤ t).card ≤
          (Finset.univ.filter fun i : Fin n ↦ u i ≤ u j).card :=
      Finset.card_le_card fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hj_max i hi⟩
    have hcard_real :
        ((Finset.univ.filter fun i : Fin n ↦ u i ≤ t).card : ℝ) / (n : ℝ) ≤
          ((Finset.univ.filter fun i : Fin n ↦ u i ≤ u j).card : ℝ) / (n : ℝ) :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard_le) (Nat.cast_nonneg n)
    exact ⟨j, by linarith⟩
  have hfin :
      (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)) (massartEvent n ε n 1) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono (massartEvent_subset_box n ε n 1))
    rw [Measure.pi_pi]
    simp only [Real.volume_Ioo, sub_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hle_vol :
      (Measure.pi fun _ : Fin n ↦ U).real
          {u | ε < ⨆ t : ℝ, (finiteEmpiricalCDF u t - ProbabilityTheory.cdf U t)} ≤
        massartVol n ε n 1 := by
    rw [measureReal_def, hprod,
      Measure.restrict_apply' (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)]
    exact (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top hfin (measure_mono hsub)) hfin).mpr
      (measure_mono hsub)
  have hbound := volume_massartEvent_le hn hε n 1 zero_lt_one
  have hphi_eq : massartPhi n ε n 1 = Real.exp (-2 * (n : ℝ) * ε ^ 2) := by
    have hnot : ¬((1 : ℝ) ≤ (n : ℝ) / n - ε) := by
      rw [div_self (Nat.cast_ne_zero.mpr hn.ne')]
      linarith
    rw [massartPhi, ite_eq_right (fun hbad ↦ absurd hbad hnot), massartExp_self_one hn ε]
  rw [one_pow, one_mul, hphi_eq] at hbound
  exact hle_vol.trans hbound

private lemma dkw_one_sided_lower_uniform_pi {n : ℕ} [NeZero n] (hn : 0 < n)
    {ε : ℝ} (hε : 0 < ε) :
    (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure (0 : ℝ) 1).real
        {u | ε < ⨆ t : ℝ,
          (ProbabilityTheory.cdf (TauCeti.Probability.uniformMeasure (0 : ℝ) 1) t -
            finiteEmpiricalCDF u t)} ≤
      Real.exp (-2 * (n : ℝ) * ε ^ 2) := by
  let U := TauCeti.Probability.uniformMeasure (0 : ℝ) 1
  let μU := Measure.pi fun _ : Fin n ↦ U
  let refl : (Fin n → ℝ) → (Fin n → ℝ) := fun u i ↦ 1 - u i
  have hrefl_meas : Measurable refl :=
    Measurable.of_eval fun i ↦ measurable_const.sub (measurable_pi_apply i)
  have hrefl_map : μU.map refl = μU := by
    dsimp only [μU, refl]
    rw [Measure.pi_map_pi (f := fun (_ : Fin n) (x : ℝ) ↦ 1 - x)
      fun _ ↦ (measurable_const.sub measurable_id).aemeasurable]
    simp_rw [U, map_one_sub_uniformMeasure_zero_one]
  have hae_box : ∀ᵐ u ∂μU, ∀ i : Fin n, u i ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ae_all_iff.mpr fun i ↦ ?_
    have hq : QuasiMeasurePreserving (Function.eval i) μU U :=
      (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ U) i).quasiMeasurePreserving
    refine hq.ae ?_
    rw [show U = volume.restrict (Set.Ioo (0 : ℝ) 1) from uniformMeasure_zero_one_eq_restrict_Ioo]
    exact ae_restrict_mem measurableSet_Ioo
  have hbdd_lo (u : Fin n → ℝ) :
      BddAbove (Set.range fun t : ℝ ↦ ProbabilityTheory.cdf U t - finiteEmpiricalCDF u t) :=
    ⟨1, by rintro _ ⟨t, rfl⟩; linarith [cdf_le_one U t, finiteEmpiricalCDF_nonneg u t]⟩
  have hbdd_hi (w : Fin n → ℝ) :
      BddAbove (Set.range fun s : ℝ ↦ finiteEmpiricalCDF w s - ProbabilityTheory.cdf U s) :=
    ⟨1, by rintro _ ⟨s, rfl⟩; linarith [finiteEmpiricalCDF_le_one w s, cdf_nonneg U s]⟩
  have hae_sub :
      ∀ᵐ u ∂μU,
        ε < ⨆ t : ℝ, (ProbabilityTheory.cdf U t - finiteEmpiricalCDF u t) →
          ε < ⨆ s : ℝ, (finiteEmpiricalCDF (refl u) s - ProbabilityTheory.cdf U s) := by
    filter_upwards [hae_box] with u hu hlt
    obtain ⟨t, ht⟩ := (lt_ciSup_iff (hbdd_lo u)).mp hlt
    have ht_pos : 0 < t := by
      by_contra hle; push Not at hle
      have hc : ProbabilityTheory.cdf U t = 0 := by
        rw [TauCeti.Probability.cdf_uniformMeasure zero_lt_one, ite_eq_left hle]
      have hf : 0 ≤ finiteEmpiricalCDF u t := finiteEmpiricalCDF_nonneg u t
      linarith
    have ht_lt1 : t < 1 := by
      by_contra hge; push Not at hge
      have hnot : ¬(t ≤ 0) := by linarith
      have hc : ProbabilityTheory.cdf U t = 1 := by
        rw [TauCeti.Probability.cdf_uniformMeasure zero_lt_one,
          ite_eq_right (fun hbad ↦ absurd hbad hnot), ite_eq_left hge]
      have hf : finiteEmpiricalCDF u t = 1 := by
        rw [finiteEmpiricalCDF_apply, Fintype.card_fin]
        have hall : ∀ i : Fin n, (Set.Iic t).indicator (1 : ℝ → ℝ) (u i) = 1 := fun i ↦
          Set.indicator_of_mem (by simp [Set.mem_Iic]; linarith [(hu i).2]) _
        simp [hall, Nat.cast_ne_zero.mpr hn.ne']
      linarith
    have hc_t : ProbabilityTheory.cdf U t = t := by
      rw [TauCeti.Probability.cdf_uniformMeasure zero_lt_one,
        ite_eq_right (fun hbad ↦ absurd hbad (not_le.mpr ht_pos)),
        ite_eq_right (fun hbad ↦ absurd hbad (not_le.mpr ht_lt1))]
      simp
    have hf_t : finiteEmpiricalCDF u t =
        ((Finset.univ.filter fun i : Fin n ↦ u i ≤ t).card : ℝ) / (n : ℝ) := by
      rw [finiteEmpiricalCDF_apply, Fintype.card_fin, Finset.card_filter, Nat.cast_sum,
        div_eq_inv_mul]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases h : u i ≤ t <;> simp [h]
    set r : ℝ := 1 - t
    have hr_mem : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hcomp : (Finset.univ.filter fun i : Fin n ↦ u i ≤ t).card +
        (Finset.univ.filter fun i : Fin n ↦ refl u i < r).card = n := by
      have hcompl : (Finset.univ.filter fun i : Fin n ↦ refl u i < r) =
          (Finset.univ.filter fun i : Fin n ↦ ¬(u i ≤ t)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, refl, r, not_le]
        constructor <;> intro h <;> linarith
      rw [hcompl, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
    have hval : ((Finset.univ.filter fun i : Fin n ↦ refl u i < r).card : ℝ) / (n : ℝ) - r =
        ProbabilityTheory.cdf U t - finiteEmpiricalCDF u t := by
      rw [hc_t, hf_t]
      have hcast : ((Finset.univ.filter fun i : Fin n ↦ u i ≤ t).card : ℝ) +
          ((Finset.univ.filter fun i : Fin n ↦ refl u i < r).card : ℝ) = (n : ℝ) := by
        exact_mod_cast hcomp
      have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      dsimp only [r]
      field_simp
      linarith
    have hlt_r :
        ε < ((Finset.univ.filter fun i : Fin n ↦ refl u i < r).card : ℝ) / (n : ℝ) - r := by
      linarith
    have hne : (Finset.univ.filter fun i : Fin n ↦ refl u i < r).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div] at hlt_r
      linarith [hr_mem.1]
    obtain ⟨j, hj_mem, hj_max⟩ := Finset.exists_max_image _ (refl u) hne
    have hws_lt : refl u j < r := (Finset.mem_filter.mp hj_mem).2
    have hws_pos : 0 < refl u j := by dsimp only [refl]; linarith [(hu j).2]
    have hws_lt1 : refl u j < 1 := hws_lt.trans hr_mem.2
    have hcard_le :
        (Finset.univ.filter fun i : Fin n ↦ refl u i < r).card ≤
          (Finset.univ.filter fun i : Fin n ↦ refl u i ≤ refl u j).card :=
      Finset.card_le_card fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hj_max i hi⟩
    have hc_s : ProbabilityTheory.cdf U (refl u j) = refl u j := by
      rw [TauCeti.Probability.cdf_uniformMeasure zero_lt_one,
        ite_eq_right (fun hbad ↦ absurd hbad (not_le.mpr hws_pos)),
        ite_eq_right (fun hbad ↦ absurd hbad (not_le.mpr hws_lt1))]
      simp
    have hf_s : finiteEmpiricalCDF (refl u) (refl u j) =
        ((Finset.univ.filter fun i : Fin n ↦ refl u i ≤ refl u j).card : ℝ) / (n : ℝ) := by
      rw [finiteEmpiricalCDF_apply, Fintype.card_fin, Finset.card_filter, Nat.cast_sum,
        div_eq_inv_mul]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases h : refl u i ≤ refl u j <;> simp [h]
    have hgt_s :
        ε < finiteEmpiricalCDF (refl u) (refl u j) - ProbabilityTheory.cdf U (refl u j) := by
      rw [hc_s, hf_s]
      have hcr : ((Finset.univ.filter fun i : Fin n ↦ refl u i < r).card : ℝ) / (n : ℝ) ≤
          ((Finset.univ.filter fun i : Fin n ↦ refl u i ≤ refl u j).card : ℝ) / (n : ℝ) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard_le) (Nat.cast_nonneg n)
      linarith
    exact lt_of_lt_of_le hgt_s (le_ciSup (hbdd_hi (refl u)) (refl u j))
  have hmeas_hi :
      MeasurableSet {w : Fin n → ℝ |
        ε < ⨆ s : ℝ, (finiteEmpiricalCDF w s - ProbabilityTheory.cdf U s)} :=
    measurableSet_lt measurable_const (measurable_iSup_sub_cdf U)
  have hle_pre :
      μU.real {u | ε < ⨆ t : ℝ, (ProbabilityTheory.cdf U t - finiteEmpiricalCDF u t)} ≤
        μU.real (refl ⁻¹'
          {w | ε < ⨆ s : ℝ, (finiteEmpiricalCDF w s - ProbabilityTheory.cdf U s)}) := by
    rw [measureReal_def, measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hae_sub)
  have hpre_eq :
      μU.real (refl ⁻¹'
          {w | ε < ⨆ s : ℝ, (finiteEmpiricalCDF w s - ProbabilityTheory.cdf U s)}) =
        μU.real {w | ε < ⨆ s : ℝ, (finiteEmpiricalCDF w s - ProbabilityTheory.cdf U s)} := by
    rw [measureReal_def, measureReal_def, ← Measure.map_apply hrefl_meas hmeas_hi, hrefl_map]
  rw [hpre_eq] at hle_pre
  exact hle_pre.trans (dkw_one_sided_upper_uniform_pi hn hε)

/-- **One-Sided Upper Massart–DKW Inequality** (Wasserman, §7.5; Massart 1990):
for independent, identically distributed real random variables `X : κ → Ω → ℝ` with an
arbitrary common distribution `ν` (possibly with atoms) and any `ε > 0`,
`ℙ(sup_t (F̂(t) - F_ν(t)) > ε) ≤ exp(-2 |κ| ε²)`. -/
theorem dkw_one_sided_upper_finite {κ Ω : Type*} [Fintype κ] [Nonempty κ]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure ℝ}
    {X : κ → Ω → ℝ} (hindep : iIndepFun X μ) (hX : ∀ i, HasLaw (X i) ν μ)
    {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ε < ⨆ t : ℝ, (finiteEmpiricalCDF (fun i ↦ X i ω) t -
        ProbabilityTheory.cdf ν t)} ≤
      Real.exp (-2 * (Fintype.card κ : ℝ) * ε ^ 2) := by
  have : IsProbabilityMeasure ν :=
    (hX (Classical.arbitrary κ)).isProbabilityMeasure_iff.mp inferInstance
  set n : ℕ := Fintype.card κ
  have hn : 0 < n := Fintype.card_pos
  have : NeZero n := ⟨hn.ne'⟩
  let e : Fin n ≃ κ := (Fintype.equivFin κ).symm
  let Y : Fin n → Ω → ℝ := fun i ω ↦ X (e i) ω
  have hindepY : iIndepFun Y μ := hindep.precomp e.injective
  have hY : ∀ i, HasLaw (Y i) ν μ := fun i ↦ hX (e i)
  have hcdf_eq (ω : Ω) (t : ℝ) :
      finiteEmpiricalCDF (fun i ↦ X i ω) t = finiteEmpiricalCDF (fun i ↦ Y i ω) t := by
    simp only [finiteEmpiricalCDF_apply, Fintype.card_fin, n]
    congr 1
    exact (e.sum_comp fun i ↦ (Set.Iic t).indicator (1 : ℝ → ℝ) (X i ω)).symm
  have hset_eq :
      {ω | ε <
          ⨆ t : ℝ, (finiteEmpiricalCDF (fun i ↦ X i ω) t - ProbabilityTheory.cdf ν t)} =
        {ω | ε <
          ⨆ t : ℝ, (finiteEmpiricalCDF (fun i ↦ Y i ω) t - ProbabilityTheory.cdf ν t)} := by
    ext ω; simp_rw [hcdf_eq]
  rw [hset_eq]
  have hpi := hindepY.hasLaw_pi hY
  have hmeas_S : MeasurableSet
      {x : Fin n → ℝ | ε <
        ⨆ t : ℝ, (finiteEmpiricalCDF x t - ProbabilityTheory.cdf ν t)} :=
    measurableSet_lt measurable_const (measurable_iSup_sub_cdf ν)
  rw [hpi.measureReal_eq hmeas_S]
  let U := TauCeti.Probability.uniformMeasure (0 : ℝ) 1
  have hq_map : U.map ν.quantile = ν := by
    rw [show U = volume.restrict (Set.Ioo (0 : ℝ) 1) from uniformMeasure_zero_one_eq_restrict_Ioo]
    exact ν.map_quantile_volume_Ioo
  have hpi_map :
      (Measure.pi fun _ : Fin n ↦ ν) =
        (Measure.pi fun _ : Fin n ↦ U).map (fun u i ↦ ν.quantile (u i)) := by
    rw [Measure.pi_map_pi fun _ ↦ ν.measurable_quantile.aemeasurable, hq_map]
  have hq_meas : Measurable (fun (u : Fin n → ℝ) (i : Fin n) ↦ ν.quantile (u i)) :=
    Measurable.of_eval fun i ↦ ν.measurable_quantile.comp (measurable_pi_apply i)
  rw [hpi_map, measureReal_def, Measure.map_apply hq_meas hmeas_S]
  have hae_box :
      ∀ᵐ u ∂(Measure.pi fun _ : Fin n ↦ U), ∀ i : Fin n, u i ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ae_all_iff.mpr fun i ↦ ?_
    have hq : QuasiMeasurePreserving (Function.eval i) (Measure.pi fun _ : Fin n ↦ U) U :=
      (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ U) i).quasiMeasurePreserving
    refine hq.ae ?_
    rw [show U = volume.restrict (Set.Ioo (0 : ℝ) 1) from uniformMeasure_zero_one_eq_restrict_Ioo]
    exact ae_restrict_mem measurableSet_Ioo
  have hbdd_ν (x : Fin n → ℝ) :
      BddAbove (Set.range fun t : ℝ ↦ finiteEmpiricalCDF x t - ProbabilityTheory.cdf ν t) :=
    ⟨1, by rintro _ ⟨t, rfl⟩; linarith [finiteEmpiricalCDF_le_one x t, cdf_nonneg ν t]⟩
  have hbdd_U (u : Fin n → ℝ) :
      BddAbove (Set.range fun t : ℝ ↦ finiteEmpiricalCDF u t - ProbabilityTheory.cdf U t) :=
    ⟨1, by rintro _ ⟨t, rfl⟩; linarith [finiteEmpiricalCDF_le_one u t, cdf_nonneg U t]⟩
  have hae_sub :
      ∀ᵐ u ∂(Measure.pi fun _ : Fin n ↦ U),
        u ∈ (fun u i ↦ ν.quantile (u i)) ⁻¹'
            {x | ε < ⨆ t : ℝ, (finiteEmpiricalCDF x t - ProbabilityTheory.cdf ν t)} →
          ε < ⨆ t : ℝ, (finiteEmpiricalCDF u t - ProbabilityTheory.cdf U t) := by
    filter_upwards [hae_box] with u hu hmem
    obtain ⟨x, hx⟩ := (lt_ciSup_iff (hbdd_ν _)).mp hmem
    have hcdf_pt : finiteEmpiricalCDF (fun i ↦ ν.quantile (u i)) x =
        finiteEmpiricalCDF u (ProbabilityTheory.cdf ν x) := by
      simp only [finiteEmpiricalCDF_apply]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hiff : ν.quantile (u i) ≤ x ↔ u i ≤ ProbabilityTheory.cdf ν x :=
        ν.quantile_le_iff (hu i).1 (hu i).2
      by_cases h : u i ≤ ProbabilityTheory.cdf ν x
      · simp [Set.mem_Iic, h, hiff.mpr h]
      · simp [Set.mem_Iic, h, mt hiff.mp h]
    have hU_pt :
        ProbabilityTheory.cdf U (ProbabilityTheory.cdf ν x) = ProbabilityTheory.cdf ν x := by
      rw [TauCeti.Probability.cdf_uniformMeasure zero_lt_one]
      have h0 : 0 ≤ ProbabilityTheory.cdf ν x := cdf_nonneg ν x
      have h1 : ProbabilityTheory.cdf ν x ≤ 1 := cdf_le_one ν x
      split_ifs with ha hb
      · linarith
      · linarith
      · simp
    have hx' : ε <
        finiteEmpiricalCDF u (ProbabilityTheory.cdf ν x) -
          ProbabilityTheory.cdf U (ProbabilityTheory.cdf ν x) := by
      linarith
    exact lt_of_lt_of_le hx' (le_ciSup (hbdd_U u) (ProbabilityTheory.cdf ν x))
  have hle :
      ((Measure.pi fun _ : Fin n ↦ U)
          ((fun u i ↦ ν.quantile (u i)) ⁻¹'
            {x | ε <
              ⨆ t : ℝ, (finiteEmpiricalCDF x t - ProbabilityTheory.cdf ν t)})).toReal ≤
        (Measure.pi fun _ : Fin n ↦ U).real
          {u | ε < ⨆ t : ℝ, (finiteEmpiricalCDF u t - ProbabilityTheory.cdf U t)} := by
    rw [measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hae_sub)
  exact hle.trans (dkw_one_sided_upper_uniform_pi hn hε)

/-- **One-Sided Lower Massart–DKW Inequality** (Wasserman, §7.5; Massart 1990):
for independent, identically distributed real random variables `X : κ → Ω → ℝ` with an
arbitrary common distribution `ν` (possibly with atoms) and any `ε > 0`,
`ℙ(sup_t (F_ν(t) - F̂(t)) > ε) ≤ exp(-2 |κ| ε²)`. -/
theorem dkw_one_sided_lower_finite {κ Ω : Type*} [Fintype κ] [Nonempty κ]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure ℝ}
    {X : κ → Ω → ℝ} (hindep : iIndepFun X μ) (hX : ∀ i, HasLaw (X i) ν μ)
    {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ε < ⨆ t : ℝ, (ProbabilityTheory.cdf ν t -
        finiteEmpiricalCDF (fun i ↦ X i ω) t)} ≤
      Real.exp (-2 * (Fintype.card κ : ℝ) * ε ^ 2) := by
  have : IsProbabilityMeasure ν :=
    (hX (Classical.arbitrary κ)).isProbabilityMeasure_iff.mp inferInstance
  set n : ℕ := Fintype.card κ
  have hn : 0 < n := Fintype.card_pos
  have : NeZero n := ⟨hn.ne'⟩
  let e : Fin n ≃ κ := (Fintype.equivFin κ).symm
  let Y : Fin n → Ω → ℝ := fun i ω ↦ X (e i) ω
  have hindepY : iIndepFun Y μ := hindep.precomp e.injective
  have hY : ∀ i, HasLaw (Y i) ν μ := fun i ↦ hX (e i)
  have hcdf_eq (ω : Ω) (t : ℝ) :
      finiteEmpiricalCDF (fun i ↦ X i ω) t = finiteEmpiricalCDF (fun i ↦ Y i ω) t := by
    simp only [finiteEmpiricalCDF_apply, Fintype.card_fin, n]
    congr 1
    exact (e.sum_comp fun i ↦ (Set.Iic t).indicator (1 : ℝ → ℝ) (X i ω)).symm
  have hset_eq :
      {ω | ε <
          ⨆ t : ℝ, (ProbabilityTheory.cdf ν t - finiteEmpiricalCDF (fun i ↦ X i ω) t)} =
        {ω | ε <
          ⨆ t : ℝ, (ProbabilityTheory.cdf ν t - finiteEmpiricalCDF (fun i ↦ Y i ω) t)} := by
    ext ω; simp_rw [hcdf_eq]
  rw [hset_eq]
  have hpi := hindepY.hasLaw_pi hY
  have hmeas_S : MeasurableSet
      {x : Fin n → ℝ | ε <
        ⨆ t : ℝ, (ProbabilityTheory.cdf ν t - finiteEmpiricalCDF x t)} :=
    measurableSet_lt measurable_const (measurable_iSup_cdf_sub ν)
  rw [hpi.measureReal_eq hmeas_S]
  let U := TauCeti.Probability.uniformMeasure (0 : ℝ) 1
  have hq_map : U.map ν.quantile = ν := by
    rw [show U = volume.restrict (Set.Ioo (0 : ℝ) 1) from uniformMeasure_zero_one_eq_restrict_Ioo]
    exact ν.map_quantile_volume_Ioo
  have hpi_map :
      (Measure.pi fun _ : Fin n ↦ ν) =
        (Measure.pi fun _ : Fin n ↦ U).map (fun u i ↦ ν.quantile (u i)) := by
    rw [Measure.pi_map_pi fun _ ↦ ν.measurable_quantile.aemeasurable, hq_map]
  have hq_meas : Measurable (fun (u : Fin n → ℝ) (i : Fin n) ↦ ν.quantile (u i)) :=
    Measurable.of_eval fun i ↦ ν.measurable_quantile.comp (measurable_pi_apply i)
  rw [hpi_map, measureReal_def, Measure.map_apply hq_meas hmeas_S]
  have hae_box :
      ∀ᵐ u ∂(Measure.pi fun _ : Fin n ↦ U), ∀ i : Fin n, u i ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ae_all_iff.mpr fun i ↦ ?_
    have hq : QuasiMeasurePreserving (Function.eval i) (Measure.pi fun _ : Fin n ↦ U) U :=
      (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ U) i).quasiMeasurePreserving
    refine hq.ae ?_
    rw [show U = volume.restrict (Set.Ioo (0 : ℝ) 1) from uniformMeasure_zero_one_eq_restrict_Ioo]
    exact ae_restrict_mem measurableSet_Ioo
  have hbdd_ν (x : Fin n → ℝ) :
      BddAbove (Set.range fun t : ℝ ↦ ProbabilityTheory.cdf ν t - finiteEmpiricalCDF x t) :=
    ⟨1, by rintro _ ⟨t, rfl⟩; linarith [cdf_le_one ν t, finiteEmpiricalCDF_nonneg x t]⟩
  have hbdd_U (u : Fin n → ℝ) :
      BddAbove (Set.range fun t : ℝ ↦ ProbabilityTheory.cdf U t - finiteEmpiricalCDF u t) :=
    ⟨1, by rintro _ ⟨t, rfl⟩; linarith [cdf_le_one U t, finiteEmpiricalCDF_nonneg u t]⟩
  have hae_sub :
      ∀ᵐ u ∂(Measure.pi fun _ : Fin n ↦ U),
        u ∈ (fun u i ↦ ν.quantile (u i)) ⁻¹'
            {x | ε < ⨆ t : ℝ, (ProbabilityTheory.cdf ν t - finiteEmpiricalCDF x t)} →
          ε < ⨆ t : ℝ, (ProbabilityTheory.cdf U t - finiteEmpiricalCDF u t) := by
    filter_upwards [hae_box] with u hu hmem
    obtain ⟨x, hx⟩ := (lt_ciSup_iff (hbdd_ν _)).mp hmem
    have hcdf_pt : finiteEmpiricalCDF (fun i ↦ ν.quantile (u i)) x =
        finiteEmpiricalCDF u (ProbabilityTheory.cdf ν x) := by
      simp only [finiteEmpiricalCDF_apply]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hiff : ν.quantile (u i) ≤ x ↔ u i ≤ ProbabilityTheory.cdf ν x :=
        ν.quantile_le_iff (hu i).1 (hu i).2
      by_cases h : u i ≤ ProbabilityTheory.cdf ν x
      · simp [Set.mem_Iic, h, hiff.mpr h]
      · simp [Set.mem_Iic, h, mt hiff.mp h]
    have hU_pt :
        ProbabilityTheory.cdf U (ProbabilityTheory.cdf ν x) = ProbabilityTheory.cdf ν x := by
      rw [TauCeti.Probability.cdf_uniformMeasure zero_lt_one]
      have h0 : 0 ≤ ProbabilityTheory.cdf ν x := cdf_nonneg ν x
      have h1 : ProbabilityTheory.cdf ν x ≤ 1 := cdf_le_one ν x
      split_ifs with ha hb
      · linarith
      · linarith
      · simp
    have hx' : ε <
        ProbabilityTheory.cdf U (ProbabilityTheory.cdf ν x) -
          finiteEmpiricalCDF u (ProbabilityTheory.cdf ν x) := by
      linarith
    exact lt_of_lt_of_le hx' (le_ciSup (hbdd_U u) (ProbabilityTheory.cdf ν x))
  have hle :
      ((Measure.pi fun _ : Fin n ↦ U)
          ((fun u i ↦ ν.quantile (u i)) ⁻¹'
            {x | ε <
              ⨆ t : ℝ, (ProbabilityTheory.cdf ν t - finiteEmpiricalCDF x t)})).toReal ≤
        (Measure.pi fun _ : Fin n ↦ U).real
          {u | ε < ⨆ t : ℝ, (ProbabilityTheory.cdf U t - finiteEmpiricalCDF u t)} := by
    rw [measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hae_sub)
  exact hle.trans (dkw_one_sided_lower_uniform_pi hn hε)

/-- **Dvoretzky–Kiefer–Wolfowitz–Massart (DKW) Inequality (Sharp Constant)**
(Wasserman, Theorem 7.5; Massart 1990):
for independent, identically distributed real random variables `X : κ → Ω → ℝ` with an
arbitrary common distribution `ν` (possibly with atoms) and any `ε > 0`,
`ℙ(d_K(F̂, ν) > ε) ≤ 2 * exp(-2 |κ| ε²)`. -/
theorem dkw_massart_finite {κ Ω : Type*} [Fintype κ] [Nonempty κ]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure ℝ}
    {X : κ → Ω → ℝ} (hindep : iIndepFun X μ) (hX : ∀ i, HasLaw (X i) ν μ)
    {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ε < ProbabilityTheory.kolmogorovDist
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) ν} ≤
      2 * Real.exp (-2 * (Fintype.card κ : ℝ) * ε ^ 2) := by
  have hsub :
      {ω | ε < ProbabilityTheory.kolmogorovDist
          (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) ν} ⊆
        {ω | ε < ⨆ t : ℝ, (finiteEmpiricalCDF (fun i ↦ X i ω) t - ProbabilityTheory.cdf ν t)} ∪
          {ω | ε < ⨆ t : ℝ,
            (ProbabilityTheory.cdf ν t - finiteEmpiricalCDF (fun i ↦ X i ω) t)} := by
    intro ω hω
    obtain ⟨t, ht⟩ := ProbabilityTheory.lt_kolmogorovDist_iff.mp hω
    have hcdf_def : ProbabilityTheory.cdf
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) t =
        finiteEmpiricalCDF (fun i ↦ X i ω) t := rfl
    rw [hcdf_def] at ht
    have hbdd1 : BddAbove (Set.range fun s : ℝ ↦
        finiteEmpiricalCDF (fun i ↦ X i ω) s - ProbabilityTheory.cdf ν s) :=
      ⟨1, by
        rintro _ ⟨s, rfl⟩
        linarith [finiteEmpiricalCDF_le_one (fun i ↦ X i ω) s, cdf_nonneg ν s]⟩
    have hbdd2 : BddAbove (Set.range fun s : ℝ ↦
        ProbabilityTheory.cdf ν s - finiteEmpiricalCDF (fun i ↦ X i ω) s) :=
      ⟨1, by
        rintro _ ⟨s, rfl⟩
        linarith [cdf_le_one ν s, finiteEmpiricalCDF_nonneg (fun i ↦ X i ω) s]⟩
    rcases lt_abs.mp ht with hpos | hneg
    · exact Or.inl (lt_of_lt_of_le hpos (le_ciSup hbdd1 t))
    · exact Or.inr (lt_of_lt_of_le (by linarith) (le_ciSup hbdd2 t))
  have hunion :
      μ.real {ω | ε < ProbabilityTheory.kolmogorovDist
          (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) ν} ≤
        μ.real {ω | ε < ⨆ t : ℝ, (finiteEmpiricalCDF (fun i ↦ X i ω) t -
            ProbabilityTheory.cdf ν t)} +
          μ.real {ω | ε < ⨆ t : ℝ, (ProbabilityTheory.cdf ν t -
            finiteEmpiricalCDF (fun i ↦ X i ω) t)} :=
    (measureReal_mono hsub (measure_ne_top μ _)).trans (measureReal_union_le _ _)
  have h1 := dkw_one_sided_upper_finite hindep hX hε
  have h2 := dkw_one_sided_lower_finite hindep hX hε
  linarith

/-- **Dvoretzky–Kiefer–Wolfowitz–Massart (DKW) Inequality (Sequential Sharp Form)**
(Wasserman, Theorem 7.5; Massart 1990):
for mutually independent, identically distributed real random variables `X : ℕ → Ω → ℝ` with an
arbitrary common distribution `ν` (possibly with atoms) and any `ε > 0`,
`ℙ(d_K(F̂ₙ, ν) > ε) ≤ 2 * exp(-2 (n + 1) ε²)`. -/
theorem dkw_massart {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ν : Measure ℝ} {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X μ) (hX : ∀ i, HasLaw (X i) ν μ)
    (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ε < ProbabilityTheory.kolmogorovDist
        (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure ℝ) ν} ≤
      2 * Real.exp (-2 * ((n + 1 : ℕ) : ℝ) * ε ^ 2) := by
  have hindep_fin : iIndepFun (fun i : Fin (n + 1) ↦ X i) μ :=
    hindep.precomp Fin.val_injective
  have hbound := dkw_massart_finite (κ := Fin (n + 1)) hindep_fin (fun i ↦ hX i) hε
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

/-- **DKW Confidence Band Half-Width** (Wasserman, Theorem 7.5):
`εₙ = √((1 / (2 n)) * log (2 / α))`. -/
noncomputable def dkwConfidenceBandRadius (n : ℕ) (α : ℝ) : ℝ :=
  Real.sqrt (Real.log (2 / α) / (2 * (n : ℝ)))

/-- **DKW Lower Confidence Band** `L(t) = max (F̂(t) - εₙ) 0` (Wasserman, Theorem 7.5). -/
noncomputable def dkwConfidenceBandLower {κ : Type*} [Fintype κ] [Nonempty κ]
    (x : κ → ℝ) (α : ℝ) (t : ℝ) : ℝ :=
  max (finiteEmpiricalCDF x t - dkwConfidenceBandRadius (Fintype.card κ) α) 0

/-- **DKW Upper Confidence Band** `U(t) = min (F̂(t) + εₙ) 1` (Wasserman, Theorem 7.5). -/
noncomputable def dkwConfidenceBandUpper {κ : Type*} [Fintype κ] [Nonempty κ]
    (x : κ → ℝ) (α : ℝ) (t : ℝ) : ℝ :=
  min (finiteEmpiricalCDF x t + dkwConfidenceBandRadius (Fintype.card κ) α) 1

/-- **Nonparametric `(1 - α)` Confidence Band for the CDF** (Wasserman, Theorem 7.5):
for any i.i.d. sample `X : κ → Ω → ℝ` from an arbitrary distribution `ν`
(possibly with atoms) and any `α ∈ (0, 1]`, the DKW band `[L(t), U(t)]` covers the true CDF
`F_ν(t)` simultaneously for all `t : ℝ` with probability at least `1 - α`. -/
theorem dkw_massart_confidence_band {κ Ω : Type*} [Fintype κ] [Nonempty κ]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure ℝ}
    {X : κ → Ω → ℝ} (hindep : iIndepFun X μ) (hX : ∀ i, HasLaw (X i) ν μ)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    1 - α ≤
      μ.real {ω | ∀ t : ℝ,
        dkwConfidenceBandLower (fun i ↦ X i ω) α t ≤ ProbabilityTheory.cdf ν t ∧
          ProbabilityTheory.cdf ν t ≤ dkwConfidenceBandUpper (fun i ↦ X i ω) α t} := by
  set n : ℕ := Fintype.card κ
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  set ε : ℝ := dkwConfidenceBandRadius n α
  have hlog : 0 < Real.log (2 / α) :=
    Real.log_pos ((one_lt_div hα0).mpr (by linarith))
  have hε_pos : 0 < ε := Real.sqrt_pos.mpr (div_pos hlog (by positivity))
  have hε_sq : ε ^ 2 = Real.log (2 / α) / (2 * (n : ℝ)) :=
    Real.sq_sqrt (div_nonneg hlog.le (by positivity))
  have hdkw := dkw_massart_finite hindep hX hε_pos
  have hexp_eq : 2 * Real.exp (-2 * (n : ℝ) * ε ^ 2) = α := by
    rw [hε_sq]
    have hsimp : -2 * (n : ℝ) * (Real.log (2 / α) / (2 * (n : ℝ))) = -Real.log (2 / α) := by
      field_simp
    rw [hsimp, Real.exp_neg, Real.exp_log (div_pos two_pos hα0)]
    field_simp
  rw [hexp_eq] at hdkw
  let bad := {ω | ε < ProbabilityTheory.kolmogorovDist
      (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) ν}
  let good := {ω | ∀ t : ℝ,
      dkwConfidenceBandLower (fun i ↦ X i ω) α t ≤ ProbabilityTheory.cdf ν t ∧
        ProbabilityTheory.cdf ν t ≤ dkwConfidenceBandUpper (fun i ↦ X i ω) α t}
  have hcompl_sub : badᶜ ⊆ good := by
    intro ω hω t
    have hle : ProbabilityTheory.kolmogorovDist
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ)
        ν ≤ ε :=
      not_lt.mp hω
    have habs : |finiteEmpiricalCDF (fun i ↦ X i ω) t - ProbabilityTheory.cdf ν t| ≤ ε :=
      (ProbabilityTheory.abs_cdf_sub_cdf_le_kolmogorovDist _ _ t).trans hle
    rw [abs_le] at habs
    exact ⟨max_le (by linarith) (cdf_nonneg ν t), le_min (by linarith) (cdf_le_one ν t)⟩
  have hbad_meas : NullMeasurableSet bad μ := by
    let e : Fin n ≃ κ := (Fintype.equivFin κ).symm
    let Y : Fin n → Ω → ℝ := fun i ω ↦ X (e i) ω
    have hpi := (hindep.precomp e.injective).hasLaw_pi (fun i ↦ hX (e i))
    have hkd_meas : Measurable fun x : Fin n → ℝ ↦
        ProbabilityTheory.kolmogorovDist
          (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) ν :=
      ProbabilityTheory.measurable_kolmogorovDist
        (fun q ↦ by
          have : (fun x : Fin n → ℝ ↦
              ProbabilityTheory.cdf
                (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) (q : ℝ)) =
              fun x ↦ finiteEmpiricalCDF x (q : ℝ) := rfl
          rw [this]
          simp_rw [finiteEmpiricalCDF_apply]
          exact (Finset.measurable_sum _ fun i _ ↦
            (measurable_one.indicator measurableSet_Iic).comp (measurable_pi_apply i)).const_mul _)
        (fun _ ↦ measurable_const)
    have hbad_eq : bad = (fun ω i ↦ Y i ω) ⁻¹'
        {x : Fin n → ℝ | ε < ProbabilityTheory.kolmogorovDist
          (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) ν} := by
      ext ω
      simp only [bad, Set.mem_preimage, Set.mem_ofPred_eq]
      have hcdf_eq :
          (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) =
          (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ Y i ω) : Measure ℝ) := by
        refine (Measure.cdf_eq_iff _ _).mp (StieltjesFunction.ext fun t ↦ ?_)
        change finiteEmpiricalCDF (fun i ↦ X i ω) t = finiteEmpiricalCDF (fun i ↦ Y i ω) t
        simp only [finiteEmpiricalCDF_apply, Fintype.card_fin, n]
        congr 1
        exact (e.sum_comp fun i ↦ (Set.Iic t).indicator (1 : ℝ → ℝ) (X i ω)).symm
      rw [hcdf_eq]
    rw [hbad_eq]
    exact hpi.aemeasurable.nullMeasurableSet_preimage (measurableSet_lt measurable_const hkd_meas)
  have hcompl_eq : μ.real badᶜ = 1 - μ.real bad := by
    rw [measureReal_def, measureReal_def,
      measure_compl₀ hbad_meas (measure_ne_top μ _), measure_univ,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
  have hle_good : μ.real badᶜ ≤ μ.real good :=
    measureReal_mono hcompl_sub (measure_ne_top μ _)
  linarith

end MassartDKW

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
