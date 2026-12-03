/-
Copyright (c) 2026 All of Statistics Formalization Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: All of Statistics Formalization Contributors
-/
module

public import Mathlib.Probability.StrongLaw
public import TauCeti.Probability.Cdf.KolmogorovDist
public import TauCeti.Probability.Process.EmpiricalMeasure

/-!
# Chapter 7: Estimating the CDF and Statistical Functionals

Formalization of the empirical cumulative distribution function (ECDF) and its foundational
properties from Chapter 7 of Larry Wasserman's *All of Statistics*.

## Main definitions

* `AllOfStatistics.Ch07.empiricalCDF`: empirical CDF of the first `n + 1` observations of a
  process `X : ℕ → Ω → ℝ`, defined as `ProbabilityTheory.cdf` of
  `TauCeti.Probability.empiricalMeasure`.
* `AllOfStatistics.Ch07.finiteEmpiricalCDF`: empirical CDF of a nonempty finite sample
  `x : κ → ℝ`, defined via `TauCeti.Probability.empiricalMeasureOfFintype`.

## Main results

* `AllOfStatistics.Ch07.finiteEmpiricalCDF_apply` and `AllOfStatistics.Ch07.empiricalCDF_apply`:
  explicit indicator-sum formulas for the empirical CDF.
* `AllOfStatistics.Ch07.measurable_kolmogorovDist_empirical`: measurability of the Kolmogorov
  distance between the empirical measure and any target measure `ν`.
* `AllOfStatistics.Ch07.integral_empiricalCDF_eq_cdf`: pointwise unbiasedness of `empiricalCDF`
  for identically distributed random variables.
* `AllOfStatistics.Ch07.empiricalCDF_tendsto_ae`: pointwise almost-sure convergence of
  `empiricalCDF` to the true CDF for i.i.d. observations via Etemadi's strong law.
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

end AllOfStatistics.Ch07
