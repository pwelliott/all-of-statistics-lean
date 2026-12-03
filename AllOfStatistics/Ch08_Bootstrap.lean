/-
Copyright (c) 2026 All of Statistics Formalization Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: All of Statistics Formalization Contributors
-/
module

public import AllOfStatistics.Ch03_Expectation
public import AllOfStatistics.Ch06_Models
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Cdf.KolmogorovDist
public import TauCeti.Probability.Process.EmpiricalMeasure
public import TauCeti.Probability.Quantile

import Mathlib.MeasureTheory.Function.Floor
import TauCeti.Probability.Cdf.Polya

/-!
# Chapter 8: The Bootstrap

Foundational infrastructure for the nonparametric bootstrap, bootstrap variance estimation,
and the pivotal bootstrap confidence interval from Chapter 8 of Larry Wasserman's
*All of Statistics*.

Given a nonempty finite sample `x : κ → α`, one bootstrap resample `X* = (X₁*, …, Xₙ*)` consists
of `|κ|` independent draws from the empirical probability measure
`TauCeti.Probability.empiricalMeasureOfFintype x`, modeled as the product measure `Measure.pi`
on `κ → α`.

## Main definitions

* `AllOfStatistics.Ch08.bootstrapMeasure`: the bootstrap resampling measure
  `Measure.pi (fun _ : κ ↦ (TauCeti.Probability.empiricalMeasureOfFintype x : Measure α))`.
* `AllOfStatistics.Ch08.sampleMean`: the sample mean `|κ|⁻¹ * ∑ i, x i` of `x : κ → ℝ`.
* `AllOfStatistics.Ch08.bootstrapEmpiricalVariance`: the plug-in empirical variance
  `|κ|⁻¹ * ∑ i, (x i - sampleMean x)²` of a finite sample.
* `AllOfStatistics.Ch08.pivotalBootstrapCI`, `AllOfStatistics.Ch08.pivotalBootstrapInterval`,
  and `AllOfStatistics.Ch08.pivotalBootstrapOpenInterval`: pivotal bootstrap confidence interval
  `(2 T̂ - q_hi, 2 T̂ - q_lo)` (Wasserman, §8.3).

## Main results

* `AllOfStatistics.Ch08.isProbabilityMeasure_bootstrapMeasure`: `bootstrapMeasure x` is a
  probability measure.
* `AllOfStatistics.Ch08.integral_sampleMean_bootstrapMeasure`: the bootstrap expectation of the
  sample mean equals the original sample mean (`𝔼_*[X̄*] = X̄`).
* `AllOfStatistics.Ch08.variance_coord_bootstrapMeasure`: the second centered moment (and
  variance) of a single bootstrap draw equals the empirical variance `|κ|⁻¹ ∑ i, (x i - X̄)²`.
* `AllOfStatistics.Ch08.variance_sampleMean_bootstrapMeasure` and
  `AllOfStatistics.Ch08.bootstrap_variance_plugin`: the bootstrap variance of the sample mean
  equals `|κ|⁻¹` times the empirical plug-in variance, i.e., `((n - 1) / n) * (S² / n)`.
* `AllOfStatistics.Ch08.abs_cdf_quantile_sub_le_kolmogorovDist`: deterministic quantile–CDF
  error control by the Kolmogorov distance for any limit law with continuous CDF.
* `AllOfStatistics.Ch08.pivotalBootstrapCI_asymptotic_coverage` and
  `AllOfStatistics.Ch08.hasAsymptoticCoverage_pivotalBootstrapCI`: Wasserman Theorem 8.3
  (asymptotic `1 - α` coverage of the pivotal bootstrap confidence interval).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

namespace AllOfStatistics.Ch08

/-- The **nonparametric bootstrap resampling measure** conditional on a nonempty finite sample
`x : κ → α` (Wasserman, Section 8.2): the product measure on `κ → α` whose coordinates are
independent draws from `TauCeti.Probability.empiricalMeasureOfFintype x`. -/
noncomputable def bootstrapMeasure {κ α : Type*} [Fintype κ] [Nonempty κ] [MeasurableSpace α]
    (x : κ → α) : Measure (κ → α) :=
  Measure.pi (fun _ : κ ↦ (TauCeti.Probability.empiricalMeasureOfFintype x : Measure α))

/-- The nonparametric bootstrap measure is a probability measure. -/
instance isProbabilityMeasure_bootstrapMeasure {κ α : Type*} [Fintype κ] [Nonempty κ]
    [MeasurableSpace α] (x : κ → α) : IsProbabilityMeasure (bootstrapMeasure x) := by
  unfold bootstrapMeasure
  infer_instance

/-- The **sample mean** `|κ|⁻¹ * ∑ i, x i` of a finite real-valued sample `x : κ → ℝ`. -/
noncomputable def sampleMean {κ : Type*} [Fintype κ] (x : κ → ℝ) : ℝ :=
  ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i, x i

private lemma memLp_id_empiricalMeasureOfFintype {κ : Type*} [Fintype κ] [Nonempty κ]
    (x : κ → ℝ) (p : ℝ≥0∞) :
    MemLp (fun y : ℝ ↦ y) p (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) := by
  refine MemLp.of_bound aestronglyMeasurable_id (∑ j : κ, |x j|) ?_
  rw [TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, ae_finsetSum_measure_iff]
  intro i _
  refine Measure.ae_smul_measure ?_ _
  simp only [ae_dirac_eq, Real.norm_eq_abs]
  exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (x j)) (Finset.mem_univ i)

/-- The expectation of a single bootstrap draw `y ~ F̂` equals the sample mean `sampleMean x`. -/
theorem integral_id_empiricalMeasureOfFintype {κ : Type*} [Fintype κ] [Nonempty κ] (x : κ → ℝ) :
    ∫ y, y ∂(TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) = sampleMean x := by
  simpa [sampleMean, smul_eq_mul] using
    TauCeti.Probability.integral_empiricalMeasureOfFintype (x := x) stronglyMeasurable_id

/-- **Unbiasedness of the bootstrap sample mean** (Wasserman, Chapter 8):
Under the nonparametric bootstrap distribution `bootstrapMeasure x`, the expected bootstrap
sample mean `𝔼_*[sampleMean X*]` equals the sample mean `sampleMean x`. -/
theorem integral_sampleMean_bootstrapMeasure {κ : Type*} [Fintype κ] [Nonempty κ] (x : κ → ℝ) :
    ∫ xStar, sampleMean xStar ∂(bootstrapMeasure x) = sampleMean x := by
  have hint_id : Integrable (fun y : ℝ ↦ y)
      (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) :=
    (memLp_id_empiricalMeasureOfFintype x 1).integrable le_rfl
  have hmp (i : κ) :
      MeasurePreserving (Function.eval i) (bootstrapMeasure x)
        (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) :=
    measurePreserving_eval _ i
  have hint_coord (i : κ) : Integrable (fun xStar : κ → ℝ ↦ xStar i) (bootstrapMeasure x) :=
    (hmp i).integrable_comp_of_integrable hint_id
  simp_rw [sampleMean]
  rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hint_coord i]
  have hcoord (i : κ) : ∫ xStar : κ → ℝ, xStar i ∂(bootstrapMeasure x) = sampleMean x := by
    have h1 :
        ∫ xStar : κ → ℝ, xStar i ∂(bootstrapMeasure x) =
          ∫ y, y ∂(Measure.map (Function.eval i) (bootstrapMeasure x)) :=
      (integral_map (hmp i).measurable.aemeasurable aestronglyMeasurable_id).symm
    rw [h1, (hmp i).map_eq, integral_id_empiricalMeasureOfFintype]
  simp_rw [hcoord, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : ((Fintype.card κ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← mul_assoc, inv_mul_cancel₀ hcard, one_mul]
  rfl

/-- **Bootstrap coordinate second centered moment** (Wasserman, Chapter 8):
For a single bootstrap draw `y` from `TauCeti.Probability.empiricalMeasureOfFintype x`,
`∫ y, (y - sampleMean x) ^ 2 ∂F̂ = |κ|⁻¹ * ∑ i, (x i - sampleMean x) ^ 2`. -/
theorem variance_coord_bootstrapMeasure {κ : Type*} [Fintype κ] [Nonempty κ] (x : κ → ℝ) :
    ∫ y, (y - sampleMean x) ^ 2
        ∂(TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) =
      ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i, (x i - sampleMean x) ^ 2 := by
  have hsm : StronglyMeasurable (fun y : ℝ ↦ (y - sampleMean x) ^ 2) := by
    fun_prop
  simpa [smul_eq_mul] using
    TauCeti.Probability.integral_empiricalMeasureOfFintype (x := x) hsm

/-- The variance `Var[fun y ↦ y; empiricalMeasureOfFintype x]` of a single bootstrap draw equals
the empirical plug-in variance `|κ|⁻¹ * ∑ i, (x i - sampleMean x) ^ 2`. -/
theorem variance_id_empiricalMeasureOfFintype {κ : Type*} [Fintype κ] [Nonempty κ] (x : κ → ℝ) :
    Var[fun y : ℝ ↦ y; (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ)] =
      ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i, (x i - sampleMean x) ^ 2 := by
  rw [ProbabilityTheory.variance_eq_integral (X := fun y : ℝ ↦ y) measurable_id.aemeasurable,
    integral_id_empiricalMeasureOfFintype, variance_coord_bootstrapMeasure]

/-- The variance of any coordinate `xStar ↦ xStar i` under `bootstrapMeasure x` equals the
empirical plug-in variance `|κ|⁻¹ * ∑ j, (x j - sampleMean x) ^ 2`. -/
theorem variance_coord_eq_bootstrapMeasure {κ : Type*} [Fintype κ] [Nonempty κ]
    (x : κ → ℝ) (i : κ) :
    Var[fun xStar : κ → ℝ ↦ xStar i; bootstrapMeasure x] =
      ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ j, (x j - sampleMean x) ^ 2 := by
  have hmp :
      MeasurePreserving (Function.eval i) (bootstrapMeasure x)
        (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) :=
    measurePreserving_eval _ i
  rw [hmp.variance_fun_comp (f := fun y : ℝ ↦ y) measurable_id.aemeasurable,
    variance_id_empiricalMeasureOfFintype]

/-- **Bootstrap variance of the sample mean** (Wasserman, Section 8.2):
`Var_*[sampleMean] = |κ|⁻¹ * Var[id; F̂]`. -/
theorem variance_sampleMean_bootstrapMeasure {κ : Type*} [Fintype κ] [Nonempty κ] (x : κ → ℝ) :
    Var[sampleMean; bootstrapMeasure x] =
      ((Fintype.card κ : ℕ) : ℝ)⁻¹ *
        Var[fun y : ℝ ↦ y; (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ)] := by
  have hsum :
      Var[fun xStar : κ → ℝ ↦ ∑ i, xStar i; bootstrapMeasure x] =
        ∑ _i : κ,
          Var[fun y : ℝ ↦ y; (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ)] := by
    have hpi :=
      ProbabilityTheory.variance_sum_pi
        (μ := fun _ : κ ↦ (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ))
        (X := fun _ (y : ℝ) ↦ y) (fun _ ↦ memLp_id_empiricalMeasureOfFintype x 2)
    have hfn : (fun xStar : κ → ℝ ↦ ∑ i, xStar i) = ∑ i : κ, fun xStar : κ → ℝ ↦ xStar i := by
      ext xStar
      simp
    rw [hfn]
    exact hpi
  have hcard : ((Fintype.card κ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hmean_eq :
      sampleMean = fun xStar : κ → ℝ ↦ ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i, xStar i := rfl
  calc
    Var[sampleMean; bootstrapMeasure x]
      = (((Fintype.card κ : ℕ) : ℝ)⁻¹) ^ 2 *
          Var[fun xStar : κ → ℝ ↦ ∑ i, xStar i; bootstrapMeasure x] := by
        rw [hmean_eq]
        exact ProbabilityTheory.variance_const_mul (((Fintype.card κ : ℕ) : ℝ)⁻¹)
          (fun xStar : κ → ℝ ↦ ∑ i, xStar i) (bootstrapMeasure x)
    _ = (((Fintype.card κ : ℕ) : ℝ)⁻¹) ^ 2 *
          (((Fintype.card κ : ℕ) : ℝ) *
            Var[fun y : ℝ ↦ y; (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ)]) := by
        rw [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = ((Fintype.card κ : ℕ) : ℝ)⁻¹ *
          Var[fun y : ℝ ↦ y; (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ)] := by
        rw [sq, mul_assoc, ← mul_assoc ((Fintype.card κ : ℕ) : ℝ)⁻¹ ((Fintype.card κ : ℕ) : ℝ),
          inv_mul_cancel₀ hcard, one_mul]

section BootstrapVariancePlugin

/-- Compatibility identity between `sampleMean` and `TauCeti.finiteMean ℝ`. -/
theorem sampleMean_eq_finiteMean {κ : Type*} [Fintype κ] (x : κ → ℝ) :
    sampleMean x = TauCeti.finiteMean ℝ x := by
  rw [sampleMean, TauCeti.finiteMean_eq_inv_smul_sum, smul_eq_mul]

/-- **Empirical plug-in variance** `|κ|⁻¹ ∑ i, (x i - x̄)²` of a finite sample `x : κ → ℝ`
(Wasserman, §8.1–8.2): the variance of a single bootstrap draw from the empirical distribution
`F̂`, differing from the Bessel-corrected sample variance `S²` by `(n - 1) / n`. -/
noncomputable def bootstrapEmpiricalVariance {κ : Type*} [Fintype κ] (x : κ → ℝ) : ℝ :=
  ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i, (x i - sampleMean x) ^ 2

/-- For a nonempty sample, `bootstrapEmpiricalVariance x` equals the variance of a single draw
from `empiricalMeasureOfFintype x`. -/
theorem bootstrapEmpiricalVariance_eq_variance_id {κ : Type*} [Fintype κ] [Nonempty κ]
    (x : κ → ℝ) :
    bootstrapEmpiricalVariance x =
      Var[fun y : ℝ ↦ y; (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ)] :=
  (variance_id_empiricalMeasureOfFintype x).symm

/-- **Empirical plug-in variance vs. Bessel-corrected sample variance** (Wasserman, §8.1–8.2):
for sample size `|κ| ≥ 2`, `bootstrapEmpiricalVariance x = ((|κ| - 1) / |κ|) * S²`. -/
theorem bootstrapEmpiricalVariance_eq_sampleVariance {κ : Type*} [Fintype κ]
    (hcard : 2 ≤ Fintype.card κ) (x : κ → ℝ) :
    bootstrapEmpiricalVariance x =
      (((Fintype.card κ : ℝ) - 1) / (Fintype.card κ : ℝ)) *
        AllOfStatistics.Ch03.sampleVariance x := by
  have h2 : (2 : ℝ) ≤ (Fintype.card κ : ℝ) := by exact_mod_cast hcard
  have hn : (Fintype.card κ : ℝ) ≠ 0 := by linarith
  have hn1 : (Fintype.card κ : ℝ) - 1 ≠ 0 := by linarith
  rw [bootstrapEmpiricalVariance, AllOfStatistics.Ch03.sampleVariance, sampleMean_eq_finiteMean]
  field_simp

/-- The bootstrap variance of the sample mean equals `|κ|⁻¹` times `bootstrapEmpiricalVariance`. -/
theorem bootstrap_variance_plugin_eq {κ : Type*} [Fintype κ] [Nonempty κ] (x : κ → ℝ) :
    Var[sampleMean; bootstrapMeasure x] =
      ((Fintype.card κ : ℕ) : ℝ)⁻¹ * bootstrapEmpiricalVariance x := by
  rw [variance_sampleMean_bootstrapMeasure, bootstrapEmpiricalVariance_eq_variance_id]

/-- **Bootstrap variance of the sample mean vs. unbiased sample variance** (Wasserman, §8.2):
for sample size `n = |κ| ≥ 2`,
`Var_*[X̄*] = (S² / n) * ((n - 1) / n)`. -/
theorem bootstrap_variance_plugin {κ : Type*} [Fintype κ] [Nonempty κ]
    (hcard : 2 ≤ Fintype.card κ) (x : κ → ℝ) :
    Var[sampleMean; bootstrapMeasure x] =
      (AllOfStatistics.Ch03.sampleVariance x / (Fintype.card κ : ℝ)) *
        (((Fintype.card κ : ℝ) - 1) / (Fintype.card κ : ℝ)) := by
  rw [bootstrap_variance_plugin_eq, bootstrapEmpiricalVariance_eq_sampleVariance hcard x]
  ring

/-- **Expected plug-in variance under i.i.d. sampling**:
for an i.i.d. sample of size `|κ| ≥ 2` from `ν` with finite second moment,
`𝔼[bootstrapEmpiricalVariance X] = ((|κ| - 1) / |κ|) * Var_ν(id)`. -/
theorem integral_bootstrapEmpiricalVariance_pi {κ : Type*} [Fintype κ]
    (hcard : 2 ≤ Fintype.card κ) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : MemLp (fun y : ℝ ↦ y) 2 ν) :
    ∫ x : κ → ℝ, bootstrapEmpiricalVariance x ∂Measure.pi (fun _ ↦ ν) =
      (((Fintype.card κ : ℝ) - 1) / (Fintype.card κ : ℝ)) * Var[fun y : ℝ ↦ y; ν] := by
  simp_rw [bootstrapEmpiricalVariance_eq_sampleVariance hcard]
  rw [integral_const_mul]
  congr 1
  simpa [Function.comp_def] using
    AllOfStatistics.Ch03.integral_sampleVariance_pi (κ := κ) hcard (f := fun y : ℝ ↦ y) hν

/-- **Expected bootstrap variance of the sample mean under i.i.d. sampling**:
for an i.i.d. sample of size `n = |κ| ≥ 2` from `ν` with finite second moment,
`𝔼[Var_*[X̄*]] = ((n - 1) / n) * (n⁻¹ * Var_ν(id))`. -/
theorem integral_variance_sampleMean_bootstrapMeasure_pi {κ : Type*} [Fintype κ] [Nonempty κ]
    (hcard : 2 ≤ Fintype.card κ) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : MemLp (fun y : ℝ ↦ y) 2 ν) :
    ∫ x : κ → ℝ, Var[sampleMean; bootstrapMeasure x] ∂Measure.pi (fun _ ↦ ν) =
      (((Fintype.card κ : ℝ) - 1) / (Fintype.card κ : ℝ)) *
        ((Fintype.card κ : ℝ)⁻¹ * Var[fun y : ℝ ↦ y; ν]) := by
  simp_rw [bootstrap_variance_plugin_eq, integral_const_mul,
    integral_bootstrapEmpiricalVariance_pi hcard hν]
  ring

/-- **Measurability of the nonparametric bootstrap resampling measure**:
`x ↦ bootstrapMeasure x` is measurable from `(κ → α)` to `Measure (κ → α)`. -/
theorem measurable_bootstrapMeasure {κ α : Type*} [Fintype κ] [Nonempty κ]
    [MeasurableSpace α] :
    Measurable (bootstrapMeasure : (κ → α) → Measure (κ → α)) := by
  classical
  let _ : MeasurableSpace κ := ⊤
  have _ : MeasurableSingletonClass κ := ⟨fun _ ↦ trivial⟩
  let u : Measure κ := ProbabilityTheory.uniformOn (Set.univ : Set κ)
  let πu : Measure (κ → κ) := Measure.pi (fun _ : κ ↦ u)
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  have heq (x : κ → α) :
      bootstrapMeasure x s =
        ∑ idx : κ → κ, s.indicator (1 : (κ → α) → ℝ≥0∞) (fun i ↦ x (idx i)) * πu {idx} := by
    have hmap : bootstrapMeasure x = πu.map (fun idx i ↦ x (idx i)) := by
      rw [bootstrapMeasure]
      have h_emp : (TauCeti.Probability.empiricalMeasureOfFintype x : Measure α) = u.map x :=
        TauCeti.Probability.empiricalMeasureOfFintype_eq_map_uniformOn x
      simp_rw [h_emp]
      have h_sf : ∀ _i : κ, SigmaFinite (u.map x) := fun _ ↦ by
        rw [← h_emp]
        infer_instance
      exact (Measure.pi_map_pi (fun _ ↦ (measurable_of_countable x).aemeasurable)).symm
    have hf_meas : Measurable (fun idx : κ → κ ↦ fun i : κ ↦ x (idx i)) :=
      measurable_pi_iff.mpr fun i ↦ (measurable_of_countable x).comp (measurable_pi_apply i)
    rw [hmap, Measure.map_apply hf_meas hs,
      ← lintegral_indicator_one (hs.preimage hf_meas)]
    have hind_eq :
        (fun idx : κ → κ ↦
            ((fun idx i ↦ x (idx i)) ⁻¹' s).indicator (1 : (κ → κ) → ℝ≥0∞) idx) =
          fun idx : κ → κ ↦ s.indicator (1 : (κ → α) → ℝ≥0∞) (fun i ↦ x (idx i)) := rfl
    rw [hind_eq, lintegral_fintype]
  simp_rw [heq]
  refine Finset.measurable_sum _ fun idx _ ↦ ?_
  have hcomp : Measurable (fun x : κ → α ↦ fun i : κ ↦ x (idx i)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (idx i)
  exact ((measurable_one.indicator hs).comp hcomp).mul_const _

/-- **Measurability of nonparametric bootstrap statistic laws**:
for any measurable statistic `f : (κ → α) → β`, `x ↦ (bootstrapMeasure x).map f` is
measurable. -/
theorem measurable_map_bootstrapMeasure {κ α β : Type*} [Fintype κ] [Nonempty κ]
    [MeasurableSpace α] [MeasurableSpace β] {f : (κ → α) → β} (hf : Measurable f) :
    Measurable fun x : κ → α ↦ (bootstrapMeasure x).map f := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  simp_rw [Measure.map_apply hf hs]
  exact (Measure.measurable_coe (hf hs)).comp measurable_bootstrapMeasure

end BootstrapVariancePlugin

section PivotalBootstrapCI

open Filter Set
open scoped Topology

/-- **Pivotal bootstrap confidence interval endpoints** (Wasserman, §8.3):
given point estimate `T_hat` and lower/upper bootstrap quantiles `q_lo = T*_{α/2}`,
`q_hi = T*_{1 - α/2}` of the bootstrap estimator `T*_n`, returns the interval endpoints
`(2 * T_hat - q_hi, 2 * T_hat - q_lo)`.

Equivalently, writing `r_lo = q_lo - T_hat` and `r_hi = q_hi - T_hat` for the quantiles of the
bootstrap pivot `R*_n = T*_n - T_hat`, the endpoints coincide with
`(T_hat - r_hi, T_hat - r_lo)` since `2 * T_hat - q_hi = T_hat - (q_hi - T_hat)` and
`2 * T_hat - q_lo = T_hat - (q_lo - T_hat)`. -/
def pivotalBootstrapCI (T_hat q_lo q_hi : ℝ) : ℝ × ℝ :=
  (2 * T_hat - q_hi, 2 * T_hat - q_lo)

/-- Closed pivotal bootstrap confidence interval `[2 * T_hat - q_hi, 2 * T_hat - q_lo]` as a
subset of `ℝ`. -/
def pivotalBootstrapInterval (T_hat q_lo q_hi : ℝ) : Set ℝ :=
  let ci := pivotalBootstrapCI T_hat q_lo q_hi
  Set.Icc ci.fst ci.snd

/-- Open pivotal bootstrap confidence interval `(2 * T_hat - q_hi, 2 * T_hat - q_lo)` as a
subset of `ℝ`. -/
def pivotalBootstrapOpenInterval (T_hat q_lo q_hi : ℝ) : Set ℝ :=
  let ci := pivotalBootstrapCI T_hat q_lo q_hi
  Set.Ioo ci.fst ci.snd

/-- Pivot reformulation of closed pivotal bootstrap interval membership:
`θ ∈ [2 * T_hat - q_hi, 2 * T_hat - q_lo]` iff `q_lo - T_hat ≤ T_hat - θ ≤ q_hi - T_hat`. -/
theorem mem_pivotalBootstrapInterval_iff (θ T_hat q_lo q_hi : ℝ) :
    θ ∈ pivotalBootstrapInterval T_hat q_lo q_hi ↔
      q_lo - T_hat ≤ T_hat - θ ∧ T_hat - θ ≤ q_hi - T_hat := by
  simp only [pivotalBootstrapInterval, pivotalBootstrapCI, Set.mem_Icc]
  constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Pivot reformulation of open pivotal bootstrap interval membership:
`θ ∈ (2 * T_hat - q_hi, 2 * T_hat - q_lo)` iff `q_lo - T_hat < T_hat - θ < q_hi - T_hat`. -/
theorem mem_pivotalBootstrapOpenInterval_iff (θ T_hat q_lo q_hi : ℝ) :
    θ ∈ pivotalBootstrapOpenInterval T_hat q_lo q_hi ↔
      q_lo - T_hat < T_hat - θ ∧ T_hat - θ < q_hi - T_hat := by
  simp only [pivotalBootstrapOpenInterval, pivotalBootstrapCI, Set.mem_Ioo]
  constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Quantiles shift equivariantly under translation: for `u ∈ (0, 1)`,
`(ρ.map (fun t ↦ t - c)).quantile u = ρ.quantile u - c`. -/
theorem quantile_map_sub_const {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    {u : ℝ} (hu₀ : 0 < u) (hu₁ : u < 1) (c : ℝ) :
    (ρ.map (fun t ↦ t - c)).quantile u = ρ.quantile u - c := by
  refine eq_of_forall_ge_iff fun x ↦ ?_
  rw [Measure.quantile_le_iff _ hu₀ hu₁,
    Measure.cdf_map ρ (fun t ↦ t - c) (measurable_id.sub measurable_const).aemeasurable]
  have hpre : (fun t : ℝ ↦ t - c) ⁻¹' Set.Iic x = Set.Iic (x + c) := by
    ext t
    simp
  rw [hpre, ← ProbabilityTheory.cdf_eq_real, ← Measure.quantile_le_iff ρ hu₀ hu₁]
  exact sub_le_iff_le_add.symm

/-- CDF scaling under positive scalar multiplication: for `c > 0`,
`cdf (ρ.map (fun t ↦ c * t)) y = cdf ρ (y / c)`. -/
theorem cdf_map_mul_pos {ρ : Measure ℝ} [IsProbabilityMeasure ρ] {c : ℝ} (hc : 0 < c)
    (y : ℝ) :
    ProbabilityTheory.cdf (ρ.map (fun t ↦ c * t)) y = ProbabilityTheory.cdf ρ (y / c) := by
  rw [Measure.cdf_map ρ (fun t ↦ c * t) (measurable_const.mul measurable_id).aemeasurable]
  have hpre : (fun t : ℝ ↦ c * t) ⁻¹' Set.Iic y = Set.Iic (y / c) := by
    ext t
    simp only [Set.mem_preimage, Set.mem_Iic]
    rw [mul_comm, ← le_div_iff₀ hc]
  rw [hpre, ← ProbabilityTheory.cdf_eq_real]

/-- Kolmogorov distance is invariant under positive scaling `t ↦ c * t` (`c > 0`). -/
theorem kolmogorovDist_map_mul_pos {ρ₁ ρ₂ : Measure ℝ} [IsProbabilityMeasure ρ₁]
    [IsProbabilityMeasure ρ₂] {c : ℝ} (hc : 0 < c) :
    ProbabilityTheory.kolmogorovDist (ρ₁.map (fun t ↦ c * t)) (ρ₂.map (fun t ↦ c * t)) =
      ProbabilityTheory.kolmogorovDist ρ₁ ρ₂ := by
  simpa only [add_zero] using ProbabilityTheory.kolmogorovDist_map_mul_add ρ₁ ρ₂ hc.ne' 0

/-- Quantiles transform equivariantly under positive scaling and translation:
for `u ∈ (0, 1)` and `c > 0`,
`(ρ.map (fun t ↦ c * (t - t₀))).quantile u = c * (ρ.quantile u - t₀)`. -/
theorem quantile_map_mul_sub_const {ρ : Measure ℝ} [IsProbabilityMeasure ρ] {u c : ℝ}
    (hu₀ : 0 < u) (hu₁ : u < 1) (hc : 0 < c) (t₀ : ℝ) :
    (ρ.map (fun t ↦ c * (t - t₀))).quantile u = c * (ρ.quantile u - t₀) := by
  refine eq_of_forall_ge_iff fun x ↦ ?_
  rw [Measure.quantile_le_iff _ hu₀ hu₁,
    Measure.cdf_map ρ (fun t ↦ c * (t - t₀))
      (measurable_const.mul (measurable_id.sub measurable_const)).aemeasurable]
  have hpre : (fun t : ℝ ↦ c * (t - t₀)) ⁻¹' Set.Iic x = Set.Iic (x / c + t₀) := by
    ext t
    simp only [Set.mem_preimage, Set.mem_Iic]
    rw [mul_comm, ← le_div_iff₀ hc, sub_le_iff_le_add]
  rw [hpre, ← ProbabilityTheory.cdf_eq_real, ← Measure.quantile_le_iff ρ hu₀ hu₁,
    ← sub_le_iff_le_add, le_div_iff₀ hc, mul_comm]

/-- **Deterministic Quantile–CDF Kolmogorov Error Bound**:
for any probability measure `ρ` on `ℝ` (possibly discrete/atomic, such as a bootstrap law) and
any measure `G` on `ℝ` with continuous CDF, at every interior level `u ∈ (0, 1)`,
`|cdf G (ρ.quantile u) - u| ≤ kolmogorovDist ρ G`.
No strict monotonicity of `cdf G` is required. -/
theorem abs_cdf_quantile_sub_le_kolmogorovDist {ρ G : Measure ℝ} [IsProbabilityMeasure ρ]
    (hG : Continuous (ProbabilityTheory.cdf G)) {u : ℝ} (hu₀ : 0 < u) (hu₁ : u < 1) :
    |ProbabilityTheory.cdf G (ρ.quantile u) - u| ≤ ProbabilityTheory.kolmogorovDist ρ G := by
  set x := ρ.quantile u
  have hleft_G : Function.leftLim (ProbabilityTheory.cdf G) x = ProbabilityTheory.cdf G x := by
    rw [(ProbabilityTheory.cdf G).mono.continuousAt_iff_leftLim_eq_rightLim.mp hG.continuousAt,
      ((ProbabilityTheory.cdf G).right_continuous x).rightLim_eq]
  have hleft_ρ : Function.leftLim (ProbabilityTheory.cdf ρ) x ≤ u := by
    rw [Measure.leftLim_cdf]
    exact Measure.measureReal_Iio_quantile_le ρ hu₀
  have hright_ρ : u ≤ ProbabilityTheory.cdf ρ x := Measure.le_cdf_quantile ρ hu₁
  have hkl :=
    (abs_le.mp (ProbabilityTheory.abs_leftLim_cdf_sub_leftLim_cdf_le_kolmogorovDist ρ G x)).left
  have hkr :=
    (abs_le.mp (ProbabilityTheory.abs_cdf_sub_cdf_le_kolmogorovDist ρ G x)).right
  rw [hleft_G] at hkl
  refine abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- **CDF-at-quantile convergence**: if `kolmogorovDist (ρ i) G → 0` and `cdf G` is continuous,
then `cdf G ((ρ i).quantile u) → u` for every `u ∈ (0, 1)`. -/
theorem tendsto_cdf_quantile_of_tendsto_kolmogorovDist {ι : Type*} {l : Filter ι}
    {ρ : ι → Measure ℝ} {G : Measure ℝ} (hρ : ∀ i, IsProbabilityMeasure (ρ i))
    (hG : Continuous (ProbabilityTheory.cdf G)) {u : ℝ} (hu₀ : 0 < u) (hu₁ : u < 1)
    (hlim : Tendsto (fun i ↦ ProbabilityTheory.kolmogorovDist (ρ i) G) l (𝓝 0)) :
    Tendsto (fun i ↦ ProbabilityTheory.cdf G ((ρ i).quantile u)) l (𝓝 u) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) hlim
  have : IsProbabilityMeasure (ρ i) := hρ i
  simpa only [Real.norm_eq_abs] using abs_cdf_quantile_sub_le_kolmogorovDist hG hu₀ hu₁

/-- **Quantile convergence under Kolmogorov convergence**: if `kolmogorovDist (ρ i) G → 0`,
`cdf G` is continuous, and `cdf G` is strictly increasing on `cdf G ⁻¹' Ioo 0 1`, then
`(ρ i).quantile u → G.quantile u` for every `u ∈ (0, 1)`. -/
theorem tendsto_quantile_of_tendsto_kolmogorovDist {ι : Type*} {l : Filter ι}
    {ρ : ι → Measure ℝ} {G : Measure ℝ} (hρ : ∀ i, IsProbabilityMeasure (ρ i))
    (hG : Continuous (ProbabilityTheory.cdf G))
    (hmono : StrictMonoOn (ProbabilityTheory.cdf G)
      (ProbabilityTheory.cdf G ⁻¹' Set.Ioo (0 : ℝ) 1))
    {u : ℝ} (hu₀ : 0 < u) (hu₁ : u < 1)
    (hlim : Tendsto (fun i ↦ ProbabilityTheory.kolmogorovDist (ρ i) G) l (𝓝 0)) :
    Tendsto (fun i ↦ (ρ i).quantile u) l (𝓝 (G.quantile u)) := by
  have hcdf_lim := tendsto_cdf_quantile_of_tendsto_kolmogorovDist hρ hG hu₀ hu₁ hlim
  have hup_eq : G.upperQuantile u = G.quantile u :=
    Measure.upperQuantile_eq_of_cdf_eq G hmono
      (Measure.cdf_quantile G hG hu₀ hu₁) ⟨hu₀, hu₁⟩
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · have ha_cdf : ProbabilityTheory.cdf G a < u := (Measure.lt_quantile_iff G hu₀ hu₁).mp ha
    filter_upwards [(tendsto_order.mp hcdf_lim).left (ProbabilityTheory.cdf G a) ha_cdf] with i hi
    by_contra! hle
    exact hi.not_ge ((ProbabilityTheory.cdf G).mono hle)
  · have hb_up : G.upperQuantile u < b := hup_eq.symm ▸ hb
    have hb_cdf : u < ProbabilityTheory.cdf G b := by
      have hu1' : u < 1 := hu₁
      exact Measure.lt_cdf_of_upperQuantile_lt G hu1' hb_up
    filter_upwards [(tendsto_order.mp hcdf_lim).right (ProbabilityTheory.cdf G b) hb_cdf]
      with i hi
    by_contra! hle
    exact hi.not_ge ((ProbabilityTheory.cdf G).mono hle)

private noncomputable def dyadicCeil (m : ℕ) (x : ℝ) : ℤ :=
  ⌊(2 : ℝ) ^ m * x⌋ + 1

private lemma lt_dyadicCeil_div (m : ℕ) (x : ℝ) :
    x < ((dyadicCeil m x : ℤ) : ℝ) / (2 : ℝ) ^ m := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  rw [lt_div_iff₀ hpos, mul_comm]
  unfold dyadicCeil
  push_cast
  exact Int.lt_floor_add_one _

private lemma dyadicCeil_div_sub_le (m : ℕ) (x : ℝ) :
    ((dyadicCeil m x : ℤ) : ℝ) / (2 : ℝ) ^ m - x ≤ 1 / (2 : ℝ) ^ m := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hfloor : ((dyadicCeil m x : ℤ) : ℝ) ≤ (2 : ℝ) ^ m * x + 1 := by
    unfold dyadicCeil
    push_cast
    linarith [Int.floor_le ((2 : ℝ) ^ m * x)]
  rw [div_sub' hpos.ne', div_le_div_iff_of_pos_right hpos]
  linarith

private lemma dyadicCeil_div_antitone (x : ℝ) :
    Antitone (fun m : ℕ ↦ ((dyadicCeil m x : ℤ) : ℝ) / (2 : ℝ) ^ m) := by
  refine antitone_nat_of_succ_le fun m ↦ ?_
  have hlt : (2 : ℝ) ^ (m + 1) * x < ((2 * dyadicCeil m x : ℤ) : ℝ) := by
    unfold dyadicCeil
    push_cast
    rw [pow_succ']
    linarith [Int.lt_floor_add_one ((2 : ℝ) ^ m * x)]
  have hfloor : ⌊(2 : ℝ) ^ (m + 1) * x⌋ < 2 * dyadicCeil m x := Int.floor_lt.mpr hlt
  have hle : dyadicCeil (m + 1) x ≤ 2 * dyadicCeil m x := hfloor
  have hle_real :
      ((dyadicCeil (m + 1) x : ℤ) : ℝ) ≤ 2 * ((dyadicCeil m x : ℤ) : ℝ) := by
    exact_mod_cast hle
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
  have h2 : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by ring
  rw [div_le_div_iff₀ hpos (by positivity), h2]
  nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) m]

private lemma iInter_Iic_dyadicCeil (x : ℝ) :
    (⋂ m : ℕ, Set.Iic (((dyadicCeil m x : ℤ) : ℝ) / (2 : ℝ) ^ m)) = Set.Iic x := by
  ext y
  simp only [Set.mem_iInter, Set.mem_Iic]
  constructor
  · intro hy
    have hlim : Tendsto (fun m : ℕ ↦ x + 1 / (2 : ℝ) ^ m) atTop (𝓝 x) := by
      have hhalf : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have hpow : (fun m : ℕ ↦ 1 / (2 : ℝ) ^ m) = fun m : ℕ ↦ (1 / 2 : ℝ) ^ m := by
        ext m
        simp [one_div, inv_pow]
      have hhalf' : Tendsto (fun m : ℕ ↦ 1 / (2 : ℝ) ^ m) atTop (𝓝 0) := by
        rw [hpow]
        exact hhalf
      simpa using tendsto_const_nhds.add hhalf'
    refine le_of_tendsto_of_tendsto' tendsto_const_nhds hlim fun m ↦ ?_
    exact (hy m).trans (by linarith [dyadicCeil_div_sub_le m x])
  · intro hy m
    exact hy.trans (lt_dyadicCeil_div m x).le

private lemma measurable_dyadicCeil (m : ℕ) : Measurable (dyadicCeil m) := by
  unfold dyadicCeil
  exact (Int.measurable_floor.comp (measurable_const.mul measurable_id)).add_const 1

private lemma measurable_eval_int_index {Ω : Type*} [MeasurableSpace Ω]
    {g : ℤ → Ω → ℝ≥0∞} (hg : ∀ j : ℤ, Measurable (g j))
    {k : Ω → ℤ} (hk : Measurable k) :
    Measurable (fun ω ↦ g (k ω) ω) := by
  intro s hs
  have hpre :
      (fun ω ↦ g (k ω) ω) ⁻¹' s = ⋃ j : ℤ, (k ⁻¹' {j}) ∩ (g j ⁻¹' s) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · intro hω
      exact ⟨k ω, rfl, hω⟩
    · rintro ⟨j, rfl, hj⟩
      exact hj
  rw [hpre]
  exact MeasurableSet.iUnion fun j ↦ (hk (measurableSet_singleton j)).inter (hg j hs)

/-- Measurability of the Kolmogorov distance between the shifted bootstrap law
`(B ω).map (fun t ↦ t - T ω)` and a fixed reference measure `ν`. -/
theorem measurable_kolmogorovDist_map_sub {Ω : Type*} [MeasurableSpace Ω]
    {T : Ω → ℝ} {B : Ω → Measure ℝ} (hT : Measurable T) (hB : Measurable B)
    (hB_prob : ∀ ω, IsProbabilityMeasure (B ω)) (ν : Measure ℝ) :
    Measurable fun ω ↦
      ProbabilityTheory.kolmogorovDist ((B ω).map (fun t ↦ t - T ω)) ν := by
  refine ProbabilityTheory.measurable_kolmogorovDist (fun q ↦ ?_) (fun _ ↦ measurable_const)
  have hcdf_eq (ω : Ω) :
      ProbabilityTheory.cdf ((B ω).map (fun t ↦ t - T ω)) (q : ℝ) =
        ENNReal.toReal (⨅ m : ℕ, (B ω) (Set.Iic (((dyadicCeil m ((q : ℝ) + T ω) : ℤ) : ℝ) /
          (2 : ℝ) ^ m))) := by
    have : IsProbabilityMeasure (B ω) := hB_prob ω
    have hm : Measurable (fun t : ℝ ↦ t - T ω) := measurable_id.sub_const (T ω)
    rw [ProbabilityTheory.cdf_eq_real, measureReal_def, Measure.map_apply hm measurableSet_Iic]
    have hpre : (fun t ↦ t - T ω) ⁻¹' Set.Iic (q : ℝ) = Set.Iic ((q : ℝ) + T ω) := by
      ext t
      simp
    have hanti :
        Antitone (fun m : ℕ ↦ Set.Iic (((dyadicCeil m ((q : ℝ) + T ω) : ℤ) : ℝ) / (2 : ℝ) ^ m)) :=
      fun _ _ hmn ↦ Set.Iic_subset_Iic.mpr (dyadicCeil_div_antitone ((q : ℝ) + T ω) hmn)
    rw [hpre, ← iInter_Iic_dyadicCeil ((q : ℝ) + T ω),
      hanti.measure_iInter (fun _ ↦ measurableSet_Iic.nullMeasurableSet)
        ⟨0, measure_ne_top (B ω) _⟩]
  simp_rw [hcdf_eq]
  refine ENNReal.measurable_toReal.comp (Measurable.iInf fun m ↦ ?_)
  exact measurable_eval_int_index
    (g := fun j ω ↦ (B ω) (Set.Iic ((j : ℝ) / (2 : ℝ) ^ m)))
    (fun j ↦ (Measure.measurable_coe measurableSet_Iic).comp hB)
    ((measurable_dyadicCeil m).comp (measurable_const.add hT))

private theorem pivotalBootstrapCI_coverage_core_family {X : ℕ → Type*}
    [∀ n, MeasurableSpace (X n)] {μ : ∀ n, Measure (X n)} [∀ n, IsProbabilityMeasure (μ n)]
    {T : ∀ n, X n → ℝ} {B : ∀ n, X n → Measure ℝ} {G : Measure ℝ}
    [IsProbabilityMeasure G] {θ α : ℝ} {r : ℕ → ℝ}
    (S : ℝ → ℝ → Set ℝ) (hS : ∀ a b : ℝ, Set.Ioo a b ⊆ S a b ∧ S a b ⊆ Set.Icc a b)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hr : ∀ n, 0 < r n)
    (hT : ∀ n, AEMeasurable (T n) (μ n))
    (hG : Continuous (ProbabilityTheory.cdf G))
    (hB_prob : ∀ n x, IsProbabilityMeasure (B n x))
    (hconv : Tendsto (fun n ↦ ProbabilityTheory.kolmogorovDist
        ((μ n).map (fun x ↦ r n * (T n x - θ))) G) atTop (𝓝 0))
    (hboot : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n ↦
        (μ n) {x | δ ≤
          ProbabilityTheory.kolmogorovDist
            ((B n x).map (fun t ↦ t - T n x))
            ((μ n).map (fun x' ↦ T n x' - θ))})
        atTop (𝓝 0)) :
    Tendsto
      (fun n ↦
        (μ n).real {x | θ ∈
          let ci := pivotalBootstrapCI (T n x) ((B n x).quantile (α / 2))
            ((B n x).quantile (1 - α / 2))
          S ci.fst ci.snd})
      atTop (𝓝 (1 - α)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  set δ : ℝ := min (ε / 16) (min (α / 8) ((1 - α) / 8))
  have hα0 : 0 < α := hα.left
  have hα1 : α < 1 := hα.right
  have hδ_pos : 0 < δ := by positivity
  have hδ_ε : δ ≤ ε / 16 := min_le_left _ _
  have hδ_α : δ ≤ α / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_1α : δ ≤ (1 - α) / 8 := (min_le_right _ _).trans (min_le_right _ _)
  set u₁ : ℝ := α / 2 - 2 * δ
  set u₂ : ℝ := α / 2 + 2 * δ
  set v₁ : ℝ := 1 - α / 2 - 2 * δ
  set v₂ : ℝ := 1 - α / 2 + 2 * δ
  have hu₁ : u₁ ∈ Set.Ioo (0 : ℝ) 1 := by dsimp only [u₁]; exact ⟨by linarith, by linarith⟩
  have hu₂ : u₂ ∈ Set.Ioo (0 : ℝ) 1 := by dsimp only [u₂]; exact ⟨by linarith, by linarith⟩
  have hv₁ : v₁ ∈ Set.Ioo (0 : ℝ) 1 := by dsimp only [v₁]; exact ⟨by linarith, by linarith⟩
  have hv₂ : v₂ ∈ Set.Ioo (0 : ℝ) 1 := by dsimp only [v₂]; exact ⟨by linarith, by linarith⟩
  set x₁m : ℝ := G.quantile u₁
  set x₁p : ℝ := G.quantile u₂
  set x₂m : ℝ := G.quantile v₁
  set x₂p : ℝ := G.quantile v₂
  have hG_x₁m : ProbabilityTheory.cdf G x₁m = u₁ := Measure.cdf_quantile G hG hu₁.left hu₁.right
  have hG_x₁p : ProbabilityTheory.cdf G x₁p = u₂ := Measure.cdf_quantile G hG hu₂.left hu₂.right
  have hG_x₂m : ProbabilityTheory.cdf G x₂m = v₁ := Measure.cdf_quantile G hG hv₁.left hv₁.right
  have hG_x₂p : ProbabilityTheory.cdf G x₂p = v₂ := Measure.cdf_quantile G hG hv₂.left hv₂.right
  have hx_inner : x₁p ≤ x₂m := by
    by_contra! hlt
    have hu2v1 : u₂ < v₁ := by dsimp only [u₂, v₁]; linarith
    have hcdf_le : ProbabilityTheory.cdf G x₂m ≤ ProbabilityTheory.cdf G x₁p :=
      (ProbabilityTheory.cdf G).mono hlt.le
    rw [hG_x₂m, hG_x₁p] at hcdf_le
    linarith
  have hx_outer : x₁m ≤ x₂p := by
    by_contra! hlt
    have hu1v2 : u₁ < v₂ := by dsimp only [u₁, v₂]; linarith
    have hcdf_le : ProbabilityTheory.cdf G x₂p ≤ ProbabilityTheory.cdf G x₁m :=
      (ProbabilityTheory.cdf G).mono hlt.le
    rw [hG_x₂p, hG_x₁m] at hcdf_le
    linarith
  have hconv_ev :
      ∀ᶠ n in atTop,
        ProbabilityTheory.kolmogorovDist ((μ n).map (fun x ↦ r n * (T n x - θ))) G <
          min (δ / 2) (ε / 8) :=
    hconv.eventually (gt_mem_nhds (lt_min (half_pos hδ_pos) (by positivity)))
  have hboot_ev :
      ∀ᶠ n in atTop,
        (μ n) {x | δ / 2 ≤
            ProbabilityTheory.kolmogorovDist
              ((B n x).map (fun t ↦ t - T n x))
              ((μ n).map (fun x' ↦ T n x' - θ))} < ENNReal.ofReal (ε / 4) :=
    (hboot (δ / 2) (half_pos hδ_pos)).eventually
      (gt_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity)))
  filter_upwards [hconv_ev, hboot_ev] with n hn_conv hn_boot
  let R0 : X n → ℝ := fun x ↦ T n x - θ
  let R : X n → ℝ := fun x ↦ r n * (T n x - θ)
  let H : Measure ℝ := (μ n).map R
  have hR0_meas : AEMeasurable R0 (μ n) := (hT n).sub_const θ
  have hR_meas : AEMeasurable R (μ n) := hR0_meas.const_mul (r n)
  have : IsProbabilityMeasure H := (Measure.isProbabilityMeasure_map_iff hR_meas).mpr inferInstance
  let B_piv0 (x : X n) : Measure ℝ := (B n x).map (fun t ↦ t - T n x)
  let B_piv (x : X n) : Measure ℝ := (B n x).map (fun t ↦ r n * (t - T n x))
  have hBpiv_prob (x : X n) : IsProbabilityMeasure (B_piv x) :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_const.mul (measurable_id.sub measurable_const)).aemeasurable).mpr
      (hB_prob n x)
  have hdist_eq (x : X n) :
      ProbabilityTheory.kolmogorovDist (B_piv x) H =
        ProbabilityTheory.kolmogorovDist (B_piv0 x) ((μ n).map R0) := by
    have : IsProbabilityMeasure (B n x) := hB_prob n x
    have hB0_prob : IsProbabilityMeasure (B_piv0 x) :=
      (Measure.isProbabilityMeasure_map_iff
        (measurable_id.sub measurable_const).aemeasurable).mpr inferInstance
    have hH0_prob : IsProbabilityMeasure ((μ n).map R0) :=
      (Measure.isProbabilityMeasure_map_iff hR0_meas).mpr inferInstance
    have hB_map : B_piv x = (B_piv0 x).map (fun u ↦ r n * u) := by
      change (B n x).map ((fun u ↦ r n * u) ∘ fun t ↦ t - T n x) =
        ((B n x).map (fun t ↦ t - T n x)).map (fun u ↦ r n * u)
      exact (AEMeasurable.map_map_of_aemeasurable
        (measurable_const.mul measurable_id).aemeasurable
        (measurable_id.sub measurable_const).aemeasurable).symm
    have hH_map : H = ((μ n).map R0).map (fun u ↦ r n * u) := by
      change (μ n).map ((fun u ↦ r n * u) ∘ R0) = ((μ n).map R0).map (fun u ↦ r n * u)
      exact (AEMeasurable.map_map_of_aemeasurable
        (measurable_const.mul measurable_id).aemeasurable hR0_meas).symm
    rw [hB_map, hH_map]
    exact kolmogorovDist_map_mul_pos (hr n)
  have hBad_real :
      (μ n).real {x | δ < ProbabilityTheory.kolmogorovDist (B_piv x) G} ≤ ε / 4 := by
    have hsub_bad :
        {x | δ < ProbabilityTheory.kolmogorovDist (B_piv x) G} ⊆
          {x | δ / 2 ≤ ProbabilityTheory.kolmogorovDist (B_piv0 x) ((μ n).map R0)} := by
      intro x hx
      simp only [Set.mem_ofPred_eq] at hx ⊢
      rw [← hdist_eq x]
      have htri := ProbabilityTheory.kolmogorovDist_triangle (B_piv x) H G
      have hconv_le : ProbabilityTheory.kolmogorovDist H G < δ / 2 :=
        hn_conv.trans_le (min_le_left _ _)
      linarith
    have hmeas_lt :
        (μ n) {x | δ < ProbabilityTheory.kolmogorovDist (B_piv x) G} < ENNReal.ofReal (ε / 4) :=
      (measure_mono hsub_bad).trans_lt hn_boot
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hmeas_lt.le
  let GoodSet : Set (X n) :=
    {x | θ ∈
      let ci := pivotalBootstrapCI (T n x) ((B n x).quantile (α / 2))
        ((B n x).quantile (1 - α / 2))
      S ci.fst ci.snd}
  let Inner : Set (X n) := {x | R x ∈ Set.Ioc x₁p x₂m}
  let Outer : Set (X n) := {x | R x ∈ Set.Ioc x₁m x₂p}
  let Bad : Set (X n) := {x | δ < ProbabilityTheory.kolmogorovDist (B_piv x) G}
  have hquant_eq (x : X n) :
      (B_piv x).quantile (α / 2) = r n * ((B n x).quantile (α / 2) - T n x) ∧
        (B_piv x).quantile (1 - α / 2) = r n * ((B n x).quantile (1 - α / 2) - T n x) := by
    have : IsProbabilityMeasure (B n x) := hB_prob n x
    exact ⟨quantile_map_mul_sub_const (by linarith) (by linarith) (hr n) (T n x),
      quantile_map_mul_sub_const (by linarith) (by linarith) (hr n) (T n x)⟩
  have hbracket (x : X n) (hx : x ∉ Bad) :
      x₁m < (B_piv x).quantile (α / 2) ∧ (B_piv x).quantile (α / 2) < x₁p ∧
        x₂m < (B_piv x).quantile (1 - α / 2) ∧ (B_piv x).quantile (1 - α / 2) < x₂p := by
    have : IsProbabilityMeasure (B_piv x) := hBpiv_prob x
    have hle : ProbabilityTheory.kolmogorovDist (B_piv x) G ≤ δ := not_lt.mp hx
    have ha := abs_cdf_quantile_sub_le_kolmogorovDist (ρ := B_piv x) hG
      (u := α / 2) (by linarith) (by linarith)
    have hb := abs_cdf_quantile_sub_le_kolmogorovDist (ρ := B_piv x) hG
      (u := 1 - α / 2) (by linarith) (by linarith)
    have ha_bounds := abs_le.mp (ha.trans hle)
    have hb_bounds := abs_le.mp (hb.trans hle)
    refine ⟨?_, ?_, ?_, ?_⟩
    · by_contra! hle1
      have h1 := (ProbabilityTheory.cdf G).mono hle1
      rw [hG_x₁m] at h1
      dsimp only [u₁] at h1
      linarith
    · by_contra! hle2
      have h2 := (ProbabilityTheory.cdf G).mono hle2
      rw [hG_x₁p] at h2
      dsimp only [u₂] at h2
      linarith
    · by_contra! hle3
      have h3 := (ProbabilityTheory.cdf G).mono hle3
      rw [hG_x₂m] at h3
      dsimp only [v₁] at h3
      linarith
    · by_contra! hle4
      have h4 := (ProbabilityTheory.cdf G).mono hle4
      rw [hG_x₂p] at h4
      dsimp only [v₂] at h4
      linarith
  have hInner_sub : Inner ⊆ GoodSet ∪ Bad := by
    intro x hx
    by_cases hbad : x ∈ Bad
    · exact Or.inr hbad
    · refine Or.inl ?_
      have hb := hbracket x hbad
      have hq := hquant_eq x
      have hlt1 : r n * ((B n x).quantile (α / 2) - T n x) < r n * (T n x - θ) := by
        rw [← hq.left]
        exact hb.right.left.trans hx.left
      have hlt2 : r n * (T n x - θ) < r n * ((B n x).quantile (1 - α / 2) - T n x) := by
        rw [← hq.right]
        exact hx.right.trans_lt hb.right.right.left
      have hIoo :
          θ ∈ pivotalBootstrapOpenInterval (T n x) ((B n x).quantile (α / 2))
            ((B n x).quantile (1 - α / 2)) := by
        rw [mem_pivotalBootstrapOpenInterval_iff]
        exact ⟨lt_of_mul_lt_mul_left hlt1 (hr n).le, lt_of_mul_lt_mul_left hlt2 (hr n).le⟩
      exact (hS _ _).left hIoo
  have hGood_sub : GoodSet ⊆ Outer ∪ Bad := by
    intro x hx
    by_cases hbad : x ∈ Bad
    · exact Or.inr hbad
    · refine Or.inl ?_
      have hb := hbracket x hbad
      have hq := hquant_eq x
      have hIcc :
          θ ∈ pivotalBootstrapInterval (T n x) ((B n x).quantile (α / 2))
            ((B n x).quantile (1 - α / 2)) :=
        (hS _ _).right hx
      rw [mem_pivotalBootstrapInterval_iff] at hIcc
      have hle1 : (B_piv x).quantile (α / 2) ≤ R x := by
        rw [hq.left]
        exact mul_le_mul_of_nonneg_left hIcc.left (hr n).le
      have hle2 : R x ≤ (B_piv x).quantile (1 - α / 2) := by
        rw [hq.right]
        exact mul_le_mul_of_nonneg_left hIcc.right (hr n).le
      exact ⟨hb.left.trans_le hle1, (hle2.trans_lt hb.right.right.right).le⟩
  have hInner_le : (μ n).real Inner ≤ (μ n).real GoodSet + (μ n).real Bad :=
    (measureReal_mono hInner_sub (measure_ne_top (μ n) _)).trans (measureReal_union_le _ _)
  have hGood_le : (μ n).real GoodSet ≤ (μ n).real Outer + (μ n).real Bad :=
    (measureReal_mono hGood_sub (measure_ne_top (μ n) _)).trans (measureReal_union_le _ _)
  have hInner_val :
      (μ n).real Inner = ProbabilityTheory.cdf H x₂m - ProbabilityTheory.cdf H x₁p := by
    change (μ n).real (R ⁻¹' Set.Ioc x₁p x₂m) = _
    rw [← map_measureReal_apply_of_aemeasurable hR_meas measurableSet_Ioc,
      Measure.measureReal_Ioc_eq_cdf_sub H hx_inner]
  have hOuter_val :
      (μ n).real Outer = ProbabilityTheory.cdf H x₂p - ProbabilityTheory.cdf H x₁m := by
    change (μ n).real (R ⁻¹' Set.Ioc x₁m x₂p) = _
    rw [← map_measureReal_apply_of_aemeasurable hR_meas measurableSet_Ioc,
      Measure.measureReal_Ioc_eq_cdf_sub H hx_outer]
  have hIoc_err (a b : ℝ) :
      |(ProbabilityTheory.cdf H b - ProbabilityTheory.cdf H a) -
          (ProbabilityTheory.cdf G b - ProbabilityTheory.cdf G a)| ≤
        2 * ProbabilityTheory.kolmogorovDist H G := by
    have h1 := abs_le.mp (ProbabilityTheory.abs_cdf_sub_cdf_le_kolmogorovDist H G b)
    have h2 := abs_le.mp (ProbabilityTheory.abs_cdf_sub_cdf_le_kolmogorovDist H G a)
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hconv_err : 2 * ProbabilityTheory.kolmogorovDist H G < ε / 4 := by
    have : ProbabilityTheory.kolmogorovDist H G < ε / 8 := hn_conv.trans_le (min_le_right _ _)
    linarith
  have hBad_real' : (μ n).real Bad ≤ ε / 4 := hBad_real
  have hInner_err := abs_le.mp (hIoc_err x₁p x₂m)
  have hOuter_err := abs_le.mp (hIoc_err x₁m x₂p)
  rw [hG_x₁p, hG_x₂m] at hInner_err
  rw [hG_x₁m, hG_x₂p] at hOuter_err
  dsimp only [u₁, u₂, v₁, v₂] at hInner_err hOuter_err
  change |(μ n).real GoodSet - (1 - α)| < ε
  rw [abs_lt]
  constructor <;> linarith

private theorem pivotalBootstrapCI_coverage_core {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : ℕ → Ω → ℝ} {B : ℕ → Ω → Measure ℝ} {G : Measure ℝ}
    [IsProbabilityMeasure G] {θ α : ℝ} {r : ℕ → ℝ}
    (S : ℝ → ℝ → Set ℝ) (hS : ∀ a b : ℝ, Set.Ioo a b ⊆ S a b ∧ S a b ⊆ Set.Icc a b)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hr : ∀ n, 0 < r n)
    (hT : ∀ n, AEMeasurable (T n) μ)
    (hG : Continuous (ProbabilityTheory.cdf G))
    (hB_prob : ∀ n ω, IsProbabilityMeasure (B n ω))
    (hconv : Tendsto (fun n ↦ ProbabilityTheory.kolmogorovDist
        (μ.map (fun ω ↦ r n * (T n ω - θ))) G) atTop (𝓝 0))
    (hboot : TendstoInMeasure μ
      (fun n ω ↦
        ProbabilityTheory.kolmogorovDist
          ((B n ω).map (fun t ↦ t - T n ω))
          (μ.map (fun ω' ↦ T n ω' - θ)))
      atTop 0) :
    Tendsto
      (fun n ↦
        μ.real {ω | θ ∈
          let ci := pivotalBootstrapCI (T n ω) ((B n ω).quantile (α / 2))
            ((B n ω).quantile (1 - α / 2))
          S ci.fst ci.snd})
      atTop (𝓝 (1 - α)) := by
  refine pivotalBootstrapCI_coverage_core_family S hS hα hr hT hG hB_prob hconv (fun δ hδ ↦ ?_)
  simpa only [Pi.zero_apply, sub_zero, Real.norm_eq_abs,
    abs_of_nonneg (ProbabilityTheory.kolmogorovDist_nonneg _ _)] using
    (tendstoInMeasure_iff_norm.mp hboot) δ hδ

/-- **Asymptotic Coverage of the Pivotal Bootstrap Confidence Interval (Kolmogorov Form)**
(Wasserman, Theorem 8.3):
if there is a positive rate sequence `r n > 0` (e.g. `r n = √n`) such that the scaled pivot
distribution `μ.map (r n * (T_n - θ))` converges in Kolmogorov distance to a limit law `G` with
continuous CDF `ProbabilityTheory.cdf G`, and the bootstrap pivot distribution
`(B n ω).map (· - T_n ω)` is consistent in Kolmogorov distance (`d_K(H*_n, H_n) →^P 0`),
then the closed pivotal bootstrap interval `[2 T_n - T*_{1 - α/2}, 2 T_n - T*_{α/2}]` has
asymptotic coverage `1 - α`. -/
theorem pivotalBootstrapCI_asymptotic_coverage_of_tendsto_kolmogorovDist
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : ℕ → Ω → ℝ} {B : ℕ → Ω → Measure ℝ} {G : Measure ℝ}
    [IsProbabilityMeasure G] {θ α : ℝ} {r : ℕ → ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hr : ∀ n, 0 < r n)
    (hT : ∀ n, AEMeasurable (T n) μ)
    (hG : Continuous (ProbabilityTheory.cdf G))
    (hB_prob : ∀ n ω, IsProbabilityMeasure (B n ω))
    (hconv : Tendsto (fun n ↦ ProbabilityTheory.kolmogorovDist
        (μ.map (fun ω ↦ r n * (T n ω - θ))) G) atTop (𝓝 0))
    (hboot : TendstoInMeasure μ
      (fun n ω ↦
        ProbabilityTheory.kolmogorovDist
          ((B n ω).map (fun t ↦ t - T n ω))
          (μ.map (fun ω' ↦ T n ω' - θ)))
      atTop 0) :
    Tendsto
      (fun n ↦
        μ.real {ω | θ ∈ pivotalBootstrapInterval (T n ω)
          ((B n ω).quantile (α / 2)) ((B n ω).quantile (1 - α / 2))})
      atTop (𝓝 (1 - α)) :=
  pivotalBootstrapCI_coverage_core Set.Icc
    (fun _ _ ↦ ⟨Set.Ioo_subset_Icc_self, Subset.rfl⟩) hα hr hT hG hB_prob hconv hboot

/-- **Asymptotic Coverage of the Pivotal Bootstrap Confidence Interval**
(Wasserman, Theorem 8.3):
if for a positive scaling rate `r n > 0`, `r n * (T_n - θ)` converges in distribution to a limit
law `G` with continuous CDF, and the bootstrap pivot law `(B n ω).map (· - T_n ω)` satisfies
`kolmogorovDist(H*_n, H_n) →^P 0`, then the pivotal bootstrap confidence interval achieves
asymptotic coverage `1 - α`. -/
theorem pivotalBootstrapCI_asymptotic_coverage
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : ℕ → Ω → ℝ} {B : ℕ → Ω → Measure ℝ} {G : Measure ℝ}
    [IsProbabilityMeasure G] {θ α : ℝ} {r : ℕ → ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hr : ∀ n, 0 < r n)
    (hG : Continuous (ProbabilityTheory.cdf G))
    (hB_prob : ∀ n ω, IsProbabilityMeasure (B n ω))
    (hdist : TendstoInDistribution (fun n ω ↦ r n * (T n ω - θ)) atTop
      (id : ℝ → ℝ) (fun _ ↦ μ) G)
    (hboot : TendstoInMeasure μ
      (fun n ω ↦
        ProbabilityTheory.kolmogorovDist
          ((B n ω).map (fun t ↦ t - T n ω))
          (μ.map (fun ω' ↦ T n ω' - θ)))
      atTop 0) :
    Tendsto
      (fun n ↦
        μ.real {ω | θ ∈ pivotalBootstrapInterval (T n ω)
          ((B n ω).quantile (α / 2)) ((B n ω).quantile (1 - α / 2))})
      atTop (𝓝 (1 - α)) := by
  have hT : ∀ n, AEMeasurable (T n) μ := fun n ↦ by
    have hrn : r n ≠ 0 := (hr n).ne'
    have heq : T n = fun ω ↦ (r n)⁻¹ * (r n * (T n ω - θ)) + θ := by
      ext ω
      field_simp [hrn]
      ring
    rw [heq]
    exact ((hdist.forall_aemeasurable n).const_mul (r n)⁻¹).add_const θ
  have hconv :
      Tendsto (fun n ↦ ProbabilityTheory.kolmogorovDist
          (μ.map (fun ω ↦ r n * (T n ω - θ))) G)
        atTop (𝓝 0) := by
    let Gprob : ProbabilityMeasure ℝ := ⟨G, inferInstance⟩
    have hG_eq : (Gprob : Measure ℝ) = G := rfl
    have hG_map : (⟨G.map id, (Measure.isProbabilityMeasure_map_iff aemeasurable_id).mpr
        inferInstance⟩ : ProbabilityMeasure ℝ) = Gprob := by
      ext1
      simp [Gprob]
    have hweak := ProbabilityMeasure.tendsto_kolmogorovDist_of_tendsto (μ := Gprob)
      (by simpa [hG_eq] using hG) (by simpa [hG_map] using hdist.tendsto)
    simpa [Gprob] using hweak
  exact pivotalBootstrapCI_asymptotic_coverage_of_tendsto_kolmogorovDist
    hα hr hT hG hB_prob hconv hboot

/-- **Open-Interval Asymptotic Coverage of the Pivotal Bootstrap CI** (Wasserman, Theorem 8.3):
same asymptotic `1 - α` coverage for the open pivotal interval
`(2 T_n - T*_{1 - α/2}, 2 T_n - T*_{α/2})`. -/
theorem pivotalBootstrapCI_open_asymptotic_coverage
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : ℕ → Ω → ℝ} {B : ℕ → Ω → Measure ℝ} {G : Measure ℝ}
    [IsProbabilityMeasure G] {θ α : ℝ} {r : ℕ → ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hr : ∀ n, 0 < r n)
    (hG : Continuous (ProbabilityTheory.cdf G))
    (hB_prob : ∀ n ω, IsProbabilityMeasure (B n ω))
    (hdist : TendstoInDistribution (fun n ω ↦ r n * (T n ω - θ)) atTop
      (id : ℝ → ℝ) (fun _ ↦ μ) G)
    (hboot : TendstoInMeasure μ
      (fun n ω ↦
        ProbabilityTheory.kolmogorovDist
          ((B n ω).map (fun t ↦ t - T n ω))
          (μ.map (fun ω' ↦ T n ω' - θ)))
      atTop 0) :
    Tendsto
      (fun n ↦
        μ.real {ω | θ ∈ pivotalBootstrapOpenInterval (T n ω)
          ((B n ω).quantile (α / 2)) ((B n ω).quantile (1 - α / 2))})
      atTop (𝓝 (1 - α)) := by
  have hT : ∀ n, AEMeasurable (T n) μ := fun n ↦ by
    have hrn : r n ≠ 0 := (hr n).ne'
    have heq : T n = fun ω ↦ (r n)⁻¹ * (r n * (T n ω - θ)) + θ := by
      ext ω
      field_simp [hrn]
      ring
    rw [heq]
    exact ((hdist.forall_aemeasurable n).const_mul (r n)⁻¹).add_const θ
  have hconv :
      Tendsto (fun n ↦ ProbabilityTheory.kolmogorovDist
          (μ.map (fun ω ↦ r n * (T n ω - θ))) G)
        atTop (𝓝 0) := by
    let Gprob : ProbabilityMeasure ℝ := ⟨G, inferInstance⟩
    have hG_map : (⟨G.map id, (Measure.isProbabilityMeasure_map_iff aemeasurable_id).mpr
        inferInstance⟩ : ProbabilityMeasure ℝ) = Gprob := by
      ext1
      simp [Gprob]
    exact ProbabilityMeasure.tendsto_kolmogorovDist_of_tendsto (μ := Gprob)
      (by simpa [Gprob] using hG) (by simpa [Gprob] using hdist.tendsto)
  exact pivotalBootstrapCI_coverage_core Set.Ioo
    (fun _ _ ↦ ⟨Subset.rfl, Set.Ioo_subset_Icc_self⟩) hα hr hT hG hB_prob hconv hboot

/-- **Almost-Sure Bootstrap Consistency Form of Theorem 8.3**:
when `T n` and `B n` are measurable, `r n * (T_n - θ) →ᵈ G` for positive rates `r n > 0`, and the
bootstrap Kolmogorov error converges to `0` almost surely, `pivotalBootstrapInterval` achieves
asymptotic coverage `1 - α`. -/
theorem pivotalBootstrapCI_asymptotic_coverage_of_ae
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : ℕ → Ω → ℝ} {B : ℕ → Ω → Measure ℝ} {G : Measure ℝ}
    [IsProbabilityMeasure G] {θ α : ℝ} {r : ℕ → ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hr : ∀ n, 0 < r n)
    (hT_meas : ∀ n, Measurable (T n))
    (hB_meas : ∀ n, Measurable (B n))
    (hB_prob : ∀ n ω, IsProbabilityMeasure (B n ω))
    (hG : Continuous (ProbabilityTheory.cdf G))
    (hdist : TendstoInDistribution (fun n ω ↦ r n * (T n ω - θ)) atTop
      (id : ℝ → ℝ) (fun _ ↦ μ) G)
    (hboot_ae : ∀ᵐ ω ∂μ,
      Tendsto (fun n ↦
        ProbabilityTheory.kolmogorovDist
          ((B n ω).map (fun t ↦ t - T n ω))
          (μ.map (fun ω' ↦ T n ω' - θ)))
        atTop (𝓝 0)) :
    Tendsto
      (fun n ↦
        μ.real {ω | θ ∈ pivotalBootstrapInterval (T n ω)
          ((B n ω).quantile (α / 2)) ((B n ω).quantile (1 - α / 2))})
      atTop (𝓝 (1 - α)) := by
  have hboot :
      TendstoInMeasure μ
        (fun n ω ↦
          ProbabilityTheory.kolmogorovDist
            ((B n ω).map (fun t ↦ t - T n ω))
            (μ.map (fun ω' ↦ T n ω' - θ)))
        atTop 0 :=
    AllOfStatistics.Ch05.tendstoInMeasure_of_tendsto_ae
      (fun n ↦ (measurable_kolmogorovDist_map_sub (hT_meas n) (hB_meas n)
        (hB_prob n) _).aestronglyMeasurable)
      hboot_ae
  exact pivotalBootstrapCI_asymptotic_coverage hα hr hG hB_prob hdist hboot

/-- **Packaged `Ch06.HasAsymptoticCoverage` for the Pivotal Bootstrap Confidence Interval**
(Wasserman, Theorem 8.3), parameterized by a positive scaling rate `r n > 0`. -/
theorem hasAsymptoticCoverage_pivotalBootstrapCI
    {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)] {P : ∀ n, ℝ → Measure (X n)}
    [∀ n θ, IsProbabilityMeasure (P n θ)]
    {T : ∀ n, X n → ℝ} {B : ∀ n, X n → Measure ℝ} {G : ℝ → Measure ℝ}
    [∀ θ, IsProbabilityMeasure (G θ)] {α : ℝ} {r : ℕ → ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hr : ∀ n, 0 < r n)
    (hT_meas : ∀ n, Measurable (T n))
    (hB_meas : ∀ n, Measurable (B n))
    (hB_prob : ∀ n x, IsProbabilityMeasure (B n x))
    (hG : ∀ θ, Continuous (ProbabilityTheory.cdf (G θ)))
    (hdist : ∀ θ : ℝ,
      TendstoInDistribution (fun n x ↦ r n * (T n x - θ)) atTop (id : ℝ → ℝ)
        (fun n ↦ P n θ) (G θ))
    (hboot : ∀ θ : ℝ, ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n ↦
        (P n θ) {x | δ ≤
          ProbabilityTheory.kolmogorovDist
            ((B n x).map (fun t ↦ t - T n x))
            ((P n θ).map (fun x' ↦ T n x' - θ))})
        atTop (𝓝 0)) :
    AllOfStatistics.Ch06.HasAsymptoticCoverage P
      (fun n x ↦ pivotalBootstrapInterval (T n x)
        ((B n x).quantile (α / 2)) ((B n x).quantile (1 - α / 2))) α := by
  refine ⟨inferInstance, fun n θ ↦ ?_, fun θ ε hε ↦ ?_⟩
  · have hq1 : Measurable fun x ↦ (B n x).quantile (α / 2) := by
      let p₁ : Set.Ioo (0 : ℝ) 1 := ⟨α / 2, by linarith [hα.left], by linarith [hα.right]⟩
      change Measurable fun x ↦ (B n x).quantile p₁.val
      exact (Measure.measurable_quantile_cdf_family (B n) (hB_meas n) (hB_prob n)).comp
        (measurable_id.prodMk (measurable_const (a := p₁)))
    have hq2 : Measurable fun x ↦ (B n x).quantile (1 - α / 2) := by
      let p₂ : Set.Ioo (0 : ℝ) 1 := ⟨1 - α / 2, by linarith [hα.right], by linarith [hα.left]⟩
      change Measurable fun x ↦ (B n x).quantile p₂.val
      exact (Measure.measurable_quantile_cdf_family (B n) (hB_meas n) (hB_prob n)).comp
        (measurable_id.prodMk (measurable_const (a := p₂)))
    have hm_lo : Measurable fun x ↦ 2 * T n x - (B n x).quantile (1 - α / 2) :=
      (measurable_const.mul (hT_meas n)).sub hq2
    have hm_hi : Measurable fun x ↦ 2 * T n x - (B n x).quantile (α / 2) :=
      (measurable_const.mul (hT_meas n)).sub hq1
    change MeasurableSet {x | 2 * T n x - (B n x).quantile (1 - α / 2) ≤ θ ∧
      θ ≤ 2 * T n x - (B n x).quantile (α / 2)}
    exact (measurableSet_le hm_lo measurable_const).inter
      (measurableSet_le measurable_const hm_hi)
  · have hT_ae : ∀ n, AEMeasurable (T n) (P n θ) := fun n ↦ (hT_meas n).aemeasurable
    let Gprob : ProbabilityMeasure ℝ := ⟨G θ, inferInstance⟩
    have hG_map : (⟨(G θ).map id, (Measure.isProbabilityMeasure_map_iff aemeasurable_id).mpr
        inferInstance⟩ : ProbabilityMeasure ℝ) = Gprob := by
      ext1
      simp [Gprob]
    have hconv :
        Tendsto (fun n ↦ ProbabilityTheory.kolmogorovDist
            ((P n θ).map (fun x ↦ r n * (T n x - θ))) (G θ)) atTop (𝓝 0) :=
      ProbabilityMeasure.tendsto_kolmogorovDist_of_tendsto (μ := Gprob)
        (by simpa [Gprob] using hG θ) (by simpa [Gprob, hG_map] using (hdist θ).tendsto)
    have hcov :=
      pivotalBootstrapCI_coverage_core_family Set.Icc
        (fun _ _ ↦ ⟨Set.Ioo_subset_Icc_self, Subset.rfl⟩) hα hr hT_ae (hG θ)
        (fun n x ↦ hB_prob n x) hconv (hboot θ)
    exact ((tendsto_order.mp hcov).left (1 - α - ε) (by linarith)).mono fun _ h ↦ h.le

end PivotalBootstrapCI

end AllOfStatistics.Ch08
