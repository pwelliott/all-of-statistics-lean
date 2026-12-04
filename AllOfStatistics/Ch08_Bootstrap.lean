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

import AllOfStatistics.Ch05_Convergence
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Cdf.Polya
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.StrongLaw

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

section BootstrapConsistency

open Filter Set
open scoped NNReal Topology

private lemma nnreal_sq_ne_zero {s : ℝ} (hs : s ≠ 0) : NNReal.mk (s ^ 2) (sq_nonneg s) ≠ 0 :=
  fun h ↦ hs (sq_eq_zero_iff.mp (congrArg NNReal.toReal h))

/-- **Kolmogorov Distance Between Centered Gaussians of Positive Standard Deviations**:
for `0 < s₁, s₂`, `d_K(N(0, s₁²), N(0, s₂²)) ≤ |s₂ - s₁| / min s₁ s₂`. -/
theorem kolmogorovDist_gaussianReal_zero_le {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) :
    ProbabilityTheory.kolmogorovDist
      (gaussianReal 0 (NNReal.mk (s₁ ^ 2) (sq_nonneg s₁)))
      (gaussianReal 0 (NNReal.mk (s₂ ^ 2) (sq_nonneg s₂))) ≤
      |s₂ - s₁| / min s₁ s₂ := by
  have hv₁ : NNReal.mk (s₁ ^ 2) (sq_nonneg s₁) ≠ 0 := nnreal_sq_ne_zero hs₁.ne'
  have hv₂ : NNReal.mk (s₂ ^ 2) (sq_nonneg s₂) ≠ 0 := nnreal_sq_ne_zero hs₂.ne'
  refine ProbabilityTheory.kolmogorovDist_le fun x ↦ ?_
  rw [TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 0 hv₁,
    TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 0 hv₂]
  simp only [sub_zero, NNReal.coe_mk, Real.sqrt_sq hs₁.le, Real.sqrt_sq hs₂.le]
  let z : ℝ := x / s₂
  let a : ℝ := s₂ / s₁
  have ha_pos : 0 < a := div_pos hs₂ hs₁
  let g : ℝ → ℝ := fun u ↦ ProbabilityTheory.cdf (gaussianReal 0 1) (u * z)
  have hderiv (u : ℝ) (_hu : u ∈ Set.Icc (min 1 a) (max 1 a)) :
      HasDerivWithinAt g (ProbabilityTheory.gaussianPDFReal 0 1 (u * z) * z)
        (Set.Icc (min 1 a) (max 1 a)) u := by
    have h1 : HasDerivAt (fun y : ℝ ↦ y * z) (1 * z) u := (hasDerivAt_id' u).mul_const z
    have h2 :
        HasDerivWithinAt g (ProbabilityTheory.gaussianPDFReal 0 1 (u * z) * (1 * z))
          (Set.Icc (min 1 a) (max 1 a)) u :=
      ((TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero (u * z)).comp
        u h1).hasDerivWithinAt
    rw [one_mul] at h2
    exact h2
  have hbound (u : ℝ) (hu : u ∈ Set.Icc (min 1 a) (max 1 a)) :
      ‖ProbabilityTheory.gaussianPDFReal 0 1 (u * z) * z‖ ≤ (min 1 a)⁻¹ := by
    have hmin_pos : 0 < min 1 a := lt_min zero_lt_one ha_pos
    have hu_pos : 0 < u := lt_of_lt_of_le hmin_pos hu.1
    rw [Real.norm_eq_abs, ProbabilityTheory.gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    have hsq_bound (w : ℝ) : |w| * Real.exp (-w ^ 2 / 2) ≤ 1 := by
      have h1 : |w| ≤ 1 + w ^ 2 / 2 := by
        have hsq : 0 ≤ (|w| - 1) ^ 2 := sq_nonneg _
        linarith [sq_abs w]
      have h2 : 1 + w ^ 2 / 2 ≤ Real.exp (w ^ 2 / 2) := by
        linarith [Real.add_one_le_exp (w ^ 2 / 2)]
      have h3 : |w| ≤ Real.exp (w ^ 2 / 2) := h1.trans h2
      have hexp_pos : 0 < Real.exp (-w ^ 2 / 2) := Real.exp_pos _
      calc |w| * Real.exp (-w ^ 2 / 2)
          ≤ Real.exp (w ^ 2 / 2) * Real.exp (-w ^ 2 / 2) :=
            mul_le_mul_of_nonneg_right h3 hexp_pos.le
        _ = 1 := by
            rw [← Real.exp_add, show w ^ 2 / 2 + -w ^ 2 / 2 = 0 by ring, Real.exp_zero]
    have h2pi : (√(2 * Real.pi))⁻¹ ≤ 1 := by
      have hle : 1 ≤ √(2 * Real.pi) := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by linarith [Real.two_le_pi])
      exact inv_le_one_of_one_le₀ hle
    have hsqrt_pos : 0 < √(2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    have hfac_eq :
        |(√(2 * Real.pi))⁻¹ * Real.exp (-(u * z) ^ 2 / 2) * z| =
          (√(2 * Real.pi))⁻¹ * u⁻¹ * (|u * z| * Real.exp (-(u * z) ^ 2 / 2)) := by
      have hsub : |(u * z)| = u * |z| := by rw [abs_mul, abs_of_pos hu_pos]
      rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hsqrt_pos),
        abs_of_pos (Real.exp_pos _), hsub]
      field_simp [hu_pos.ne']
    rw [hfac_eq]
    have h_uinv : u⁻¹ ≤ (min 1 a)⁻¹ := by
      rw [inv_le_inv₀ hu_pos hmin_pos]
      exact hu.1
    calc (√(2 * Real.pi))⁻¹ * u⁻¹ * (|u * z| * Real.exp (-(u * z) ^ 2 / 2))
        ≤ 1 * (min 1 a)⁻¹ * 1 := by
          refine mul_le_mul (mul_le_mul h2pi h_uinv (by positivity) zero_le_one)
            (hsq_bound (u * z)) (by positivity) (by positivity)
      _ = (min 1 a)⁻¹ := by ring
  have hmvt := (convex_Icc (min 1 a) (max 1 a)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hbound ⟨min_le_left 1 a, le_max_left 1 a⟩ ⟨min_le_right 1 a, le_max_right 1 a⟩
  have hg1 : g 1 = ProbabilityTheory.cdf (gaussianReal 0 1) (x / s₂) := by
    simp [g, z]
  have hga : g a = ProbabilityTheory.cdf (gaussianReal 0 1) (x / s₁) := by
    have haz : a * z = x / s₁ := by
      dsimp only [a, z]
      field_simp [hs₁.ne', hs₂.ne']
    simp [g, haz]
  rw [hg1, hga, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  have hrhs : (min 1 a)⁻¹ * |a - 1| = |s₂ - s₁| / min s₁ s₂ := by
    rcases le_total s₁ s₂ with hle | hle
    · have ha_ge1 : 1 ≤ a := (one_le_div hs₁).mpr hle
      rw [min_eq_left ha_ge1, min_eq_left hle, inv_one, one_mul]
      dsimp only [a]
      rw [show s₂ / s₁ - 1 = (s₂ - s₁) / s₁ by field_simp [hs₁.ne'], abs_div, abs_of_pos hs₁]
    · have ha_le1 : a ≤ 1 := (div_le_one hs₁).mpr hle
      rw [min_eq_right ha_le1, min_eq_right hle]
      dsimp only [a]
      rw [inv_div, show s₂ / s₁ - 1 = (s₂ - s₁) / s₁ by field_simp [hs₁.ne'], abs_div,
        abs_of_pos hs₁]
      field_simp [hs₁.ne', hs₂.ne']
  exact hmvt.trans_eq hrhs

/-- **Lipschitz Bound for Centered Gaussian CDF**:
for `0 < σ`, `cdf (N(0, σ²))` is `σ⁻¹`-Lipschitz on `ℝ`. -/
theorem abs_cdf_gaussianReal_sub_le {σ : ℝ} (hσ : 0 < σ) (x y : ℝ) :
    |ProbabilityTheory.cdf (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))) x -
        ProbabilityTheory.cdf (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))) y| ≤
      σ⁻¹ * |x - y| := by
  have hv : NNReal.mk (σ ^ 2) (sq_nonneg σ) ≠ 0 := nnreal_sq_ne_zero hσ.ne'
  have hderiv (t : ℝ) (_ : t ∈ (Set.univ : Set ℝ)) :
      HasDerivWithinAt (ProbabilityTheory.cdf (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))))
        (ProbabilityTheory.gaussianPDFReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ)) t) Set.univ t :=
    (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 hv t).hasDerivWithinAt
  have hbound (t : ℝ) (_ : t ∈ (Set.univ : Set ℝ)) :
      ‖ProbabilityTheory.gaussianPDFReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ)) t‖ ≤ σ⁻¹ := by
    rw [Real.norm_eq_abs, ProbabilityTheory.gaussianPDFReal_def]
    simp only [sub_zero, NNReal.coe_mk]
    have hnn : 0 ≤ (√(2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-t ^ 2 / (2 * σ ^ 2)) := by positivity
    rw [abs_of_nonneg hnn]
    have hexp : Real.exp (-t ^ 2 / (2 * σ ^ 2)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg t)) (by positivity)
    have hsqrt : σ ≤ √(2 * Real.pi * σ ^ 2) := by
      calc σ = √(σ ^ 2) := (Real.sqrt_sq hσ.le).symm
        _ ≤ √(2 * Real.pi * σ ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith [sq_nonneg σ, Real.two_le_pi])
    have hinv : (√(2 * Real.pi * σ ^ 2))⁻¹ ≤ σ⁻¹ := inv_anti₀ hσ hsqrt
    calc (√(2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-t ^ 2 / (2 * σ ^ 2))
        ≤ σ⁻¹ * 1 := mul_le_mul hinv hexp (Real.exp_pos _).le (inv_nonneg.mpr hσ.le)
      _ = σ⁻¹ := mul_one _
  have hmvt :=
    (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      hderiv hbound (Set.mem_univ y) (Set.mem_univ x)
  simpa only [Real.norm_eq_abs] using hmvt

/-- **Lipschitz-CDF Kolmogorov Perturbation Lemma**:
if `cdf G` is `L`-Lipschitz, then for any `η ≥ 0`,
`d_K(ν.map U, G) ≤ d_K(ν.map V, G) + L * η + ν.real {ω | η < |U ω - V ω|}`. -/
theorem kolmogorovDist_map_le_of_lip_cdf {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {U V : Ω → ℝ} {G : Measure ℝ}
    [IsProbabilityMeasure G] {L η : ℝ} (hU : AEMeasurable U ν) (hV : AEMeasurable V ν)
    (hL : 0 ≤ L) (hη : 0 ≤ η)
    (hG_lip : ∀ x y : ℝ, |ProbabilityTheory.cdf G x - ProbabilityTheory.cdf G y| ≤ L * |x - y|) :
    ProbabilityTheory.kolmogorovDist (ν.map U) G ≤
      ProbabilityTheory.kolmogorovDist (ν.map V) G + L * η +
        ν.real {ω | η < |U ω - V ω|} := by
  refine ProbabilityTheory.kolmogorovDist_le fun t ↦ ?_
  have hcdf_U (x : ℝ) : ProbabilityTheory.cdf (ν.map U) x = ν.real {ω | U ω ≤ x} := by
    rw [ProbabilityTheory.cdf_eq_real, map_measureReal_apply_of_aemeasurable hU measurableSet_Iic]
    rfl
  have hcdf_V (x : ℝ) : ProbabilityTheory.cdf (ν.map V) x = ν.real {ω | V ω ≤ x} := by
    rw [ProbabilityTheory.cdf_eq_real, map_measureReal_apply_of_aemeasurable hV measurableSet_Iic]
    rfl
  let B : Set Ω := {ω | η < |U ω - V ω|}
  have hsub1 : {ω | U ω ≤ t} ⊆ {ω | V ω ≤ t + η} ∪ B := by
    intro ω hω
    dsimp only [Set.mem_ofPred_eq] at hω
    by_cases hB : ω ∈ B
    · exact Or.inr hB
    · left
      dsimp only [Set.mem_ofPred_eq]
      have hle : |U ω - V ω| ≤ η := not_lt.mp hB
      linarith [(abs_le.mp hle).1, hω]
  have hsub2 : {ω | V ω ≤ t - η} ⊆ {ω | U ω ≤ t} ∪ B := by
    intro ω hω
    dsimp only [Set.mem_ofPred_eq] at hω
    by_cases hB : ω ∈ B
    · exact Or.inr hB
    · left
      dsimp only [Set.mem_ofPred_eq]
      have hle : |U ω - V ω| ≤ η := not_lt.mp hB
      linarith [(abs_le.mp hle).2, hω]
  have hle1 : ν.real {ω | U ω ≤ t} ≤ ν.real {ω | V ω ≤ t + η} + ν.real B :=
    (measureReal_mono hsub1 (measure_ne_top ν _)).trans (measureReal_union_le _ _)
  have hle2 : ν.real {ω | V ω ≤ t - η} ≤ ν.real {ω | U ω ≤ t} + ν.real B :=
    (measureReal_mono hsub2 (measure_ne_top ν _)).trans (measureReal_union_le _ _)
  have hV1 : |ProbabilityTheory.cdf (ν.map V) (t + η) - ProbabilityTheory.cdf G (t + η)| ≤
      ProbabilityTheory.kolmogorovDist (ν.map V) G :=
    ProbabilityTheory.abs_cdf_sub_cdf_le_kolmogorovDist _ _ _
  have hV2 : |ProbabilityTheory.cdf (ν.map V) (t - η) - ProbabilityTheory.cdf G (t - η)| ≤
      ProbabilityTheory.kolmogorovDist (ν.map V) G :=
    ProbabilityTheory.abs_cdf_sub_cdf_le_kolmogorovDist _ _ _
  have hG1 : |ProbabilityTheory.cdf G (t + η) - ProbabilityTheory.cdf G t| ≤ L * η := by
    have h1 := hG_lip (t + η) t
    simpa [abs_of_nonneg hη] using h1
  have hG2 : |ProbabilityTheory.cdf G (t - η) - ProbabilityTheory.cdf G t| ≤ L * η := by
    have h1 := hG_lip (t - η) t
    simpa [abs_neg, abs_of_nonneg hη] using h1
  have hL0 : 0 ≤ L * η := mul_nonneg hL hη
  rw [hcdf_U]
  rw [hcdf_V] at hV1 hV2
  have hb1 : ν.real {ω | U ω ≤ t} - ProbabilityTheory.cdf G t ≤
      ProbabilityTheory.kolmogorovDist (ν.map V) G + L * η + ν.real B := by
    linarith [(abs_le.mp hV1).2, (abs_le.mp hG1).2]
  have hb2 : ProbabilityTheory.cdf G t - ν.real {ω | U ω ≤ t} ≤
      ProbabilityTheory.kolmogorovDist (ν.map V) G + L * η + ν.real B := by
    linarith [(abs_le.mp hV2).1, (abs_le.mp hG2).1]
  exact abs_sub_le_iff.mpr ⟨hb1, hb2⟩

/-- **Berry–Esseen Kolmogorov Bound for Scaled Sample Mean**:
for `n ≥ 1` i.i.d. random variables `X_i` with mean `μ[X₀]`, variance `σ² > 0`, and finite third
moment `L³`, `d_K(Law(√n (X̄ₙ - μ)), N(0, σ²)) ≤ (33/4) * ρ / (√n * σ³)`. -/
theorem kolmogorovDist_sampleMean_le_berry_esseen {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → ℝ}
    {σ : ℝ} (hX3 : MemLp (X ⟨0, hn⟩) 3 μ) (hσ : 0 < σ) (hvar : Var[X ⟨0, hn⟩; μ] = σ ^ 2)
    (hindep : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X ⟨0, hn⟩) μ μ) :
    ProbabilityTheory.kolmogorovDist
      (μ.map (fun ω ↦ √(n : ℝ) * (sampleMean (fun i ↦ X i ω) - μ[X ⟨0, hn⟩])))
      (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))) ≤
      (33 / 4 : ℝ) * (∫ ω, |X ⟨0, hn⟩ ω - μ[X ⟨0, hn⟩]| ^ 3 ∂μ) / (√(n : ℝ) * σ ^ 3) := by
  let W : Ω → ℝ := fun ω ↦ √(n : ℝ) * (sampleMean (fun i ↦ X i ω) - μ[X ⟨0, hn⟩]) / σ
  have hX_ae (i : Fin n) : AEMeasurable (X i) μ := (hident i).aemeasurable_fst
  have hW_ae : AEMeasurable W μ := by
    have hsum : AEMeasurable (fun ω ↦ ∑ i : Fin n, X i ω) μ :=
      Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ hX_ae i
    have hmean : AEMeasurable (fun ω ↦ sampleMean (fun i ↦ X i ω)) μ := by
      simpa only [sampleMean, Fintype.card_fin] using hsum.const_mul ((n : ℝ)⁻¹)
    exact ((hmean.sub_const _).const_mul _).div_const _
  have hmap_W :
      μ.map (fun ω ↦ √(n : ℝ) * (sampleMean (fun i ↦ X i ω) - μ[X ⟨0, hn⟩])) =
        (μ.map W).map (fun z ↦ σ * z) := by
    have hfun : (fun ω ↦ √(n : ℝ) * (sampleMean (fun i ↦ X i ω) - μ[X ⟨0, hn⟩])) =
        (fun z ↦ σ * z) ∘ W := by
      ext ω
      simp only [Function.comp_apply, W]
      field_simp [hσ.ne']
    rw [hfun]
    exact (AEMeasurable.map_map_of_aemeasurable
      (measurable_const.mul measurable_id).aemeasurable hW_ae).symm
  have hgauss_map :
      (gaussianReal 0 1).map (fun z ↦ σ * z) =
        gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ)) := by
    rw [gaussianReal_map_const_mul, mul_zero]
    refine congrArg (gaussianReal 0) (NNReal.eq ?_)
    simp [NNReal.coe_mk]
  have : IsProbabilityMeasure (μ.map W) :=
    (Measure.isProbabilityMeasure_map_iff hW_ae).mpr inferInstance
  rw [hmap_W, ← hgauss_map, kolmogorovDist_map_mul_pos hσ]
  refine ProbabilityTheory.kolmogorovDist_le fun z ↦ ?_
  rw [ProbabilityTheory.cdf_eq_real, map_measureReal_apply_of_aemeasurable hW_ae measurableSet_Iic]
  change |μ.real {ω | W ω ≤ z} - ProbabilityTheory.cdf (gaussianReal 0 1) z| ≤ _
  have hbe := AllOfStatistics.Ch05.berry_esseen_pointwise hn hX3 hσ hvar hindep hident z
  simpa only [W, sampleMean, Fintype.card_fin] using hbe

/-- **Bootstrap Berry–Esseen Inequality for the Sample Mean** (Wasserman, §8.3):
for any finite sample `x : Fin (n + 1) → ℝ` with positive empirical variance `σ̂² > 0`,
`d_K(Law_*(√(n+1)(X̄* - X̄ₙ)), N(0, σ̂²)) ≤ (33/4) * ρ̂ₙ / (√(n+1) * σ̂³)`. -/
theorem kolmogorovDist_bootstrap_sampleMean_le {n : ℕ} (x : Fin (n + 1) → ℝ)
    (hvar_pos : 0 < bootstrapEmpiricalVariance x) :
    ProbabilityTheory.kolmogorovDist
      ((bootstrapMeasure x).map
        (fun xStar ↦ √((n + 1 : ℕ) : ℝ) * (sampleMean xStar - sampleMean x)))
      (gaussianReal 0 (NNReal.mk (bootstrapEmpiricalVariance x) hvar_pos.le)) ≤
      (33 / 4 : ℝ) *
        (((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), |x i - sampleMean x| ^ 3) /
        (√((n + 1 : ℕ) : ℝ) * (√(bootstrapEmpiricalVariance x)) ^ 3) := by
  have hn : 0 < n + 1 := Nat.succ_pos n
  have hs_pos : 0 < √(bootstrapEmpiricalVariance x) := Real.sqrt_pos.mpr hvar_pos
  have hs_sq : (√(bootstrapEmpiricalVariance x)) ^ 2 = bootstrapEmpiricalVariance x :=
    Real.sq_sqrt hvar_pos.le
  have hs_nn :
      NNReal.mk ((√(bootstrapEmpiricalVariance x)) ^ 2)
          (sq_nonneg (√(bootstrapEmpiricalVariance x))) =
        NNReal.mk (bootstrapEmpiricalVariance x) hvar_pos.le :=
    NNReal.eq hs_sq
  have hmp (i : Fin (n + 1)) :
      MeasurePreserving (Function.eval i) (bootstrapMeasure x)
        (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) :=
    measurePreserving_eval _ i
  have hX3 :
      MemLp (fun xStar : Fin (n + 1) → ℝ ↦ xStar ⟨0, hn⟩) 3 (bootstrapMeasure x) :=
    (memLp_id_empiricalMeasureOfFintype x 3).comp_measurePreserving (hmp ⟨0, hn⟩)
  have hindep :
      iIndepFun (fun i (xStar : Fin (n + 1) → ℝ) ↦ xStar i) (bootstrapMeasure x) :=
    iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hident (i : Fin (n + 1)) :
      IdentDistrib (fun xStar : Fin (n + 1) → ℝ ↦ xStar i)
        (fun xStar : Fin (n + 1) → ℝ ↦ xStar ⟨0, hn⟩)
        (bootstrapMeasure x) (bootstrapMeasure x) := by
    refine ⟨(measurable_pi_apply i).aemeasurable,
      (measurable_pi_apply (⟨0, hn⟩ : Fin (n + 1))).aemeasurable, ?_⟩
    exact (hmp i).map_eq.trans (hmp ⟨0, hn⟩).map_eq.symm
  have hmean :
      (bootstrapMeasure x)[fun xStar : Fin (n + 1) → ℝ ↦ xStar ⟨0, hn⟩] = sampleMean x := by
    have h1 :
        ∫ xStar, xStar ⟨0, hn⟩ ∂(bootstrapMeasure x) =
          ∫ y, y ∂(Measure.map (Function.eval ⟨0, hn⟩) (bootstrapMeasure x)) :=
      (integral_map (hmp ⟨0, hn⟩).measurable.aemeasurable aestronglyMeasurable_id).symm
    rw [h1, (hmp ⟨0, hn⟩).map_eq, integral_id_empiricalMeasureOfFintype]
  have hvar :
      Var[fun xStar : Fin (n + 1) → ℝ ↦ xStar ⟨0, hn⟩; bootstrapMeasure x] =
        (√(bootstrapEmpiricalVariance x)) ^ 2 := by
    rw [hs_sq, variance_coord_eq_bootstrapMeasure x ⟨0, hn⟩]
    rfl
  have h3rd :
      ∫ xStar, |xStar ⟨0, hn⟩ - sampleMean x| ^ 3 ∂(bootstrapMeasure x) =
        ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), |x i - sampleMean x| ^ 3 := by
    have hsm : StronglyMeasurable (fun y : ℝ ↦ |y - sampleMean x| ^ 3) :=
      ((continuous_abs.comp (continuous_id.sub continuous_const)).pow 3).stronglyMeasurable
    have h1 :
        ∫ xStar, |xStar ⟨0, hn⟩ - sampleMean x| ^ 3 ∂(bootstrapMeasure x) =
          ∫ y, |y - sampleMean x| ^ 3
            ∂(Measure.map (Function.eval ⟨0, hn⟩) (bootstrapMeasure x)) :=
      (integral_map (hmp ⟨0, hn⟩).measurable.aemeasurable hsm.aestronglyMeasurable).symm
    rw [h1, (hmp ⟨0, hn⟩).map_eq]
    simpa only [smul_eq_mul, Fintype.card_fin] using
      TauCeti.Probability.integral_empiricalMeasureOfFintype (x := x) hsm
  have hbe := kolmogorovDist_sampleMean_le_berry_esseen
    (X := fun i (xStar : Fin (n + 1) → ℝ) ↦ xStar i) hn hX3 hs_pos hvar hindep hident
  rw [hmean, hs_nn, h3rd] at hbe
  exact hbe

private lemma bootstrapEmpiricalVariance_sub_mean {n : ℕ} (x : Fin (n + 1) → ℝ) (θ : ℝ) :
    bootstrapEmpiricalVariance x =
      ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), (x i - θ) ^ 2 - (sampleMean x - θ) ^ 2 := by
  have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have hn_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := hn_pos.ne'
  let d : ℝ := sampleMean x - θ
  have hsum_d : ∑ i : Fin (n + 1), (x i - sampleMean x) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [sampleMean, Fintype.card_fin]
    field_simp [hn_ne]
    ring
  have hsq :
      ∑ i : Fin (n + 1), (x i - θ) ^ 2 =
        ∑ i : Fin (n + 1), (x i - sampleMean x) ^ 2 +
          ((n + 1 : ℕ) : ℝ) * (sampleMean x - θ) ^ 2 := by
    have hpt (i : Fin (n + 1)) :
        (x i - θ) ^ 2 = (x i - sampleMean x) ^ 2 +
          2 * d * (x i - sampleMean x) + d ^ 2 := by
      dsimp only [d]
      ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_d, mul_zero, add_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [d]
  rw [bootstrapEmpiricalVariance, Fintype.card_fin, hsq, mul_add]
  field_simp [hn_ne]
  ring

private lemma abs_sub_cube_le (a b : ℝ) : |a - b| ^ 3 ≤ 8 * |a| ^ 3 + 8 * |b| ^ 3 := by
  have htri : |a - b| ≤ |a| + |b| := abs_sub a b
  have hcube : (|a| + |b|) ^ 3 ≤ 4 * |a| ^ 3 + 4 * |b| ^ 3 := by
    have h1 : 0 ≤ (|a| + |b|) * (|a| - |b|) ^ 2 :=
      mul_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (sq_nonneg _)
    linarith
  have hpow : |a - b| ^ 3 ≤ (|a| + |b|) ^ 3 :=
    pow_le_pow_left₀ (abs_nonneg _) htri 3
  nlinarith [pow_nonneg (abs_nonneg a) 3, pow_nonneg (abs_nonneg b) 3]

private lemma ae_slln_moments_sampleMean {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} {σ : ℝ} (hX3 : MemLp (X 0) 3 μ)
    (hvar : Var[X 0; μ] = σ ^ 2) (hindep : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ ↦ sampleMean (fun i : Fin (n + 1) ↦ X i ω)) atTop (𝓝 μ[X 0]) ∧
      Tendsto (fun n : ℕ ↦ bootstrapEmpiricalVariance (fun i : Fin (n + 1) ↦ X i ω))
        atTop (𝓝 (σ ^ 2)) ∧
      Tendsto (fun n : ℕ ↦
          ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), |X i ω - μ[X 0]| ^ 3)
        atTop (𝓝 (∫ ω', |X 0 ω' - μ[X 0]| ^ 3 ∂μ)) := by
  let θ : ℝ := μ[X 0]
  let Y2 : ℕ → Ω → ℝ := fun k ω ↦ (X k ω - θ) ^ 2
  let Y3 : ℕ → Ω → ℝ := fun k ω ↦ |X k ω - θ| ^ 3
  have hX1 : Integrable (X 0) μ :=
    (hX3.mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 3)).integrable le_rfl
  have hX2 : MemLp (X 0) 2 μ :=
    hX3.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 3)
  have hY2_int : Integrable (Y2 0) μ := (hX2.sub (memLp_const θ)).integrable_sq
  have hY2_indep : Pairwise fun i j ↦ IndepFun (Y2 i) (Y2 j) μ := fun _ _ hij ↦
    (hindep.comp (fun _ x ↦ (x - θ) ^ 2)
      (fun _ ↦ ((measurable_id.sub_const θ).pow_const 2))).indepFun hij
  have hY2_ident (i : ℕ) : IdentDistrib (Y2 i) (Y2 0) μ μ :=
    (hident i).comp ((measurable_id.sub_const θ).pow_const 2)
  have hY2_mean : μ[Y2 0] = σ ^ 2 := by
    simpa only [Y2, θ] using (variance_eq_integral hX2.aemeasurable).symm.trans hvar
  have hY3_int : Integrable (Y3 0) μ := by
    have hmem : MemLp (fun ω ↦ X 0 ω - θ) 3 μ := hX3.sub (memLp_const θ)
    simpa only [Y3, Real.norm_eq_abs] using hmem.integrable_norm_pow (by norm_num : (3 : ℕ) ≠ 0)
  have hY3_indep : Pairwise fun i j ↦ IndepFun (Y3 i) (Y3 j) μ := fun _ _ hij ↦
    (hindep.comp (fun _ x ↦ |x - θ| ^ 3)
      (fun _ ↦ ((continuous_abs.measurable.comp (measurable_id.sub_const θ)).pow_const 3))).indepFun
      hij
  have hY3_ident (i : ℕ) : IdentDistrib (Y3 i) (Y3 0) μ μ :=
    (hident i).comp ((continuous_abs.measurable.comp (measurable_id.sub_const θ)).pow_const 3)
  have hslln1 := ProbabilityTheory.strong_law_ae_real X hX1
    (fun _ _ hij ↦ hindep.indepFun hij) hident
  have hslln2 := ProbabilityTheory.strong_law_ae_real Y2 hY2_int hY2_indep hY2_ident
  have hslln3 := ProbabilityTheory.strong_law_ae_real Y3 hY3_int hY3_indep hY3_ident
  filter_upwards [hslln1, hslln2, hslln3] with ω hω1 hω2 hω3
  have hm1 : Tendsto (fun n : ℕ ↦ sampleMean (fun i : Fin (n + 1) ↦ X i ω)) atTop (𝓝 θ) := by
    have hshift := hω1.comp (tendsto_add_atTop_nat 1)
    refine hshift.congr fun n ↦ ?_
    simp only [Function.comp_apply, sampleMean, Fintype.card_fin,
      Fin.sum_univ_eq_sum_range (fun k ↦ X k ω) (n + 1), div_eq_inv_mul]
  have hm2 :
      Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), (X i ω - θ) ^ 2)
        atTop (𝓝 (σ ^ 2)) := by
    have hshift := (hY2_mean ▸ hω2).comp (tendsto_add_atTop_nat 1)
    refine hshift.congr fun n ↦ ?_
    simp only [Function.comp_apply, Fin.sum_univ_eq_sum_range (fun k ↦ Y2 k ω) (n + 1),
      div_eq_inv_mul, Y2]
  have hm_var :
      Tendsto (fun n : ℕ ↦ bootstrapEmpiricalVariance (fun i : Fin (n + 1) ↦ X i ω))
        atTop (𝓝 (σ ^ 2)) := by
    have heq (n : ℕ) :
        bootstrapEmpiricalVariance (fun i : Fin (n + 1) ↦ X i ω) =
          ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), (X i ω - θ) ^ 2 -
            (sampleMean (fun i : Fin (n + 1) ↦ X i ω) - θ) ^ 2 :=
      bootstrapEmpiricalVariance_sub_mean (fun i : Fin (n + 1) ↦ X i ω) θ
    simp_rw [heq]
    have hzero :
        Tendsto (fun n : ℕ ↦ (sampleMean (fun i : Fin (n + 1) ↦ X i ω) - θ) ^ 2)
          atTop (𝓝 0) := by
      simpa using ((hm1.sub_const θ).pow 2)
    simpa using hm2.sub hzero
  have hm3 :
      Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), |X i ω - θ| ^ 3)
        atTop (𝓝 (∫ ω', |X 0 ω' - θ| ^ 3 ∂μ)) := by
    have hshift := hω3.comp (tendsto_add_atTop_nat 1)
    refine hshift.congr fun n ↦ ?_
    simp only [Function.comp_apply, Fin.sum_univ_eq_sum_range (fun k ↦ Y3 k ω) (n + 1),
      div_eq_inv_mul, Y3]
  exact ⟨hm1, hm_var, hm3⟩

/-- **Almost-Sure Scaled Bootstrap Consistency for the Sample Mean** (Wasserman, §8.3):
under i.i.d. sampling with finite third moment and positive variance `σ² > 0`, almost surely
`d_K(Law_*(√(n+1)(X̄* - X̄ₙ)), N(0, σ²)) → 0`. -/
theorem bootstrap_sampleMean_scaled_kolmogorov_tendsto_zero_ae {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} {σ : ℝ}
    (hX3 : MemLp (X 0) 3 μ) (hσ : 0 < σ) (hvar : Var[X 0; μ] = σ ^ 2)
    (hindep : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) :
    ∀ᵐ ω ∂μ,
      Tendsto
        (fun n : ℕ ↦
          ProbabilityTheory.kolmogorovDist
            ((bootstrapMeasure (fun i : Fin (n + 1) ↦ X i ω)).map
              (fun xStar ↦ √((n + 1 : ℕ) : ℝ) *
                (sampleMean xStar - sampleMean (fun i : Fin (n + 1) ↦ X i ω))))
            (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))))
        atTop (𝓝 0) := by
  let θ : ℝ := μ[X 0]
  let ρ : ℝ := ∫ ω', |X 0 ω' - θ| ^ 3 ∂μ
  have hρ_nn : 0 ≤ ρ := integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) 3
  filter_upwards [ae_slln_moments_sampleMean hX3 hvar hindep hident] with ω ⟨hm1, hm_var, hm3⟩
  have hev_var_pos : ∀ᶠ n : ℕ in atTop,
      σ ^ 2 / 2 < bootstrapEmpiricalVariance (fun i : Fin (n + 1) ↦ X i ω) :=
    hm_var.eventually (lt_mem_nhds (half_lt_self (sq_pos_of_pos hσ)))
  have hev_mean : ∀ᶠ n : ℕ in atTop,
      |sampleMean (fun i : Fin (n + 1) ↦ X i ω) - θ| ≤ 1 := by
    refine (Metric.tendsto_nhds.mp hm1 1 zero_lt_one).mono fun n hn ↦ ?_
    simpa only [Real.dist_eq] using hn.le
  have hev_m3 : ∀ᶠ n : ℕ in atTop,
      ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), |X i ω - θ| ^ 3 ≤ ρ + 1 := by
    have hm3' : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), |X i ω - θ| ^ 3)
        atTop (𝓝 ρ) := hm3
    exact (hm3'.eventually (gt_mem_nhds (lt_add_one ρ))).mono fun _ h ↦ h.le
  let s_n (n : ℕ) : ℝ := √(bootstrapEmpiricalVariance (fun i : Fin (n + 1) ↦ X i ω))
  let R : ℝ := 8 * (ρ + 1) + 8
  have hR_nn : 0 ≤ R := by positivity
  let U (n : ℕ) : ℝ :=
    (33 / 4 : ℝ) * R / (√((n + 1 : ℕ) : ℝ) * (√(σ ^ 2 / 2)) ^ 3) +
      |s_n n - σ| / min (s_n n) σ
  have hU_lim : Tendsto U atTop (𝓝 0) := by
    have hsqrt_top : Tendsto (fun n : ℕ ↦ √((n + 1 : ℕ) : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have hterm1 :
        Tendsto (fun n : ℕ ↦
            (33 / 4 : ℝ) * R / (√((n + 1 : ℕ) : ℝ) * (√(σ ^ 2 / 2)) ^ 3))
          atTop (𝓝 0) := by
      have hden_top :
          Tendsto (fun n : ℕ ↦ √((n + 1 : ℕ) : ℝ) * (√(σ ^ 2 / 2)) ^ 3) atTop atTop :=
        hsqrt_top.atTop_mul_const (pow_pos (Real.sqrt_pos.mpr (by positivity)) 3)
      exact tendsto_const_nhds.div_atTop hden_top
    have hs_lim : Tendsto s_n atTop (𝓝 σ) := by
      have hsq_lim : Tendsto (fun n ↦ s_n n) atTop (𝓝 √(σ ^ 2)) :=
        Real.continuous_sqrt.continuousAt.tendsto.comp hm_var
      simpa only [Real.sqrt_sq hσ.le] using hsq_lim
    have hterm2 : Tendsto (fun n : ℕ ↦ |s_n n - σ| / min (s_n n) σ) atTop (𝓝 0) := by
      have hnum : Tendsto (fun n : ℕ ↦ |s_n n - σ|) atTop (𝓝 0) := by
        simpa only [Function.comp_def, sub_self, abs_zero] using
          (continuous_abs.tendsto (σ - σ)).comp (hs_lim.sub_const σ)
      have hden : Tendsto (fun n : ℕ ↦ min (s_n n) σ) atTop (𝓝 σ) := by
        simpa only [min_self] using hs_lim.min (tendsto_const_nhds (x := σ))
      have hdiv :
          Tendsto (fun n : ℕ ↦ |s_n n - σ| / min (s_n n) σ) atTop (𝓝 (0 / σ)) :=
        hnum.div hden hσ.ne'
      rwa [zero_div] at hdiv
    simpa only [add_zero] using hterm1.add hterm2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU_lim
    (Eventually.of_forall fun _ ↦ ProbabilityTheory.kolmogorovDist_nonneg _ _) ?_
  filter_upwards [hev_var_pos, hev_mean, hev_m3] with n hn_var hn_mean hn_m3
  let x : Fin (n + 1) → ℝ := fun i ↦ X i ω
  have hvar_pos : 0 < bootstrapEmpiricalVariance x := lt_trans (by positivity) hn_var
  have hs_n_pos : 0 < s_n n := Real.sqrt_pos.mpr hvar_pos
  have hs_n_ge : √(σ ^ 2 / 2) ≤ s_n n := Real.sqrt_le_sqrt hn_var.le
  have hm3_boot :
      ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), |x i - sampleMean x| ^ 3 ≤ R := by
    have hpt (i : Fin (n + 1)) :
        |x i - sampleMean x| ^ 3 ≤ 8 * |x i - θ| ^ 3 + 8 * |sampleMean x - θ| ^ 3 := by
      have heq : x i - sampleMean x = (x i - θ) - (sampleMean x - θ) := by ring
      rw [heq]
      exact abs_sub_cube_le _ _
    have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    calc ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), |x i - sampleMean x| ^ 3
        ≤ ((n + 1 : ℕ) : ℝ)⁻¹ *
            ∑ i : Fin (n + 1), (8 * |x i - θ| ^ 3 + 8 * |sampleMean x - θ| ^ 3) := by
          gcongr with i _
          exact hpt i
      _ = 8 * (((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), |x i - θ| ^ 3) +
            8 * |sampleMean x - θ| ^ 3 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← Finset.mul_sum, mul_add]
          field_simp [hn_pos.ne']
      _ ≤ 8 * (ρ + 1) + 8 * 1 ^ 3 := by
          gcongr
      _ = R := by simp [R]
  have hbe := kolmogorovDist_bootstrap_sampleMean_le x hvar_pos
  have hbe' :
      ProbabilityTheory.kolmogorovDist
        ((bootstrapMeasure x).map
          (fun xStar ↦ √((n + 1 : ℕ) : ℝ) * (sampleMean xStar - sampleMean x)))
        (gaussianReal 0 (NNReal.mk (s_n n ^ 2) (sq_nonneg (s_n n)))) ≤
        (33 / 4 : ℝ) * R / (√((n + 1 : ℕ) : ℝ) * (√(σ ^ 2 / 2)) ^ 3) := by
    have hs_eq : NNReal.mk (s_n n ^ 2) (sq_nonneg (s_n n)) =
        NNReal.mk (bootstrapEmpiricalVariance x) hvar_pos.le :=
      NNReal.eq (Real.sq_sqrt hvar_pos.le)
    rw [hs_eq]
    refine hbe.trans ?_
    gcongr
  have hgauss := kolmogorovDist_gaussianReal_zero_le hs_n_pos hσ
  rw [abs_sub_comm] at hgauss
  exact (ProbabilityTheory.kolmogorovDist_triangle _
    (gaussianReal 0 (NNReal.mk (s_n n ^ 2) (sq_nonneg (s_n n)))) _).trans
    (add_le_add hbe' hgauss)

/-- **Almost-Sure Bootstrap Consistency `d_K(H*_n, H_n) → 0` for the Sample Mean**
(Wasserman, §8.3): under i.i.d. sampling with finite third moment and positive variance `σ² > 0`,
for almost every sample trajectory, the unscaled bootstrap pivot distribution converges in
Kolmogorov distance to the true pivot distribution `d_K(H*_n, H_n) → 0`. -/
theorem bootstrap_sampleMean_kolmogorov_tendsto_zero_ae {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} {σ : ℝ}
    (hX3 : MemLp (X 0) 3 μ) (hσ : 0 < σ) (hvar : Var[X 0; μ] = σ ^ 2)
    (hindep : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) :
    ∀ᵐ ω ∂μ,
      Tendsto
        (fun n : ℕ ↦
          ProbabilityTheory.kolmogorovDist
            (((bootstrapMeasure (fun i : Fin (n + 1) ↦ X i ω)).map sampleMean).map
              (fun t ↦ t - sampleMean (fun i : Fin (n + 1) ↦ X i ω)))
            (μ.map (fun ω' ↦ sampleMean (fun i : Fin (n + 1) ↦ X i ω') - μ[X 0])))
        atTop (𝓝 0) := by
  let θ : ℝ := μ[X 0]
  let ρ : ℝ := ∫ ω', |X 0 ω' - θ| ^ 3 ∂μ
  let G : Measure ℝ := gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))
  let r : ℕ → ℝ := fun n ↦ √((n + 1 : ℕ) : ℝ)
  have hr_pos (n : ℕ) : 0 < r n := Real.sqrt_pos.mpr (by positivity)
  have hX_ae (i : ℕ) : AEMeasurable (X i) μ := (hident i).aemeasurable_fst
  have htrue_lim :
      Tendsto
        (fun n : ℕ ↦
          ProbabilityTheory.kolmogorovDist
            (μ.map (fun ω' ↦ r n * (sampleMean (fun i : Fin (n + 1) ↦ X i ω') - θ))) G)
        atTop (𝓝 0) := by
    have hsqrt_top : Tendsto r atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have hlim_rhs : Tendsto (fun n : ℕ ↦ (33 / 4 : ℝ) * ρ / (r n * σ ^ 3)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (hsqrt_top.atTop_mul_const (pow_pos hσ 3))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs
      (Eventually.of_forall fun _ ↦ ProbabilityTheory.kolmogorovDist_nonneg _ _)
      (Eventually.of_forall fun n ↦ ?_)
    have hn : 0 < n + 1 := Nat.succ_pos n
    have hsub_indep : iIndepFun (fun i : Fin (n + 1) ↦ X i.val) μ :=
      hindep.precomp Fin.val_injective
    have hsub_ident (i : Fin (n + 1)) :
        IdentDistrib (X i.val) ((fun j : Fin (n + 1) ↦ X j.val) ⟨0, hn⟩) μ μ :=
      hident i.val
    exact kolmogorovDist_sampleMean_le_berry_esseen hn hX3 hσ hvar hsub_indep hsub_ident
  filter_upwards [bootstrap_sampleMean_scaled_kolmogorov_tendsto_zero_ae hX3 hσ hvar hindep hident]
    with ω hω
  have hsum : Tendsto (fun n : ℕ ↦
      ProbabilityTheory.kolmogorovDist
        ((bootstrapMeasure (fun i : Fin (n + 1) ↦ X i ω)).map
          (fun xStar ↦ r n * (sampleMean xStar - sampleMean (fun i : Fin (n + 1) ↦ X i ω)))) G +
      ProbabilityTheory.kolmogorovDist
        (μ.map (fun ω' ↦ r n * (sampleMean (fun i : Fin (n + 1) ↦ X i ω') - θ))) G)
      atTop (𝓝 0) := by
    simpa only [add_zero] using hω.add htrue_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ ↦ ProbabilityTheory.kolmogorovDist_nonneg _ _)
    (Eventually.of_forall fun n ↦ ?_)
  let x : Fin (n + 1) → ℝ := fun i ↦ X i ω
  have hT_ae : AEMeasurable (fun ω' ↦ sampleMean (fun i : Fin (n + 1) ↦ X i ω') - θ) μ :=
    ((Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ hX_ae i.val).const_mul _).sub_const θ
  have hsm_meas : Measurable (sampleMean : (Fin (n + 1) → ℝ) → ℝ) :=
    (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i).const_mul _
  have hB1 :
      ((bootstrapMeasure x).map sampleMean).map (fun t ↦ t - sampleMean x) =
        (bootstrapMeasure x).map (fun xStar ↦ sampleMean xStar - sampleMean x) :=
    Measure.map_map (measurable_id.sub measurable_const) hsm_meas
  have hB_scale :
      ((bootstrapMeasure x).map (fun xStar ↦ sampleMean xStar - sampleMean x)).map
          (fun u ↦ r n * u) =
        (bootstrapMeasure x).map (fun xStar ↦ r n * (sampleMean xStar - sampleMean x)) :=
    Measure.map_map (measurable_const.mul measurable_id)
      (hsm_meas.sub measurable_const)
  have hT_scale :
      (μ.map (fun ω' ↦ sampleMean (fun i : Fin (n + 1) ↦ X i ω') - θ)).map
          (fun u ↦ r n * u) =
        μ.map (fun ω' ↦ r n * (sampleMean (fun i : Fin (n + 1) ↦ X i ω') - θ)) := by
    rw [AEMeasurable.map_map_of_aemeasurable (measurable_const_mul (r n)).aemeasurable hT_ae]
    rfl
  have : IsProbabilityMeasure ((bootstrapMeasure x).map sampleMean) :=
    (Measure.isProbabilityMeasure_map_iff hsm_meas.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure
      (((bootstrapMeasure x).map sampleMean).map (fun t ↦ t - sampleMean x)) :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_id.sub_const (sampleMean x)).aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure
      (μ.map (fun ω' ↦ sampleMean (fun i : Fin (n + 1) ↦ X i ω') - θ)) :=
    (Measure.isProbabilityMeasure_map_iff hT_ae).mpr inferInstance
  calc ProbabilityTheory.kolmogorovDist
        (((bootstrapMeasure x).map sampleMean).map (fun t ↦ t - sampleMean x))
        (μ.map (fun ω' ↦ sampleMean (fun i : Fin (n + 1) ↦ X i ω') - θ))
      = ProbabilityTheory.kolmogorovDist
          ((bootstrapMeasure x).map (fun xStar ↦ r n * (sampleMean xStar - sampleMean x)))
          (μ.map (fun ω' ↦ r n * (sampleMean (fun i : Fin (n + 1) ↦ X i ω') - θ))) := by
        rw [← kolmogorovDist_map_mul_pos (hr_pos n), hB1, hB_scale, hT_scale]
    _ ≤ ProbabilityTheory.kolmogorovDist
          ((bootstrapMeasure x).map (fun xStar ↦ r n * (sampleMean xStar - sampleMean x))) G +
        ProbabilityTheory.kolmogorovDist G
          (μ.map (fun ω' ↦ r n * (sampleMean (fun i : Fin (n + 1) ↦ X i ω') - θ))) :=
        ProbabilityTheory.kolmogorovDist_triangle _ G _
    _ = ProbabilityTheory.kolmogorovDist
          ((bootstrapMeasure x).map (fun xStar ↦ r n * (sampleMean xStar - sampleMean x))) G +
        ProbabilityTheory.kolmogorovDist
          (μ.map (fun ω' ↦ r n * (sampleMean (fun i : Fin (n + 1) ↦ X i ω') - θ))) G := by
        rw [ProbabilityTheory.kolmogorovDist_comm G]

/-- **Asymptotic Coverage of the Nonparametric Pivotal Bootstrap CI for the Sample Mean**
(Wasserman, Theorem 8.3):
for i.i.d. real observations `X_i` with finite third moment and positive variance `σ² > 0`, without
assuming weak convergence or bootstrap consistency, the nonparametric pivotal bootstrap interval
`[2 X̄ₙ - X̄*_{1-α/2}, 2 X̄ₙ - X̄*_{α/2}]` has asymptotic coverage `1 - α`. -/
theorem pivotalBootstrapCI_sampleMean_asymptotic_coverage {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} {σ α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hX_meas : ∀ i, Measurable (X i))
    (hX3 : MemLp (X 0) 3 μ) (hσ : 0 < σ) (hvar : Var[X 0; μ] = σ ^ 2)
    (hindep : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) :
    Tendsto
      (fun n : ℕ ↦
        μ.real {ω | μ[X 0] ∈ pivotalBootstrapInterval
          (sampleMean (fun i : Fin (n + 1) ↦ X i ω))
          (((bootstrapMeasure (fun i : Fin (n + 1) ↦ X i ω)).map sampleMean).quantile (α / 2))
          (((bootstrapMeasure (fun i : Fin (n + 1) ↦ X i ω)).map sampleMean).quantile
            (1 - α / 2))})
      atTop (𝓝 (1 - α)) := by
  let θ : ℝ := μ[X 0]
  let ρ : ℝ := ∫ ω', |X 0 ω' - θ| ^ 3 ∂μ
  let T : ℕ → Ω → ℝ := fun n ω ↦ sampleMean (fun i : Fin (n + 1) ↦ X i ω)
  let B : ℕ → Ω → Measure ℝ := fun n ω ↦
    (bootstrapMeasure (fun i : Fin (n + 1) ↦ X i ω)).map sampleMean
  let G : Measure ℝ := gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))
  let r : ℕ → ℝ := fun n ↦ √((n + 1 : ℕ) : ℝ)
  have hr_pos (n : ℕ) : 0 < r n := Real.sqrt_pos.mpr (by positivity)
  have hT_meas (n : ℕ) : Measurable (T n) :=
    (Finset.measurable_sum Finset.univ fun i _ ↦ hX_meas i.val).const_mul _
  have hB_meas (n : ℕ) : Measurable (B n) := by
    have hsm : Measurable (sampleMean : (Fin (n + 1) → ℝ) → ℝ) :=
      (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i).const_mul _
    exact (measurable_map_bootstrapMeasure hsm).comp
      (measurable_pi_iff.mpr fun i ↦ hX_meas i.val)
  have hB_prob (n : ℕ) (ω : Ω) : IsProbabilityMeasure (B n ω) := by
    have hsm : Measurable (sampleMean : (Fin (n + 1) → ℝ) → ℝ) :=
      (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i).const_mul _
    exact (Measure.isProbabilityMeasure_map_iff hsm.aemeasurable).mpr inferInstance
  have hv : NNReal.mk (σ ^ 2) (sq_nonneg σ) ≠ 0 := nnreal_sq_ne_zero hσ.ne'
  have hG : Continuous (ProbabilityTheory.cdf G) :=
    continuous_iff_continuousAt.mpr fun x ↦
      (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 hv x).continuousAt
  have hconv :
      Tendsto (fun n ↦ ProbabilityTheory.kolmogorovDist (μ.map (fun ω ↦ r n * (T n ω - θ))) G)
        atTop (𝓝 0) := by
    have hsqrt_top : Tendsto r atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have hlim_rhs : Tendsto (fun n : ℕ ↦ (33 / 4 : ℝ) * ρ / (r n * σ ^ 3)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (hsqrt_top.atTop_mul_const (pow_pos hσ 3))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs
      (Eventually.of_forall fun _ ↦ ProbabilityTheory.kolmogorovDist_nonneg _ _)
      (Eventually.of_forall fun n ↦ ?_)
    have hn : 0 < n + 1 := Nat.succ_pos n
    exact kolmogorovDist_sampleMean_le_berry_esseen hn hX3 hσ hvar
      (hindep.precomp Fin.val_injective) (fun i ↦ hident i.val)
  have hboot :
      TendstoInMeasure μ
        (fun n ω ↦ ProbabilityTheory.kolmogorovDist
          ((B n ω).map (fun t ↦ t - T n ω)) (μ.map (fun ω' ↦ T n ω' - θ)))
        atTop 0 :=
    AllOfStatistics.Ch05.tendstoInMeasure_of_tendsto_ae
      (fun n ↦ (measurable_kolmogorovDist_map_sub (hT_meas n) (hB_meas n)
        (hB_prob n) _).aestronglyMeasurable)
      (bootstrap_sampleMean_kolmogorov_tendsto_zero_ae hX3 hσ hvar hindep hident)
  exact pivotalBootstrapCI_asymptotic_coverage_of_tendsto_kolmogorovDist
    hα hr_pos (fun n ↦ (hT_meas n).aemeasurable) hG hB_prob hconv hboot

private lemma hasStrictDerivAt_diff_bound {g : ℝ → ℝ} {g' θ c : ℝ}
    (hg_deriv : HasStrictDerivAt g g' θ) (hc : 0 < c) :
    ∃ δ > 0, ∀ x y : ℝ,
      |x - θ| < δ → |y - θ| < δ → |g x - g y - g' * (x - y)| ≤ c * |x - y| := by
  have hl := hasStrictDerivAt_iff_hasStrictFDerivAt.mp hg_deriv
  rw [hasStrictFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff] at hl
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hl hc)
  refine ⟨δ, hδ, fun x y hx hy ↦ ?_⟩
  have hxy : (x, y) ∈ Metric.ball (θ, θ) δ := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    exact ⟨hx, hy⟩
  simpa [Real.norm_eq_abs, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm] using
    hball (x, y) hxy

private lemma true_smooth_sampleMean_scaled_kolmogorov_tendsto_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} {σ : ℝ}
    (hX3 : MemLp (X 0) 3 μ) (hσ : 0 < σ) (hvar : Var[X 0; μ] = σ ^ 2)
    (hindep : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    {g : ℝ → ℝ} (hg_meas : Measurable g) {g' : ℝ}
    (hg_deriv : HasStrictDerivAt g g' μ[X 0]) (hg' : g' ≠ 0) :
    Tendsto
      (fun n : ℕ ↦ ProbabilityTheory.kolmogorovDist
        (μ.map (fun ω' ↦ √((n + 1 : ℕ) : ℝ) *
          (g (sampleMean (fun i : Fin (n + 1) ↦ X i ω')) - g μ[X 0])))
        (gaussianReal 0 (NNReal.mk ((g' * σ) ^ 2) (sq_nonneg (g' * σ)))))
      atTop (𝓝 0) := by
  let θ : ℝ := μ[X 0]
  let r : ℕ → ℝ := fun n ↦ √((n + 1 : ℕ) : ℝ)
  have hr_pos (n : ℕ) : 0 < r n := Real.sqrt_pos.mpr (by positivity)
  let s_g : ℝ := |g'| * σ
  have hsg_pos : 0 < s_g := mul_pos (abs_pos.mpr hg') hσ
  have hsg_nn :
      NNReal.mk (s_g ^ 2) (sq_nonneg s_g) = NNReal.mk ((g' * σ) ^ 2) (sq_nonneg (g' * σ)) :=
    NNReal.eq (by simp only [s_g, mul_pow, sq_abs])
  let G_sig : Measure ℝ := gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))
  let G_lim : Measure ℝ := gaussianReal 0 (NNReal.mk ((g' * σ) ^ 2) (sq_nonneg (g' * σ)))
  have hG_lim_eq : G_sig.map (fun z ↦ g' * z) = G_lim := by
    dsimp only [G_sig, G_lim]
    rw [gaussianReal_map_const_mul, mul_zero]
    refine congrArg (gaussianReal 0) (NNReal.eq ?_)
    simp [NNReal.coe_mk, mul_pow]
  have hG_lip (x y : ℝ) :
      |ProbabilityTheory.cdf G_lim x - ProbabilityTheory.cdf G_lim y| ≤ s_g⁻¹ * |x - y| := by
    simpa only [G_lim, hsg_nn] using abs_cdf_gaussianReal_sub_le hsg_pos x y
  have hX_ae (i : ℕ) : AEMeasurable (X i) μ := (hident i).aemeasurable_fst
  have hXbar_ae (n : ℕ) :
      AEMeasurable (fun ω' ↦ sampleMean (fun i : Fin (n + 1) ↦ X i ω')) μ := by
    have hsum : AEMeasurable (fun ω' ↦ ∑ i : Fin (n + 1), X i.val ω') μ :=
      Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ hX_ae i.val
    simpa only [sampleMean, Fintype.card_fin] using hsum.const_mul (((n + 1 : ℕ) : ℝ)⁻¹)
  have hXbar_L2 (n : ℕ) :
      MemLp (fun ω' ↦ sampleMean (fun i : Fin (n + 1) ↦ X i ω')) 2 μ := by
    have h0 : MemLp (X 0) 2 μ := hX3.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 3)
    have hi (i : Fin (n + 1)) : MemLp (X i.val) 2 μ := (hident i.val).memLp_iff.mpr h0
    have hsum : MemLp (fun ω' ↦ ∑ i : Fin (n + 1), X i.val ω') 2 μ := by
      have heq : (fun ω' ↦ ∑ i : Fin (n + 1), X i.val ω') = ∑ i : Fin (n + 1), X i.val := by
        ext ω'; simp
      rw [heq]
      exact memLp_finsetSum' Finset.univ fun i _ ↦ hi i
    simpa only [sampleMean, Fintype.card_fin] using hsum.const_mul (((n + 1 : ℕ) : ℝ)⁻¹)
  have hXbar_mean (n : ℕ) :
      μ[fun ω' ↦ sampleMean (fun i : Fin (n + 1) ↦ X i ω')] = θ := by
    have hint_i (i : Fin (n + 1)) : Integrable (X i.val) μ :=
      ((hident i.val).memLp_iff.mpr (hX3.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 3))).integrable
        one_le_two
    simp only [sampleMean, Fintype.card_fin]
    rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hint_i i]
    have hcongr : ∑ i : Fin (n + 1), μ[X i.val] = ∑ _i : Fin (n + 1), θ :=
      Finset.sum_congr rfl fun i _ ↦ (hident i.val).integral_eq
    rw [hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ (by positivity : ((n + 1 : ℕ) : ℝ) ≠ 0), one_mul]
  have hXbar_var (n : ℕ) :
      Var[fun ω' ↦ sampleMean (fun i : Fin (n + 1) ↦ X i ω'); μ] =
        σ ^ 2 / ((n + 1 : ℕ) : ℝ) := by
    have hind_sum :
        Var[fun ω' ↦ ∑ i : Fin (n + 1), X i.val ω'; μ] =
          ∑ i : Fin (n + 1), Var[X i.val; μ] := by
      have hind_pair :
          Pairwise fun i j : Fin (n + 1) ↦ IndepFun (X i.val) (X j.val) μ := fun _ _ hij ↦
        (hindep.precomp Fin.val_injective).indepFun hij
      have hi2 (i : Fin (n + 1)) : MemLp (X i.val) 2 μ :=
        (hident i.val).memLp_iff.mpr (hX3.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 3))
      have heq_fn : (fun ω' ↦ ∑ i : Fin (n + 1), X i.val ω') = ∑ i : Fin (n + 1), X i.val := by
        ext ω'; simp
      rw [heq_fn]
      exact ProbabilityTheory.IndepFun.variance_sum (fun i _ ↦ hi2 i) fun i _ j _ hij ↦
        hind_pair hij
    have hvar_i (i : Fin (n + 1)) : Var[X i.val; μ] = σ ^ 2 :=
      (hident i.val).variance_eq.trans hvar
    simp only [sampleMean, Fintype.card_fin]
    rw [ProbabilityTheory.variance_const_mul, hind_sum]
    simp_rw [hvar_i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hn_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hn_ne]
  rw [Metric.tendsto_nhds]
  intro ε hε
  let η : ℝ := min 1 (ε * s_g / 8)
  have hη_pos : 0 < η := by positivity
  have hη_le : s_g⁻¹ * η ≤ ε / 8 := by
    calc s_g⁻¹ * η ≤ s_g⁻¹ * (ε * s_g / 8) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (inv_nonneg.mpr hsg_pos.le)
      _ = ε / 8 := by field_simp [hsg_pos.ne']
  let R : ℝ := √(8 * σ ^ 2 / ε)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  let c : ℝ := η / R
  have hc_pos : 0 < c := div_pos hη_pos hR_pos
  obtain ⟨δ, hδ_pos, hδ_bound⟩ := hasStrictDerivAt_diff_bound hg_deriv hc_pos
  have hlin_lim :
      Tendsto (fun n : ℕ ↦ ProbabilityTheory.kolmogorovDist
          (μ.map (fun ω' ↦ r n * g' * (sampleMean (fun i : Fin (n + 1) ↦ X i ω') - θ)))
          G_lim)
        atTop (𝓝 0) := by
    have heq (n : ℕ) :
        ProbabilityTheory.kolmogorovDist
            (μ.map (fun ω' ↦ r n * g' * (sampleMean (fun i : Fin (n + 1) ↦ X i ω') - θ)))
            G_lim =
          ProbabilityTheory.kolmogorovDist
            (μ.map (fun ω' ↦ r n * (sampleMean (fun i : Fin (n + 1) ↦ X i ω') - θ)))
            G_sig := by
      have hmap1 :
          μ.map (fun ω' ↦ r n * g' * (sampleMean (fun i : Fin (n + 1) ↦ X i ω') - θ)) =
            (μ.map (fun ω' ↦ r n * (sampleMean (fun i : Fin (n + 1) ↦ X i ω') - θ))).map
              (fun z ↦ g' * z) := by
        rw [AEMeasurable.map_map_of_aemeasurable (measurable_const_mul g').aemeasurable
          (((hXbar_ae n).sub_const θ).const_mul (r n))]
        congr 1
        ext ω'
        dsimp only [Function.comp_apply]
        ring
      have : IsProbabilityMeasure
          (μ.map (fun ω' ↦ r n * (sampleMean (fun i : Fin (n + 1) ↦ X i ω') - θ))) :=
        (Measure.isProbabilityMeasure_map_iff
          (((hXbar_ae n).sub_const θ).const_mul (r n))).mpr inferInstance
      rw [hmap1, ← hG_lim_eq]
      simpa only [add_zero] using ProbabilityTheory.kolmogorovDist_map_mul_add _ _ hg' 0
    simp_rw [heq]
    let ρ : ℝ := ∫ ω', |X 0 ω' - θ| ^ 3 ∂μ
    have hsqrt_top : Tendsto r atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have hlim_rhs : Tendsto (fun n : ℕ ↦ (33 / 4 : ℝ) * ρ / (r n * σ ^ 3)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (hsqrt_top.atTop_mul_const (pow_pos hσ 3))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs
      (Eventually.of_forall fun _ ↦ ProbabilityTheory.kolmogorovDist_nonneg _ _)
      (Eventually.of_forall fun n ↦ ?_)
    have hn : 0 < n + 1 := Nat.succ_pos n
    exact kolmogorovDist_sampleMean_le_berry_esseen hn hX3 hσ hvar
      (hindep.precomp Fin.val_injective) (fun i ↦ hident i.val)
  have hlin_ev : ∀ᶠ n : ℕ in atTop,
      ProbabilityTheory.kolmogorovDist
        (μ.map (fun ω' ↦ r n * g' * (sampleMean (fun i : Fin (n + 1) ↦ X i ω') - θ)))
        G_lim < ε / 4 :=
    hlin_lim.eventually (gt_mem_nhds (by positivity))
  have hn_ev : ∀ᶠ n : ℕ in atTop, σ ^ 2 / (((n + 1 : ℕ) : ℝ) * δ ^ 2) < ε / 4 := by
    have h1 : Tendsto (fun n : ℕ ↦ σ ^ 2 / (((n + 1 : ℕ) : ℝ) * δ ^ 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).atTop_mul_const
          (sq_pos_of_pos hδ_pos))
    exact h1.eventually (gt_mem_nhds (by positivity))
  filter_upwards [hlin_ev, hn_ev] with n hn_lin hn_n
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (ProbabilityTheory.kolmogorovDist_nonneg _ _)]
  have hU_ae :
      AEMeasurable (fun ω' ↦ r n * (g (sampleMean (fun i : Fin (n + 1) ↦ X i ω')) - g θ)) μ :=
    ((hg_meas.comp_aemeasurable (hXbar_ae n)).sub_const (g θ)).const_mul (r n)
  have hV_ae :
      AEMeasurable (fun ω' ↦ r n * g' * (sampleMean (fun i : Fin (n + 1) ↦ X i ω') - θ)) μ :=
    ((hXbar_ae n).sub_const θ).const_mul (r n * g')
  have hpert := kolmogorovDist_map_le_of_lip_cdf hU_ae hV_ae (inv_nonneg.mpr hsg_pos.le)
    hη_pos.le hG_lip (η := η) (ν := μ)
  have hsub :
      {ω' | η < |r n * (g (sampleMean (fun i : Fin (n + 1) ↦ X i ω')) - g θ) -
          r n * g' * (sampleMean (fun i : Fin (n + 1) ↦ X i ω') - θ)|} ⊆
        {ω' | δ ≤ |sampleMean (fun i : Fin (n + 1) ↦ X i ω') - θ|} ∪
          {ω' | R / r n ≤ |sampleMean (fun i : Fin (n + 1) ↦ X i ω') - θ|} := by
    intro ω' hω'
    dsimp only [Set.mem_ofPred_eq] at hω'
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
    have h1 := hδ_bound _ θ hnot.1 (by simpa only [θ, sub_self, abs_zero] using hδ_pos)
    have hdiff_eq :
        r n * (g (sampleMean (fun i : Fin (n + 1) ↦ X i ω')) - g θ) -
            r n * g' * (sampleMean (fun i : Fin (n + 1) ↦ X i ω') - θ) =
          r n * (g (sampleMean (fun i : Fin (n + 1) ↦ X i ω')) - g θ -
            g' * (sampleMean (fun i : Fin (n + 1) ↦ X i ω') - θ)) := by ring
    have hrn_nonneg : 0 ≤ r n := (hr_pos n).le
    have hle_eta :
        |r n * (g (sampleMean (fun i : Fin (n + 1) ↦ X i ω')) - g θ) -
            r n * g' * (sampleMean (fun i : Fin (n + 1) ↦ X i ω') - θ)| ≤ η := by
      calc |r n * (g (sampleMean (fun i : Fin (n + 1) ↦ X i ω')) - g θ) -
              r n * g' * (sampleMean (fun i : Fin (n + 1) ↦ X i ω') - θ)|
          = r n * |g (sampleMean (fun i : Fin (n + 1) ↦ X i ω')) - g θ -
              g' * (sampleMean (fun i : Fin (n + 1) ↦ X i ω') - θ)| := by
            rw [hdiff_eq, abs_mul, abs_of_nonneg hrn_nonneg]
        _ ≤ r n * (c * |sampleMean (fun i : Fin (n + 1) ↦ X i ω') - θ|) :=
            mul_le_mul_of_nonneg_left h1 hrn_nonneg
        _ = c * (r n * |sampleMean (fun i : Fin (n + 1) ↦ X i ω') - θ|) := by ring
        _ ≤ c * R := by
            have hmul : r n * |sampleMean (fun i : Fin (n + 1) ↦ X i ω') - θ| ≤ R := by
              have := (lt_div_iff₀' (hr_pos n)).mp hnot.2
              linarith
            exact mul_le_mul_of_nonneg_left hmul hc_pos.le
        _ = η := by
            dsimp only [c]
            field_simp [hR_pos.ne']
    exact (lt_of_lt_of_le hω' hle_eta).false
  have hcheb (t : ℝ) (ht : 0 < t) :
      μ.real {ω' | t ≤ |sampleMean (fun i : Fin (n + 1) ↦ X i ω') - θ|} ≤
        σ ^ 2 / (((n + 1 : ℕ) : ℝ) * t ^ 2) := by
    have h1 := ENNReal.toReal_le_of_le_ofReal
      (div_nonneg (variance_nonneg _ μ) (sq_nonneg t))
      (meas_ge_le_variance_div_sq (hXbar_L2 n) ht)
    rw [hXbar_mean n, hXbar_var n, div_div] at h1
    exact h1
  have hb1 :
      μ.real {ω' | δ ≤ |sampleMean (fun i : Fin (n + 1) ↦ X i ω') - θ|} < ε / 4 :=
    (hcheb δ hδ_pos).trans_lt hn_n
  have hb2 :
      μ.real {ω' | R / r n ≤ |sampleMean (fun i : Fin (n + 1) ↦ X i ω') - θ|} ≤ ε / 8 := by
    have h1 := hcheb (R / r n) (div_pos hR_pos (hr_pos n))
    have hsq : ((n + 1 : ℕ) : ℝ) * (R / r n) ^ 2 = R ^ 2 := by
      rw [div_pow, show r n ^ 2 = ((n + 1 : ℕ) : ℝ) from Real.sq_sqrt (by positivity)]
      field_simp [(by positivity : ((n + 1 : ℕ) : ℝ) ≠ 0)]
    have hR2 : R ^ 2 = 8 * σ ^ 2 / ε := Real.sq_sqrt (by positivity)
    rw [hsq, hR2] at h1
    refine h1.trans_eq ?_
    field_simp [hσ.ne', hε.ne']
  have hbad_le :
      μ.real {ω' | η < |r n * (g (sampleMean (fun i : Fin (n + 1) ↦ X i ω')) - g θ) -
          r n * g' * (sampleMean (fun i : Fin (n + 1) ↦ X i ω') - θ)|} ≤
        ε / 4 + ε / 8 := by
    have h1 := (measureReal_mono hsub (measure_ne_top μ _)).trans (measureReal_union_le _ _)
    linarith
  linarith

/-- **Almost-Sure Bootstrap Consistency for Smooth Plug-in Functionals `g(X̄ₙ)`**
(Wasserman, §8.3): for i.i.d. observations with finite third moment and positive variance
`σ² > 0`, and a measurable function `g : ℝ → ℝ` strictly differentiable at `μ = 𝔼[X₀]` with
`g'(μ) ≠ 0`, almost surely `d_K(Law_*(g(X̄*) - g(X̄ₙ)), Law(g(X̄ₙ) - g(μ))) → 0`. -/
theorem bootstrap_smooth_sampleMean_kolmogorov_tendsto_zero_ae {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} {σ : ℝ}
    (hX3 : MemLp (X 0) 3 μ) (hσ : 0 < σ) (hvar : Var[X 0; μ] = σ ^ 2)
    (hindep : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    {g : ℝ → ℝ} (hg_meas : Measurable g) {g' : ℝ}
    (hg_deriv : HasStrictDerivAt g g' μ[X 0]) (hg' : g' ≠ 0) :
    ∀ᵐ ω ∂μ,
      Tendsto
        (fun n : ℕ ↦
          ProbabilityTheory.kolmogorovDist
            (((bootstrapMeasure (fun i : Fin (n + 1) ↦ X i ω)).map
              (fun xStar ↦ g (sampleMean xStar))).map
              (fun t ↦ t - g (sampleMean (fun i : Fin (n + 1) ↦ X i ω))))
            (μ.map (fun ω' ↦ g (sampleMean (fun i : Fin (n + 1) ↦ X i ω')) - g μ[X 0])))
        atTop (𝓝 0) := by
  let θ : ℝ := μ[X 0]
  let r : ℕ → ℝ := fun n ↦ √((n + 1 : ℕ) : ℝ)
  have hr_pos (n : ℕ) : 0 < r n := Real.sqrt_pos.mpr (by positivity)
  let s_g : ℝ := |g'| * σ
  have hsg_pos : 0 < s_g := mul_pos (abs_pos.mpr hg') hσ
  have hsg_nn :
      NNReal.mk (s_g ^ 2) (sq_nonneg s_g) = NNReal.mk ((g' * σ) ^ 2) (sq_nonneg (g' * σ)) :=
    NNReal.eq (by simp only [s_g, mul_pow, sq_abs])
  let G_sig : Measure ℝ := gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))
  let G_lim : Measure ℝ := gaussianReal 0 (NNReal.mk ((g' * σ) ^ 2) (sq_nonneg (g' * σ)))
  have hG_lim_eq : G_sig.map (fun z ↦ g' * z) = G_lim := by
    dsimp only [G_sig, G_lim]
    rw [gaussianReal_map_const_mul, mul_zero]
    refine congrArg (gaussianReal 0) (NNReal.eq ?_)
    simp [NNReal.coe_mk, mul_pow]
  have hG_lip (x y : ℝ) :
      |ProbabilityTheory.cdf G_lim x - ProbabilityTheory.cdf G_lim y| ≤ s_g⁻¹ * |x - y| := by
    simpa only [G_lim, hsg_nn] using abs_cdf_gaussianReal_sub_le hsg_pos x y
  have hX_ae (i : ℕ) : AEMeasurable (X i) μ := (hident i).aemeasurable_fst
  have hXbar_ae (n : ℕ) :
      AEMeasurable (fun ω' ↦ sampleMean (fun i : Fin (n + 1) ↦ X i ω')) μ := by
    have hsum : AEMeasurable (fun ω' ↦ ∑ i : Fin (n + 1), X i.val ω') μ :=
      Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ hX_ae i.val
    simpa only [sampleMean, Fintype.card_fin] using hsum.const_mul (((n + 1 : ℕ) : ℝ)⁻¹)
  have hsm_meas (n : ℕ) : Measurable (sampleMean : (Fin (n + 1) → ℝ) → ℝ) :=
    (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i).const_mul _
  have hlittle (c : ℝ) (hc : 0 < c) := hasStrictDerivAt_diff_bound hg_deriv hc
  have htrue_g_lim := true_smooth_sampleMean_scaled_kolmogorov_tendsto_zero
    hX3 hσ hvar hindep hident hg_meas hg_deriv hg'
  filter_upwards [ae_slln_moments_sampleMean hX3 hvar hindep hident,
    bootstrap_sampleMean_scaled_kolmogorov_tendsto_zero_ae hX3 hσ hvar hindep hident]
    with ω ⟨hm1, hm_var, _⟩ hboot_scaled
  have hboot_g_lim :
      Tendsto
        (fun n : ℕ ↦
          ProbabilityTheory.kolmogorovDist
            ((bootstrapMeasure (fun i : Fin (n + 1) ↦ X i ω)).map
              (fun xStar ↦ r n * (g (sampleMean xStar) -
                g (sampleMean (fun i : Fin (n + 1) ↦ X i ω)))))
            G_lim)
        atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let η : ℝ := min 1 (ε * s_g / 8)
    have hη_pos : 0 < η := by positivity
    have hη_le : s_g⁻¹ * η ≤ ε / 8 := by
      calc s_g⁻¹ * η ≤ s_g⁻¹ * (ε * s_g / 8) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (inv_nonneg.mpr hsg_pos.le)
        _ = ε / 8 := by field_simp [hsg_pos.ne']
    let M : ℝ := 2 * σ ^ 2 + 1
    have hM_pos : 0 < M := by positivity
    let R : ℝ := √(8 * M / ε)
    have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
    let c : ℝ := η / R
    have hc_pos : 0 < c := div_pos hη_pos hR_pos
    obtain ⟨δ, hδ_pos, hδ_bound⟩ := hlittle c hc_pos
    have h_m_ev : ∀ᶠ n : ℕ in atTop,
        |sampleMean (fun i : Fin (n + 1) ↦ X i ω) - θ| < δ / 2 := by
      refine (Metric.tendsto_nhds.mp hm1 (δ / 2) (half_pos hδ_pos)).mono fun n hn ↦ ?_
      simpa only [Real.dist_eq] using hn
    have h_v_ev : ∀ᶠ n : ℕ in atTop,
        bootstrapEmpiricalVariance (fun i : Fin (n + 1) ↦ X i ω) ≤ M :=
      (hm_var.eventually (gt_mem_nhds (by linarith [sq_nonneg σ] : σ ^ 2 < M))).mono
        fun _ h ↦ h.le
    have h_n_ev : ∀ᶠ n : ℕ in atTop, M / (((n + 1 : ℕ) : ℝ) * (δ / 2) ^ 2) < ε / 4 := by
      have h1 : Tendsto (fun n : ℕ ↦ M / (((n + 1 : ℕ) : ℝ) * (δ / 2) ^ 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).atTop_mul_const
            (sq_pos_of_pos (half_pos hδ_pos)))
      exact h1.eventually (gt_mem_nhds (by positivity))
    have h_b_ev : ∀ᶠ n : ℕ in atTop,
        ProbabilityTheory.kolmogorovDist
          ((bootstrapMeasure (fun i : Fin (n + 1) ↦ X i ω)).map
            (fun xStar ↦ r n * (sampleMean xStar - sampleMean (fun i : Fin (n + 1) ↦ X i ω))))
          G_sig < ε / 4 :=
      hboot_scaled.eventually (gt_mem_nhds (by positivity))
    filter_upwards [h_m_ev, h_v_ev, h_n_ev, h_b_ev] with n hn_m hn_v hn_n hn_b
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (ProbabilityTheory.kolmogorovDist_nonneg _ _)]
    let x : Fin (n + 1) → ℝ := fun i ↦ X i ω
    let μ_b : Measure (Fin (n + 1) → ℝ) := bootstrapMeasure x
    let m : ℝ := sampleMean x
    have hU_meas :
        Measurable (fun xStar : Fin (n + 1) → ℝ ↦ r n * (g (sampleMean xStar) - g m)) :=
      ((hg_meas.comp (hsm_meas n)).sub_const (g m)).const_mul (r n)
    have hV_meas :
        Measurable (fun xStar : Fin (n + 1) → ℝ ↦ r n * g' * (sampleMean xStar - m)) :=
      ((hsm_meas n).sub_const m).const_mul (r n * g')
    have hpert := kolmogorovDist_map_le_of_lip_cdf hU_meas.aemeasurable hV_meas.aemeasurable
      (inv_nonneg.mpr hsg_pos.le) hη_pos.le hG_lip (η := η) (ν := μ_b)
    have hlin_b :
        ProbabilityTheory.kolmogorovDist (μ_b.map (fun xStar ↦ r n * g' * (sampleMean xStar - m)))
          G_lim < ε / 4 := by
      have hmap1 :
          μ_b.map (fun xStar ↦ r n * g' * (sampleMean xStar - m)) =
            (μ_b.map (fun xStar ↦ r n * (sampleMean xStar - m))).map (fun z ↦ g' * z) := by
        have hfn :
            (fun xStar : Fin (n + 1) → ℝ ↦ r n * g' * (sampleMean xStar - m)) =
              (fun z ↦ g' * z) ∘ (fun xStar ↦ r n * (sampleMean xStar - m)) := by
          ext xStar; simp only [Function.comp_apply]; ring
        rw [hfn]
        exact (Measure.map_map (measurable_const.mul measurable_id)
          (((hsm_meas n).sub_const m).const_mul (r n))).symm
      have : IsProbabilityMeasure (μ_b.map (fun xStar ↦ r n * (sampleMean xStar - m))) :=
        (Measure.isProbabilityMeasure_map_iff
          (((hsm_meas n).sub_const m).const_mul (r n)).aemeasurable).mpr inferInstance
      rw [hmap1, ← hG_lim_eq]
      have heq := ProbabilityTheory.kolmogorovDist_map_mul_add
        (μ_b.map (fun xStar ↦ r n * (sampleMean xStar - m))) G_sig hg' 0
      simp only [add_zero] at heq
      rw [heq]
      exact hn_b
    have hsub :
        {xStar : Fin (n + 1) → ℝ |
            η < |r n * (g (sampleMean xStar) - g m) - r n * g' * (sampleMean xStar - m)|} ⊆
          {xStar : Fin (n + 1) → ℝ | δ / 2 ≤ |sampleMean xStar - m|} ∪
            {xStar : Fin (n + 1) → ℝ | R / r n ≤ |sampleMean xStar - m|} := by
      intro xStar hxStar
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
      have hx_close : |sampleMean xStar - θ| < δ := by
        calc |sampleMean xStar - θ|
            = |(sampleMean xStar - m) + (m - θ)| := by ring_nf
          _ ≤ |sampleMean xStar - m| + |m - θ| := abs_add_le _ _
          _ < δ / 2 + δ / 2 := add_lt_add hnot.1 hn_m
          _ = δ := by ring
      have hm_close : |m - θ| < δ := hn_m.trans (half_lt_self hδ_pos)
      have h1 := hδ_bound (sampleMean xStar) m hx_close hm_close
      have hdiff_eq :
          r n * (g (sampleMean xStar) - g m) - r n * g' * (sampleMean xStar - m) =
            r n * (g (sampleMean xStar) - g m - g' * (sampleMean xStar - m)) := by ring
      have hrn_nonneg : 0 ≤ r n := (hr_pos n).le
      have hle_eta :
          |r n * (g (sampleMean xStar) - g m) - r n * g' * (sampleMean xStar - m)| ≤ η := by
        calc |r n * (g (sampleMean xStar) - g m) - r n * g' * (sampleMean xStar - m)|
            = r n * |g (sampleMean xStar) - g m - g' * (sampleMean xStar - m)| := by
              rw [hdiff_eq, abs_mul, abs_of_nonneg hrn_nonneg]
          _ ≤ r n * (c * |sampleMean xStar - m|) := mul_le_mul_of_nonneg_left h1 hrn_nonneg
          _ = c * (r n * |sampleMean xStar - m|) := by ring
          _ ≤ c * R := by
              have hmul : r n * |sampleMean xStar - m| ≤ R := by
                have := (lt_div_iff₀' (hr_pos n)).mp hnot.2
                linarith
              exact mul_le_mul_of_nonneg_left hmul hc_pos.le
          _ = η := by
              dsimp only [c]
              field_simp [hR_pos.ne']
      exact (lt_of_lt_of_le hxStar hle_eta).false
    have hsm_L2 : MemLp (sampleMean : (Fin (n + 1) → ℝ) → ℝ) 2 μ_b := by
      have hi (i : Fin (n + 1)) : MemLp (fun xStar : Fin (n + 1) → ℝ ↦ xStar i) 2 μ_b :=
        (memLp_id_empiricalMeasureOfFintype x 2).comp_measurePreserving (measurePreserving_eval _ i)
      have hsum : MemLp (fun xStar : Fin (n + 1) → ℝ ↦ ∑ i : Fin (n + 1), xStar i) 2 μ_b := by
        have heq : (fun xStar : Fin (n + 1) → ℝ ↦ ∑ i : Fin (n + 1), xStar i) =
            ∑ i : Fin (n + 1), fun xStar : Fin (n + 1) → ℝ ↦ xStar i := by
          ext xStar; simp
        rw [heq]
        exact memLp_finsetSum' Finset.univ fun i _ ↦ hi i
      have hsm_eq :
          (sampleMean : (Fin (n + 1) → ℝ) → ℝ) =
            fun xStar ↦ ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), xStar i := by
        funext xStar
        simp only [sampleMean, Fintype.card_fin]
      rw [hsm_eq]
      exact hsum.const_mul (((n + 1 : ℕ) : ℝ)⁻¹)
    have hsm_mean : μ_b[sampleMean] = m := integral_sampleMean_bootstrapMeasure x
    have hsm_var : Var[sampleMean; μ_b] = bootstrapEmpiricalVariance x / ((n + 1 : ℕ) : ℝ) := by
      rw [bootstrap_variance_plugin_eq x, Fintype.card_fin, div_eq_inv_mul]
    have hcheb_b (t : ℝ) (ht : 0 < t) :
        μ_b.real {xStar | t ≤ |sampleMean xStar - m|} ≤
          M / (((n + 1 : ℕ) : ℝ) * t ^ 2) := by
      have h1 := ENNReal.toReal_le_of_le_ofReal
        (div_nonneg (variance_nonneg _ μ_b) (sq_nonneg t))
        (meas_ge_le_variance_div_sq hsm_L2 ht)
      rw [hsm_mean, hsm_var, div_div] at h1
      exact h1.trans (by gcongr)
    have hb1 : μ_b.real {xStar | δ / 2 ≤ |sampleMean xStar - m|} < ε / 4 :=
      (hcheb_b (δ / 2) (half_pos hδ_pos)).trans_lt hn_n
    have hb2 : μ_b.real {xStar | R / r n ≤ |sampleMean xStar - m|} ≤ ε / 8 := by
      have h1 := hcheb_b (R / r n) (div_pos hR_pos (hr_pos n))
      have hsq : ((n + 1 : ℕ) : ℝ) * (R / r n) ^ 2 = R ^ 2 := by
        rw [div_pow, show r n ^ 2 = ((n + 1 : ℕ) : ℝ) from Real.sq_sqrt (by positivity)]
        field_simp [(by positivity : ((n + 1 : ℕ) : ℝ) ≠ 0)]
      have hR2 : R ^ 2 = 8 * M / ε := Real.sq_sqrt (by positivity)
      rw [hsq, hR2] at h1
      refine h1.trans_eq ?_
      field_simp [hM_pos.ne', hε.ne']
    have hbad_le :
        μ_b.real {xStar | η < |r n * (g (sampleMean xStar) - g m) -
            r n * g' * (sampleMean xStar - m)|} ≤ ε / 4 + ε / 8 := by
      have h1 := (measureReal_mono hsub (measure_ne_top μ_b _)).trans (measureReal_union_le _ _)
      linarith
    linarith
  have hsum : Tendsto (fun n : ℕ ↦
      ProbabilityTheory.kolmogorovDist
        ((bootstrapMeasure (fun i : Fin (n + 1) ↦ X i ω)).map
          (fun xStar ↦ r n * (g (sampleMean xStar) -
            g (sampleMean (fun i : Fin (n + 1) ↦ X i ω))))) G_lim +
      ProbabilityTheory.kolmogorovDist
        (μ.map (fun ω' ↦ r n * (g (sampleMean (fun i : Fin (n + 1) ↦ X i ω')) - g θ))) G_lim)
      atTop (𝓝 0) := by
    simpa only [add_zero] using hboot_g_lim.add htrue_g_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ ↦ ProbabilityTheory.kolmogorovDist_nonneg _ _)
    (Eventually.of_forall fun n ↦ ?_)
  let x : Fin (n + 1) → ℝ := fun i ↦ X i ω
  have hB1 :
      ((bootstrapMeasure x).map (fun xStar ↦ g (sampleMean xStar))).map
          (fun t ↦ t - g (sampleMean x)) =
        (bootstrapMeasure x).map (fun xStar ↦ g (sampleMean xStar) - g (sampleMean x)) :=
    Measure.map_map (measurable_id.sub measurable_const) (hg_meas.comp (hsm_meas n))
  have hB_scale :
      ((bootstrapMeasure x).map (fun xStar ↦ g (sampleMean xStar) - g (sampleMean x))).map
          (fun u ↦ r n * u) =
        (bootstrapMeasure x).map
          (fun xStar ↦ r n * (g (sampleMean xStar) - g (sampleMean x))) :=
    Measure.map_map (measurable_const.mul measurable_id)
      ((hg_meas.comp (hsm_meas n)).sub measurable_const)
  have hgT_ae : AEMeasurable (fun ω' ↦ g (sampleMean (fun i : Fin (n + 1) ↦ X i ω')) - g θ) μ :=
    (hg_meas.comp_aemeasurable (hXbar_ae n)).sub_const (g θ)
  have hT_scale :
      (μ.map (fun ω' ↦ g (sampleMean (fun i : Fin (n + 1) ↦ X i ω')) - g θ)).map
          (fun u ↦ r n * u) =
        μ.map (fun ω' ↦ r n * (g (sampleMean (fun i : Fin (n + 1) ↦ X i ω')) - g θ)) := by
    rw [AEMeasurable.map_map_of_aemeasurable (measurable_const_mul (r n)).aemeasurable hgT_ae]
    rfl
  have : IsProbabilityMeasure ((bootstrapMeasure x).map (fun xStar ↦ g (sampleMean xStar))) :=
    (Measure.isProbabilityMeasure_map_iff (hg_meas.comp (hsm_meas n)).aemeasurable).mpr
      inferInstance
  have : IsProbabilityMeasure
      (((bootstrapMeasure x).map (fun xStar ↦ g (sampleMean xStar))).map
        (fun t ↦ t - g (sampleMean x))) :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_id.sub_const (g (sampleMean x))).aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure
      (μ.map (fun ω' ↦ g (sampleMean (fun i : Fin (n + 1) ↦ X i ω')) - g θ)) :=
    (Measure.isProbabilityMeasure_map_iff hgT_ae).mpr inferInstance
  calc ProbabilityTheory.kolmogorovDist
        (((bootstrapMeasure x).map (fun xStar ↦ g (sampleMean xStar))).map
          (fun t ↦ t - g (sampleMean x)))
        (μ.map (fun ω' ↦ g (sampleMean (fun i : Fin (n + 1) ↦ X i ω')) - g θ))
      = ProbabilityTheory.kolmogorovDist
          ((bootstrapMeasure x).map
            (fun xStar ↦ r n * (g (sampleMean xStar) - g (sampleMean x))))
          (μ.map (fun ω' ↦ r n * (g (sampleMean (fun i : Fin (n + 1) ↦ X i ω')) - g θ))) := by
        rw [← kolmogorovDist_map_mul_pos (hr_pos n), hB1, hB_scale, hT_scale]
    _ ≤ ProbabilityTheory.kolmogorovDist
          ((bootstrapMeasure x).map
            (fun xStar ↦ r n * (g (sampleMean xStar) - g (sampleMean x)))) G_lim +
        ProbabilityTheory.kolmogorovDist G_lim
          (μ.map (fun ω' ↦ r n * (g (sampleMean (fun i : Fin (n + 1) ↦ X i ω')) - g θ))) :=
        ProbabilityTheory.kolmogorovDist_triangle _ G_lim _
    _ = ProbabilityTheory.kolmogorovDist
          ((bootstrapMeasure x).map
            (fun xStar ↦ r n * (g (sampleMean xStar) - g (sampleMean x)))) G_lim +
        ProbabilityTheory.kolmogorovDist
          (μ.map (fun ω' ↦ r n * (g (sampleMean (fun i : Fin (n + 1) ↦ X i ω')) - g θ)))
          G_lim := by
        rw [ProbabilityTheory.kolmogorovDist_comm G_lim]

/-- **End-to-End Pivotal Bootstrap CI Coverage for Smooth Functionals `g(X̄ₙ)`**
(Wasserman, Theorem 8.3): under i.i.d. sampling with finite third moment and positive variance
`σ² > 0`, for any measurable `g : ℝ → ℝ` strictly differentiable at `μ = 𝔼[X₀]` with `g'(μ) ≠ 0`,
the pivotal bootstrap interval for `g(μ)` achieves asymptotic coverage `1 - α`. -/
theorem pivotalBootstrapCI_smooth_sampleMean_asymptotic_coverage {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} {σ α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hX_meas : ∀ i, Measurable (X i))
    (hX3 : MemLp (X 0) 3 μ) (hσ : 0 < σ) (hvar : Var[X 0; μ] = σ ^ 2)
    (hindep : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    {g : ℝ → ℝ} (hg_meas : Measurable g) {g' : ℝ}
    (hg_deriv : HasStrictDerivAt g g' μ[X 0]) (hg' : g' ≠ 0) :
    Tendsto
      (fun n : ℕ ↦
        μ.real {ω | g μ[X 0] ∈ pivotalBootstrapInterval
          (g (sampleMean (fun i : Fin (n + 1) ↦ X i ω)))
          (((bootstrapMeasure (fun i : Fin (n + 1) ↦ X i ω)).map
            (fun xStar ↦ g (sampleMean xStar))).quantile (α / 2))
          (((bootstrapMeasure (fun i : Fin (n + 1) ↦ X i ω)).map
            (fun xStar ↦ g (sampleMean xStar))).quantile (1 - α / 2))})
      atTop (𝓝 (1 - α)) := by
  let θ : ℝ := μ[X 0]
  let T : ℕ → Ω → ℝ := fun n ω ↦ g (sampleMean (fun i : Fin (n + 1) ↦ X i ω))
  let B : ℕ → Ω → Measure ℝ := fun n ω ↦
    (bootstrapMeasure (fun i : Fin (n + 1) ↦ X i ω)).map (fun xStar ↦ g (sampleMean xStar))
  let G : Measure ℝ := gaussianReal 0 (NNReal.mk ((g' * σ) ^ 2) (sq_nonneg (g' * σ)))
  let r : ℕ → ℝ := fun n ↦ √((n + 1 : ℕ) : ℝ)
  have hr_pos (n : ℕ) : 0 < r n := Real.sqrt_pos.mpr (by positivity)
  have hsm_meas (n : ℕ) : Measurable (sampleMean : (Fin (n + 1) → ℝ) → ℝ) :=
    (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i).const_mul _
  have hXbar_meas (n : ℕ) :
      Measurable (fun ω ↦ sampleMean (fun i : Fin (n + 1) ↦ X i ω)) :=
    (hsm_meas n).comp (measurable_pi_iff.mpr fun i ↦ hX_meas i.val)
  have hT_meas (n : ℕ) : Measurable (T n) := hg_meas.comp (hXbar_meas n)
  have hB_meas (n : ℕ) : Measurable (B n) :=
    (measurable_map_bootstrapMeasure (hg_meas.comp (hsm_meas n))).comp
      (measurable_pi_iff.mpr fun i ↦ hX_meas i.val)
  have hB_prob (n : ℕ) (ω : Ω) : IsProbabilityMeasure (B n ω) :=
    (Measure.isProbabilityMeasure_map_iff
      (hg_meas.comp (hsm_meas n)).aemeasurable).mpr inferInstance
  have hv : NNReal.mk ((g' * σ) ^ 2) (sq_nonneg (g' * σ)) ≠ 0 :=
    nnreal_sq_ne_zero (mul_ne_zero hg' hσ.ne')
  have hG : Continuous (ProbabilityTheory.cdf G) :=
    continuous_iff_continuousAt.mpr fun x ↦
      (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 hv x).continuousAt
  have hconv := true_smooth_sampleMean_scaled_kolmogorov_tendsto_zero
    hX3 hσ hvar hindep hident hg_meas hg_deriv hg'
  have hboot :
      TendstoInMeasure μ
        (fun n ω ↦ ProbabilityTheory.kolmogorovDist
          ((B n ω).map (fun t ↦ t - T n ω)) (μ.map (fun ω' ↦ T n ω' - g θ)))
        atTop 0 :=
    AllOfStatistics.Ch05.tendstoInMeasure_of_tendsto_ae
      (fun n ↦ (measurable_kolmogorovDist_map_sub (hT_meas n) (hB_meas n)
        (hB_prob n) _).aestronglyMeasurable)
      (bootstrap_smooth_sampleMean_kolmogorov_tendsto_zero_ae
        hX3 hσ hvar hindep hident hg_meas hg_deriv hg')
  exact pivotalBootstrapCI_asymptotic_coverage_of_tendsto_kolmogorovDist
    hα hr_pos (fun n ↦ (hT_meas n).aemeasurable) hG hB_prob hconv hboot

/-- **Packaged `Ch06.HasAsymptoticCoverage` for the Nonparametric Pivotal Bootstrap Sample Mean
CI** (Wasserman, Theorem 8.3): for any location-parameter family `ν : ℝ → Measure ℝ` of
probability laws with mean `θ`, finite third moment, and positive variance, the pivotal
bootstrap confidence interval on `(Fin (n + 1) → ℝ, ν(θ)^{⊗(n+1)})` satisfies
`Ch06.HasAsymptoticCoverage` at level `1 - α`. -/
theorem hasAsymptoticCoverage_pivotalBootstrapCI_sampleMean
    {ν : ℝ → Measure ℝ} [∀ θ, IsProbabilityMeasure (ν θ)] {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hmean : ∀ θ : ℝ, ∫ y : ℝ, y ∂(ν θ) = θ)
    (hmem3 : ∀ θ : ℝ, MemLp (fun y : ℝ ↦ y) 3 (ν θ))
    (hvar_pos : ∀ θ : ℝ, 0 < Var[fun y : ℝ ↦ y; ν θ]) :
    AllOfStatistics.Ch06.HasAsymptoticCoverage
      (fun n θ ↦ Measure.pi (fun _ : Fin (n + 1) ↦ ν θ))
      (fun _ x ↦ pivotalBootstrapInterval (sampleMean x)
        (((bootstrapMeasure x).map sampleMean).quantile (α / 2))
        (((bootstrapMeasure x).map sampleMean).quantile (1 - α / 2)))
      α := by
  have hsm_meas (n : ℕ) : Measurable (sampleMean : (Fin (n + 1) → ℝ) → ℝ) :=
    (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i).const_mul _
  have hB_meas (n : ℕ) :
      Measurable (fun x : Fin (n + 1) → ℝ ↦ (bootstrapMeasure x).map sampleMean) :=
    measurable_map_bootstrapMeasure (hsm_meas n)
  have hB_prob (n : ℕ) (x : Fin (n + 1) → ℝ) :
      IsProbabilityMeasure ((bootstrapMeasure x).map sampleMean) :=
    (Measure.isProbabilityMeasure_map_iff (hsm_meas n).aemeasurable).mpr inferInstance
  have hcov_set_meas (n : ℕ) (θ : ℝ) :
      MeasurableSet {x : Fin (n + 1) → ℝ | θ ∈ pivotalBootstrapInterval (sampleMean x)
        (((bootstrapMeasure x).map sampleMean).quantile (α / 2))
        (((bootstrapMeasure x).map sampleMean).quantile (1 - α / 2))} := by
    have hq1 : Measurable fun x : Fin (n + 1) → ℝ ↦
        ((bootstrapMeasure x).map sampleMean).quantile (α / 2) := by
      let p₁ : Set.Ioo (0 : ℝ) 1 := ⟨α / 2, by linarith [hα.left], by linarith [hα.right]⟩
      change Measurable fun x ↦ ((bootstrapMeasure x).map sampleMean).quantile p₁.val
      exact (Measure.measurable_quantile_cdf_family _ (hB_meas n) (hB_prob n)).comp
        (measurable_id.prodMk (measurable_const (a := p₁)))
    have hq2 : Measurable fun x : Fin (n + 1) → ℝ ↦
        ((bootstrapMeasure x).map sampleMean).quantile (1 - α / 2) := by
      let p₂ : Set.Ioo (0 : ℝ) 1 := ⟨1 - α / 2, by linarith [hα.right], by linarith [hα.left]⟩
      change Measurable fun x ↦ ((bootstrapMeasure x).map sampleMean).quantile p₂.val
      exact (Measure.measurable_quantile_cdf_family _ (hB_meas n) (hB_prob n)).comp
        (measurable_id.prodMk (measurable_const (a := p₂)))
    have hm_lo : Measurable fun x : Fin (n + 1) → ℝ ↦
        2 * sampleMean x - ((bootstrapMeasure x).map sampleMean).quantile (1 - α / 2) :=
      (measurable_const.mul (hsm_meas n)).sub hq2
    have hm_hi : Measurable fun x : Fin (n + 1) → ℝ ↦
        2 * sampleMean x - ((bootstrapMeasure x).map sampleMean).quantile (α / 2) :=
      (measurable_const.mul (hsm_meas n)).sub hq1
    change MeasurableSet {x : Fin (n + 1) → ℝ |
      2 * sampleMean x - ((bootstrapMeasure x).map sampleMean).quantile (1 - α / 2) ≤ θ ∧
      θ ≤ 2 * sampleMean x - ((bootstrapMeasure x).map sampleMean).quantile (α / 2)}
    exact (measurableSet_le hm_lo measurable_const).inter
      (measurableSet_le measurable_const hm_hi)
  refine ⟨inferInstance, hcov_set_meas, fun θ ε hε ↦ ?_⟩
  let P_inf : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ ν θ)
  let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
  have hX_meas (i : ℕ) : Measurable (X i) := measurable_pi_apply i
  have hX_mp (i : ℕ) : MeasurePreserving (X i) P_inf (ν θ) :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν θ) i
  have hX_law (i : ℕ) : HasLaw (X i) (ν θ) P_inf := (hX_mp i).hasLaw
  have hX_indep : iIndepFun X P_inf := by
    have hid : (fun ω i ↦ X i ω) = id := rfl
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map hX_meas, hid, Measure.map_id]
    dsimp only [P_inf]
    congr 1
    funext i
    exact (hX_mp i).map_eq.symm
  have hX_ident (i : ℕ) : IdentDistrib (X i) (X 0) P_inf P_inf := by
    refine ⟨(hX_meas i).aemeasurable, (hX_meas 0).aemeasurable, ?_⟩
    exact (hX_mp i).map_eq.trans (hX_mp 0).map_eq.symm
  have hX3 : MemLp (X 0) 3 P_inf := (hmem3 θ).comp_measurePreserving (hX_mp 0)
  have hX_mean : P_inf[X 0] = θ := by
    have h1 : ∫ ω, X 0 ω ∂P_inf = ∫ y, y ∂(Measure.map (X 0) P_inf) :=
      (integral_map (hX_meas 0).aemeasurable aestronglyMeasurable_id).symm
    rw [h1, (hX_mp 0).map_eq]
    exact hmean θ
  let σ : ℝ := √Var[fun y : ℝ ↦ y; ν θ]
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (hvar_pos θ)
  have hvar : Var[X 0; P_inf] = σ ^ 2 := by
    rw [(hX_mp 0).variance_fun_comp (f := fun y : ℝ ↦ y) aemeasurable_id,
      Real.sq_sqrt (hvar_pos θ).le]
  have hcov_inf := pivotalBootstrapCI_sampleMean_asymptotic_coverage
    hα hX_meas hX3 hσ_pos hvar hX_indep hX_ident
  rw [hX_mean] at hcov_inf
  have heq_prob (n : ℕ) :
      (Measure.pi (fun _ : Fin (n + 1) ↦ ν θ)).real
          {x | θ ∈ pivotalBootstrapInterval (sampleMean x)
            (((bootstrapMeasure x).map sampleMean).quantile (α / 2))
            (((bootstrapMeasure x).map sampleMean).quantile (1 - α / 2))} =
        P_inf.real
          {ω | θ ∈ pivotalBootstrapInterval (sampleMean (fun i : Fin (n + 1) ↦ X i ω))
            (((bootstrapMeasure (fun i : Fin (n + 1) ↦ X i ω)).map sampleMean).quantile (α / 2))
            (((bootstrapMeasure (fun i : Fin (n + 1) ↦ X i ω)).map sampleMean).quantile
              (1 - α / 2))} := by
    let proj : (ℕ → ℝ) → (Fin (n + 1) → ℝ) := fun ω i ↦ X i.val ω
    have hproj_law : HasLaw proj (Measure.pi (fun _ : Fin (n + 1) ↦ ν θ)) P_inf :=
      (hX_indep.precomp Fin.val_injective).hasLaw_pi fun i ↦ hX_law i.val
    rw [measureReal_def, ← hproj_law.map_eq,
      Measure.map_apply_of_aemeasurable hproj_law.aemeasurable (hcov_set_meas n θ),
      ← measureReal_def]
    rfl
  simp_rw [heq_prob]
  exact ((tendsto_order.mp hcov_inf).left (1 - α - ε) (by linarith)).mono fun _ h ↦ h.le

end BootstrapConsistency

end AllOfStatistics.Ch08
