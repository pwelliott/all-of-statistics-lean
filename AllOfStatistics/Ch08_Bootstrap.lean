/-
Copyright (c) 2026 All of Statistics Formalization Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: All of Statistics Formalization Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Process.EmpiricalMeasure

/-!
# Chapter 8: The Bootstrap

Foundational infrastructure for the nonparametric bootstrap from Chapter 8 of Larry Wasserman's
*All of Statistics*.

Given a nonempty finite sample `x : κ → α`, one bootstrap resample `X* = (X₁*, …, Xₙ*)` consists
of `|κ|` independent draws from the empirical probability measure
`TauCeti.Probability.empiricalMeasureOfFintype x`, modeled as the product measure `Measure.pi`
on `κ → α`.

## Main definitions

* `AllOfStatistics.Ch08.bootstrapMeasure`: the bootstrap resampling measure
  `Measure.pi (fun _ : κ ↦ (TauCeti.Probability.empiricalMeasureOfFintype x : Measure α))`.
* `AllOfStatistics.Ch08.sampleMean`: the sample mean `|κ|⁻¹ * ∑ i, x i` of `x : κ → ℝ`.

## Main results

* `AllOfStatistics.Ch08.isProbabilityMeasure_bootstrapMeasure`: `bootstrapMeasure x` is a
  probability measure.
* `AllOfStatistics.Ch08.integral_sampleMean_bootstrapMeasure`: the bootstrap expectation of the
  sample mean equals the original sample mean (`𝔼_*[X̄*] = X̄`).
* `AllOfStatistics.Ch08.variance_coord_bootstrapMeasure`: the second centered moment (and
  variance) of a single bootstrap draw equals the empirical variance `|κ|⁻¹ ∑ i, (x i - X̄)²`.
* `AllOfStatistics.Ch08.variance_sampleMean_bootstrapMeasure`: the bootstrap variance of the
  sample mean equals `|κ|⁻¹` times the empirical variance.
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

end AllOfStatistics.Ch08
