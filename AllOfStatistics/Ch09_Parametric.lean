/-
Copyright (c) 2026 All of Statistics Formalization Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: All of Statistics Formalization Contributors
-/
module

public import AllOfStatistics.Ch06_Models
public import TauCeti.Statistics.Estimation.Information
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Chapter 9: Parametric Inference

Core definitions and theorems for parametric inference from Chapter 9 of Larry Wasserman's
*All of Statistics*:

* `AllOfStatistics.Ch09.RegularDensityModel`: local regularity conditions for a one-parameter
  density family in a neighborhood `𝓝 θ` of `θ`.
* `AllOfStatistics.Ch09.cramer_rao_unbiased`: Cramér–Rao lower bound `(I(θ))⁻¹ ≤ Var(W)`
  for locally unbiased estimators (classical Fisher information bound; §9.7–9.8 / Thm. 9.23).
* `AllOfStatistics.Ch09.IsMLE` and `AllOfStatistics.Ch09.isMLE_comp_of_equiv`: maximum
  likelihood estimators and equivariance/invariance of the MLE under bijective
  reparameterization (Wasserman, Theorem 9.14).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace AllOfStatistics.Ch09

section CramerRao

/-- Local regularity conditions on a one-parameter family of laws `P : ℝ → Measure X` with
densities `f t` with respect to a reference measure `μ` in a neighborhood `𝓝 θ` of `θ`,
extending `TauCeti.sq_deriv_le_variance_mul_fisherInformation` to restricted-domain models. -/
structure RegularDensityModel {X : Type*} [MeasurableSpace X]
    (P : ℝ → Measure X) (μ : Measure X) (f : ℝ → X → ℝ) (θ : ℝ) : Prop where
  /-- `P t` is a probability measure for `t` in a neighborhood of `θ`. -/
  prob : ∀ᶠ t in 𝓝 θ, IsProbabilityMeasure (P t)
  /-- `P t` has real density `f t` with respect to `μ` in a neighborhood of `θ`. -/
  hasDensity : ∀ᶠ t in 𝓝 θ, TauCeti.HasDensity (P t) μ (f t)
  /-- `t ↦ f t x` is differentiable at `θ` for `μ`-almost every `x`. -/
  ae_differentiableAt : ∀ᵐ x ∂μ, DifferentiableAt ℝ (fun t ↦ f t x) θ
  /-- Differentiation under the integral sign holds for `∫ f t dμ` at `θ`. -/
  hasDerivAt_integral :
    HasDerivAt (fun t ↦ ∫ x, f t x ∂μ) (∫ x, deriv (fun t ↦ f t x) θ ∂μ) θ
  /-- The Fisher information at `θ` is strictly positive. -/
  fisherInformation_pos : 0 < TauCeti.fisherInformation P f θ

/-- **Cramér–Rao Lower Bound (General Differentiable Expectation)** (§9.7–9.8 optimality bound):
Under a `RegularDensityModel`, for any square-integrable statistic `W` whose expectation
`t ↦ ∫ W dP t` has derivative `d` at `θ` and satisfies differentiation under the integral sign,
`d ^ 2 / I(θ) ≤ Var[W; P θ]`. -/
theorem cramer_rao_of_hasDerivAt {X : Type*} [MeasurableSpace X]
    {P : ℝ → Measure X} {μ : Measure X} {f : ℝ → X → ℝ} {θ d : ℝ}
    (hreg : RegularDensityModel P μ f θ) {W : X → ℝ} (hW : MemLp W 2 (P θ))
    (hderiv : HasDerivAt (fun t ↦ ∫ x, W x ∂P t) d θ)
    (hW' : HasDerivAt (fun t ↦ ∫ x, W x * f t x ∂μ)
      (∫ x, W x * deriv (fun t ↦ f t x) θ ∂μ) θ) :
    d ^ 2 / TauCeti.fisherInformation P f θ ≤ Var[W; P θ] := by
  classical
  let s : Set ℝ := {t | IsProbabilityMeasure (P t) ∧ TauCeti.HasDensity (P t) μ (f t)}
  have hs_nhds : ∀ᶠ t in 𝓝 θ, t ∈ s := hreg.prob.and hreg.hasDensity
  have hθ_mem : θ ∈ s := hs_nhds.self_of_nhds
  let P' : ℝ → Measure X := fun t ↦ if t ∈ s then P t else P θ
  let f' : ℝ → X → ℝ := fun t x ↦ if t ∈ s then f t x else f θ x
  have : ∀ t, IsProbabilityMeasure (P' t) := fun t ↦ by
    by_cases ht : t ∈ s
    · simpa [P', ht] using ht.1
    · simpa [P', ht] using hθ_mem.1
  have hdens' : ∀ t, TauCeti.HasDensity (P' t) μ (f' t) := fun t ↦ by
    by_cases ht : t ∈ s
    · simpa [P', f', ht] using ht.2
    · simpa [P', f', ht] using hθ_mem.2
  have hP_theta : P' θ = P θ := by simp [P']
  have hf_ev : ∀ x, (fun t ↦ f' t x) =ᶠ[𝓝 θ] (fun t ↦ f t x) := by
    intro x
    filter_upwards [hs_nhds] with t ht
    simp [f', ht]
  have hP_ev : P' =ᶠ[𝓝 θ] P := by
    filter_upwards [hs_nhds] with t ht
    simp [P', ht]
  have hae_diff' : ∀ᵐ x ∂μ, DifferentiableAt ℝ (fun t ↦ f' t x) θ := by
    filter_upwards [hreg.ae_differentiableAt] with x hx
    exact hx.congr_of_eventuallyEq (hf_ev x)
  have hderiv_f_eq : ∀ x, deriv (fun t ↦ f' t x) θ = deriv (fun t ↦ f t x) θ :=
    fun x ↦ (hf_ev x).deriv_eq
  have h1' : HasDerivAt (fun t ↦ ∫ x, f' t x ∂μ)
      (∫ x, deriv (fun t ↦ f' t x) θ ∂μ) θ := by
    have hcongr_int : (fun t ↦ ∫ x, f' t x ∂μ) =ᶠ[𝓝 θ] (fun t ↦ ∫ x, f t x ∂μ) := by
      filter_upwards [hs_nhds] with t ht
      simp [f', ht]
    simpa only [hderiv_f_eq] using hreg.hasDerivAt_integral.congr_of_eventuallyEq hcongr_int
  have hW'_eq : HasDerivAt (fun t ↦ ∫ x, W x * f' t x ∂μ)
      (∫ x, W x * deriv (fun t ↦ f' t x) θ ∂μ) θ := by
    have hcongr_int :
        (fun t ↦ ∫ x, W x * f' t x ∂μ) =ᶠ[𝓝 θ] (fun t ↦ ∫ x, W x * f t x ∂μ) := by
      filter_upwards [hs_nhds] with t ht
      simp [f', ht]
    simpa only [hderiv_f_eq] using hW'.congr_of_eventuallyEq hcongr_int
  have hscore_eq : ∀ x, TauCeti.likelihoodScore f' θ x = TauCeti.likelihoodScore f θ x := by
    intro x
    simp only [TauCeti.likelihoodScore_def]
    exact ((hf_ev x).fun_comp Real.log).deriv_eq
  have hI_eq : TauCeti.fisherInformation P' f' θ = TauCeti.fisherInformation P f θ := by
    simp only [TauCeti.fisherInformation_def, hP_theta, hscore_eq]
  have hI_pos' : 0 < TauCeti.fisherInformation P' f' θ :=
    hI_eq ▸ hreg.fisherInformation_pos
  have hW'2 : MemLp W 2 (P' θ) := hP_theta ▸ hW
  have hderiv' : HasDerivAt (fun t ↦ ∫ x, W x ∂P' t) d θ := by
    refine hderiv.congr_of_eventuallyEq ?_
    filter_upwards [hP_ev] with t ht
    rw [ht]
  have hsq := TauCeti.sq_deriv_le_variance_mul_fisherInformation
    hdens' hW'2 hae_diff' h1' hW'_eq hI_pos'
  rw [hderiv'.deriv, hI_eq, hP_theta] at hsq
  exact (div_le_iff₀ hreg.fisherInformation_pos).2 hsq

/-- **Cramér–Rao Lower Bound for Locally Unbiased Estimators** (§9.7–9.8 optimality bound):
Under a `RegularDensityModel`, any square-integrable estimator `W` that is locally unbiased
(`𝔼_t[W] = t` for `t` in a neighborhood of `θ`) and satisfies differentiation under the integral
sign has variance at least `(I(θ))⁻¹`. -/
theorem cramer_rao_unbiased {X : Type*} [MeasurableSpace X]
    {P : ℝ → Measure X} {μ : Measure X} {f : ℝ → X → ℝ} {θ : ℝ}
    (hreg : RegularDensityModel P μ f θ) {W : X → ℝ} (hW : MemLp W 2 (P θ))
    (hunbiased : ∀ᶠ t in 𝓝 θ, ∫ x, W x ∂P t = t)
    (hW' : HasDerivAt (fun t ↦ ∫ x, W x * f t x ∂μ)
      (∫ x, W x * deriv (fun t ↦ f t x) θ ∂μ) θ) :
    (TauCeti.fisherInformation P f θ)⁻¹ ≤ Var[W; P θ] := by
  have hderiv : HasDerivAt (fun t ↦ ∫ x, W x ∂P t) 1 θ :=
    (hasDerivAt_id θ).congr_of_eventuallyEq hunbiased
  simpa only [one_pow, one_div] using cramer_rao_of_hasDerivAt hreg hW hderiv hW'

/-- **Cramér–Rao Lower Bound for MSE**:
Under a `RegularDensityModel`, any square-integrable estimator `W` that is locally unbiased in a
neighborhood of `θ` and satisfies differentiation under the integral sign has MSE at least
`(I(θ))⁻¹`. -/
theorem cramer_rao_mse_unbiased {X : Type*} [MeasurableSpace X]
    {P : ℝ → Measure X} {μ : Measure X} {f : ℝ → X → ℝ} {θ : ℝ}
    (hreg : RegularDensityModel P μ f θ) {W : X → ℝ} (hW : MemLp W 2 (P θ))
    (hunbiased : ∀ᶠ t in 𝓝 θ, ∫ x, W x ∂P t = t)
    (hW' : HasDerivAt (fun t ↦ ∫ x, W x * f t x ∂μ)
      (∫ x, W x * deriv (fun t ↦ f t x) θ ∂μ) θ) :
    (TauCeti.fisherInformation P f θ)⁻¹ ≤ Ch06.mse (P θ) W θ := by
  have := hreg.prob.self_of_nhds
  have hcr := cramer_rao_unbiased hreg hW hunbiased hW'
  have hbias : Ch06.bias (P θ) W θ = 0 := by
    rw [Ch06.bias, hunbiased.self_of_nhds, sub_self]
  rwa [Ch06.mse_eq_bias_sq_add_variance hW θ, hbias, sq, mul_zero, zero_add]

end CramerRao

section MLE

/-- `θ_hat` is a **maximum likelihood estimator (MLE)** for the likelihood `f : Θ → X → ℝ`
if `θ_hat x` maximizes `θ ↦ f θ x` for every observation `x`. -/
def IsMLE {Θ X : Type*} (f : Θ → X → ℝ) (θ_hat : X → Θ) : Prop :=
  ∀ x θ, f θ x ≤ f (θ_hat x) x

/-- **Equivariance (Invariance) of the MLE** (Wasserman, Theorem 9.14):
If `θ_hat` is an MLE for `f` and `g : Θ ≃ Ψ` is a bijective reparameterization, then
`fun x ↦ g (θ_hat x)` is an MLE for the reparameterized likelihood
`fun ψ x ↦ f (g.symm ψ) x`. -/
theorem isMLE_comp_of_equiv {Θ Ψ X : Type*} {f : Θ → X → ℝ} {θ_hat : X → Θ}
    (h : IsMLE f θ_hat) (g : Θ ≃ Ψ) :
    IsMLE (fun ψ x ↦ f (g.symm ψ) x) (fun x ↦ g (θ_hat x)) := by
  intro x ψ
  simpa only [Equiv.symm_apply_apply] using h x (g.symm ψ)

end MLE

end AllOfStatistics.Ch09
