/-
Copyright (c) 2026 All of Statistics Formalization Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: All of Statistics Formalization Contributors
-/
module

public import TauCeti.Statistics.Decision.Criteria
public import TauCeti.Statistics.Estimation.JamesStein
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Isotropic
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Chapter 12: Statistical Decision Theory

Formalization of foundational results in statistical decision theory from Chapter 12 of
Larry Wasserman's *All of Statistics*:
- Constant-risk Bayes rules are minimax (Wasserman, Theorem 12.11)
- Unique Bayes rules are admissible (Wasserman, Theorem 12.19)
- James–Stein dominance and inadmissibility of the Gaussian MLE in dimension `p ≥ 3`
  (Wasserman, Section 12.7, Stein's Paradox)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace AllOfStatistics.Ch12

section MinimaxAndAdmissibility

variable {D Θ : Type*} [MeasurableSpace Θ] {R : D → Θ → ℝ} {π : Measure Θ} {δ : D}

/-- **Constant-Risk Bayes Rule is Minimax** (Wasserman, Theorem 12.11):
If `δ` is a Bayes rule under a probability prior `π`, every bounded-risk rule has `π`-integrable
risk, and `δ` has constant risk `R δ θ = c` across all parameters `θ`, then `δ` is minimax. -/
theorem isMinimaxRule_of_isBayesRule_const_risk [IsProbabilityMeasure π]
    (hδ : TauCeti.IsBayesRule R π δ)
    (hint : ∀ δ', BddAbove (range (R δ')) → Integrable (R δ') π)
    (hconst : ∃ c : ℝ, ∀ θ, R δ θ = c) :
    TauCeti.IsMinimaxRule R δ := by
  obtain ⟨c, hc⟩ := hconst
  have hint_eq : ∫ t, R δ t ∂π = c := by
    simp [hc]
  have hle : ∀ θ, R δ θ ≤ ∫ t, R δ t ∂π := fun θ ↦ by
    rw [hc θ, hint_eq]
  exact (TauCeti.IsMinimaxRule.of_isBayesRule_of_risk_le hδ hint hle).1

/-- **Unique Bayes Rule is Admissible** (Wasserman, Theorem 12.19):
If `δ` is a Bayes rule under `π` whose risk function uniquely characterizes Bayes rules for `π`,
and every rule dominating `δ` has `π`-integrable risk, then `δ` is admissible. -/
theorem isAdmissible_of_unique_bayes (hδ : TauCeti.IsBayesRule R π δ)
    (hint : ∀ δ', R δ' ≤ R δ → Integrable (R δ') π)
    (huniq : ∀ δ', TauCeti.IsBayesRule R π δ' → R δ' = R δ) :
    TauCeti.IsAdmissibleRisk R δ :=
  hδ.isAdmissibleRisk_of_unique hint huniq

end MinimaxAndAdmissibility

section JamesStein

/-- The **James–Stein shrinkage estimator** on `ℝ^p`:
`δ_JS(x) = (1 - (p - 2) / ‖x‖²) x`. -/
noncomputable def jamesSteinEstimator (p : ℕ) (x : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin p) :=
  (1 - ((p : ℝ) - 2) / ‖x‖ ^ 2) • x

/-- The James–Stein estimator is measurable. -/
theorem measurable_jamesSteinEstimator (p : ℕ) : Measurable (jamesSteinEstimator p) := by
  unfold jamesSteinEstimator
  fun_prop

/-- Squared-error risk of an estimator `δ` under the `p`-dimensional isotropic Gaussian location
model `X ~ N(θ, I_p)` on `EuclideanSpace ℝ (Fin p)`. -/
noncomputable def gaussianSqErrorRisk (p : ℕ)
    (δ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (θ : EuclideanSpace ℝ (Fin p)) : ℝ :=
  ∫ x, ‖δ x - θ‖ ^ 2 ∂multivariateGaussian θ 1

/-- For any measurable estimator `δ`, `gaussianSqErrorRisk p δ θ` coincides with `TauCeti.risk`
for squared Euclidean norm loss applied to the deterministic rule `Kernel.deterministic δ`. -/
theorem gaussianSqErrorRisk_eq_tauceti_risk (p : ℕ)
    {δ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hδ : Measurable δ) (θ : EuclideanSpace ℝ (Fin p)) :
    gaussianSqErrorRisk p δ θ =
      TauCeti.risk (fun t ↦ multivariateGaussian t 1) (fun t a ↦ ‖a - t‖ ^ 2)
        (Kernel.deterministic δ hδ) θ := by
  rw [gaussianSqErrorRisk, TauCeti.risk_def, Measure.deterministic_comp_eq_map]
  symm
  exact integral_map hδ.aemeasurable (by fun_prop)

/-- The MLE `δ(x) = x` under `X ~ N(θ, I_p)` has constant squared-error risk `p`. -/
theorem gaussianSqErrorRisk_id (p : ℕ) (θ : EuclideanSpace ℝ (Fin p)) :
    gaussianSqErrorRisk p id θ = p := by
  simp only [gaussianSqErrorRisk, id_eq]
  rw [TauCeti.Probability.integral_norm_sub_sq_multivariateGaussian Matrix.PosSemidef.one θ,
    Matrix.trace_one, Fintype.card_fin]

/-- **James–Stein Dominance** (Wasserman, Section 12.7, Stein's Paradox):
For `p ≥ 3` and `X ~ N(θ, I_p)`, the James–Stein estimator `δ_JS` satisfies the exact risk
reduction identity
`R(δ_JS, θ) = p - (p - 2)² E_θ[‖X‖⁻²] = R(id, θ) - (p - 2)² E_θ[‖X‖⁻²]`
and strictly dominates the MLE `id` at every parameter `θ`. -/
theorem james_stein_dominates_mle {p : ℕ} (hp : 3 ≤ p) (θ : EuclideanSpace ℝ (Fin p)) :
    gaussianSqErrorRisk p (jamesSteinEstimator p) θ =
        p - ((p : ℝ) - 2) ^ 2 * ∫ x, (‖x‖ ^ 2)⁻¹ ∂multivariateGaussian θ 1 ∧
      gaussianSqErrorRisk p (jamesSteinEstimator p) θ < gaussianSqErrorRisk p id θ := by
  obtain ⟨heq, hlt⟩ := TauCeti.james_stein_risk_eq_and_lt hp θ
  refine ⟨?_, ?_⟩
  · simpa only [gaussianSqErrorRisk, jamesSteinEstimator] using heq
  · simpa only [gaussianSqErrorRisk, jamesSteinEstimator, gaussianSqErrorRisk_id p θ] using
      lt_of_lt_of_eq hlt (gaussianSqErrorRisk_id p θ).symm

/-- Measurable estimators on `ℝ^p` with finite squared-error risk at every `θ` under
`X ~ N(θ, I_p)`, excluding non-`L²` functions whose Bochner integral evaluates to `0`. -/
abbrev GaussianL2Estimator (p : ℕ) :=
  { δ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) //
    Measurable δ ∧
      ∀ θ : EuclideanSpace ℝ (Fin p),
        Integrable (fun x ↦ ‖δ x - θ‖ ^ 2) (multivariateGaussian θ 1) }

/-- The identity MLE `x ↦ x` has finite squared-error risk under `N(θ, I_p)`. -/
theorem integrable_sq_id (p : ℕ) (θ : EuclideanSpace ℝ (Fin p)) :
    Integrable (fun x ↦ ‖id x - θ‖ ^ 2) (multivariateGaussian θ 1) :=
  ((IsGaussian.memLp_two_id (μ := multivariateGaussian θ 1)).sub
    (memLp_const θ)).integrable_norm_pow (by norm_num)

/-- For `p ≥ 3`, the James–Stein estimator has finite squared-error risk under `N(θ, I_p)`. -/
theorem integrable_sq_jamesSteinEstimator {p : ℕ} (hp : 3 ≤ p)
    (θ : EuclideanSpace ℝ (Fin p)) :
    Integrable (fun x ↦ ‖jamesSteinEstimator p x - θ‖ ^ 2) (multivariateGaussian θ 1) := by
  set μ := multivariateGaussian θ (1 : Matrix (Fin p) (Fin p) ℝ)
  have h_id : Integrable (fun x ↦ ‖x - θ‖ ^ 2) μ := integrable_sq_id p θ
  have h_inv : Integrable (fun x : EuclideanSpace ℝ (Fin p) ↦ (‖x‖ ^ 2)⁻¹) μ := by
    simpa using TauCeti.Probability.integrable_inv_norm_sq_multivariateGaussian
      (by simpa using hp) 1 θ
  have h_dom : Integrable
      (fun x : EuclideanSpace ℝ (Fin p) ↦
        2 * ‖x - θ‖ ^ 2 + 2 * ((p : ℝ) - 2) ^ 2 * (‖x‖ ^ 2)⁻¹) μ :=
    (h_id.const_mul 2).add (h_inv.const_mul (2 * ((p : ℝ) - 2) ^ 2))
  refine h_dom.mono'
    ((((measurable_jamesSteinEstimator p).sub
      measurable_const).norm.pow_const 2).aestronglyMeasurable)
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  rcases eq_or_ne x 0 with rfl | hx
  · have hp_nonneg :
        0 ≤ 2 * ((p : ℝ) - 2) ^ 2 * (‖(0 : EuclideanSpace ℝ (Fin p))‖ ^ 2)⁻¹ := by
      positivity
    have hjs0 : jamesSteinEstimator p 0 = 0 := by simp [jamesSteinEstimator]
    rw [hjs0]
    linarith [sq_nonneg ‖(0 : EuclideanSpace ℝ (Fin p)) - θ‖]
  · set c : ℝ := (p : ℝ) - 2
    have h_eq : jamesSteinEstimator p x - θ = (x - θ) - (c / ‖x‖ ^ 2) • x := by
      simp only [jamesSteinEstimator, c, sub_smul, one_smul]
      abel
    have h_tri : ‖jamesSteinEstimator p x - θ‖ ≤ ‖x - θ‖ + ‖(c / ‖x‖ ^ 2) • x‖ := by
      rw [h_eq]
      exact norm_sub_le _ _
    have h_sq_shrink : ‖(c / ‖x‖ ^ 2) • x‖ ^ 2 = c ^ 2 * (‖x‖ ^ 2)⁻¹ := by
      have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow]
      field_simp [hnx]
    have h_sq_tri : ‖jamesSteinEstimator p x - θ‖ ^ 2 ≤
        2 * ‖x - θ‖ ^ 2 + 2 * ‖(c / ‖x‖ ^ 2) • x‖ ^ 2 := by
      nlinarith [sq_nonneg (‖x - θ‖ - ‖(c / ‖x‖ ^ 2) • x‖), norm_nonneg (x - θ),
        norm_nonneg ((c / ‖x‖ ^ 2) • x), norm_nonneg (jamesSteinEstimator p x - θ)]
    simpa only [c, h_sq_shrink, mul_assoc] using h_sq_tri

/-- **Inadmissibility of the Gaussian MLE** (Wasserman, Section 12.7, Stein's Paradox):
For `p ≥ 3`, the sample mean / MLE `id` is inadmissible among measurable `L²` estimators under
squared-error loss in the `p`-dimensional isotropic Gaussian location model `X ~ N(θ, I_p)`. -/
theorem mle_not_isAdmissibleRisk_of_three_le {p : ℕ} (hp : 3 ≤ p) :
    ¬ TauCeti.IsAdmissibleRisk
        (fun (δ : GaussianL2Estimator p) θ ↦ gaussianSqErrorRisk p δ.val θ)
        ⟨id, measurable_id, integrable_sq_id p⟩ := by
  rw [TauCeti.isAdmissibleRisk_iff, not_not]
  let δ_js : GaussianL2Estimator p :=
    ⟨jamesSteinEstimator p, measurable_jamesSteinEstimator p,
      integrable_sq_jamesSteinEstimator hp⟩
  have hlt (θ : EuclideanSpace ℝ (Fin p)) :
      gaussianSqErrorRisk p δ_js.val θ < gaussianSqErrorRisk p id θ :=
    (james_stein_dominates_mle hp θ).2
  exact ⟨δ_js, fun θ ↦ (hlt θ).le, 0, hlt 0⟩

end JamesStein

end AllOfStatistics.Ch12
