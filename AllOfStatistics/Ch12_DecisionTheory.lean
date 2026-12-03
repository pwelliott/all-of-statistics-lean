/-
Copyright (c) 2026 All of Statistics Formalization Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: All of Statistics Formalization Contributors
-/
module

public import TauCeti.Statistics.Decision.CompleteClass
public import TauCeti.Statistics.Decision.Criteria
public import TauCeti.Statistics.Estimation.JamesStein
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Isotropic
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Chapter 12: Statistical Decision Theory

Formalization of foundational results in statistical decision theory from Chapter 12 of
Larry Wasserman's *All of Statistics*:
- Maximum risk and Bayes risk (Wasserman, Definitions 12.1, 12.4, 12.6 & Theorem 12.7)
- Bayes rules with bounded risk are minimax and least favorable (Wasserman, Theorem 12.10)
- Constant-risk Bayes rules are minimax (Wasserman, Theorem 12.11)
- Unique Bayes rules and full-support continuous Bayes rules are admissible
  (Wasserman, Theorem 12.19)
- Admissible constant-risk rules are minimax (Wasserman, Theorem 12.21)
- Minimax rules are not strongly inadmissible (Wasserman, Theorem 12.23)
- Blyth's method and the complete class theorem for finite parameter spaces
- James–Stein dominance and inadmissibility of the Gaussian MLE in dimension `p ≥ 3`
  (Wasserman, Section 12.7, Stein's Paradox)
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace AllOfStatistics.Ch12

section MinimaxAndAdmissibility

/-- **Maximum Risk** (Wasserman, Definition 12.1 & 12.4):
The worst-case risk `R_max(δ) = sup_θ R(θ, δ)` of a decision rule `δ`. -/
noncomputable def maxRisk {D Θ : Type*} (R : D → Θ → ℝ) (δ : D) : ℝ :=
  ⨆ θ, R δ θ

/-- **Bayes Risk** (Wasserman, Definition 12.1 & 12.4):
The prior-averaged risk `r(π, δ) = ∫ R(θ, δ) dπ(θ)` of a decision rule `δ` under prior `π`. -/
noncomputable def bayesRisk {D Θ : Type*} [MeasurableSpace Θ]
    (R : D → Θ → ℝ) (π : Measure Θ) (δ : D) : ℝ :=
  ∫ θ, R δ θ ∂π

/-- **Bayes Rule Equivalence and Posterior Risk Minimizer** (Wasserman, Definition 12.6 &
Theorem 12.7): for bounded nonnegative measurable loss, minimizing prior average risk over
Markov decision rules is equivalent to attaining Mathlib's Bayes estimator criterion, which
minimizes conditional posterior expected loss given the data. -/
theorem isBayesRule_risk_iff_isBayesEstimator {Θ X A : Type*}
    [MeasurableSpace Θ] [MeasurableSpace X] [MeasurableSpace A]
    {L : Θ → A → ℝ} {π : Measure Θ} (P : Kernel Θ X) [IsMarkovKernel P]
    [IsFiniteMeasure π] (δ : {κ : Kernel X A // IsMarkovKernel κ})
    (hm : Measurable (Function.uncurry L)) (h₀ : ∀ θ a, 0 ≤ L θ a)
    {C : ℝ} (hC : ∀ θ a, L θ a ≤ C) :
    TauCeti.IsBayesRule
        (fun κ : {κ : Kernel X A // IsMarkovKernel κ} ↦ TauCeti.risk P L κ.val) π δ ↔
      IsBayesEstimator (fun θ a ↦ ENNReal.ofReal (L θ a)) P δ.val π :=
  TauCeti.isBayesRule_risk_iff_isBayesEstimator P δ hm h₀ hC

variable {D Θ : Type*} [MeasurableSpace Θ] {R : D → Θ → ℝ} {π : Measure Θ} {δ : D}

/-- **Minimax Theorem via Bayes Rule Bounded by Average Risk** (Wasserman, Theorem 12.10):
If `δ` is a Bayes rule under a probability prior `π`, every bounded-risk rule has `π`-integrable
risk, and `R(δ, θ) ≤ r(π, δ)` for every `θ`, then `δ` is minimax and `π` is least favorable. -/
theorem isMinimaxRule_of_isBayesRule_of_risk_le [IsProbabilityMeasure π]
    (hδ : TauCeti.IsBayesRule R π δ)
    (hint : ∀ δ', BddAbove (range (R δ')) → Integrable (R δ') π)
    (hle : ∀ θ, R δ θ ≤ bayesRisk R π δ) :
    TauCeti.IsMinimaxRule R δ ∧ ∀ (π' : Measure Θ) [IsProbabilityMeasure π'],
      Integrable (R δ) π' → ∀ δ', TauCeti.IsBayesRule R π' δ' →
        bayesRisk R π' δ' ≤ bayesRisk R π δ :=
  TauCeti.IsMinimaxRule.of_isBayesRule_of_risk_le hδ hint hle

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

/-- **Bayes Rules with Continuous Risk under Full-Support Priors are Admissible**
(Wasserman, Theorem 12.19): if `π` gives positive mass to every nonempty open set, `δ` is a Bayes
rule for `π` with continuous risk, and every dominating rule has integrable continuous risk, then
`δ` is admissible. -/
theorem isAdmissible_of_isBayesRule_continuous [TopologicalSpace Θ] [π.IsOpenPosMeasure]
    (hδ : TauCeti.IsBayesRule R π δ) (hc : Continuous (R δ))
    (hdom : ∀ δ', R δ' ≤ R δ → Integrable (R δ') π ∧ Continuous (R δ')) :
    TauCeti.IsAdmissibleRisk R δ :=
  hδ.isAdmissibleRisk_of_continuous hc hdom

/-- **Admissible Constant-Risk Rule is Minimax** (Wasserman, Theorem 12.21):
If `Θ` is nonempty and `δ` is admissible with constant risk `R(θ, δ) = c`, then `δ` is minimax. -/
theorem isMinimaxRule_of_isAdmissible_const_risk {D Θ : Type*} [Nonempty Θ] {R : D → Θ → ℝ}
    {δ : D} (hconst : ∃ c : ℝ, ∀ θ, R δ θ = c) (hadm : TauCeti.IsAdmissibleRisk R δ) :
    TauCeti.IsMinimaxRule R δ := by
  obtain ⟨c, hc⟩ := hconst
  refine ⟨⟨c, forall_mem_range.mpr fun θ ↦ (hc θ).le⟩, fun δ' hb ↦ ?_⟩
  have hsup : ⨆ θ, R δ θ = c := by
    have : R δ = fun _ ↦ c := funext hc
    rw [this, ciSup_const]
  rw [hsup]
  by_contra! hlt
  have hle : R δ' ≤ R δ := fun θ ↦ by
    rw [hc θ]
    exact ((le_ciSup hb θ).trans_lt hlt).le
  obtain ⟨θ₀⟩ := ‹Nonempty Θ›
  have hlt0 : R δ' θ₀ < R δ θ₀ := by
    rw [hc θ₀]
    exact (le_ciSup hb θ₀).trans_lt hlt
  exact (TauCeti.isAdmissibleRisk_iff.mp hadm) ⟨δ', hle, θ₀, hlt0⟩

/-- **Strong Inadmissibility** (Wasserman, Section 12.6):
A rule `δ` is strongly inadmissible if there exists another rule `δ'` and `ε > 0` such that
`R(θ, δ') < R(θ, δ) - ε` uniformly over all `θ`. -/
def IsStronglyInadmissible {D Θ : Type*} (R : D → Θ → ℝ) (δ : D) : Prop :=
  ∃ δ' : D, ∃ ε : ℝ, 0 < ε ∧ ∀ θ, R δ' θ < R δ θ - ε

/-- **Minimax Rules are Not Strongly Inadmissible** (Wasserman, Theorem 12.23):
If `Θ` is nonempty and `δ` is minimax, then `δ` cannot be strongly inadmissible. -/
theorem not_isStronglyInadmissible_of_isMinimaxRule {D Θ : Type*} [Nonempty Θ] {R : D → Θ → ℝ}
    {δ : D} (hmin : TauCeti.IsMinimaxRule R δ) :
    ¬ IsStronglyInadmissible R δ := by
  rintro ⟨δ', ε, hε, hlt⟩
  have hle_sup : ∀ θ, R δ' θ ≤ (⨆ t, R δ t) - ε := fun θ ↦ by
    have h1 : R δ' θ ≤ R δ θ - ε := (hlt θ).le
    have h2 : R δ θ ≤ ⨆ t, R δ t := le_ciSup hmin.bddAbove θ
    linarith
  have hb' : BddAbove (range (R δ')) := ⟨(⨆ t, R δ t) - ε, forall_mem_range.mpr hle_sup⟩
  have hsup' : ⨆ θ, R δ' θ ≤ (⨆ t, R δ t) - ε := ciSup_le hle_sup
  have hmin_le : ⨆ t, R δ t ≤ ⨆ θ, R δ' θ := hmin.iSup_le δ' hb'
  linarith

/-- **Blyth's Method for Admissibility** (Wasserman, Section 12.6 / Tau Ceti bridge):
On a pseudometric parameter space, a rule whose excess Bayes risk under a sequence of priors
charging every metric ball uniformly tends to `0` is admissible. -/
theorem isAdmissible_of_blyth {D Θ : Type*} [PseudoMetricSpace Θ] [MeasurableSpace Θ]
    (R : D → Θ → ℝ) (hR : ∀ δ', Continuous (R δ'))
    (πₙ : ℕ → Measure Θ) (δₙ : ℕ → D) (hbayes : ∀ n, TauCeti.IsBayesRule R (πₙ n) (δₙ n))
    (hint : ∀ n δ', Integrable (R δ') (πₙ n))
    (hmass : ∀ θ, ∀ r > 0, ∃ c > (0 : ℝ≥0∞), ∀ᶠ n in atTop, c ≤ πₙ n (Metric.ball θ r))
    (δ₀ : D) (hlim : Tendsto (fun n ↦ bayesRisk R (πₙ n) δ₀ - bayesRisk R (πₙ n) (δₙ n))
      atTop (𝓝 0)) :
    TauCeti.IsAdmissibleRisk R δ₀ :=
  TauCeti.isAdmissibleRisk_of_blyth R hR πₙ δₙ hbayes hint hmass δ₀ hlim

/-- **Complete Class Theorem for Finite Parameter Sets** (Wasserman, Section 12.6 / Tau Ceti):
Every risk vector in a closed, convex, bounded-below risk set on a nonempty finite parameter space
is dominated by an admissible Bayes risk vector. -/
theorem complete_class_finite {Θ : Type*} [Fintype Θ] [Nonempty Θ] {C : Set (Θ → ℝ)}
    (hc : Convex ℝ C) (hclosed : IsClosed C) (hb : BddBelow C) {x : Θ → ℝ} (hx : x ∈ C) :
    ∃ y ∈ C, y ≤ x ∧ (¬ ∃ z ∈ C, z ≤ y ∧ ∃ i, z i < y i) ∧
      ∃ w : Θ → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
        ∀ z ∈ C, ∑ i, w i * y i ≤ ∑ i, w i * z i :=
  TauCeti.exists_admissible_bayes_risk_le_of_closed_convex hc hclosed hb hx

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
