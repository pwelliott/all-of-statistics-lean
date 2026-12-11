/-
Copyright (c) 2026 All of Statistics Formalization Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: All of Statistics Formalization Contributors
-/
module

public import AllOfStatistics.Ch06_Models
public import AllOfStatistics.Ch11_Bayes
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Probability.Decision.BayesEstimator
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Gaussian.MeanVariance
public import TauCeti.Statistics.Bayes.NormalPosterior
public import TauCeti.Statistics.Decision.CompleteClass
public import TauCeti.Statistics.Decision.Criteria
public import TauCeti.Statistics.Estimation.JamesStein
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Probability.Decision.Risk.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Distributions.Gaussian.Isotropic
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Quantile
import TauCeti.Statistics.GaussianSample.Basic

/-!
# Chapter 12: Statistical Decision Theory

Formalization of foundational results in statistical decision theory from Chapter 12 of
Larry Wasserman's *All of Statistics*:
- Maximum risk and Bayes risk (Wasserman, Definitions 12.1, 12.4, 12.6 & Theorem 12.7)
- Bayes rules with bounded risk are minimax and least favorable (Wasserman, Theorem 12.10)
- Constant-risk Bayes rules are minimax (Wasserman, Theorem 12.11)
- Minimaxity of the univariate Gaussian sample mean under convex even loss via limiting Bayes
  (Wasserman, Theorem 12.14)
- Unique Bayes rules and full-support continuous Bayes rules are admissible
  (Wasserman, Theorem 12.19)
- Admissibility of the univariate Gaussian sample mean under squared-error loss via Blyth's method
  (Wasserman, Theorem 12.20)
- Admissible constant-risk rules are minimax (Wasserman, Theorem 12.21)
- Minimaxity of the univariate Gaussian sample mean under squared-error loss
  (Wasserman, Theorem 12.22)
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

section UnivariateGaussianSampleMean

open scoped NNReal

/-! ### Univariate Gaussian Sample Mean Setup -/

/-- The **sample mean** `X̄ = n⁻¹ ∑ᵢ Xᵢ` of `n` real observations `x : Fin n → ℝ`. -/
noncomputable def gaussianSampleMean {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, x i

/-- Measurability of the sample mean `gaussianSampleMean`. -/
@[fun_prop]
theorem measurable_gaussianSampleMean {n : ℕ} :
    Measurable (gaussianSampleMean (n := n)) := by
  unfold gaussianSampleMean
  fun_prop

/-- The i.i.d. univariate Gaussian sampling measure `N(θ, v)^{⊗ n}` on `Fin n → ℝ`. -/
noncomputable def gaussianSampleMeasure (n : ℕ) (θ : ℝ) (v : ℝ≥0) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n ↦ gaussianReal θ v

instance instIsProbabilityMeasureGaussianSampleMeasure (n : ℕ) (θ : ℝ) (v : ℝ≥0) :
    IsProbabilityMeasure (gaussianSampleMeasure n θ v) := by
  unfold gaussianSampleMeasure
  infer_instance

/-- Frequentist risk `R(θ, δ) = 𝔼_θ[L(θ, δ(X))]` of an estimator `δ : (Fin n → ℝ) → ℝ`
under the i.i.d. Gaussian location model `N(θ, v)^{⊗ n}`. -/
noncomputable def gaussianSampleRisk (n : ℕ) (v : ℝ≥0) (L : ℝ → ℝ → ℝ)
    (δ : (Fin n → ℝ) → ℝ) (θ : ℝ) : ℝ :=
  ∫ x, L θ (δ x) ∂gaussianSampleMeasure n θ v

/-- Frequentist risk `R(θ, δ) = 𝔼_θ[L(θ, δ(X))]` of a single-observation estimator
`δ : ℝ → ℝ` under `X ~ N(θ, v)`. -/
noncomputable def gaussian1DRisk (v : ℝ≥0) (L : ℝ → ℝ → ℝ) (δ : ℝ → ℝ) (θ : ℝ) : ℝ :=
  ∫ x, L θ (δ x) ∂gaussianReal θ v

/-- Measurable estimators on `Fin n → ℝ` with `L(θ, δ(X))` integrable under
`gaussianSampleMeasure n θ v` for every parameter `θ : ℝ`. -/
abbrev GaussianSampleLossEstimator (n : ℕ) (v : ℝ≥0) (L : ℝ → ℝ → ℝ) :=
  { δ : (Fin n → ℝ) → ℝ //
    Measurable δ ∧ ∀ θ : ℝ, Integrable (fun x ↦ L θ (δ x)) (gaussianSampleMeasure n θ v) }

/-- Measurable `L²` estimators on `Fin n → ℝ` under squared-error loss `(a - θ)²`. -/
abbrev GaussianSampleL2Estimator (n : ℕ) (v : ℝ≥0) :=
  GaussianSampleLossEstimator n v (fun θ a ↦ (a - θ) ^ 2)

/-- Measurable single-observation estimators on `ℝ` with `L(θ, δ(X))` integrable under
`N(θ, v)` for every `θ : ℝ`. -/
abbrev Gaussian1DLossEstimator (v : ℝ≥0) (L : ℝ → ℝ → ℝ) :=
  { δ : ℝ → ℝ // Measurable δ ∧ ∀ θ : ℝ, Integrable (fun x ↦ L θ (δ x)) (gaussianReal θ v) }

/-- Measurable single-observation `L²` estimators on `ℝ` under squared-error loss `(a - θ)²`. -/
abbrev Gaussian1DL2Estimator (v : ℝ≥0) :=
  Gaussian1DLossEstimator v (fun θ a ↦ (a - θ) ^ 2)

private lemma gaussianSampleMeasure_zero_var (n : ℕ) (θ : ℝ) :
    gaussianSampleMeasure n θ 0 = Measure.dirac (fun _ ↦ θ) := by
  rw [gaussianSampleMeasure]
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
  classical
  simp only [gaussianReal_zero_var, Set.indicator_apply, Set.mem_univ_pi,
    Measure.dirac_apply' _ (hs _)]
  split_ifs with h
  · simp [h]
  · push Not at h
    obtain ⟨i, hi⟩ := h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])).symm

private lemma gaussianSampleMean_const {n : ℕ} (hn : 0 < n) (θ : ℝ) :
    gaussianSampleMean (fun _ : Fin n ↦ θ) = θ := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp [gaussianSampleMean, hn']

private lemma gaussianSampleMeasure_eq_withDensity (n : ℕ) (θ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    gaussianSampleMeasure n θ v =
      (volume : Measure (Fin n → ℝ)).withDensity
        fun x ↦ ENNReal.ofReal (∏ i : Fin n, gaussianPDFReal θ v (x i)) := by
  have hfam : (fun _ : Fin n ↦ gaussianReal θ v) =
      fun _ : Fin n ↦ (volume : Measure ℝ).withDensity (gaussianPDF θ v) :=
    funext fun _ ↦ gaussianReal_of_var_ne_zero θ hv
  have hsf : ∀ _ : Fin n, SigmaFinite ((volume : Measure ℝ).withDensity (gaussianPDF θ v)) := by
    intro _
    rw [← gaussianReal_of_var_ne_zero θ hv]
    infer_instance
  rw [gaussianSampleMeasure, hfam,
    @TauCeti.pi_withDensity _ _ _ _ (fun _ : Fin n ↦ (volume : Measure ℝ)) _
      (fun _ ↦ gaussianPDF θ v) (fun _ ↦ measurable_gaussianPDF θ v) hsf,
    ← volume_pi]
  refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)
  exact (ENNReal.ofReal_prod_of_nonneg fun i _ ↦ gaussianPDFReal_nonneg θ v (x i)).symm

/-! ### Sample Mean Law & Conjugate Density Bridge -/

/-- **Law of the Gaussian Sample Mean**: for `n ≥ 1` i.i.d. observations `X ~ N(θ, v)^{⊗ n}`,
the sample mean `gaussianSampleMean X` has law `N(θ, v / n)`. -/
theorem hasLaw_gaussianSampleMean {n : ℕ} (hn : 0 < n) (θ : ℝ) (v : ℝ≥0) :
    HasLaw (gaussianSampleMean (n := n)) (gaussianReal θ ((n : ℝ≥0)⁻¹ * v))
      (gaussianSampleMeasure n θ v) := by
  rcases eq_or_ne v 0 with rfl | hv
  · refine ⟨measurable_gaussianSampleMean.aemeasurable, ?_⟩
    rw [gaussianSampleMeasure_zero_var, Measure.map_dirac' measurable_gaussianSampleMean,
      gaussianSampleMean_const hn θ, mul_zero, gaussianReal_zero_var]
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hv_pos : 0 < v := pos_iff_ne_zero.mpr hv
    have hstd :=
      (HasLaw.id (μ := gaussianSampleMeasure n θ v)).standardized_finiteMean_gaussianSample hv_pos
    have haff := gaussianReal_const_add (gaussianReal_const_mul hstd (√(v : ℝ) / √(n : ℝ))) θ
    have hv' : (0 : ℝ) < v := NNReal.coe_pos.mpr hv_pos
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have haff' :
        HasLaw (fun ω ↦ θ + √(v : ℝ) / √(n : ℝ) *
            (√(Fintype.card (Fin n) : ℝ) * (TauCeti.finiteMean ℝ (id ω) - θ) / √(v : ℝ)))
          (gaussianReal θ ((n : ℝ≥0)⁻¹ * v)) (gaussianSampleMeasure n θ v) := by
      convert haff using 2
      · ring
      · apply NNReal.coe_injective
        push_cast
        rw [div_pow, Real.sq_sqrt hv'.le, Real.sq_sqrt hn'.le, mul_one, div_eq_inv_mul]
    refine haff'.congr (ae_of_all _ fun x ↦ ?_)
    simp only [id_eq, Fintype.card_fin]
    have hmean : TauCeti.finiteMean ℝ x = gaussianSampleMean x := by
      rw [TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin, smul_eq_mul, gaussianSampleMean]
    rw [hmean]
    have hsv : √(v : ℝ) ≠ 0 := by positivity
    have hsn : √(n : ℝ) ≠ 0 := by positivity
    field_simp [hsv, hsn]
    ring

/-- **Constant Location Risk of the Sample Mean**: for any location loss `L θ a = ℓ (a - θ)`
with `ℓ` measurable, `gaussianSampleMean` has constant risk `∫ u, ℓ u ∂N(0, v / n)`. -/
theorem gaussianSampleRisk_gaussianSampleMean_location {n : ℕ} (hn : 0 < n) (θ : ℝ) (v : ℝ≥0)
    {ℓ : ℝ → ℝ} (hℓ : AEStronglyMeasurable ℓ (gaussianReal 0 ((n : ℝ≥0)⁻¹ * v))) :
    gaussianSampleRisk n v (fun t a ↦ ℓ (a - t)) gaussianSampleMean θ =
      ∫ u, ℓ u ∂gaussianReal 0 ((n : ℝ≥0)⁻¹ * v) := by
  have hsub : HasLaw (fun x ↦ gaussianSampleMean x - θ)
      (gaussianReal 0 ((n : ℝ≥0)⁻¹ * v)) (gaussianSampleMeasure n θ v) := by
    simpa only [sub_self] using gaussianReal_sub_const (hasLaw_gaussianSampleMean hn θ v) θ
  exact hsub.integral_comp hℓ

/-- Under a location loss `L θ a = ℓ (a - θ)` with `ℓ ∈ L¹(N(0, v / n))`, `gaussianSampleMean`
belongs to `GaussianSampleLossEstimator`. -/
theorem integrable_location_gaussianSampleMean {n : ℕ} (hn : 0 < n) (v : ℝ≥0) {ℓ : ℝ → ℝ}
    (hint : Integrable ℓ (gaussianReal 0 ((n : ℝ≥0)⁻¹ * v))) (θ : ℝ) :
    Integrable (fun x ↦ ℓ (gaussianSampleMean x - θ)) (gaussianSampleMeasure n θ v) := by
  have hsub : HasLaw (fun x ↦ gaussianSampleMean x - θ)
      (gaussianReal 0 ((n : ℝ≥0)⁻¹ * v)) (gaussianSampleMeasure n θ v) := by
    simpa only [sub_self] using gaussianReal_sub_const (hasLaw_gaussianSampleMean hn θ v) θ
  exact hsub.integrable_comp hint

/-- **Constant Squared-Error Risk of the Sample Mean**: for `n ≥ 1`, `gaussianSampleMean` has
constant squared-error risk `v / n`. -/
theorem gaussianSampleRisk_gaussianSampleMean_sq {n : ℕ} (hn : 0 < n) (θ : ℝ) (v : ℝ≥0) :
    gaussianSampleRisk n v (fun t a ↦ (a - t) ^ 2) gaussianSampleMean θ = (v : ℝ) / n := by
  rw [gaussianSampleRisk_gaussianSampleMean_location hn θ v (ℓ := fun u ↦ u ^ 2) (by fun_prop),
    TauCeti.Probability.integral_sq_gaussianReal]
  simp [div_eq_inv_mul, mul_comm]

/-- `gaussianSampleMean` has finite squared-error risk at every `θ` when `n ≥ 1`. -/
theorem integrable_sq_gaussianSampleMean {n : ℕ} (hn : 0 < n) (v : ℝ≥0) (θ : ℝ) :
    Integrable (fun x ↦ (gaussianSampleMean x - θ) ^ 2) (gaussianSampleMeasure n θ v) :=
  integrable_location_gaussianSampleMean hn v (memLp_id_gaussianReal 2).integrable_sq θ

/-- `id : ℝ → ℝ` has finite squared-error risk at every `θ` under `N(θ, v)`. -/
theorem integrable_sq_gaussian1D_id (v : ℝ≥0) (θ : ℝ) :
    Integrable (fun x ↦ (id x - θ) ^ 2) (gaussianReal θ v) :=
  ((memLp_id_gaussianReal 2).sub (memLp_const θ)).integrable_sq

/-- **Sum-of-Squares Decomposition**: `∑ᵢ (xᵢ - θ)² = ∑ᵢ (xᵢ - x̄)² + n (x̄ - θ)²`. -/
theorem sum_sub_sq_eq_sum_sub_sampleMean_sq_add {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (θ : ℝ) :
    ∑ i : Fin n, (x i - θ) ^ 2 =
      ∑ i : Fin n, (x i - gaussianSampleMean x) ^ 2 +
        (n : ℝ) * (gaussianSampleMean x - θ) ^ 2 := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hsum_zero : ∑ i : Fin n, (x i - gaussianSampleMean x) = 0 := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      gaussianSampleMean, ← mul_assoc, mul_inv_cancel₀ hn', one_mul, sub_self]
  have hpt (i : Fin n) : (x i - θ) ^ 2 =
      (x i - gaussianSampleMean x) ^ 2 +
        2 * (gaussianSampleMean x - θ) * (x i - gaussianSampleMean x) +
        (gaussianSampleMean x - θ) ^ 2 := by ring
  simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_zero, mul_zero, add_zero,
    Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

private lemma prod_gaussianPDFReal_eq_exp_sampleMean {n : ℕ} (hn : 0 < n) (v : ℝ≥0)
    (x : Fin n → ℝ) (θ : ℝ) :
    ∏ i : Fin n, gaussianPDFReal θ v (x i) =
      (√(2 * Real.pi * v))⁻¹ ^ n *
        Real.exp (-(∑ i : Fin n, (x i - gaussianSampleMean x) ^ 2) / (2 * v)) *
        Real.exp (-(n : ℝ) * (θ - gaussianSampleMean x) ^ 2 / (2 * v)) := by
  simp only [gaussianPDFReal_def, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin,
    ← Real.exp_sum, ← Finset.sum_div]
  rw [mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add]
  congr 2
  rw [Finset.sum_neg_distrib, sum_sub_sq_eq_sum_sub_sampleMean_sq_add hn x θ]
  ring

/-- The marginal density factor `m(x)` in the conjugate Normal–Normal joint density factorization
`gaussianPDFReal 0 c θ * ∏ᵢ gaussianPDFReal θ v (xᵢ) = m(x) * gaussianPDFReal (μ_c x) τ_c θ`. -/
noncomputable def gaussianSampleMarginalDensity (n : ℕ) (c v : ℝ≥0) (x : Fin n → ℝ) : ℝ :=
  ((√(2 * Real.pi * v))⁻¹ ^ n *
      Real.exp (-(∑ i : Fin n, (x i - gaussianSampleMean x) ^ 2) / (2 * v))) *
    ((√(2 * Real.pi * c))⁻¹ * √(2 * Real.pi * ((n / v + c⁻¹)⁻¹ : ℝ≥0)) *
      Real.exp (-(((n : ℝ) / v) * (c : ℝ)⁻¹ * (gaussianSampleMean x) ^ 2 /
        ((n : ℝ) / v + (c : ℝ)⁻¹)) / 2))

@[fun_prop]
private lemma measurable_gaussianSampleMarginalDensity (n : ℕ) (c v : ℝ≥0) :
    Measurable (gaussianSampleMarginalDensity n c v) := by
  unfold gaussianSampleMarginalDensity
  fun_prop

private lemma gaussianSampleMarginalDensity_pos (n : ℕ) {c v : ℝ≥0} (hc : c ≠ 0) (hv : v ≠ 0)
    (x : Fin n → ℝ) : 0 < gaussianSampleMarginalDensity n c v x := by
  have hc_pos : (0 : ℝ) < c := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hc)
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hτ_pos : (0 : ℝ) < ((n / v + c⁻¹)⁻¹ : ℝ≥0) := by
    exact NNReal.coe_pos.mpr (inv_pos.mpr (add_pos_of_nonneg_of_pos bot_le
      (inv_pos.mpr (pos_iff_ne_zero.mpr hc))))
  unfold gaussianSampleMarginalDensity
  positivity

private lemma posteriorVar_eq_mul_div {n : ℕ} (hn : 0 < n) {c v : ℝ≥0} (hc : c ≠ 0) (hv : v ≠ 0) :
    ((n : ℝ≥0) / v + c⁻¹)⁻¹ = v * c / (n * c + v) := by
  apply NNReal.coe_injective
  have hc' : (c : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hc
  have hv' : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hden : (n : ℝ) * c + v ≠ 0 := by positivity
  push_cast
  field_simp [hc', hv', hden]

/-- **Conjugate Joint Density Factorization**: for `n ≥ 1`, prior variance `c ≠ 0`, and
sampling variance `v ≠ 0`, the joint density `N(0, c)(θ) * ∏ᵢ N(θ, v)(xᵢ)` factors as the
positive marginal factor `gaussianSampleMarginalDensity n c v x` times the conjugate Normal
posterior density `N(((n * c) / (n * c + v)) * x̄, (n / v + c⁻¹)⁻¹)(θ)`. -/
theorem gaussianPDFReal_mul_prod_gaussianPDFReal {n : ℕ} (hn : 0 < n) {c v : ℝ≥0}
    (hc : c ≠ 0) (hv : v ≠ 0) (x : Fin n → ℝ) (θ : ℝ) :
    gaussianPDFReal 0 c θ * ∏ i : Fin n, gaussianPDFReal θ v (x i) =
      gaussianSampleMarginalDensity n c v x *
        gaussianPDFReal (((n : ℝ) * c / (n * c + v)) * gaussianSampleMean x)
          ((n / v + c⁻¹)⁻¹) θ := by
  have hc' : (c : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hc
  have hv' : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv
  have hden : (n : ℝ) * c + v ≠ 0 := by positivity
  have hmean :
      ((n : ℝ) / v * gaussianSampleMean x + 0 / c) / ((n : ℝ) / v + (c : ℝ)⁻¹) =
        ((n : ℝ) * c / (n * c + v)) * gaussianSampleMean x := by
    field_simp [hc', hv', hden]
    ring
  have hconj := TauCeti.gaussianPDFReal_mul_exp_eq_mul_gaussianPDFReal
    0 (gaussianSampleMean x) hc v n θ
  rw [hmean] at hconj
  rw [prod_gaussianPDFReal_eq_exp_sampleMean hn v x θ, ← mul_assoc,
    mul_comm (gaussianPDFReal 0 c θ) _, mul_assoc, hconj]
  simp only [gaussianSampleMarginalDensity, sub_zero]
  ring

/-! ### Continuity of Squared-Error Risk & Blyth's Method (Theorem 12.20) -/

/-- **Continuity of Squared-Error Risk**: for `n ≥ 1` and `v ≠ 0`, every
`δ ∈ GaussianSampleL2Estimator n v` has a continuous squared-error risk function `θ ↦ R(θ, δ)`. -/
theorem continuous_gaussianSampleRisk_sq {n : ℕ} (hn : 0 < n) {v : ℝ≥0} (hv : v ≠ 0)
    (δ : GaussianSampleL2Estimator n v) :
    Continuous (fun θ ↦ gaussianSampleRisk n v (fun t a ↦ (a - t) ^ 2) δ.val θ) := by
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hrisk_eq (θ : ℝ) :
      gaussianSampleRisk n v (fun t a ↦ (a - t) ^ 2) δ.val θ =
        ∫ x, (∏ i : Fin n, gaussianPDFReal θ v (x i)) * (δ.val x - θ) ^ 2
          ∂(volume : Measure (Fin n → ℝ)) := by
    rw [gaussianSampleRisk, gaussianSampleMeasure_eq_withDensity n θ hv,
      integral_withDensity_eq_integral_toReal_smul (by fun_prop)
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ ↦ gaussianPDFReal_nonneg θ v (x i)),
      smul_eq_mul]
  have hint_prod (θ : ℝ) :
      Integrable (fun x : Fin n → ℝ ↦
        (∏ i : Fin n, gaussianPDFReal θ v (x i)) * (δ.val x - θ) ^ 2) volume := by
    have h := δ.property.2 θ
    rw [gaussianSampleMeasure_eq_withDensity n θ hv,
      integrable_withDensity_iff_integrable_smul' (by fun_prop)
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at h
    refine h.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ ↦ gaussianPDFReal_nonneg θ v (x i)),
      smul_eq_mul]
  have hint_pdf (θ : ℝ) :
      Integrable (fun x : Fin n → ℝ ↦ ∏ i : Fin n, gaussianPDFReal θ v (x i)) volume := by
    have h1 : Integrable (fun _ : Fin n → ℝ ↦ (1 : ℝ)) (gaussianSampleMeasure n θ v) :=
      integrable_const 1
    rw [gaussianSampleMeasure_eq_withDensity n θ hv,
      integrable_withDensity_iff_integrable_smul' (by fun_prop)
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at h1
    refine h1.congr (ae_of_all _ fun x ↦ ?_)
    simp [ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ ↦ gaussianPDFReal_nonneg θ v (x i))]
  simp_rw [hrisk_eq]
  rw [continuous_iff_continuousAt]
  intro θ₀
  set a : ℝ := θ₀ - 1
  set b : ℝ := θ₀ + 1
  set C : ℝ := Real.exp ((n : ℝ) * (b - a) ^ 2 / (2 * v))
  have hC_ge : 1 ≤ C := Real.one_le_exp (by positivity)
  let bound : (Fin n → ℝ) → ℝ := fun x ↦
    C * ((∏ i : Fin n, gaussianPDFReal a v (x i)) * (2 * (δ.val x - a) ^ 2 + 2 * (b - a) ^ 2) +
      (∏ i : Fin n, gaussianPDFReal b v (x i)) * (2 * (δ.val x - b) ^ 2 + 2 * (b - a) ^ 2))
  have hbound_int : Integrable bound volume := by
    have ha : Integrable (fun x : Fin n → ℝ ↦
        (∏ i : Fin n, gaussianPDFReal a v (x i)) *
          (2 * (δ.val x - a) ^ 2 + 2 * (b - a) ^ 2)) volume := by
      have h1 := ((hint_prod a).const_mul 2).add ((hint_pdf a).const_mul (2 * (b - a) ^ 2))
      refine h1.congr (ae_of_all _ fun x ↦ ?_)
      simp only [Pi.add_apply]
      ring
    have hb : Integrable (fun x : Fin n → ℝ ↦
        (∏ i : Fin n, gaussianPDFReal b v (x i)) *
          (2 * (δ.val x - b) ^ 2 + 2 * (b - a) ^ 2)) volume := by
      have h1 := ((hint_prod b).const_mul 2).add ((hint_pdf b).const_mul (2 * (b - a) ^ 2))
      refine h1.congr (ae_of_all _ fun x ↦ ?_)
      simp only [Pi.add_apply]
      ring
    exact (ha.add hb).const_mul C
  refine continuousAt_of_dominated
    (Eventually.of_forall fun θ ↦ ?_)
    (Filter.eventually_of_mem
      (Icc_mem_nhds (show a < θ₀ by simp [a]) (show θ₀ < b by simp [b])) fun θ hθ ↦ ?_)
    hbound_int (ae_of_all _ fun x ↦ ?_)
  · have hδ_meas : Measurable δ.val := δ.property.1
    exact (Measurable.mul
      (Finset.measurable_prod _ fun i _ ↦
        measurable_uncurry_gaussianPDFReal.comp
          (measurable_const.prodMk (measurable_const.prodMk (measurable_pi_apply i))))
      ((hδ_meas.sub measurable_const).pow_const 2)).aestronglyMeasurable
  · refine ae_of_all _ fun x ↦ ?_
    have hprod_nonneg (t : ℝ) : 0 ≤ ∏ i : Fin n, gaussianPDFReal t v (x i) :=
      Finset.prod_nonneg fun i _ ↦ gaussianPDFReal_nonneg t v (x i)
    rw [Real.norm_of_nonneg (mul_nonneg (hprod_nonneg θ) (sq_nonneg _))]
    have hpdf_bound :
        ∏ i : Fin n, gaussianPDFReal θ v (x i) ≤
          C * (∏ i : Fin n, gaussianPDFReal a v (x i) +
            ∏ i : Fin n, gaussianPDFReal b v (x i)) := by
      set m : ℝ := gaussianSampleMean x
      have hexp_le {t : ℝ} (hle : (t - m) ^ 2 ≤ (θ - m) ^ 2 + (b - a) ^ 2) :
          ∏ i : Fin n, gaussianPDFReal θ v (x i) ≤
            C * ∏ i : Fin n, gaussianPDFReal t v (x i) := by
        rw [prod_gaussianPDFReal_eq_exp_sampleMean hn v x θ,
          prod_gaussianPDFReal_eq_exp_sampleMean hn v x t]
        have h_arg : -(n : ℝ) * (θ - m) ^ 2 / (2 * v) ≤
            (n : ℝ) * (b - a) ^ 2 / (2 * v) + -(n : ℝ) * (t - m) ^ 2 / (2 * v) := by
          have hmul : (n : ℝ) * (t - m) ^ 2 ≤
              (n : ℝ) * (θ - m) ^ 2 + (n : ℝ) * (b - a) ^ 2 := by
            nlinarith [Nat.cast_nonneg (α := ℝ) n]
          have hv2 : 0 < 2 * (v : ℝ) := by positivity
          rw [← add_div, div_le_div_iff_of_pos_right hv2]
          linarith
        have hexp : Real.exp (-(n : ℝ) * (θ - m) ^ 2 / (2 * v)) ≤
            C * Real.exp (-(n : ℝ) * (t - m) ^ 2 / (2 * v)) := by
          simpa only [C, Real.exp_add] using Real.exp_le_exp.mpr h_arg
        have hpref : 0 ≤ (√(2 * Real.pi * v))⁻¹ ^ n *
            Real.exp (-(∑ i : Fin n, (x i - m) ^ 2) / (2 * v)) := by positivity
        calc
          _ ≤ ((√(2 * Real.pi * v))⁻¹ ^ n *
                Real.exp (-(∑ i : Fin n, (x i - m) ^ 2) / (2 * v))) *
              (C * Real.exp (-(n : ℝ) * (t - m) ^ 2 / (2 * v))) :=
            mul_le_mul_of_nonneg_left hexp hpref
          _ = _ := by ring
      have hnonneg_b : 0 ≤ ∏ i : Fin n, gaussianPDFReal b v (x i) := hprod_nonneg b
      have hnonneg_a : 0 ≤ ∏ i : Fin n, gaussianPDFReal a v (x i) := hprod_nonneg a
      rcases le_or_gt m a with hma | ham
      · have hle : (a - m) ^ 2 ≤ (θ - m) ^ 2 + (b - a) ^ 2 := by
          have h1 : 0 ≤ a - m := sub_nonneg.mpr hma
          have h2 : a - m ≤ θ - m := sub_le_sub_right hθ.1 m
          nlinarith [sq_nonneg (b - a)]
        exact (hexp_le hle).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hnonneg_b)
          (by positivity))
      · rcases le_or_gt b m with hbm | hmb
        · have hle : (b - m) ^ 2 ≤ (θ - m) ^ 2 + (b - a) ^ 2 := by
            have h1 : 0 ≤ m - b := sub_nonneg.mpr hbm
            have h2 : m - b ≤ m - θ := sub_le_sub_left hθ.2 m
            nlinarith [sq_nonneg (b - a)]
          exact (hexp_le hle).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hnonneg_a)
            (by positivity))
        · have hle : (a - m) ^ 2 ≤ (θ - m) ^ 2 + (b - a) ^ 2 := by
            nlinarith [sq_nonneg (θ - m)]
          exact (hexp_le hle).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hnonneg_b)
            (by positivity))
    have hsq_a : (δ.val x - θ) ^ 2 ≤ 2 * (δ.val x - a) ^ 2 + 2 * (b - a) ^ 2 := by
      have hta : (a - θ) ^ 2 ≤ (b - a) ^ 2 := by nlinarith [hθ.1, hθ.2]
      nlinarith [sq_nonneg ((δ.val x - a) + (θ - a))]
    have hsq_b : (δ.val x - θ) ^ 2 ≤ 2 * (δ.val x - b) ^ 2 + 2 * (b - a) ^ 2 := by
      have htb : (b - θ) ^ 2 ≤ (b - a) ^ 2 := by nlinarith [hθ.1, hθ.2]
      nlinarith [sq_nonneg ((δ.val x - b) + (θ - b))]
    calc
      (∏ i : Fin n, gaussianPDFReal θ v (x i)) * (δ.val x - θ) ^ 2
          ≤ C * (∏ i : Fin n, gaussianPDFReal a v (x i) +
              ∏ i : Fin n, gaussianPDFReal b v (x i)) * (δ.val x - θ) ^ 2 :=
        mul_le_mul_of_nonneg_right hpdf_bound (sq_nonneg _)
      _ = C * ((∏ i : Fin n, gaussianPDFReal a v (x i)) * (δ.val x - θ) ^ 2 +
              (∏ i : Fin n, gaussianPDFReal b v (x i)) * (δ.val x - θ) ^ 2) := by ring
      _ ≤ bound x := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
        · exact mul_le_mul_of_nonneg_left hsq_a (hprod_nonneg a)
        · exact mul_le_mul_of_nonneg_left hsq_b (hprod_nonneg b)
  · refine Continuous.continuousAt ?_
    simp only [gaussianPDFReal_def]
    fun_prop

private noncomputable def rescaledGaussianPrior (m : ℕ) : Measure ℝ :=
  ENNReal.ofReal √(2 * Real.pi * ((m + 1 : ℕ) : ℝ)) • gaussianReal 0 (m + 1 : ℝ≥0)

private lemma rescaledGaussianPrior_open_pos {U : Set ℝ} (hU : IsOpen U) (hUne : U.Nonempty) :
    ∃ c > (0 : ℝ≥0∞), ∀ m : ℕ, c ≤ rescaledGaussianPrior m U := by
  obtain ⟨θ₀, hθ₀⟩ := hUne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU θ₀ hθ₀
  set M : ℝ := (|θ₀| + r) ^ 2
  refine ⟨ENNReal.ofReal (Real.exp (-M / 2) * (2 * r)),
    ENNReal.ofReal_pos.mpr (by positivity), fun m ↦ ?_⟩
  set vₘ : ℝ≥0 := (m + 1 : ℝ≥0)
  have hvₘ_ne : vₘ ≠ 0 := by simp [vₘ]
  have hvₘ_ge : (1 : ℝ) ≤ vₘ := by simp [vₘ]
  have hvₘ_pos : (0 : ℝ) < vₘ := by positivity
  have hpi_pos : 0 < √(2 * Real.pi * (vₘ : ℝ)) := by positivity
  have hmono_int :
      Real.exp (-M / 2) * (2 * r) ≤
        √(2 * Real.pi * (vₘ : ℝ)) * ∫ θ in Metric.ball θ₀ r, gaussianPDFReal 0 vₘ θ := by
    have hconst : Real.exp (-M / 2) * (2 * r) =
        ∫ _ in Metric.ball θ₀ r, Real.exp (-M / 2) := by
      rw [setIntegral_const, Real.volume_real_ball hr.le, smul_eq_mul, mul_comm]
    rw [hconst, ← integral_const_mul]
    refine setIntegral_mono_on
      (integrableOn_const (by rw [Real.volume_ball]; exact ENNReal.ofReal_ne_top))
      ((integrable_gaussianPDFReal 0 vₘ).integrableOn.const_mul _) measurableSet_ball
      fun θ hθ ↦ ?_
    have hθ_sq : θ ^ 2 ≤ M := by
      have hdist : |θ - θ₀| < r := by simpa [Real.dist_eq] using Metric.mem_ball.mp hθ
      have habs : |θ| ≤ |θ₀| + r := by
        calc
          |θ| = |(θ - θ₀) + θ₀| := by ring_nf
          _ ≤ |θ - θ₀| + |θ₀| := abs_add_le _ _
          _ ≤ r + |θ₀| := by linarith
          _ = |θ₀| + r := add_comm _ _
      exact sq_le_sq' (by linarith [(abs_le.mp habs).1]) (abs_le.mp habs).2
    have hexp_bound : Real.exp (-M / 2) ≤ Real.exp (-θ ^ 2 / (2 * (vₘ : ℝ))) := by
      apply Real.exp_le_exp.mpr
      have h1 : θ ^ 2 / (2 * (vₘ : ℝ)) ≤ M / 2 := by
        calc
          θ ^ 2 / (2 * (vₘ : ℝ)) ≤ M / (2 * (vₘ : ℝ)) := by gcongr
          _ ≤ M / (2 * 1) := by gcongr
          _ = M / 2 := by ring
      rw [neg_div, neg_div]
      linarith
    have hpdf_eq : √(2 * Real.pi * (vₘ : ℝ)) * gaussianPDFReal 0 vₘ θ =
        Real.exp (-θ ^ 2 / (2 * (vₘ : ℝ))) := by
      rw [gaussianPDFReal_def]
      simp only [sub_zero, ← mul_assoc, mul_inv_cancel₀ hpi_pos.ne', one_mul]
    rw [hpdf_eq]
    exact hexp_bound
  have hball_meas :
      ENNReal.ofReal (Real.exp (-M / 2) * (2 * r)) ≤
        rescaledGaussianPrior m (Metric.ball θ₀ r) := by
    simp only [rescaledGaussianPrior, smul_apply, smul_eq_mul]
    have hcast : ((m + 1 : ℕ) : ℝ) = (vₘ : ℝ) := by simp [vₘ]
    rw [hcast, gaussianReal_apply_eq_integral 0 hvₘ_ne (Metric.ball θ₀ r),
      ← ENNReal.ofReal_mul hpi_pos.le]
    exact ENNReal.ofReal_le_ofReal hmono_int
  exact hball_meas.trans (measure_mono hball)

/-- The Bayes estimator under prior `N(0, c)` for `n` observations `X ~ N(θ, v)^{⊗ n}`:
`δ_c(x) = ((n * c) / (n * c + v)) * X̄`. -/
noncomputable def bayesGaussianSampleMean (n : ℕ) (c v : ℝ≥0) (x : Fin n → ℝ) : ℝ :=
  ((n : ℝ) * c / (n * c + v)) * gaussianSampleMean x

@[fun_prop]
private lemma measurable_bayesGaussianSampleMean (n : ℕ) (c v : ℝ≥0) :
    Measurable (bayesGaussianSampleMean n c v) := by
  unfold bayesGaussianSampleMean
  fun_prop

private lemma integrable_and_risk_bayesGaussianSampleMean {n : ℕ} (hn : 0 < n) (c v : ℝ≥0)
    (θ : ℝ) :
    Integrable (fun x ↦ (bayesGaussianSampleMean n c v x - θ) ^ 2)
        (gaussianSampleMeasure n θ v) ∧
      gaussianSampleRisk n v (fun t a ↦ (a - t) ^ 2) (bayesGaussianSampleMean n c v) θ =
        ((n : ℝ) * c / (n * c + v)) ^ 2 * ((v : ℝ) / n) +
          (1 - (n : ℝ) * c / (n * c + v)) ^ 2 * θ ^ 2 := by
  set w : ℝ := (n : ℝ) * c / (n * c + v)
  have hsub : HasLaw (fun x ↦ gaussianSampleMean x - θ)
      (gaussianReal 0 ((n : ℝ≥0)⁻¹ * v)) (gaussianSampleMeasure n θ v) := by
    simpa only [sub_self] using gaussianReal_sub_const (hasLaw_gaussianSampleMean hn θ v) θ
  have hint1 : Integrable (fun x ↦ gaussianSampleMean x - θ) (gaussianSampleMeasure n θ v) :=
    hsub.integrable_comp ((memLp_id_gaussianReal 1).integrable le_rfl)
  have hint2 :
      Integrable (fun x ↦ (gaussianSampleMean x - θ) ^ 2) (gaussianSampleMeasure n θ v) :=
    hsub.integrable_comp (memLp_id_gaussianReal 2).integrable_sq
  have heq_fn : (fun x ↦ (bayesGaussianSampleMean n c v x - θ) ^ 2) =
      fun x ↦ w ^ 2 * (gaussianSampleMean x - θ) ^ 2 +
        2 * w * (w - 1) * θ * (gaussianSampleMean x - θ) + (1 - w) ^ 2 * θ ^ 2 := by
    ext x
    simp only [bayesGaussianSampleMean, w]
    ring
  have hint_fn : Integrable (fun x ↦ (bayesGaussianSampleMean n c v x - θ) ^ 2)
      (gaussianSampleMeasure n θ v) := by
    rw [heq_fn]
    exact ((hint2.const_mul _).add (hint1.const_mul _)).add (integrable_const _)
  refine ⟨hint_fn, ?_⟩
  have hI1 : ∫ x, (gaussianSampleMean x - θ) ∂gaussianSampleMeasure n θ v = 0 := by
    rw [← Function.id_comp (fun x ↦ gaussianSampleMean x - θ),
      hsub.integral_comp aestronglyMeasurable_id]
    simp [integral_id_gaussianReal]
  have hI2 : ∫ x, (gaussianSampleMean x - θ) ^ 2 ∂gaussianSampleMeasure n θ v = (v : ℝ) / n := by
    simpa [gaussianSampleRisk] using gaussianSampleRisk_gaussianSampleMean_sq hn θ v
  have hadd12 : Integrable (fun x ↦ w ^ 2 * (gaussianSampleMean x - θ) ^ 2 +
      2 * w * (w - 1) * θ * (gaussianSampleMean x - θ)) (gaussianSampleMeasure n θ v) :=
    (hint2.const_mul _).add (hint1.const_mul _)
  rw [gaussianSampleRisk, heq_fn,
    integral_add hadd12 (integrable_const _),
    integral_add (hint2.const_mul _) (hint1.const_mul _),
    integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul,
    hI1, hI2]
  ring

private lemma integrable_and_bayesRisk_bayesGaussianSampleMean {n : ℕ} (hn : 0 < n)
    {c v : ℝ≥0} (hc : c ≠ 0) :
    Integrable (fun θ ↦ gaussianSampleRisk n v (fun t a ↦ (a - t) ^ 2)
        (bayesGaussianSampleMean n c v) θ) (gaussianReal 0 c) ∧
      ∫ θ, gaussianSampleRisk n v (fun t a ↦ (a - t) ^ 2)
          (bayesGaussianSampleMean n c v) θ ∂gaussianReal 0 c =
        (v : ℝ) * c / (n * c + v) := by
  set w : ℝ := (n : ℝ) * c / (n * c + v)
  have hfn : (fun θ ↦ gaussianSampleRisk n v (fun t a ↦ (a - t) ^ 2)
        (bayesGaussianSampleMean n c v) θ) =
      fun θ ↦ w ^ 2 * ((v : ℝ) / n) + (1 - w) ^ 2 * θ ^ 2 := by
    ext θ
    exact (integrable_and_risk_bayesGaussianSampleMean hn c v θ).2
  have hsq : Integrable (fun θ : ℝ ↦ θ ^ 2) (gaussianReal 0 c) :=
    (memLp_id_gaussianReal 2).integrable_sq
  have hint : Integrable (fun θ ↦ gaussianSampleRisk n v (fun t a ↦ (a - t) ^ 2)
      (bayesGaussianSampleMean n c v) θ) (gaussianReal 0 c) := by
    rw [hfn]
    exact (integrable_const _).add (hsq.const_mul _)
  refine ⟨hint, ?_⟩
  rw [hfn, integral_add (integrable_const _) (hsq.const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul,
    TauCeti.Probability.integral_sq_gaussianReal]
  have hc' : (c : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hc
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hden : (n : ℝ) * c + v ≠ 0 := by positivity
  simp only [w, sq, zero_pow (by norm_num : 2 ≠ 0), add_zero]
  field_simp [hc', hn', hden]
  ring

private lemma lintegral_withDensity_ofReal_mul {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p g : α → ℝ} (hp : Measurable p) (hg : Measurable g)
    (hp0 : ∀ x, 0 ≤ p x) :
    ∫⁻ x, ENNReal.ofReal (g x) ∂μ.withDensity (fun x ↦ ENNReal.ofReal (p x)) =
      ∫⁻ x, ENNReal.ofReal (p x * g x) ∂μ := by
  rw [lintegral_withDensity_eq_lintegral_mul₀ hp.ennreal_ofReal.aemeasurable
    hg.ennreal_ofReal.aemeasurable]
  refine lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp [Pi.mul_apply, ENNReal.ofReal_mul (hp0 x)]

private lemma lintegral_ofReal_const_mul {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {a : ℝ} (ha : 0 ≤ a) {g : α → ℝ} (hg : Measurable g) :
    ENNReal.ofReal a * ∫⁻ x, ENNReal.ofReal (g x) ∂μ =
      ∫⁻ x, ENNReal.ofReal (a * g x) ∂μ := by
  rw [← lintegral_const_mul _ hg.ennreal_ofReal]
  refine lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [← ENNReal.ofReal_mul ha]

private lemma lintegral_ofReal_sub_sq_gaussianReal (a μ : ℝ) (τ : ℝ≥0) :
    ∫⁻ θ, ENNReal.ofReal ((a - θ) ^ 2) ∂gaussianReal μ τ =
      ENNReal.ofReal ((a - μ) ^ 2 + τ) := by
  have hint1 : Integrable (fun θ : ℝ ↦ θ - μ) (gaussianReal μ τ) :=
    ((memLp_id_gaussianReal 1).integrable le_rfl).sub (integrable_const μ)
  have hint2 : Integrable (fun θ : ℝ ↦ (θ - μ) ^ 2) (gaussianReal μ τ) :=
    ((memLp_id_gaussianReal 2).sub (memLp_const μ)).integrable_sq
  have heq : (fun θ : ℝ ↦ (a - θ) ^ 2) =
      fun θ ↦ (a - μ) ^ 2 + 2 * (a - μ) * (μ - θ) + (θ - μ) ^ 2 := by
    ext θ; ring
  have hint1' : Integrable (fun θ : ℝ ↦ 2 * (a - μ) * (μ - θ)) (gaussianReal μ τ) := by
    have hneg : (fun θ : ℝ ↦ 2 * (a - μ) * (μ - θ)) =
        fun θ ↦ (-(2 * (a - μ))) * (θ - μ) := by
      ext θ; ring
    rw [hneg]
    exact hint1.const_mul _
  have hadd12 : Integrable (fun θ : ℝ ↦ (a - μ) ^ 2 + 2 * (a - μ) * (μ - θ))
      (gaussianReal μ τ) :=
    (integrable_const _).add hint1'
  have hint : Integrable (fun θ : ℝ ↦ (a - θ) ^ 2) (gaussianReal μ τ) := by
    rw [heq]
    exact hadd12.add hint2
  have hI : ∫ θ, (a - θ) ^ 2 ∂gaussianReal μ τ = (a - μ) ^ 2 + τ := by
    rw [heq, integral_add hadd12 hint2,
      integral_add (integrable_const _) hint1',
      integral_const, probReal_univ, one_smul]
    have h1 : ∫ θ, 2 * (a - μ) * (μ - θ) ∂gaussianReal μ τ = 0 := by
      have hneg : (fun θ : ℝ ↦ 2 * (a - μ) * (μ - θ)) =
          fun θ ↦ (-(2 * (a - μ))) * (θ - μ) := by
        ext θ; ring
      have hid : Integrable (fun θ : ℝ ↦ θ) (gaussianReal μ τ) :=
        (memLp_id_gaussianReal 1).integrable le_rfl
      rw [hneg, integral_const_mul, integral_sub hid (integrable_const μ),
        show (∫ θ, θ ∂gaussianReal μ τ) = μ from integral_id_gaussianReal,
        integral_const, probReal_univ, one_smul]
      ring
    have h2 : ∫ θ, (θ - μ) ^ 2 ∂gaussianReal μ τ = τ := by
      simpa using TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal μ τ 1
    rw [h1, h2]
    ring
  rw [← hI, ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _)]

private lemma isBayesRule_bayesGaussianSampleMean {n : ℕ} (hn : 0 < n) {c v : ℝ≥0}
    (hc : c ≠ 0) (hv : v ≠ 0) :
    TauCeti.IsBayesRule
      (fun (δ : GaussianSampleL2Estimator n v) θ ↦
        gaussianSampleRisk n v (fun t a ↦ (a - t) ^ 2) δ.val θ)
      (gaussianReal 0 c)
      ⟨bayesGaussianSampleMean n c v, measurable_bayesGaussianSampleMean n c v,
        fun θ ↦ (integrable_and_risk_bayesGaussianSampleMean hn c v θ).1⟩ := by
  let δ_b : GaussianSampleL2Estimator n v :=
    ⟨bayesGaussianSampleMean n c v, measurable_bayesGaussianSampleMean n c v,
      fun θ ↦ (integrable_and_risk_bayesGaussianSampleMean hn c v θ).1⟩
  refine ⟨(integrable_and_bayesRisk_bayesGaussianSampleMean hn hc).1, fun δ hint ↦ ?_⟩
  have hnonneg (δ' : GaussianSampleL2Estimator n v) (θ : ℝ) :
      0 ≤ gaussianSampleRisk n v (fun t a ↦ (a - t) ^ 2) δ'.val θ :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hBayes_nonneg (δ' : GaussianSampleL2Estimator n v) :
      0 ≤ ∫ θ, gaussianSampleRisk n v (fun t a ↦ (a - t) ^ 2) δ'.val θ ∂gaussianReal 0 c :=
    integral_nonneg (hnonneg δ')
  rw [← ENNReal.ofReal_le_ofReal_iff (hBayes_nonneg δ)]
  have h_lint_eq (δ' : GaussianSampleL2Estimator n v)
      (hδ'_int : Integrable (fun θ ↦ gaussianSampleRisk n v (fun t a ↦ (a - t) ^ 2) δ'.val θ)
        (gaussianReal 0 c)) :
      ENNReal.ofReal (∫ θ, gaussianSampleRisk n v (fun t a ↦ (a - t) ^ 2) δ'.val θ
          ∂gaussianReal 0 c) =
        ∫⁻ x : Fin n → ℝ,
          ENNReal.ofReal (gaussianSampleMarginalDensity n c v x *
            ((δ'.val x - ((n : ℝ) * c / (n * c + v)) * gaussianSampleMean x) ^ 2 +
              (((n / v + c⁻¹)⁻¹ : ℝ≥0) : ℝ))) ∂volume := by
    have hpdf_nonneg (θ : ℝ) (x : Fin n → ℝ) : 0 ≤ ∏ i : Fin n, gaussianPDFReal θ v (x i) :=
      Finset.prod_nonneg fun i _ ↦ gaussianPDFReal_nonneg θ v (x i)
    have hmeas_prod (θ : ℝ) :
        Measurable fun x : Fin n → ℝ ↦ ∏ i : Fin n, gaussianPDFReal θ v (x i) :=
      Finset.measurable_prod _ fun i _ ↦
        (measurable_gaussianPDFReal θ v).comp (measurable_pi_apply i)
    have hR_ofReal (θ : ℝ) :
        ENNReal.ofReal (gaussianSampleRisk n v (fun t a ↦ (a - t) ^ 2) δ'.val θ) =
          ∫⁻ x : Fin n → ℝ,
            ENNReal.ofReal ((∏ i : Fin n, gaussianPDFReal θ v (x i)) * (δ'.val x - θ) ^ 2)
              ∂volume := by
      rw [gaussianSampleRisk, ofReal_integral_eq_lintegral_ofReal (δ'.property.2 θ)
        (ae_of_all _ fun _ ↦ sq_nonneg _), gaussianSampleMeasure_eq_withDensity n θ hv]
      exact lintegral_withDensity_ofReal_mul (hmeas_prod θ)
        ((δ'.property.1.sub measurable_const).pow_const 2) (hpdf_nonneg θ)
    have hmeas_F :
        Measurable (Function.uncurry fun θ (x : Fin n → ℝ) ↦
          ENNReal.ofReal (gaussianPDFReal 0 c θ *
            (∏ i : Fin n, gaussianPDFReal θ v (x i)) * (δ'.val x - θ) ^ 2)) := by
      have hδ'_m : Measurable δ'.val := δ'.property.1
      have h1 : Measurable fun p : ℝ × (Fin n → ℝ) ↦ gaussianPDFReal 0 c p.1 :=
        (measurable_gaussianPDFReal 0 c).comp measurable_fst
      have h2 : Measurable fun p : ℝ × (Fin n → ℝ) ↦
          ∏ i : Fin n, gaussianPDFReal p.1 v (p.2 i) :=
        Finset.measurable_prod _ fun i _ ↦ measurable_uncurry_gaussianPDFReal.comp
          (measurable_fst.prodMk
            (measurable_const.prodMk ((measurable_pi_apply i).comp measurable_snd)))
      have h3 : Measurable fun p : ℝ × (Fin n → ℝ) ↦ (δ'.val p.2 - p.1) ^ 2 :=
        ((hδ'_m.comp measurable_snd).sub measurable_fst).pow_const 2
      exact ((h1.mul h2).mul h3).ennreal_ofReal
    calc
      ENNReal.ofReal (∫ θ, gaussianSampleRisk n v (fun t a ↦ (a - t) ^ 2) δ'.val θ
          ∂gaussianReal 0 c)
          = ∫⁻ θ, ENNReal.ofReal (gaussianSampleRisk n v (fun t a ↦ (a - t) ^ 2) δ'.val θ)
              ∂gaussianReal 0 c :=
            ofReal_integral_eq_lintegral_ofReal hδ'_int (ae_of_all _ (hnonneg δ'))
      _ = ∫⁻ θ, ENNReal.ofReal (gaussianPDFReal 0 c θ *
            gaussianSampleRisk n v (fun t a ↦ (a - t) ^ 2) δ'.val θ) ∂volume := by
          rw [gaussianReal_of_var_ne_zero 0 hc, gaussianPDF_def]
          exact lintegral_withDensity_ofReal_mul (measurable_gaussianPDFReal 0 c)
            (continuous_gaussianSampleRisk_sq hn hv δ').measurable (gaussianPDFReal_nonneg 0 c)
      _ = ∫⁻ θ, ∫⁻ x : Fin n → ℝ,
            ENNReal.ofReal (gaussianPDFReal 0 c θ *
              (∏ i : Fin n, gaussianPDFReal θ v (x i)) * (δ'.val x - θ) ^ 2) ∂volume ∂volume := by
          refine lintegral_congr_ae (ae_of_all _ fun θ ↦ ?_)
          dsimp only
          have hm1 : Measurable fun x : Fin n → ℝ ↦
              (∏ i : Fin n, gaussianPDFReal θ v (x i)) * (δ'.val x - θ) ^ 2 :=
            (hmeas_prod θ).mul ((δ'.property.1.sub measurable_const).pow_const 2)
          rw [ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 c θ), hR_ofReal θ,
            lintegral_ofReal_const_mul (gaussianPDFReal_nonneg 0 c θ) hm1]
          simp_rw [mul_assoc]
      _ = ∫⁻ x : Fin n → ℝ, ∫⁻ θ,
            ENNReal.ofReal (gaussianPDFReal 0 c θ *
              (∏ i : Fin n, gaussianPDFReal θ v (x i)) * (δ'.val x - θ) ^ 2) ∂volume ∂volume :=
          lintegral_lintegral_swap hmeas_F.aemeasurable
      _ = ∫⁻ x : Fin n → ℝ,
            ENNReal.ofReal (gaussianSampleMarginalDensity n c v x *
              ((δ'.val x - ((n : ℝ) * c / (n * c + v)) * gaussianSampleMean x) ^ 2 +
                (((n / v + c⁻¹)⁻¹ : ℝ≥0) : ℝ))) ∂volume := by
          refine lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)
          dsimp only
          set μ_x : ℝ := ((n : ℝ) * c / (n * c + v)) * gaussianSampleMean x
          set τ : ℝ≥0 := (n / v + c⁻¹)⁻¹
          have hτ_ne : τ ≠ 0 := inv_ne_zero (add_pos_of_nonneg_of_pos bot_le
            (inv_pos.mpr (pos_iff_ne_zero.mpr hc))).ne'
          have hm_pos : 0 < gaussianSampleMarginalDensity n c v x :=
            gaussianSampleMarginalDensity_pos n hc hv x
          have h_inner :
              (∫⁻ θ, ENNReal.ofReal (gaussianPDFReal 0 c θ *
                  (∏ i : Fin n, gaussianPDFReal θ v (x i)) * (δ'.val x - θ) ^ 2) ∂volume) =
                ENNReal.ofReal (gaussianSampleMarginalDensity n c v x) *
                  ∫⁻ θ, ENNReal.ofReal ((δ'.val x - θ) ^ 2) ∂gaussianReal μ_x τ := by
            have hm_sq : Measurable fun θ : ℝ ↦ (δ'.val x - θ) ^ 2 :=
              (measurable_const.sub measurable_id).pow_const 2
            have hm_mul : Measurable fun θ : ℝ ↦
                gaussianPDFReal μ_x τ θ * (δ'.val x - θ) ^ 2 :=
              (measurable_gaussianPDFReal μ_x τ).mul hm_sq
            rw [gaussianReal_of_var_ne_zero μ_x hτ_ne, gaussianPDF_def,
              lintegral_withDensity_ofReal_mul (measurable_gaussianPDFReal μ_x τ)
                hm_sq (gaussianPDFReal_nonneg μ_x τ),
              lintegral_ofReal_const_mul hm_pos.le hm_mul]
            refine lintegral_congr_ae (ae_of_all _ fun θ ↦ ?_)
            dsimp only [μ_x, τ]
            rw [← mul_assoc, ← gaussianPDFReal_mul_prod_gaussianPDFReal hn hc hv x θ]
          rw [h_inner, lintegral_ofReal_sub_sq_gaussianReal (δ'.val x) μ_x τ,
            ← ENNReal.ofReal_mul hm_pos.le]
  rw [h_lint_eq δ_b (integrable_and_bayesRisk_bayesGaussianSampleMean hn hc).1,
    h_lint_eq δ hint]
  refine lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal ?_
  have hm_pos : 0 < gaussianSampleMarginalDensity n c v x :=
    gaussianSampleMarginalDensity_pos n hc hv x
  refine mul_le_mul_of_nonneg_left ?_ hm_pos.le
  have hzero : δ_b.val x - ((n : ℝ) * c / (n * c + v)) * gaussianSampleMean x = 0 := by
    simp [δ_b, bayesGaussianSampleMean]
  rw [hzero, zero_pow (by norm_num : 2 ≠ 0), zero_add]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- **Admissibility of the Univariate Gaussian Sample Mean** (Wasserman, Theorem 12.20):
For `n ≥ 1` i.i.d. observations `X₁, …, Xₙ ~ N(θ, v)`, the sample mean `X̄` is admissible among
measurable `L²` estimators under squared-error loss. -/
theorem gaussianSampleMean_isAdmissible_sqError {n : ℕ} (hn : 0 < n) (v : ℝ≥0) :
    TauCeti.IsAdmissibleRisk
      (fun (δ : GaussianSampleL2Estimator n v) θ ↦
        gaussianSampleRisk n v (fun t a ↦ (a - t) ^ 2) δ.val θ)
      ⟨gaussianSampleMean, measurable_gaussianSampleMean,
        integrable_sq_gaussianSampleMean hn v⟩ := by
  rcases eq_or_ne v 0 with rfl | hv
  · rw [TauCeti.isAdmissibleRisk_iff]
    rintro ⟨δ, hle, θ, hlt⟩
    have h0 : gaussianSampleRisk n 0 (fun t a ↦ (a - t) ^ 2) gaussianSampleMean θ = 0 := by
      simpa using gaussianSampleRisk_gaussianSampleMean_sq hn θ 0
    have hnonneg : 0 ≤ gaussianSampleRisk n 0 (fun t a ↦ (a - t) ^ 2) δ.val θ :=
      integral_nonneg fun _ ↦ sq_nonneg _
    linarith
  · let R : GaussianSampleL2Estimator n v → ℝ → ℝ :=
      fun δ θ ↦ gaussianSampleRisk n v (fun t a ↦ (a - t) ^ 2) δ.val θ
    let δ₀ : GaussianSampleL2Estimator n v :=
      ⟨gaussianSampleMean, measurable_gaussianSampleMean, integrable_sq_gaussianSampleMean hn v⟩
    let δₙ : ℕ → GaussianSampleL2Estimator n v := fun m ↦
      ⟨bayesGaussianSampleMean n (m + 1 : ℝ≥0) v,
        measurable_bayesGaussianSampleMean n (m + 1 : ℝ≥0) v,
        fun θ ↦ (integrable_and_risk_bayesGaussianSampleMean hn (m + 1 : ℝ≥0) v θ).1⟩
    have hbayes : ∀ m, TauCeti.IsBayesRule R (rescaledGaussianPrior m) (δₙ m) := fun m ↦ by
      set α : ℝ := √(2 * Real.pi * ((m + 1 : ℕ) : ℝ))
      have hα : 0 < α := by positivity
      have hb := isBayesRule_bayesGaussianSampleMean hn (c := (m + 1 : ℝ≥0))
        (by simp) hv
      refine ⟨?_, fun δ' hδ' ↦ ?_⟩
      · rw [rescaledGaussianPrior, integrable_smul_measure
          (ENNReal.ofReal_pos.mpr hα).ne' ENNReal.ofReal_ne_top]
        exact hb.integrable
      · rw [rescaledGaussianPrior, integrable_smul_measure
          (ENNReal.ofReal_pos.mpr hα).ne' ENNReal.ofReal_ne_top] at hδ'
        rw [rescaledGaussianPrior, integral_smul_measure, integral_smul_measure,
          ENNReal.toReal_ofReal hα.le, smul_eq_mul, smul_eq_mul]
        exact mul_le_mul_of_nonneg_left (hb.integral_le δ' hδ') hα.le
    have hint : ∀ m δ, R δ ≤ R δ₀ → Integrable (R δ) (rescaledGaussianPrior m) := by
      intro m δ hle
      have : IsFiniteMeasure (rescaledGaussianPrior m) :=
        ⟨by simp [rescaledGaussianPrior]⟩
      refine Integrable.of_bound (continuous_gaussianSampleRisk_sq hn hv δ).aestronglyMeasurable
        ((v : ℝ) / n) (ae_of_all _ fun θ ↦ ?_)
      have hR_nonneg : 0 ≤ R δ θ := integral_nonneg fun _ ↦ sq_nonneg _
      rw [Real.norm_of_nonneg hR_nonneg]
      exact (hle θ).trans_eq (gaussianSampleRisk_gaussianSampleMean_sq hn θ v)
    have hlim : Tendsto (fun m ↦ ∫ θ, R δ₀ θ ∂rescaledGaussianPrior m -
        ∫ θ, R (δₙ m) θ ∂rescaledGaussianPrior m) atTop (𝓝 0) := by
      have h_eq (m : ℕ) :
          ∫ θ, R δ₀ θ ∂rescaledGaussianPrior m - ∫ θ, R (δₙ m) θ ∂rescaledGaussianPrior m =
            √(2 * Real.pi * ((m : ℝ) + 1)) * (v : ℝ) ^ 2 /
              ((n : ℝ) * ((n : ℝ) * ((m : ℝ) + 1) + v)) := by
        set α : ℝ := √(2 * Real.pi * ((m + 1 : ℕ) : ℝ))
        have hα : 0 < α := by positivity
        have hR0 : ∫ θ, R δ₀ θ ∂gaussianReal 0 (m + 1 : ℝ≥0) = (v : ℝ) / n := by
          simp_rw [R, δ₀, gaussianSampleRisk_gaussianSampleMean_sq hn _ v]
          simp
        have hRm := (integrable_and_bayesRisk_bayesGaussianSampleMean hn
          (c := (m + 1 : ℝ≥0)) (v := v) (by simp)).2
        rw [rescaledGaussianPrior, integral_smul_measure, integral_smul_measure,
          ENNReal.toReal_ofReal hα.le, smul_eq_mul, smul_eq_mul, hR0, hRm]
        have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
        have hm' : (m : ℝ) + 1 ≠ 0 := by positivity
        have hden : (n : ℝ) * ((m : ℝ) + 1) + v ≠ 0 := by positivity
        have hα_eq : α = √(2 * Real.pi * ((m : ℝ) + 1)) := by push_cast [α]; rfl
        rw [hα_eq]
        push_cast
        field_simp [hn', hm', hden]
        ring
      simp_rw [h_eq]
      have hbound_zero :
          Tendsto (fun m : ℕ ↦ (√(2 * Real.pi) * (v : ℝ) ^ 2 / (n : ℝ) ^ 2) /
            √((m : ℝ) + 1)) atTop (𝓝 0) := by
        have hsqrt_top : Tendsto (fun m : ℕ ↦ √((m : ℝ) + 1)) atTop atTop :=
          Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using tendsto_const_nhds.div_atTop hsqrt_top
      refine squeeze_zero (fun m ↦ by positivity) (fun m ↦ ?_) hbound_zero
      have hpos_m : 0 < (m : ℝ) + 1 := by positivity
      have hsqrt_eq : √(2 * Real.pi * ((m : ℝ) + 1)) = √(2 * Real.pi) * √((m : ℝ) + 1) :=
        Real.sqrt_mul (by positivity) _
      have hle_den : (n : ℝ) * ((n : ℝ) * ((m : ℝ) + 1)) ≤
          (n : ℝ) * ((n : ℝ) * ((m : ℝ) + 1) + v) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) n, v.coe_nonneg]
      have hnum_nonneg : 0 ≤ √(2 * Real.pi * ((m : ℝ) + 1)) * (v : ℝ) ^ 2 := by positivity
      calc
        √(2 * Real.pi * ((m : ℝ) + 1)) * (v : ℝ) ^ 2 /
            ((n : ℝ) * ((n : ℝ) * ((m : ℝ) + 1) + v))
            ≤ √(2 * Real.pi * ((m : ℝ) + 1)) * (v : ℝ) ^ 2 /
              ((n : ℝ) * ((n : ℝ) * ((m : ℝ) + 1))) :=
          div_le_div_of_nonneg_left hnum_nonneg (by positivity) hle_den
        _ = (√(2 * Real.pi) * (v : ℝ) ^ 2 / (n : ℝ) ^ 2) / √((m : ℝ) + 1) := by
          rw [hsqrt_eq]
          have hsq_ne : √((m : ℝ) + 1) ≠ 0 := by positivity
          have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
          field_simp [hn', hsq_ne]
          rw [Real.sq_sqrt hpos_m.le]
    exact TauCeti.isAdmissibleRisk_of_blyth_of_dominating R δ₀
      (fun δ _ ↦ ((continuous_gaussianSampleRisk_sq hn hv δ₀).sub
        (continuous_gaussianSampleRisk_sq hn hv δ)).lowerSemicontinuous)
      rescaledGaussianPrior δₙ hbayes hint
      (fun _ hU hUne ↦
        let ⟨c, hc, hm⟩ := rescaledGaussianPrior_open_pos hU hUne
        ⟨c, hc, Eventually.of_forall hm⟩)
      hlim

private noncomputable def toSample1DEstimator {v : ℝ≥0} {L : ℝ → ℝ → ℝ}
    (δ : Gaussian1DLossEstimator v L) : GaussianSampleLossEstimator 1 v L :=
  ⟨fun x ↦ δ.val (MeasurableEquiv.funUnique (Fin 1) ℝ x),
    δ.property.1.comp (MeasurableEquiv.funUnique (Fin 1) ℝ).measurable,
    fun θ ↦ by
      have hmp : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ)
          (gaussianSampleMeasure 1 θ v) (gaussianReal θ v) :=
        measurePreserving_funUnique (gaussianReal θ v) (Fin 1)
      exact (hmp.integrable_comp_emb
        (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding).mpr (δ.property.2 θ)⟩

private lemma gaussianSampleRisk_toSample1DEstimator {v : ℝ≥0} {L : ℝ → ℝ → ℝ}
    (δ : Gaussian1DLossEstimator v L) (θ : ℝ) :
    gaussianSampleRisk 1 v L (toSample1DEstimator δ).val θ =
      gaussian1DRisk v L δ.val θ := by
  have hmp : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ)
      (gaussianSampleMeasure 1 θ v) (gaussianReal θ v) :=
    measurePreserving_funUnique (gaussianReal θ v) (Fin 1)
  exact hmp.integral_comp (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding
    (fun y ↦ L θ (δ.val y))

private lemma toSample1DEstimator_id {v : ℝ≥0} {L : ℝ → ℝ → ℝ}
    (hL : ∀ θ, Integrable (fun x ↦ L θ (id x)) (gaussianReal θ v)) :
    (toSample1DEstimator (v := v) (L := L) ⟨id, measurable_id, hL⟩).val =
      gaussianSampleMean (n := 1) := by
  ext x
  simp [toSample1DEstimator, gaussianSampleMean]

/-- **Admissibility of the 1D Gaussian MLE** (Wasserman, Theorem 12.20, `n = 1`):
for a single observation `X ~ N(θ, v)`, the identity estimator `id` is admissible among
measurable `L²` estimators under squared-error loss. -/
theorem gaussian1D_id_isAdmissible_sqError (v : ℝ≥0) :
    TauCeti.IsAdmissibleRisk
      (fun (δ : Gaussian1DL2Estimator v) θ ↦
        gaussian1DRisk v (fun t a ↦ (a - t) ^ 2) δ.val θ)
      ⟨id, measurable_id, integrable_sq_gaussian1D_id v⟩ := by
  rw [TauCeti.isAdmissibleRisk_iff]
  rintro ⟨δ, hle, θ₁, hlt⟩
  let δ_id : Gaussian1DL2Estimator v := ⟨id, measurable_id, integrable_sq_gaussian1D_id v⟩
  let δ₀ : GaussianSampleL2Estimator 1 v :=
    ⟨gaussianSampleMean, measurable_gaussianSampleMean,
      integrable_sq_gaussianSampleMean Nat.one_pos v⟩
  have heq0 (θ : ℝ) :
      gaussianSampleRisk 1 v (fun t a ↦ (a - t) ^ 2) δ₀.val θ =
        gaussian1DRisk v (fun t a ↦ (a - t) ^ 2) δ_id.val θ := by
    have h := gaussianSampleRisk_toSample1DEstimator δ_id θ
    rw [toSample1DEstimator_id (integrable_sq_gaussian1D_id v)] at h
    exact h
  have hle' : (fun θ ↦ gaussianSampleRisk 1 v (fun t a ↦ (a - t) ^ 2)
        (toSample1DEstimator δ).val θ) ≤
      (fun θ ↦ gaussianSampleRisk 1 v (fun t a ↦ (a - t) ^ 2) δ₀.val θ) := by
    intro θ
    dsimp only
    rw [gaussianSampleRisk_toSample1DEstimator δ θ, heq0 θ]
    exact hle θ
  have heq := (gaussianSampleMean_isAdmissible_sqError Nat.one_pos v).eq_of_le hle'
  have hθ := congrFun heq θ₁
  rw [gaussianSampleRisk_toSample1DEstimator δ θ₁, heq0 θ₁] at hθ
  exact hlt.ne hθ

/-! ### Minimaxity of the Sample Mean under Squared Error (Theorem 12.22) -/

/-- **Minimaxity of the Univariate Gaussian Sample Mean under Squared Error**
(Wasserman, Theorem 12.22): for `n ≥ 1` i.i.d. observations `X ~ N(θ, v)^{⊗ n}`, the sample
mean `X̄` is minimax among measurable `L²` estimators under squared-error loss. -/
theorem gaussianSampleMean_isMinimax_sqError {n : ℕ} (hn : 0 < n) (v : ℝ≥0) :
    TauCeti.IsMinimaxRule
      (fun (δ : GaussianSampleL2Estimator n v) θ ↦
        gaussianSampleRisk n v (fun t a ↦ (a - t) ^ 2) δ.val θ)
      ⟨gaussianSampleMean, measurable_gaussianSampleMean,
        integrable_sq_gaussianSampleMean hn v⟩ :=
  isMinimaxRule_of_isAdmissible_const_risk
    ⟨(v : ℝ) / n, fun θ ↦ gaussianSampleRisk_gaussianSampleMean_sq hn θ v⟩
    (gaussianSampleMean_isAdmissible_sqError hn v)

/-- **Minimaxity of the 1D Gaussian MLE under Squared Error** (Wasserman, Theorem 12.22,
`n = 1`): for `X ~ N(θ, v)`, the identity estimator `id` is minimax among measurable `L²`
estimators under squared-error loss. -/
theorem gaussian1D_id_isMinimax_sqError (v : ℝ≥0) :
    TauCeti.IsMinimaxRule
      (fun (δ : Gaussian1DL2Estimator v) θ ↦
        gaussian1DRisk v (fun t a ↦ (a - t) ^ 2) δ.val θ)
      ⟨id, measurable_id, integrable_sq_gaussian1D_id v⟩ := by
  let δ_id : Gaussian1DL2Estimator v := ⟨id, measurable_id, integrable_sq_gaussian1D_id v⟩
  have hconst : ∃ c : ℝ, ∀ θ, gaussian1DRisk v (fun t a ↦ (a - t) ^ 2) δ_id.val θ = c := by
    refine ⟨(v : ℝ), fun θ ↦ ?_⟩
    rw [← gaussianSampleRisk_toSample1DEstimator δ_id θ,
      toSample1DEstimator_id (integrable_sq_gaussian1D_id v),
      gaussianSampleRisk_gaussianSampleMean_sq Nat.one_pos θ v]
    simp
  exact isMinimaxRule_of_isAdmissible_const_risk hconst (gaussian1D_id_isAdmissible_sqError v)

/-! ### Minimaxity under Convex Even Loss via Limiting Bayes (Theorem 12.14) -/

/-- **Minimaxity via Limiting Bayes Priors** (Wasserman, Theorem 12.14 abstract principle):
if `δ₀` has constant risk `C`, and `π m` is a sequence of probability priors whose Bayes risks
for every bounded-risk estimator `δ` are bounded below by `r m` with `r m → C`, then `δ₀` is
minimax. -/
theorem isMinimaxRule_of_limiting_bayes {D Θ : Type*} [MeasurableSpace Θ]
    {R : D → Θ → ℝ} {δ₀ : D} {C : ℝ} (hconst : ∀ θ, R δ₀ θ = C)
    (π : ℕ → Measure Θ) [∀ m, IsProbabilityMeasure (π m)]
    (r : ℕ → ℝ)
    (hint : ∀ m δ, BddAbove (range (R δ)) → Integrable (R δ) (π m))
    (hr : ∀ m δ, BddAbove (range (R δ)) → r m ≤ bayesRisk R (π m) δ)
    (hlim : Tendsto r atTop (𝓝 C)) :
    TauCeti.IsMinimaxRule R δ₀ := by
  have : Nonempty Θ := nonempty_of_isProbabilityMeasure (π 0)
  refine ⟨⟨C, forall_mem_range.mpr fun θ ↦ (hconst θ).le⟩, fun δ hb ↦ ?_⟩
  have hsup : ⨆ θ, R δ₀ θ = C := by
    have : R δ₀ = fun _ ↦ C := funext hconst
    rw [this, ciSup_const]
  rw [hsup]
  refine le_of_tendsto hlim (Eventually.of_forall fun m ↦ ?_)
  have hmono : bayesRisk R (π m) δ ≤ ⨆ θ, R δ θ := by
    have havg : ∫ θ, R δ θ ∂π m ≤ ∫ _, ⨆ t, R δ t ∂π m :=
      integral_mono (hint m δ hb) (integrable_const _) (le_ciSup hb)
    simpa [bayesRisk] using havg
  exact (hr m δ hb).trans hmono

private lemma lintegral_location_convex_even_ge {ℓ : ℝ → ℝ}
    (heven : ∀ u, ℓ (-u) = ℓ u) (hconv : ConvexOn ℝ Set.univ ℓ) (hnonneg : ∀ u, 0 ≤ ℓ u)
    (a μ : ℝ) (τ : ℝ≥0) :
    ∫⁻ z, ENNReal.ofReal (ℓ z) ∂gaussianReal 0 τ ≤
      ∫⁻ θ, ENNReal.ofReal (ℓ (a - θ)) ∂gaussianReal μ τ := by
  have hℓ_cont : Continuous ℓ := continuousOn_univ.mp (hconv.continuousOn isOpen_univ)
  have hℓ_meas : Measurable ℓ := hℓ_cont.measurable
  have hmap_sub : (gaussianReal μ τ).map (fun θ ↦ θ - μ) = gaussianReal 0 τ := by
    simpa only [sub_self] using gaussianReal_map_sub_const (μ := μ) (v := τ) μ
  have h1 : ∫⁻ θ, ENNReal.ofReal (ℓ (a - θ)) ∂gaussianReal μ τ =
      ∫⁻ z, ENNReal.ofReal (ℓ (a - μ - z)) ∂gaussianReal 0 τ := by
    rw [← hmap_sub, lintegral_map (by fun_prop) (by fun_prop)]
    refine lintegral_congr_ae (ae_of_all _ fun θ ↦ ?_)
    ring_nf
  have hmap_neg : (gaussianReal 0 τ).map (fun z ↦ -z) = gaussianReal 0 τ := by
    simpa using gaussianReal_map_neg (μ := 0) (v := τ)
  have h2 : ∫⁻ z, ENNReal.ofReal (ℓ (a - μ + z)) ∂gaussianReal 0 τ =
      ∫⁻ z, ENNReal.ofReal (ℓ (a - μ - z)) ∂gaussianReal 0 τ := by
    conv_rhs => rw [← hmap_neg, lintegral_map (by fun_prop) (by fun_prop)]
    refine lintegral_congr_ae (ae_of_all _ fun z ↦ ?_)
    simp [sub_eq_add_neg]
  rw [h1]
  have hpt (z : ℝ) :
      ENNReal.ofReal (ℓ z) ≤
        ENNReal.ofReal (1 / 2) * ENNReal.ofReal (ℓ (a - μ - z)) +
          ENNReal.ofReal (1 / 2) * ENNReal.ofReal (ℓ (a - μ + z)) := by
    have hmid : z = (1 / 2 : ℝ) • (z - (a - μ)) + (1 / 2 : ℝ) • (a - μ + z) := by
      simp only [smul_eq_mul]
      ring
    have hcv : ℓ ((1 / 2 : ℝ) • (z - (a - μ)) + (1 / 2 : ℝ) • (a - μ + z)) ≤
        (1 / 2 : ℝ) • ℓ (z - (a - μ)) + (1 / 2 : ℝ) • ℓ (a - μ + z) :=
      hconv.2 (Set.mem_univ (z - (a - μ))) (Set.mem_univ (a - μ + z))
        (by norm_num) (by norm_num) (by norm_num)
    rw [← hmid] at hcv
    have hev : ℓ (z - (a - μ)) = ℓ (a - μ - z) := by
      rw [← heven]
      congr 1
      ring
    rw [hev, smul_eq_mul, smul_eq_mul] at hcv
    calc
      ENNReal.ofReal (ℓ z)
          ≤ ENNReal.ofReal ((1 / 2 : ℝ) * ℓ (a - μ - z) + (1 / 2 : ℝ) * ℓ (a - μ + z)) :=
        ENNReal.ofReal_le_ofReal hcv
      _ = ENNReal.ofReal (1 / 2) * ENNReal.ofReal (ℓ (a - μ - z)) +
            ENNReal.ofReal (1 / 2) * ENNReal.ofReal (ℓ (a - μ + z)) := by
          rw [ENNReal.ofReal_add (mul_nonneg (by norm_num) (hnonneg _))
            (mul_nonneg (by norm_num) (hnonneg _)),
            ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num)]
  calc
    ∫⁻ z, ENNReal.ofReal (ℓ z) ∂gaussianReal 0 τ
        ≤ ∫⁻ z, (ENNReal.ofReal (1 / 2) * ENNReal.ofReal (ℓ (a - μ - z)) +
            ENNReal.ofReal (1 / 2) * ENNReal.ofReal (ℓ (a - μ + z))) ∂gaussianReal 0 τ :=
      lintegral_mono hpt
    _ = ENNReal.ofReal (1 / 2) * (∫⁻ z, ENNReal.ofReal (ℓ (a - μ - z)) ∂gaussianReal 0 τ) +
          ENNReal.ofReal (1 / 2) * (∫⁻ z, ENNReal.ofReal (ℓ (a - μ + z)) ∂gaussianReal 0 τ) := by
        rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop),
          lintegral_const_mul _ (by fun_prop)]
    _ = (ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2)) *
          ∫⁻ z, ENNReal.ofReal (ℓ (a - μ - z)) ∂gaussianReal 0 τ := by
        rw [h2, ← add_mul]
    _ = ∫⁻ z, ENNReal.ofReal (ℓ (a - μ - z)) ∂gaussianReal 0 τ := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
          show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, ENNReal.ofReal_one, one_mul]

private lemma integrable_location_risk_of_bddAbove {n : ℕ} (v : ℝ≥0) {ℓ : ℝ → ℝ}
    (hconv : ConvexOn ℝ Set.univ ℓ) (hnonneg : ∀ u, 0 ≤ ℓ u)
    (δ : GaussianSampleLossEstimator n v (fun θ a ↦ ℓ (a - θ)))
    (hb : BddAbove (range fun θ ↦ gaussianSampleRisk n v (fun t a ↦ ℓ (a - t)) δ.val θ))
    (π : Measure ℝ) [IsProbabilityMeasure π] :
    Integrable (fun θ ↦ gaussianSampleRisk n v (fun t a ↦ ℓ (a - t)) δ.val θ) π := by
  have hℓ_cont : Continuous ℓ := continuousOn_univ.mp (hconv.continuousOn isOpen_univ)
  have hℓ_meas : Measurable ℓ := hℓ_cont.measurable
  have hδ_meas : Measurable δ.val := δ.property.1
  have hmeas_R : Measurable fun θ ↦ gaussianSampleRisk n v (fun t a ↦ ℓ (a - t)) δ.val θ := by
    rcases eq_or_ne v 0 with rfl | hv
    · have hfn : (fun θ ↦ gaussianSampleRisk n 0 (fun t a ↦ ℓ (a - t)) δ.val θ) =
          fun θ ↦ ℓ (δ.val (fun _ : Fin n ↦ θ) - θ) := by
        ext θ
        simp [gaussianSampleRisk, gaussianSampleMeasure_zero_var]
      rw [hfn]
      have hconst_fn : Measurable fun θ : ℝ ↦ (fun _ : Fin n ↦ θ) :=
        measurable_pi_iff.mpr fun _ ↦ measurable_id
      exact hℓ_meas.comp ((hδ_meas.comp hconst_fn).sub measurable_id)
    · have hmeas_prod (θ : ℝ) :
          Measurable fun x : Fin n → ℝ ↦ ∏ i : Fin n, gaussianPDFReal θ v (x i) :=
        Finset.measurable_prod _ fun i _ ↦
          (measurable_gaussianPDFReal θ v).comp (measurable_pi_apply i)
      have hfn : (fun θ ↦ gaussianSampleRisk n v (fun t a ↦ ℓ (a - t)) δ.val θ) =
          fun θ ↦ (∫⁻ x : Fin n → ℝ, ENNReal.ofReal
            ((∏ i : Fin n, gaussianPDFReal θ v (x i)) * ℓ (δ.val x - θ)) ∂volume).toReal := by
        ext θ
        have hpos : 0 ≤ gaussianSampleRisk n v (fun t a ↦ ℓ (a - t)) δ.val θ :=
          integral_nonneg fun _ ↦ hnonneg _
        have hofReal :
            ENNReal.ofReal (gaussianSampleRisk n v (fun t a ↦ ℓ (a - t)) δ.val θ) =
              ∫⁻ x : Fin n → ℝ, ENNReal.ofReal
                ((∏ i : Fin n, gaussianPDFReal θ v (x i)) * ℓ (δ.val x - θ)) ∂volume := by
          rw [gaussianSampleRisk, ofReal_integral_eq_lintegral_ofReal (δ.property.2 θ)
            (ae_of_all _ fun _ ↦ hnonneg _), gaussianSampleMeasure_eq_withDensity n θ hv]
          exact lintegral_withDensity_ofReal_mul (hmeas_prod θ)
            (hℓ_meas.comp (hδ_meas.sub measurable_const))
            (fun x ↦ Finset.prod_nonneg fun i _ ↦ gaussianPDFReal_nonneg θ v (x i))
        rw [← hofReal, ENNReal.toReal_ofReal hpos]
      rw [hfn]
      have hprod_meas : Measurable (Function.uncurry fun θ (x : Fin n → ℝ) ↦
          ENNReal.ofReal ((∏ i : Fin n, gaussianPDFReal θ v (x i)) * ℓ (δ.val x - θ))) := by
        have hp : Measurable fun p : ℝ × (Fin n → ℝ) ↦
            ∏ i : Fin n, gaussianPDFReal p.1 v (p.2 i) :=
          Finset.measurable_prod _ fun i _ ↦ measurable_uncurry_gaussianPDFReal.comp
            (measurable_fst.prodMk
              (measurable_const.prodMk ((measurable_pi_apply i).comp measurable_snd)))
        have hl : Measurable fun p : ℝ × (Fin n → ℝ) ↦ ℓ (δ.val p.2 - p.1) :=
          hℓ_meas.comp ((hδ_meas.comp measurable_snd).sub measurable_fst)
        exact (hp.mul hl).ennreal_ofReal
      exact (Measurable.lintegral_prod_right' hprod_meas).ennreal_toReal
  obtain ⟨M, hM⟩ := hb
  refine Integrable.of_bound hmeas_R.aestronglyMeasurable M (ae_of_all _ fun θ ↦ ?_)
  have hnonneg_R : 0 ≤ gaussianSampleRisk n v (fun t a ↦ ℓ (a - t)) δ.val θ :=
    integral_nonneg fun _ ↦ hnonneg _
  rw [Real.norm_of_nonneg hnonneg_R]
  exact hM (mem_range_self θ)

/-- **Minimaxity of the Univariate Gaussian Sample Mean under Convex Even Loss**
(Wasserman, Theorem 12.14): for `n ≥ 1` i.i.d. observations `X ~ N(θ, v)^{⊗ n}` and any
even, convex, nonnegative loss `ℓ` with `ℓ ∈ L¹(N(0, v / n))`, the sample mean `X̄` is minimax
under `L(θ, a) = ℓ(a - θ)`. -/
theorem gaussianSampleMean_isMinimax_convex_even_loss {n : ℕ} (hn : 0 < n) (v : ℝ≥0)
    {ℓ : ℝ → ℝ} (heven : ∀ u, ℓ (-u) = ℓ u) (hconv : ConvexOn ℝ Set.univ ℓ)
    (hnonneg : ∀ u, 0 ≤ ℓ u) (hint : Integrable ℓ (gaussianReal 0 ((n : ℝ≥0)⁻¹ * v))) :
    TauCeti.IsMinimaxRule
      (fun (δ : GaussianSampleLossEstimator n v (fun θ a ↦ ℓ (a - θ))) θ ↦
        gaussianSampleRisk n v (fun t a ↦ ℓ (a - t)) δ.val θ)
      ⟨gaussianSampleMean, measurable_gaussianSampleMean,
        integrable_location_gaussianSampleMean hn v hint⟩ := by
  have hℓ_cont : Continuous ℓ := continuousOn_univ.mp (hconv.continuousOn isOpen_univ)
  have hℓ_meas : Measurable ℓ := hℓ_cont.measurable
  let δ₀ : GaussianSampleLossEstimator n v (fun θ a ↦ ℓ (a - θ)) :=
    ⟨gaussianSampleMean, measurable_gaussianSampleMean,
      integrable_location_gaussianSampleMean hn v hint⟩
  let R : GaussianSampleLossEstimator n v (fun θ a ↦ ℓ (a - θ)) → ℝ → ℝ :=
    fun δ θ ↦ gaussianSampleRisk n v (fun t a ↦ ℓ (a - t)) δ.val θ
  have hconst (θ : ℝ) : R δ₀ θ = ∫ u, ℓ u ∂gaussianReal 0 ((n : ℝ≥0)⁻¹ * v) :=
    gaussianSampleRisk_gaussianSampleMean_location hn θ v hint.aestronglyMeasurable
  rcases eq_or_ne v 0 with rfl | hv
  · have hmin0 (u : ℝ) : ℓ 0 ≤ ℓ u := by
      have hmid : (0 : ℝ) = (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • (-u) := by simp
      have hcv : ℓ ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • (-u)) ≤
          (1 / 2 : ℝ) • ℓ u + (1 / 2 : ℝ) • ℓ (-u) :=
        hconv.2 (Set.mem_univ u) (Set.mem_univ (-u)) (by norm_num) (by norm_num) (by norm_num)
      rw [← hmid, smul_eq_mul, smul_eq_mul, heven u] at hcv
      linarith
    have hC0 : ∫ u, ℓ u ∂gaussianReal 0 ((n : ℝ≥0)⁻¹ * 0) = ℓ 0 := by simp
    refine ⟨⟨ℓ 0, forall_mem_range.mpr fun θ ↦ by
      change R δ₀ θ ≤ ℓ 0
      rw [hconst θ, hC0]⟩, fun δ hb ↦ ?_⟩
    have hsup0 : ⨆ θ, R δ₀ θ = ℓ 0 := by
      have hfn : R δ₀ = fun _ ↦ ℓ 0 := funext fun θ ↦ by rw [hconst θ, hC0]
      rw [hfn, ciSup_const]
    change ⨆ θ, R δ₀ θ ≤ ⨆ θ, R δ θ
    rw [hsup0]
    have hR0 : R δ 0 = ℓ (δ.val (fun _ : Fin n ↦ 0) - 0) := by
      simp [R, gaussianSampleRisk, gaussianSampleMeasure_zero_var]
    exact (hmin0 _).trans (by rw [← hR0]; exact le_ciSup hb 0)
  · let π : ℕ → Measure ℝ := fun m ↦ gaussianReal 0 (m + 1 : ℝ≥0)
    let t : ℕ → ℝ := fun m ↦ √(((m : ℝ) + 1) / (((m : ℝ) + 1) + (v : ℝ) / n))
    let r : ℕ → ℝ := fun m ↦ ∫ u, ℓ (t m * u) ∂gaussianReal 0 ((n : ℝ≥0)⁻¹ * v)
    have ht_pos (m : ℕ) : 0 < t m := by positivity
    have ht_le_one (m : ℕ) : t m ≤ 1 := by
      refine Real.sqrt_le_one.mpr ?_
      rw [div_le_one (by positivity)]
      linarith [show (0 : ℝ) ≤ (v : ℝ) / n by positivity]
    have hℓ_bound (m : ℕ) (u : ℝ) : ℓ (t m * u) ≤ ℓ 0 + ℓ u := by
      have ht0 : 0 ≤ t m := (ht_pos m).le
      have ht1 : t m ≤ 1 := ht_le_one m
      have hmid : t m * u = (1 - t m) • 0 + t m • u := by simp
      have hcv := hconv.2 (Set.mem_univ 0) (Set.mem_univ u) (sub_nonneg.mpr ht1) ht0 (by ring)
      rw [← hmid, smul_eq_mul, smul_eq_mul] at hcv
      have h1 : (1 - t m) * ℓ 0 ≤ 1 * ℓ 0 :=
        mul_le_mul_of_nonneg_right (by linarith) (hnonneg 0)
      have h2 : t m * ℓ u ≤ 1 * ℓ u := mul_le_mul_of_nonneg_right ht1 (hnonneg u)
      linarith
    have hint_t (m : ℕ) :
        Integrable (fun u ↦ ℓ (t m * u)) (gaussianReal 0 ((n : ℝ≥0)⁻¹ * v)) := by
      refine ((integrable_const (ℓ 0)).add hint).mono'
        ((hℓ_meas.comp (measurable_const.mul measurable_id)).aestronglyMeasurable)
        (ae_of_all _ fun u ↦ ?_)
      rw [Real.norm_of_nonneg (hnonneg _)]
      exact hℓ_bound m u
    have hlim_t : Tendsto t atTop (𝓝 1) := by
      have hratio : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) / (((m : ℝ) + 1) + (v : ℝ) / n))
          atTop (𝓝 1) := by
        have heq : (fun m : ℕ ↦ ((m : ℝ) + 1) / (((m : ℝ) + 1) + (v : ℝ) / n)) =
            fun m : ℕ ↦ 1 / (1 + ((v : ℝ) / n) / ((m : ℝ) + 1)) := by
          ext m
          have hm : (m : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hm]
        rw [heq]
        have hden : Tendsto (fun m : ℕ ↦ 1 + ((v : ℝ) / n) / ((m : ℝ) + 1)) atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        have hdiv := (tendsto_const_nhds (x := (1 : ℝ))).div hden (by norm_num)
        simpa [Pi.div_def] using hdiv
      have hsqrt := (Real.continuous_sqrt.tendsto 1).comp hratio
      simpa only [Function.comp_def, Real.sqrt_one] using hsqrt
    have hlim : Tendsto r atTop (𝓝 (∫ u, ℓ u ∂gaussianReal 0 ((n : ℝ≥0)⁻¹ * v))) := by
      refine tendsto_integral_of_dominated_convergence (fun u ↦ ℓ 0 + ℓ u)
        (fun m ↦ (hℓ_meas.comp (measurable_const.mul measurable_id)).aestronglyMeasurable)
        ((integrable_const (ℓ 0)).add hint)
        (fun m ↦ ae_of_all _ fun u ↦ by
          rw [Real.norm_of_nonneg (hnonneg _)]
          exact hℓ_bound m u)
        (ae_of_all _ fun u ↦ ?_)
      exact (hℓ_cont.tendsto u).comp (by simpa using hlim_t.mul_const u)
    refine isMinimaxRule_of_limiting_bayes hconst π r
      (fun m δ hb ↦ integrable_location_risk_of_bddAbove v hconv hnonneg δ hb (π m))
      (fun m δ hb ↦ ?_) hlim
    set c : ℝ≥0 := (m + 1 : ℝ≥0)
    have hc : c ≠ 0 := by simp [c]
    have hint_R := integrable_location_risk_of_bddAbove v hconv hnonneg δ hb (π m)
    have hR_nonneg : 0 ≤ bayesRisk R (π m) δ :=
      integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ hnonneg _
    rw [← ENNReal.ofReal_le_ofReal_iff hR_nonneg]
    set τ : ℝ≥0 := (n / v + c⁻¹)⁻¹
    have hτ_ne : τ ≠ 0 := inv_ne_zero (add_pos_of_nonneg_of_pos bot_le
      (inv_pos.mpr (pos_iff_ne_zero.mpr hc))).ne'
    have hmap_t : (gaussianReal 0 ((n : ℝ≥0)⁻¹ * v)).map (fun u ↦ t m * u) = gaussianReal 0 τ := by
      rw [gaussianReal_map_const_mul, mul_zero]
      congr 1
      apply NNReal.coe_injective
      have hc' : (c : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hc
      have hv' : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv
      have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      have hden : (n : ℝ) * c + v ≠ 0 := by positivity
      have hτ_eq : (τ : ℝ) = v * c / (n * c + v) := by
        simpa only [NNReal.coe_mul, NNReal.coe_div, NNReal.coe_add, NNReal.coe_natCast] using
          congrArg NNReal.toReal (posteriorVar_eq_mul_div hn hc hv)
      have ht_sq : (t m) ^ 2 = (c : ℝ) / ((c : ℝ) + (v : ℝ) / n) := by
        simpa [c] using Real.sq_sqrt (by positivity :
          0 ≤ ((m : ℝ) + 1) / (((m : ℝ) + 1) + (v : ℝ) / n))
      push_cast
      rw [ht_sq, hτ_eq]
      field_simp [hc', hv', hn', hden]
    have hr_eq : ENNReal.ofReal (r m) = ∫⁻ z, ENNReal.ofReal (ℓ z) ∂gaussianReal 0 τ := by
      dsimp only [r]
      rw [ofReal_integral_eq_lintegral_ofReal (hint_t m) (ae_of_all _ fun _ ↦ hnonneg _),
        ← hmap_t, lintegral_map (by fun_prop) (by fun_prop)]
    have hm_int :
        (∫⁻ x : Fin n → ℝ, ENNReal.ofReal (gaussianSampleMarginalDensity n c v x) ∂volume) = 1 := by
      have h1 :
          (∫⁻ θ, ENNReal.ofReal (gaussianPDFReal 0 c θ) *
              (∫⁻ x : Fin n → ℝ, ENNReal.ofReal (∏ i : Fin n, gaussianPDFReal θ v (x i)) ∂volume)
              ∂volume) = 1 := by
        have hinner (θ : ℝ) :
            ∫⁻ x : Fin n → ℝ, ENNReal.ofReal (∏ i : Fin n, gaussianPDFReal θ v (x i)) ∂volume =
              1 := by
          have hu := measure_univ (μ := gaussianSampleMeasure n θ v)
          rw [gaussianSampleMeasure_eq_withDensity n θ hv,
            withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hu
          exact hu
        simp_rw [hinner, mul_one]
        exact lintegral_gaussianPDFReal_eq_one 0 hc
      have hswap :
          (∫⁻ θ, ENNReal.ofReal (gaussianPDFReal 0 c θ) *
              (∫⁻ x : Fin n → ℝ, ENNReal.ofReal (∏ i : Fin n, gaussianPDFReal θ v (x i)) ∂volume)
              ∂volume) =
            ∫⁻ x : Fin n → ℝ, ∫⁻ θ, ENNReal.ofReal (gaussianPDFReal 0 c θ *
              ∏ i : Fin n, gaussianPDFReal θ v (x i)) ∂volume ∂volume := by
        have hmeas_g : Measurable (Function.uncurry fun θ (x : Fin n → ℝ) ↦
            ENNReal.ofReal (gaussianPDFReal 0 c θ *
              ∏ i : Fin n, gaussianPDFReal θ v (x i))) := by
          have h1' : Measurable fun p : ℝ × (Fin n → ℝ) ↦ gaussianPDFReal 0 c p.1 :=
            (measurable_gaussianPDFReal 0 c).comp measurable_fst
          have h2' : Measurable fun p : ℝ × (Fin n → ℝ) ↦
              ∏ i : Fin n, gaussianPDFReal p.1 v (p.2 i) :=
            Finset.measurable_prod _ fun i _ ↦ measurable_uncurry_gaussianPDFReal.comp
              (measurable_fst.prodMk
                (measurable_const.prodMk ((measurable_pi_apply i).comp measurable_snd)))
          exact (h1'.mul h2').ennreal_ofReal
        have hmeas_p (θ : ℝ) :
            Measurable fun x : Fin n → ℝ ↦ ∏ i : Fin n, gaussianPDFReal θ v (x i) :=
          Finset.measurable_prod _ fun i _ ↦
            (measurable_gaussianPDFReal θ v).comp (measurable_pi_apply i)
        calc
          _ = ∫⁻ θ, ∫⁻ x : Fin n → ℝ, ENNReal.ofReal (gaussianPDFReal 0 c θ *
                ∏ i : Fin n, gaussianPDFReal θ v (x i)) ∂volume ∂volume := by
              refine lintegral_congr_ae (ae_of_all _ fun θ ↦ ?_)
              exact lintegral_ofReal_const_mul (gaussianPDFReal_nonneg 0 c θ) (hmeas_p θ)
          _ = _ := lintegral_lintegral_swap hmeas_g.aemeasurable
      rw [← h1, hswap]
      refine lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      set μ_x : ℝ := ((n : ℝ) * c / (n * c + v)) * gaussianSampleMean x
      have hm_pos : 0 < gaussianSampleMarginalDensity n c v x :=
        gaussianSampleMarginalDensity_pos n hc hv x
      have heq_in :
          (∫⁻ θ, ENNReal.ofReal (gaussianPDFReal 0 c θ *
              ∏ i : Fin n, gaussianPDFReal θ v (x i)) ∂volume) =
            ENNReal.ofReal (gaussianSampleMarginalDensity n c v x) *
              ∫⁻ θ, ENNReal.ofReal (gaussianPDFReal μ_x τ θ) ∂volume := by
        rw [lintegral_ofReal_const_mul hm_pos.le (measurable_gaussianPDFReal μ_x τ)]
        refine lintegral_congr_ae (ae_of_all _ fun θ ↦ ?_)
        dsimp only [μ_x, τ]
        rw [← gaussianPDFReal_mul_prod_gaussianPDFReal hn hc hv x θ]
      rw [heq_in, lintegral_gaussianPDFReal_eq_one μ_x hτ_ne, mul_one]
    have hmeas_F :
        Measurable (Function.uncurry fun θ (x : Fin n → ℝ) ↦
          ENNReal.ofReal (gaussianPDFReal 0 c θ *
            (∏ i : Fin n, gaussianPDFReal θ v (x i)) * ℓ (δ.val x - θ))) := by
      have hδ_m : Measurable δ.val := δ.property.1
      have h1' : Measurable fun p : ℝ × (Fin n → ℝ) ↦ gaussianPDFReal 0 c p.1 :=
        (measurable_gaussianPDFReal 0 c).comp measurable_fst
      have h2' : Measurable fun p : ℝ × (Fin n → ℝ) ↦
          ∏ i : Fin n, gaussianPDFReal p.1 v (p.2 i) :=
        Finset.measurable_prod _ fun i _ ↦ measurable_uncurry_gaussianPDFReal.comp
          (measurable_fst.prodMk
            (measurable_const.prodMk ((measurable_pi_apply i).comp measurable_snd)))
      have h3' : Measurable fun p : ℝ × (Fin n → ℝ) ↦ ℓ (δ.val p.2 - p.1) :=
        hℓ_meas.comp ((hδ_m.comp measurable_snd).sub measurable_fst)
      exact ((h1'.mul h2').mul h3').ennreal_ofReal
    have hmeas_prod (θ : ℝ) :
        Measurable fun x : Fin n → ℝ ↦ ∏ i : Fin n, gaussianPDFReal θ v (x i) :=
      Finset.measurable_prod _ fun i _ ↦
        (measurable_gaussianPDFReal θ v).comp (measurable_pi_apply i)
    have hR_ofReal (θ : ℝ) :
        ENNReal.ofReal (R δ θ) =
          ∫⁻ x : Fin n → ℝ,
            ENNReal.ofReal ((∏ i : Fin n, gaussianPDFReal θ v (x i)) * ℓ (δ.val x - θ))
              ∂volume := by
      dsimp only [R]
      rw [gaussianSampleRisk, ofReal_integral_eq_lintegral_ofReal (δ.property.2 θ)
        (ae_of_all _ fun _ ↦ hnonneg _), gaussianSampleMeasure_eq_withDensity n θ hv]
      exact lintegral_withDensity_ofReal_mul (hmeas_prod θ)
        (hℓ_meas.comp (δ.property.1.sub measurable_const))
        (fun x ↦ Finset.prod_nonneg fun i _ ↦ gaussianPDFReal_nonneg θ v (x i))
    calc
      ENNReal.ofReal (r m) = ∫⁻ z, ENNReal.ofReal (ℓ z) ∂gaussianReal 0 τ := hr_eq
      _ = (∫⁻ z, ENNReal.ofReal (ℓ z) ∂gaussianReal 0 τ) *
            ∫⁻ x : Fin n → ℝ, ENNReal.ofReal (gaussianSampleMarginalDensity n c v x) ∂volume := by
          rw [hm_int, mul_one]
      _ = ∫⁻ x : Fin n → ℝ, ENNReal.ofReal (gaussianSampleMarginalDensity n c v x) *
            ∫⁻ z, ENNReal.ofReal (ℓ z) ∂gaussianReal 0 τ ∂volume := by
          rw [mul_comm, ← lintegral_mul_const _ (by fun_prop)]
      _ ≤ ∫⁻ x : Fin n → ℝ, ENNReal.ofReal (gaussianSampleMarginalDensity n c v x) *
            ∫⁻ θ, ENNReal.ofReal (ℓ (δ.val x - θ))
              ∂gaussianReal (((n : ℝ) * c / (n * c + v)) * gaussianSampleMean x) τ ∂volume := by
          refine lintegral_mono fun x ↦ mul_le_mul_of_nonneg_left
            (lintegral_location_convex_even_ge heven hconv hnonneg (δ.val x) _ τ) bot_le
      _ = ∫⁻ x : Fin n → ℝ, ∫⁻ θ,
            ENNReal.ofReal (gaussianPDFReal 0 c θ *
              (∏ i : Fin n, gaussianPDFReal θ v (x i)) * ℓ (δ.val x - θ)) ∂volume ∂volume := by
          refine lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)
          dsimp only
          set μ_x : ℝ := ((n : ℝ) * c / (n * c + v)) * gaussianSampleMean x
          have hm_pos : 0 < gaussianSampleMarginalDensity n c v x :=
            gaussianSampleMarginalDensity_pos n hc hv x
          have hm_l : Measurable fun θ : ℝ ↦ ℓ (δ.val x - θ) :=
            hℓ_meas.comp (measurable_const.sub measurable_id)
          have hm_mul : Measurable fun θ : ℝ ↦
              gaussianPDFReal μ_x τ θ * ℓ (δ.val x - θ) :=
            (measurable_gaussianPDFReal μ_x τ).mul hm_l
          rw [gaussianReal_of_var_ne_zero μ_x hτ_ne, gaussianPDF_def,
            lintegral_withDensity_ofReal_mul (measurable_gaussianPDFReal μ_x τ)
              hm_l (gaussianPDFReal_nonneg μ_x τ),
            lintegral_ofReal_const_mul hm_pos.le hm_mul]
          refine lintegral_congr_ae (ae_of_all _ fun θ ↦ ?_)
          dsimp only [μ_x, τ]
          rw [← mul_assoc, ← gaussianPDFReal_mul_prod_gaussianPDFReal hn hc hv x θ]
      _ = ∫⁻ θ, ∫⁻ x : Fin n → ℝ,
            ENNReal.ofReal (gaussianPDFReal 0 c θ *
              (∏ i : Fin n, gaussianPDFReal θ v (x i)) * ℓ (δ.val x - θ)) ∂volume ∂volume :=
          (lintegral_lintegral_swap hmeas_F.aemeasurable).symm
      _ = ∫⁻ θ, ENNReal.ofReal (gaussianPDFReal 0 c θ * R δ θ) ∂volume := by
          refine lintegral_congr_ae (ae_of_all _ fun θ ↦ ?_)
          symm
          dsimp only [R]
          have hm_l : Measurable fun x : Fin n → ℝ ↦
              (∏ i : Fin n, gaussianPDFReal θ v (x i)) * ℓ (δ.val x - θ) :=
            (hmeas_prod θ).mul (hℓ_meas.comp (δ.property.1.sub measurable_const))
          rw [ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 c θ), hR_ofReal θ,
            lintegral_ofReal_const_mul (gaussianPDFReal_nonneg 0 c θ) hm_l]
          simp_rw [mul_assoc]
      _ = ∫⁻ θ, ENNReal.ofReal (R δ θ) ∂π m := by
          symm
          dsimp only [π]
          rw [show (m + 1 : ℝ≥0) = c from rfl, gaussianReal_of_var_ne_zero 0 hc, gaussianPDF_def,
            lintegral_withDensity_eq_lintegral_mul₀
              (measurable_gaussianPDFReal 0 c).ennreal_ofReal.aemeasurable
              (hint_R.aestronglyMeasurable.aemeasurable.ennreal_ofReal.mono_ac
                (gaussianReal_absolutelyContinuous' 0 hc))]
          refine lintegral_congr_ae (ae_of_all _ fun θ ↦ ?_)
          dsimp only
          rw [Pi.mul_apply, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 c θ)]
      _ = ENNReal.ofReal (bayesRisk R (π m) δ) := by
          rw [bayesRisk, ofReal_integral_eq_lintegral_ofReal hint_R
            (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ hnonneg _)]

/-- **Minimaxity of the 1D Gaussian MLE under Convex Even Loss**
(Wasserman, Theorem 12.14, `n = 1`): for `X ~ N(θ, v)` and any even, convex, nonnegative loss
`ℓ` with `ℓ ∈ L¹(N(0, v))`, the identity estimator `id` is minimax under `L(θ, a) = ℓ(a - θ)`. -/
theorem gaussian1D_id_isMinimax_convex_even_loss (v : ℝ≥0) {ℓ : ℝ → ℝ}
    (heven : ∀ u, ℓ (-u) = ℓ u) (hconv : ConvexOn ℝ Set.univ ℓ) (hnonneg : ∀ u, 0 ≤ ℓ u)
    (hint : Integrable ℓ (gaussianReal 0 v)) :
    TauCeti.IsMinimaxRule
      (fun (δ : Gaussian1DLossEstimator v (fun θ a ↦ ℓ (a - θ))) θ ↦
        gaussian1DRisk v (fun t a ↦ ℓ (a - t)) δ.val θ)
      ⟨id, measurable_id,
        fun θ ↦ by
          have hsub : HasLaw (fun x ↦ id x - θ) (gaussianReal 0 v) (gaussianReal θ v) := by
            simpa only [sub_self] using gaussianReal_sub_const (HasLaw.id (μ := gaussianReal θ v)) θ
          exact hsub.integrable_comp hint⟩ := by
  have h1_int (θ : ℝ) : Integrable (fun x ↦ ℓ (id x - θ)) (gaussianReal θ v) := by
    have hsub : HasLaw (fun x ↦ id x - θ) (gaussianReal 0 v) (gaussianReal θ v) := by
      simpa only [sub_self] using gaussianReal_sub_const (HasLaw.id (μ := gaussianReal θ v)) θ
    exact hsub.integrable_comp hint
  have hint1 : Integrable ℓ (gaussianReal 0 (((1 : ℕ) : ℝ≥0)⁻¹ * v)) := by simpa using hint
  have hmin := gaussianSampleMean_isMinimax_convex_even_loss Nat.one_pos v heven hconv hnonneg hint1
  let δ_id : Gaussian1DLossEstimator v (fun θ a ↦ ℓ (a - θ)) := ⟨id, measurable_id, h1_int⟩
  let δ₀ : GaussianSampleLossEstimator 1 v (fun θ a ↦ ℓ (a - θ)) :=
    ⟨gaussianSampleMean, measurable_gaussianSampleMean,
      integrable_location_gaussianSampleMean Nat.one_pos v hint1⟩
  have h_id_eq (θ : ℝ) :
      gaussian1DRisk v (fun t a ↦ ℓ (a - t)) δ_id.val θ =
        gaussianSampleRisk 1 v (fun t a ↦ ℓ (a - t)) δ₀.val θ := by
    symm
    have h := gaussianSampleRisk_toSample1DEstimator δ_id θ
    rw [toSample1DEstimator_id h1_int] at h
    exact h
  have hfn_id :
      (fun θ ↦ gaussian1DRisk v (fun t a ↦ ℓ (a - t)) δ_id.val θ) =
        fun θ ↦ gaussianSampleRisk 1 v (fun t a ↦ ℓ (a - t)) δ₀.val θ :=
    funext h_id_eq
  refine ⟨?_, fun δ hb ↦ ?_⟩
  · have hbb := hmin.bddAbove
    dsimp only at hbb
    rw [← hfn_id] at hbb
    exact hbb
  · have hδ_eq :
        (fun θ ↦ gaussianSampleRisk 1 v (fun t a ↦ ℓ (a - t)) (toSample1DEstimator δ).val θ) =
          fun θ ↦ gaussian1DRisk v (fun t a ↦ ℓ (a - t)) δ.val θ :=
      funext (gaussianSampleRisk_toSample1DEstimator δ)
    have hb' : BddAbove (range fun θ ↦
        gaussianSampleRisk 1 v (fun t a ↦ ℓ (a - t)) (toSample1DEstimator δ).val θ) := by
      rw [hδ_eq]
      exact hb
    have hi := hmin.iSup_le (toSample1DEstimator δ) hb'
    dsimp only at hi
    rw [← hfn_id, hδ_eq] at hi
    exact hi

end UnivariateGaussianSampleMean

section PosteriorRiskAndLossOptimality

open scoped ProbabilityTheory

/-- **Frequentist Risk** `R(θ, κ) = 𝔼_θ[L(θ, κ(X))]` (Wasserman, Definition 12.1):
dedicated `Ch12` wrapper around `TauCeti.risk`. -/
noncomputable def frequentistRisk {Θ X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
    (P : Θ → Measure X) (L : Θ → A → ℝ) (κ : Kernel X A) (θ : Θ) : ℝ :=
  TauCeti.risk P L κ θ

/-- Under squared-error loss `L(θ, a) = (a - θ)²`, the frequentist risk of a deterministic
measurable estimator `δ` equals `Ch06.mse` (Wasserman, Definition 12.1). -/
theorem frequentistRisk_sq_eq_mse {X : Type*} [MeasurableSpace X]
    {P : ℝ → Measure X} {δ : X → ℝ} (hδ : Measurable δ) (θ : ℝ) :
    frequentistRisk P (fun t a ↦ (a - t) ^ 2) (Kernel.deterministic δ hδ) θ =
      Ch06.mse (P θ) δ θ :=
  (Ch06.mse_eq_tauceti_risk hδ θ).symm

/-- **Bias–Variance Decomposition of Squared-Error Risk** (Wasserman, Definition 12.1):
for `δ ∈ L²(P θ)`, `R(θ, δ) = Bias(δ)² + Var(δ)`. -/
theorem frequentistRisk_sq_eq_bias_sq_add_variance {X : Type*} [MeasurableSpace X]
    {P : ℝ → Measure X} {θ : ℝ} [IsProbabilityMeasure (P θ)] {δ : X → ℝ}
    (hδ : Measurable δ) (hmem : MemLp δ 2 (P θ)) :
    frequentistRisk P (fun t a ↦ (a - t) ^ 2) (Kernel.deterministic δ hδ) θ =
      Ch06.bias (P θ) δ θ ^ 2 + Var[δ; P θ] := by
  rw [frequentistRisk_sq_eq_mse hδ θ, Ch06.mse_eq_bias_sq_add_variance hmem]

/-- **Posterior Expected Loss** `r(a | x) = ∫ L(θ, a) d(P†π)(x)(θ)` (Wasserman, Theorem 12.7). -/
noncomputable def posteriorExpectedLoss {Θ X A : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    [StandardBorelSpace Θ] [Nonempty Θ] (P : Kernel Θ X) [IsFiniteKernel P]
    (π : Measure Θ) [IsFiniteMeasure π] (L : Θ → A → ℝ) (x : X) (a : A) : ℝ :=
  ∫ θ, L θ a ∂((P†π) x)

/-- A measurable decision rule `f : X → A` is a **posterior risk minimizer** if `(P ∘ₘ π)`-a.e.
`f x` has `(P†π) x`-integrable loss and minimizes `posteriorExpectedLoss P π L x a` over all
actions `a : A` with `(P†π) x`-integrable loss (Wasserman, Theorem 12.7). -/
def IsPosteriorRiskMinimizer {Θ X A : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    [MeasurableSpace A] [StandardBorelSpace Θ] [Nonempty Θ] (P : Kernel Θ X)
    [IsFiniteKernel P] (π : Measure Θ) [IsFiniteMeasure π] (L : Θ → A → ℝ)
    (f : X → A) : Prop :=
  Measurable f ∧ ∀ᵐ x ∂(P ∘ₘ π),
    Integrable (fun θ ↦ L θ (f x)) ((P†π) x) ∧
    ∀ a, Integrable (fun θ ↦ L θ a) ((P†π) x) →
      posteriorExpectedLoss P π L x (f x) ≤ posteriorExpectedLoss P π L x a

/-- Any Mathlib `IsArgminEstimator` under `ENNReal.ofReal ∘ L` yields a `TauCeti.IsBayesRule`
for bounded nonnegative measurable losses (Wasserman, Theorem 12.7). -/
theorem isBayesRule_of_isArgminEstimator {Θ X A : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    [MeasurableSpace A] [StandardBorelSpace Θ] [Nonempty Θ] {L : Θ → A → ℝ}
    {π : Measure Θ} (P : Kernel Θ X) [IsMarkovKernel P] [IsFiniteMeasure π]
    (hm : Measurable (Function.uncurry L)) (h₀ : ∀ θ a, 0 ≤ L θ a)
    {C : ℝ} (hC : ∀ θ a, L θ a ≤ C) {f : X → A}
    (hf : IsArgminEstimator (fun θ a ↦ ENNReal.ofReal (L θ a)) P π f) :
    TauCeti.IsBayesRule
      (fun κ : {κ : Kernel X A // IsMarkovKernel κ} ↦ frequentistRisk P L κ.val) π
      ⟨Kernel.deterministic f hf.measurable, inferInstance⟩ :=
  (isBayesRule_risk_iff_isBayesEstimator P
    ⟨Kernel.deterministic f hf.measurable, inferInstance⟩ hm h₀ hC).mpr
    (hf.isBayesEstimator (hm.ennreal_ofReal))

private lemma frequentistRisk_deterministic_eq {Θ X A : Type*} [MeasurableSpace Θ]
    [MeasurableSpace X] [MeasurableSpace A] (P : Θ → Measure X) {L : Θ → A → ℝ}
    (hL : Measurable (Function.uncurry L)) {δ : X → A} (hδ : Measurable δ) (θ : Θ) :
    frequentistRisk P L (Kernel.deterministic δ hδ) θ = ∫ x, L θ (δ x) ∂(P θ) := by
  change TauCeti.risk P L (Kernel.deterministic δ hδ) θ = ∫ x, L θ (δ x) ∂(P θ)
  rw [TauCeti.risk_def, Measure.deterministic_comp_eq_map]
  exact integral_map hδ.aemeasurable
    (hL.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable

private lemma integrable_swap_compProd_posterior {Θ X : Type*} [MeasurableSpace Θ]
    [MeasurableSpace X] [StandardBorelSpace Θ] [Nonempty Θ] (P : Kernel Θ X)
    [IsFiniteKernel P] (π : Measure Θ) [IsFiniteMeasure π] {g : Θ × X → ℝ}
    (hgm : Measurable g) (hg : Integrable g (π ⊗ₘ P)) :
    Integrable (fun w : X × Θ ↦ g (w.2, w.1)) ((P ∘ₘ π) ⊗ₘ (P†π)) := by
  rw [ProbabilityTheory.compProd_posterior_eq_map_swap]
  exact (integrable_map_measure (hgm.comp measurable_swap).aestronglyMeasurable
    measurable_swap.aemeasurable).mpr (by simpa [Function.comp_def] using hg)

private lemma ae_integrable_fiber_of_compProd {Θ X A : Type*} [MeasurableSpace Θ]
    [MeasurableSpace X] [MeasurableSpace A] [StandardBorelSpace Θ] [Nonempty Θ]
    (P : Kernel Θ X) [IsFiniteKernel P] (π : Measure Θ) [IsFiniteMeasure π]
    {L : Θ → A → ℝ} (hL : Measurable (Function.uncurry L))
    {δ : X → A} (hδ : Measurable δ)
    (hint : Integrable (fun z : Θ × X ↦ L z.1 (δ z.2)) (π ⊗ₘ P)) :
    ∀ᵐ x ∂(P ∘ₘ π), Integrable (fun θ ↦ L θ (δ x)) ((P†π) x) := by
  have hgm : Measurable (fun z : Θ × X ↦ L z.1 (δ z.2)) :=
    hL.comp (measurable_fst.prodMk (hδ.comp measurable_snd))
  have hint_post := integrable_swap_compProd_posterior P π hgm hint
  have hint_prod : Integrable (fun w : X × Θ ↦ L w.2 (δ w.1))
      ((Kernel.const Unit (P ∘ₘ π) ⊗ₖ (P†π).prodMkLeft Unit) ()) := by
    simpa only [Measure.compProd] using hint_post
  simpa only [Kernel.prodMkLeft_apply, Kernel.const_apply] using hint_prod.ae_of_compProd

/-- **Disintegration of Bayes Risk as Expected Posterior Expected Loss**
(Wasserman, Theorem 12.7): for ANY (possibly unbounded) measurable loss `L` and deterministic
measurable rule `δ` with integrable joint loss under `π ⊗ₘ P`, Bayes risk equals the marginally
integrated posterior expected loss `∫ x, r(δ x | x) d(P ∘ₘ π)(x)`. -/
theorem bayesRisk_eq_integral_posteriorExpectedLoss {Θ X A : Type*} [MeasurableSpace Θ]
    [MeasurableSpace X] [MeasurableSpace A] [StandardBorelSpace Θ] [Nonempty Θ]
    (P : Kernel Θ X) [IsFiniteKernel P] (π : Measure Θ) [IsFiniteMeasure π]
    {L : Θ → A → ℝ} (hL : Measurable (Function.uncurry L))
    {δ : X → A} (hδ : Measurable δ)
    (hint : Integrable (fun z : Θ × X ↦ L z.1 (δ z.2)) (π ⊗ₘ P)) :
    Integrable (frequentistRisk P L (Kernel.deterministic δ hδ)) π ∧
      Integrable (fun x ↦ posteriorExpectedLoss P π L x (δ x)) (P ∘ₘ π) ∧
      bayesRisk (frequentistRisk P L) π (Kernel.deterministic δ hδ) =
        ∫ x, posteriorExpectedLoss P π L x (δ x) ∂(P ∘ₘ π) := by
  have hr_eq : frequentistRisk P L (Kernel.deterministic δ hδ) =
      fun θ ↦ ∫ x, L θ (δ x) ∂(P θ) :=
    funext (frequentistRisk_deterministic_eq P hL hδ)
  have hint_prod : Integrable (fun z : Θ × X ↦ L z.1 (δ z.2))
      ((Kernel.const Unit π ⊗ₖ P.prodMkLeft Unit) ()) := by
    simpa only [Measure.compProd] using hint
  have h1 : Integrable (frequentistRisk P L (Kernel.deterministic δ hδ)) π := by
    rw [hr_eq]
    simpa only [Kernel.prodMkLeft_apply, Kernel.const_apply] using hint_prod.integral_compProd
  have hgm : Measurable (fun z : Θ × X ↦ L z.1 (δ z.2)) :=
    hL.comp (measurable_fst.prodMk (hδ.comp measurable_snd))
  have hint_post := integrable_swap_compProd_posterior P π hgm hint
  have hint_post_prod : Integrable (fun w : X × Θ ↦ L w.2 (δ w.1))
      ((Kernel.const Unit (P ∘ₘ π) ⊗ₖ (P†π).prodMkLeft Unit) ()) := by
    simpa only [Measure.compProd] using hint_post
  have h2 : Integrable (fun x ↦ posteriorExpectedLoss P π L x (δ x)) (P ∘ₘ π) := by
    simpa only [posteriorExpectedLoss, Kernel.prodMkLeft_apply, Kernel.const_apply] using
      hint_post_prod.integral_compProd
  have heq1 : bayesRisk (frequentistRisk P L) π (Kernel.deterministic δ hδ) =
      ∫ z : Θ × X, L z.1 (δ z.2) ∂(π ⊗ₘ P) := by
    unfold bayesRisk
    rw [hr_eq, Measure.integral_compProd hint]
  have heq2 : ∫ x, posteriorExpectedLoss P π L x (δ x) ∂(P ∘ₘ π) =
      ∫ w : X × Θ, L w.2 (δ w.1) ∂((P ∘ₘ π) ⊗ₘ (P†π)) := by
    unfold posteriorExpectedLoss
    exact (Measure.integral_compProd hint_post).symm
  have heq_swap : ∫ w : X × Θ, L w.2 (δ w.1) ∂((P ∘ₘ π) ⊗ₘ (P†π)) =
      ∫ z : Θ × X, L z.1 (δ z.2) ∂(π ⊗ₘ P) := by
    rw [ProbabilityTheory.compProd_posterior_eq_map_swap]
    exact integral_map measurable_swap.aemeasurable (hgm.comp measurable_swap).aestronglyMeasurable
  exact ⟨h1, h2, heq1.trans (heq2.trans heq_swap).symm⟩

/-- **Posterior Risk Minimization Implies Bayes Optimality** (Wasserman, Theorem 12.7):
for ANY (possibly unbounded) measurable loss `L`, a posterior risk minimizer `f` minimizes
Bayes risk over all deterministic measurable estimators `δ` of integrable joint loss, and
forms a `TauCeti.IsBayesRule` on that class. -/
theorem isBayesRule_of_isPosteriorRiskMinimizer {Θ X A : Type*} [MeasurableSpace Θ]
    [MeasurableSpace X] [MeasurableSpace A] [StandardBorelSpace Θ] [Nonempty Θ]
    (P : Kernel Θ X) [IsFiniteKernel P] (π : Measure Θ) [IsFiniteMeasure π]
    {L : Θ → A → ℝ} (hL : Measurable (Function.uncurry L)) {f : X → A}
    (hf : IsPosteriorRiskMinimizer P π L f)
    (hf_int : Integrable (fun z : Θ × X ↦ L z.1 (f z.2)) (π ⊗ₘ P)) :
    (∀ (δ : X → A) (hδ : Measurable δ),
      Integrable (fun z : Θ × X ↦ L z.1 (δ z.2)) (π ⊗ₘ P) →
      bayesRisk (frequentistRisk P L) π (Kernel.deterministic f hf.1) ≤
        bayesRisk (frequentistRisk P L) π (Kernel.deterministic δ hδ)) ∧
    TauCeti.IsBayesRule
      (fun d : {δ : X → A // Measurable δ ∧
          Integrable (fun z : Θ × X ↦ L z.1 (δ z.2)) (π ⊗ₘ P)} ↦
        frequentistRisk P L (Kernel.deterministic d.val d.property.1))
      π ⟨f, hf.1, hf_int⟩ := by
  obtain ⟨hf_risk, hf_post, hf_eq⟩ :=
    bayesRisk_eq_integral_posteriorExpectedLoss P π hL hf.1 hf_int
  have hle_det : ∀ (δ : X → A) (hδ : Measurable δ),
      Integrable (fun z : Θ × X ↦ L z.1 (δ z.2)) (π ⊗ₘ P) →
      bayesRisk (frequentistRisk P L) π (Kernel.deterministic f hf.1) ≤
        bayesRisk (frequentistRisk P L) π (Kernel.deterministic δ hδ) := by
    intro δ hδ hδ_int
    obtain ⟨_, hδ_post, hδ_eq⟩ :=
      bayesRisk_eq_integral_posteriorExpectedLoss P π hL hδ hδ_int
    have hae_δ := ae_integrable_fiber_of_compProd P π hL hδ hδ_int
    rw [hf_eq, hδ_eq]
    refine integral_mono_ae hf_post hδ_post ?_
    filter_upwards [hf.2, hae_δ] with x hx hδx
    exact hx.2 (δ x) hδx
  refine ⟨hle_det, hf_risk, fun d _ ↦ hle_det d.val d.property.1 d.property.2⟩

/-- **Posterior Risk Minimization Implies Markov-Kernel Bayes Optimality for Nonnegative Loss**
(Wasserman, Theorem 12.7): for any (possibly unbounded) nonnegative measurable loss `L ≥ 0`,
a posterior risk minimizer `f` attains `Mathlib`'s `IsArgminEstimator` / `IsBayesEstimator` and
has no greater Bayes risk than ANY Markov kernel rule `κ` with integrable fiber loss. -/
theorem isBayesRule_of_isPosteriorRiskMinimizer_markov {Θ X A : Type*} [MeasurableSpace Θ]
    [MeasurableSpace X] [MeasurableSpace A] [StandardBorelSpace Θ] [Nonempty Θ]
    (P : Kernel Θ X) [IsMarkovKernel P] (π : Measure Θ) [IsFiniteMeasure π]
    {L : Θ → A → ℝ} (hL : Measurable (Function.uncurry L)) (hL_nn : ∀ θ a, 0 ≤ L θ a)
    {f : X → A} (hf : IsPosteriorRiskMinimizer P π L f)
    (hf_int : Integrable (fun z : Θ × X ↦ L z.1 (f z.2)) (π ⊗ₘ P)) :
    IsArgminEstimator (fun θ a ↦ ENNReal.ofReal (L θ a)) P π f ∧
      IsBayesEstimator (fun θ a ↦ ENNReal.ofReal (L θ a)) P
        (Kernel.deterministic f hf.1) π ∧
      ∀ (κ : Kernel X A) [IsMarkovKernel κ],
        (∀ᵐ θ ∂π, Integrable (L θ) ((κ ∘ₖ P) θ)) →
        Integrable (frequentistRisk P L κ) π →
        bayesRisk (frequentistRisk P L) π (Kernel.deterministic f hf.1) ≤
          bayesRisk (frequentistRisk P L) π κ := by
  have hint_post := integrable_swap_compProd_posterior P π (g := fun z : Θ × X ↦ L z.1 (f z.2))
    (hL.comp (measurable_fst.prodMk (hf.1.comp measurable_snd))) hf_int
  have hint_post_prod : Integrable (fun w : X × Θ ↦ L w.2 (f w.1))
      ((Kernel.const Unit (P ∘ₘ π) ⊗ₖ (P†π).prodMkLeft Unit) ()) := by
    simpa only [Measure.compProd] using hint_post
  have hae_int : ∀ᵐ x ∂(P ∘ₘ π), Integrable (fun θ ↦ L θ (f x)) ((P†π) x) := by
    simpa only [Kernel.prodMkLeft_apply, Kernel.const_apply] using hint_post_prod.ae_of_compProd
  have hargmin : IsArgminEstimator (fun θ a ↦ ENNReal.ofReal (L θ a)) P π f := by
    refine ⟨hf.1, ?_⟩
    filter_upwards [hf.2, hae_int] with x hx_min hx_int
    refine le_antisymm (le_iInf fun a ↦ ?_) (iInf_le _ (f x))
    by_cases ha_int : Integrable (fun θ ↦ L θ a) ((P†π) x)
    · rw [← ofReal_integral_eq_lintegral_ofReal hx_int (ae_of_all _ fun θ ↦ hL_nn θ (f x)),
        ← ofReal_integral_eq_lintegral_ofReal ha_int (ae_of_all _ fun θ ↦ hL_nn θ a)]
      exact ENNReal.ofReal_le_ofReal (hx_min.2 a ha_int)
    · have htop : ∫⁻ θ, ENNReal.ofReal (L θ a) ∂((P†π) x) = ⊤ := by
        by_contra hne
        apply ha_int
        refine ⟨(hL.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable, ?_⟩
        rw [HasFiniteIntegral]
        refine lt_top_iff_ne_top.mpr ?_
        simpa only [Real.eNorm_of_nonneg (hL_nn _ a)] using hne
      rw [htop]
      exact le_top
  have hbayes_est : IsBayesEstimator (fun θ a ↦ ENNReal.ofReal (L θ a)) P
      (Kernel.deterministic f hf.1) π :=
    hargmin.isBayesEstimator hL.ennreal_ofReal
  refine ⟨hargmin, hbayes_est, fun κ _ hκ_fib hκ_int ↦ ?_⟩
  have hf_prod : Integrable (fun z : Θ × X ↦ L z.1 (f z.2))
      ((Kernel.const Unit π ⊗ₖ P.prodMkLeft Unit) ()) := by
    simpa only [Measure.compProd] using hf_int
  have hf_ae_x : ∀ᵐ θ ∂π, Integrable (fun x ↦ L θ (f x)) (P θ) := by
    simpa only [Kernel.prodMkLeft_apply, Kernel.const_apply] using hf_prod.ae_of_compProd
  have hf_fib : ∀ᵐ θ ∂π, Integrable (L θ) (((Kernel.deterministic f hf.1) ∘ₖ P) θ) ∧
      0 ≤ᵐ[((Kernel.deterministic f hf.1) ∘ₖ P) θ] L θ := by
    filter_upwards [hf_ae_x] with θ hθ
    rw [Kernel.comp_apply, Measure.deterministic_comp_eq_map]
    exact ⟨(integrable_map_measure
      (hL.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      hf.1.aemeasurable).mpr hθ, ae_of_all _ fun a ↦ hL_nn θ a⟩
  have hf_risk_int : Integrable (frequentistRisk P L (Kernel.deterministic f hf.1)) π :=
    (bayesRisk_eq_integral_posteriorExpectedLoss P π hL hf.1 hf_int).1
  have havg_f : ENNReal.ofReal (bayesRisk (frequentistRisk P L) π (Kernel.deterministic f hf.1)) =
      avgRisk (fun θ a ↦ ENNReal.ofReal (L θ a)) P (Kernel.deterministic f hf.1) π :=
    TauCeti.ofReal_integral_risk_eq_avgRisk P π hf_risk_int hf_fib
  have hκ_fib' : ∀ᵐ θ ∂π, Integrable (L θ) ((κ ∘ₖ P) θ) ∧ 0 ≤ᵐ[(κ ∘ₖ P) θ] L θ := by
    filter_upwards [hκ_fib] with θ hθ
    exact ⟨hθ, ae_of_all _ fun a ↦ hL_nn θ a⟩
  have havg_κ : ENNReal.ofReal (bayesRisk (frequentistRisk P L) π κ) =
      avgRisk (fun θ a ↦ ENNReal.ofReal (L θ a)) P κ π :=
    TauCeti.ofReal_integral_risk_eq_avgRisk P π hκ_int hκ_fib'
  have h_nn_κ : 0 ≤ bayesRisk (frequentistRisk P L) π κ := by
    refine integral_nonneg fun θ ↦ ?_
    change 0 ≤ TauCeti.risk P L κ θ
    rw [TauCeti.risk_def]
    exact integral_nonneg (hL_nn θ)
  rw [← ENNReal.ofReal_le_ofReal_iff h_nn_κ, havg_f, havg_κ, hbayes_est]
  exact bayesRisk_le_avgRisk (fun θ a ↦ ENNReal.ofReal (L θ a)) P κ π

/-- **Converse Characterization of Bayes Rules** (Wasserman, Theorem 12.7):
if `f_star` is a posterior risk minimizer of integrable joint loss, then any measurable `f` with
integrable joint loss attaining no greater Bayes risk must minimize posterior expected loss
`(P ∘ₘ π)`-almost everywhere. -/
theorem ae_isPosteriorRiskMinimizer_of_isBayesRule {Θ X A : Type*} [MeasurableSpace Θ]
    [MeasurableSpace X] [MeasurableSpace A] [StandardBorelSpace Θ] [Nonempty Θ]
    (P : Kernel Θ X) [IsFiniteKernel P] (π : Measure Θ) [IsFiniteMeasure π]
    {L : Θ → A → ℝ} (hL : Measurable (Function.uncurry L)) {f f_star : X → A}
    (hf_star : IsPosteriorRiskMinimizer P π L f_star)
    (hf_star_int : Integrable (fun z : Θ × X ↦ L z.1 (f_star z.2)) (π ⊗ₘ P))
    (hf : Measurable f)
    (hf_int : Integrable (fun z : Θ × X ↦ L z.1 (f z.2)) (π ⊗ₘ P))
    (h_le : bayesRisk (frequentistRisk P L) π (Kernel.deterministic f hf) ≤
      bayesRisk (frequentistRisk P L) π (Kernel.deterministic f_star hf_star.1)) :
    IsPosteriorRiskMinimizer P π L f := by
  obtain ⟨_, hpost_f, heq_f⟩ :=
    bayesRisk_eq_integral_posteriorExpectedLoss P π hL hf hf_int
  obtain ⟨_, hpost_star, heq_star⟩ :=
    bayesRisk_eq_integral_posteriorExpectedLoss P π hL hf_star.1 hf_star_int
  let g : X → ℝ := fun x ↦
    posteriorExpectedLoss P π L x (f x) - posteriorExpectedLoss P π L x (f_star x)
  have hae_f := ae_integrable_fiber_of_compProd P π hL hf hf_int
  have hg_nn : 0 ≤ᵐ[P ∘ₘ π] g := by
    filter_upwards [hf_star.2, hae_f] with x hx hfx
    exact sub_nonneg.mpr (hx.2 (f x) hfx)
  have hg_int : Integrable g (P ∘ₘ π) := hpost_f.sub hpost_star
  have hg_int_zero : ∫ x, g x ∂(P ∘ₘ π) = 0 := by
    refine le_antisymm ?_ (integral_nonneg_of_ae hg_nn)
    rw [integral_sub hpost_f hpost_star, ← heq_f, ← heq_star]
    linarith
  have hg_ae : g =ᵐ[P ∘ₘ π] 0 := (integral_eq_zero_iff_of_nonneg_ae hg_nn hg_int).mp hg_int_zero
  refine ⟨hf, ?_⟩
  filter_upwards [hf_star.2, hg_ae, hae_f] with x hx hgx hfx
  refine ⟨hfx, fun a ha_int ↦ ?_⟩
  have heq : posteriorExpectedLoss P π L x (f x) = posteriorExpectedLoss P π L x (f_star x) :=
    sub_eq_zero.mp hgx
  rw [heq]
  exact hx.2 a ha_int

/-- **Pointwise Actionwise Converse of Theorem 12.7 (No `f_star` Witness Required)**:
if `f` is Bayes-optimal among deterministic measurable rules of integrable joint loss, then for
any action `a` whose joint loss `(θ, x) ↦ L θ a` is `(π ⊗ₘ P)`-integrable,
`posteriorExpectedLoss P π L x (f x) ≤ posteriorExpectedLoss P π L x a` holds
`(P ∘ₘ π)`-almost everywhere (Wasserman, Theorem 12.7). -/
theorem ae_posteriorExpectedLoss_le_of_isBayesRule {Θ X A : Type*} [MeasurableSpace Θ]
    [MeasurableSpace X] [MeasurableSpace A] [StandardBorelSpace Θ] [Nonempty Θ]
    (P : Kernel Θ X) [IsFiniteKernel P] (π : Measure Θ) [IsFiniteMeasure π]
    {L : Θ → A → ℝ} (hL : Measurable (Function.uncurry L)) {f : X → A} (hf : Measurable f)
    (hf_int : Integrable (fun z : Θ × X ↦ L z.1 (f z.2)) (π ⊗ₘ P))
    (hbayes : ∀ (δ : X → A) (hδ : Measurable δ),
      Integrable (fun z : Θ × X ↦ L z.1 (δ z.2)) (π ⊗ₘ P) →
      bayesRisk (frequentistRisk P L) π (Kernel.deterministic f hf) ≤
        bayesRisk (frequentistRisk P L) π (Kernel.deterministic δ hδ))
    (a : A) (ha_int : Integrable (fun z : Θ × X ↦ L z.1 a) (π ⊗ₘ P)) :
    ∀ᵐ x ∂(P ∘ₘ π), posteriorExpectedLoss P π L x (f x) ≤ posteriorExpectedLoss P π L x a := by
  have hrf_sm : StronglyMeasurable fun x ↦ posteriorExpectedLoss P π L x (f x) := by
    have hsm : StronglyMeasurable fun w : X × Θ ↦ L w.2 (f w.1) :=
      (hL.comp (measurable_snd.prodMk (hf.comp measurable_fst))).stronglyMeasurable
    exact hsm.integral_kernel_prod_right' (κ := P†π)
  have hra_sm : StronglyMeasurable fun x ↦ posteriorExpectedLoss P π L x a := by
    have hsm : StronglyMeasurable fun w : X × Θ ↦ L w.2 a :=
      (hL.comp (measurable_snd.prodMk measurable_const)).stronglyMeasurable
    exact hsm.integral_kernel_prod_right' (κ := P†π)
  let S : Set X := {x | posteriorExpectedLoss P π L x a < posteriorExpectedLoss P π L x (f x)}
  have hS : MeasurableSet S := measurableSet_lt hra_sm.measurable hrf_sm.measurable
  let δa : X → A := fun x ↦ if x ∈ S then a else f x
  have hδa : Measurable δa := Measurable.ite hS measurable_const hf
  have hδa_int : Integrable (fun z : Θ × X ↦ L z.1 (δa z.2)) (π ⊗ₘ P) := by
    have hmeas : Measurable fun z : Θ × X ↦ L z.1 (δa z.2) :=
      hL.comp (measurable_fst.prodMk (hδa.comp measurable_snd))
    refine (ha_int.abs.add hf_int.abs).mono' hmeas.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs]
    dsimp only [δa]
    split_ifs
    · exact le_add_of_nonneg_right (abs_nonneg _)
    · exact le_add_of_nonneg_left (abs_nonneg _)
  obtain ⟨_, hpost_f, heq_f⟩ := bayesRisk_eq_integral_posteriorExpectedLoss P π hL hf hf_int
  obtain ⟨_, hpost_δ, heq_δ⟩ := bayesRisk_eq_integral_posteriorExpectedLoss P π hL hδa hδa_int
  have hle_risk := hbayes δa hδa hδa_int
  let g : X → ℝ := fun x ↦
    posteriorExpectedLoss P π L x (f x) - posteriorExpectedLoss P π L x (δa x)
  have hg_nn : ∀ x, 0 ≤ g x := fun x ↦ by
    dsimp only [g, δa]
    split_ifs with hx
    · exact sub_nonneg.mpr (le_of_lt hx)
    · rw [sub_self]
  have hg_int : Integrable g (P ∘ₘ π) := hpost_f.sub hpost_δ
  have hg_int_nonpos : ∫ x, g x ∂(P ∘ₘ π) ≤ 0 := by
    rw [integral_sub hpost_f hpost_δ, ← heq_f, ← heq_δ]
    linarith
  have hg_ae : g =ᵐ[P ∘ₘ π] 0 := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hg_nn) hg_int).mp
    (le_antisymm hg_int_nonpos (integral_nonneg hg_nn))
  filter_upwards [hg_ae] with x hgx
  by_contra hnot
  have hlt : posteriorExpectedLoss P π L x a < posteriorExpectedLoss P π L x (f x) := not_le.mp hnot
  have hx_eq : g x = 0 := hgx
  dsimp only [g, δa] at hx_eq
  split_ifs at hx_eq with h
  · linarith
  · exact False.elim (h hlt)

/-- **Converse Characterization of Bayes Rules for Countable Action Spaces (No `f_star` Needed)**
(Wasserman, Theorem 12.7): on a countable action space `A`, if `f` is Bayes-optimal against
deterministic rules and each constant action has integrable joint loss, then `f` minimizes posterior
expected loss `(P ∘ₘ π)`-a.e. -/
theorem ae_isPosteriorRiskMinimizer_of_isBayesRule_of_countable {Θ X A : Type*}
    [MeasurableSpace Θ] [MeasurableSpace X] [MeasurableSpace A] [Countable A]
    [StandardBorelSpace Θ] [Nonempty Θ] (P : Kernel Θ X) [IsFiniteKernel P]
    (π : Measure Θ) [IsFiniteMeasure π] {L : Θ → A → ℝ} (hL : Measurable (Function.uncurry L))
    {f : X → A} (hf : Measurable f)
    (hf_int : Integrable (fun z : Θ × X ↦ L z.1 (f z.2)) (π ⊗ₘ P))
    (ha_int : ∀ a : A, Integrable (fun z : Θ × X ↦ L z.1 a) (π ⊗ₘ P))
    (hbayes : ∀ (δ : X → A) (hδ : Measurable δ),
      Integrable (fun z : Θ × X ↦ L z.1 (δ z.2)) (π ⊗ₘ P) →
      bayesRisk (frequentistRisk P L) π (Kernel.deterministic f hf) ≤
        bayesRisk (frequentistRisk P L) π (Kernel.deterministic δ hδ)) :
    IsPosteriorRiskMinimizer P π L f := by
  have hae_f := ae_integrable_fiber_of_compProd P π hL hf hf_int
  have hae_all : ∀ᵐ x ∂(P ∘ₘ π),
      ∀ a : A, posteriorExpectedLoss P π L x (f x) ≤ posteriorExpectedLoss P π L x a :=
    ae_all_iff.mpr fun a ↦
      ae_posteriorExpectedLoss_le_of_isBayesRule P π hL hf hf_int hbayes a (ha_int a)
  refine ⟨hf, ?_⟩
  filter_upwards [hae_f, hae_all] with x hfx hx_all
  exact ⟨hfx, fun a _ ↦ hx_all a⟩

/-- **Converse Characterization of Bayes Rules for Separable Action Spaces (No `f_star` Needed)**
(Wasserman, Theorem 12.7): on a separable topological action space `A`, if `f` is Bayes-optimal
against deterministic rules, each constant action has integrable joint loss, and `a ↦ r(a | x)`
is continuous `(P ∘ₘ π)`-a.e., then `f` minimizes posterior expected loss `(P ∘ₘ π)`-a.e. -/
theorem ae_isPosteriorRiskMinimizer_of_isBayesRule_of_separable {Θ X A : Type*}
    [MeasurableSpace Θ] [MeasurableSpace X] [TopologicalSpace A]
    [TopologicalSpace.SeparableSpace A] [MeasurableSpace A] [StandardBorelSpace Θ] [Nonempty Θ]
    (P : Kernel Θ X) [IsFiniteKernel P] (π : Measure Θ) [IsFiniteMeasure π]
    {L : Θ → A → ℝ} (hL : Measurable (Function.uncurry L))
    {f : X → A} (hf : Measurable f)
    (hf_int : Integrable (fun z : Θ × X ↦ L z.1 (f z.2)) (π ⊗ₘ P))
    (ha_int : ∀ a : A, Integrable (fun z : Θ × X ↦ L z.1 a) (π ⊗ₘ P))
    (hcont : ∀ᵐ x ∂(P ∘ₘ π), Continuous fun a ↦ posteriorExpectedLoss P π L x a)
    (hbayes : ∀ (δ : X → A) (hδ : Measurable δ),
      Integrable (fun z : Θ × X ↦ L z.1 (δ z.2)) (π ⊗ₘ P) →
      bayesRisk (frequentistRisk P L) π (Kernel.deterministic f hf) ≤
        bayesRisk (frequentistRisk P L) π (Kernel.deterministic δ hδ)) :
    IsPosteriorRiskMinimizer P π L f := by
  have hae_f := ae_integrable_fiber_of_compProd P π hL hf hf_int
  by_cases hne : Nonempty A
  · let _ : Nonempty A := hne
    obtain ⟨s, hs⟩ := TopologicalSpace.exists_dense_seq A
    have hae_seq : ∀ᵐ x ∂(P ∘ₘ π),
        ∀ n : ℕ, posteriorExpectedLoss P π L x (f x) ≤ posteriorExpectedLoss P π L x (s n) :=
      ae_all_iff.mpr fun n ↦
        ae_posteriorExpectedLoss_le_of_isBayesRule P π hL hf hf_int hbayes (s n) (ha_int (s n))
    refine ⟨hf, ?_⟩
    filter_upwards [hae_f, hcont, hae_seq] with x hfx hx_cont hx_seq
    refine ⟨hfx, fun a _ ↦ ?_⟩
    have hclosed : IsClosed {b : A | posteriorExpectedLoss P π L x (f x) ≤
        posteriorExpectedLoss P π L x b} :=
      isClosed_le continuous_const hx_cont
    have hsub : Set.range s ⊆ {b : A | posteriorExpectedLoss P π L x (f x) ≤
        posteriorExpectedLoss P π L x b} := by
      rintro _ ⟨n, rfl⟩
      exact hx_seq n
    have hcl := hclosed.closure_subset_iff.mpr hsub
    rw [hs.closure_eq] at hcl
    exact hcl (Set.mem_univ a)
  · refine ⟨hf, ?_⟩
    filter_upwards [hae_f] with x hfx
    exact ⟨hfx, fun a _ ↦ False.elim (hne ⟨a⟩)⟩

/-- **Posterior Mean Minimizes Squared-Error Bayes Risk** (Wasserman, Theorem 12.8). -/
theorem posteriorMean_isBayesRule_sqLoss {X : Type*} [MeasurableSpace X]
    (P : Kernel ℝ X) (π : Measure ℝ) [IsFiniteMeasure π] [IsMarkovKernel P]
    (hπ : Integrable (fun z : ℝ × X ↦ z.1 ^ 2) (π ⊗ₘ P)) :
    (∀ (δ : X → ℝ) (hδ : Measurable δ),
      Integrable (fun z : ℝ × X ↦ (δ z.2 - z.1) ^ 2) (π ⊗ₘ P) →
      bayesRisk (frequentistRisk P (fun t a ↦ (a - t) ^ 2)) π
          (Kernel.deterministic (Ch11.posteriorMean P π) (Ch11.measurable_posteriorMean P π)) ≤
        bayesRisk (frequentistRisk P (fun t a ↦ (a - t) ^ 2)) π
          (Kernel.deterministic δ hδ)) ∧
    TauCeti.IsBayesRule
      (fun d : {δ : X → ℝ // Measurable δ ∧
          Integrable (fun z : ℝ × X ↦ (δ z.2 - z.1) ^ 2) (π ⊗ₘ P)} ↦
        frequentistRisk P (fun t a ↦ (a - t) ^ 2) (Kernel.deterministic d.val d.property.1))
      π ⟨Ch11.posteriorMean P π, Ch11.measurable_posteriorMean P π,
        by
          have hint := Ch11.integrable_posteriorMean_sub_sq_compProd P π hπ
          simpa only [sub_sq] using hint⟩ := by
  have hle : ∀ (δ : X → ℝ) (hδ : Measurable δ),
      Integrable (fun z : ℝ × X ↦ (δ z.2 - z.1) ^ 2) (π ⊗ₘ P) →
      bayesRisk (frequentistRisk P (fun t a ↦ (a - t) ^ 2)) π
          (Kernel.deterministic (Ch11.posteriorMean P π) (Ch11.measurable_posteriorMean P π)) ≤
        bayesRisk (frequentistRisk P (fun t a ↦ (a - t) ^ 2)) π
          (Kernel.deterministic δ hδ) := by
    intro δ hδ hδ_int
    exact Ch11.integral_risk_posteriorMean_le P π hπ hδ hδ_int
  have hpm_int : Integrable (fun z : ℝ × X ↦ (Ch11.posteriorMean P π z.2 - z.1) ^ 2) (π ⊗ₘ P) :=
    Ch11.integrable_posteriorMean_sub_sq_compProd P π hπ
  have hpm_risk :=
    (bayesRisk_eq_integral_posteriorExpectedLoss P π (L := fun t a : ℝ ↦ (a - t) ^ 2)
      (by fun_prop) (Ch11.measurable_posteriorMean P π) hpm_int).1
  exact ⟨hle, hpm_risk, fun d _ ↦ hle d.val d.property.1 d.property.2⟩

/-- A real number `m` is a **median** of a probability measure `μ` on `ℝ` if
`μ((-∞, m]) ≥ 1/2` and `μ([m, ∞)) ≥ 1/2` (Wasserman, Theorem 12.8). -/
def IsMedian (μ : Measure ℝ) (m : ℝ) : Prop :=
  (1 / 2 : ℝ) ≤ μ.real (Set.Iic m) ∧ (1 / 2 : ℝ) ≤ μ.real (Set.Ici m)

/-- Every probability measure on `ℝ` admits a median `μ.quantile (1/2)` (Wasserman, Thm. 12.8). -/
theorem exists_isMedian (μ : Measure ℝ) [IsProbabilityMeasure μ] : ∃ m : ℝ, IsMedian μ m := by
  refine ⟨μ.quantile (1 / 2), ?_⟩
  have hmem : μ.quantile (1 / 2) ∈ Set.Icc (μ.quantile (1 / 2)) (μ.upperQuantile (1 / 2)) :=
    Set.left_mem_Icc.mpr (Measure.quantile_le_upperQuantile μ (by norm_num) (by norm_num))
  have hiff := (Measure.mem_Icc_quantile_upperQuantile_iff (μ := μ)
    (t := (1 / 2 : ℝ)) (x := μ.quantile (1 / 2)) (by norm_num) (by norm_num)).mp hmem
  simpa only [IsMedian, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using hiff

/-- **Median Minimizes `L¹` Expected Absolute Error** (Wasserman, Theorem 12.8):
for `m` a median of `μ` and integrable `id` under `μ`, `∫ |θ - m| dμ ≤ ∫ |θ - a| dμ`. -/
theorem integral_abs_sub_median_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {m : ℝ} (hm : IsMedian μ m) (a : ℝ) :
    ∫ θ, |θ - m| ∂μ ≤ ∫ θ, |θ - a| ∂μ := by
  have him : Integrable (fun θ : ℝ ↦ |θ - m|) μ := (hμ.sub (integrable_const m)).norm
  have hia : Integrable (fun θ : ℝ ↦ |θ - a|) μ := (hμ.sub (integrable_const a)).norm
  rw [← sub_nonneg, ← integral_sub hia him]
  rcases le_total m a with hma | ham
  · have hpt : ∀ θ : ℝ,
        (a - m) * ((Set.Iic m).indicator (fun _ ↦ (1 : ℝ)) θ -
          (Set.Ioi m).indicator (fun _ ↦ (1 : ℝ)) θ) ≤ |θ - a| - |θ - m| := fun θ ↦ by
      by_cases h1 : θ ≤ m
      · have h2 : θ ≤ a := h1.trans hma
        simp only [Set.indicator_of_mem (Set.mem_Iic.mpr h1),
          Set.indicator_of_notMem (Set.notMem_Ioi.mpr h1), sub_zero, mul_one]
        rw [abs_of_nonpos (sub_nonpos.mpr h2), abs_of_nonpos (sub_nonpos.mpr h1)]
        linarith
      · have hθm : m < θ := lt_of_not_ge h1
        simp only [Set.indicator_of_notMem (Set.notMem_Iic.mpr hθm),
          Set.indicator_of_mem (Set.mem_Ioi.mpr hθm), zero_sub, mul_neg, mul_one]
        rw [abs_of_pos (sub_pos.mpr hθm)]
        rcases le_or_gt θ a with h2 | h2
        · rw [abs_of_nonpos (sub_nonpos.mpr h2)]
          linarith
        · rw [abs_of_pos (sub_pos.mpr h2)]
          linarith
    have hi_ind1 : Integrable (fun θ : ℝ ↦ (Set.Iic m).indicator (fun _ ↦ (1 : ℝ)) θ) μ :=
      (integrable_const (1 : ℝ)).indicator measurableSet_Iic
    have hi_ind2 : Integrable (fun θ : ℝ ↦ (Set.Ioi m).indicator (fun _ ↦ (1 : ℝ)) θ) μ :=
      (integrable_const (1 : ℝ)).indicator measurableSet_Ioi
    have hint_lhs : Integrable (fun θ : ℝ ↦
        (a - m) * ((Set.Iic m).indicator (fun _ ↦ (1 : ℝ)) θ -
          (Set.Ioi m).indicator (fun _ ↦ (1 : ℝ)) θ)) μ :=
      (hi_ind1.sub hi_ind2).const_mul (a - m)
    have hle := integral_mono hint_lhs (hia.sub him) hpt
    have hcompl : μ.real (Set.Ioi m) = 1 - μ.real (Set.Iic m) := by
      rw [← Set.compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ]
    have hlhs : ∫ θ, (a - m) * ((Set.Iic m).indicator (fun _ ↦ (1 : ℝ)) θ -
        (Set.Ioi m).indicator (fun _ ↦ (1 : ℝ)) θ) ∂μ =
        (a - m) * (2 * μ.real (Set.Iic m) - 1) := by
      rw [integral_const_mul, integral_sub hi_ind1 hi_ind2,
        integral_indicator measurableSet_Iic, integral_indicator measurableSet_Ioi,
        setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one, hcompl]
      ring
    have hnonneg : 0 ≤ (a - m) * (2 * μ.real (Set.Iic m) - 1) :=
      mul_nonneg (sub_nonneg.mpr hma) (by linarith [hm.1])
    exact hnonneg.trans (hlhs ▸ hle)
  · have hpt : ∀ θ : ℝ,
        (m - a) * ((Set.Ici m).indicator (fun _ ↦ (1 : ℝ)) θ -
          (Set.Iio m).indicator (fun _ ↦ (1 : ℝ)) θ) ≤ |θ - a| - |θ - m| := fun θ ↦ by
      by_cases h1 : m ≤ θ
      · have h2 : a ≤ θ := ham.trans h1
        simp only [Set.indicator_of_mem (Set.mem_Ici.mpr h1),
          Set.indicator_of_notMem (Set.notMem_Iio.mpr h1), sub_zero, mul_one]
        rw [abs_of_nonneg (sub_nonneg.mpr h2), abs_of_nonneg (sub_nonneg.mpr h1)]
        linarith
      · have hθm : θ < m := lt_of_not_ge h1
        simp only [Set.indicator_of_notMem (Set.notMem_Ici.mpr hθm),
          Set.indicator_of_mem (Set.mem_Iio.mpr hθm), zero_sub, mul_neg, mul_one]
        rw [abs_of_neg (sub_neg.mpr hθm)]
        rcases le_or_gt a θ with h2 | h2
        · rw [abs_of_nonneg (sub_nonneg.mpr h2)]
          linarith
        · rw [abs_of_neg (sub_neg.mpr h2)]
          linarith
    have hi_ind1 : Integrable (fun θ : ℝ ↦ (Set.Ici m).indicator (fun _ ↦ (1 : ℝ)) θ) μ :=
      (integrable_const (1 : ℝ)).indicator measurableSet_Ici
    have hi_ind2 : Integrable (fun θ : ℝ ↦ (Set.Iio m).indicator (fun _ ↦ (1 : ℝ)) θ) μ :=
      (integrable_const (1 : ℝ)).indicator measurableSet_Iio
    have hint_lhs : Integrable (fun θ : ℝ ↦
        (m - a) * ((Set.Ici m).indicator (fun _ ↦ (1 : ℝ)) θ -
          (Set.Iio m).indicator (fun _ ↦ (1 : ℝ)) θ)) μ :=
      (hi_ind1.sub hi_ind2).const_mul (m - a)
    have hle := integral_mono hint_lhs (hia.sub him) hpt
    have hcompl : μ.real (Set.Iio m) = 1 - μ.real (Set.Ici m) := by
      rw [← Set.compl_Ici, measureReal_compl measurableSet_Ici, probReal_univ]
    have hlhs : ∫ θ, (m - a) * ((Set.Ici m).indicator (fun _ ↦ (1 : ℝ)) θ -
        (Set.Iio m).indicator (fun _ ↦ (1 : ℝ)) θ) ∂μ =
        (m - a) * (2 * μ.real (Set.Ici m) - 1) := by
      rw [integral_const_mul, integral_sub hi_ind1 hi_ind2,
        integral_indicator measurableSet_Ici, integral_indicator measurableSet_Iio,
        setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one, hcompl]
      ring
    have hnonneg : 0 ≤ (m - a) * (2 * μ.real (Set.Ici m) - 1) :=
      mul_nonneg (sub_nonneg.mpr ham) (by linarith [hm.2])
    exact hnonneg.trans (hlhs ▸ hle)

/-- **Posterior Median Minimizes `L¹` Bayes Risk** (Wasserman, Theorem 12.8):
any measurable posterior median `δ_star` yields an `IsPosteriorRiskMinimizer` under
`L(θ, a) = |a - θ|`, minimizing `L¹` Bayes risk over all measurable estimators of integrable
joint `L¹` loss and over all Markov kernels with integrable fiber loss. -/
theorem posteriorMedian_isBayesRule_absLoss {X : Type*} [MeasurableSpace X]
    (P : Kernel ℝ X) (π : Measure ℝ) [IsFiniteMeasure π] [IsMarkovKernel P]
    (hπ : Integrable (fun z : ℝ × X ↦ |z.1|) (π ⊗ₘ P))
    {δ_star : X → ℝ} (hδ_star : Measurable δ_star)
    (hδ_star_int : Integrable (fun z : ℝ × X ↦ |δ_star z.2 - z.1|) (π ⊗ₘ P))
    (hmed : ∀ᵐ x ∂(P ∘ₘ π), IsMedian ((P†π) x) (δ_star x)) :
    IsPosteriorRiskMinimizer P π (fun θ a ↦ |a - θ|) δ_star ∧
      (∀ (δ : X → ℝ) (hδ : Measurable δ),
        Integrable (fun z : ℝ × X ↦ |δ z.2 - z.1|) (π ⊗ₘ P) →
        bayesRisk (frequentistRisk P (fun θ a ↦ |a - θ|)) π
            (Kernel.deterministic δ_star hδ_star) ≤
          bayesRisk (frequentistRisk P (fun θ a ↦ |a - θ|)) π
            (Kernel.deterministic δ hδ)) ∧
      (∀ (κ : Kernel X ℝ) [IsMarkovKernel κ],
        (∀ᵐ θ ∂π, Integrable (fun a ↦ |a - θ|) ((κ ∘ₖ P) θ)) →
        Integrable (frequentistRisk P (fun θ a ↦ |a - θ|) κ) π →
        bayesRisk (frequentistRisk P (fun θ a ↦ |a - θ|)) π
            (Kernel.deterministic δ_star hδ_star) ≤
          bayesRisk (frequentistRisk P (fun θ a ↦ |a - θ|)) π κ) := by
  have hL : Measurable (Function.uncurry fun θ a : ℝ ↦ |a - θ|) := by fun_prop
  have hint_post := integrable_swap_compProd_posterior P π (by fun_prop) hπ
  have hint_post_prod : Integrable (fun w : X × ℝ ↦ |w.2|)
      ((Kernel.const Unit (P ∘ₘ π) ⊗ₖ (P†π).prodMkLeft Unit) ()) := by
    simpa only [Measure.compProd] using hint_post
  have hae_norm : ∀ᵐ x ∂(P ∘ₘ π), Integrable (fun θ : ℝ ↦ |θ|) ((P†π) x) := by
    simpa only [Kernel.prodMkLeft_apply, Kernel.const_apply] using hint_post_prod.ae_of_compProd
  have hae_int : ∀ᵐ x ∂(P ∘ₘ π), Integrable id ((P†π) x) := by
    filter_upwards [hae_norm] with x hx
    exact hx.mono continuous_id.aestronglyMeasurable (ae_of_all _ fun θ ↦ by simp)
  have hmin : IsPosteriorRiskMinimizer P π (fun θ a ↦ |a - θ|) δ_star := by
    refine ⟨hδ_star, ?_⟩
    filter_upwards [hmed, hae_int] with x hxm hxi
    have hint_abs (a : ℝ) : Integrable (fun θ ↦ |a - θ|) ((P†π) x) :=
      ((integrable_const a).sub hxi).abs
    refine ⟨hint_abs (δ_star x), fun a _ ↦ ?_⟩
    simpa only [posteriorExpectedLoss, abs_sub_comm] using
      integral_abs_sub_median_le hxi hxm a
  have h1 := (isBayesRule_of_isPosteriorRiskMinimizer P π hL hmin hδ_star_int).1
  have h2 := (isBayesRule_of_isPosteriorRiskMinimizer_markov P π hL
    (fun _ _ ↦ abs_nonneg _) hmin hδ_star_int).2.2
  exact ⟨hmin, h1, h2⟩

/-- **Zero–One Classification Loss** `L(θ, a) = 1_{θ ≠ a}` (Wasserman, Theorem 12.8). -/
def zeroOneLoss {Θ : Type*} [DecidableEq Θ] (θ a : Θ) : ℝ :=
  if θ = a then 0 else 1

/-- Under zero–one loss, `∫ L(θ, a) dμ(θ) = 1 - μ({a})` (Wasserman, Theorem 12.8). -/
theorem integral_zeroOneLoss_eq_one_sub_measureReal {Θ : Type*} [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] [DecidableEq Θ] (μ : Measure Θ) [IsProbabilityMeasure μ]
    (a : Θ) :
    ∫ θ, zeroOneLoss θ a ∂μ = 1 - μ.real {a} := by
  have hind : (fun θ : Θ ↦ zeroOneLoss θ a) =
      fun θ ↦ 1 - ({a} : Set Θ).indicator (fun _ ↦ (1 : ℝ)) θ := by
    ext θ
    simp only [zeroOneLoss, Set.indicator_apply, Set.mem_singleton_iff]
    split_ifs <;> ring
  rw [hind, integral_sub (integrable_const 1)
    ((integrable_const 1).indicator (measurableSet_singleton a)),
    integral_const, probReal_univ, smul_eq_mul, mul_one,
    integral_indicator (measurableSet_singleton a), setIntegral_const, smul_eq_mul, mul_one]

/-- Minimizing expected zero–one loss is equivalent to maximizing point mass `μ({a})`
(Wasserman, Theorem 12.8). -/
theorem posteriorMode_minimizes_zeroOneLoss {Θ : Type*} [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] [DecidableEq Θ] (μ : Measure Θ) [IsProbabilityMeasure μ]
    (a_star a : Θ) :
    ∫ θ, zeroOneLoss θ a_star ∂μ ≤ ∫ θ, zeroOneLoss θ a ∂μ ↔ μ.real {a} ≤ μ.real {a_star} := by
  rw [integral_zeroOneLoss_eq_one_sub_measureReal μ a_star,
    integral_zeroOneLoss_eq_one_sub_measureReal μ a]
  constructor <;> intro h <;> linarith

/-- **Posterior Mode Minimizes 0–1 Bayes Risk** (Wasserman, Theorem 12.8):
any measurable posterior mode `δ_star` yields an `IsPosteriorRiskMinimizer`, Mathlib
`IsArgminEstimator`, and full `TauCeti.IsBayesRule` across ALL Markov kernels `κ` under 0–1 loss. -/
theorem posteriorMode_isBayesRule_zeroOneLoss {Θ X : Type*} [MeasurableSpace Θ]
    [MeasurableSpace X] [MeasurableSingletonClass Θ] [DecidableEq Θ] [StandardBorelSpace Θ]
    [Nonempty Θ] (P : Kernel Θ X) [IsMarkovKernel P] (π : Measure Θ) [IsFiniteMeasure π]
    (hL : Measurable (Function.uncurry (zeroOneLoss (Θ := Θ))))
    {δ_star : X → Θ} (hδ_star : Measurable δ_star)
    (hmode : ∀ᵐ x ∂(P ∘ₘ π), ∀ a : Θ, ((P†π) x).real {a} ≤ ((P†π) x).real {δ_star x}) :
    IsPosteriorRiskMinimizer P π zeroOneLoss δ_star ∧
      TauCeti.IsBayesRule
        (fun κ : {κ : Kernel X Θ // IsMarkovKernel κ} ↦ frequentistRisk P zeroOneLoss κ.val) π
        ⟨Kernel.deterministic δ_star hδ_star, inferInstance⟩ := by
  have h₀ : ∀ θ a : Θ, 0 ≤ zeroOneLoss θ a := fun θ a ↦ by
    dsimp only [zeroOneLoss]; split_ifs <;> norm_num
  have hC : ∀ θ a : Θ, zeroOneLoss θ a ≤ 1 := fun θ a ↦ by
    dsimp only [zeroOneLoss]; split_ifs <;> norm_num
  have h_min : IsPosteriorRiskMinimizer P π zeroOneLoss δ_star := by
    refine ⟨hδ_star, ?_⟩
    filter_upwards [hmode] with x hx
    have hint_ZO (a : Θ) : Integrable (fun θ ↦ zeroOneLoss θ a) ((P†π) x) :=
      Integrable.of_bound
        (hL.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable 1
        (ae_of_all _ fun θ ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (h₀ θ a)]
          exact hC θ a)
    refine ⟨hint_ZO (δ_star x), fun a _ ↦ ?_⟩
    exact (posteriorMode_minimizes_zeroOneLoss ((P†π) x) (δ_star x) a).mpr (hx a)
  have hf_int : Integrable (fun z : Θ × X ↦ zeroOneLoss z.1 (δ_star z.2)) (π ⊗ₘ P) :=
    Integrable.of_bound
      (hL.comp (measurable_fst.prodMk (hδ_star.comp measurable_snd))).aestronglyMeasurable 1
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (h₀ z.1 (δ_star z.2))]
        exact hC z.1 (δ_star z.2))
  have hargmin := (isBayesRule_of_isPosteriorRiskMinimizer_markov P π hL h₀ h_min hf_int).1
  exact ⟨h_min, isBayesRule_of_isArgminEstimator P hL h₀ hC hargmin⟩

/-- **Posterior Mode Minimizes 0–1 Bayes Risk on Countable Discrete Parameter Spaces**
(Wasserman, Theorem 12.8). -/
theorem posteriorMode_isBayesRule_zeroOneLoss_of_countable {Θ X : Type*} [Countable Θ]
    [MeasurableSpace Θ] [MeasurableSingletonClass Θ] [DecidableEq Θ] [MeasurableSpace X]
    [StandardBorelSpace Θ] [Nonempty Θ] (P : Kernel Θ X) [IsMarkovKernel P]
    (π : Measure Θ) [IsFiniteMeasure π] {δ_star : X → Θ} (hδ_star : Measurable δ_star)
    (hmode : ∀ᵐ x ∂(P ∘ₘ π), ∀ a : Θ, ((P†π) x).real {a} ≤ ((P†π) x).real {δ_star x}) :
    IsPosteriorRiskMinimizer P π zeroOneLoss δ_star ∧
      TauCeti.IsBayesRule
        (fun κ : {κ : Kernel X Θ // IsMarkovKernel κ} ↦ frequentistRisk P zeroOneLoss κ.val) π
        ⟨Kernel.deterministic δ_star hδ_star, inferInstance⟩ :=
  posteriorMode_isBayesRule_zeroOneLoss P π (measurable_of_countable _) hδ_star hmode

end PosteriorRiskAndLossOptimality

end AllOfStatistics.Ch12
