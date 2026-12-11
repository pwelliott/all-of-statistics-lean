/-
Copyright (c) 2026 All of Statistics Formalization Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: All of Statistics Formalization Contributors
-/
module

public import AllOfStatistics.Ch06_Models
public import AllOfStatistics.Ch09_Parametric
public import AllOfStatistics.Ch14_Multivariate
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.Probability.CentralLimitTheorem.Lindeberg
public import TauCeti.Probability.Distributions.Gaussian.ChiSquared
public import TauCeti.Probability.Distributions.Gaussian.Isotropic
public import TauCeti.Probability.Distributions.Gaussian.Projection

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Portmanteau
import TauCeti.MeasureTheory.Function.LpSeminorm.Truncation
import TauCeti.Probability.Distributions.ChiSquared.Basic

/-!
# Chapter 13: Linear Regression

Formalization of linear regression and ordinary least squares (OLS) from Chapter 13
of Larry Wasserman's *All of Statistics*.

## Main definitions

* `AllOfStatistics.Ch13.olsObjective`: the residual sum of squares `‖y - X β‖₂²`.
* `AllOfStatistics.Ch13.IsSimpleLinearRegression`: random-design simple linear regression
  conditional moment model (Def. 13.1).
* `AllOfStatistics.Ch13.slrObjective`, `AllOfStatistics.Ch13.slrBeta0`,
  `AllOfStatistics.Ch13.slrBeta1`, `AllOfStatistics.Ch13.slrRSS`,
  `AllOfStatistics.Ch13.slrSigmaSqHat`, `AllOfStatistics.Ch13.slrBeta0StdErr`,
  `AllOfStatistics.Ch13.slrBeta1StdErr`, `AllOfStatistics.Ch13.slrBeta0StdErrHat`,
  `AllOfStatistics.Ch13.slrBeta1StdErrHat`, `AllOfStatistics.Ch13.slrPredHat`,
  `AllOfStatistics.Ch13.slrPredStdErr`, `AllOfStatistics.Ch13.slrPredictionInterval`:
  simple linear regression estimators, standard errors, and prediction intervals.
* `AllOfStatistics.Ch13.slrGaussianLogLik`, `AllOfStatistics.Ch13.slrGaussianDensity`:
  Gaussian simple linear regression log-likelihood and conditional density.
* `AllOfStatistics.Ch13.multipleOLS`, `AllOfStatistics.Ch13.hatMatrix`,
  `AllOfStatistics.Ch13.multipleRSS`, `AllOfStatistics.Ch13.multipleSigmaSqHat`:
  closed-form multiple OLS estimator `(Xᵀ X)⁻¹ Xᵀ Y`, projection matrix, RSS, and `σ̂²`.
* `AllOfStatistics.Ch13.linearSmootherCp`: Mallows' `C_p` / Gaussian AIC risk estimator
  for a linear smoother `Ŷ(y) = L y`.
* `AllOfStatistics.Ch13.aicScore`, `AllOfStatistics.Ch13.expectedLogLik`,
  `AllOfStatistics.Ch13.gaussianLinearModelAIC`: parametric Akaike Information Criterion,
  out-of-sample expected log-likelihood, and Gaussian linear-model AIC.

## Main results

* `AllOfStatistics.Ch13.IsSimpleLinearRegression.condExp_response`,
  `AllOfStatistics.Ch13.IsSimpleLinearRegression.unconditional_moments`: conditional and
  unconditional moments for random-design simple linear regression (Def. 13.1).
* `AllOfStatistics.Ch13.ols_minimizer_iff_normal_eq`: **OLS Normal Equations Characterization** —
  `β_hat` minimizes `olsObjective X y` over `EuclideanSpace ℝ (Fin p)` if and only if
  `Xᵀ *ᵥ (X *ᵥ β_hat.ofLp) = Xᵀ *ᵥ y.ofLp`.
* `AllOfStatistics.Ch13.slr_ols_unique_minimizer`: closed-form simple OLS minimizer (Thm 13.4).
* `AllOfStatistics.Ch13.slr_ols_mean_and_cov`, `AllOfStatistics.Ch13.slr_ols_covMatrix`,
  `AllOfStatistics.Ch13.slr_ols_condMean_and_condCov`: unbiasedness, `2×2` covariance, and
  random-design conditional moments of SLR (Thm 13.8).
* `AllOfStatistics.Ch13.slr_sigmaSqHat_unbiased`: unbiasedness of `RSS / (n - 2)` (Thm 13.4).
* `AllOfStatistics.Ch13.slr_ols_eq_mle`, `AllOfStatistics.Ch13.slr_ols_eq_mle_joint_unique`,
  `AllOfStatistics.Ch13.slr_ols_isMLE_gaussian`: joint equivalence and uniqueness of OLS and
  Gaussian MLE + `Ch09.IsMLE` bridge (Thm 13.7).
* `AllOfStatistics.Ch13.slr_prediction_variance`,
  `AllOfStatistics.Ch13.slr_prediction_error_hasLaw_gaussian`,
  `AllOfStatistics.Ch13.slr_prediction_interval_exact_coverage`,
  `AllOfStatistics.Ch13.slr_prediction_interval_asymptotic_coverage_gaussian`,
  `AllOfStatistics.Ch13.slr_prediction_interval_asymptotic_coverage`,
  `AllOfStatistics.Ch13.slr_prediction_interval_asymptotic_coverage_of_model`:
  exact Gaussian and asymptotic `1 - α` prediction intervals (Thm 13.11).
* `AllOfStatistics.Ch13.slr_ols_weakly_consistent`,
  `AllOfStatistics.Ch13.slr_ols_weakly_consistent_of_model`,
  `AllOfStatistics.Ch13.slr_ols_hasLaw_gaussian`,
  `AllOfStatistics.Ch13.slr_beta1_asymptotically_normal`,
  `AllOfStatistics.Ch13.slr_beta0_asymptotically_normal`,
  `AllOfStatistics.Ch13.slr_beta1_isAsymptoticallyNormal`,
  `AllOfStatistics.Ch13.slr_beta0_isAsymptoticallyNormal`,
  `AllOfStatistics.Ch13.slrRSS_div_sigmaSq_hasLaw_chiSquared`,
  `AllOfStatistics.Ch13.slr_sigmaSqHat_hasLaw_chiSquared`,
  `AllOfStatistics.Ch13.slr_sigmaSqHat_weakly_consistent`,
  `AllOfStatistics.Ch13.slr_sqrt_sigmaSqHat_weakly_consistent`,
  `AllOfStatistics.Ch13.slr_beta1_studentized_asymptotically_normal`,
  `AllOfStatistics.Ch13.slr_beta0_studentized_asymptotically_normal`,
  `AllOfStatistics.Ch13.slr_beta1_ci_asymptotic_coverage`,
  `AllOfStatistics.Ch13.slr_beta0_ci_asymptotic_coverage`:
  consistency, Gaussian law, Lindeberg asymptotic normality, `χ²` residual variance,
  and studentized `1 - α` confidence intervals for simple OLS (Thm 13.9).
* `AllOfStatistics.Ch13.multipleOLS_unique_minimizer`,
  `AllOfStatistics.Ch13.multipleOLS_mean_and_covMatrix`,
  `AllOfStatistics.Ch13.multipleOLS_sigmaSqHat_unbiased`,
  `AllOfStatistics.Ch13.multipleOLS_hasLaw_multivariateGaussian`,
  `AllOfStatistics.Ch13.multipleOLS_asymptotically_normal`,
  `AllOfStatistics.Ch13.gauss_markov_blue`: multiple OLS optimality, unbiasedness, covariance,
  `σ̂²` unbiasedness, MVN law, Lindeberg CLT, and Gauss–Markov BLUE theorem (Thm 13.13 / Ch. 13).
* `AllOfStatistics.Ch13.training_error_optimism_and_bias`: exact optimism identity and downward
  bias of training error (Thm 13.15).
* `AllOfStatistics.Ch13.linearSmoother_cp_unbiased`,
  `AllOfStatistics.Ch13.aic_optimism_tendstoInDistribution_chiSquared`,
  `AllOfStatistics.Ch13.aic_asymptotically_unbiased_of_hessian_lipschitz`,
  `AllOfStatistics.Ch13.aic_klDiv_asymptotically_unbiased`,
  `AllOfStatistics.Ch13.gaussianLinearModelAIC_eq_sub_cp`,
  `AllOfStatistics.Ch13.gaussianLinearModelAIC_unbiased_kl_predictive`:
  parametric AIC asymptotic unbiasedness for expected KL predictive risk, `χ²_p` optimism limit,
  and exact Gaussian linear-model AIC / `C_p` equivalence (Thm 13.18).
-/

@[expose] public section

open Matrix WithLp
open scoped RealInnerProductSpace

namespace AllOfStatistics.Ch13

/-- The **ordinary least squares (OLS) objective** (residual sum of squares):
`‖y - X β‖₂²` for a design matrix `X : Matrix (Fin n) (Fin p) ℝ`, response vector
`y : EuclideanSpace ℝ (Fin n)`, and parameter vector `β : EuclideanSpace ℝ (Fin p)`. -/
noncomputable def olsObjective {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (β : EuclideanSpace ℝ (Fin p)) : ℝ :=
  ‖y - WithLp.toLp 2 (X.mulVec β.ofLp)‖ ^ 2

/-- Adjoint identity for Euclidean inner products: `⟪r, X d⟫ = (Xᵀ r) ⬝ᵥ d`. -/
private theorem inner_toLp_mulVec {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (d : Fin p → ℝ) :
    ⟪r, WithLp.toLp 2 (X *ᵥ d)⟫ = (Xᵀ *ᵥ r.ofLp) ⬝ᵥ d := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, ofLp_toLp, star_trivial,
    dotProduct_comm, dotProduct_mulVec, mulVec_transpose]

/-- Quadratic expansion of the OLS objective around `β_hat` along perturbation `δ`. -/
private theorem olsObjective_add {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (β_hat δ : EuclideanSpace ℝ (Fin p)) :
    olsObjective X y (β_hat + δ) =
      olsObjective X y β_hat - 2 * ((Xᵀ *ᵥ (y - WithLp.toLp 2 (X.mulVec β_hat.ofLp)).ofLp) ⬝ᵥ
        δ.ofLp) + ‖WithLp.toLp 2 (X *ᵥ δ.ofLp)‖ ^ 2 := by
  have hsub : y - WithLp.toLp 2 (X.mulVec (β_hat + δ).ofLp) =
      (y - WithLp.toLp 2 (X.mulVec β_hat.ofLp)) - WithLp.toLp 2 (X *ᵥ δ.ofLp) := by
    rw [WithLp.ofLp_add, Matrix.mulVec_add, WithLp.toLp_add]
    abel
  simp only [olsObjective, hsub, norm_sub_sq_real, inner_toLp_mulVec]

/-- **OLS Normal Equations Characterization** (Wasserman, Chapter 13):
A parameter vector `β_hat : EuclideanSpace ℝ (Fin p)` minimizes the residual sum of squares
`olsObjective X y β` over all `β : EuclideanSpace ℝ (Fin p)` if and only if it satisfies the
normal equations `Xᵀ *ᵥ (X *ᵥ β_hat.ofLp) = Xᵀ *ᵥ y.ofLp`. -/
theorem ols_minimizer_iff_normal_eq {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (β_hat : EuclideanSpace ℝ (Fin p)) :
    (∀ β : EuclideanSpace ℝ (Fin p), olsObjective X y β_hat ≤ olsObjective X y β) ↔
      Xᵀ *ᵥ (X *ᵥ β_hat.ofLp) = Xᵀ *ᵥ y.ofLp := by
  set r : EuclideanSpace ℝ (Fin n) := y - WithLp.toLp 2 (X.mulVec β_hat.ofLp)
  have hnorm_eq : Xᵀ *ᵥ (X *ᵥ β_hat.ofLp) = Xᵀ *ᵥ y.ofLp ↔ Xᵀ *ᵥ r.ofLp = 0 := by
    have hr : r.ofLp = y.ofLp - X *ᵥ β_hat.ofLp := rfl
    rw [hr, Matrix.mulVec_sub, sub_eq_zero, eq_comm]
  rw [hnorm_eq]
  constructor
  · intro hmin
    set g : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (Xᵀ *ᵥ r.ofLp)
    set C : ℝ := ‖WithLp.toLp 2 (X *ᵥ g.ofLp)‖ ^ 2
    set t : ℝ := ‖g‖ ^ 2 / (C + 1)
    have hC_pos : 0 < C + 1 := by positivity
    have hmin_t := hmin (β_hat + t • g)
    rw [olsObjective_add] at hmin_t
    have hdot : (Xᵀ *ᵥ r.ofLp) ⬝ᵥ (t • g).ofLp = t * ‖g‖ ^ 2 := by
      rw [WithLp.ofLp_smul, dotProduct_smul, smul_eq_mul,
        EuclideanSpace.real_norm_sq_eq]
      simp [g, dotProduct, sq]
    have hXg : ‖WithLp.toLp 2 (X *ᵥ (t • g).ofLp)‖ ^ 2 = t ^ 2 * C := by
      have hvec : WithLp.toLp 2 (X *ᵥ (t • g).ofLp) = t • WithLp.toLp 2 (X *ᵥ g.ofLp) := by
        rw [WithLp.ofLp_smul, Matrix.mulVec_smul, WithLp.toLp_smul]
      rw [hvec, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [hdot, hXg] at hmin_t
    have h_ineq : 2 * t * ‖g‖ ^ 2 ≤ t ^ 2 * C := by linarith
    have h_upper : t ^ 2 * C ≤ t * ‖g‖ ^ 2 := by
      calc t ^ 2 * C ≤ t ^ 2 * (C + 1) := by gcongr; linarith
        _ = t * (t * (C + 1)) := by ring
        _ = t * ‖g‖ ^ 2 := by simp [t, hC_pos.ne']
    have ht_nonneg : 0 ≤ t := by positivity
    have h_zero : t * ‖g‖ ^ 2 = 0 := le_antisymm (by linarith) (mul_nonneg ht_nonneg (sq_nonneg _))
    have hgnorm : ‖g‖ ^ 2 = 0 := by
      have hdiv : (‖g‖ ^ 2) ^ 2 / (C + 1) = 0 := by
        calc (‖g‖ ^ 2) ^ 2 / (C + 1) = t * ‖g‖ ^ 2 := by simp only [t]; ring
          _ = 0 := h_zero
      rw [div_eq_zero_iff] at hdiv
      rcases hdiv with hsq | hC0
      · exact sq_eq_zero_iff.mp hsq
      · linarith
    have hg0 : g = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hgnorm)
    simpa [g] using congrArg WithLp.ofLp hg0
  · intro hr0 β
    have hβ : β = β_hat + (β - β_hat) := (add_sub_cancel β_hat β).symm
    rw [hβ, olsObjective_add, hr0, zero_dotProduct, mul_zero, sub_zero]
    linarith [sq_nonneg ‖WithLp.toLp 2 (X *ᵥ (β - β_hat).ofLp)‖]

section SimpleLinearRegression

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

/-- Sample arithmetic mean `n⁻¹ ∑ i, x i` on `Fin n → ℝ`. -/
noncomputable def sampleMeanVec {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, x i

/-- Sum of squared covariate deviations `S_xx = ∑ i, (x i - x̄)²` (Wasserman, Theorem 13.4). -/
noncomputable def slrSxx {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (x i - sampleMeanVec x) ^ 2

/-- Sum of cross-products `S_xy = ∑ i, (x i - x̄)(y i - ȳ)` (Wasserman, Theorem 13.4). -/
noncomputable def slrSxy {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (x i - sampleMeanVec x) * (y i - sampleMeanVec y)

/-- **Simple Linear Regression Residual Sum of Squares** (Wasserman, Definition 13.3):
`RSS(β₀, β₁) = ∑ i, (y i - (β₀ + β₁ x i))²`. -/
noncomputable def slrObjective {n : ℕ} (x y : Fin n → ℝ) (β₀ β₁ : ℝ) : ℝ :=
  ∑ i : Fin n, (y i - (β₀ + β₁ * x i)) ^ 2

/-- **Simple OLS Slope Estimate** (Wasserman, Theorem 13.4):
`β̂₁ = ∑ (xᵢ - x̄)(yᵢ - ȳ) / ∑ (xᵢ - x̄)²`. -/
noncomputable def slrBeta1 {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  slrSxy x y / slrSxx x

/-- **Simple OLS Intercept Estimate** (Wasserman, Theorem 13.4):
`β̂₀ = ȳ - β̂₁ x̄`. -/
noncomputable def slrBeta0 {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  sampleMeanVec y - slrBeta1 x y * sampleMeanVec x

/-- **Simple OLS Fitted Residual Sum of Squares** `RSS = slrObjective x y β̂₀ β̂₁`. -/
noncomputable def slrRSS {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  slrObjective x y (slrBeta0 x y) (slrBeta1 x y)

/-- **Unbiased Variance Estimator** `σ̂² = RSS / (n - 2)` (Wasserman, Theorem 13.4). -/
noncomputable def slrSigmaSqHat {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  slrRSS x y / ((n : ℝ) - 2)

private lemma integrable_mul' {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun ω ↦ f ω * g ω) μ :=
  hf.integrable_mul hg

private lemma integrable_finset_sum' {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {s : Finset ι} {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) =
        fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω
      exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum' {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {s : Finset ι} {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    μ[fun ω ↦ ∑ i ∈ s, f i ω] = ∑ i ∈ s, μ[f i] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) =
        fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω
      exact Finset.sum_insert ha
    rw [heq, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum' fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma memLp_finset_sum' {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {s : Finset ι} {f : ι → Ω → ℝ} {p : ENNReal} (hf : ∀ i ∈ s, MemLp (f i) p μ) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) p μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) =
        fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω
      exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma sum_sub_sampleMeanVec {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    ∑ i : Fin n, (x i - sampleMeanVec x) = 0 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    sampleMeanVec]
  rw [← mul_assoc, mul_inv_cancel₀ hn_ne, one_mul, sub_self]

private lemma slrSxx_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ slrSxx x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma pos_of_slrSxx_pos {n : ℕ} {x : Fin n → ℝ} (hx : 0 < slrSxx x) : 0 < n := by
  by_contra h
  have hn0 : n = 0 := by omega
  subst hn0
  simp [slrSxx] at hx

private lemma slr_orthog_ones {n : ℕ} (hn : 0 < n) (x y : Fin n → ℝ) :
    ∑ i : Fin n, (y i - (slrBeta0 x y + slrBeta1 x y * x i)) = 0 := by
  have h1 : ∀ i : Fin n, y i - (slrBeta0 x y + slrBeta1 x y * x i) =
      (y i - sampleMeanVec y) - slrBeta1 x y * (x i - sampleMeanVec x) := fun i ↦ by
    simp only [slrBeta0]
    ring
  rw [Finset.sum_congr rfl fun i _ ↦ h1 i, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_sub_sampleMeanVec hn x, sum_sub_sampleMeanVec hn y, mul_zero, sub_self]

private lemma slr_orthog_x {n : ℕ} (hn : 0 < n) (x y : Fin n → ℝ) (hx : 0 < slrSxx x) :
    ∑ i : Fin n, x i * (y i - (slrBeta0 x y + slrBeta1 x y * x i)) = 0 := by
  have hdiff : ∑ i : Fin n, x i * (y i - (slrBeta0 x y + slrBeta1 x y * x i)) =
      ∑ i : Fin n, (x i - sampleMeanVec x) * (y i - (slrBeta0 x y + slrBeta1 x y * x i)) := by
    calc ∑ i : Fin n, x i * (y i - (slrBeta0 x y + slrBeta1 x y * x i))
        = ∑ i : Fin n, ((x i - sampleMeanVec x) * (y i - (slrBeta0 x y + slrBeta1 x y * x i)) +
            sampleMeanVec x * (y i - (slrBeta0 x y + slrBeta1 x y * x i))) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
      _ = ∑ i : Fin n, (x i - sampleMeanVec x) * (y i - (slrBeta0 x y + slrBeta1 x y * x i)) +
            sampleMeanVec x * ∑ i : Fin n, (y i - (slrBeta0 x y + slrBeta1 x y * x i)) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ = ∑ i : Fin n, (x i - sampleMeanVec x) * (y i - (slrBeta0 x y + slrBeta1 x y * x i)) := by
          rw [slr_orthog_ones hn x y, mul_zero, add_zero]
  rw [hdiff]
  have h1 : ∀ i : Fin n, (x i - sampleMeanVec x) * (y i - (slrBeta0 x y + slrBeta1 x y * x i)) =
      (x i - sampleMeanVec x) * (y i - sampleMeanVec y) -
        slrBeta1 x y * (x i - sampleMeanVec x) ^ 2 := fun i ↦ by
    simp only [slrBeta0]
    ring
  simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
  change slrSxy x y - slrBeta1 x y * slrSxx x = 0
  simp only [slrBeta1]
  rw [div_mul_cancel₀ _ hx.ne', sub_self]

/-- **Closed-Form Simple OLS Minimizer** (Wasserman, Theorem 13.4):
when `0 < ∑ (xᵢ - x̄)²`, `(slrBeta0 x y, slrBeta1 x y)` is the unique minimizer of
`slrObjective x y β₀ β₁`. -/
theorem slr_ols_unique_minimizer {n : ℕ} (x y : Fin n → ℝ) (hx : 0 < slrSxx x)
    (β₀ β₁ : ℝ) :
    slrObjective x y (slrBeta0 x y) (slrBeta1 x y) ≤ slrObjective x y β₀ β₁ ∧
      (slrObjective x y (slrBeta0 x y) (slrBeta1 x y) = slrObjective x y β₀ β₁ ↔
        β₀ = slrBeta0 x y ∧ β₁ = slrBeta1 x y) := by
  have hn : 0 < n := pos_of_slrSxx_pos hx
  set b₀ := slrBeta0 x y
  set b₁ := slrBeta1 x y
  have hexpand : slrObjective x y β₀ β₁ =
      slrObjective x y b₀ b₁ + ∑ i : Fin n, ((b₀ - β₀) + (b₁ - β₁) * x i) ^ 2 := by
    have hpt : ∀ i : Fin n, (y i - (β₀ + β₁ * x i)) ^ 2 =
        (y i - (b₀ + b₁ * x i)) ^ 2 +
          2 * (b₀ - β₀) * (y i - (b₀ + b₁ * x i)) +
          2 * (b₁ - β₁) * (x i * (y i - (b₀ + b₁ * x i))) +
          ((b₀ - β₀) + (b₁ - β₁) * x i) ^ 2 := fun i ↦ by ring
    simp only [slrObjective, hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [slr_orthog_ones hn x y, slr_orthog_x hn x y hx]
    ring
  have hnonneg : 0 ≤ ∑ i : Fin n, ((b₀ - β₀) + (b₁ - β₁) * x i) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine ⟨by linarith, ⟨fun heq ↦ ?_, fun ⟨h0, h1⟩ ↦ by rw [h0, h1]⟩⟩
  have hsum0 : ∑ i : Fin n, ((b₀ - β₀) + (b₁ - β₁) * x i) ^ 2 = 0 := by linarith
  have hpt0 : ∀ i : Fin n, (b₀ - β₀) + (b₁ - β₁) * x i = 0 := by
    intro i
    have hsq := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp hsum0 i
      (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hsq
  have hdev : ∑ i : Fin n, (x i - sampleMeanVec x) * ((b₀ - β₀) + (b₁ - β₁) * x i) =
      (b₁ - β₁) * slrSxx x := by
    have hpt1 : ∀ i : Fin n, (x i - sampleMeanVec x) * ((b₀ - β₀) + (b₁ - β₁) * x i) =
        ((b₀ - β₀) + (b₁ - β₁) * sampleMeanVec x) * (x i - sampleMeanVec x) +
          (b₁ - β₁) * (x i - sampleMeanVec x) ^ 2 := fun i ↦ by ring
    simp_rw [hpt1, Finset.sum_add_distrib, ← Finset.mul_sum, sum_sub_sampleMeanVec hn x]
    simp [slrSxx]
  have hzero_b1 : (b₁ - β₁) * slrSxx x = 0 := by
    rw [← hdev]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [hpt0 i, mul_zero]
  have hb1 : β₁ = b₁ := by
    have hdiff := (mul_eq_zero.mp hzero_b1).resolve_right hx.ne'
    linarith
  let i₀ : Fin n := ⟨0, hn⟩
  have h0 := hpt0 i₀
  rw [hb1] at h0
  exact ⟨by linarith, hb1⟩

private lemma slrSxy_eq_sum_dev_mul {n : ℕ} (hn : 0 < n) (x y : Fin n → ℝ) :
    slrSxy x y = ∑ i : Fin n, (x i - sampleMeanVec x) * y i := by
  have hpt : ∀ i : Fin n, (x i - sampleMeanVec x) * (y i - sampleMeanVec y) =
      (x i - sampleMeanVec x) * y i - sampleMeanVec y * (x i - sampleMeanVec x) := fun i ↦ by ring
  simp_rw [slrSxy, hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_sub_sampleMeanVec hn x,
    mul_zero, sub_zero]

private lemma slrSxy_eq_sum_linear {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (β₀ β₁ : ℝ)
    (e : Fin n → ℝ) :
    slrSxy x (fun i ↦ β₀ + β₁ * x i + e i) = β₁ * slrSxx x + slrSxy x e := by
  rw [slrSxy_eq_sum_dev_mul hn, slrSxy_eq_sum_dev_mul hn]
  have hpt : ∀ i : Fin n, (x i - sampleMeanVec x) * (β₀ + β₁ * x i + e i) =
      (β₀ + β₁ * sampleMeanVec x) * (x i - sampleMeanVec x) +
        β₁ * (x i - sampleMeanVec x) ^ 2 + (x i - sampleMeanVec x) * e i := fun i ↦ by ring
  simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, sum_sub_sampleMeanVec hn x]
  simp [slrSxx]

private lemma slrBeta1_linear {n : ℕ} (x : Fin n → ℝ) (hx : 0 < slrSxx x)
    (β₀ β₁ : ℝ) (e : Fin n → ℝ) :
    slrBeta1 x (fun i ↦ β₀ + β₁ * x i + e i) = β₁ + slrBeta1 x e := by
  have hn := pos_of_slrSxx_pos hx
  simp only [slrBeta1, slrSxy_eq_sum_linear hn x β₀ β₁ e, add_div]
  rw [mul_div_cancel_right₀ _ hx.ne']

private lemma sampleMeanVec_linear {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (β₀ β₁ : ℝ)
    (e : Fin n → ℝ) :
    sampleMeanVec (fun i ↦ β₀ + β₁ * x i + e i) =
      β₀ + β₁ * sampleMeanVec x + sampleMeanVec e := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [sampleMeanVec, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum]
  field_simp [hn_ne]

private lemma slrBeta0_linear {n : ℕ} (x : Fin n → ℝ) (hx : 0 < slrSxx x)
    (β₀ β₁ : ℝ) (e : Fin n → ℝ) :
    slrBeta0 x (fun i ↦ β₀ + β₁ * x i + e i) = β₀ + slrBeta0 x e := by
  have hn := pos_of_slrSxx_pos hx
  simp only [slrBeta0, sampleMeanVec_linear hn x β₀ β₁ e, slrBeta1_linear x hx β₀ β₁ e]
  ring

private lemma slrRSS_linear {n : ℕ} (x : Fin n → ℝ) (hx : 0 < slrSxx x)
    (β₀ β₁ : ℝ) (e : Fin n → ℝ) :
    slrRSS x (fun i ↦ β₀ + β₁ * x i + e i) = slrRSS x e := by
  simp only [slrRSS, slrObjective, slrBeta0_linear x hx β₀ β₁ e, slrBeta1_linear x hx β₀ β₁ e]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring_nf

private lemma slrRSS_eq_sub_sq {n : ℕ} (x e : Fin n → ℝ) (hx : 0 < slrSxx x) :
    slrRSS x e =
      ∑ i : Fin n, (e i - sampleMeanVec e) ^ 2 - (slrSxy x e) ^ 2 / slrSxx x := by
  have h1 : ∀ i : Fin n, e i - (slrBeta0 x e + slrBeta1 x e * x i) =
      (e i - sampleMeanVec e) - slrBeta1 x e * (x i - sampleMeanVec x) := fun i ↦ by
    simp only [slrBeta0]
    ring
  simp_rw [slrRSS, slrObjective, h1]
  have hexp : ∀ i : Fin n, ((e i - sampleMeanVec e) - slrBeta1 x e * (x i - sampleMeanVec x)) ^ 2 =
      (e i - sampleMeanVec e) ^ 2 -
        2 * slrBeta1 x e * ((x i - sampleMeanVec x) * (e i - sampleMeanVec e)) +
        (slrBeta1 x e) ^ 2 * (x i - sampleMeanVec x) ^ 2 := fun i ↦ by ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  change (∑ i : Fin n, (e i - sampleMeanVec e) ^ 2) -
      2 * (slrSxy x e / slrSxx x) * slrSxy x e +
      (slrSxy x e / slrSxx x) ^ 2 * slrSxx x =
    (∑ i : Fin n, (e i - sampleMeanVec e) ^ 2) - (slrSxy x e) ^ 2 / slrSxx x
  field_simp [hx.ne']
  ring

/-- **Unbiasedness and Covariance of Simple OLS Estimators** (Wasserman, Theorem 13.8):
under `Y ω i = β₀ + β₁ x i + ε ω i` with fixed `x`, `0 < slrSxx x`, mean-zero uncorrelated
errors of variance `σ²`:
1. `𝔼[β̂₁] = β₁` and `𝔼[β̂₀] = β₀`;
2. `Var(β̂₁) = σ² / S_xx`, `Var(β̂₀) = σ² (n⁻¹ + x̄² / S_xx)`, and
   `Cov(β̂₀, β̂₁) = -x̄ σ² / S_xx`. -/
theorem slr_ols_mean_and_cov {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (x : Fin n → ℝ) (hx : 0 < slrSxx x)
    (β₀ β₁ σ : ℝ) {ε : Ω → Fin n → ℝ}
    (hmem : ∀ i, MemLp (fun ω ↦ ε ω i) 2 μ)
    (hzero : ∀ i, μ[fun ω ↦ ε ω i] = 0)
    (hcov : ∀ i j, cov[fun ω ↦ ε ω i, fun ω ↦ ε ω j; μ] = if i = j then σ ^ 2 else 0) :
    let Y : Ω → Fin n → ℝ := fun ω i ↦ β₀ + β₁ * x i + ε ω i
    (μ[fun ω ↦ slrBeta1 x (Y ω)] = β₁ ∧ μ[fun ω ↦ slrBeta0 x (Y ω)] = β₀) ∧
      (Var[fun ω ↦ slrBeta1 x (Y ω); μ] = σ ^ 2 / slrSxx x ∧
        Var[fun ω ↦ slrBeta0 x (Y ω); μ] =
          σ ^ 2 * ((n : ℝ)⁻¹ + (sampleMeanVec x) ^ 2 / slrSxx x) ∧
        cov[fun ω ↦ slrBeta0 x (Y ω), fun ω ↦ slrBeta1 x (Y ω); μ] =
          -(sampleMeanVec x) * σ ^ 2 / slrSxx x) := by
  intro Y
  have hn := pos_of_slrSxx_pos hx
  have hint : ∀ i, Integrable (fun ω ↦ ε ω i) μ := fun i ↦ (hmem i).integrable one_le_two
  have hc_mat : Ch14.rvCovMatrix μ ε = σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j
    simp [Ch14.rvCovMatrix, hcov i j, Matrix.one_apply]
  have hmean_e : Ch14.rvMeanVec μ ε = 0 := by
    ext i
    simp [Ch14.rvMeanVec, hzero i]
  let a₁ : Fin n → ℝ := fun i ↦ (x i - sampleMeanVec x) / slrSxx x
  let a₀ : Fin n → ℝ := fun i ↦ (n : ℝ)⁻¹ - sampleMeanVec x * a₁ i
  have hw1 (ω : Ω) : slrBeta1 x (ε ω) = a₁ ⬝ᵥ ε ω := by
    simp only [slrBeta1, slrSxy_eq_sum_dev_mul hn, dotProduct, a₁, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hw0 (ω : Ω) : slrBeta0 x (ε ω) = a₀ ⬝ᵥ ε ω := by
    simp only [slrBeta0, sampleMeanVec, slrBeta1, slrSxy_eq_sum_dev_mul hn, dotProduct, a₀, a₁]
    rw [Finset.sum_div, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hb1_eq : (fun ω ↦ slrBeta1 x (Y ω)) = fun ω ↦ β₁ + a₁ ⬝ᵥ ε ω := by
    ext ω
    rw [show Y ω = fun i ↦ β₀ + β₁ * x i + ε ω i from rfl, slrBeta1_linear x hx, hw1]
  have hb0_eq : (fun ω ↦ slrBeta0 x (Y ω)) = fun ω ↦ β₀ + a₀ ⬝ᵥ ε ω := by
    ext ω
    rw [show Y ω = fun i ↦ β₀ + β₁ * x i + ε ω i from rfl, slrBeta0_linear x hx, hw0]
  have hb1_pt (ω : Ω) : slrBeta1 x (Y ω) = β₁ + a₁ ⬝ᵥ ε ω := congrFun hb1_eq ω
  have hb0_pt (ω : Ω) : slrBeta0 x (Y ω) = β₀ + a₀ ⬝ᵥ ε ω := congrFun hb0_eq ω
  have hmem_a₁ : MemLp (fun ω ↦ a₁ ⬝ᵥ ε ω) 2 μ := by
    simp only [dotProduct]
    exact memLp_finset_sum' fun i _ ↦ (hmem i).const_mul (a₁ i)
  have hmem_a₀ : MemLp (fun ω ↦ a₀ ⬝ᵥ ε ω) 2 μ := by
    simp only [dotProduct]
    exact memLp_finset_sum' fun i _ ↦ (hmem i).const_mul (a₀ i)
  have ha₁_int : Integrable (fun ω ↦ a₁ ⬝ᵥ ε ω) μ := hmem_a₁.integrable one_le_two
  have ha₀_int : Integrable (fun ω ↦ a₀ ⬝ᵥ ε ω) μ := hmem_a₀.integrable one_le_two
  have hm1 : μ[fun ω ↦ a₁ ⬝ᵥ ε ω] = 0 := by
    rw [Ch14.expectation_dotProduct_rv hint a₁, hmean_e, dotProduct_zero]
  have hm0 : μ[fun ω ↦ a₀ ⬝ᵥ ε ω] = 0 := by
    rw [Ch14.expectation_dotProduct_rv hint a₀, hmean_e, dotProduct_zero]
  have hsum_a₁ : ∑ i : Fin n, a₁ i = 0 := by
    simp only [a₁, ← Finset.sum_div, sum_sub_sampleMeanVec hn x, zero_div]
  have hdot_a₁a₁ : a₁ ⬝ᵥ a₁ = (slrSxx x)⁻¹ := by
    simp only [a₁, dotProduct]
    have hs : ∑ i : Fin n, ((x i - sampleMeanVec x) / slrSxx x) *
        ((x i - sampleMeanVec x) / slrSxx x) =
        (∑ i : Fin n, (x i - sampleMeanVec x) ^ 2) / (slrSxx x) ^ 2 := by
      simp_rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hs]
    change slrSxx x / (slrSxx x) ^ 2 = (slrSxx x)⁻¹
    field_simp [hx.ne']
  have hdot_a₀a₁ : a₀ ⬝ᵥ a₁ = -(sampleMeanVec x) / slrSxx x := by
    have hpt : ∀ i : Fin n, a₀ i * a₁ i =
        (n : ℝ)⁻¹ * a₁ i - sampleMeanVec x * (a₁ i * a₁ i) := fun i ↦ by
      simp only [a₀]
      ring
    simp only [dotProduct]
    rw [Finset.sum_congr rfl fun i _ ↦ hpt i, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, hsum_a₁, mul_zero, zero_sub]
    have hself : (∑ i : Fin n, a₁ i * a₁ i) = a₁ ⬝ᵥ a₁ := rfl
    rw [hself, hdot_a₁a₁]
    ring
  have hdot_a₀a₀ : a₀ ⬝ᵥ a₀ = (n : ℝ)⁻¹ + (sampleMeanVec x) ^ 2 / slrSxx x := by
    have hpt : ∀ i : Fin n, a₀ i * a₀ i =
        (n : ℝ)⁻¹ ^ 2 - 2 * ((n : ℝ)⁻¹ * sampleMeanVec x) * a₁ i +
          (sampleMeanVec x) ^ 2 * (a₁ i * a₁ i) := fun i ↦ by
      simp only [a₀]; ring
    simp only [dotProduct]
    rw [Finset.sum_congr rfl fun i _ ↦ hpt i]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hsum_a₁, mul_zero, sub_zero]
    have hself : (∑ i : Fin n, a₁ i * a₁ i) = a₁ ⬝ᵥ a₁ := rfl
    rw [hself, hdot_a₁a₁]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    field_simp [hn_ne, hx.ne']
  have hv1 : Var[fun ω ↦ a₁ ⬝ᵥ ε ω; μ] = σ ^ 2 / slrSxx x := by
    rw [Ch14.variance_dotProduct_rv hmem a₁, hc_mat, smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul, hdot_a₁a₁, div_eq_mul_inv]
  have hv0 : Var[fun ω ↦ a₀ ⬝ᵥ ε ω; μ] =
      σ ^ 2 * ((n : ℝ)⁻¹ + (sampleMeanVec x) ^ 2 / slrSxx x) := by
    rw [Ch14.variance_dotProduct_rv hmem a₀, hc_mat, smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul, hdot_a₀a₀]
  have hcov01 : cov[fun ω ↦ a₀ ⬝ᵥ ε ω, fun ω ↦ a₁ ⬝ᵥ ε ω; μ] =
      -(sampleMeanVec x) * σ ^ 2 / slrSxx x := by
    have hexp_mul :
        μ[fun ω ↦ (a₀ ⬝ᵥ ε ω) * (a₁ ⬝ᵥ ε ω)] =
          ∑ i : Fin n, ∑ j : Fin n, a₀ i * a₁ j * μ[fun ω ↦ ε ω i * ε ω j] := by
      have hpt : (fun ω ↦ (a₀ ⬝ᵥ ε ω) * (a₁ ⬝ᵥ ε ω)) =
          fun ω ↦ ∑ i : Fin n, ∑ j : Fin n, (a₀ i * a₁ j) * (ε ω i * ε ω j) := by
        ext ω
        simp only [dotProduct]
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [hpt, integral_finset_sum' fun i _ ↦
        integrable_finset_sum' fun j _ ↦ (integrable_mul' (hmem i) (hmem j)).const_mul _]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finset_sum' fun j _ ↦ (integrable_mul' (hmem i) (hmem j)).const_mul _]
      refine Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
    have hcov_ij : ∀ i j : Fin n, μ[fun ω ↦ ε ω i * ε ω j] = if i = j then σ ^ 2 else 0 := by
      intro i j
      have hc := hcov i j
      rw [Ch03.covariance_eq_sub (hmem i) (hmem j), hzero i, hzero j, mul_zero, sub_zero] at hc
      exact hc
    rw [Ch03.covariance_eq_sub hmem_a₀ hmem_a₁, hm0, hm1, mul_zero, sub_zero, hexp_mul]
    simp_rw [hcov_ij]
    have hdiag : (∑ i : Fin n, ∑ j : Fin n, a₀ i * a₁ j * (if i = j then σ ^ 2 else 0)) =
        σ ^ 2 * (a₀ ⬝ᵥ a₁) := by
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, dotProduct]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hdiag, hdot_a₀a₁]
    ring
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · simp_rw [hb1_pt]
    rw [integral_add (integrable_const β₁) ha₁_int, integral_const, probReal_univ,
      smul_eq_mul, one_mul, hm1, add_zero]
  · simp_rw [hb0_pt]
    rw [integral_add (integrable_const β₀) ha₀_int, integral_const, probReal_univ,
      smul_eq_mul, one_mul, hm0, add_zero]
  · rw [hb1_eq, variance_const_add hmem_a₁.aestronglyMeasurable β₁, hv1]
  · rw [hb0_eq, variance_const_add hmem_a₀.aestronglyMeasurable β₀, hv0]
  · rw [hb0_eq, hb1_eq, covariance_const_add_left ha₀_int β₀,
      covariance_const_add_right ha₁_int β₁, hcov01]

/-- **Unbiasedness of `σ̂² = RSS / (n - 2)`** (Wasserman, Theorem 13.4):
for `n ≥ 3`, `0 < slrSxx x`, and uncorrelated zero-mean errors of variance `σ²`,
`𝔼[slrSigmaSqHat x Y] = σ²`. -/
theorem slr_sigmaSqHat_unbiased {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (hn3 : 3 ≤ n) (x : Fin n → ℝ) (hx : 0 < slrSxx x)
    (β₀ β₁ σ : ℝ) {ε : Ω → Fin n → ℝ}
    (hmem : ∀ i, MemLp (fun ω ↦ ε ω i) 2 μ)
    (hzero : ∀ i, μ[fun ω ↦ ε ω i] = 0)
    (hcov : ∀ i j, cov[fun ω ↦ ε ω i, fun ω ↦ ε ω j; μ] = if i = j then σ ^ 2 else 0) :
    let Y : Ω → Fin n → ℝ := fun ω i ↦ β₀ + β₁ * x i + ε ω i
    μ[fun ω ↦ slrSigmaSqHat x (Y ω)] = σ ^ 2 := by
  intro Y
  have hn : 0 < n := by omega
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hn2_ne : (n : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    linarith
  have hcov_e : ∀ i j : Fin n, μ[fun ω ↦ ε ω i * ε ω j] = if i = j then σ ^ 2 else 0 := by
    intro i j
    have hc := hcov i j
    rw [Ch03.covariance_eq_sub (hmem i) (hmem j), hzero i, hzero j, mul_zero, sub_zero] at hc
    exact hc
  have hint_sq : ∀ i j : Fin n, Integrable (fun ω ↦ ε ω i * ε ω j) μ := fun i j ↦
    integrable_mul' (hmem i) (hmem j)
  have hbar_sq : μ[fun ω ↦ (sampleMeanVec (ε ω)) ^ 2] = σ ^ 2 / n := by
    have hpt : (fun ω ↦ (sampleMeanVec (ε ω)) ^ 2) =
        fun ω ↦ (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n, ε ω i * ε ω j := by
      ext ω
      simp only [sampleMeanVec, mul_pow]
      rw [sq (∑ i : Fin n, ε ω i), Finset.sum_mul]
      simp_rw [Finset.mul_sum]
    rw [hpt, integral_const_mul, integral_finset_sum' fun i _ ↦
      integrable_finset_sum' fun j _ ↦ hint_sq i j]
    have hsum : (∑ i : Fin n, ∫ ω, ∑ j : Fin n, ε ω i * ε ω j ∂μ) = (n : ℝ) * σ ^ 2 := by
      have hinner : ∀ i : Fin n, (∫ ω, ∑ j : Fin n, ε ω i * ε ω j ∂μ) = σ ^ 2 := by
        intro i
        rw [integral_finset_sum' fun j _ ↦ hint_sq i j]
        simp_rw [hcov_e i]
        simp
      simp_rw [hinner, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [hsum]
    field_simp [hn_ne]
  have htot : μ[fun ω ↦ ∑ i : Fin n, (ε ω i - sampleMeanVec (ε ω)) ^ 2] =
      ((n : ℝ) - 1) * σ ^ 2 := by
    have hpt : (fun ω ↦ ∑ i : Fin n, (ε ω i - sampleMeanVec (ε ω)) ^ 2) =
        fun ω ↦ (∑ i : Fin n, ε ω i ^ 2) - (n : ℝ) * (sampleMeanVec (ε ω)) ^ 2 := by
      ext ω
      have hsum : ∀ i : Fin n, (ε ω i - sampleMeanVec (ε ω)) ^ 2 =
          ε ω i ^ 2 - 2 * sampleMeanVec (ε ω) * ε ω i + (sampleMeanVec (ε ω)) ^ 2 :=
        fun i ↦ by ring
      simp_rw [hsum, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      have hsm : ∑ i : Fin n, ε ω i = (n : ℝ) * sampleMeanVec (ε ω) := by
        simp [sampleMeanVec, ← mul_assoc, mul_inv_cancel₀ hn_ne]
      rw [hsm]
      ring
    have hint_m : Integrable (fun ω ↦ (sampleMeanVec (ε ω)) ^ 2) μ := by
      have hmem_m : MemLp (fun ω ↦ sampleMeanVec (ε ω)) 2 μ := by
        simp only [sampleMeanVec]
        exact (memLp_finset_sum' fun i _ ↦ hmem i).const_mul _
      exact hmem_m.integrable_sq
    rw [hpt, integral_sub (integrable_finset_sum' fun i _ ↦ (hmem i).integrable_sq)
        (hint_m.const_mul (n : ℝ)),
      integral_const_mul, hbar_sq,
      integral_finset_sum' fun i _ ↦ (hmem i).integrable_sq]
    have hdiag : (∑ i : Fin n, μ[fun ω ↦ ε ω i ^ 2]) = (n : ℝ) * σ ^ 2 := by
      have hi : ∀ i : Fin n, μ[fun ω ↦ ε ω i ^ 2] = σ ^ 2 := fun i ↦ by
        simpa [pow_two] using hcov_e i i
      simp [hi]
    rw [hdiag]
    field_simp [hn_ne]
  have hsxy_sq : μ[fun ω ↦ (slrSxy x (ε ω)) ^ 2 / slrSxx x] = σ ^ 2 := by
    have hpt : (fun ω ↦ (slrSxy x (ε ω)) ^ 2) =
        fun ω ↦ ∑ i : Fin n, ∑ j : Fin n,
          ((x i - sampleMeanVec x) * (x j - sampleMeanVec x)) * (ε ω i * ε ω j) := by
      ext ω
      simp only [slrSxy_eq_sum_dev_mul hn, sq]
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [integral_div, hpt, integral_finset_sum' fun i _ ↦
      integrable_finset_sum' fun j _ ↦ (hint_sq i j).const_mul _]
    have hsum : (∑ i : Fin n, ∫ ω, ∑ j : Fin n,
        ((x i - sampleMeanVec x) * (x j - sampleMeanVec x)) * (ε ω i * ε ω j) ∂μ) =
        slrSxx x * σ ^ 2 := by
      have hinner : ∀ i : Fin n, (∫ ω, ∑ j : Fin n,
          ((x i - sampleMeanVec x) * (x j - sampleMeanVec x)) * (ε ω i * ε ω j) ∂μ) =
          (x i - sampleMeanVec x) ^ 2 * σ ^ 2 := by
        intro i
        rw [integral_finset_sum' fun j _ ↦ (hint_sq i j).const_mul _]
        simp_rw [integral_const_mul, hcov_e i]
        simp [pow_two]
      simp_rw [hinner, ← Finset.sum_mul, slrSxx]
    rw [hsum, mul_div_cancel_left₀ _ hx.ne']
  have hrss_pt (ω : Ω) : slrRSS x (Y ω) =
      (∑ i : Fin n, (ε ω i - sampleMeanVec (ε ω)) ^ 2) -
        (slrSxy x (ε ω)) ^ 2 / slrSxx x := by
    rw [show Y ω = fun i ↦ β₀ + β₁ * x i + ε ω i from rfl, slrRSS_linear x hx,
      slrRSS_eq_sub_sq x _ hx]
  have hint1 : Integrable (fun ω ↦ ∑ i : Fin n, (ε ω i - sampleMeanVec (ε ω)) ^ 2) μ := by
    refine integrable_finset_sum' fun i _ ↦ ?_
    have hm : MemLp (fun ω ↦ sampleMeanVec (ε ω)) 2 μ := by
      simp only [sampleMeanVec]
      exact (memLp_finset_sum' fun j _ ↦ hmem j).const_mul _
    exact ((hmem i).sub hm).integrable_sq
  have hint2 : Integrable (fun ω ↦ (slrSxy x (ε ω)) ^ 2 / slrSxx x) μ := by
    have hms : MemLp (fun ω ↦ slrSxy x (ε ω)) 2 μ := by
      simp_rw [slrSxy_eq_sum_dev_mul hn]
      exact memLp_finset_sum' fun i _ ↦ (hmem i).const_mul _
    exact hms.integrable_sq.div_const _
  simp only [slrSigmaSqHat]
  simp_rw [hrss_pt]
  rw [integral_div, integral_sub hint1 hint2, htot, hsxy_sq]
  field_simp [hn2_ne]
  ring

/-- **Gaussian Simple Linear Regression Log-Likelihood** (Wasserman, Theorem 13.7):
`ℓ(β₀, β₁, σ²) = -(n/2) log(2π σ²) - (2 σ²)⁻¹ slrObjective x y β₀ β₁`. -/
noncomputable def slrGaussianLogLik {n : ℕ} (x y : Fin n → ℝ) (β₀ β₁ σsq : ℝ) : ℝ :=
  -(n : ℝ) / 2 * Real.log (2 * Real.pi * σsq) -
    (2 * σsq)⁻¹ * slrObjective x y β₀ β₁

/-- **Equivalence of OLS and Gaussian MLE** (Wasserman, Theorem 13.7):
under Gaussian linear regression errors (`n > 0`, `σsq > 0`, `0 < slrSxx x`), the OLS estimates
`(β̂₀, β̂₁)` maximize `slrGaussianLogLik`, and at `(β̂₀, β̂₁)` with `0 < slrRSS x y`, the MLE for
`σ²` is `slrRSS x y / n`. -/
theorem slr_ols_eq_mle {n : ℕ} (x y : Fin n → ℝ) (hx : 0 < slrSxx x)
    {σsq : ℝ} (hσ : 0 < σsq) :
    (∀ β₀ β₁ : ℝ, slrGaussianLogLik x y β₀ β₁ σsq ≤
      slrGaussianLogLik x y (slrBeta0 x y) (slrBeta1 x y) σsq) ∧
      (0 < slrRSS x y →
        slrGaussianLogLik x y (slrBeta0 x y) (slrBeta1 x y) σsq ≤
          slrGaussianLogLik x y (slrBeta0 x y) (slrBeta1 x y) (slrRSS x y / n)) := by
  have hn : 0 < n := pos_of_slrSxx_pos hx
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine ⟨fun β₀ β₁ ↦ ?_, fun hrss ↦ ?_⟩
  · have hmin := (slr_ols_unique_minimizer x y hx β₀ β₁).1
    have hc : 0 ≤ (2 * σsq)⁻¹ := by positivity
    have hmul := mul_le_mul_of_nonneg_left hmin hc
    simp only [slrGaussianLogLik]
    linarith
  · set vhat := slrRSS x y / n
    have hvhat : 0 < vhat := div_pos hrss hn_pos
    have hlog := Real.log_le_sub_one_of_pos (div_pos hvhat hσ)
    rw [Real.log_div hvhat.ne' hσ.ne'] at hlog
    have halg : slrGaussianLogLik x y (slrBeta0 x y) (slrBeta1 x y) vhat -
        slrGaussianLogLik x y (slrBeta0 x y) (slrBeta1 x y) σsq =
        (n : ℝ) / 2 * ((vhat / σsq - 1) - (Real.log vhat - Real.log σsq)) := by
      simp only [slrGaussianLogLik]
      change (-(n : ℝ) / 2 * Real.log (2 * Real.pi * vhat) - (2 * vhat)⁻¹ * slrRSS x y) -
          (-(n : ℝ) / 2 * Real.log (2 * Real.pi * σsq) - (2 * σsq)⁻¹ * slrRSS x y) = _
      have hl1 : Real.log (2 * Real.pi * vhat) = Real.log (2 * Real.pi) + Real.log vhat :=
        Real.log_mul (by positivity) hvhat.ne'
      have hl2 : Real.log (2 * Real.pi * σsq) = Real.log (2 * Real.pi) + Real.log σsq :=
        Real.log_mul (by positivity) hσ.ne'
      rw [hl1, hl2]
      simp only [vhat]
      field_simp [hn_pos.ne', hσ.ne', hrss.ne']
      ring
    have hdiff_nn : 0 ≤ (n : ℝ) / 2 * ((vhat / σsq - 1) - (Real.log vhat - Real.log σsq)) :=
      mul_nonneg (by positivity) (by linarith)
    linarith

/-- **Prediction Error Variance** (Wasserman, Theorem 13.11):
for a new outcome `Y_* = β₀ + β₁ x_* + ε_*` where `ε_*` is independent of `(β̂₀, β̂₁)` with mean `0`
and variance `σ²`, the prediction error `Ŷ_* - Y_*` has variance
`σ² (1 + n⁻¹ + (x_* - x̄)² / S_xx)`. -/
theorem slr_prediction_variance {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (x : Fin n → ℝ) (hx : 0 < slrSxx x)
    (β₀ β₁ σ x_star : ℝ) {ε : Ω → Fin n → ℝ} {ε_star : Ω → ℝ}
    (hmem : ∀ i, MemLp (fun ω ↦ ε ω i) 2 μ)
    (hmem_star : MemLp ε_star 2 μ)
    (hzero : ∀ i, μ[fun ω ↦ ε ω i] = 0)
    (hcov : ∀ i j, cov[fun ω ↦ ε ω i, fun ω ↦ ε ω j; μ] = if i = j then σ ^ 2 else 0)
    (hvar_star : Var[ε_star; μ] = σ ^ 2)
    (hindep : IndepFun
      (fun ω ↦ slrBeta0 x (fun i ↦ β₀ + β₁ * x i + ε ω i) +
        slrBeta1 x (fun i ↦ β₀ + β₁ * x i + ε ω i) * x_star) ε_star μ) :
    let Y : Ω → Fin n → ℝ := fun ω i ↦ β₀ + β₁ * x i + ε ω i
    Var[fun ω ↦ (slrBeta0 x (Y ω) + slrBeta1 x (Y ω) * x_star) -
        (β₀ + β₁ * x_star + ε_star ω); μ] =
      σ ^ 2 * (1 + (n : ℝ)⁻¹ + (x_star - sampleMeanVec x) ^ 2 / slrSxx x) := by
  intro Y
  have hmc := slr_ols_mean_and_cov x hx β₀ β₁ σ hmem hzero hcov
  have hn := pos_of_slrSxx_pos hx
  have hmem_b0 : MemLp (fun ω ↦ slrBeta0 x (Y ω)) 2 μ := by
    have hpt : (fun ω ↦ slrBeta0 x (Y ω)) =
        fun ω ↦ β₀ + ∑ i : Fin n,
          ((n : ℝ)⁻¹ - sampleMeanVec x * ((x i - sampleMeanVec x) / slrSxx x)) * ε ω i := by
      ext ω
      rw [show Y ω = fun i ↦ β₀ + β₁ * x i + ε ω i from rfl, slrBeta0_linear x hx]
      simp only [slrBeta0, sampleMeanVec, slrBeta1, slrSxy_eq_sum_dev_mul hn]
      rw [Finset.sum_div, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hpt]
    exact (memLp_const β₀).add (memLp_finset_sum' fun i _ ↦ (hmem i).const_mul _)
  have hmem_b1 : MemLp (fun ω ↦ slrBeta1 x (Y ω)) 2 μ := by
    have hpt : (fun ω ↦ slrBeta1 x (Y ω)) =
        fun ω ↦ β₁ + ∑ i : Fin n, ((x i - sampleMeanVec x) / slrSxx x) * ε ω i := by
      ext ω
      rw [show Y ω = fun i ↦ β₀ + β₁ * x i + ε ω i from rfl, slrBeta1_linear x hx]
      simp only [slrBeta1, slrSxy_eq_sum_dev_mul hn]
      rw [Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hpt]
    exact (memLp_const β₁).add (memLp_finset_sum' fun i _ ↦ (hmem i).const_mul _)
  have hmem_yhat : MemLp (fun ω ↦ slrBeta0 x (Y ω) + slrBeta1 x (Y ω) * x_star) 2 μ :=
    hmem_b0.add (hmem_b1.mul_const x_star)
  have hcov_mul : cov[fun ω ↦ slrBeta0 x (Y ω), fun ω ↦ slrBeta1 x (Y ω) * x_star; μ] =
      x_star * cov[fun ω ↦ slrBeta0 x (Y ω), fun ω ↦ slrBeta1 x (Y ω); μ] := by
    rw [Ch03.covariance_eq_sub hmem_b0 (hmem_b1.mul_const x_star),
      Ch03.covariance_eq_sub hmem_b0 hmem_b1]
    have hm1 : μ[fun ω ↦ slrBeta1 x (Y ω) * x_star] =
        μ[fun ω ↦ slrBeta1 x (Y ω)] * x_star := integral_mul_const x_star _
    have hprod : μ[fun ω ↦ slrBeta0 x (Y ω) * (slrBeta1 x (Y ω) * x_star)] =
        μ[fun ω ↦ slrBeta0 x (Y ω) * slrBeta1 x (Y ω)] * x_star := by
      rw [show (fun ω ↦ slrBeta0 x (Y ω) * (slrBeta1 x (Y ω) * x_star)) =
        fun ω ↦ (slrBeta0 x (Y ω) * slrBeta1 x (Y ω)) * x_star from funext fun _ ↦ by ring]
      exact integral_mul_const x_star _
    rw [hm1, hprod]
    ring
  have hvar_yhat : Var[fun ω ↦ slrBeta0 x (Y ω) + slrBeta1 x (Y ω) * x_star; μ] =
      σ ^ 2 * ((n : ℝ)⁻¹ + (x_star - sampleMeanVec x) ^ 2 / slrSxx x) := by
    change Var[(fun ω ↦ slrBeta0 x (Y ω)) + fun ω ↦ slrBeta1 x (Y ω) * x_star; μ] = _
    rw [variance_add hmem_b0 (hmem_b1.mul_const x_star), variance_mul_const, hcov_mul,
      hmc.2.2.1, hmc.2.1, hmc.2.2.2]
    ring
  have hvar_sub :
      Var[fun ω ↦ (slrBeta0 x (Y ω) + slrBeta1 x (Y ω) * x_star) -
          (β₀ + β₁ * x_star + ε_star ω); μ] =
        Var[(fun ω ↦ slrBeta0 x (Y ω) + slrBeta1 x (Y ω) * x_star) - ε_star; μ] := by
    have hpt : (fun ω ↦ (slrBeta0 x (Y ω) + slrBeta1 x (Y ω) * x_star) -
          (β₀ + β₁ * x_star + ε_star ω)) =
        fun ω ↦ -(β₀ + β₁ * x_star) +
          ((fun ω ↦ slrBeta0 x (Y ω) + slrBeta1 x (Y ω) * x_star) - ε_star) ω :=
      funext fun _ ↦ by dsimp only [Pi.sub_apply]; ring
    rw [hpt, variance_const_add (hmem_yhat.sub hmem_star).aestronglyMeasurable]
  change IndepFun (fun ω ↦ slrBeta0 x (Y ω) + slrBeta1 x (Y ω) * x_star) ε_star μ at hindep
  rw [hvar_sub, variance_sub hmem_yhat hmem_star,
    hindep.covariance_eq_zero hmem_yhat hmem_star, mul_zero, sub_zero, hvar_yhat, hvar_star]
  ring

/-- **Consistency of Simple OLS Estimators** (Wasserman, Theorem 13.9):
if the bias is zero and the OLS sampling variances converge to `0` (in particular when `S_xx(n) → ∞`
and `x̄_n² / S_xx(n) → 0`), both `slrBeta1` and `slrBeta0` are weakly consistent. -/
theorem slr_ols_weakly_consistent {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (n : ℕ → ℕ) (x : ∀ k, Fin (n k) → ℝ)
    (β₀ β₁ : ℝ) (Y : ∀ k, Ω → Fin (n k) → ℝ)
    (hmem0 : ∀ k, MemLp (fun ω ↦ slrBeta0 (x k) (Y k ω)) 2 μ)
    (hmem1 : ∀ k, MemLp (fun ω ↦ slrBeta1 (x k) (Y k ω)) 2 μ)
    (hmean0 : ∀ k, μ[fun ω ↦ slrBeta0 (x k) (Y k ω)] = β₀)
    (hmean1 : ∀ k, μ[fun ω ↦ slrBeta1 (x k) (Y k ω)] = β₁)
    (hvar0 : Tendsto (fun k ↦ Var[fun ω ↦ slrBeta0 (x k) (Y k ω); μ]) atTop (𝓝 0))
    (hvar1 : Tendsto (fun k ↦ Var[fun ω ↦ slrBeta1 (x k) (Y k ω); μ]) atTop (𝓝 0)) :
    Ch06.IsWeaklyConsistent μ (fun k ω ↦ slrBeta0 (x k) (Y k ω)) β₀ ∧
      Ch06.IsWeaklyConsistent μ (fun k ω ↦ slrBeta1 (x k) (Y k ω)) β₁ := by
  refine ⟨Ch06.isWeaklyConsistent_of_mse_tendsto_zero hmem0 ?_,
      Ch06.isWeaklyConsistent_of_mse_tendsto_zero hmem1 ?_⟩
  · refine hvar0.congr' (Eventually.of_forall fun k ↦ ?_)
    dsimp only
    rw [Ch06.mse_eq_bias_sq_add_variance (hmem0 k), Ch06.bias, hmean0 k, sub_self, sq, zero_mul,
      zero_add]
  · refine hvar1.congr' (Eventually.of_forall fun k ↦ ?_)
    dsimp only
    rw [Ch06.mse_eq_bias_sq_add_variance (hmem1 k), Ch06.bias, hmean1 k, sub_self, sq, zero_mul,
      zero_add]

section SLRAsymptotics

open scoped NNReal

private lemma two_le_of_slrSxx_pos {n : ℕ} {x : Fin n → ℝ} (hx : 0 < slrSxx x) : 2 ≤ n := by
  by_contra h
  have hn : n = 0 ∨ n = 1 := by omega
  rcases hn with rfl | rfl
  · simp [slrSxx] at hx
  · have hm : sampleMeanVec x = x 0 := by simp [sampleMeanVec]
    simp [slrSxx, hm] at hx

private lemma slrBeta1_memLp_of_model {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {n : ℕ} (x : Fin n → ℝ) (β₀ β₁ : ℝ) {ε : Ω → Fin n → ℝ}
    (hmem : ∀ i, MemLp (fun ω ↦ ε ω i) 2 μ) :
    MemLp (fun ω ↦ slrBeta1 x (fun i ↦ β₀ + β₁ * x i + ε ω i)) 2 μ := by
  let Y : Ω → Fin n → ℝ := fun ω i ↦ β₀ + β₁ * x i + ε ω i
  have hY : ∀ i, MemLp (fun ω ↦ Y ω i) 2 μ := fun i ↦ (memLp_const _).add (hmem i)
  have hmY : MemLp (fun ω ↦ sampleMeanVec (Y ω)) 2 μ := by
    simp only [sampleMeanVec]
    exact (memLp_finset_sum' fun i _ ↦ hY i).const_mul _
  have hsxy : MemLp (fun ω ↦ slrSxy x (Y ω)) 2 μ := by
    simp only [slrSxy]
    exact memLp_finset_sum' fun i _ ↦ ((hY i).sub hmY).const_mul _
  simpa only [slrBeta1, div_eq_mul_inv] using hsxy.mul_const (slrSxx x)⁻¹

private lemma slrBeta0_memLp_of_model {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {n : ℕ} (x : Fin n → ℝ) (β₀ β₁ : ℝ) {ε : Ω → Fin n → ℝ}
    (hmem : ∀ i, MemLp (fun ω ↦ ε ω i) 2 μ) :
    MemLp (fun ω ↦ slrBeta0 x (fun i ↦ β₀ + β₁ * x i + ε ω i)) 2 μ := by
  let Y : Ω → Fin n → ℝ := fun ω i ↦ β₀ + β₁ * x i + ε ω i
  have hY : ∀ i, MemLp (fun ω ↦ Y ω i) 2 μ := fun i ↦ (memLp_const _).add (hmem i)
  have hmY : MemLp (fun ω ↦ sampleMeanVec (Y ω)) 2 μ := by
    simp only [sampleMeanVec]
    exact (memLp_finset_sum' fun i _ ↦ hY i).const_mul _
  exact hmY.sub ((slrBeta1_memLp_of_model x β₀ β₁ hmem).mul_const (sampleMeanVec x))

/-- **Direct Regression-Model Consistency of Simple OLS Estimators** (Wasserman, Theorem 13.9):
under the regression model `Y k ω i = β₀ + β₁ x k i + ε k ω i` with zero-mean uncorrelated errors
of variance `σ²`, if `n k → ∞`, `S_xx(x k) → ∞`, and `x̄_k² / S_xx(x k) → 0`, then both
`slrBeta0` and `slrBeta1` are weakly consistent estimators of `β₀` and `β₁`. -/
theorem slr_ols_weakly_consistent_of_model {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (n : ℕ → ℕ) (x : ∀ k, Fin (n k) → ℝ)
    (β₀ β₁ σ : ℝ) (ε : ∀ k, Ω → Fin (n k) → ℝ)
    (hn : Tendsto n atTop atTop)
    (hmem : ∀ k i, MemLp (fun ω ↦ ε k ω i) 2 μ)
    (hzero : ∀ k i, μ[fun ω ↦ ε k ω i] = 0)
    (hcov : ∀ k i j, cov[fun ω ↦ ε k ω i, fun ω ↦ ε k ω j; μ] = if i = j then σ ^ 2 else 0)
    (hSxx : Tendsto (fun k ↦ slrSxx (x k)) atTop atTop)
    (hxbar_div : Tendsto (fun k ↦ (sampleMeanVec (x k)) ^ 2 / slrSxx (x k)) atTop (𝓝 0)) :
    let Y : ∀ k, Ω → Fin (n k) → ℝ := fun k ω i ↦ β₀ + β₁ * x k i + ε k ω i
    Ch06.IsWeaklyConsistent μ (fun k ω ↦ slrBeta0 (x k) (Y k ω)) β₀ ∧
      Ch06.IsWeaklyConsistent μ (fun k ω ↦ slrBeta1 (x k) (Y k ω)) β₁ := by
  intro Y
  have hmem0 : ∀ k, MemLp (fun ω ↦ slrBeta0 (x k) (Y k ω)) 2 μ := fun k ↦
    slrBeta0_memLp_of_model (x k) β₀ β₁ (hmem k)
  have hmem1 : ∀ k, MemLp (fun ω ↦ slrBeta1 (x k) (Y k ω)) 2 μ := fun k ↦
    slrBeta1_memLp_of_model (x k) β₀ β₁ (hmem k)
  have hx_pos : ∀ᶠ k in atTop, 0 < slrSxx (x k) := hSxx.eventually_gt_atTop 0
  have hn_inv : Tendsto (fun k ↦ (n k : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hn)
  have hmse0_lim :
      Tendsto (fun k ↦ σ ^ 2 * ((n k : ℝ)⁻¹ + (sampleMeanVec (x k)) ^ 2 / slrSxx (x k)))
        atTop (𝓝 0) := by
    simpa only [add_zero, mul_zero] using (hn_inv.add hxbar_div).const_mul (σ ^ 2)
  have hmse1_lim : Tendsto (fun k ↦ σ ^ 2 / slrSxx (x k)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hSxx
  refine ⟨Ch06.isWeaklyConsistent_of_mse_tendsto_zero hmem0 ?_,
      Ch06.isWeaklyConsistent_of_mse_tendsto_zero hmem1 ?_⟩
  · refine hmse0_lim.congr' ?_
    filter_upwards [hx_pos] with k hk
    have hmc := slr_ols_mean_and_cov (x k) hk β₀ β₁ σ (hmem k) (hzero k) (hcov k)
    rw [Ch06.mse_eq_bias_sq_add_variance (hmem0 k), Ch06.bias, hmc.1.2, hmc.2.2.1]
    ring
  · refine hmse1_lim.congr' ?_
    filter_upwards [hx_pos] with k hk
    have hmc := slr_ols_mean_and_cov (x k) hk β₀ β₁ σ (hmem k) (hzero k) (hcov k)
    rw [Ch06.mse_eq_bias_sq_add_variance (hmem1 k), Ch06.bias, hmc.1.1, hmc.2.1]
    ring

private lemma iIndepFun_hasLaw_sum_mul_gaussianReal {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype ι]
    {X : ι → Ω → ℝ} (hindep : iIndepFun X μ) {m : ι → ℝ} {v : ι → ℝ≥0}
    (hX : ∀ i, HasLaw (X i) (gaussianReal (m i) (v i)) μ) (c : ι → ℝ) :
    HasLaw (fun ω ↦ ∑ i, c i * X i ω)
      (gaussianReal (∑ i, c i * m i)
        (∑ i, NNReal.mk ((c i) ^ 2) (sq_nonneg (c i)) * v i)) μ := by
  classical
  let Y : ι → Ω → ℝ := fun i ω ↦ c i * X i ω
  let m' : ι → ℝ := fun i ↦ c i * m i
  let v' : ι → ℝ≥0 := fun i ↦ NNReal.mk ((c i) ^ 2) (sq_nonneg (c i)) * v i
  have hY : ∀ i, HasLaw (Y i) (gaussianReal (m' i) (v' i)) μ := fun i ↦
    gaussianReal_const_mul (hX i) (c i)
  have hindY : iIndepFun Y μ :=
    hindep.comp (fun i z ↦ c i * z) (fun i ↦ measurable_const_mul (c i))
  have hsum : ∀ s : Finset ι,
      HasLaw (∑ i ∈ s, Y i) (gaussianReal (∑ i ∈ s, m' i) (∑ i ∈ s, v' i)) μ := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, gaussianReal_zero_var]
      exact hasLaw_dirac_of_ae_eq (Eventually.of_forall fun _ ↦ rfl)
    | @insert i s hi ih =>
      have hind_s : IndepFun (∑ j ∈ s, Y j) (Y i) μ :=
        hindY.indepFun_finsetSum_of_notMem₀ (fun j ↦ (hY j).aemeasurable) hi
      have hadd := hind_s.symm.hasLaw_add (hY i) ih
      rw [gaussianReal_conv_gaussianReal] at hadd
      simpa only [Finset.sum_insert hi] using hadd
  have hfin := hsum Finset.univ
  have hfun : (∑ i : ι, Y i) = fun ω ↦ ∑ i : ι, c i * X i ω := by
    ext ω
    rw [Finset.sum_apply]
  rwa [hfun] at hfin

private lemma slrBeta1_weights_sq_sum {n : ℕ} (x : Fin n → ℝ) (hx : 0 < slrSxx x) :
    ∑ i : Fin n, ((x i - sampleMeanVec x) / slrSxx x) ^ 2 = (slrSxx x)⁻¹ := by
  have hs : ∑ i : Fin n, ((x i - sampleMeanVec x) / slrSxx x) ^ 2 =
      (∑ i : Fin n, (x i - sampleMeanVec x) ^ 2) / (slrSxx x) ^ 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hs]
  change slrSxx x / (slrSxx x) ^ 2 = (slrSxx x)⁻¹
  field_simp [hx.ne']

private lemma slrBeta0_weights_sq_sum {n : ℕ} (x : Fin n → ℝ) (hx : 0 < slrSxx x) :
    ∑ i : Fin n, ((n : ℝ)⁻¹ - sampleMeanVec x * ((x i - sampleMeanVec x) / slrSxx x)) ^ 2 =
      (n : ℝ)⁻¹ + (sampleMeanVec x) ^ 2 / slrSxx x := by
  have hn := pos_of_slrSxx_pos hx
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  let a₁ : Fin n → ℝ := fun i ↦ (x i - sampleMeanVec x) / slrSxx x
  have hsum_a₁ : ∑ i : Fin n, a₁ i = 0 := by
    simp only [a₁, ← Finset.sum_div, sum_sub_sampleMeanVec hn x, zero_div]
  have hpt : ∀ i : Fin n,
      ((n : ℝ)⁻¹ - sampleMeanVec x * ((x i - sampleMeanVec x) / slrSxx x)) ^ 2 =
        (n : ℝ)⁻¹ ^ 2 - 2 * ((n : ℝ)⁻¹ * sampleMeanVec x) * a₁ i +
          (sampleMeanVec x) ^ 2 * a₁ i ^ 2 := fun i ↦ by
    dsimp only [a₁]
    ring
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hsum_a₁, mul_zero, sub_zero]
  change (n : ℝ) * (n : ℝ)⁻¹ ^ 2 +
      (sampleMeanVec x) ^ 2 * ∑ i : Fin n, ((x i - sampleMeanVec x) / slrSxx x) ^ 2 = _
  rw [slrBeta1_weights_sq_sum x hx]
  field_simp [hn_ne, hx.ne']

private lemma slrBeta1_eq_beta_add_sum {n : ℕ} (x : Fin n → ℝ) (hx : 0 < slrSxx x)
    (β₀ β₁ : ℝ) (e : Fin n → ℝ) :
    slrBeta1 x (fun i ↦ β₀ + β₁ * x i + e i) =
      β₁ + ∑ i : Fin n, ((x i - sampleMeanVec x) / slrSxx x) * e i := by
  have hn := pos_of_slrSxx_pos hx
  rw [slrBeta1_linear x hx]
  simp only [slrBeta1, slrSxy_eq_sum_dev_mul hn, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma slrBeta0_eq_beta_add_sum {n : ℕ} (x : Fin n → ℝ) (hx : 0 < slrSxx x)
    (β₀ β₁ : ℝ) (e : Fin n → ℝ) :
    slrBeta0 x (fun i ↦ β₀ + β₁ * x i + e i) =
      β₀ + ∑ i : Fin n, ((n : ℝ)⁻¹ - sampleMeanVec x *
        ((x i - sampleMeanVec x) / slrSxx x)) * e i := by
  have hn := pos_of_slrSxx_pos hx
  rw [slrBeta0_linear x hx]
  simp only [slrBeta0, sampleMeanVec, slrBeta1, slrSxy_eq_sum_dev_mul hn]
  rw [Finset.sum_div, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- **Exact Finite-Sample Gaussian Law of Simple OLS Estimators** (Wasserman, Theorem 13.8–13.9):
under `Y ω i = β₀ + β₁ x i + ε ω i` with `0 < slrSxx x` and independent `ε ω i ~ N(0, σ²)`,
`slrBeta1 x Y ~ N(β₁, σ² / S_xx)` and `slrBeta0 x Y ~ N(β₀, σ² (n⁻¹ + x̄² / S_xx))`. -/
theorem slr_ols_hasLaw_gaussian {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (x : Fin n → ℝ) (hx : 0 < slrSxx x)
    (β₀ β₁ σ : ℝ) {ε : Ω → Fin n → ℝ}
    (hindep : iIndepFun (fun i ω ↦ ε ω i) μ)
    (hε : ∀ i, HasLaw (fun ω ↦ ε ω i) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) μ) :
    let Y : Ω → Fin n → ℝ := fun ω i ↦ β₀ + β₁ * x i + ε ω i
    HasLaw (fun ω ↦ slrBeta1 x (Y ω))
        (gaussianReal β₁ ⟨σ ^ 2 / slrSxx x, div_nonneg (sq_nonneg σ) hx.le⟩) μ ∧
      HasLaw (fun ω ↦ slrBeta0 x (Y ω))
        (gaussianReal β₀
          ⟨σ ^ 2 * ((n : ℝ)⁻¹ + (sampleMeanVec x) ^ 2 / slrSxx x),
            mul_nonneg (sq_nonneg σ) (by positivity)⟩) μ := by
  intro Y
  let a₁ : Fin n → ℝ := fun i ↦ (x i - sampleMeanVec x) / slrSxx x
  let a₀ : Fin n → ℝ := fun i ↦ (n : ℝ)⁻¹ - sampleMeanVec x * a₁ i
  have h1_sum := iIndepFun_hasLaw_sum_mul_gaussianReal hindep hε a₁
  have h0_sum := iIndepFun_hasLaw_sum_mul_gaussianReal hindep hε a₀
  have h1_add := gaussianReal_const_add h1_sum β₁
  have h0_add := gaussianReal_const_add h0_sum β₀
  have hv1 : (∑ i : Fin n, NNReal.mk (a₁ i ^ 2) (sq_nonneg (a₁ i)) *
        NNReal.mk (σ ^ 2) (sq_nonneg σ)) =
      NNReal.mk (σ ^ 2 / slrSxx x) (div_nonneg (sq_nonneg σ) hx.le) := by
    apply NNReal.coe_injective
    simp only [NNReal.coe_sum, NNReal.coe_mul, NNReal.coe_mk, ← Finset.sum_mul]
    rw [show ∑ i : Fin n, a₁ i ^ 2 = (slrSxx x)⁻¹ from slrBeta1_weights_sq_sum x hx]
    ring
  have hv0 : (∑ i : Fin n, NNReal.mk (a₀ i ^ 2) (sq_nonneg (a₀ i)) *
        NNReal.mk (σ ^ 2) (sq_nonneg σ)) =
      NNReal.mk (σ ^ 2 * ((n : ℝ)⁻¹ + (sampleMeanVec x) ^ 2 / slrSxx x))
        (mul_nonneg (sq_nonneg σ) (by positivity)) := by
    apply NNReal.coe_injective
    simp only [NNReal.coe_sum, NNReal.coe_mul, NNReal.coe_mk, ← Finset.sum_mul]
    rw [show ∑ i : Fin n, a₀ i ^ 2 = (n : ℝ)⁻¹ + (sampleMeanVec x) ^ 2 / slrSxx x from
      slrBeta0_weights_sq_sum x hx]
    ring
  have h1_law : HasLaw (fun ω ↦ β₁ + ∑ i : Fin n, a₁ i * ε ω i)
      (gaussianReal β₁ (NNReal.mk (σ ^ 2 / slrSxx x) (div_nonneg (sq_nonneg σ) hx.le))) μ := by
    convert h1_add using 2
    · simp
    · exact hv1.symm
  have h0_law : HasLaw (fun ω ↦ β₀ + ∑ i : Fin n, a₀ i * ε ω i)
      (gaussianReal β₀ (NNReal.mk (σ ^ 2 * ((n : ℝ)⁻¹ + (sampleMeanVec x) ^ 2 / slrSxx x))
        (mul_nonneg (sq_nonneg σ) (by positivity)))) μ := by
    convert h0_add using 2
    · simp
    · exact hv0.symm
  refine ⟨h1_law.congr (Eventually.of_forall fun ω ↦ ?_),
      h0_law.congr (Eventually.of_forall fun ω ↦ ?_)⟩
  · dsimp only [Y, a₁]
    exact slrBeta1_eq_beta_add_sum x hx β₀ β₁ (ε ω)
  · dsimp only [Y, a₀, a₁]
    exact slrBeta0_eq_beta_add_sum x hx β₀ β₁ (ε ω)

/-- **Lindeberg Central Limit Theorem for Triangular Weighted Sums of I.I.D. Errors**
(Wasserman, Theorem 13.9): if `ε k i` are rowwise independent with common centered `L²` law `ν`
having variance `σ²`, `∑ i, (a k i)² → 1`, and `max_i |a k i| → 0`, then
`∑ i, a k i * ε k i →ᵈ N(0, σ²)`. -/
theorem weighted_sum_tendstoInDistribution_of_lindeberg
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} [∀ k, IsProbabilityMeasure (P k)]
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {ι : ℕ → Type*} [∀ k, Fintype (ι k)]
    (a : ∀ k, ι k → ℝ) (ε : ∀ k, ι k → Ω k → ℝ)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {σ : ℝ} {Z : Ω' → ℝ}
    (hindep : ∀ k, iIndepFun (ε k) (P k))
    (hε : ∀ k i, HasLaw (ε k i) ν (P k))
    (hν_L2 : MemLp (id : ℝ → ℝ) 2 ν)
    (hν_zero : ∫ z : ℝ, z ∂ν = 0)
    (hν_var : Var[id; ν] = σ ^ 2)
    (hnorm : Tendsto (fun k ↦ ∑ i, (a k i) ^ 2) atTop (𝓝 1))
    (hmax : Tendsto (fun k ↦ ⨆ i, |a k i|) atTop (𝓝 0))
    (hZ : HasLaw Z (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) μ') :
    TendstoInDistribution (fun k ω ↦ ∑ i, a k i * ε k i ω) atTop Z P μ' := by
  let X : (k : ℕ) → ι k → Ω k → ℝ := fun k i ω ↦ a k i * ε k i ω
  have hX_indep : ∀ k, iIndepFun (X k) (P k) := fun k ↦
    (hindep k).comp (fun i z ↦ a k i * z) (fun i ↦ measurable_const_mul (a k i))
  have hε_L2 : ∀ k i, MemLp (ε k i) 2 (P k) := fun k i ↦ (hε k i).memLp hν_L2
  have hX_L2 : ∀ k i, MemLp (X k i) 2 (P k) := fun k i ↦ (hε_L2 k i).const_mul (a k i)
  have hX_zero : ∀ k i, (P k)[X k i] = 0 := by
    intro k i
    simp only [X]
    rw [integral_const_mul, (hε k i).integral_eq, hν_zero, mul_zero]
  have hX_var : ∀ k i, Var[X k i; P k] = (a k i) ^ 2 * σ ^ 2 := by
    intro k i
    simp only [X]
    rw [variance_const_mul, (hε k i).variance_eq, hν_var]
  have hvar : Tendsto (fun k ↦ ∑ i, Var[X k i; P k]) atTop
      (𝓝 ((⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) : ℝ)) := by
    simp only [hX_var, ← Finset.sum_mul]
    simpa only [one_mul] using hnorm.mul_const (σ ^ 2)
  refine hZ.tendstoInDistribution_sum_of_lindeberg hX_indep hX_L2 hX_zero hvar fun δ hδ ↦ ?_
  let M : ℕ → ℝ := fun k ↦ ⨆ i : ι k, |a k i|
  let R : ℕ → ℝ≥0 := fun k ↦
    if hpos : 0 < M k then NNReal.mk (δ / (2 * M k)) (div_nonneg hδ.le (by positivity))
    else NNReal.mk k (Nat.cast_nonneg k)
  have hR_top : Tendsto R atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro B
    let C : ℝ := max (B : ℝ) 1
    have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hM_ev : ∀ᶠ k in atTop, M k < δ / (2 * C) :=
      hmax (Iio_mem_nhds (by positivity))
    have hk_ev : ∀ᶠ k : ℕ in atTop, (B : ℝ) ≤ (k : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually_ge_atTop (B : ℝ)
    obtain ⟨K, hK⟩ := (hM_ev.and hk_ev).exists_forall_of_atTop
    refine ⟨K, fun k hk ↦ ?_⟩
    obtain ⟨hMk, hBk⟩ := hK k hk
    change (B : ℝ) ≤ (R k : ℝ)
    dsimp only [R]
    by_cases hpos : 0 < M k
    · rw [dite_eq_left hpos]
      have hlt : C < δ / (2 * M k) := by
        rw [lt_div_iff₀ (by positivity)]
        rw [lt_div_iff₀ (by positivity)] at hMk
        linarith
      exact (le_max_left (B : ℝ) 1).trans hlt.le
    · rw [dite_eq_right hpos]
      exact hBk
  let tail : ℕ → ℝ := fun k ↦
    ∫ z : ℝ, {z | (R k : ℝ) < |z|}.indicator (fun z ↦ z ^ 2) z ∂ν
  have htail_lim : Tendsto tail atTop (𝓝 0) := by
    have ht := hν_L2.tendsto_integral_indicator_norm_sq.comp hR_top
    refine ht.congr fun k ↦ integral_congr_ae (.of_forall fun z ↦ ?_)
    simp [Real.norm_eq_abs, sq_abs]
  have hupper_lim : Tendsto (fun k ↦ (∑ i, (a k i) ^ 2) * tail k) atTop (𝓝 0) := by
    simpa only [one_mul, mul_zero] using hnorm.mul htail_lim
  refine squeeze_zero (fun k ↦ Finset.sum_nonneg fun i _ ↦ integral_nonneg fun _ ↦ ?_)
    (fun k ↦ ?_) hupper_lim
  · exact Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _
  · have hterm : ∀ i : ι k,
        (P k)[{ω | δ ≤ |X k i ω|}.indicator (fun ω ↦ X k i ω ^ 2)] ≤ (a k i) ^ 2 * tail k := by
      intro i
      by_cases ha : a k i = 0
      · have h0 : {ω | δ ≤ |X k i ω|}.indicator (fun ω ↦ X k i ω ^ 2) = 0 := by
          ext ω
          simp [X, ha, hδ.not_ge]
        rw [h0, Pi.zero_def, integral_zero]
        exact mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦
          Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)
      · have ha_pos : 0 < |a k i| := abs_pos.mpr ha
        have hMi : |a k i| ≤ M k :=
          le_ciSup (f := fun j ↦ |a k j|) (Set.finite_range _).bddAbove i
        have hMk_pos : 0 < M k := lt_of_lt_of_le ha_pos hMi
        have hRk : (R k : ℝ) = δ / (2 * M k) := by
          dsimp only [R]
          rw [dite_eq_left hMk_pos]
          rfl
        let f : ℝ → ℝ := fun z ↦ {z | δ ≤ |a k i * z|}.indicator (fun z ↦ z ^ 2) z
        have hf_meas : Measurable f :=
          (measurable_id.pow_const 2).indicator
            (measurableSet_le measurable_const (continuous_abs.measurable.comp
              (measurable_const_mul _)))
        have heq_map :
            (P k)[{ω | δ ≤ |X k i ω|}.indicator (fun ω ↦ X k i ω ^ 2)] =
              (a k i) ^ 2 * ∫ z : ℝ, f z ∂ν := by
          have hpt : {ω | δ ≤ |X k i ω|}.indicator (fun ω ↦ X k i ω ^ 2) =
              fun ω ↦ (a k i) ^ 2 * f (ε k i ω) := by
            ext ω
            simp only [X, f, Set.indicator_apply, Set.mem_ofPred_eq]
            split_ifs <;> ring
          rw [hpt, integral_const_mul, ← Function.comp_def f (ε k i),
            (hε k i).integral_comp hf_meas.aestronglyMeasurable]
        have hf_int : Integrable f ν := by
          refine hν_L2.integrable_sq.indicator₀ ?_
          exact (measurableSet_le measurable_const
            (continuous_abs.measurable.comp (measurable_const_mul _))).nullMeasurableSet
        have htail_int : Integrable
            ({z : ℝ | (R k : ℝ) < |z|}.indicator (fun z ↦ z ^ 2)) ν := by
          refine hν_L2.integrable_sq.indicator₀ ?_
          exact (measurableSet_lt measurable_const continuous_abs.measurable).nullMeasurableSet
        have hmono : f ≤ {z : ℝ | (R k : ℝ) < |z|}.indicator (fun z ↦ z ^ 2) := by
          intro z
          simp only [f, Set.indicator_apply, Set.mem_ofPred_eq]
          split_ifs with h1 h2
          · exact le_rfl
          · exfalso
            have hle : δ ≤ M k * |z| := by
              calc δ ≤ |a k i * z| := h1
                _ = |a k i| * |z| := abs_mul _ _
                _ ≤ M k * |z| := mul_le_mul_of_nonneg_right hMi (abs_nonneg z)
            have hdiv : δ / M k ≤ |z| := (div_le_iff₀' hMk_pos).mpr hle
            have hlt : (R k : ℝ) < |z| := by
              rw [hRk]
              exact (div_lt_div_iff₀ (by positivity) hMk_pos).mpr (by nlinarith) |>.trans_le hdiv
            exact h2 hlt
          · exact sq_nonneg z
          · exact le_rfl
        rw [heq_map]
        exact mul_le_mul_of_nonneg_left (integral_mono hf_int htail_int hmono) (sq_nonneg _)
    calc ∑ i : ι k, (P k)[{ω | δ ≤ |X k i ω|}.indicator (fun ω ↦ X k i ω ^ 2)]
        ≤ ∑ i : ι k, (a k i) ^ 2 * tail k := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (∑ i : ι k, (a k i) ^ 2) * tail k := (Finset.sum_mul _ _ _).symm

/-- **Asymptotic Normality of the Simple OLS Slope Estimator** (Wasserman, Theorem 13.9):
under `Y k ω i = β₀ + β₁ x k i + ε k ω i` with rowwise i.i.d. centered `L²` errors of variance
`σ²`, `0 < slrSxx (x k)` eventually, and vanishing slope leverage
`max_i |x k i - x̄_k| / √(S_xx(x k)) → 0`, we have
`√(S_xx(x k)) * (slrBeta1 (x k) (Y k) - β₁) →ᵈ N(0, σ²)`. -/
theorem slr_beta1_asymptotically_normal {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {μ : Measure Ω} {μ' : Measure Ω'}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (n : ℕ → ℕ) (x : ∀ k, Fin (n k) → ℝ) (β₀ β₁ σ : ℝ)
    (ε : ∀ k, Ω → Fin (n k) → ℝ) {ν : Measure ℝ} [IsProbabilityMeasure ν] {Z : Ω' → ℝ}
    (hindep : ∀ k, iIndepFun (fun i ω ↦ ε k ω i) μ)
    (hε : ∀ k i, HasLaw (fun ω ↦ ε k ω i) ν μ)
    (hν_L2 : MemLp (id : ℝ → ℝ) 2 ν)
    (hν_zero : ∫ z : ℝ, z ∂ν = 0)
    (hν_var : Var[id; ν] = σ ^ 2)
    (hx_pos : ∀ᶠ k in atTop, 0 < slrSxx (x k))
    (hlev : Tendsto (fun k ↦ ⨆ i : Fin (n k),
      |x k i - sampleMeanVec (x k)| / √(slrSxx (x k))) atTop (𝓝 0))
    (hZ : HasLaw Z (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) μ') :
    let Y : ∀ k, Ω → Fin (n k) → ℝ := fun k ω i ↦ β₀ + β₁ * x k i + ε k ω i
    TendstoInDistribution (fun k ω ↦ √(slrSxx (x k)) * (slrBeta1 (x k) (Y k ω) - β₁))
      atTop Z (fun _ ↦ μ) μ' := by
  intro Y
  let a : ∀ k, Fin (n k) → ℝ := fun k i ↦ (x k i - sampleMeanVec (x k)) / √(slrSxx (x k))
  have hnorm : Tendsto (fun k ↦ ∑ i : Fin (n k), (a k i) ^ 2) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hx_pos] with k hk
    symm
    have hs : ∑ i : Fin (n k), (a k i) ^ 2 =
        (∑ i : Fin (n k), (x k i - sampleMeanVec (x k)) ^ 2) / (√(slrSxx (x k))) ^ 2 := by
      simp only [a, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hs, Real.sq_sqrt hk.le]
    exact div_self hk.ne'
  have hmax : Tendsto (fun k ↦ ⨆ i : Fin (n k), |a k i|) atTop (𝓝 0) := by
    refine hlev.congr fun k ↦ iSup_congr fun i ↦ ?_
    simp [a, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hclt := weighted_sum_tendstoInDistribution_of_lindeberg (Ω := fun _ ↦ Ω)
    (P := fun _ ↦ μ) a (fun k i ω ↦ ε k ω i) hindep hε hν_L2 hν_zero hν_var hnorm hmax hZ
  refine hclt.congr (fun k ↦ Eventually.of_forall fun ω ↦ ?_) EventuallyEq.rfl
  dsimp only [Y, a]
  by_cases hk : 0 < slrSxx (x k)
  · rw [slrBeta1_eq_beta_add_sum (x k) hk, add_sub_cancel_left, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsq : √(slrSxx (x k)) * √(slrSxx (x k)) = slrSxx (x k) := Real.mul_self_sqrt hk.le
    symm
    calc √(slrSxx (x k)) * ((x k i - sampleMeanVec (x k)) / slrSxx (x k) * ε k ω i)
        = (√(slrSxx (x k)) * (x k i - sampleMeanVec (x k)) /
            (√(slrSxx (x k)) * √(slrSxx (x k)))) * ε k ω i := by rw [hsq]; ring
      _ = (x k i - sampleMeanVec (x k)) / √(slrSxx (x k)) * ε k ω i := by
            have hs_ne : √(slrSxx (x k)) ≠ 0 := (Real.sqrt_pos.mpr hk).ne'
            field_simp [hs_ne]
  · have hle : slrSxx (x k) ≤ 0 := not_lt.mp hk
    have heq0 : slrSxx (x k) = 0 := le_antisymm hle (slrSxx_nonneg (x k))
    simp [heq0]

/-- **Asymptotic Normality of the Simple OLS Intercept Estimator** (Wasserman, Theorem 13.9):
under `Y k ω i = β₀ + β₁ x k i + ε k ω i` with rowwise i.i.d. centered `L²` errors of variance
`σ²`, `0 < slrSxx (x k)` eventually, and vanishing intercept weight leverage, we have
`(n k⁻¹ + x̄_k² / S_xx(x k))⁻¹/² * (slrBeta0 (x k) (Y k) - β₀) →ᵈ N(0, σ²)`. -/
theorem slr_beta0_asymptotically_normal {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {μ : Measure Ω} {μ' : Measure Ω'}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (n : ℕ → ℕ) (x : ∀ k, Fin (n k) → ℝ) (β₀ β₁ σ : ℝ)
    (ε : ∀ k, Ω → Fin (n k) → ℝ) {ν : Measure ℝ} [IsProbabilityMeasure ν] {Z : Ω' → ℝ}
    (hindep : ∀ k, iIndepFun (fun i ω ↦ ε k ω i) μ)
    (hε : ∀ k i, HasLaw (fun ω ↦ ε k ω i) ν μ)
    (hν_L2 : MemLp (id : ℝ → ℝ) 2 ν)
    (hν_zero : ∫ z : ℝ, z ∂ν = 0)
    (hν_var : Var[id; ν] = σ ^ 2)
    (hx_pos : ∀ᶠ k in atTop, 0 < slrSxx (x k))
    (hlev : Tendsto (fun k ↦ ⨆ i : Fin (n k),
      |((n k : ℝ)⁻¹ - sampleMeanVec (x k) * (x k i - sampleMeanVec (x k)) / slrSxx (x k)) /
        √((n k : ℝ)⁻¹ + (sampleMeanVec (x k)) ^ 2 / slrSxx (x k))|) atTop (𝓝 0))
    (hZ : HasLaw Z (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) μ') :
    let Y : ∀ k, Ω → Fin (n k) → ℝ := fun k ω i ↦ β₀ + β₁ * x k i + ε k ω i
    TendstoInDistribution
      (fun k ω ↦ (√((n k : ℝ)⁻¹ + (sampleMeanVec (x k)) ^ 2 / slrSxx (x k)))⁻¹ *
        (slrBeta0 (x k) (Y k ω) - β₀))
      atTop Z (fun _ ↦ μ) μ' := by
  intro Y
  let d₀ : ℕ → ℝ := fun k ↦ √((n k : ℝ)⁻¹ + (sampleMeanVec (x k)) ^ 2 / slrSxx (x k))
  let a : ∀ k, Fin (n k) → ℝ := fun k i ↦
    ((n k : ℝ)⁻¹ - sampleMeanVec (x k) * ((x k i - sampleMeanVec (x k)) / slrSxx (x k))) / d₀ k
  have hd₀_pos : ∀ᶠ k in atTop, 0 < d₀ k := by
    filter_upwards [hx_pos] with k hk
    have hn : 0 < n k := pos_of_slrSxx_pos hk
    exact Real.sqrt_pos.mpr (by positivity)
  have hnorm : Tendsto (fun k ↦ ∑ i : Fin (n k), (a k i) ^ 2) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hx_pos, hd₀_pos] with k hk hd
    symm
    have hs : ∑ i : Fin (n k), (a k i) ^ 2 =
        (∑ i : Fin (n k), ((n k : ℝ)⁻¹ - sampleMeanVec (x k) *
          ((x k i - sampleMeanVec (x k)) / slrSxx (x k))) ^ 2) / (d₀ k) ^ 2 := by
      simp only [a, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hs, slrBeta0_weights_sq_sum (x k) hk, Real.sq_sqrt (by positivity)]
    have hsum_ne : (n k : ℝ)⁻¹ + (sampleMeanVec (x k)) ^ 2 / slrSxx (x k) ≠ 0 := by
      have hn : 0 < n k := pos_of_slrSxx_pos hk
      positivity
    exact div_self hsum_ne
  have hmax : Tendsto (fun k ↦ ⨆ i : Fin (n k), |a k i|) atTop (𝓝 0) := by
    refine hlev.congr fun k ↦ iSup_congr fun i ↦ ?_
    simp [a, d₀, mul_div_assoc']
  have hclt := weighted_sum_tendstoInDistribution_of_lindeberg (Ω := fun _ ↦ Ω)
    (P := fun _ ↦ μ) a (fun k i ω ↦ ε k ω i) hindep hε hν_L2 hν_zero hν_var hnorm hmax hZ
  have hY_meas : ∀ k, AEMeasurable (fun ω ↦
      (d₀ k)⁻¹ * (slrBeta0 (x k) (Y k ω) - β₀)) μ := by
    intro k
    have hYm : ∀ i, AEMeasurable (fun ω ↦ Y k ω i) μ := fun i ↦
      (aemeasurable_const.add (hε k i).aemeasurable)
    have hmY : AEMeasurable (fun ω ↦ sampleMeanVec (Y k ω)) μ :=
      (Finset.aemeasurable_fun_sum _ fun i _ ↦ hYm i).const_mul _
    have hsxy : AEMeasurable (fun ω ↦ slrSxy (x k) (Y k ω)) μ :=
      Finset.aemeasurable_fun_sum _ fun i _ ↦
        aemeasurable_const.mul ((hYm i).sub hmY)
    have hb1 : AEMeasurable (fun ω ↦ slrBeta1 (x k) (Y k ω)) μ := hsxy.div_const _
    have hb0 : AEMeasurable (fun ω ↦ slrBeta0 (x k) (Y k ω)) μ :=
      hmY.sub (hb1.mul_const _)
    exact aemeasurable_const.mul (hb0.sub_const _)
  refine ⟨hY_meas, hZ.aemeasurable, ?_⟩
  refine hclt.tendsto.congr' ?_
  filter_upwards [hx_pos] with k hk
  congr 1
  refine Measure.map_congr (Eventually.of_forall fun ω ↦ ?_)
  dsimp only [Y, a]
  rw [slrBeta0_eq_beta_add_sum (x k) hk, add_sub_cancel_left, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- **Sufficient Condition for Vanishing Intercept Leverage** (Wasserman, Theorem 13.9):
if `n k → ∞`, `0 < slrSxx (x k)` eventually, and the slope leverage vanishes, then the
intercept weights also have vanishing maximum absolute value. -/
theorem slr_beta0_leverage_tendsto_zero (n : ℕ → ℕ) (x : ∀ k, Fin (n k) → ℝ)
    (hn : Tendsto n atTop atTop) (hx_pos : ∀ᶠ k in atTop, 0 < slrSxx (x k))
    (hlev : Tendsto (fun k ↦ ⨆ i : Fin (n k),
      |x k i - sampleMeanVec (x k)| / √(slrSxx (x k))) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ⨆ i : Fin (n k),
      |((n k : ℝ)⁻¹ - sampleMeanVec (x k) * (x k i - sampleMeanVec (x k)) / slrSxx (x k)) /
        √((n k : ℝ)⁻¹ + (sampleMeanVec (x k)) ^ 2 / slrSxx (x k))|) atTop (𝓝 0) := by
  let S : ℕ → ℝ := fun k ↦ ⨆ i : Fin (n k), |x k i - sampleMeanVec (x k)| / √(slrSxx (x k))
  have hS_nn : ∀ k, 0 ≤ S k := fun k ↦ Real.iSup_nonneg fun _ ↦ by positivity
  have hbound : ∀ᶠ k in atTop,
      (⨆ i : Fin (n k),
        |((n k : ℝ)⁻¹ - sampleMeanVec (x k) * (x k i - sampleMeanVec (x k)) / slrSxx (x k)) /
          √((n k : ℝ)⁻¹ + (sampleMeanVec (x k)) ^ 2 / slrSxx (x k))|) ≤
        √((n k : ℝ)⁻¹) + S k := by
    filter_upwards [hx_pos] with k hk
    have hn_pos : 0 < n k := pos_of_slrSxx_pos hk
    have : Nonempty (Fin (n k)) := ⟨⟨0, hn_pos⟩⟩
    have hn_inv_pos : (0 : ℝ) < (n k : ℝ)⁻¹ := by positivity
    let d₀ : ℝ := √((n k : ℝ)⁻¹ + (sampleMeanVec (x k)) ^ 2 / slrSxx (x k))
    have hd₀_pos : 0 < d₀ := Real.sqrt_pos.mpr (by positivity)
    refine ciSup_le fun i ↦ ?_
    have htri : |((n k : ℝ)⁻¹ - sampleMeanVec (x k) *
          (x k i - sampleMeanVec (x k)) / slrSxx (x k)) / d₀| ≤
        (n k : ℝ)⁻¹ / d₀ +
          |sampleMeanVec (x k) * (x k i - sampleMeanVec (x k)) / slrSxx (x k)| / d₀ := by
      rw [abs_div, abs_of_pos hd₀_pos, ← add_div]
      refine div_le_div_of_nonneg_right ?_ hd₀_pos.le
      calc |(n k : ℝ)⁻¹ - sampleMeanVec (x k) * (x k i - sampleMeanVec (x k)) / slrSxx (x k)|
          ≤ |(n k : ℝ)⁻¹| + |sampleMeanVec (x k) * (x k i - sampleMeanVec (x k)) / slrSxx (x k)| :=
            abs_sub _ _
        _ = (n k : ℝ)⁻¹ + _ := by rw [abs_of_pos hn_inv_pos]
    have h1 : (n k : ℝ)⁻¹ / d₀ ≤ √((n k : ℝ)⁻¹) := by
      have hd_ge : √((n k : ℝ)⁻¹) ≤ d₀ :=
        Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))
      calc (n k : ℝ)⁻¹ / d₀ ≤ (n k : ℝ)⁻¹ / √((n k : ℝ)⁻¹) :=
            div_le_div_of_nonneg_left hn_inv_pos.le (Real.sqrt_pos.mpr hn_inv_pos) hd_ge
        _ = √((n k : ℝ)⁻¹) := by
            have hsq : (n k : ℝ)⁻¹ = √((n k : ℝ)⁻¹) * √((n k : ℝ)⁻¹) :=
              (Real.mul_self_sqrt hn_inv_pos.le).symm
            rw [div_eq_iff (Real.sqrt_pos.mpr hn_inv_pos).ne']
            exact hsq
    have h2 : |sampleMeanVec (x k) * (x k i - sampleMeanVec (x k)) / slrSxx (x k)| / d₀ ≤
        S k := by
      have hratio : |sampleMeanVec (x k)| / √(slrSxx (x k)) ≤ d₀ := by
        have hsq_le : (|sampleMeanVec (x k)| / √(slrSxx (x k))) ^ 2 ≤ d₀ ^ 2 := by
          rw [div_pow, sq_abs, Real.sq_sqrt hk.le, Real.sq_sqrt (by positivity)]
          exact le_add_of_nonneg_left hn_inv_pos.le
        exact le_of_sq_le_sq hsq_le hd₀_pos.le
      have hfactor : |sampleMeanVec (x k)| / √(slrSxx (x k)) / d₀ ≤ 1 :=
        (div_le_one hd₀_pos).mpr hratio
      have hS_i : |x k i - sampleMeanVec (x k)| / √(slrSxx (x k)) ≤ S k :=
        le_ciSup (f := fun j ↦ |x k j - sampleMeanVec (x k)| / √(slrSxx (x k)))
          (Set.finite_range _).bddAbove i
      have hrewrite : |sampleMeanVec (x k) * (x k i - sampleMeanVec (x k)) / slrSxx (x k)| / d₀ =
          (|sampleMeanVec (x k)| / √(slrSxx (x k)) / d₀) *
            (|x k i - sampleMeanVec (x k)| / √(slrSxx (x k))) := by
        have hsq : √(slrSxx (x k)) * √(slrSxx (x k)) = slrSxx (x k) :=
          Real.mul_self_sqrt hk.le
        rw [abs_div, abs_mul, abs_of_pos hk]
        calc |sampleMeanVec (x k)| * |x k i - sampleMeanVec (x k)| / slrSxx (x k) / d₀
            = |sampleMeanVec (x k)| * |x k i - sampleMeanVec (x k)| /
                (√(slrSxx (x k)) * √(slrSxx (x k))) / d₀ := by rw [hsq]
          _ = (|sampleMeanVec (x k)| / √(slrSxx (x k)) / d₀) *
                (|x k i - sampleMeanVec (x k)| / √(slrSxx (x k))) := by ring
      rw [hrewrite]
      calc (|sampleMeanVec (x k)| / √(slrSxx (x k)) / d₀) *
            (|x k i - sampleMeanVec (x k)| / √(slrSxx (x k)))
          ≤ 1 * S k := mul_le_mul hfactor hS_i (by positivity) zero_le_one
        _ = S k := one_mul _
    exact htri.trans (add_le_add h1 h2)
  have hlim : Tendsto (fun k ↦ √((n k : ℝ)⁻¹) + S k) atTop (𝓝 0) := by
    have hn_inv : Tendsto (fun k ↦ (n k : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hn)
    have hsqrt : Tendsto (fun k ↦ √((n k : ℝ)⁻¹)) atTop (𝓝 0) := by
      have h := (Real.continuous_sqrt.tendsto 0).comp hn_inv
      rw [Real.sqrt_zero] at h
      exact h
    simpa only [add_zero] using hsqrt.add hlev
  exact squeeze_zero' (Eventually.of_forall fun k ↦ Real.iSup_nonneg fun _ ↦ abs_nonneg _)
    hbound hlim

private lemma slr_aemeasurable_y {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} (x : Fin n → ℝ) (β₀ β₁ : ℝ) {ε : Ω → Fin n → ℝ}
    (hε : ∀ i, AEMeasurable (fun ω ↦ ε ω i) μ) :
    ∀ i, AEMeasurable (fun ω ↦ β₀ + β₁ * x i + ε ω i) μ := fun i ↦
  aemeasurable_const.add (hε i)

private lemma slr_aemeasurable_beta1 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} (x : Fin n → ℝ) {Y : Ω → Fin n → ℝ}
    (hY : ∀ i, AEMeasurable (fun ω ↦ Y ω i) μ) :
    AEMeasurable (fun ω ↦ slrBeta1 x (Y ω)) μ := by
  have hmY : AEMeasurable (fun ω ↦ sampleMeanVec (Y ω)) μ :=
    (Finset.aemeasurable_fun_sum _ fun i _ ↦ hY i).const_mul _
  have hsxy : AEMeasurable (fun ω ↦ slrSxy x (Y ω)) μ :=
    Finset.aemeasurable_fun_sum _ fun i _ ↦ aemeasurable_const.mul ((hY i).sub hmY)
  exact hsxy.div_const _

private lemma slr_aemeasurable_beta0 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} (x : Fin n → ℝ) {Y : Ω → Fin n → ℝ}
    (hY : ∀ i, AEMeasurable (fun ω ↦ Y ω i) μ) :
    AEMeasurable (fun ω ↦ slrBeta0 x (Y ω)) μ := by
  have hmY : AEMeasurable (fun ω ↦ sampleMeanVec (Y ω)) μ :=
    (Finset.aemeasurable_fun_sum _ fun i _ ↦ hY i).const_mul _
  exact hmY.sub ((slr_aemeasurable_beta1 x hY).mul_const _)

private lemma slr_aemeasurable_rss {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} (x : Fin n → ℝ) {Y : Ω → Fin n → ℝ}
    (hY : ∀ i, AEMeasurable (fun ω ↦ Y ω i) μ) :
    AEMeasurable (fun ω ↦ slrRSS x (Y ω)) μ := by
  have hb0 := slr_aemeasurable_beta0 x hY
  have hb1 := slr_aemeasurable_beta1 x hY
  simp only [slrRSS, slrObjective]
  refine Finset.aemeasurable_fun_sum _ fun i _ ↦ ?_
  exact ((hY i).sub (hb0.add (hb1.mul_const _))).pow_const 2

private lemma tendstoInDistribution_div_sigma {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {A : ℕ → Ω → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hA : TendstoInDistribution A atTop (id : ℝ → ℝ) (fun _ ↦ μ)
      (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ)))) :
    TendstoInDistribution (fun k ω ↦ A k ω / σ) atTop (id : ℝ → ℝ) (fun _ ↦ μ)
      (gaussianReal 0 1) := by
  have hcomp := hA.continuous_comp (g := fun z : ℝ ↦ z / σ) (continuous_id.div_const σ)
  have hmap : (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))).map (fun z : ℝ ↦ z / σ) =
      gaussianReal 0 1 := by
    rw [gaussianReal_map_div_const, zero_div]
    congr 1
    apply NNReal.coe_injective
    simp [div_self (sq_pos_of_pos hσ).ne']
  refine ⟨hcomp.forall_aemeasurable, aemeasurable_id, ?_⟩
  have h_eq : (⟨(gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))).map (fun z : ℝ ↦ z / σ),
      inferInstance⟩ : ProbabilityMeasure ℝ) =
      ⟨(gaussianReal 0 1).map (id : ℝ → ℝ), inferInstance⟩ := by
    apply Subtype.ext
    simpa [Measure.map_id] using hmap
  exact h_eq ▸ hcomp.tendsto

/-- **Standardized Simple OLS Estimated Standard Error for Slope**:
`se(β̂₁) = σ / √(S_xx)`. -/
noncomputable def slrBeta1StdErr {n : ℕ} (x : Fin n → ℝ) (σ : ℝ) : ℝ :=
  σ / √(slrSxx x)

/-- **Standardized Simple OLS Estimated Standard Error for Intercept**:
`se(β̂₀) = σ * √(n⁻¹ + x̄² / S_xx)`. -/
noncomputable def slrBeta0StdErr {n : ℕ} (x : Fin n → ℝ) (σ : ℝ) : ℝ :=
  σ * √((n : ℝ)⁻¹ + (sampleMeanVec x) ^ 2 / slrSxx x)

/-- **Standardized Asymptotic Normality of Simple OLS Slope** (Wasserman, Theorem 13.9):
`(β̂₁ - β₁) / (σ / √S_xx) →ᵈ N(0, 1)`. -/
theorem slr_beta1_isAsymptoticallyNormal {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (n : ℕ → ℕ) (x : ∀ k, Fin (n k) → ℝ) (β₀ β₁ σ : ℝ)
    (hσ : 0 < σ) (ε : ∀ k, Ω → Fin (n k) → ℝ) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hindep : ∀ k, iIndepFun (fun i ω ↦ ε k ω i) μ)
    (hε : ∀ k i, HasLaw (fun ω ↦ ε k ω i) ν μ)
    (hν_L2 : MemLp (id : ℝ → ℝ) 2 ν)
    (hν_zero : ∫ z : ℝ, z ∂ν = 0)
    (hν_var : Var[id; ν] = σ ^ 2)
    (hx_pos : ∀ᶠ k in atTop, 0 < slrSxx (x k))
    (hlev : Tendsto (fun k ↦ ⨆ i : Fin (n k),
      |x k i - sampleMeanVec (x k)| / √(slrSxx (x k))) atTop (𝓝 0)) :
    let Y : ∀ k, Ω → Fin (n k) → ℝ := fun k ω i ↦ β₀ + β₁ * x k i + ε k ω i
    Ch06.IsAsymptoticallyNormal μ (fun k ω ↦ slrBeta1 (x k) (Y k ω))
      (fun k _ ↦ slrBeta1StdErr (x k) σ) β₁ := by
  intro Y
  have hclt := slr_beta1_asymptotically_normal n x β₀ β₁ σ ε hindep hε hν_L2 hν_zero hν_var
    hx_pos hlev (HasLaw.id (μ := gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))))
  have hdiv := tendstoInDistribution_div_sigma hσ hclt
  refine hdiv.congr (fun k ↦ Eventually.of_forall fun ω ↦ ?_) EventuallyEq.rfl
  dsimp only [slrBeta1StdErr, Y]
  rw [div_div_eq_mul_div, mul_comm]

/-- **Standardized Asymptotic Normality of Simple OLS Intercept** (Wasserman, Theorem 13.9):
`(β̂₀ - β₀) / (σ √(n⁻¹ + x̄² / S_xx)) →ᵈ N(0, 1)`. -/
theorem slr_beta0_isAsymptoticallyNormal {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (n : ℕ → ℕ) (x : ∀ k, Fin (n k) → ℝ) (β₀ β₁ σ : ℝ)
    (hσ : 0 < σ) (ε : ∀ k, Ω → Fin (n k) → ℝ) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hindep : ∀ k, iIndepFun (fun i ω ↦ ε k ω i) μ)
    (hε : ∀ k i, HasLaw (fun ω ↦ ε k ω i) ν μ)
    (hν_L2 : MemLp (id : ℝ → ℝ) 2 ν)
    (hν_zero : ∫ z : ℝ, z ∂ν = 0)
    (hν_var : Var[id; ν] = σ ^ 2)
    (hx_pos : ∀ᶠ k in atTop, 0 < slrSxx (x k))
    (hlev : Tendsto (fun k ↦ ⨆ i : Fin (n k),
      |((n k : ℝ)⁻¹ - sampleMeanVec (x k) * (x k i - sampleMeanVec (x k)) / slrSxx (x k)) /
        √((n k : ℝ)⁻¹ + (sampleMeanVec (x k)) ^ 2 / slrSxx (x k))|) atTop (𝓝 0)) :
    let Y : ∀ k, Ω → Fin (n k) → ℝ := fun k ω i ↦ β₀ + β₁ * x k i + ε k ω i
    Ch06.IsAsymptoticallyNormal μ (fun k ω ↦ slrBeta0 (x k) (Y k ω))
      (fun k _ ↦ slrBeta0StdErr (x k) σ) β₀ := by
  intro Y
  have hclt := slr_beta0_asymptotically_normal n x β₀ β₁ σ ε hindep hε hν_L2 hν_zero hν_var
    hx_pos hlev (HasLaw.id (μ := gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))))
  have hdiv := tendstoInDistribution_div_sigma hσ hclt
  refine hdiv.congr (fun k ↦ Eventually.of_forall fun ω ↦ ?_) EventuallyEq.rfl
  dsimp only [slrBeta0StdErr, Y]
  rw [div_mul_eq_div_div_swap, inv_mul_eq_div]

/-- **Geometric Orthogonal-Projection Identity for Simple OLS Residual Sum of Squares**:
for `0 < slrSxx x`, the regression subspace `W = span {1, x}` in `EuclideanSpace ℝ (Fin n)`
has dimension `2`, its orthogonal complement `Wᗮ` has dimension `n - 2`, and
`slrRSS x e = ‖Wᗮ.starProjection (WithLp.toLp 2 e)‖²`. -/
theorem slrRSS_eq_norm_sq_starProjection {n : ℕ} (x e : Fin n → ℝ) (hx : 0 < slrSxx x) :
    let onesVec : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    let xVec : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
    let W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ {onesVec, xVec}
    Module.finrank ℝ W = 2 ∧ Module.finrank ℝ Wᗮ = n - 2 ∧
      slrRSS x e = ‖Wᗮ.starProjection (WithLp.toLp 2 e)‖ ^ 2 := by
  intro onesVec xVec W
  have hn := pos_of_slrSxx_pos hx
  let v : Fin 2 → EuclideanSpace ℝ (Fin n) := ![onesVec, xVec]
  have hrange : Set.range v = {onesVec, xVec} := by
    ext z
    simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_insert_iff, Set.mem_singleton_iff, v]
    tauto
  have hlin : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_two] at hg
    have hpt : ∀ i : Fin n, g 0 + g 1 * x i = 0 := fun i ↦ by
      have hi := congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) hg
      simpa [v, onesVec, xVec] using hi
    have hdev : ∑ i : Fin n, (x i - sampleMeanVec x) * (g 0 + g 1 * x i) = g 1 * slrSxx x := by
      have h1 : ∀ i : Fin n, (x i - sampleMeanVec x) * (g 0 + g 1 * x i) =
          (g 0 + g 1 * sampleMeanVec x) * (x i - sampleMeanVec x) +
            g 1 * (x i - sampleMeanVec x) ^ 2 := fun i ↦ by ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, sum_sub_sampleMeanVec hn x]
      simp [slrSxx]
    have hg1_mul : g 1 * slrSxx x = 0 := by
      rw [← hdev]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [hpt i, mul_zero]
    have hg1 : g 1 = 0 := (mul_eq_zero.mp hg1_mul).resolve_right hx.ne'
    have hg0 : g 0 = 0 := by
      have h0 := hpt ⟨0, hn⟩
      simpa [hg1] using h0
    exact Fin.forall_fin_two.2 ⟨hg0, hg1⟩
  have hW_fin : Module.finrank ℝ W = 2 := by
    have hw : W = Submodule.span ℝ (Set.range v) := by rw [hrange]
    rw [hw, finrank_span_eq_card hlin, Fintype.card_fin]
  have hW_orth : Module.finrank ℝ Wᗮ = n - 2 := by
    have hsum := W.finrank_add_finrank_orthogonal
    rw [hW_fin, finrank_euclideanSpace_fin] at hsum
    omega
  refine ⟨hW_fin, hW_orth, ?_⟩
  let eVec : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 e
  let fitVec : EuclideanSpace ℝ (Fin n) := slrBeta0 x e • onesVec + slrBeta1 x e • xVec
  let rVec : EuclideanSpace ℝ (Fin n) := eVec - fitVec
  have hfit_mem : fitVec ∈ W :=
    W.add_mem (W.smul_mem _ (Submodule.subset_span (by simp)))
      (W.smul_mem _ (Submodule.subset_span (by simp)))
  have hr_mem : rVec ∈ Wᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    refine Submodule.span_induction (p := fun y _ ↦ ⟪y, rVec⟫ = 0)
      (fun y hy ↦ ?_) (by simp) (fun y z _ _ hy hz ↦ by rw [inner_add_left, hy, hz, add_zero])
      (fun c y _ hy ↦ by rw [inner_smul_left, hy, mul_zero]) hu
    rcases hy with rfl | rfl
    · rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [rVec, fitVec, eVec, onesVec, xVec, dotProduct, star_trivial,
        WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul,
        Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one]
      exact slr_orthog_ones hn x e
    · rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [rVec, fitVec, eVec, onesVec, xVec, dotProduct, star_trivial,
        WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul,
        Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one]
      simpa only [mul_comm _ (x _)] using slr_orthog_x hn x e hx
  have he_eq : eVec = fitVec + rVec := by
    dsimp only [rVec]
    abel
  have hproj_fit : Wᗮ.starProjection fitVec = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff Wᗮ).2 (W.le_orthogonal_orthogonal hfit_mem)
  have hproj_r : Wᗮ.starProjection rVec = rVec := Submodule.starProjection_eq_self_iff.mpr hr_mem
  have hproj : Wᗮ.starProjection eVec = rVec := by
    rw [he_eq, map_add, hproj_fit, hproj_r, zero_add]
  rw [hproj, EuclideanSpace.real_norm_sq_eq]
  simp only [rVec, fitVec, eVec, onesVec, xVec, WithLp.ofLp_sub, WithLp.ofLp_add,
    WithLp.ofLp_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, mul_one, slrRSS, slrObjective]

/-- **Chi-Squared Distribution of Gaussian Simple OLS Residual Sum of Squares**
(Wasserman, Theorem 13.4 / §13.3):
for `Y ω i = β₀ + β₁ x i + ε ω i` with `0 < slrSxx x` and independent `ε ω i ~ N(0, σ²)`
(`σ ≠ 0`), `slrRSS x Y / σ² ~ χ²_{n - 2}`. -/
theorem slrRSS_div_sigmaSq_hasLaw_chiSquared {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (x : Fin n → ℝ) (hx : 0 < slrSxx x)
    (β₀ β₁ σ : ℝ) (hσ : σ ≠ 0) {ε : Ω → Fin n → ℝ}
    (hindep : iIndepFun (fun i ω ↦ ε ω i) μ)
    (hε : ∀ i, HasLaw (fun ω ↦ ε ω i) (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))) μ) :
    let Y : Ω → Fin n → ℝ := fun ω i ↦ β₀ + β₁ * x i + ε ω i
    HasLaw (fun ω ↦ slrRSS x (Y ω) / σ ^ 2)
      (TauCeti.Probability.chiSquaredMeasure ((n : ℝ) - 2)) μ := by
  intro Y
  have hn2 : 2 ≤ n := two_le_of_slrSxx_pos hx
  let onesVec : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let xVec : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ {onesVec, xVec}
  have hpi : HasLaw ε (Measure.pi fun _ : Fin n ↦
      gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))) μ := hindep.hasLaw_pi hε
  have hvec : HasLaw (fun ω ↦ WithLp.toLp 2 (ε ω))
      (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))) μ := by
    have hmap := EuclideanSpace.map_pi_gaussianReal_eq_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin n)) (NNReal.mk (σ ^ 2) (sq_nonneg σ))
    have h0 : (Measure.pi fun i : Fin n ↦
          gaussianReal ((0 : EuclideanSpace ℝ (Fin n)) i) (NNReal.mk (σ ^ 2) (sq_nonneg σ))) =
        Measure.pi fun _ : Fin n ↦ gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ)) := rfl
    rw [h0] at hmap
    exact (HasLaw.mk (WithLp.measurable_toLp 2 (Fin n → ℝ)).aemeasurable hmap).comp hpi
  have hchi := hvec.norm_sq_starProjection_sub_div_multivariateGaussian_smul_one hσ Wᗮ
  have hfin_orth : (Module.finrank ℝ Wᗮ : ℝ) = (n : ℝ) - 2 := by
    have horth := (slrRSS_eq_norm_sq_starProjection x (fun _ ↦ 0) hx).2.1
    change Module.finrank ℝ Wᗮ = n - 2 at horth
    rw [horth, Nat.cast_sub hn2, Nat.cast_ofNat]
  rw [hfin_orth] at hchi
  refine hchi.congr (Eventually.of_forall fun ω ↦ ?_)
  have hproj := (slrRSS_eq_norm_sq_starProjection x (ε ω) hx).2.2
  change slrRSS x (ε ω) = ‖Wᗮ.starProjection (WithLp.toLp 2 (ε ω))‖ ^ 2 at hproj
  dsimp only
  rw [sub_zero, ← hproj, show Y ω = fun i ↦ β₀ + β₁ * x i + ε ω i from rfl,
    slrRSS_linear x hx]

/-- **Chi-Squared Distribution of Gaussian Simple OLS Variance Estimator**
(Wasserman, Theorem 13.4 / §13.3):
for `3 ≤ n`, `Y ω i = β₀ + β₁ x i + ε ω i` with `0 < slrSxx x`, and independent
`ε ω i ~ N(0, σ²)` (`σ ≠ 0`), `slrRSS x Y / σ² ~ χ²_{n - 2}` and
`((n - 2) * slrSigmaSqHat x Y) / σ² ~ χ²_{n - 2}`. -/
theorem slr_sigmaSqHat_hasLaw_chiSquared {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (hn3 : 3 ≤ n) (x : Fin n → ℝ) (hx : 0 < slrSxx x)
    (β₀ β₁ σ : ℝ) (hσ : σ ≠ 0) {ε : Ω → Fin n → ℝ}
    (hindep : iIndepFun (fun i ω ↦ ε ω i) μ)
    (hε : ∀ i, HasLaw (fun ω ↦ ε ω i) (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))) μ) :
    let Y : Ω → Fin n → ℝ := fun ω i ↦ β₀ + β₁ * x i + ε ω i
    HasLaw (fun ω ↦ slrRSS x (Y ω) / σ ^ 2)
        (TauCeti.Probability.chiSquaredMeasure ((n : ℝ) - 2)) μ ∧
      HasLaw (fun ω ↦ ((n : ℝ) - 2) * slrSigmaSqHat x (Y ω) / σ ^ 2)
        (TauCeti.Probability.chiSquaredMeasure ((n : ℝ) - 2)) μ := by
  intro Y
  have hrss_law := slrRSS_div_sigmaSq_hasLaw_chiSquared x hx β₀ β₁ σ hσ hindep hε
  refine ⟨hrss_law, ?_⟩
  have hn2_ne : (n : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    linarith
  refine hrss_law.congr (Eventually.of_forall fun ω ↦ ?_)
  simp only [slrSigmaSqHat]
  rw [mul_div_cancel₀ _ hn2_ne]

/-- **Mean and Variance of `σ̂² = RSS / (n - 2)` Under Gaussian Errors**
(Wasserman, Theorem 13.4 & 13.9):
for `n ≥ 3`, `0 < slrSxx x`, and independent `ε ω i ~ N(0, σ²)`,
`𝔼[slrSigmaSqHat x Y] = σ²` and `Var[slrSigmaSqHat x Y] = 2 σ⁴ / (n - 2)`. -/
theorem slr_sigmaSqHat_mean_and_var_gaussian {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (hn3 : 3 ≤ n) (x : Fin n → ℝ) (hx : 0 < slrSxx x)
    (β₀ β₁ σ : ℝ) {ε : Ω → Fin n → ℝ}
    (hindep : iIndepFun (fun i ω ↦ ε ω i) μ)
    (hε : ∀ i, HasLaw (fun ω ↦ ε ω i) (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))) μ) :
    let Y : Ω → Fin n → ℝ := fun ω i ↦ β₀ + β₁ * x i + ε ω i
    μ[fun ω ↦ slrSigmaSqHat x (Y ω)] = σ ^ 2 ∧
      Var[fun ω ↦ slrSigmaSqHat x (Y ω); μ] = 2 * σ ^ 4 / ((n : ℝ) - 2) := by
  intro Y
  have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    linarith
  by_cases hσ : σ = 0
  · subst hσ
    have hε0 : ∀ i, (fun ω ↦ ε ω i) =ᵐ[μ] 0 := fun i ↦ by
      have h0 : NNReal.mk ((0 : ℝ) ^ 2) (sq_nonneg 0) = 0 := by
        ext
        norm_num
      have hlaw : HasLaw (fun ω ↦ ε ω i) (gaussianReal 0 0) μ := by
        simpa only [h0] using hε i
      rw [gaussianReal_zero_var] at hlaw
      exact hlaw.ae_eq_of_dirac
    have hae0 : (fun ω ↦ slrSigmaSqHat x (Y ω)) =ᵐ[μ] 0 := by
      have h_all : ∀ᵐ ω ∂μ, ∀ i : Fin n, ε ω i = 0 := ae_all_iff.2 hε0
      filter_upwards [h_all] with ω hω
      have hε_fun : ε ω = 0 := funext hω
      rw [show Y ω = fun i ↦ β₀ + β₁ * x i + ε ω i from rfl, slrSigmaSqHat,
        slrRSS_linear x hx, hε_fun]
      simp [slrRSS, slrObjective, slrBeta0, slrBeta1, slrSxy, sampleMeanVec]
    rw [integral_congr_ae hae0, variance_congr hae0]
    simp
  · have hchi := (slr_sigmaSqHat_hasLaw_chiSquared hn3 x hx β₀ β₁ σ hσ hindep hε).1
    have hmean := hchi.integral_chiSquaredMeasure hn2_pos.le
    have hvar := hchi.variance_chiSquaredMeasure hn2_pos.le
    have hfun : (fun ω ↦ slrSigmaSqHat x (Y ω)) =
        fun ω ↦ (σ ^ 2 / ((n : ℝ) - 2)) * (slrRSS x (Y ω) / σ ^ 2) := by
      ext ω
      simp only [slrSigmaSqHat]
      field_simp [hσ, hn2_pos.ne']
    rw [hfun, integral_const_mul, hmean, variance_const_mul, hvar]
    refine ⟨?_, ?_⟩
    · field_simp [hn2_pos.ne']
    · field_simp [hn2_pos.ne']

/-- **Consistency of `σ̂²` Under Gaussian Errors** (Wasserman, Theorem 13.9):
under independent `N(0, σ²)` errors with `n k → ∞` and `0 < slrSxx (x k)` eventually,
`slrSigmaSqHat (x k) (Y k) →^P σ²`. -/
theorem slr_sigmaSqHat_weakly_consistent_of_gaussian {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (n : ℕ → ℕ) (x : ∀ k, Fin (n k) → ℝ)
    (β₀ β₁ σ : ℝ) (ε : ∀ k, Ω → Fin (n k) → ℝ)
    (hn : Tendsto n atTop atTop)
    (hx_pos : ∀ᶠ k in atTop, 0 < slrSxx (x k))
    (hindep : ∀ k, iIndepFun (fun i ω ↦ ε k ω i) μ)
    (hε : ∀ k i, HasLaw (fun ω ↦ ε k ω i) (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))) μ) :
    let Y : ∀ k, Ω → Fin (n k) → ℝ := fun k ω i ↦ β₀ + β₁ * x k i + ε k ω i
    Ch06.IsWeaklyConsistent μ (fun k ω ↦ slrSigmaSqHat (x k) (Y k ω)) (σ ^ 2) := by
  intro Y
  have hn3 : ∀ᶠ k in atTop, 3 ≤ n k := hn.eventually_ge_atTop 3
  have hmem_all : ∀ k, MemLp (fun ω ↦ slrSigmaSqHat (x k) (Y k ω)) 2 μ := by
    intro k
    have hε_L2 : ∀ i, MemLp (fun ω ↦ ε k ω i) 2 μ := fun i ↦
      (hε k i).memLp (memLp_id_gaussianReal 2)
    have hY_L2 : ∀ i, MemLp (fun ω ↦ Y k ω i) 2 μ := fun i ↦ (memLp_const _).add (hε_L2 i)
    have hY_L4 : ∀ i, MemLp (fun ω ↦ Y k ω i) 4 μ := fun i ↦
      (memLp_const _).add ((hε k i).memLp (memLp_id_gaussianReal 4))
    have hmY : MemLp (fun ω ↦ sampleMeanVec (Y k ω)) 4 μ := by
      simp only [sampleMeanVec]
      exact (memLp_finset_sum' fun i _ ↦ hY_L4 i).const_mul _
    have hsxy : MemLp (fun ω ↦ slrSxy (x k) (Y k ω)) 4 μ := by
      simp only [slrSxy]
      exact memLp_finset_sum' fun i _ ↦ ((hY_L4 i).sub hmY).const_mul _
    have hb1 : MemLp (fun ω ↦ slrBeta1 (x k) (Y k ω)) 4 μ := by
      simpa only [slrBeta1, div_eq_mul_inv] using hsxy.mul_const (slrSxx (x k))⁻¹
    have hb0 : MemLp (fun ω ↦ slrBeta0 (x k) (Y k ω)) 4 μ :=
      hmY.sub (hb1.mul_const _)
    have hrss : MemLp (fun ω ↦ slrRSS (x k) (Y k ω)) 2 μ := by
      simp only [slrRSS, slrObjective]
      refine memLp_finset_sum' fun i _ ↦ ?_
      have hres : MemLp (fun ω ↦ Y k ω i - (slrBeta0 (x k) (Y k ω) +
          slrBeta1 (x k) (Y k ω) * x k i)) 4 μ :=
        (hY_L4 i).sub (hb0.add (hb1.mul_const _))
      have : ENNReal.HolderTriple 4 4 2 := ⟨by
        rw [show (4 : ENNReal) = 2 * 2 from by norm_num,
          ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl (by simp)),
          ← two_mul, ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero (by simp), one_mul]⟩
      simpa only [pow_two] using hres.fun_mul hres
    simpa only [slrSigmaSqHat, div_eq_mul_inv] using hrss.mul_const ((n k : ℝ) - 2)⁻¹
  have hvar_lim : Tendsto (fun k ↦ 2 * σ ^ 4 / ((n k : ℝ) - 2)) atTop (𝓝 0) := by
    have hn_sub : Tendsto (fun k ↦ (n k : ℝ) - 2) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp hn).atTop_add tendsto_const_nhds
    exact tendsto_const_nhds.div_atTop hn_sub
  refine Ch06.isWeaklyConsistent_of_mse_tendsto_zero hmem_all ?_
  refine hvar_lim.congr' ?_
  filter_upwards [hn3, hx_pos] with k hk3 hkx
  have hmv := slr_sigmaSqHat_mean_and_var_gaussian hk3 (x k) hkx β₀ β₁ σ (hindep k) (hε k)
  rw [Ch06.mse_eq_bias_sq_add_variance (hmem_all k), Ch06.bias, hmv.1, hmv.2]
  ring

private lemma avg_sq_tendstoInMeasure_of_iid {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (n : ℕ → ℕ) (ε : ∀ k, Ω → Fin (n k) → ℝ)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {σ : ℝ}
    (hn : Tendsto n atTop atTop)
    (hindep : ∀ k, iIndepFun (fun i ω ↦ ε k ω i) μ)
    (hε : ∀ k i, HasLaw (fun ω ↦ ε k ω i) ν μ)
    (hν_L2 : MemLp (id : ℝ → ℝ) 2 ν)
    (hν_zero : ∫ z : ℝ, z ∂ν = 0)
    (hν_var : Var[id; ν] = σ ^ 2) :
    TendstoInMeasure μ (fun k ω ↦ (n k : ℝ)⁻¹ * ∑ i : Fin (n k), (ε k ω i) ^ 2) atTop
      (fun _ ↦ σ ^ 2) := by
  let W : ℕ → Ω → ℝ := fun k ω ↦ (n k : ℝ)⁻¹ * ∑ i : Fin (n k), (ε k ω i) ^ 2
  rw [tendstoInMeasure_iff_measureReal_dist]
  intro δ hδ
  rw [Metric.tendsto_nhds]
  intro η hη
  simp only [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hE_sq : ∫ z : ℝ, z ^ 2 ∂ν = σ ^ 2 := by
    rw [← hν_var]
    exact (variance_of_integral_eq_zero measurable_id.aemeasurable hν_zero).symm
  have htail_lim := hν_L2.tendsto_integral_indicator_norm_sq
  have hbound_pos : 0 < min (δ / 3) (δ * η / 6) := lt_min (by positivity) (by positivity)
  obtain ⟨R, hR⟩ := (htail_lim.eventually (Iio_mem_nhds hbound_pos)).exists
  let u : ℝ → ℝ := fun z ↦ if |z| ≤ (R : ℝ) then z ^ 2 else 0
  let v : ℝ → ℝ := fun z ↦ if (R : ℝ) < |z| then z ^ 2 else 0
  have hu_meas : Measurable u :=
    Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
      (measurable_id.pow_const 2) measurable_const
  have hv_meas : Measurable v :=
    Measurable.ite (measurableSet_lt measurable_const continuous_abs.measurable)
      (measurable_id.pow_const 2) measurable_const
  have hv_ind : v = {z : ℝ | (R : ℝ) < |z|}.indicator (fun z ↦ z ^ 2) := by
    ext z
    simp [v, Set.indicator_apply]
  have hu_bd : ∀ z, ‖u z‖ ≤ (R : ℝ) ^ 2 := fun z ↦ by
    dsimp only [u]
    split_ifs with h
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg z), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg z) h 2
    · simp
  have hu_int : Integrable u ν :=
    Integrable.of_bound hu_meas.aestronglyMeasurable ((R : ℝ) ^ 2) (ae_of_all _ hu_bd)
  have hu_L2 : MemLp u 2 ν :=
    MemLp.of_bound hu_meas.aestronglyMeasurable ((R : ℝ) ^ 2) (ae_of_all _ hu_bd)
  have hv_int : Integrable v ν := by
    rw [hv_ind]
    exact hν_L2.integrable_sq.indicator₀
      (measurableSet_lt measurable_const continuous_abs.measurable).nullMeasurableSet
  let m_u : ℝ := ∫ z : ℝ, u z ∂ν
  let m_v : ℝ := ∫ z : ℝ, v z ∂ν
  have hm_sum : m_u + m_v = σ ^ 2 := by
    dsimp only [m_u, m_v]
    rw [← integral_add hu_int hv_int, ← hE_sq]
    congr 1
    ext z
    dsimp only [u, v]
    split_ifs with h1 h2
    · linarith
    · ring
    · ring
    · linarith [not_le.mp h1]
  have hm_v_lt : m_v < min (δ / 3) (δ * η / 6) := by
    dsimp only [m_v]
    rw [hv_ind]
    simpa [Real.norm_eq_abs, sq_abs] using hR
  have hm_v_nn : 0 ≤ m_v := integral_nonneg fun z ↦ by
    dsimp only [v]; split_ifs <;> positivity
  have hm_u_diff : |m_u - σ ^ 2| < δ / 3 := by
    have heq : m_u - σ ^ 2 = -m_v := by linarith
    rw [heq, abs_neg, abs_of_nonneg hm_v_nn]
    exact hm_v_lt.trans_le (min_le_left _ _)
  have hn_pos_ev : ∀ᶠ k in atTop, 0 < n k := hn.eventually_gt_atTop 0
  have hn_inv_lim : Tendsto (fun k ↦ (n k : ℝ)⁻¹ * (R : ℝ) ^ 4 / (δ / 3) ^ 2) atTop (𝓝 0) := by
    have hn_inv : Tendsto (fun k ↦ (n k : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hn)
    simpa only [zero_mul, zero_div] using (hn_inv.mul_const ((R : ℝ) ^ 4)).div_const ((δ / 3) ^ 2)
  filter_upwards [hn_pos_ev, hn_inv_lim (Iio_mem_nhds (half_pos hη))] with k hnk hcheb_lt
  have hnk_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr hnk
  let U : Fin (n k) → Ω → ℝ := fun i ω ↦ u (ε k ω i)
  let V : Fin (n k) → Ω → ℝ := fun i ω ↦ v (ε k ω i)
  let U_bar : Ω → ℝ := fun ω ↦ (n k : ℝ)⁻¹ * ∑ i : Fin (n k), U i ω
  let V_bar : Ω → ℝ := fun ω ↦ (n k : ℝ)⁻¹ * ∑ i : Fin (n k), V i ω
  have hU_law : ∀ i, HasLaw (U i) (ν.map u) μ := fun i ↦
    (HasLaw.mk hu_meas.aemeasurable rfl).comp (hε k i)
  have hU_L2 : ∀ i, MemLp (U i) 2 μ := fun i ↦
    MemLp.of_bound ((hU_law i).aemeasurable).aestronglyMeasurable ((R : ℝ) ^ 2)
      (ae_of_all _ fun ω ↦ hu_bd (ε k ω i))
  have hU_indep : iIndepFun U μ := (hindep k).comp (fun _ ↦ u) (fun _ ↦ hu_meas)
  have hU_mean : ∀ i, μ[U i] = m_u := fun i ↦ by
    change μ[u ∘ fun ω ↦ ε k ω i] = ∫ z, u z ∂ν
    exact (hε k i).integral_comp hu_meas.aestronglyMeasurable
  have hU_var : ∀ i, Var[U i; μ] ≤ (R : ℝ) ^ 4 := fun i ↦ by
    calc Var[U i; μ] ≤ μ[(U i) ^ 2] := variance_le_expectation_sq (hU_L2 i).aestronglyMeasurable
      _ ≤ μ[fun _ ↦ (R : ℝ) ^ 4] := by
          refine integral_mono ((hU_L2 i).integrable_sq) (integrable_const _) fun ω ↦ ?_
          have h := hu_bd (ε k ω i)
          rw [Real.norm_eq_abs] at h
          have hsq : |u (ε k ω i)| ^ 2 ≤ ((R : ℝ) ^ 2) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) h 2
          simpa [U, sq_abs] using hsq.trans_eq (by ring)
      _ = (R : ℝ) ^ 4 := by simp
  have hU_bar_L2 : MemLp U_bar 2 μ :=
    (memLp_finset_sum' fun i _ ↦ hU_L2 i).const_mul _
  have hU_bar_mean : μ[U_bar] = m_u := by
    simp only [U_bar]
    rw [integral_const_mul, integral_finset_sum' fun i _ ↦ (hU_L2 i).integrable one_le_two]
    simp_rw [hU_mean, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp [hnk_pos.ne']
  have hU_bar_var : Var[U_bar; μ] ≤ (n k : ℝ)⁻¹ * (R : ℝ) ^ 4 := by
    have hsum_eq : (fun ω ↦ ∑ i : Fin (n k), U i ω) = ∑ i : Fin (n k), U i := by
      ext ω; rw [Finset.sum_apply]
    simp only [U_bar]
    rw [variance_const_mul, hsum_eq,
      IndepFun.variance_sum (fun i _ ↦ hU_L2 i) (fun i _ j _ hij ↦ hU_indep.indepFun hij)]
    have hsum_le : ∑ i : Fin (n k), Var[U i; μ] ≤ (n k : ℝ) * (R : ℝ) ^ 4 := by
      calc ∑ i : Fin (n k), Var[U i; μ]
          ≤ ∑ _ : Fin (n k), (R : ℝ) ^ 4 := Finset.sum_le_sum fun i _ ↦ hU_var i
        _ = (n k : ℝ) * (R : ℝ) ^ 4 := by simp
    calc ((n k : ℝ)⁻¹) ^ 2 * ∑ i : Fin (n k), Var[U i; μ]
        ≤ ((n k : ℝ)⁻¹) ^ 2 * ((n k : ℝ) * (R : ℝ) ^ 4) :=
          mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)
      _ = (n k : ℝ)⁻¹ * (R : ℝ) ^ 4 := by field_simp [hnk_pos.ne']
  have hprob_U : μ.real {ω | δ / 3 ≤ |U_bar ω - m_u|} < η / 2 := by
    have hcheb := meas_ge_le_variance_div_sq hU_bar_L2 (by positivity : 0 < δ / 3)
    rw [hU_bar_mean] at hcheb
    have hreal : μ.real {ω | δ / 3 ≤ |U_bar ω - m_u|} ≤ Var[U_bar; μ] / (δ / 3) ^ 2 := by
      rw [measureReal_def]
      exact ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _)) hcheb
    have hle : Var[U_bar; μ] / (δ / 3) ^ 2 ≤ (n k : ℝ)⁻¹ * (R : ℝ) ^ 4 / (δ / 3) ^ 2 :=
      div_le_div_of_nonneg_right hU_bar_var (by positivity)
    exact (hreal.trans hle).trans_lt hcheb_lt
  have hV_int : ∀ i, Integrable (V i) μ := fun i ↦
    (hε k i).integrable_comp hv_int
  have hV_bar_int : Integrable V_bar μ :=
    (integrable_finset_sum' fun i _ ↦ hV_int i).const_mul _
  have hV_bar_mean : μ[V_bar] = m_v := by
    simp only [V_bar]
    rw [integral_const_mul, integral_finset_sum' fun i _ ↦ hV_int i]
    have hVi : ∀ i, μ[V i] = m_v := fun i ↦
      (hε k i).integral_comp hv_meas.aestronglyMeasurable
    simp_rw [hVi, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp [hnk_pos.ne']
  have hV_bar_nn : ∀ ω, 0 ≤ V_bar ω := fun ω ↦ by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ?_)
    dsimp only [V, v]
    split_ifs <;> positivity
  have hprob_V : μ.real {ω | δ / 3 ≤ V_bar ω} < η / 2 := by
    have hmark := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hV_bar_nn)
      hV_bar_int (δ / 3)
    rw [hV_bar_mean] at hmark
    have hreal : μ.real {ω | δ / 3 ≤ V_bar ω} ≤ m_v / (δ / 3) :=
      (le_div_iff₀' (by positivity : 0 < δ / 3)).2 hmark
    have hmv_lt : m_v / (δ / 3) < η / 2 := by
      have hm1 : m_v < δ * η / 6 := hm_v_lt.trans_le (min_le_right _ _)
      rw [div_lt_iff₀ (by positivity : 0 < δ / 3)]
      linarith
    exact hreal.trans_lt hmv_lt
  have hsub : {ω | δ ≤ |W k ω - σ ^ 2|} ⊆
      {ω | δ / 3 ≤ |U_bar ω - m_u|} ∪ {ω | δ / 3 ≤ V_bar ω} := by
    intro ω hω
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
    by_contra hnot
    push Not at hnot
    have hW_eq : W k ω - σ ^ 2 = (U_bar ω - m_u) + V_bar ω + (m_u - σ ^ 2) := by
      have hUV : W k ω = U_bar ω + V_bar ω := by
        simp only [W, U_bar, V_bar, ← mul_add, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [U, V, u, v]
        split_ifs with h1 h2
        · linarith
        · ring
        · ring
        · linarith [not_le.mp h1]
      linarith
    have hlt_abs : |W k ω - σ ^ 2| < δ := by
      calc |W k ω - σ ^ 2|
          ≤ |(U_bar ω - m_u) + V_bar ω| + |m_u - σ ^ 2| := by
            rw [hW_eq]; exact abs_add_le _ _
        _ ≤ |U_bar ω - m_u| + |V_bar ω| + |m_u - σ ^ 2| := by
            gcongr; exact abs_add_le _ _
        _ = |U_bar ω - m_u| + V_bar ω + |m_u - σ ^ 2| := by
            rw [abs_of_nonneg (hV_bar_nn ω)]
        _ < δ / 3 + δ / 3 + δ / 3 := by linarith [hnot.1, hnot.2, hm_u_diff]
        _ = δ := by ring
    linarith
  calc μ.real {ω | δ ≤ |W k ω - σ ^ 2|}
      ≤ μ.real ({ω | δ / 3 ≤ |U_bar ω - m_u|} ∪ {ω | δ / 3 ≤ V_bar ω}) :=
        measureReal_mono hsub
    _ ≤ μ.real {ω | δ / 3 ≤ |U_bar ω - m_u|} + μ.real {ω | δ / 3 ≤ V_bar ω} :=
        measureReal_union_le _ _
    _ < η / 2 + η / 2 := add_lt_add hprob_U hprob_V
    _ = η := add_halves η

private lemma integral_sampleMeanVec_sq_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n) (σ : ℝ) {ε : Ω → Fin n → ℝ}
    (hmem : ∀ i, MemLp (fun ω ↦ ε ω i) 2 μ)
    (hzero : ∀ i, μ[fun ω ↦ ε ω i] = 0)
    (hcov : ∀ i j, cov[fun ω ↦ ε ω i, fun ω ↦ ε ω j; μ] = if i = j then σ ^ 2 else 0) :
    μ[fun ω ↦ (sampleMeanVec (ε ω)) ^ 2] = σ ^ 2 / n := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hcov_e : ∀ i j : Fin n, μ[fun ω ↦ ε ω i * ε ω j] = if i = j then σ ^ 2 else 0 := by
    intro i j
    have hc := hcov i j
    rw [Ch03.covariance_eq_sub (hmem i) (hmem j), hzero i, hzero j, mul_zero, sub_zero] at hc
    exact hc
  have hint_sq : ∀ i j : Fin n, Integrable (fun ω ↦ ε ω i * ε ω j) μ := fun i j ↦
    integrable_mul' (hmem i) (hmem j)
  have hpt : (fun ω ↦ (sampleMeanVec (ε ω)) ^ 2) =
      fun ω ↦ (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n, ε ω i * ε ω j := by
    ext ω
    simp only [sampleMeanVec, mul_pow]
    rw [sq (∑ i : Fin n, ε ω i), Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  rw [hpt, integral_const_mul, integral_finset_sum' fun i _ ↦
    integrable_finset_sum' fun j _ ↦ hint_sq i j]
  have hsum : (∑ i : Fin n, ∫ ω, ∑ j : Fin n, ε ω i * ε ω j ∂μ) = (n : ℝ) * σ ^ 2 := by
    have hinner : ∀ i : Fin n, (∫ ω, ∑ j : Fin n, ε ω i * ε ω j ∂μ) = σ ^ 2 := by
      intro i
      rw [integral_finset_sum' fun j _ ↦ hint_sq i j]
      simp_rw [hcov_e i]
      simp
    simp_rw [hinner, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  rw [hsum]
  field_simp [hn_ne]

private lemma integral_slrSxy_sq_div_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (x : Fin n → ℝ) (hx : 0 < slrSxx x)
    (σ : ℝ) {ε : Ω → Fin n → ℝ}
    (hmem : ∀ i, MemLp (fun ω ↦ ε ω i) 2 μ)
    (hzero : ∀ i, μ[fun ω ↦ ε ω i] = 0)
    (hcov : ∀ i j, cov[fun ω ↦ ε ω i, fun ω ↦ ε ω j; μ] = if i = j then σ ^ 2 else 0) :
    μ[fun ω ↦ (slrSxy x (ε ω)) ^ 2 / slrSxx x] = σ ^ 2 := by
  have hn := pos_of_slrSxx_pos hx
  have hcov_e : ∀ i j : Fin n, μ[fun ω ↦ ε ω i * ε ω j] = if i = j then σ ^ 2 else 0 := by
    intro i j
    have hc := hcov i j
    rw [Ch03.covariance_eq_sub (hmem i) (hmem j), hzero i, hzero j, mul_zero, sub_zero] at hc
    exact hc
  have hint_sq : ∀ i j : Fin n, Integrable (fun ω ↦ ε ω i * ε ω j) μ := fun i j ↦
    integrable_mul' (hmem i) (hmem j)
  have hpt : (fun ω ↦ (slrSxy x (ε ω)) ^ 2) =
      fun ω ↦ ∑ i : Fin n, ∑ j : Fin n,
        ((x i - sampleMeanVec x) * (x j - sampleMeanVec x)) * (ε ω i * ε ω j) := by
    ext ω
    simp only [slrSxy_eq_sum_dev_mul hn, sq]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [integral_div, hpt, integral_finset_sum' fun i _ ↦
    integrable_finset_sum' fun j _ ↦ (hint_sq i j).const_mul _]
  have hsum : (∑ i : Fin n, ∫ ω, ∑ j : Fin n,
      ((x i - sampleMeanVec x) * (x j - sampleMeanVec x)) * (ε ω i * ε ω j) ∂μ) =
      slrSxx x * σ ^ 2 := by
    have hinner : ∀ i : Fin n, (∫ ω, ∑ j : Fin n,
        ((x i - sampleMeanVec x) * (x j - sampleMeanVec x)) * (ε ω i * ε ω j) ∂μ) =
        (x i - sampleMeanVec x) ^ 2 * σ ^ 2 := by
      intro i
      rw [integral_finset_sum' fun j _ ↦ (hint_sq i j).const_mul _]
      simp_rw [integral_const_mul, hcov_e i]
      simp [pow_two]
    simp_rw [hinner, ← Finset.sum_mul, slrSxx]
  rw [hsum, mul_div_cancel_left₀ _ hx.ne']

/-- **General Non-Gaussian Consistency of `σ̂² = RSS / (n - 2)`** (Wasserman, Theorem 13.9):
under `Y k ω i = β₀ + β₁ x k i + ε k ω i` with rowwise i.i.d. centered `L²` errors of variance
`σ²`, `n k → ∞`, and `0 < slrSxx (x k)` eventually, `slrSigmaSqHat (x k) (Y k) →^P σ²`. -/
theorem slr_sigmaSqHat_weakly_consistent {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (n : ℕ → ℕ) (x : ∀ k, Fin (n k) → ℝ)
    (β₀ β₁ σ : ℝ) (ε : ∀ k, Ω → Fin (n k) → ℝ) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hn : Tendsto n atTop atTop)
    (hx_pos : ∀ᶠ k in atTop, 0 < slrSxx (x k))
    (hindep : ∀ k, iIndepFun (fun i ω ↦ ε k ω i) μ)
    (hε : ∀ k i, HasLaw (fun ω ↦ ε k ω i) ν μ)
    (hν_L2 : MemLp (id : ℝ → ℝ) 2 ν)
    (hν_zero : ∫ z : ℝ, z ∂ν = 0)
    (hν_var : Var[id; ν] = σ ^ 2) :
    let Y : ∀ k, Ω → Fin (n k) → ℝ := fun k ω i ↦ β₀ + β₁ * x k i + ε k ω i
    Ch06.IsWeaklyConsistent μ (fun k ω ↦ slrSigmaSqHat (x k) (Y k ω)) (σ ^ 2) := by
  intro Y
  have hmem : ∀ k i, MemLp (fun ω ↦ ε k ω i) 2 μ := fun k i ↦ (hε k i).memLp hν_L2
  have hzero : ∀ k i, μ[fun ω ↦ ε k ω i] = 0 := fun k i ↦ by
    rw [(hε k i).integral_eq, hν_zero]
  have hcov : ∀ k i j,
      cov[fun ω ↦ ε k ω i, fun ω ↦ ε k ω j; μ] = if i = j then σ ^ 2 else 0 := by
    intro k i j
    split_ifs with hij
    · subst hij
      rw [covariance_self (hmem k i).aemeasurable, (hε k i).variance_eq, hν_var]
    · exact ((hindep k).indepFun hij).covariance_eq_zero (hmem k i) (hmem k j)
  let W : ℕ → Ω → ℝ := fun k ω ↦ (n k : ℝ)⁻¹ * ∑ i : Fin (n k), (ε k ω i) ^ 2
  let M_sq : ℕ → Ω → ℝ := fun k ω ↦ (sampleMeanVec (ε k ω)) ^ 2
  let R_sq : ℕ → Ω → ℝ := fun k ω ↦ (n k : ℝ)⁻¹ * ((slrSxy (x k) (ε k ω)) ^ 2 / slrSxx (x k))
  have hW_meas : ∀ k, AEStronglyMeasurable (W k) μ := fun k ↦
    ((Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
      ((hmem k i).aestronglyMeasurable.pow 2)).const_mul _ )
  have hM_meas : ∀ k, AEStronglyMeasurable (M_sq k) μ := fun k ↦
    ((Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
      (hmem k i).aestronglyMeasurable).const_mul _).pow 2
  have hR_meas : ∀ k, AEStronglyMeasurable (R_sq k) μ := fun k ↦ by
    have hsxy : AEStronglyMeasurable (fun ω ↦ slrSxy (x k) (ε k ω)) μ := by
      simp only [slrSxy]
      have hm : AEStronglyMeasurable (fun ω ↦ sampleMeanVec (ε k ω)) μ :=
        (Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
          (hmem k i).aestronglyMeasurable).const_mul _
      exact Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
        ((hmem k i).aestronglyMeasurable.sub hm).const_mul _
    exact (((hsxy.aemeasurable.pow_const 2).div_const _).const_mul _).aestronglyMeasurable
  have hW_prob : TendstoInMeasure μ W atTop (fun _ ↦ σ ^ 2) :=
    avg_sq_tendstoInMeasure_of_iid n ε hn hindep hε hν_L2 hν_zero hν_var
  have hn_pos_ev : ∀ᶠ k in atTop, 0 < n k := hn.eventually_gt_atTop 0
  have hn_inv : Tendsto (fun k ↦ (n k : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hn)
  have hM_prob : TendstoInMeasure μ M_sq atTop (fun _ ↦ (0 : ℝ)) := by
    refine Ch05.tendstoInMeasure_of_tendsto_l1 (fun k ↦ ?_) ?_
    · have hm : MemLp (fun ω ↦ sampleMeanVec (ε k ω)) 2 μ := by
        simp only [sampleMeanVec]
        exact (memLp_finset_sum' fun i _ ↦ hmem k i).const_mul _
      have hint_eq : (fun ω ↦ |M_sq k ω - 0|) = fun ω ↦ (sampleMeanVec (ε k ω)) ^ 2 := by
        ext ω
        simp only [M_sq, sub_zero]
        rw [abs_of_nonneg (sq_nonneg _)]
      rw [hint_eq]
      exact hm.integrable_sq
    · have hlim : Tendsto (fun k ↦ σ ^ 2 / (n k : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn)
      refine hlim.congr' ?_
      filter_upwards [hn_pos_ev] with k hnk
      have hint_eq : μ[fun ω ↦ |M_sq k ω - 0|] = σ ^ 2 / (n k : ℝ) := by
        have hfun : (fun ω ↦ |M_sq k ω - 0|) = fun ω ↦ (sampleMeanVec (ε k ω)) ^ 2 := by
          ext ω
          simp only [M_sq, sub_zero]
          rw [abs_of_nonneg (sq_nonneg _)]
        rw [hfun]
        exact integral_sampleMeanVec_sq_eq hnk σ (hmem k) (hzero k) (hcov k)
      exact hint_eq.symm
  have hR_prob : TendstoInMeasure μ R_sq atTop (fun _ ↦ (0 : ℝ)) := by
    refine Ch05.tendstoInMeasure_of_tendsto_l1 (fun k ↦ ?_) ?_
    · have hm_sxy : MemLp (fun ω ↦ slrSxy (x k) (ε k ω)) 2 μ := by
        simp only [slrSxy]
        have hm : MemLp (fun ω ↦ sampleMeanVec (ε k ω)) 2 μ := by
          simp only [sampleMeanVec]
          exact (memLp_finset_sum' fun i _ ↦ hmem k i).const_mul _
        exact memLp_finset_sum' fun i _ ↦ ((hmem k i).sub hm).const_mul _
      have hint_sxy : Integrable (fun ω ↦ (slrSxy (x k) (ε k ω)) ^ 2 / slrSxx (x k)) μ :=
        hm_sxy.integrable_sq.div_const _
      have hnn : ∀ ω, 0 ≤ R_sq k ω := fun ω ↦
        mul_nonneg (by positivity) (div_nonneg (sq_nonneg _) (slrSxx_nonneg _))
      have hfun : (fun ω ↦ |R_sq k ω - 0|) =
          fun ω ↦ (n k : ℝ)⁻¹ * ((slrSxy (x k) (ε k ω)) ^ 2 / slrSxx (x k)) := by
        ext ω
        dsimp only [R_sq]
        rw [sub_zero, abs_of_nonneg (hnn ω)]
      rw [hfun]
      exact hint_sxy.const_mul (n k : ℝ)⁻¹
    · have hlim : Tendsto (fun k ↦ (n k : ℝ)⁻¹ * σ ^ 2) atTop (𝓝 0) := by
        simpa only [zero_mul] using hn_inv.mul_const (σ ^ 2)
      refine hlim.congr' ?_
      filter_upwards [hx_pos] with k hkx
      have heq := integral_slrSxy_sq_div_eq (x k) hkx σ (hmem k) (hzero k) (hcov k)
      have hnn : ∀ ω, 0 ≤ R_sq k ω := fun ω ↦
        mul_nonneg (by positivity) (div_nonneg (sq_nonneg _) (slrSxx_nonneg _))
      have hint_eq : μ[fun ω ↦ |R_sq k ω - 0|] = (n k : ℝ)⁻¹ * σ ^ 2 := by
        simp_rw [sub_zero, abs_of_nonneg (hnn _)]
        dsimp only [R_sq]
        rw [integral_const_mul, heq]
      exact hint_eq.symm
  let Q : ℕ → Ω → ℝ := fun k ω ↦ W k ω - M_sq k ω - R_sq k ω
  have hQ_meas : ∀ k, AEStronglyMeasurable (Q k) μ := fun k ↦
    ((hW_meas k).sub (hM_meas k)).sub (hR_meas k)
  have hQ_prob : TendstoInMeasure μ Q atTop (fun _ ↦ σ ^ 2) := by
    have h1 := Ch05.tendstoInProb_sub hW_meas hM_meas hW_prob hM_prob
    have h2 := Ch05.tendstoInProb_sub
      (fun k ↦ (hW_meas k).fun_sub (hM_meas k)) hR_meas h1 hR_prob
    rw [Ch05.TendstoInProb] at h2
    simpa only [Q, sub_zero] using h2
  let c : ℕ → ℝ := fun k ↦ (n k : ℝ) / ((n k : ℝ) - 2)
  have hc_lim : Tendsto c atTop (𝓝 1) := by
    have hinv : Tendsto (fun k ↦ (1 - 2 * (n k : ℝ)⁻¹)⁻¹) atTop (𝓝 ((1 - 2 * (0 : ℝ))⁻¹)) := by
      refine (Tendsto.sub tendsto_const_nhds (hn_inv.const_mul 2)).inv₀ (by norm_num)
    simp only [mul_zero, sub_zero, inv_one] at hinv
    refine hinv.congr' ?_
    filter_upwards [hn.eventually_ge_atTop 3] with k hk
    have hnk0 : (n k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [c]
    field_simp [hnk0]
  have hc_prob : TendstoInMeasure μ (fun k _ ↦ c k) atTop (fun _ ↦ (1 : ℝ)) := by
    rw [tendstoInMeasure_iff_measureReal_dist]
    intro δ hδ
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hc_lim (Metric.ball_mem_nhds 1 hδ)] with k hk
    have hnot : ¬(δ ≤ dist (c k) 1) := not_le.mpr (Metric.mem_ball.mp hk)
    simp [hnot]
  have hcQ_prob : TendstoInMeasure μ (fun k ω ↦ c k * Q k ω) atTop (fun _ ↦ σ ^ 2) := by
    have hm := Ch05.tendstoInProb_mul (fun _ ↦ aestronglyMeasurable_const) hQ_meas hc_prob hQ_prob
    rw [Ch05.TendstoInProb] at hm
    simpa only [one_mul] using hm
  have hsig_meas : ∀ k, AEStronglyMeasurable (fun ω ↦ slrSigmaSqHat (x k) (Y k ω)) μ := fun k ↦
    ((slr_aemeasurable_rss (x k) (slr_aemeasurable_y (x k) β₀ β₁
      (fun i ↦ (hε k i).aemeasurable))).div_const _).aestronglyMeasurable
  rw [Ch06.IsWeaklyConsistent, tendstoInMeasure_iff_measureReal_dist]
  intro δ hδ
  have hcQ_lim := (tendstoInMeasure_iff_measureReal_dist.mp hcQ_prob) δ hδ
  refine hcQ_lim.congr' ?_
  filter_upwards [hn.eventually_ge_atTop 3, hx_pos] with k hk3 hkx
  have hnk_ne : (n k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn2_ne : (n k : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ n k := by exact_mod_cast hk3
    linarith
  congr 1
  ext ω
  have hRSS_eq : slrSigmaSqHat (x k) (Y k ω) = c k * Q k ω := by
    have h_alg : ∑ i : Fin (n k), (ε k ω i - sampleMeanVec (ε k ω)) ^ 2 =
        (∑ i : Fin (n k), (ε k ω i) ^ 2) - (n k : ℝ) * (sampleMeanVec (ε k ω)) ^ 2 := by
      have hterm : ∀ i : Fin (n k), (ε k ω i - sampleMeanVec (ε k ω)) ^ 2 =
          (ε k ω i) ^ 2 - 2 * sampleMeanVec (ε k ω) * ε k ω i +
            (sampleMeanVec (ε k ω)) ^ 2 := fun i ↦ by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      have hsm : ∑ i : Fin (n k), ε k ω i = (n k : ℝ) * sampleMeanVec (ε k ω) := by
        simp [sampleMeanVec, ← mul_assoc, mul_inv_cancel₀ hnk_ne]
      rw [hsm]
      ring
    rw [slrSigmaSqHat, show Y k ω = fun i ↦ β₀ + β₁ * x k i + ε k ω i from rfl,
      slrRSS_linear (x k) hkx, slrRSS_eq_sub_sq (x k) (ε k ω) hkx, h_alg]
    dsimp only [c, Q, W, M_sq, R_sq]
    field_simp [hnk_ne, hn2_ne]
  simp [hRSS_eq]

/-- **Consistency of `√σ̂²` Under I.I.D. `L²` Errors** (Wasserman, Theorem 13.9):
under rowwise i.i.d. centered `L²` errors of variance `σ²` (`0 ≤ σ`), `n k → ∞`, and
`0 < slrSxx (x k)` eventually, `√(slrSigmaSqHat (x k) (Y k)) →^P σ`. -/
theorem slr_sqrt_sigmaSqHat_weakly_consistent {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (n : ℕ → ℕ) (x : ∀ k, Fin (n k) → ℝ)
    (β₀ β₁ σ : ℝ) (hσ : 0 ≤ σ) (ε : ∀ k, Ω → Fin (n k) → ℝ)
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hn : Tendsto n atTop atTop)
    (hx_pos : ∀ᶠ k in atTop, 0 < slrSxx (x k))
    (hindep : ∀ k, iIndepFun (fun i ω ↦ ε k ω i) μ)
    (hε : ∀ k i, HasLaw (fun ω ↦ ε k ω i) ν μ)
    (hν_L2 : MemLp (id : ℝ → ℝ) 2 ν)
    (hν_zero : ∫ z : ℝ, z ∂ν = 0)
    (hν_var : Var[id; ν] = σ ^ 2) :
    let Y : ∀ k, Ω → Fin (n k) → ℝ := fun k ω i ↦ β₀ + β₁ * x k i + ε k ω i
    Ch06.IsWeaklyConsistent μ (fun k ω ↦ √(slrSigmaSqHat (x k) (Y k ω))) σ := by
  intro Y
  have hsig_meas : ∀ k, AEStronglyMeasurable (fun ω ↦ slrSigmaSqHat (x k) (Y k ω)) μ := fun k ↦
    ((slr_aemeasurable_rss (x k) (slr_aemeasurable_y (x k) β₀ β₁
      (fun i ↦ (hε k i).aemeasurable))).div_const _).aestronglyMeasurable
  have hprob := slr_sigmaSqHat_weakly_consistent n x β₀ β₁ σ ε hn hx_pos hindep hε
    hν_L2 hν_zero hν_var
  have hcmp := Ch05.continuous_mapping_prob Real.continuous_sqrt hsig_meas hprob
  rw [Ch06.IsWeaklyConsistent]
  simpa only [Real.sqrt_sq hσ] using hcmp

private lemma isAsymptoticallyNormal_of_eventually_se_ratio {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {θ_hat se_hat : ℕ → Ω → ℝ} {se : ℕ → ℝ} {θ : ℝ}
    (hnorm : TendstoInDistribution (fun k ω ↦ (θ_hat k ω - θ) / se k) atTop (id : ℝ → ℝ)
      (fun _ ↦ μ) (gaussianReal 0 1))
    (hse_pos : ∀ᶠ k in atTop, 0 < se k)
    (hθ_meas : ∀ k, AEMeasurable (θ_hat k) μ)
    (hse_hat_meas : ∀ k, AEMeasurable (se_hat k) μ)
    (hratio : TendstoInMeasure μ (fun k ω ↦ se_hat k ω / se k) atTop (fun _ ↦ (1 : ℝ))) :
    Ch06.IsAsymptoticallyNormal μ θ_hat se_hat θ := by
  have hdiv := Ch05.slutsky_div hnorm hratio one_ne_zero (fun k ↦ (hse_hat_meas k).div_const (se k))
  have hid : (fun ω : ℝ ↦ id ω / 1) = id := by
    ext z
    simp
  rw [hid] at hdiv
  refine ⟨fun k ↦ ((hθ_meas k).sub_const θ).div (hse_hat_meas k), aemeasurable_id, ?_⟩
  refine hdiv.tendsto.congr' ?_
  filter_upwards [hse_pos] with k hk
  apply Subtype.ext
  refine congrArg (fun f ↦ μ.map f) ?_
  ext ω
  exact div_div_div_cancel_right₀ hk.ne' (θ_hat k ω - θ) (se_hat k ω)

private lemma normalCI_asymptotic_coverage_of_aemeasurable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {θ_hat se_hat : ℕ → Ω → ℝ} {θ α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hnorm : Ch06.IsAsymptoticallyNormal μ θ_hat se_hat θ)
    (hse_pos : Tendsto (fun k ↦ μ.real {ω | se_hat k ω ≤ 0}) atTop (𝓝 0)) :
    Tendsto (fun k ↦ μ.real {ω | θ ∈ Ch06.normalConfidenceInterval (θ_hat k ω) (se_hat k ω) α})
      atTop (𝓝 (1 - α)) := by
  let z := Ch06.normalQuantile (1 - α / 2)
  have hz_pos : 0 < z := Ch06.normalQuantile_pos (by linarith [hα.2]) (by linarith [hα.1])
  have hfront : gaussianReal 0 1 (frontier (Set.Ioo (-z) z)) = 0 := by
    have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    rw [frontier_Ioo (by linarith : -z < z), ← Set.singleton_union]
    exact measure_union_null (measure_singleton (-z)) (measure_singleton z)
  have hlim := Ch06.tendsto_measureReal_of_null_frontier_gaussianReal (X := fun _ ↦ Ω)
    (μ := fun _ ↦ μ) hnorm measurableSet_Ioo hfront
  rw [Ch06.measureReal_gaussianReal_Ioo_quantile hα] at hlim
  have hiff : ∀ (t s u : ℝ), 0 < s → (t ∈ Ch06.normalConfidenceInterval u s α ↔
      (u - t) / s ∈ Set.Ioo (-z) z) := by
    intro t s u hs
    simp only [Ch06.normalConfidenceInterval, Set.mem_Ioo, z]
    rw [lt_div_iff₀ hs, div_lt_iff₀ hs]
    constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  have hlo : ∀ k, μ.real {ω | (θ_hat k ω - θ) / se_hat k ω ∈ Set.Ioo (-z) z} -
        μ.real {ω | se_hat k ω ≤ 0} ≤
      μ.real {ω | θ ∈ Ch06.normalConfidenceInterval (θ_hat k ω) (se_hat k ω) α} := by
    intro k
    have hsub : {ω | (θ_hat k ω - θ) / se_hat k ω ∈ Set.Ioo (-z) z} ⊆
        {ω | θ ∈ Ch06.normalConfidenceInterval (θ_hat k ω) (se_hat k ω) α} ∪
          {ω | se_hat k ω ≤ 0} := by
      intro ω hω
      by_cases hpos : 0 < se_hat k ω
      · left
        exact (hiff θ (se_hat k ω) (θ_hat k ω) hpos).mpr hω
      · right
        exact not_lt.mp hpos
    have hmono := (measureReal_mono hsub (measure_ne_top μ _)).trans (measureReal_union_le _ _)
    linarith
  have hhi : ∀ k, μ.real {ω | θ ∈ Ch06.normalConfidenceInterval (θ_hat k ω) (se_hat k ω) α} ≤
      μ.real {ω | (θ_hat k ω - θ) / se_hat k ω ∈ Set.Ioo (-z) z} +
        μ.real {ω | se_hat k ω ≤ 0} := by
    intro k
    have hsub : {ω | θ ∈ Ch06.normalConfidenceInterval (θ_hat k ω) (se_hat k ω) α} ⊆
        {ω | (θ_hat k ω - θ) / se_hat k ω ∈ Set.Ioo (-z) z} ∪
          {ω | se_hat k ω ≤ 0} := by
      intro ω hω
      by_cases hpos : 0 < se_hat k ω
      · left
        exact (hiff θ (se_hat k ω) (θ_hat k ω) hpos).mp hω
      · right
        exact not_lt.mp hpos
    exact (measureReal_mono hsub (measure_ne_top μ _)).trans (measureReal_union_le _ _)
  have hlim_lo : Tendsto (fun k ↦ μ.real {ω | (θ_hat k ω - θ) / se_hat k ω ∈ Set.Ioo (-z) z} -
      μ.real {ω | se_hat k ω ≤ 0}) atTop (𝓝 (1 - α)) := by
    simpa only [sub_zero] using hlim.sub hse_pos
  have hlim_hi : Tendsto (fun k ↦ μ.real {ω | (θ_hat k ω - θ) / se_hat k ω ∈ Set.Ioo (-z) z} +
      μ.real {ω | se_hat k ω ≤ 0}) atTop (𝓝 (1 - α)) := by
    simpa only [add_zero] using hlim.add hse_pos
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlim_lo hlim_hi hlo hhi

private lemma tendsto_measureReal_le_zero_of_ratio_tendsto_one {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {se_hat : ℕ → Ω → ℝ} {se : ℕ → ℝ}
    (hse_pos : ∀ᶠ k in atTop, 0 < se k)
    (hratio : TendstoInMeasure μ (fun k ω ↦ se_hat k ω / se k) atTop (fun _ ↦ (1 : ℝ))) :
    Tendsto (fun k ↦ μ.real {ω | se_hat k ω ≤ 0}) atTop (𝓝 0) := by
  have hlim := (tendstoInMeasure_iff_measureReal_dist.mp hratio) 1 zero_lt_one
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hlim
  filter_upwards [hse_pos] with k hk
  refine measureReal_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq, Real.dist_eq] at hω ⊢
  have hdiv : se_hat k ω / se k ≤ 0 := div_nonpos_of_nonpos_of_nonneg hω hk.le
  linarith [le_abs_self (1 - se_hat k ω / se k), abs_sub_comm (se_hat k ω / se k) 1]

/-- **Studentized Asymptotic Normality of Simple OLS Slope (General Consistent `σ̂`)**
(Wasserman, Theorem 13.9):
`(β̂₁ - β₁) / sê(β̂₁) →ᵈ N(0, 1)` for any consistent `σ̂_k →^P σ > 0`. -/
theorem slr_beta1_studentized_asymptotically_normal_of_consistent
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (n : ℕ → ℕ) (x : ∀ k, Fin (n k) → ℝ) (β₀ β₁ σ : ℝ) (hσ : 0 < σ)
    (ε : ∀ k, Ω → Fin (n k) → ℝ) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hindep : ∀ k, iIndepFun (fun i ω ↦ ε k ω i) μ)
    (hε : ∀ k i, HasLaw (fun ω ↦ ε k ω i) ν μ)
    (hν_L2 : MemLp (id : ℝ → ℝ) 2 ν)
    (hν_zero : ∫ z : ℝ, z ∂ν = 0)
    (hν_var : Var[id; ν] = σ ^ 2)
    (hx_pos : ∀ᶠ k in atTop, 0 < slrSxx (x k))
    (hlev : Tendsto (fun k ↦ ⨆ i : Fin (n k),
      |x k i - sampleMeanVec (x k)| / √(slrSxx (x k))) atTop (𝓝 0))
    (σ_hat : ℕ → Ω → ℝ) (hσ_meas : ∀ k, AEMeasurable (σ_hat k) μ)
    (hσ_cons : Ch06.IsWeaklyConsistent μ σ_hat σ) :
    let Y : ∀ k, Ω → Fin (n k) → ℝ := fun k ω i ↦ β₀ + β₁ * x k i + ε k ω i
    Ch06.IsAsymptoticallyNormal μ (fun k ω ↦ slrBeta1 (x k) (Y k ω))
      (fun k ω ↦ slrBeta1StdErr (x k) (σ_hat k ω)) β₁ := by
  intro Y
  have hnorm := slr_beta1_isAsymptoticallyNormal n x β₀ β₁ σ hσ ε hindep hε hν_L2 hν_zero
    hν_var hx_pos hlev
  have hse_pos : ∀ᶠ k in atTop, 0 < slrBeta1StdErr (x k) σ := by
    filter_upwards [hx_pos] with k hk
    exact div_pos hσ (Real.sqrt_pos.mpr hk)
  have hb1_meas : ∀ k, AEMeasurable (fun ω ↦ slrBeta1 (x k) (Y k ω)) μ := fun k ↦
    slr_aemeasurable_beta1 (x k) (slr_aemeasurable_y (x k) β₀ β₁ fun i ↦ (hε k i).aemeasurable)
  have hse_hat_meas : ∀ k, AEMeasurable (fun ω ↦ slrBeta1StdErr (x k) (σ_hat k ω)) μ :=
    fun k ↦ (hσ_meas k).div_const _
  have hratio : TendstoInMeasure μ (fun k ω ↦
      slrBeta1StdErr (x k) (σ_hat k ω) / slrBeta1StdErr (x k) σ) atTop (fun _ ↦ (1 : ℝ)) := by
    have hσ_div : TendstoInMeasure μ (fun k ω ↦ σ_hat k ω / σ) atTop (fun _ ↦ (1 : ℝ)) := by
      have hdiv := Ch05.tendstoInProb_const_mul σ⁻¹
        (fun k ↦ (hσ_meas k).aestronglyMeasurable) hσ_cons
      rw [Ch05.TendstoInProb] at hdiv
      simpa only [div_eq_inv_mul, inv_mul_cancel₀ hσ.ne'] using hdiv
    rw [tendstoInMeasure_iff_measureReal_dist] at hσ_div ⊢
    intro δ hδ
    refine (hσ_div δ hδ).congr' ?_
    filter_upwards [hx_pos] with k hk
    have hs_ne : √(slrSxx (x k)) ≠ 0 := (Real.sqrt_pos.mpr hk).ne'
    congr 1
    ext ω
    simp [slrBeta1StdErr, div_div_div_cancel_right₀ hs_ne]
  exact isAsymptoticallyNormal_of_eventually_se_ratio hnorm hse_pos hb1_meas hse_hat_meas hratio

/-- **Studentized Asymptotic Normality of Simple OLS Slope** (Wasserman, Theorem 13.9):
`(β̂₁ - β₁) / (σ̂ / √S_xx) →ᵈ N(0, 1)` where `σ̂ = √(RSS / (n - 2))`. -/
theorem slr_beta1_studentized_asymptotically_normal {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (n : ℕ → ℕ) (x : ∀ k, Fin (n k) → ℝ) (β₀ β₁ σ : ℝ) (hσ : 0 < σ)
    (ε : ∀ k, Ω → Fin (n k) → ℝ) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hn : Tendsto n atTop atTop)
    (hindep : ∀ k, iIndepFun (fun i ω ↦ ε k ω i) μ)
    (hε : ∀ k i, HasLaw (fun ω ↦ ε k ω i) ν μ)
    (hν_L2 : MemLp (id : ℝ → ℝ) 2 ν)
    (hν_zero : ∫ z : ℝ, z ∂ν = 0)
    (hν_var : Var[id; ν] = σ ^ 2)
    (hx_pos : ∀ᶠ k in atTop, 0 < slrSxx (x k))
    (hlev : Tendsto (fun k ↦ ⨆ i : Fin (n k),
      |x k i - sampleMeanVec (x k)| / √(slrSxx (x k))) atTop (𝓝 0)) :
    let Y : ∀ k, Ω → Fin (n k) → ℝ := fun k ω i ↦ β₀ + β₁ * x k i + ε k ω i
    Ch06.IsAsymptoticallyNormal μ (fun k ω ↦ slrBeta1 (x k) (Y k ω))
      (fun k ω ↦ slrBeta1StdErr (x k) √(slrSigmaSqHat (x k) (Y k ω))) β₁ := by
  intro Y
  have hmeas : ∀ k, AEMeasurable (fun ω ↦ √(slrSigmaSqHat (x k) (Y k ω))) μ := fun k ↦
    Real.continuous_sqrt.measurable.comp_aemeasurable
      ((slr_aemeasurable_rss (x k) (slr_aemeasurable_y (x k) β₀ β₁
        fun i ↦ (hε k i).aemeasurable)).div_const _)
  have hcons := slr_sqrt_sigmaSqHat_weakly_consistent n x β₀ β₁ σ hσ.le ε hn hx_pos
    hindep hε hν_L2 hν_zero hν_var
  exact slr_beta1_studentized_asymptotically_normal_of_consistent n x β₀ β₁ σ hσ ε hindep hε
    hν_L2 hν_zero hν_var hx_pos hlev _ hmeas hcons

/-- **Studentized Asymptotic Normality of Simple OLS Intercept (General Consistent `σ̂`)**
(Wasserman, Theorem 13.9):
`(β̂₀ - β₀) / sê(β̂₀) →ᵈ N(0, 1)` for any consistent `σ̂_k →^P σ > 0`. -/
theorem slr_beta0_studentized_asymptotically_normal_of_consistent
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (n : ℕ → ℕ) (x : ∀ k, Fin (n k) → ℝ) (β₀ β₁ σ : ℝ) (hσ : 0 < σ)
    (ε : ∀ k, Ω → Fin (n k) → ℝ) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hindep : ∀ k, iIndepFun (fun i ω ↦ ε k ω i) μ)
    (hε : ∀ k i, HasLaw (fun ω ↦ ε k ω i) ν μ)
    (hν_L2 : MemLp (id : ℝ → ℝ) 2 ν)
    (hν_zero : ∫ z : ℝ, z ∂ν = 0)
    (hν_var : Var[id; ν] = σ ^ 2)
    (hx_pos : ∀ᶠ k in atTop, 0 < slrSxx (x k))
    (hlev : Tendsto (fun k ↦ ⨆ i : Fin (n k),
      |((n k : ℝ)⁻¹ - sampleMeanVec (x k) * (x k i - sampleMeanVec (x k)) / slrSxx (x k)) /
        √((n k : ℝ)⁻¹ + (sampleMeanVec (x k)) ^ 2 / slrSxx (x k))|) atTop (𝓝 0))
    (σ_hat : ℕ → Ω → ℝ) (hσ_meas : ∀ k, AEMeasurable (σ_hat k) μ)
    (hσ_cons : Ch06.IsWeaklyConsistent μ σ_hat σ) :
    let Y : ∀ k, Ω → Fin (n k) → ℝ := fun k ω i ↦ β₀ + β₁ * x k i + ε k ω i
    Ch06.IsAsymptoticallyNormal μ (fun k ω ↦ slrBeta0 (x k) (Y k ω))
      (fun k ω ↦ slrBeta0StdErr (x k) (σ_hat k ω)) β₀ := by
  intro Y
  have hnorm := slr_beta0_isAsymptoticallyNormal n x β₀ β₁ σ hσ ε hindep hε hν_L2 hν_zero
    hν_var hx_pos hlev
  have hse_pos : ∀ᶠ k in atTop, 0 < slrBeta0StdErr (x k) σ := by
    filter_upwards [hx_pos] with k hk
    have hn_pos : 0 < n k := pos_of_slrSxx_pos hk
    exact mul_pos hσ (Real.sqrt_pos.mpr (by positivity))
  have hb0_meas : ∀ k, AEMeasurable (fun ω ↦ slrBeta0 (x k) (Y k ω)) μ := fun k ↦
    slr_aemeasurable_beta0 (x k) (slr_aemeasurable_y (x k) β₀ β₁ fun i ↦ (hε k i).aemeasurable)
  have hse_hat_meas : ∀ k, AEMeasurable (fun ω ↦ slrBeta0StdErr (x k) (σ_hat k ω)) μ :=
    fun k ↦ (hσ_meas k).mul_const _
  have hratio : TendstoInMeasure μ (fun k ω ↦
      slrBeta0StdErr (x k) (σ_hat k ω) / slrBeta0StdErr (x k) σ) atTop (fun _ ↦ (1 : ℝ)) := by
    have hσ_div : TendstoInMeasure μ (fun k ω ↦ σ_hat k ω / σ) atTop (fun _ ↦ (1 : ℝ)) := by
      have hdiv := Ch05.tendstoInProb_const_mul σ⁻¹
        (fun k ↦ (hσ_meas k).aestronglyMeasurable) hσ_cons
      rw [Ch05.TendstoInProb] at hdiv
      simpa only [div_eq_inv_mul, inv_mul_cancel₀ hσ.ne'] using hdiv
    rw [tendstoInMeasure_iff_measureReal_dist] at hσ_div ⊢
    intro δ hδ
    refine (hσ_div δ hδ).congr' ?_
    filter_upwards [hx_pos] with k hk
    have hn_pos : 0 < n k := pos_of_slrSxx_pos hk
    have hd_ne : √((n k : ℝ)⁻¹ + (sampleMeanVec (x k)) ^ 2 / slrSxx (x k)) ≠ 0 :=
      (Real.sqrt_pos.mpr (by positivity)).ne'
    congr 1
    ext ω
    simp [slrBeta0StdErr, mul_div_mul_right _ _ hd_ne]
  exact isAsymptoticallyNormal_of_eventually_se_ratio hnorm hse_pos hb0_meas hse_hat_meas hratio

/-- **Studentized Asymptotic Normality of Simple OLS Intercept** (Wasserman, Theorem 13.9):
`(β̂₀ - β₀) / (σ̂ √(n⁻¹ + x̄² / S_xx)) →ᵈ N(0, 1)` where `σ̂ = √(RSS / (n - 2))`. -/
theorem slr_beta0_studentized_asymptotically_normal {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (n : ℕ → ℕ) (x : ∀ k, Fin (n k) → ℝ) (β₀ β₁ σ : ℝ) (hσ : 0 < σ)
    (ε : ∀ k, Ω → Fin (n k) → ℝ) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hn : Tendsto n atTop atTop)
    (hindep : ∀ k, iIndepFun (fun i ω ↦ ε k ω i) μ)
    (hε : ∀ k i, HasLaw (fun ω ↦ ε k ω i) ν μ)
    (hν_L2 : MemLp (id : ℝ → ℝ) 2 ν)
    (hν_zero : ∫ z : ℝ, z ∂ν = 0)
    (hν_var : Var[id; ν] = σ ^ 2)
    (hx_pos : ∀ᶠ k in atTop, 0 < slrSxx (x k))
    (hlev : Tendsto (fun k ↦ ⨆ i : Fin (n k),
      |((n k : ℝ)⁻¹ - sampleMeanVec (x k) * (x k i - sampleMeanVec (x k)) / slrSxx (x k)) /
        √((n k : ℝ)⁻¹ + (sampleMeanVec (x k)) ^ 2 / slrSxx (x k))|) atTop (𝓝 0)) :
    let Y : ∀ k, Ω → Fin (n k) → ℝ := fun k ω i ↦ β₀ + β₁ * x k i + ε k ω i
    Ch06.IsAsymptoticallyNormal μ (fun k ω ↦ slrBeta0 (x k) (Y k ω))
      (fun k ω ↦ slrBeta0StdErr (x k) √(slrSigmaSqHat (x k) (Y k ω))) β₀ := by
  intro Y
  have hmeas : ∀ k, AEMeasurable (fun ω ↦ √(slrSigmaSqHat (x k) (Y k ω))) μ := fun k ↦
    Real.continuous_sqrt.measurable.comp_aemeasurable
      ((slr_aemeasurable_rss (x k) (slr_aemeasurable_y (x k) β₀ β₁
        fun i ↦ (hε k i).aemeasurable)).div_const _)
  have hcons := slr_sqrt_sigmaSqHat_weakly_consistent n x β₀ β₁ σ hσ.le ε hn hx_pos
    hindep hε hν_L2 hν_zero hν_var
  exact slr_beta0_studentized_asymptotically_normal_of_consistent n x β₀ β₁ σ hσ ε hindep hε
    hν_L2 hν_zero hν_var hx_pos hlev _ hmeas hcons

/-- **Asymptotic `1 - α` Confidence Interval Coverage for Simple OLS Slope (General `σ̂`)**
(Wasserman, Theorem 13.9):
`ℙ(β₁ ∈ β̂₁ ± z_{α/2} sê(β̂₁)) → 1 - α` for any consistent `σ̂_k →^P σ > 0`. -/
theorem slr_beta1_ci_asymptotic_coverage_of_consistent
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (n : ℕ → ℕ) (x : ∀ k, Fin (n k) → ℝ) (β₀ β₁ σ : ℝ) (hσ : 0 < σ)
    (α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (ε : ∀ k, Ω → Fin (n k) → ℝ) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hindep : ∀ k, iIndepFun (fun i ω ↦ ε k ω i) μ)
    (hε : ∀ k i, HasLaw (fun ω ↦ ε k ω i) ν μ)
    (hν_L2 : MemLp (id : ℝ → ℝ) 2 ν)
    (hν_zero : ∫ z : ℝ, z ∂ν = 0)
    (hν_var : Var[id; ν] = σ ^ 2)
    (hx_pos : ∀ᶠ k in atTop, 0 < slrSxx (x k))
    (hlev : Tendsto (fun k ↦ ⨆ i : Fin (n k),
      |x k i - sampleMeanVec (x k)| / √(slrSxx (x k))) atTop (𝓝 0))
    (σ_hat : ℕ → Ω → ℝ) (hσ_meas : ∀ k, AEMeasurable (σ_hat k) μ)
    (hσ_cons : Ch06.IsWeaklyConsistent μ σ_hat σ) :
    let Y : ∀ k, Ω → Fin (n k) → ℝ := fun k ω i ↦ β₀ + β₁ * x k i + ε k ω i
    Tendsto (fun k ↦ μ.real {ω |
        β₁ ∈ Ch06.normalConfidenceInterval (slrBeta1 (x k) (Y k ω))
          (slrBeta1StdErr (x k) (σ_hat k ω)) α})
      atTop (𝓝 (1 - α)) := by
  intro Y
  have hnorm := slr_beta1_studentized_asymptotically_normal_of_consistent n x β₀ β₁ σ hσ ε
    hindep hε hν_L2 hν_zero hν_var hx_pos hlev σ_hat hσ_meas hσ_cons
  have hpos_se : ∀ᶠ k in atTop, 0 < slrBeta1StdErr (x k) σ := by
    filter_upwards [hx_pos] with k hk
    exact div_pos hσ (Real.sqrt_pos.mpr hk)
  have hratio : TendstoInMeasure μ (fun k ω ↦
      slrBeta1StdErr (x k) (σ_hat k ω) / slrBeta1StdErr (x k) σ) atTop (fun _ ↦ (1 : ℝ)) := by
    have hσ_div : TendstoInMeasure μ (fun k ω ↦ σ_hat k ω / σ) atTop (fun _ ↦ (1 : ℝ)) := by
      have hdiv := Ch05.tendstoInProb_const_mul σ⁻¹
        (fun k ↦ (hσ_meas k).aestronglyMeasurable) hσ_cons
      rw [Ch05.TendstoInProb] at hdiv
      simpa only [div_eq_inv_mul, inv_mul_cancel₀ hσ.ne'] using hdiv
    rw [tendstoInMeasure_iff_measureReal_dist] at hσ_div ⊢
    intro δ hδ
    refine (hσ_div δ hδ).congr' ?_
    filter_upwards [hx_pos] with k hk
    have hs_ne : √(slrSxx (x k)) ≠ 0 := (Real.sqrt_pos.mpr hk).ne'
    congr 1
    ext ω
    simp [slrBeta1StdErr, div_div_div_cancel_right₀ hs_ne]
  exact normalCI_asymptotic_coverage_of_aemeasurable hα hnorm
    (tendsto_measureReal_le_zero_of_ratio_tendsto_one hpos_se hratio)

/-- **Asymptotic `1 - α` Confidence Interval Coverage for Simple OLS Slope**
(Wasserman, Theorem 13.9):
`ℙ(β₁ ∈ β̂₁ ± z_{α/2} (σ̂ / √S_xx)) → 1 - α` where `σ̂ = √(RSS / (n - 2))`. -/
theorem slr_beta1_ci_asymptotic_coverage {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (n : ℕ → ℕ) (x : ∀ k, Fin (n k) → ℝ) (β₀ β₁ σ : ℝ)
    (hσ : 0 < σ) (α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (ε : ∀ k, Ω → Fin (n k) → ℝ) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hn : Tendsto n atTop atTop)
    (hindep : ∀ k, iIndepFun (fun i ω ↦ ε k ω i) μ)
    (hε : ∀ k i, HasLaw (fun ω ↦ ε k ω i) ν μ)
    (hν_L2 : MemLp (id : ℝ → ℝ) 2 ν)
    (hν_zero : ∫ z : ℝ, z ∂ν = 0)
    (hν_var : Var[id; ν] = σ ^ 2)
    (hx_pos : ∀ᶠ k in atTop, 0 < slrSxx (x k))
    (hlev : Tendsto (fun k ↦ ⨆ i : Fin (n k),
      |x k i - sampleMeanVec (x k)| / √(slrSxx (x k))) atTop (𝓝 0)) :
    let Y : ∀ k, Ω → Fin (n k) → ℝ := fun k ω i ↦ β₀ + β₁ * x k i + ε k ω i
    Tendsto (fun k ↦ μ.real {ω |
        β₁ ∈ Ch06.normalConfidenceInterval (slrBeta1 (x k) (Y k ω))
          (slrBeta1StdErr (x k) √(slrSigmaSqHat (x k) (Y k ω))) α})
      atTop (𝓝 (1 - α)) := by
  intro Y
  have hmeas : ∀ k, AEMeasurable (fun ω ↦ √(slrSigmaSqHat (x k) (Y k ω))) μ := fun k ↦
    Real.continuous_sqrt.measurable.comp_aemeasurable
      ((slr_aemeasurable_rss (x k) (slr_aemeasurable_y (x k) β₀ β₁
        fun i ↦ (hε k i).aemeasurable)).div_const _)
  have hcons := slr_sqrt_sigmaSqHat_weakly_consistent n x β₀ β₁ σ hσ.le ε hn hx_pos
    hindep hε hν_L2 hν_zero hν_var
  exact slr_beta1_ci_asymptotic_coverage_of_consistent n x β₀ β₁ σ hσ α hα ε hindep hε
    hν_L2 hν_zero hν_var hx_pos hlev _ hmeas hcons

/-- **Asymptotic `1 - α` Confidence Interval Coverage for Simple OLS Intercept (General `σ̂`)**
(Wasserman, Theorem 13.9):
`ℙ(β₀ ∈ β̂₀ ± z_{α/2} sê(β̂₀)) → 1 - α` for any consistent `σ̂_k →^P σ > 0`. -/
theorem slr_beta0_ci_asymptotic_coverage_of_consistent
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (n : ℕ → ℕ) (x : ∀ k, Fin (n k) → ℝ) (β₀ β₁ σ : ℝ) (hσ : 0 < σ)
    (α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (ε : ∀ k, Ω → Fin (n k) → ℝ) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hindep : ∀ k, iIndepFun (fun i ω ↦ ε k ω i) μ)
    (hε : ∀ k i, HasLaw (fun ω ↦ ε k ω i) ν μ)
    (hν_L2 : MemLp (id : ℝ → ℝ) 2 ν)
    (hν_zero : ∫ z : ℝ, z ∂ν = 0)
    (hν_var : Var[id; ν] = σ ^ 2)
    (hx_pos : ∀ᶠ k in atTop, 0 < slrSxx (x k))
    (hlev : Tendsto (fun k ↦ ⨆ i : Fin (n k),
      |((n k : ℝ)⁻¹ - sampleMeanVec (x k) * (x k i - sampleMeanVec (x k)) / slrSxx (x k)) /
        √((n k : ℝ)⁻¹ + (sampleMeanVec (x k)) ^ 2 / slrSxx (x k))|) atTop (𝓝 0))
    (σ_hat : ℕ → Ω → ℝ) (hσ_meas : ∀ k, AEMeasurable (σ_hat k) μ)
    (hσ_cons : Ch06.IsWeaklyConsistent μ σ_hat σ) :
    let Y : ∀ k, Ω → Fin (n k) → ℝ := fun k ω i ↦ β₀ + β₁ * x k i + ε k ω i
    Tendsto (fun k ↦ μ.real {ω |
        β₀ ∈ Ch06.normalConfidenceInterval (slrBeta0 (x k) (Y k ω))
          (slrBeta0StdErr (x k) (σ_hat k ω)) α})
      atTop (𝓝 (1 - α)) := by
  intro Y
  have hnorm := slr_beta0_studentized_asymptotically_normal_of_consistent n x β₀ β₁ σ hσ ε
    hindep hε hν_L2 hν_zero hν_var hx_pos hlev σ_hat hσ_meas hσ_cons
  have hpos_se : ∀ᶠ k in atTop, 0 < slrBeta0StdErr (x k) σ := by
    filter_upwards [hx_pos] with k hk
    have hn_pos : 0 < n k := pos_of_slrSxx_pos hk
    exact mul_pos hσ (Real.sqrt_pos.mpr (by positivity))
  have hratio : TendstoInMeasure μ (fun k ω ↦
      slrBeta0StdErr (x k) (σ_hat k ω) / slrBeta0StdErr (x k) σ) atTop (fun _ ↦ (1 : ℝ)) := by
    have hσ_div : TendstoInMeasure μ (fun k ω ↦ σ_hat k ω / σ) atTop (fun _ ↦ (1 : ℝ)) := by
      have hdiv := Ch05.tendstoInProb_const_mul σ⁻¹
        (fun k ↦ (hσ_meas k).aestronglyMeasurable) hσ_cons
      rw [Ch05.TendstoInProb] at hdiv
      simpa only [div_eq_inv_mul, inv_mul_cancel₀ hσ.ne'] using hdiv
    rw [tendstoInMeasure_iff_measureReal_dist] at hσ_div ⊢
    intro δ hδ
    refine (hσ_div δ hδ).congr' ?_
    filter_upwards [hx_pos] with k hk
    have hn_pos : 0 < n k := pos_of_slrSxx_pos hk
    have hd_ne : √((n k : ℝ)⁻¹ + (sampleMeanVec (x k)) ^ 2 / slrSxx (x k)) ≠ 0 :=
      (Real.sqrt_pos.mpr (by positivity)).ne'
    congr 1
    ext ω
    simp [slrBeta0StdErr, mul_div_mul_right _ _ hd_ne]
  exact normalCI_asymptotic_coverage_of_aemeasurable hα hnorm
    (tendsto_measureReal_le_zero_of_ratio_tendsto_one hpos_se hratio)

/-- **Asymptotic `1 - α` Confidence Interval Coverage for Simple OLS Intercept**
(Wasserman, Theorem 13.9):
`ℙ(β₀ ∈ β̂₀ ± z_{α/2} (σ̂ √(n⁻¹ + x̄² / S_xx))) → 1 - α` where `σ̂ = √(RSS / (n - 2))`. -/
theorem slr_beta0_ci_asymptotic_coverage {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (n : ℕ → ℕ) (x : ∀ k, Fin (n k) → ℝ) (β₀ β₁ σ : ℝ)
    (hσ : 0 < σ) (α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (ε : ∀ k, Ω → Fin (n k) → ℝ) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hn : Tendsto n atTop atTop)
    (hindep : ∀ k, iIndepFun (fun i ω ↦ ε k ω i) μ)
    (hε : ∀ k i, HasLaw (fun ω ↦ ε k ω i) ν μ)
    (hν_L2 : MemLp (id : ℝ → ℝ) 2 ν)
    (hν_zero : ∫ z : ℝ, z ∂ν = 0)
    (hν_var : Var[id; ν] = σ ^ 2)
    (hx_pos : ∀ᶠ k in atTop, 0 < slrSxx (x k))
    (hlev : Tendsto (fun k ↦ ⨆ i : Fin (n k),
      |((n k : ℝ)⁻¹ - sampleMeanVec (x k) * (x k i - sampleMeanVec (x k)) / slrSxx (x k)) /
        √((n k : ℝ)⁻¹ + (sampleMeanVec (x k)) ^ 2 / slrSxx (x k))|) atTop (𝓝 0)) :
    let Y : ∀ k, Ω → Fin (n k) → ℝ := fun k ω i ↦ β₀ + β₁ * x k i + ε k ω i
    Tendsto (fun k ↦ μ.real {ω |
        β₀ ∈ Ch06.normalConfidenceInterval (slrBeta0 (x k) (Y k ω))
          (slrBeta0StdErr (x k) √(slrSigmaSqHat (x k) (Y k ω))) α})
      atTop (𝓝 (1 - α)) := by
  intro Y
  have hmeas : ∀ k, AEMeasurable (fun ω ↦ √(slrSigmaSqHat (x k) (Y k ω))) μ := fun k ↦
    Real.continuous_sqrt.measurable.comp_aemeasurable
      ((slr_aemeasurable_rss (x k) (slr_aemeasurable_y (x k) β₀ β₁
        fun i ↦ (hε k i).aemeasurable)).div_const _)
  have hcons := slr_sqrt_sigmaSqHat_weakly_consistent n x β₀ β₁ σ hσ.le ε hn hx_pos
    hindep hε hν_L2 hν_zero hν_var
  exact slr_beta0_ci_asymptotic_coverage_of_consistent n x β₀ β₁ σ hσ α hα ε hindep hε
    hν_L2 hν_zero hν_var hx_pos hlev _ hmeas hcons

/-! ### Exact and Asymptotic Prediction Intervals (Wasserman, Theorem 13.11) -/

/-- Simple OLS point prediction `Ŷ_* = β̂₀ + β̂₁ x_*` at covariate `x_star`. -/
noncomputable def slrPredHat {n : ℕ} (x y : Fin n → ℝ) (x_star : ℝ) : ℝ :=
  slrBeta0 x y + slrBeta1 x y * x_star

/-- Standard error `σ √(1 + n⁻¹ + (x_* - x̄)² / S_xx)` of the prediction error `Ŷ_* - Y_*`
(Wasserman, Theorem 13.11). -/
noncomputable def slrPredStdErr {n : ℕ} (x : Fin n → ℝ) (σ x_star : ℝ) : ℝ :=
  σ * √(1 + (n : ℝ)⁻¹ + (x_star - sampleMeanVec x) ^ 2 / slrSxx x)

/-- Approximate (or exact Gaussian) `1 - α` normal prediction interval `Ŷ_* ± z_{α/2} sê`
(Wasserman, Theorem 13.11), matching `Ch06.normalConfidenceInterval`. -/
noncomputable def slrPredictionInterval (pred se α : ℝ) : Set ℝ :=
  Ch06.normalConfidenceInterval pred se α

private lemma slrPredHat_sub_linear {n : ℕ} (x : Fin n → ℝ) (hx : 0 < slrSxx x)
    (β₀ β₁ x_star : ℝ) (e : Fin n → ℝ) :
    slrPredHat x (fun i ↦ β₀ + β₁ * x i + e i) x_star - (β₀ + β₁ * x_star) =
      ∑ i : Fin n,
        ((n : ℝ)⁻¹ + (x_star - sampleMeanVec x) * (x i - sampleMeanVec x) / slrSxx x) * e i := by
  have hn := pos_of_slrSxx_pos hx
  simp only [slrPredHat]
  rw [slrBeta0_linear x hx, slrBeta1_linear x hx]
  have hb0 : slrBeta0 x e =
      ∑ i : Fin n,
        ((n : ℝ)⁻¹ - sampleMeanVec x * (x i - sampleMeanVec x) / slrSxx x) * e i := by
    simp only [slrBeta0, sampleMeanVec, slrBeta1, slrSxy_eq_sum_dev_mul hn]
    rw [Finset.sum_div, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hb1 : slrBeta1 x e * x_star =
      ∑ i : Fin n, (x_star * (x i - sampleMeanVec x) / slrSxx x) * e i := by
    simp only [slrBeta1, slrSxy_eq_sum_dev_mul hn]
    rw [Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [show β₀ + slrBeta0 x e + (β₁ + slrBeta1 x e) * x_star - (β₀ + β₁ * x_star) =
      slrBeta0 x e + slrBeta1 x e * x_star from by ring,
    hb0, hb1, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma slrPred_weights_sq_sum {n : ℕ} (x : Fin n → ℝ) (hx : 0 < slrSxx x) (x_star : ℝ) :
    ∑ i : Fin n,
        ((n : ℝ)⁻¹ + (x_star - sampleMeanVec x) * (x i - sampleMeanVec x) / slrSxx x) ^ 2 =
      (n : ℝ)⁻¹ + (x_star - sampleMeanVec x) ^ 2 / slrSxx x := by
  have hn := pos_of_slrSxx_pos hx
  have hterm : ∀ i : Fin n,
      ((n : ℝ)⁻¹ + (x_star - sampleMeanVec x) * (x i - sampleMeanVec x) / slrSxx x) ^ 2 =
        ((n : ℝ)⁻¹) ^ 2 +
          (2 * (n : ℝ)⁻¹ * (x_star - sampleMeanVec x) / slrSxx x) * (x i - sampleMeanVec x) +
          ((x_star - sampleMeanVec x) / slrSxx x) ^ 2 * (x i - sampleMeanVec x) ^ 2 :=
    fun i ↦ by ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum, sum_sub_sampleMeanVec hn x, mul_zero, add_zero]
  change (n : ℝ) * ((n : ℝ)⁻¹) ^ 2 + ((x_star - sampleMeanVec x) / slrSxx x) ^ 2 * slrSxx x = _
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hs_ne : slrSxx x ≠ 0 := hx.ne'
  field_simp [hn_ne, hs_ne]

private lemma slr_aemeasurable_predHat {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} (x : Fin n → ℝ) (x_star : ℝ) {Y : Ω → Fin n → ℝ}
    (hY : ∀ i, AEMeasurable (fun ω ↦ Y ω i) μ) :
    AEMeasurable (fun ω ↦ slrPredHat x (Y ω) x_star) μ :=
  (slr_aemeasurable_beta0 x hY).add ((slr_aemeasurable_beta1 x hY).mul_const x_star)

/-- **Exact Gaussian Distribution of Prediction Error** (Wasserman, Theorem 13.11):
under `Y ω i = β₀ + β₁ x i + ε ω i` with independent `ε ω i ~ N(0, σ²)`, a new observation
`Y_star ω = β₀ + β₁ x_star + ε_star ω` with `ε_star ~ N(0, σ²)` independent of `Ŷ_*`, and
`0 < slrSxx x`, the prediction error `Ŷ_* - Y_*` follows `N(0, σ² (1 + 1/n + (x_* - x̄)² / S_xx))`.
-/
theorem slr_prediction_error_hasLaw_gaussian {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (x : Fin n → ℝ) (hx : 0 < slrSxx x)
    (β₀ β₁ σ x_star : ℝ) {ε : Ω → Fin n → ℝ} {ε_star : Ω → ℝ}
    (hindep : iIndepFun (fun i ω ↦ ε ω i) μ)
    (hε : ∀ i, HasLaw (fun ω ↦ ε ω i) (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))) μ)
    (hε_star : HasLaw ε_star (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))) μ)
    (hindep_star : IndepFun
      (fun ω ↦ slrBeta0 x (fun i ↦ β₀ + β₁ * x i + ε ω i) +
        slrBeta1 x (fun i ↦ β₀ + β₁ * x i + ε ω i) * x_star) ε_star μ) :
    let Y : Ω → Fin n → ℝ := fun ω i ↦ β₀ + β₁ * x i + ε ω i
    let Y_star : Ω → ℝ := fun ω ↦ β₀ + β₁ * x_star + ε_star ω
    HasLaw (fun ω ↦ slrPredHat x (Y ω) x_star - Y_star ω)
      (gaussianReal 0 (NNReal.mk ((slrPredStdErr x σ x_star) ^ 2) (sq_nonneg _))) μ := by
  intro Y Y_star
  let c : Fin n → ℝ := fun i ↦
    (n : ℝ)⁻¹ + (x_star - sampleMeanVec x) * (x i - sampleMeanVec x) / slrSxx x
  have hsum_law := iIndepFun_hasLaw_sum_mul_gaussianReal hindep hε c
  have hhat_law : HasLaw (fun ω ↦ slrPredHat x (Y ω) x_star - (β₀ + β₁ * x_star))
      (gaussianReal 0
        (∑ i : Fin n, NNReal.mk ((c i) ^ 2) (sq_nonneg (c i)) *
          NNReal.mk (σ ^ 2) (sq_nonneg σ))) μ := by
    simp only [mul_zero, Finset.sum_const_zero] at hsum_law
    exact hsum_law.congr
      (Eventually.of_forall fun ω ↦ slrPredHat_sub_linear x hx β₀ β₁ x_star (ε ω))
  have hneg_law : HasLaw (fun ω ↦ -ε_star ω)
      (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))) μ := by
    simpa using gaussianReal_const_mul hε_star (-1)
  have hind_neg : IndepFun (fun ω ↦ slrPredHat x (Y ω) x_star - (β₀ + β₁ * x_star))
      (fun ω ↦ -ε_star ω) μ :=
    hindep_star.comp (measurable_id.sub_const (β₀ + β₁ * x_star)) measurable_neg
  have hadd := hind_neg.hasLaw_add hhat_law hneg_law
  rw [gaussianReal_conv_gaussianReal, add_zero] at hadd
  have hv_eq : (∑ i : Fin n, NNReal.mk ((c i) ^ 2) (sq_nonneg (c i)) *
        NNReal.mk (σ ^ 2) (sq_nonneg σ)) + NNReal.mk (σ ^ 2) (sq_nonneg σ) =
      NNReal.mk ((slrPredStdErr x σ x_star) ^ 2) (sq_nonneg _) := by
    apply NNReal.coe_injective
    simp only [NNReal.coe_add, NNReal.coe_sum, NNReal.coe_mul, NNReal.coe_mk]
    rw [← Finset.sum_mul, slrPred_weights_sq_sum x hx x_star, slrPredStdErr, mul_pow]
    have hn_pos := pos_of_slrSxx_pos hx
    rw [Real.sq_sqrt (by positivity)]
    ring
  rw [hv_eq] at hadd
  refine hadd.congr (Eventually.of_forall fun ω ↦ ?_)
  dsimp only [Y_star, Pi.add_apply]
  ring

/-- **Exact `1 - α` Gaussian Prediction Interval** (Wasserman, Theorem 13.11):
under `Y ω i = β₀ + β₁ x i + ε ω i` with independent `ε ω i ~ N(0, σ²)` (`0 < σ`, `0 < slrSxx x`),
and `Y_star ω = β₀ + β₁ x_star + ε_star ω` with `ε_star ~ N(0, σ²)` independent of `Ŷ_*`,
`ℙ(Y_* ∈ Ŷ_* ± z_{α/2} σ √(1 + 1/n + (x_* - x̄)² / S_xx)) = 1 - α`. -/
theorem slr_prediction_interval_exact_coverage {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (x : Fin n → ℝ) (hx : 0 < slrSxx x)
    (β₀ β₁ σ x_star : ℝ) (hσ : 0 < σ) (α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {ε : Ω → Fin n → ℝ} {ε_star : Ω → ℝ}
    (hindep : iIndepFun (fun i ω ↦ ε ω i) μ)
    (hε : ∀ i, HasLaw (fun ω ↦ ε ω i) (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))) μ)
    (hε_star : HasLaw ε_star (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))) μ)
    (hindep_star : IndepFun
      (fun ω ↦ slrBeta0 x (fun i ↦ β₀ + β₁ * x i + ε ω i) +
        slrBeta1 x (fun i ↦ β₀ + β₁ * x i + ε ω i) * x_star) ε_star μ) :
    let Y : Ω → Fin n → ℝ := fun ω i ↦ β₀ + β₁ * x i + ε ω i
    let Y_star : Ω → ℝ := fun ω ↦ β₀ + β₁ * x_star + ε_star ω
    μ.real {ω | Y_star ω ∈ slrPredictionInterval (slrPredHat x (Y ω) x_star)
      (slrPredStdErr x σ x_star) α} = 1 - α := by
  intro Y Y_star
  let ξ : ℝ := slrPredStdErr x σ x_star
  have hn := pos_of_slrSxx_pos hx
  have hξ_pos : 0 < ξ := mul_pos hσ (Real.sqrt_pos.mpr (by positivity))
  have herr :=
    slr_prediction_error_hasLaw_gaussian x hx β₀ β₁ σ x_star hindep hε hε_star hindep_star
  have hZ : HasLaw (fun ω ↦ (slrPredHat x (Y ω) x_star - Y_star ω) / ξ) (gaussianReal 0 1) μ := by
    have hdiv := gaussianReal_div_const herr ξ
    rw [zero_div] at hdiv
    have hv : NNReal.mk (ξ ^ 2) (sq_nonneg ξ) / NNReal.mk (ξ ^ 2) (sq_nonneg ξ) = 1 := by
      apply NNReal.coe_injective
      simp [div_self (sq_pos_of_pos hξ_pos).ne']
    simpa only [ξ, hv] using hdiv
  let z : ℝ := Ch06.normalQuantile (1 - α / 2)
  have hpre : {ω | Y_star ω ∈ slrPredictionInterval (slrPredHat x (Y ω) x_star) ξ α} =
      (fun ω ↦ (slrPredHat x (Y ω) x_star - Y_star ω) / ξ) ⁻¹' Set.Ioo (-z) z := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, slrPredictionInterval,
      Ch06.normalConfidenceInterval, Set.mem_Ioo, z]
    rw [lt_div_iff₀ hξ_pos, div_lt_iff₀ hξ_pos]
    constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  rw [hpre, measureReal_def,
    ← Measure.map_apply_of_aemeasurable hZ.aemeasurable measurableSet_Ioo,
    hZ.map_eq, ← measureReal_def, Ch06.measureReal_gaussianReal_Ioo_quantile hα]

/-- **Asymptotic `1 - α` Gaussian Prediction Interval (General `σ̂`)**
(Wasserman, Theorem 13.11):
under independent Gaussian errors `ε k ω i ~ N(0, σ²)` (`0 < σ`), `ε_star k ~ N(0, σ²)`
independent of `Ŷ_* k`, `0 < slrSxx (x k)` eventually, and any consistent `σ_hat k →^P σ`,
`ℙ(Y_* k ∈ Ŷ_* k ± z_{α/2} σ̂_k √(1 + 1/n_k + (x_* - x̄_k)² / S_xx(x_k))) → 1 - α`.
No vanishing-leverage condition on `(x_* - x̄_k)² / S_xx(x_k)` is needed here because the true
standardized prediction error is exactly `N(0, 1)` at every `k`. -/
theorem slr_prediction_interval_asymptotic_coverage_gaussian_of_consistent
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (n : ℕ → ℕ) (x : ∀ k, Fin (n k) → ℝ) (β₀ β₁ σ x_star : ℝ) (hσ : 0 < σ)
    (α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (ε : ∀ k, Ω → Fin (n k) → ℝ) (ε_star : ℕ → Ω → ℝ)
    (hx_pos : ∀ᶠ k in atTop, 0 < slrSxx (x k))
    (hindep : ∀ k, iIndepFun (fun i ω ↦ ε k ω i) μ)
    (hε : ∀ k i, HasLaw (fun ω ↦ ε k ω i) (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))) μ)
    (hε_star : ∀ k, HasLaw (ε_star k) (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))) μ)
    (hindep_star : ∀ k, IndepFun
      (fun ω ↦ slrBeta0 (x k) (fun i ↦ β₀ + β₁ * x k i + ε k ω i) +
        slrBeta1 (x k) (fun i ↦ β₀ + β₁ * x k i + ε k ω i) * x_star) (ε_star k) μ)
    (σ_hat : ℕ → Ω → ℝ) (hσ_meas : ∀ k, AEMeasurable (σ_hat k) μ)
    (hσ_cons : Ch06.IsWeaklyConsistent μ σ_hat σ) :
    let Y : ∀ k, Ω → Fin (n k) → ℝ := fun k ω i ↦ β₀ + β₁ * x k i + ε k ω i
    let Y_star : ℕ → Ω → ℝ := fun k ω ↦ β₀ + β₁ * x_star + ε_star k ω
    Tendsto (fun k ↦ μ.real {ω | Y_star k ω ∈
        slrPredictionInterval (slrPredHat (x k) (Y k ω) x_star)
          (slrPredStdErr (x k) (σ_hat k ω) x_star) α})
      atTop (𝓝 (1 - α)) := by
  intro Y Y_star
  let θ_hat : ℕ → Ω → ℝ := fun k ω ↦ slrPredHat (x k) (Y k ω) x_star - Y_star k ω
  let se : ℕ → ℝ := fun k ↦ slrPredStdErr (x k) σ x_star
  let se_hat : ℕ → Ω → ℝ := fun k ω ↦ slrPredStdErr (x k) (σ_hat k ω) x_star
  have hθ_meas : ∀ k, AEMeasurable (θ_hat k) μ := fun k ↦
    (slr_aemeasurable_predHat (x k) x_star
      (slr_aemeasurable_y (x k) β₀ β₁ fun i ↦ (hε k i).aemeasurable)).sub
        (aemeasurable_const.add (hε_star k).aemeasurable)
  have hse_hat_meas : ∀ k, AEMeasurable (se_hat k) μ := fun k ↦ (hσ_meas k).mul_const _
  have hse_pos : ∀ᶠ k in atTop, 0 < se k := by
    filter_upwards [hx_pos] with k hk
    have hn_pos := pos_of_slrSxx_pos hk
    exact mul_pos hσ (Real.sqrt_pos.mpr (by positivity))
  have hZ_norm : TendstoInDistribution (fun k ω ↦ (θ_hat k ω - 0) / se k) atTop (id : ℝ → ℝ)
      (fun _ ↦ μ) (gaussianReal 0 1) := by
    refine ⟨fun k ↦ ((hθ_meas k).sub_const 0).div_const (se k), aemeasurable_id, ?_⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hx_pos] with k hk
    have hn_pos := pos_of_slrSxx_pos hk
    have hξ_pos : 0 < se k := mul_pos hσ (Real.sqrt_pos.mpr (by positivity))
    have herr := slr_prediction_error_hasLaw_gaussian (x k) hk β₀ β₁ σ x_star (hindep k) (hε k)
      (hε_star k) (hindep_star k)
    have hZ : HasLaw (fun ω ↦ (θ_hat k ω - 0) / se k) (gaussianReal 0 1) μ := by
      have hdiv := gaussianReal_div_const herr (se k)
      rw [zero_div] at hdiv
      have hv :
          NNReal.mk ((se k) ^ 2) (sq_nonneg _) / NNReal.mk ((se k) ^ 2) (sq_nonneg _) = 1 := by
        apply NNReal.coe_injective
        simp [div_self (sq_pos_of_pos hξ_pos).ne']
      simpa only [se, hv, sub_zero] using hdiv
    apply Subtype.ext
    simpa [Measure.map_id] using hZ.map_eq.symm
  have hratio : TendstoInMeasure μ (fun k ω ↦ se_hat k ω / se k) atTop (fun _ ↦ (1 : ℝ)) := by
    have hσ_div : TendstoInMeasure μ (fun k ω ↦ σ_hat k ω / σ) atTop (fun _ ↦ (1 : ℝ)) := by
      have hdiv := Ch05.tendstoInProb_const_mul σ⁻¹
        (fun k ↦ (hσ_meas k).aestronglyMeasurable) hσ_cons
      rw [Ch05.TendstoInProb] at hdiv
      simpa only [div_eq_inv_mul, inv_mul_cancel₀ hσ.ne'] using hdiv
    rw [tendstoInMeasure_iff_measureReal_dist] at hσ_div ⊢
    intro δ hδ
    refine (hσ_div δ hδ).congr' ?_
    filter_upwards [hx_pos] with k hk
    have hn_pos := pos_of_slrSxx_pos hk
    have hd_ne : √(1 + (n k : ℝ)⁻¹ + (x_star - sampleMeanVec (x k)) ^ 2 / slrSxx (x k)) ≠ 0 :=
      (Real.sqrt_pos.mpr (by positivity)).ne'
    congr 1
    ext ω
    simp [se_hat, se, slrPredStdErr, mul_div_mul_right _ _ hd_ne]
  have hnorm := isAsymptoticallyNormal_of_eventually_se_ratio hZ_norm hse_pos hθ_meas
    hse_hat_meas hratio
  have hcov := normalCI_asymptotic_coverage_of_aemeasurable hα hnorm
    (tendsto_measureReal_le_zero_of_ratio_tendsto_one hse_pos hratio)
  refine hcov.congr (fun k ↦ ?_)
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, slrPredictionInterval, Ch06.normalConfidenceInterval, Set.mem_Ioo,
    θ_hat, se_hat]
  constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- **Asymptotic `1 - α` Gaussian Prediction Interval with Plug-In `σ̂`**
(Wasserman, Theorem 13.11):
with `σ̂ = √(RSS / (n - 2))` under independent Gaussian errors (`0 < σ`), `n k → ∞`, and
`0 < slrSxx (x k)` eventually, `ℙ(Y_* k ∈ Ŷ_* k ± z_{α/2} σ̂_k √(1 + 1/n_k + ...)) → 1 - α`. -/
theorem slr_prediction_interval_asymptotic_coverage_gaussian
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (n : ℕ → ℕ) (x : ∀ k, Fin (n k) → ℝ) (β₀ β₁ σ x_star : ℝ) (hσ : 0 < σ)
    (α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (ε : ∀ k, Ω → Fin (n k) → ℝ) (ε_star : ℕ → Ω → ℝ)
    (hn : Tendsto n atTop atTop)
    (hx_pos : ∀ᶠ k in atTop, 0 < slrSxx (x k))
    (hindep : ∀ k, iIndepFun (fun i ω ↦ ε k ω i) μ)
    (hε : ∀ k i, HasLaw (fun ω ↦ ε k ω i) (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))) μ)
    (hε_star : ∀ k, HasLaw (ε_star k) (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))) μ)
    (hindep_star : ∀ k, IndepFun
      (fun ω ↦ slrBeta0 (x k) (fun i ↦ β₀ + β₁ * x k i + ε k ω i) +
        slrBeta1 (x k) (fun i ↦ β₀ + β₁ * x k i + ε k ω i) * x_star) (ε_star k) μ) :
    let Y : ∀ k, Ω → Fin (n k) → ℝ := fun k ω i ↦ β₀ + β₁ * x k i + ε k ω i
    let Y_star : ℕ → Ω → ℝ := fun k ω ↦ β₀ + β₁ * x_star + ε_star k ω
    Tendsto (fun k ↦ μ.real {ω | Y_star k ω ∈
        slrPredictionInterval (slrPredHat (x k) (Y k ω) x_star)
          (slrPredStdErr (x k) √(slrSigmaSqHat (x k) (Y k ω)) x_star) α})
      atTop (𝓝 (1 - α)) := by
  intro Y Y_star
  have hmeas : ∀ k, AEMeasurable (fun ω ↦ √(slrSigmaSqHat (x k) (Y k ω))) μ := fun k ↦
    Real.continuous_sqrt.measurable.comp_aemeasurable
      ((slr_aemeasurable_rss (x k) (slr_aemeasurable_y (x k) β₀ β₁
        fun i ↦ (hε k i).aemeasurable)).div_const _)
  have hsq_cons := slr_sigmaSqHat_weakly_consistent_of_gaussian n x β₀ β₁ σ ε hn hx_pos hindep hε
  have hsig_meas : ∀ k, AEStronglyMeasurable (fun ω ↦ slrSigmaSqHat (x k) (Y k ω)) μ := fun k ↦
    ((slr_aemeasurable_rss (x k) (slr_aemeasurable_y (x k) β₀ β₁
      fun i ↦ (hε k i).aemeasurable)).div_const _).aestronglyMeasurable
  have hcons : Ch06.IsWeaklyConsistent μ (fun k ω ↦ √(slrSigmaSqHat (x k) (Y k ω))) σ := by
    have hcmp := Ch05.continuous_mapping_prob Real.continuous_sqrt hsig_meas hsq_cons
    rw [Ch06.IsWeaklyConsistent]
    simpa only [Real.sqrt_sq hσ.le] using hcmp
  exact slr_prediction_interval_asymptotic_coverage_gaussian_of_consistent n x β₀ β₁ σ x_star
    hσ α hα ε ε_star hx_pos hindep hε hε_star hindep_star _ hmeas hcons

/-- **Asymptotic `1 - α` Prediction Interval Under General Consistent Estimators**
(Wasserman, Theorem 13.11):
if `β̂₀ →^P β₀`, `β̂₁ →^P β₁`, `σ̂ →^P σ > 0`, `n k → ∞`, `0 < slrSxx (x k)` eventually,
`(x_* - x̄_k)² / S_xx(x_k) → 0`, and `Y_* k = β₀ + β₁ x_* + ε_* k` with `ε_* k ~ N(0, σ²)`,
then the normal prediction interval
`Ŷ_* k ± z_{α/2} σ̂_k √(1 + 1/n_k + (x_* - x̄_k)² / S_xx(x_k))` has asymptotic coverage `1 - α`.
-/
theorem slr_prediction_interval_asymptotic_coverage
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (n : ℕ → ℕ) (x : ∀ k, Fin (n k) → ℝ) (β₀ β₁ σ x_star : ℝ) (hσ : 0 < σ)
    (α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (β_hat0 β_hat1 σ_hat : ℕ → Ω → ℝ) (ε_star : ℕ → Ω → ℝ)
    (hb0_meas : ∀ k, AEMeasurable (β_hat0 k) μ)
    (hb1_meas : ∀ k, AEMeasurable (β_hat1 k) μ)
    (hσ_meas : ∀ k, AEMeasurable (σ_hat k) μ)
    (hb0_cons : Ch06.IsWeaklyConsistent μ β_hat0 β₀)
    (hb1_cons : Ch06.IsWeaklyConsistent μ β_hat1 β₁)
    (hσ_cons : Ch06.IsWeaklyConsistent μ σ_hat σ)
    (hn : Tendsto n atTop atTop)
    (hx_pos : ∀ᶠ k in atTop, 0 < slrSxx (x k))
    (hlev_star : Tendsto (fun k ↦ (x_star - sampleMeanVec (x k)) ^ 2 / slrSxx (x k)) atTop (𝓝 0))
    (hε_star : ∀ k, HasLaw (ε_star k) (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))) μ) :
    let pred : ℕ → Ω → ℝ := fun k ω ↦ β_hat0 k ω + β_hat1 k ω * x_star
    let Y_star : ℕ → Ω → ℝ := fun k ω ↦ β₀ + β₁ * x_star + ε_star k ω
    Tendsto (fun k ↦ μ.real {ω | Y_star k ω ∈
        slrPredictionInterval (pred k ω) (slrPredStdErr (x k) (σ_hat k ω) x_star) α})
      atTop (𝓝 (1 - α)) := by
  intro pred Y_star
  let θ_hat : ℕ → Ω → ℝ := fun k ω ↦ pred k ω - Y_star k ω
  let se : ℕ → ℝ := fun k ↦ slrPredStdErr (x k) σ x_star
  let se_hat : ℕ → Ω → ℝ := fun k ω ↦ slrPredStdErr (x k) (σ_hat k ω) x_star
  have hpred_meas : ∀ k, AEMeasurable (pred k) μ := fun k ↦
    (hb0_meas k).add ((hb1_meas k).mul_const x_star)
  have hθ_meas : ∀ k, AEMeasurable (θ_hat k) μ := fun k ↦
    (hpred_meas k).sub (aemeasurable_const.add (hε_star k).aemeasurable)
  have hse_hat_meas : ∀ k, AEMeasurable (se_hat k) μ := fun k ↦ (hσ_meas k).mul_const _
  have hpred_cons : Ch06.IsWeaklyConsistent μ pred (β₀ + β₁ * x_star) := by
    have hmul : TendstoInMeasure μ (fun k ω ↦ x_star * β_hat1 k ω) atTop (fun _ ↦ x_star * β₁) :=
      Ch05.tendstoInProb_const_mul x_star (fun k ↦ (hb1_meas k).aestronglyMeasurable) hb1_cons
    have hmul' : TendstoInMeasure μ (fun k ω ↦ β_hat1 k ω * x_star) atTop
        (fun _ ↦ β₁ * x_star) := by
      simpa only [mul_comm _ x_star] using hmul
    have hadd := Ch05.tendstoInProb_add (fun k ↦ (hb0_meas k).aestronglyMeasurable)
      (fun k ↦ ((hb1_meas k).mul_const x_star).aestronglyMeasurable) hb0_cons hmul'
    rw [Ch06.IsWeaklyConsistent]
    exact hadd
  have hrem_cons : TendstoInMeasure μ (fun k ω ↦ pred k ω - (β₀ + β₁ * x_star)) atTop
      (fun _ ↦ (0 : ℝ)) := by
    rw [Ch06.IsWeaklyConsistent, tendstoInMeasure_iff_measureReal_dist] at hpred_cons
    rw [tendstoInMeasure_iff_measureReal_dist]
    simpa only [Real.dist_eq, sub_zero] using hpred_cons
  have hneg_star : ∀ k, HasLaw (fun ω ↦ -ε_star k ω)
      (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))) μ := fun k ↦ by
    simpa using gaussianReal_const_mul (hε_star k) (-1)
  have htd_star : TendstoInDistribution (fun k ω ↦ -ε_star k ω) atTop (id : ℝ → ℝ) (fun _ ↦ μ)
      (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))) := by
    refine ⟨fun k ↦ (hneg_star k).aemeasurable, aemeasurable_id, ?_⟩
    refine tendsto_const_nhds.congr (fun k ↦ ?_)
    apply Subtype.ext
    simpa [Measure.map_id] using (hneg_star k).map_eq.symm
  have hslut : TendstoInDistribution θ_hat atTop (id : ℝ → ℝ) (fun _ ↦ μ)
      (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))) := by
    have hs := Ch05.slutsky_add htd_star hrem_cons
      (fun k ↦ (hpred_meas k).sub_const (β₀ + β₁ * x_star))
    have hid : (fun ω : ℝ ↦ id ω + 0) = id := by
      ext z
      simp
    rw [hid] at hs
    refine hs.congr (fun k ↦ Eventually.of_forall fun ω ↦ ?_) EventuallyEq.rfl
    dsimp only [θ_hat, Y_star]
    ring
  have hZ_div_σ := tendstoInDistribution_div_sigma hσ hslut
  let f : ℕ → ℝ := fun k ↦ √(1 + (n k : ℝ)⁻¹ + (x_star - sampleMeanVec (x k)) ^ 2 / slrSxx (x k))
  have hf_lim : Tendsto f atTop (𝓝 1) := by
    have hn_inv : Tendsto (fun k ↦ (n k : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hn)
    have hinner : Tendsto (fun k ↦ 1 + (n k : ℝ)⁻¹ +
        (x_star - sampleMeanVec (x k)) ^ 2 / slrSxx (x k)) atTop (𝓝 1) := by
      simpa only [add_zero] using (tendsto_const_nhds.add hn_inv).add hlev_star
    have h := (Real.continuous_sqrt.tendsto 1).comp hinner
    rw [Real.sqrt_one] at h
    exact h
  have hf_prob : TendstoInMeasure μ (fun k _ ↦ f k) atTop (fun _ ↦ (1 : ℝ)) := by
    rw [tendstoInMeasure_iff_measureReal_dist]
    intro δ hδ
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hf_lim (Metric.ball_mem_nhds 1 hδ)] with k hk
    have hnot : ¬(δ ≤ dist (f k) 1) := not_le.mpr (Metric.mem_ball.mp hk)
    simp [hnot]
  have hZ_div_se : TendstoInDistribution (fun k ω ↦ (θ_hat k ω - 0) / se k) atTop (id : ℝ → ℝ)
      (fun _ ↦ μ) (gaussianReal 0 1) := by
    have hdiv := Ch05.slutsky_div hZ_div_σ hf_prob one_ne_zero (fun _ ↦ aemeasurable_const)
    have hid : (fun ω : ℝ ↦ id ω / 1) = id := by
      ext z
      simp
    rw [hid] at hdiv
    refine hdiv.congr (fun k ↦ Eventually.of_forall fun ω ↦ ?_) EventuallyEq.rfl
    dsimp only [se, f, slrPredStdErr]
    rw [sub_zero, div_div, mul_comm σ]
  have hse_pos : ∀ᶠ k in atTop, 0 < se k := by
    filter_upwards [hx_pos] with k hk
    have hn_pos := pos_of_slrSxx_pos hk
    exact mul_pos hσ (Real.sqrt_pos.mpr (by positivity))
  have hσ_div : TendstoInMeasure μ (fun k ω ↦ σ_hat k ω / σ) atTop (fun _ ↦ (1 : ℝ)) := by
    have hdiv := Ch05.tendstoInProb_const_mul σ⁻¹
      (fun k ↦ (hσ_meas k).aestronglyMeasurable) hσ_cons
    rw [Ch05.TendstoInProb] at hdiv
    simpa only [div_eq_inv_mul, inv_mul_cancel₀ hσ.ne'] using hdiv
  have hratio : TendstoInMeasure μ (fun k ω ↦ se_hat k ω / se k) atTop (fun _ ↦ (1 : ℝ)) := by
    rw [tendstoInMeasure_iff_measureReal_dist] at hσ_div ⊢
    intro δ hδ
    refine (hσ_div δ hδ).congr' ?_
    filter_upwards [hx_pos] with k hk
    have hn_pos := pos_of_slrSxx_pos hk
    have hd_ne : √(1 + (n k : ℝ)⁻¹ + (x_star - sampleMeanVec (x k)) ^ 2 / slrSxx (x k)) ≠ 0 :=
      (Real.sqrt_pos.mpr (by positivity)).ne'
    congr 1
    ext ω
    simp [se_hat, se, slrPredStdErr, mul_div_mul_right _ _ hd_ne]
  have hnorm := isAsymptoticallyNormal_of_eventually_se_ratio hZ_div_se hse_pos hθ_meas
    hse_hat_meas hratio
  have hcov := normalCI_asymptotic_coverage_of_aemeasurable hα hnorm
    (tendsto_measureReal_le_zero_of_ratio_tendsto_one hse_pos hratio)
  refine hcov.congr (fun k ↦ ?_)
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, slrPredictionInterval, Ch06.normalConfidenceInterval, Set.mem_Ioo,
    θ_hat, se_hat]
  constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- **Asymptotic `1 - α` Prediction Interval Under the Linear Regression Model**
(Wasserman, Theorem 13.11):
under rowwise i.i.d. centered `L²` errors `ε k ω i` of variance `σ²` (`0 < σ`), `n k → ∞`,
`S_xx(x_k) → ∞`, `x̄_k² / S_xx(x_k) → 0`, `(x_* - x̄_k)² / S_xx(x_k) → 0`, and
`ε_* k ~ N(0, σ²)`, the plug-in normal prediction interval
`Ŷ_* k ± z_{α/2} σ̂_k √(1 + 1/n_k + (x_* - x̄_k)² / S_xx(x_k))` with `σ̂_k = √(RSS / (n_k - 2))`
achieves asymptotic coverage `1 - α`. -/
theorem slr_prediction_interval_asymptotic_coverage_of_model
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (n : ℕ → ℕ) (x : ∀ k, Fin (n k) → ℝ) (β₀ β₁ σ x_star : ℝ) (hσ : 0 < σ)
    (α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (ε : ∀ k, Ω → Fin (n k) → ℝ) (ε_star : ℕ → Ω → ℝ) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hn : Tendsto n atTop atTop)
    (hindep : ∀ k, iIndepFun (fun i ω ↦ ε k ω i) μ)
    (hε : ∀ k i, HasLaw (fun ω ↦ ε k ω i) ν μ)
    (hν_L2 : MemLp (id : ℝ → ℝ) 2 ν)
    (hν_zero : ∫ z : ℝ, z ∂ν = 0)
    (hν_var : Var[id; ν] = σ ^ 2)
    (hSxx : Tendsto (fun k ↦ slrSxx (x k)) atTop atTop)
    (hxbar_div : Tendsto (fun k ↦ (sampleMeanVec (x k)) ^ 2 / slrSxx (x k)) atTop (𝓝 0))
    (hlev_star : Tendsto (fun k ↦ (x_star - sampleMeanVec (x k)) ^ 2 / slrSxx (x k)) atTop (𝓝 0))
    (hε_star : ∀ k, HasLaw (ε_star k) (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))) μ) :
    let Y : ∀ k, Ω → Fin (n k) → ℝ := fun k ω i ↦ β₀ + β₁ * x k i + ε k ω i
    let Y_star : ℕ → Ω → ℝ := fun k ω ↦ β₀ + β₁ * x_star + ε_star k ω
    Tendsto (fun k ↦ μ.real {ω | Y_star k ω ∈
        slrPredictionInterval (slrPredHat (x k) (Y k ω) x_star)
          (slrPredStdErr (x k) √(slrSigmaSqHat (x k) (Y k ω)) x_star) α})
      atTop (𝓝 (1 - α)) := by
  intro Y Y_star
  have hx_pos : ∀ᶠ k in atTop, 0 < slrSxx (x k) := hSxx.eventually_gt_atTop 0
  have hmem : ∀ k i, MemLp (fun ω ↦ ε k ω i) 2 μ := fun k i ↦ (hε k i).memLp hν_L2
  have hzero : ∀ k i, μ[fun ω ↦ ε k ω i] = 0 := fun k i ↦ by
    simpa [hν_zero] using (hε k i).integral_eq
  have hcov : ∀ k i j, cov[fun ω ↦ ε k ω i, fun ω ↦ ε k ω j; μ] = if i = j then σ ^ 2 else 0 :=
    fun k i j ↦ by
      by_cases hij : i = j
      · subst hij
        simp only [ite_true]
        rw [covariance_self (hmem k i).aemeasurable, (hε k i).variance_eq, hν_var]
      · simp only [hij, ite_false]
        exact ((hindep k).indepFun hij).covariance_eq_zero (hmem k i) (hmem k j)
  have hols := slr_ols_weakly_consistent_of_model n x β₀ β₁ σ ε hn hmem hzero hcov hSxx hxbar_div
  have hσ_cons := slr_sqrt_sigmaSqHat_weakly_consistent n x β₀ β₁ σ hσ.le ε hn hx_pos hindep
    hε hν_L2 hν_zero hν_var
  have hb0_meas : ∀ k, AEMeasurable (fun ω ↦ slrBeta0 (x k) (Y k ω)) μ := fun k ↦
    slr_aemeasurable_beta0 (x k) (slr_aemeasurable_y (x k) β₀ β₁ fun i ↦ (hε k i).aemeasurable)
  have hb1_meas : ∀ k, AEMeasurable (fun ω ↦ slrBeta1 (x k) (Y k ω)) μ := fun k ↦
    slr_aemeasurable_beta1 (x k) (slr_aemeasurable_y (x k) β₀ β₁ fun i ↦ (hε k i).aemeasurable)
  have hσ_meas : ∀ k, AEMeasurable (fun ω ↦ √(slrSigmaSqHat (x k) (Y k ω))) μ := fun k ↦
    Real.continuous_sqrt.measurable.comp_aemeasurable
      ((slr_aemeasurable_rss (x k) (slr_aemeasurable_y (x k) β₀ β₁
        fun i ↦ (hε k i).aemeasurable)).div_const _)
  exact slr_prediction_interval_asymptotic_coverage n x β₀ β₁ σ x_star hσ α hα
    (fun k ω ↦ slrBeta0 (x k) (Y k ω)) (fun k ω ↦ slrBeta1 (x k) (Y k ω))
    (fun k ω ↦ √(slrSigmaSqHat (x k) (Y k ω))) ε_star hb0_meas hb1_meas hσ_meas
    hols.1 hols.2 hσ_cons hn (hSxx.eventually (eventually_gt_atTop 0)) hlev_star hε_star

end SLRAsymptotics

end SimpleLinearRegression

section MultipleRegressionAndGaussMarkov

open Matrix WithLp MeasureTheory ProbabilityTheory

/-- **Closed-Form Multiple OLS Estimator** (Wasserman, Theorem 13.13):
`β̂ = (Xᵀ X)⁻¹ Xᵀ Y`. -/
noncomputable def multipleOLS {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) : Fin p → ℝ :=
  (Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ y)

/-- **Existence and Uniqueness of the Multiple OLS Minimizer** (Wasserman, Theorem 13.13):
when `Xᵀ X` is invertible (symmetric positive definite), `multipleOLS X y` satisfies the normal
equations and uniquely minimizes `olsObjective X y`. -/
theorem multipleOLS_unique_minimizer {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (hpd : (Xᵀ * X).PosDef) (β : EuclideanSpace ℝ (Fin p)) :
    olsObjective X y (WithLp.toLp 2 (multipleOLS X y.ofLp)) ≤ olsObjective X y β ∧
      (olsObjective X y (WithLp.toLp 2 (multipleOLS X y.ofLp)) = olsObjective X y β ↔
        β = WithLp.toLp 2 (multipleOLS X y.ofLp)) := by
  let bhat : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (multipleOLS X y.ofLp)
  have hdet : IsUnit (Xᵀ * X).det := isUnit_iff_ne_zero.mpr hpd.det_pos.ne'
  have hmul : (Xᵀ * X) * (Xᵀ * X)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
  have hne : Xᵀ *ᵥ (X *ᵥ bhat.ofLp) = Xᵀ *ᵥ y.ofLp := by
    calc Xᵀ *ᵥ (X *ᵥ bhat.ofLp)
        = (Xᵀ * X) *ᵥ ((Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ y.ofLp)) := by
          dsimp [bhat, multipleOLS]
          rw [Matrix.mulVec_mulVec]
      _ = ((Xᵀ * X) * (Xᵀ * X)⁻¹) *ᵥ (Xᵀ *ᵥ y.ofLp) := by
          rw [Matrix.mulVec_mulVec]
      _ = Xᵀ *ᵥ y.ofLp := by rw [hmul, Matrix.one_mulVec]
  have hmin := (ols_minimizer_iff_normal_eq X y bhat).mpr hne
  refine ⟨hmin β, ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩⟩
  have hmin_β : ∀ γ, olsObjective X y β ≤ olsObjective X y γ := fun γ ↦
    le_trans heq.symm.le (hmin γ)
  have hne_β : Xᵀ *ᵥ (X *ᵥ β.ofLp) = Xᵀ *ᵥ y.ofLp :=
    (ols_minimizer_iff_normal_eq X y β).mp hmin_β
  have hzero : (Xᵀ * X) *ᵥ (β.ofLp - bhat.ofLp) = 0 := by
    rw [Matrix.mulVec_sub, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hne_β, hne, sub_self]
  have hq : (β.ofLp - bhat.ofLp) ⬝ᵥ ((Xᵀ * X) *ᵥ (β.ofLp - bhat.ofLp)) = 0 := by
    rw [hzero, dotProduct_zero]
  have hdiff0 : β.ofLp - bhat.ofLp = 0 := by
    by_contra hc
    exact (hpd.dotProduct_mulVec_pos hc).ne' hq
  exact WithLp.ofLp_injective 2 (sub_eq_zero.mp hdiff0)

/-- **Unbiasedness & Exact Covariance of Multiple OLS** (Wasserman, Theorem 13.13):
for `Y ω = X *ᵥ β + ε ω` with `𝔼[ε] = 0`, `Cov(ε) = σ² I_n`, and `Xᵀ X` positive definite:
`𝔼[β̂] = β` and `Cov(β̂) = σ² (Xᵀ X)⁻¹`. -/
theorem multipleOLS_mean_and_covMatrix {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (hpd : (Xᵀ * X).PosDef) (β : Fin p → ℝ) (σ : ℝ) {ε : Ω → Fin n → ℝ}
    (hmem : ∀ i, MemLp (fun ω ↦ ε ω i) 2 μ)
    (hzero : ∀ i, μ[fun ω ↦ ε ω i] = 0)
    (hcov : Ch14.rvCovMatrix μ ε = σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) :
    let Y : Ω → Fin n → ℝ := fun ω ↦ X *ᵥ β + ε ω
    Ch14.rvMeanVec μ (fun ω ↦ multipleOLS X (Y ω)) = β ∧
      Ch14.rvCovMatrix μ (fun ω ↦ multipleOLS X (Y ω)) = σ ^ 2 • (Xᵀ * X)⁻¹ := by
  intro Y
  have hdet : IsUnit (Xᵀ * X).det := isUnit_iff_ne_zero.mpr hpd.det_pos.ne'
  have hinv_l : (Xᵀ * X)⁻¹ * (Xᵀ * X) = 1 := Matrix.nonsing_inv_mul _ hdet
  have hinv_symm : (Xᵀ * X)⁻¹ᵀ = (Xᵀ * X)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_transpose]
  let A : Matrix (Fin p) (Fin n) ℝ := (Xᵀ * X)⁻¹ * Xᵀ
  have hlin : (fun ω ↦ multipleOLS X (Y ω)) = fun ω ↦ β + A *ᵥ ε ω := by
    have hβ : (Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ (X *ᵥ β)) = β := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, hinv_l, Matrix.one_mulVec]
    have hAe (e : Fin n → ℝ) : (Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ e) = A *ᵥ e := by
      rw [Matrix.mulVec_mulVec]
    ext ω j
    simp only [multipleOLS, Y, Matrix.mulVec_add, Pi.add_apply, hβ, hAe]
  have hlin_pt (ω : Ω) (j : Fin p) : multipleOLS X (Y ω) j = β j + (A *ᵥ ε ω) j :=
    congrFun (congrFun hlin ω) j
  have hint : ∀ i, Integrable (fun ω ↦ ε ω i) μ := fun i ↦ (hmem i).integrable one_le_two
  have hA_int : ∀ j, Integrable (fun ω ↦ (A *ᵥ ε ω) j) μ := by
    intro j
    simp only [Matrix.mulVec, dotProduct]
    exact integrable_finset_sum' fun i _ ↦ (hint i).const_mul _
  have hmean_e : Ch14.rvMeanVec μ ε = 0 := by
    ext i
    simp [Ch14.rvMeanVec, hzero i]
  refine ⟨?_, ?_⟩
  · ext j
    dsimp only [Ch14.rvMeanVec]
    simp_rw [hlin_pt]
    rw [integral_add (integrable_const (β j)) (hA_int j), integral_const, probReal_univ,
      smul_eq_mul, one_mul]
    have hAe : μ[fun ω ↦ (A *ᵥ ε ω) j] = (Ch14.rvMeanVec μ (fun ω ↦ A *ᵥ ε ω)) j := rfl
    rw [hAe, Ch14.expectation_mulVec_rv hint A, hmean_e, Matrix.mulVec_zero, Pi.zero_apply,
      add_zero]
  · have hcov_eq : Ch14.rvCovMatrix μ (fun ω ↦ multipleOLS X (Y ω)) =
        Ch14.rvCovMatrix μ (fun ω ↦ A *ᵥ ε ω) := by
      ext j k
      have hmem_Ae : ∀ l, MemLp (fun ω ↦ (A *ᵥ ε ω) l) 2 μ := fun l ↦ by
        simp only [Matrix.mulVec, dotProduct]
        exact memLp_finset_sum' fun i _ ↦ (hmem i).const_mul _
      have hint_Ae : ∀ l, Integrable (fun ω ↦ (A *ᵥ ε ω) l) μ :=
        fun l ↦ (hmem_Ae l).integrable one_le_two
      dsimp only [Ch14.rvCovMatrix, Matrix.of_apply]
      simp_rw [hlin_pt]
      rw [covariance_const_add_left (hint_Ae j) (β j),
        covariance_const_add_right (hint_Ae k) (β k)]
    rw [hcov_eq, Ch14.covMatrix_mulVec_rv hmem A, hcov]
    have hAT : Aᵀ = X * (Xᵀ * X)⁻¹ := by
      simp only [A, Matrix.transpose_mul, Matrix.transpose_transpose, hinv_symm]
    calc A * (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) * Aᵀ
        = σ ^ 2 • (A * (1 : Matrix (Fin n) (Fin n) ℝ) * Aᵀ) := by
          simp [Matrix.mul_smul, Matrix.smul_mul]
      _ = σ ^ 2 • (((Xᵀ * X)⁻¹ * Xᵀ) * (X * (Xᵀ * X)⁻¹)) := by rw [Matrix.mul_one, hAT]
      _ = σ ^ 2 • (((Xᵀ * X)⁻¹ * (Xᵀ * X)) * (Xᵀ * X)⁻¹) := by
          simp only [Matrix.mul_assoc]
      _ = σ ^ 2 • (Xᵀ * X)⁻¹ := by rw [hinv_l, Matrix.one_mul]

/-- **Gauss–Markov Theorem (OLS is BLUE)** (Wasserman, Chapter 13):
among all linear unbiased estimators `c ⬝ᵥ Y` of a linear functional `c₀ ⬝ᵥ β`
(characterized by `Xᵀ *ᵥ c = c₀`) under uncorrelated homoscedastic errors with `Xᵀ X` positive
definite, the OLS estimator `c₀ ⬝ᵥ multipleOLS X Y` has minimal variance. -/
theorem gauss_markov_blue {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (hpd : (Xᵀ * X).PosDef) (β c₀ : Fin p → ℝ) (w : Fin n → ℝ)
    (hunbiased : Xᵀ *ᵥ w = c₀) (σ : ℝ) {ε : Ω → Fin n → ℝ}
    (hmem : ∀ i, MemLp (fun ω ↦ ε ω i) 2 μ)
    (hcov : Ch14.rvCovMatrix μ ε = σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) :
    let Y : Ω → Fin n → ℝ := fun ω ↦ X *ᵥ β + ε ω
    Var[fun ω ↦ c₀ ⬝ᵥ multipleOLS X (Y ω); μ] ≤ Var[fun ω ↦ w ⬝ᵥ Y ω; μ] := by
  intro Y
  have hdet : IsUnit (Xᵀ * X).det := isUnit_iff_ne_zero.mpr hpd.det_pos.ne'
  have hinv_mul : (Xᵀ * X) * (Xᵀ * X)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
  have hinv_symm : (Xᵀ * X)⁻¹ᵀ = (Xᵀ * X)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_transpose]
  let w_ols : Fin n → ℝ := X *ᵥ ((Xᵀ * X)⁻¹ *ᵥ c₀)
  have hmem_dot (v : Fin n → ℝ) : MemLp (fun ω ↦ v ⬝ᵥ ε ω) 2 μ := by
    simp only [dotProduct]
    exact memLp_finset_sum' fun i _ ↦ (hmem i).const_mul (v i)
  have hvar_w : Var[fun ω ↦ w ⬝ᵥ Y ω; μ] = σ ^ 2 * (w ⬝ᵥ w) := by
    have hpt : (fun ω ↦ w ⬝ᵥ Y ω) = fun ω ↦ w ⬝ᵥ (X *ᵥ β) + w ⬝ᵥ ε ω := by
      ext ω
      simp [Y, dotProduct_add]
    rw [hpt, variance_const_add (hmem_dot w).aestronglyMeasurable,
      Ch14.variance_dotProduct_rv hmem w, hcov, smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul]
  have hvar_ols : Var[fun ω ↦ c₀ ⬝ᵥ multipleOLS X (Y ω); μ] = σ ^ 2 * (w_ols ⬝ᵥ w_ols) := by
    have heq : (fun ω ↦ c₀ ⬝ᵥ multipleOLS X (Y ω)) = fun ω ↦ w_ols ⬝ᵥ Y ω := by
      ext ω
      calc c₀ ⬝ᵥ ((Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ Y ω))
          = (c₀ ᵥ* (Xᵀ * X)⁻¹) ⬝ᵥ (Xᵀ *ᵥ Y ω) := dotProduct_mulVec _ _ _
        _ = ((Xᵀ * X)⁻¹ᵀ *ᵥ c₀) ⬝ᵥ (Xᵀ *ᵥ Y ω) := by rw [← Matrix.mulVec_transpose]
        _ = ((Xᵀ * X)⁻¹ *ᵥ c₀) ⬝ᵥ (Xᵀ *ᵥ Y ω) := by rw [hinv_symm]
        _ = (((Xᵀ * X)⁻¹ *ᵥ c₀) ᵥ* Xᵀ) ⬝ᵥ Y ω := dotProduct_mulVec _ _ _
        _ = (Xᵀᵀ *ᵥ ((Xᵀ * X)⁻¹ *ᵥ c₀)) ⬝ᵥ Y ω := by rw [← Matrix.mulVec_transpose]
        _ = w_ols ⬝ᵥ Y ω := by rw [Matrix.transpose_transpose]
    have hpt : (fun ω ↦ w_ols ⬝ᵥ Y ω) = fun ω ↦ w_ols ⬝ᵥ (X *ᵥ β) + w_ols ⬝ᵥ ε ω := by
      ext ω
      simp [Y, dotProduct_add]
    rw [heq, hpt, variance_const_add (hmem_dot w_ols).aestronglyMeasurable,
      Ch14.variance_dotProduct_rv hmem w_ols, hcov, smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul]
  have horth : (w - w_ols) ⬝ᵥ w_ols = 0 := by
    have hX_diff : Xᵀ *ᵥ (w - w_ols) = 0 := by
      rw [Matrix.mulVec_sub, hunbiased]
      dsimp only [w_ols]
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hinv_mul, Matrix.one_mulVec, sub_self]
    rw [show (w - w_ols) ⬝ᵥ w_ols = (w - w_ols) ⬝ᵥ (X *ᵥ ((Xᵀ * X)⁻¹ *ᵥ c₀)) from rfl,
      dotProduct_mulVec, ← mulVec_transpose, hX_diff, zero_dotProduct]
  have hpyth : w ⬝ᵥ w = w_ols ⬝ᵥ w_ols + (w - w_ols) ⬝ᵥ (w - w_ols) := by
    have hw : w = w_ols + (w - w_ols) := (add_sub_cancel w_ols w).symm
    conv_lhs => rw [hw]
    rw [dotProduct_add, add_dotProduct, add_dotProduct, dotProduct_comm w_ols (w - w_ols),
      horth]
    ring
  have hdiff_nn : 0 ≤ (w - w_ols) ⬝ᵥ (w - w_ols) :=
    Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  rw [hvar_ols, hvar_w, hpyth]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hdiff_nn) (sq_nonneg σ)

end MultipleRegressionAndGaussMarkov

section PredictionRiskAndOptimism

open MeasureTheory ProbabilityTheory

/-- **Exact Optimism Identity & Downward Bias of Training Error** (Wasserman, Theorem 13.15):
let `Y` be the training vector and `Y*` an independent copy with the same marginal means and
second moments, and let `Y_hat (Y)` be the fitted vector. Then
`𝔼[R_tr] - 𝔼[R_test] = -(2 / n) ∑ᵢ Cov(Ŷᵢ, Yᵢ)`.
Hence training error strictly underestimates prediction risk whenever `0 < ∑ᵢ Cov(Ŷᵢ, Yᵢ)`. -/
theorem training_error_optimism_and_bias {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n)
    (Y Y_star : Ω → Fin n → ℝ) (Y_hat : (Fin n → ℝ) → Fin n → ℝ)
    (hmem_Y : ∀ i, MemLp (fun ω ↦ Y ω i) 2 μ)
    (hmem_Ys : ∀ i, MemLp (fun ω ↦ Y_star ω i) 2 μ)
    (hmem_Yh : ∀ i, MemLp (fun ω ↦ Y_hat (Y ω) i) 2 μ)
    (hmean_eq : ∀ i, μ[fun ω ↦ Y_star ω i] = μ[fun ω ↦ Y ω i])
    (hmom2_eq : ∀ i, μ[fun ω ↦ Y_star ω i ^ 2] = μ[fun ω ↦ Y ω i ^ 2])
    (hindep : ∀ i, IndepFun (fun ω ↦ Y_hat (Y ω) i) (fun ω ↦ Y_star ω i) μ) :
    let R_tr : Ω → ℝ := fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, (Y_hat (Y ω) i - Y ω i) ^ 2
    let R_test : Ω → ℝ := fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, (Y_hat (Y ω) i - Y_star ω i) ^ 2
    (μ[R_tr] - μ[R_test] =
        -(2 / (n : ℝ)) * ∑ i : Fin n, cov[fun ω ↦ Y_hat (Y ω) i, fun ω ↦ Y ω i; μ]) ∧
      ((0 < ∑ i : Fin n, cov[fun ω ↦ Y_hat (Y ω) i, fun ω ↦ Y ω i; μ]) → μ[R_tr] < μ[R_test]) := by
  intro R_tr R_test
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hterm_tr : ∀ i : Fin n, Integrable (fun ω ↦ (Y_hat (Y ω) i - Y ω i) ^ 2) μ := fun i ↦
    ((hmem_Yh i).sub (hmem_Y i)).integrable_sq
  have hterm_te : ∀ i : Fin n, Integrable (fun ω ↦ (Y_hat (Y ω) i - Y_star ω i) ^ 2) μ :=
    fun i ↦ ((hmem_Yh i).sub (hmem_Ys i)).integrable_sq
  have hterm_eq : ∀ i : Fin n,
      μ[fun ω ↦ (Y_hat (Y ω) i - Y ω i) ^ 2] - μ[fun ω ↦ (Y_hat (Y ω) i - Y_star ω i) ^ 2] =
        -(2 : ℝ) * cov[fun ω ↦ Y_hat (Y ω) i, fun ω ↦ Y ω i; μ] := by
    intro i
    have hYh_sq : Integrable (fun ω ↦ Y_hat (Y ω) i ^ 2) μ := (hmem_Yh i).integrable_sq
    have hY_sq : Integrable (fun ω ↦ Y ω i ^ 2) μ := (hmem_Y i).integrable_sq
    have hYs_sq : Integrable (fun ω ↦ Y_star ω i ^ 2) μ := (hmem_Ys i).integrable_sq
    have hcross_Y : Integrable (fun ω ↦ 2 * (Y_hat (Y ω) i * Y ω i)) μ :=
      (integrable_mul' (hmem_Yh i) (hmem_Y i)).const_mul 2
    have hcross_Ys : Integrable (fun ω ↦ 2 * (Y_hat (Y ω) i * Y_star ω i)) μ :=
      (integrable_mul' (hmem_Yh i) (hmem_Ys i)).const_mul 2
    have hYh_Y_sq : Integrable (fun ω ↦ Y_hat (Y ω) i ^ 2 + Y ω i ^ 2) μ := hYh_sq.add hY_sq
    have hYh_Ys_sq : Integrable (fun ω ↦ Y_hat (Y ω) i ^ 2 + Y_star ω i ^ 2) μ :=
      hYh_sq.add hYs_sq
    have hexp_tr (ω : Ω) : (Y_hat (Y ω) i - Y ω i) ^ 2 =
        (Y_hat (Y ω) i ^ 2 + Y ω i ^ 2) - 2 * (Y_hat (Y ω) i * Y ω i) := by ring
    have hexp_te (ω : Ω) : (Y_hat (Y ω) i - Y_star ω i) ^ 2 =
        (Y_hat (Y ω) i ^ 2 + Y_star ω i ^ 2) - 2 * (Y_hat (Y ω) i * Y_star ω i) := by ring
    simp_rw [hexp_tr, hexp_te]
    rw [integral_sub hYh_Y_sq hcross_Y,
      integral_sub hYh_Ys_sq hcross_Ys,
      integral_add hYh_sq hY_sq, integral_add hYh_sq hYs_sq, hmom2_eq i,
      integral_const_mul, integral_const_mul]
    have hc_ys : μ[fun ω ↦ Y_hat (Y ω) i * Y_star ω i] =
        μ[fun ω ↦ Y_hat (Y ω) i] * μ[fun ω ↦ Y_star ω i] := by
      have hcov0 := (hindep i).covariance_eq_zero (hmem_Yh i) (hmem_Ys i)
      rw [Ch03.covariance_eq_sub (hmem_Yh i) (hmem_Ys i), sub_eq_zero] at hcov0
      exact hcov0
    rw [hc_ys, hmean_eq i, Ch03.covariance_eq_sub (hmem_Yh i) (hmem_Y i)]
    ring
  have hdiff : μ[R_tr] - μ[R_test] =
      -(2 / (n : ℝ)) * ∑ i : Fin n, cov[fun ω ↦ Y_hat (Y ω) i, fun ω ↦ Y ω i; μ] := by
    simp only [R_tr, R_test, integral_const_mul]
    rw [integral_finset_sum' fun i _ ↦ hterm_tr i,
      integral_finset_sum' fun i _ ↦ hterm_te i, ← mul_sub, ← Finset.sum_sub_distrib]
    simp_rw [hterm_eq, ← Finset.mul_sum]
    ring
  refine ⟨hdiff, fun hpos ↦ ?_⟩
  have hneg : -(2 / (n : ℝ)) * ∑ i : Fin n, cov[fun ω ↦ Y_hat (Y ω) i, fun ω ↦ Y ω i; μ] < 0 :=
    mul_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) hpos
  linarith

/-- **Mallows' `C_p` / Gaussian AIC Risk Estimator** (Wasserman, Theorem 13.18):
for a linear smoother `Ŷ(y) = L *ᵥ y` with effective degrees of freedom `L.trace`,
`C_p(y) = n⁻¹ ∑ᵢ ((L *ᵥ y)ᵢ - yᵢ)² + 2 σ² L.trace / n`. -/
noncomputable def linearSmootherCp {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ)
    (σ : ℝ) (y : Fin n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, ((L *ᵥ y) i - y i) ^ 2 + 2 * σ ^ 2 * L.trace / n

/-- **Exact Unbiasedness of Mallows' `C_p` / Gaussian AIC** (Wasserman, Theorem 13.18):
for any linear smoother `Ŷ(y) = L *ᵥ y` applied to `Y` with covariance `Cov(Y) = σ² I_n`:
1. `∑ᵢ Cov((L *ᵥ Y)ᵢ, Yᵢ) = σ² * L.trace`;
2. for an independent copy `Y*` with the same marginal means and second moments,
   `𝔼[linearSmootherCp L σ Y] = 𝔼[R_test]`. -/
theorem linearSmoother_cp_unbiased {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n) (L : Matrix (Fin n) (Fin n) ℝ)
    (σ : ℝ) (Y Y_star : Ω → Fin n → ℝ)
    (hmem_Y : ∀ i, MemLp (fun ω ↦ Y ω i) 2 μ)
    (hmem_Ys : ∀ i, MemLp (fun ω ↦ Y_star ω i) 2 μ)
    (hcov : Ch14.rvCovMatrix μ Y = σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))
    (hmean_eq : ∀ i, μ[fun ω ↦ Y_star ω i] = μ[fun ω ↦ Y ω i])
    (hmom2_eq : ∀ i, μ[fun ω ↦ Y_star ω i ^ 2] = μ[fun ω ↦ Y ω i ^ 2])
    (hindep : ∀ i, IndepFun (fun ω ↦ (L *ᵥ Y ω) i) (fun ω ↦ Y_star ω i) μ) :
    let R_test : Ω → ℝ := fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ((L *ᵥ Y ω) i - Y_star ω i) ^ 2
    (∑ i : Fin n, cov[fun ω ↦ (L *ᵥ Y ω) i, fun ω ↦ Y ω i; μ] = σ ^ 2 * L.trace) ∧
      (μ[fun ω ↦ linearSmootherCp L σ (Y ω)] = μ[R_test]) := by
  intro R_test
  have hint_Y : ∀ i, Integrable (fun ω ↦ Y ω i) μ := fun i ↦ (hmem_Y i).integrable one_le_two
  have hmem_LY : ∀ i, MemLp (fun ω ↦ (L *ᵥ Y ω) i) 2 μ := fun i ↦ by
    simp only [Matrix.mulVec, dotProduct]
    exact memLp_finset_sum' fun j _ ↦ (hmem_Y j).const_mul _
  have hcov_ij : ∀ j i : Fin n,
      cov[fun ω ↦ Y ω j, fun ω ↦ Y ω i; μ] = if j = i then σ ^ 2 else 0 := by
    intro j i
    have h := congrFun (congrFun hcov j) i
    simpa [Ch14.rvCovMatrix, Matrix.one_apply] using h
  have hsum_cov : ∑ i : Fin n, cov[fun ω ↦ (L *ᵥ Y ω) i, fun ω ↦ Y ω i; μ] =
      σ ^ 2 * L.trace := by
    have hterm : ∀ i : Fin n,
        cov[fun ω ↦ (L *ᵥ Y ω) i, fun ω ↦ Y ω i; μ] = L i i * σ ^ 2 := by
      intro i
      rw [Ch03.covariance_eq_sub (hmem_LY i) (hmem_Y i)]
      have hmul_pt : (fun ω ↦ (L *ᵥ Y ω) i * Y ω i) =
          fun ω ↦ ∑ j : Fin n, L i j * (Y ω j * Y ω i) := by
        ext ω
        simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      have hL_pt : (fun ω ↦ (L *ᵥ Y ω) i) = fun ω ↦ ∑ j : Fin n, L i j * Y ω j := rfl
      rw [hmul_pt, integral_finset_sum' fun j _ ↦
          (integrable_mul' (hmem_Y j) (hmem_Y i)).const_mul _]
      conv_lhs =>
        rw [hL_pt, integral_finset_sum' fun j _ ↦ (hint_Y j).const_mul _]
      simp_rw [integral_const_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
      have hstep : ∀ j : Fin n,
          L i j * μ[fun ω ↦ Y ω j * Y ω i] - L i j * μ[fun ω ↦ Y ω j] * μ[fun ω ↦ Y ω i] =
            L i j * cov[fun ω ↦ Y ω j, fun ω ↦ Y ω i; μ] := fun j ↦ by
        rw [Ch03.covariance_eq_sub (hmem_Y j) (hmem_Y i)]
        ring
      simp only [hstep, hcov_ij, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp_rw [hterm, ← Finset.sum_mul, Matrix.trace, Matrix.diag]
    ring
  have hopt := (training_error_optimism_and_bias hn Y Y_star (fun y ↦ L *ᵥ y)
    hmem_Y hmem_Ys hmem_LY hmean_eq hmom2_eq hindep).1
  have hint_tr : Integrable (fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ((L *ᵥ Y ω) i - Y ω i) ^ 2) μ := by
    refine (integrable_finset_sum' fun i _ ↦ ?_).const_mul _
    exact ((hmem_LY i).sub (hmem_Y i)).integrable_sq
  refine ⟨hsum_cov, ?_⟩
  simp only [linearSmootherCp]
  rw [integral_add hint_tr (integrable_const _), integral_const, probReal_univ,
    smul_eq_mul, one_mul]
  dsimp only [R_test] at hopt ⊢
  rw [hsum_cov,
    show -(2 / (n : ℝ)) * (σ ^ 2 * L.trace) = -(2 * σ ^ 2 * L.trace / (n : ℝ)) by ring] at hopt
  linarith

end PredictionRiskAndOptimism

section FidelityExtensions

open MeasureTheory ProbabilityTheory Filter
open scoped Topology MatrixOrder RealInnerProductSpace NNReal

/-! ### Ref 13.1 & Ref 13.8: Random-Design Simple Linear Regression Model & Conditional Moments -/

/-- **Random-Design Simple Linear Regression Model** (Wasserman, Definition 13.1):
`Y_i = β₀ + β₁ X_i + ε_i` where `σ ≥ 0`, `X` is measurable, each residual `ε_i ∈ L²(μ)`,
`𝔼[ε_i | X] = 0` a.s., and `𝔼[ε_i ε_j | X] = σ² δ_{ij}` a.s. -/
structure IsSimpleLinearRegression {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {n : ℕ}
    (X Y : Ω → Fin n → ℝ) (β₀ β₁ σ : ℝ) : Prop where
  hσ : 0 ≤ σ
  hX_meas : ∀ i, Measurable (fun ω ↦ X ω i)
  hε_L2 : ∀ i, MemLp (fun ω ↦ Y ω i - (β₀ + β₁ * X ω i)) 2 μ
  hcond_mean : ∀ i,
    μ[fun ω ↦ Y ω i - (β₀ + β₁ * X ω i) | MeasurableSpace.comap X inferInstance] =ᵐ[μ] 0
  hcond_cov : ∀ i j,
    μ[fun ω ↦ (Y ω i - (β₀ + β₁ * X ω i)) * (Y ω j - (β₀ + β₁ * X ω j)) |
      MeasurableSpace.comap X inferInstance] =ᵐ[μ] fun _ ↦ if i = j then σ ^ 2 else 0

/-- Under `IsSimpleLinearRegression`, the regression function satisfies
`𝔼[Y_i | X] = β₀ + β₁ X_i` a.s. (Wasserman, Definition 13.1). -/
theorem IsSimpleLinearRegression.condExp_response {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} {X Y : Ω → Fin n → ℝ} {β₀ β₁ σ : ℝ}
    (hslr : IsSimpleLinearRegression μ X Y β₀ β₁ σ)
    (hX_int : ∀ i, Integrable (fun ω ↦ X ω i) μ) (i : Fin n) :
    μ[fun ω ↦ Y ω i | MeasurableSpace.comap X inferInstance] =ᵐ[μ]
      fun ω ↦ β₀ + β₁ * X ω i := by
  have hmX : MeasurableSpace.comap X inferInstance ≤ _ :=
    (measurable_pi_iff.mpr hslr.hX_meas).comap_le
  have hm_reg : Measurable[MeasurableSpace.comap X inferInstance] (fun ω ↦ β₀ + β₁ * X ω i) :=
    measurable_const.add (measurable_const.mul ((measurable_pi_apply i).comp (comap_measurable X)))
  have hint_reg : Integrable (fun ω ↦ β₀ + β₁ * X ω i) μ :=
    (integrable_const β₀).add ((hX_int i).const_mul β₁)
  have hint_ε : Integrable (fun ω ↦ Y ω i - (β₀ + β₁ * X ω i)) μ :=
    (hslr.hε_L2 i).integrable one_le_two
  have hsplit : (fun ω ↦ Y ω i) = (fun ω ↦ β₀ + β₁ * X ω i) +
      fun ω ↦ Y ω i - (β₀ + β₁ * X ω i) := by
    ext ω
    change Y ω i = (β₀ + β₁ * X ω i) + (Y ω i - (β₀ + β₁ * X ω i))
    ring
  rw [hsplit]
  refine (condExp_add hint_reg hint_ε (MeasurableSpace.comap X inferInstance)).trans ?_
  have h1 : μ[fun ω ↦ β₀ + β₁ * X ω i | MeasurableSpace.comap X inferInstance] =ᵐ[μ]
      fun ω ↦ β₀ + β₁ * X ω i :=
    .of_forall (congrFun (condExp_of_stronglyMeasurable hmX hm_reg.stronglyMeasurable hint_reg))
  filter_upwards [h1, hslr.hcond_mean i] with ω hω1 hω2
  simp only [Pi.add_apply, Pi.zero_apply] at hω1 hω2 ⊢
  rw [hω1, hω2, add_zero]

/-- `IsSimpleLinearRegression` implies the unconditional zero-mean and uncorrelated homoscedastic
error moment conditions `𝔼[ε_i] = 0` and `Cov(ε_i, ε_j) = σ² δ_{ij}`. -/
theorem IsSimpleLinearRegression.unconditional_moments {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} {X Y : Ω → Fin n → ℝ} {β₀ β₁ σ : ℝ}
    (hslr : IsSimpleLinearRegression μ X Y β₀ β₁ σ) :
    let ε : Ω → Fin n → ℝ := fun ω i ↦ Y ω i - (β₀ + β₁ * X ω i)
    (∀ i, μ[fun ω ↦ ε ω i] = 0) ∧
      ∀ i j, cov[fun ω ↦ ε ω i, fun ω ↦ ε ω j; μ] = if i = j then σ ^ 2 else 0 := by
  intro ε
  have hmX : MeasurableSpace.comap X inferInstance ≤ _ :=
    (measurable_pi_iff.mpr hslr.hX_meas).comap_le
  have hmean : ∀ i, μ[fun ω ↦ ε ω i] = 0 := fun i ↦ by
    rw [← integral_condExp hmX, integral_congr_ae (hslr.hcond_mean i)]
    simp
  refine ⟨hmean, fun i j ↦ ?_⟩
  rw [Ch03.covariance_eq_sub (hslr.hε_L2 i) (hslr.hε_L2 j), hmean i, hmean j, mul_zero, sub_zero,
    ← integral_condExp hmX, integral_congr_ae (hslr.hcond_cov i j), integral_const,
    probReal_univ, smul_eq_mul, one_mul]

/-- Fixed deterministic design `x` embeds cleanly into `IsSimpleLinearRegression`
with trivial covariate `σ`-algebra `⊥`. -/
theorem IsSimpleLinearRegression.of_fixedDesign {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} (x : Fin n → ℝ) (β₀ β₁ σ : ℝ)
    (hσ : 0 ≤ σ) {ε : Ω → Fin n → ℝ}
    (hmem : ∀ i, MemLp (fun ω ↦ ε ω i) 2 μ)
    (hzero : ∀ i, μ[fun ω ↦ ε ω i] = 0)
    (hcov : ∀ i j, cov[fun ω ↦ ε ω i, fun ω ↦ ε ω j; μ] = if i = j then σ ^ 2 else 0) :
    IsSimpleLinearRegression μ (fun _ ↦ x) (fun ω i ↦ β₀ + β₁ * x i + ε ω i) β₀ β₁ σ := by
  have heq_ε : ∀ i, (fun ω ↦ (β₀ + β₁ * x i + ε ω i) - (β₀ + β₁ * x i)) = fun ω ↦ ε ω i :=
    fun i ↦ by ext ω; ring
  have heq_prod : ∀ i j, (fun ω ↦ ((β₀ + β₁ * x i + ε ω i) - (β₀ + β₁ * x i)) *
      ((β₀ + β₁ * x j + ε ω j) - (β₀ + β₁ * x j))) = fun ω ↦ ε ω i * ε ω j := fun i j ↦ by
    ext ω; ring
  refine ⟨hσ, fun _ ↦ measurable_const, fun i ↦ ?_, fun i ↦ ?_, fun i j ↦ ?_⟩
  · simpa only [heq_ε i] using hmem i
  · rw [heq_ε i, MeasurableSpace.comap_const, condExp_bot, hzero i]
    exact .of_forall fun _ ↦ rfl
  · rw [heq_prod i j, MeasurableSpace.comap_const, condExp_bot]
    refine .of_forall fun _ ↦ ?_
    have hc := hcov i j
    rw [Ch03.covariance_eq_sub (hmem i) (hmem j), hzero i, hzero j, mul_zero, sub_zero] at hc
    exact hc

/-- **Plug-In Estimated Standard Error for Simple OLS Intercept `β̂₀`**
(Wasserman, Theorem 13.8): `slrBeta0StdErr x √(slrSigmaSqHat x y)`. -/
noncomputable def slrBeta0StdErrHat {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  slrBeta0StdErr x (Real.sqrt (slrSigmaSqHat x y))

/-- **Plug-In Estimated Standard Error for Simple OLS Slope `β̂₁`**
(Wasserman, Theorem 13.8): `slrBeta1StdErr x √(slrSigmaSqHat x y)`. -/
noncomputable def slrBeta1StdErrHat {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  slrBeta1StdErr x (Real.sqrt (slrSigmaSqHat x y))

/-- **2 × 2 Covariance Matrix of `(β̂₀, β̂₁)`** (Wasserman, Theorem 13.8):
exact matrix form matching `slr_ols_mean_and_cov`. -/
theorem slr_ols_covMatrix {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (x : Fin n → ℝ) (hx : 0 < slrSxx x)
    (β₀ β₁ σ : ℝ) {ε : Ω → Fin n → ℝ}
    (hmem : ∀ i, MemLp (fun ω ↦ ε ω i) 2 μ)
    (hzero : ∀ i, μ[fun ω ↦ ε ω i] = 0)
    (hcov : ∀ i j, cov[fun ω ↦ ε ω i, fun ω ↦ ε ω j; μ] = if i = j then σ ^ 2 else 0) :
    let Y : Ω → Fin n → ℝ := fun ω i ↦ β₀ + β₁ * x i + ε ω i
    Ch14.rvCovMatrix μ (fun ω ↦ ![slrBeta0 x (Y ω), slrBeta1 x (Y ω)]) =
      σ ^ 2 • ![![(n : ℝ)⁻¹ + (sampleMeanVec x) ^ 2 / slrSxx x, -(sampleMeanVec x) / slrSxx x],
        ![-(sampleMeanVec x) / slrSxx x, (slrSxx x)⁻¹]] := by
  intro Y
  have hmc := (slr_ols_mean_and_cov x hx β₀ β₁ σ hmem hzero hcov).2
  have hmeas_b1 : AEMeasurable (fun ω ↦ slrBeta1 x (Y ω)) μ := by
    have heq : (fun ω ↦ slrBeta1 x (Y ω)) = fun ω ↦ β₁ +
        ∑ i : Fin n, ((x i - sampleMeanVec x) / slrSxx x) * ε ω i := funext fun ω ↦
      slrBeta1_eq_beta_add_sum x hx β₀ β₁ (ε ω)
    rw [heq]
    exact (Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
      (hmem i).aemeasurable.const_mul _).const_add _
  have hmeas_b0 : AEMeasurable (fun ω ↦ slrBeta0 x (Y ω)) μ := by
    have heq : (fun ω ↦ slrBeta0 x (Y ω)) = fun ω ↦ β₀ + ∑ i : Fin n,
        ((n : ℝ)⁻¹ - sampleMeanVec x * ((x i - sampleMeanVec x) / slrSxx x)) * ε ω i :=
      funext fun ω ↦ slrBeta0_eq_beta_add_sum x hx β₀ β₁ (ε ω)
    rw [heq]
    exact (Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
      (hmem i).aemeasurable.const_mul _).const_add _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Ch14.rvCovMatrix, Matrix.of_apply]
  · change cov[fun ω ↦ slrBeta0 x (Y ω), fun ω ↦ slrBeta0 x (Y ω); μ] =
      σ ^ 2 * ((n : ℝ)⁻¹ + (sampleMeanVec x) ^ 2 / slrSxx x)
    rw [covariance_self hmeas_b0, hmc.2.1]
  · change cov[fun ω ↦ slrBeta0 x (Y ω), fun ω ↦ slrBeta1 x (Y ω); μ] =
      σ ^ 2 * (-(sampleMeanVec x) / slrSxx x)
    rw [hmc.2.2]
    ring
  · change cov[fun ω ↦ slrBeta1 x (Y ω), fun ω ↦ slrBeta0 x (Y ω); μ] =
      σ ^ 2 * (-(sampleMeanVec x) / slrSxx x)
    rw [covariance_comm, hmc.2.2]
    ring
  · change cov[fun ω ↦ slrBeta1 x (Y ω), fun ω ↦ slrBeta1 x (Y ω); μ] =
      σ ^ 2 * (slrSxx x)⁻¹
    rw [covariance_self hmeas_b1, hmc.1]
    ring

private lemma slr_weight1_measurable {n : ℕ} (i : Fin n) :
    Measurable fun x : Fin n → ℝ ↦ (x i - sampleMeanVec x) / slrSxx x := by
  have hmean : Measurable (sampleMeanVec (n := n)) :=
    measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦ measurable_pi_apply j)
  have hsxx : Measurable (slrSxx (n := n)) :=
    Finset.measurable_sum Finset.univ fun j _ ↦ ((measurable_pi_apply j).sub hmean).pow_const 2
  exact ((measurable_pi_apply i).sub hmean).div hsxx

private lemma slr_weight0_measurable {n : ℕ} (i : Fin n) :
    Measurable fun x : Fin n → ℝ ↦
      (n : ℝ)⁻¹ - sampleMeanVec x * ((x i - sampleMeanVec x) / slrSxx x) := by
  have hmean : Measurable (sampleMeanVec (n := n)) :=
    measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦ measurable_pi_apply j)
  exact measurable_const.sub (hmean.mul (slr_weight1_measurable i))

/-- **Random-Design Conditional Mean and Conditional Covariance of Simple OLS**
(Wasserman, Theorem 13.8): under `IsSimpleLinearRegression μ X Y β₀ β₁ σ` with
`0 < slrSxx (X ω)` a.s. and square-integrable weighted errors `wₖ(X) εᵢ ∈ L²(μ)`,
`𝔼[β̂ | X] = (β₀, β₁)` a.s., `𝔼[(β̂₁ - β₁)² | X] = σ² / S_xx(X)` a.s.,
`𝔼[(β̂₀ - β₀)² | X] = σ² (n⁻¹ + X̄² / S_xx(X))` a.s., and
`𝔼[(β̂₀ - β₀)(β̂₁ - β₁) | X] = -X̄ σ² / S_xx(X)` a.s. -/
theorem slr_ols_condMean_and_condCov {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {X Y : Ω → Fin n → ℝ} {β₀ β₁ σ : ℝ}
    (hslr : IsSimpleLinearRegression μ X Y β₀ β₁ σ)
    (hx_pos : ∀ᵐ ω ∂μ, 0 < slrSxx (X ω))
    (hmem_w0 : ∀ i, MemLp (fun ω ↦
      ((n : ℝ)⁻¹ - sampleMeanVec (X ω) * ((X ω i - sampleMeanVec (X ω)) / slrSxx (X ω))) *
        (Y ω i - (β₀ + β₁ * X ω i))) 2 μ)
    (hmem_w1 : ∀ i, MemLp (fun ω ↦
      ((X ω i - sampleMeanVec (X ω)) / slrSxx (X ω)) * (Y ω i - (β₀ + β₁ * X ω i))) 2 μ) :
    (μ[fun ω ↦ slrBeta1 (X ω) (Y ω) | MeasurableSpace.comap X inferInstance] =ᵐ[μ] fun _ ↦ β₁) ∧
      (μ[fun ω ↦ slrBeta0 (X ω) (Y ω) | MeasurableSpace.comap X inferInstance] =ᵐ[μ]
        fun _ ↦ β₀) ∧
      (μ[fun ω ↦ (slrBeta1 (X ω) (Y ω) - β₁) ^ 2 | MeasurableSpace.comap X inferInstance] =ᵐ[μ]
        fun ω ↦ σ ^ 2 / slrSxx (X ω)) ∧
      (μ[fun ω ↦ (slrBeta0 (X ω) (Y ω) - β₀) ^ 2 | MeasurableSpace.comap X inferInstance] =ᵐ[μ]
        fun ω ↦ σ ^ 2 * ((n : ℝ)⁻¹ + (sampleMeanVec (X ω)) ^ 2 / slrSxx (X ω))) ∧
      (μ[fun ω ↦ (slrBeta0 (X ω) (Y ω) - β₀) * (slrBeta1 (X ω) (Y ω) - β₁) |
        MeasurableSpace.comap X inferInstance] =ᵐ[μ]
        fun ω ↦ -(sampleMeanVec (X ω)) * σ ^ 2 / slrSxx (X ω)) := by
  have hmX : MeasurableSpace.comap X inferInstance ≤ _ :=
    (measurable_pi_iff.mpr hslr.hX_meas).comap_le
  let ε : Ω → Fin n → ℝ := fun ω i ↦ Y ω i - (β₀ + β₁ * X ω i)
  let w₁ : Ω → Fin n → ℝ := fun ω i ↦ (X ω i - sampleMeanVec (X ω)) / slrSxx (X ω)
  let w₀ : Ω → Fin n → ℝ := fun ω i ↦ (n : ℝ)⁻¹ - sampleMeanVec (X ω) * w₁ ω i
  have hw₁_sm : ∀ i, StronglyMeasurable[MeasurableSpace.comap X inferInstance] (fun ω ↦ w₁ ω i) :=
    fun i ↦ ((slr_weight1_measurable i).comp (comap_measurable X)).stronglyMeasurable
  have hw₀_sm : ∀ i, StronglyMeasurable[MeasurableSpace.comap X inferInstance] (fun ω ↦ w₀ ω i) :=
    fun i ↦ ((slr_weight0_measurable i).comp (comap_measurable X)).stronglyMeasurable
  have hε_int : ∀ i, Integrable (fun ω ↦ ε ω i) μ := fun i ↦
    (hslr.hε_L2 i).integrable one_le_two
  have hε_prod_int : ∀ i j, Integrable (fun ω ↦ ε ω i * ε ω j) μ := fun i j ↦
    (hslr.hε_L2 i).integrable_mul (hslr.hε_L2 j)
  have hb1_eq (ω : Ω) (hx : 0 < slrSxx (X ω)) :
      slrBeta1 (X ω) (Y ω) = β₁ + ∑ i : Fin n, w₁ ω i * ε ω i := by
    have hy : Y ω = fun i ↦ β₀ + β₁ * X ω i + ε ω i := by
      ext i; simp only [ε]; ring
    rw [hy, slrBeta1_linear (X ω) hx]
    congr 1
    simp only [slrBeta1, slrSxy_eq_sum_dev_mul (pos_of_slrSxx_pos hx), w₁, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hb0_eq (ω : Ω) (hx : 0 < slrSxx (X ω)) :
      slrBeta0 (X ω) (Y ω) = β₀ + ∑ i : Fin n, w₀ ω i * ε ω i := by
    have hy : Y ω = fun i ↦ β₀ + β₁ * X ω i + ε ω i := by
      ext i; simp only [ε]; ring
    rw [hy, slrBeta0_linear (X ω) hx]
    congr 1
    simp only [slrBeta0, sampleMeanVec, slrBeta1,
      slrSxy_eq_sum_dev_mul (pos_of_slrSxx_pos hx), w₀, w₁]
    rw [Finset.sum_div, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hw1ε_cond : ∀ i,
      μ[fun ω ↦ w₁ ω i * ε ω i | MeasurableSpace.comap X inferInstance] =ᵐ[μ] 0 := fun i ↦ by
    have hp := condExp_mul_of_stronglyMeasurable_left (hw₁_sm i)
      ((hmem_w1 i).integrable one_le_two) (hε_int i)
    filter_upwards [hp, hslr.hcond_mean i] with ω hω1 hω2
    simp only [Pi.mul_apply, Pi.zero_apply] at hω1 hω2 ⊢
    exact (hω1.trans (congrArg (w₁ ω i * ·) hω2)).trans (mul_zero _)
  have hw0ε_cond : ∀ i,
      μ[fun ω ↦ w₀ ω i * ε ω i | MeasurableSpace.comap X inferInstance] =ᵐ[μ] 0 := fun i ↦ by
    have hp := condExp_mul_of_stronglyMeasurable_left (hw₀_sm i)
      ((hmem_w0 i).integrable one_le_two) (hε_int i)
    filter_upwards [hp, hslr.hcond_mean i] with ω hω1 hω2
    simp only [Pi.mul_apply, Pi.zero_apply] at hω1 hω2 ⊢
    exact (hω1.trans (congrArg (w₀ ω i * ·) hω2)).trans (mul_zero _)
  have hw1_sum_cond :
      μ[fun ω ↦ ∑ i : Fin n, w₁ ω i * ε ω i | MeasurableSpace.comap X inferInstance] =ᵐ[μ]
        0 := by
    have hc := condExp_finsetSum (s := Finset.univ)
      (fun i _ ↦ (hmem_w1 i).integrable one_le_two) (MeasurableSpace.comap X inferInstance)
    have hall : ∀ᵐ ω ∂μ, ∀ i ∈ (Finset.univ : Finset (Fin n)),
        μ[fun ω' ↦ w₁ ω' i * ε ω' i | MeasurableSpace.comap X inferInstance] ω = 0 :=
      (ae_ball_iff Finset.univ.countable_toSet).mpr fun i _ ↦ hw1ε_cond i
    filter_upwards [hc, hall] with ω hωc hωa
    simp only [Finset.sum_apply, Pi.zero_apply] at hωc ⊢
    have hfun : (fun ω' ↦ ∑ i : Fin n, w₁ ω' i * ε ω' i) =
        ∑ i : Fin n, fun ω' ↦ w₁ ω' i * ε ω' i :=
      funext fun ω' ↦ by simp only [Finset.sum_apply]
    rw [hfun]
    exact hωc.trans (Finset.sum_eq_zero fun i hi ↦ hωa i hi)
  have hw0_sum_cond :
      μ[fun ω ↦ ∑ i : Fin n, w₀ ω i * ε ω i | MeasurableSpace.comap X inferInstance] =ᵐ[μ]
        0 := by
    have hc := condExp_finsetSum (s := Finset.univ)
      (fun i _ ↦ (hmem_w0 i).integrable one_le_two) (MeasurableSpace.comap X inferInstance)
    have hall : ∀ᵐ ω ∂μ, ∀ i ∈ (Finset.univ : Finset (Fin n)),
        μ[fun ω' ↦ w₀ ω' i * ε ω' i | MeasurableSpace.comap X inferInstance] ω = 0 :=
      (ae_ball_iff Finset.univ.countable_toSet).mpr fun i _ ↦ hw0ε_cond i
    filter_upwards [hc, hall] with ω hωc hωa
    simp only [Finset.sum_apply, Pi.zero_apply] at hωc ⊢
    have hfun : (fun ω' ↦ ∑ i : Fin n, w₀ ω' i * ε ω' i) =
        ∑ i : Fin n, fun ω' ↦ w₀ ω' i * ε ω' i :=
      funext fun ω' ↦ by simp only [Finset.sum_apply]
    rw [hfun]
    exact hωc.trans (Finset.sum_eq_zero fun i hi ↦ hωa i hi)
  have hsum_w1 (ω : Ω) (hx : 0 < slrSxx (X ω)) : ∑ i : Fin n, w₁ ω i = 0 := by
    simp only [w₁, ← Finset.sum_div, sum_sub_sampleMeanVec (pos_of_slrSxx_pos hx), zero_div]
  have hdot11 (ω : Ω) (hx : 0 < slrSxx (X ω)) :
      ∑ i : Fin n, w₁ ω i * w₁ ω i = (slrSxx (X ω))⁻¹ := by
    have hs : ∑ i : Fin n, w₁ ω i * w₁ ω i =
        (∑ i : Fin n, (X ω i - sampleMeanVec (X ω)) ^ 2) / (slrSxx (X ω)) ^ 2 := by
      simp only [w₁, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hs]
    change slrSxx (X ω) / (slrSxx (X ω)) ^ 2 = (slrSxx (X ω))⁻¹
    field_simp [hx.ne']
  have hdot01 (ω : Ω) (hx : 0 < slrSxx (X ω)) :
      ∑ i : Fin n, w₀ ω i * w₁ ω i = -(sampleMeanVec (X ω)) / slrSxx (X ω) := by
    have hpt : ∀ i : Fin n, w₀ ω i * w₁ ω i =
        (n : ℝ)⁻¹ * w₁ ω i - sampleMeanVec (X ω) * (w₁ ω i * w₁ ω i) := fun i ↦ by
      simp only [w₀]; ring
    rw [Finset.sum_congr rfl fun i _ ↦ hpt i, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, hsum_w1 ω hx, mul_zero, zero_sub, hdot11 ω hx]
    ring
  have hdot00 (ω : Ω) (hx : 0 < slrSxx (X ω)) :
      ∑ i : Fin n, w₀ ω i * w₀ ω i = (n : ℝ)⁻¹ + (sampleMeanVec (X ω)) ^ 2 / slrSxx (X ω) := by
    have hn := pos_of_slrSxx_pos hx
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hpt : ∀ i : Fin n, w₀ ω i * w₀ ω i =
        (n : ℝ)⁻¹ ^ 2 - 2 * ((n : ℝ)⁻¹ * sampleMeanVec (X ω)) * w₁ ω i +
          (sampleMeanVec (X ω)) ^ 2 * (w₁ ω i * w₁ ω i) := fun i ↦ by
      simp only [w₀]; ring
    rw [Finset.sum_congr rfl fun i _ ↦ hpt i, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum,
      hsum_w1 ω hx, mul_zero, sub_zero, hdot11 ω hx]
    field_simp [hn_ne, hx.ne']
  have hcov_pull (wa wb : Ω → Fin n → ℝ)
      (hwa : ∀ i, StronglyMeasurable[MeasurableSpace.comap X inferInstance] (fun ω ↦ wa ω i))
      (hwb : ∀ i, StronglyMeasurable[MeasurableSpace.comap X inferInstance] (fun ω ↦ wb ω i))
      (hma : ∀ i, MemLp (fun ω ↦ wa ω i * ε ω i) 2 μ)
      (hmb : ∀ i, MemLp (fun ω ↦ wb ω i * ε ω i) 2 μ) :
      μ[fun ω ↦ (∑ i : Fin n, wa ω i * ε ω i) * (∑ j : Fin n, wb ω j * ε ω j) |
        MeasurableSpace.comap X inferInstance] =ᵐ[μ]
        fun ω ↦ σ ^ 2 * ∑ i : Fin n, wa ω i * wb ω i := by
    have hexp (ω : Ω) : (∑ i : Fin n, wa ω i * ε ω i) * (∑ j : Fin n, wb ω j * ε ω j) =
        ∑ p : Fin n × Fin n, (wa ω p.1 * wb ω p.2) * (ε ω p.1 * ε ω p.2) := by
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_product']
      refine Finset.sum_congr rfl fun p _ ↦ by ring
    simp_rw [hexp]
    have hint_p : ∀ p : Fin n × Fin n,
        Integrable (fun ω ↦ (wa ω p.1 * wb ω p.2) * (ε ω p.1 * ε ω p.2)) μ := fun p ↦ by
      have heq : (fun ω ↦ (wa ω p.1 * wb ω p.2) * (ε ω p.1 * ε ω p.2)) =
          fun ω ↦ (wa ω p.1 * ε ω p.1) * (wb ω p.2 * ε ω p.2) := by ext ω; ring
      rw [heq]
      exact (hma p.1).integrable_mul (hmb p.2)
    have hsum_c := condExp_finsetSum (s := Finset.univ) (fun p _ ↦ hint_p p)
      (MeasurableSpace.comap X inferInstance)
    have hterm_c : ∀ p : Fin n × Fin n,
        μ[fun ω ↦ (wa ω p.1 * wb ω p.2) * (ε ω p.1 * ε ω p.2) |
          MeasurableSpace.comap X inferInstance] =ᵐ[μ]
          fun ω ↦ (wa ω p.1 * wb ω p.2) * (if p.1 = p.2 then σ ^ 2 else 0) := fun p ↦ by
      have hp := condExp_mul_of_stronglyMeasurable_left ((hwa p.1).mul (hwb p.2))
        (hint_p p) (hε_prod_int p.1 p.2)
      filter_upwards [hp, hslr.hcond_cov p.1 p.2] with ω hω1 hω2
      simp only [Pi.mul_apply] at hω1 ⊢
      exact hω1.trans (congrArg ((wa ω p.1 * wb ω p.2) * ·) hω2)
    have hall : ∀ᵐ ω ∂μ, ∀ p ∈ (Finset.univ : Finset (Fin n × Fin n)),
        μ[fun ω' ↦ (wa ω' p.1 * wb ω' p.2) * (ε ω' p.1 * ε ω' p.2) |
          MeasurableSpace.comap X inferInstance] ω =
          (wa ω p.1 * wb ω p.2) * (if p.1 = p.2 then σ ^ 2 else 0) :=
      (ae_ball_iff Finset.univ.countable_toSet).mpr fun p _ ↦ hterm_c p
    filter_upwards [hsum_c, hall] with ω hωc hωa
    simp only [Finset.sum_apply] at hωc
    have hfun : (fun ω' ↦ ∑ p : Fin n × Fin n,
          (wa ω' p.1 * wb ω' p.2) * (ε ω' p.1 * ε ω' p.2)) =
        ∑ p : Fin n × Fin n, fun ω' ↦
          (wa ω' p.1 * wb ω' p.2) * (ε ω' p.1 * ε ω' p.2) :=
      funext fun ω' ↦ by simp only [Finset.sum_apply]
    rw [hfun]
    refine hωc.trans ?_
    have hrew : ∑ p : Fin n × Fin n,
        μ[fun ω' ↦ (wa ω' p.1 * wb ω' p.2) * (ε ω' p.1 * ε ω' p.2) |
          MeasurableSpace.comap X inferInstance] ω =
        ∑ i : Fin n, ∑ j : Fin n, (wa ω i * wb ω j) * (if i = j then σ ^ 2 else 0) := by
      rw [← Fintype.sum_prod_type']
      exact Finset.sum_congr rfl fun p hp ↦ hωa p hp
    rw [hrew]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hb1_sum_int : Integrable (fun ω ↦ ∑ i : Fin n, w₁ ω i * ε ω i) μ :=
      integrable_finset_sum' fun i _ ↦ (hmem_w1 i).integrable one_le_two
    have hae : (fun ω ↦ slrBeta1 (X ω) (Y ω)) =ᵐ[μ] (fun _ ↦ β₁) +
        fun ω ↦ ∑ i : Fin n, w₁ ω i * ε ω i := by
      filter_upwards [hx_pos] with ω hx
      exact hb1_eq ω hx
    have hc1 : μ[fun _ : Ω ↦ β₁ | MeasurableSpace.comap X inferInstance] =ᵐ[μ] fun _ ↦ β₁ :=
      .of_forall (congrFun (condExp_const hmX β₁))
    refine (condExp_congr_ae hae).trans ?_
    filter_upwards [condExp_add (integrable_const β₁) hb1_sum_int
      (MeasurableSpace.comap X inferInstance), hc1, hw1_sum_cond] with ω h1 h2 h3
    simp only [Pi.add_apply, Pi.zero_apply] at h1 h2 h3 ⊢
    rw [h1, h2, h3, add_zero]
  · have hb0_sum_int : Integrable (fun ω ↦ ∑ i : Fin n, w₀ ω i * ε ω i) μ :=
      integrable_finset_sum' fun i _ ↦ (hmem_w0 i).integrable one_le_two
    have hae : (fun ω ↦ slrBeta0 (X ω) (Y ω)) =ᵐ[μ] (fun _ ↦ β₀) +
        fun ω ↦ ∑ i : Fin n, w₀ ω i * ε ω i := by
      filter_upwards [hx_pos] with ω hx
      exact hb0_eq ω hx
    have hc0 : μ[fun _ : Ω ↦ β₀ | MeasurableSpace.comap X inferInstance] =ᵐ[μ] fun _ ↦ β₀ :=
      .of_forall (congrFun (condExp_const hmX β₀))
    refine (condExp_congr_ae hae).trans ?_
    filter_upwards [condExp_add (integrable_const β₀) hb0_sum_int
      (MeasurableSpace.comap X inferInstance), hc0, hw0_sum_cond] with ω h1 h2 h3
    simp only [Pi.add_apply, Pi.zero_apply] at h1 h2 h3 ⊢
    rw [h1, h2, h3, add_zero]
  · have hae : (fun ω ↦ (slrBeta1 (X ω) (Y ω) - β₁) ^ 2) =ᵐ[μ]
        fun ω ↦ (∑ i : Fin n, w₁ ω i * ε ω i) * (∑ j : Fin n, w₁ ω j * ε ω j) := by
      filter_upwards [hx_pos] with ω hx
      rw [hb1_eq ω hx]; ring
    refine (condExp_congr_ae hae).trans ?_
    filter_upwards [hcov_pull w₁ w₁ hw₁_sm hw₁_sm hmem_w1 hmem_w1, hx_pos] with ω hω hx
    rw [hω, hdot11 ω hx, div_eq_mul_inv]
  · have hae : (fun ω ↦ (slrBeta0 (X ω) (Y ω) - β₀) ^ 2) =ᵐ[μ]
        fun ω ↦ (∑ i : Fin n, w₀ ω i * ε ω i) * (∑ j : Fin n, w₀ ω j * ε ω j) := by
      filter_upwards [hx_pos] with ω hx
      rw [hb0_eq ω hx]; ring
    refine (condExp_congr_ae hae).trans ?_
    filter_upwards [hcov_pull w₀ w₀ hw₀_sm hw₀_sm hmem_w0 hmem_w0, hx_pos] with ω hω hx
    rw [hω, hdot00 ω hx]
  · have hae : (fun ω ↦ (slrBeta0 (X ω) (Y ω) - β₀) * (slrBeta1 (X ω) (Y ω) - β₁)) =ᵐ[μ]
        fun ω ↦ (∑ i : Fin n, w₀ ω i * ε ω i) * (∑ j : Fin n, w₁ ω j * ε ω j) := by
      filter_upwards [hx_pos] with ω hx
      rw [hb0_eq ω hx, hb1_eq ω hx]; ring
    refine (condExp_congr_ae hae).trans ?_
    filter_upwards [hcov_pull w₀ w₁ hw₀_sm hw₁_sm hmem_w0 hmem_w1, hx_pos] with ω hω hx
    rw [hω, hdot01 ω hx]
    ring

/-! ### Ref 13.7: Joint Gaussian OLS/MLE Uniqueness and `Ch09.IsMLE` Bridge -/

/-- **Joint Equivalence and Uniqueness of Simple OLS and Gaussian MLE** (Wasserman, Theorem 13.7):
under `0 < slrSxx x`, `0 < slrRSS x y`, and `0 < σsq`, `(β̂₀, β̂₁, slrRSS x y / n)` uniquely
maximizes `slrGaussianLogLik x y` jointly over all `(β₀, β₁, σsq)` with `σsq > 0`. -/
theorem slr_ols_eq_mle_joint_unique {n : ℕ} (x y : Fin n → ℝ) (hx : 0 < slrSxx x)
    (hrss : 0 < slrRSS x y) {β₀ β₁ σsq : ℝ} (hσ : 0 < σsq) :
    slrGaussianLogLik x y β₀ β₁ σsq ≤
        slrGaussianLogLik x y (slrBeta0 x y) (slrBeta1 x y) (slrRSS x y / n) ∧
      (slrGaussianLogLik x y β₀ β₁ σsq =
          slrGaussianLogLik x y (slrBeta0 x y) (slrBeta1 x y) (slrRSS x y / n) ↔
        β₀ = slrBeta0 x y ∧ β₁ = slrBeta1 x y ∧ σsq = slrRSS x y / n) := by
  have hstep := slr_ols_eq_mle x y hx hσ
  have h1 := hstep.1 β₀ β₁
  have h2 := hstep.2 hrss
  refine ⟨h1.trans h2, ⟨fun heq ↦ ?_, ?_⟩⟩
  · have heq1 : slrGaussianLogLik x y β₀ β₁ σsq =
        slrGaussianLogLik x y (slrBeta0 x y) (slrBeta1 x y) σsq := le_antisymm h1 (heq.symm ▸ h2)
    have heq2 : slrGaussianLogLik x y (slrBeta0 x y) (slrBeta1 x y) σsq =
        slrGaussianLogLik x y (slrBeta0 x y) (slrBeta1 x y) (slrRSS x y / n) :=
      le_antisymm h2 (heq ▸ h1)
    have hobj_eq : slrRSS x y = slrObjective x y β₀ β₁ := by
      simp only [slrGaussianLogLik] at heq1
      have hc : 0 < (2 * σsq)⁻¹ := by positivity
      have hmul : (2 * σsq)⁻¹ * slrObjective x y (slrBeta0 x y) (slrBeta1 x y) =
          (2 * σsq)⁻¹ * slrObjective x y β₀ β₁ := by linarith
      exact mul_left_cancel₀ hc.ne' hmul
    have hbeta := (slr_ols_unique_minimizer x y hx β₀ β₁).2.mp hobj_eq
    refine ⟨hbeta.1, hbeta.2, ?_⟩
    by_contra hsig_ne
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (pos_of_slrSxx_pos hx)
    set vhat : ℝ := slrRSS x y / n
    have hvhat : 0 < vhat := div_pos hrss hn_pos
    have hratio_ne : vhat / σsq ≠ 1 := by
      intro hdiv
      exact hsig_ne ((div_eq_one_iff_eq hσ.ne').mp hdiv).symm
    have hlog := Real.log_lt_sub_one_of_pos (div_pos hvhat hσ) hratio_ne
    rw [Real.log_div hvhat.ne' hσ.ne'] at hlog
    have halg : slrGaussianLogLik x y (slrBeta0 x y) (slrBeta1 x y) vhat -
        slrGaussianLogLik x y (slrBeta0 x y) (slrBeta1 x y) σsq =
        (n : ℝ) / 2 * ((vhat / σsq - 1) - (Real.log vhat - Real.log σsq)) := by
      simp only [slrGaussianLogLik]
      change (-(n : ℝ) / 2 * Real.log (2 * Real.pi * vhat) - (2 * vhat)⁻¹ * slrRSS x y) -
          (-(n : ℝ) / 2 * Real.log (2 * Real.pi * σsq) - (2 * σsq)⁻¹ * slrRSS x y) = _
      rw [Real.log_mul (by positivity) hvhat.ne', Real.log_mul (by positivity) hσ.ne']
      simp only [vhat]
      field_simp [hn_pos.ne', hσ.ne', hrss.ne']
      ring
    have hstrict : 0 < slrGaussianLogLik x y (slrBeta0 x y) (slrBeta1 x y) vhat -
        slrGaussianLogLik x y (slrBeta0 x y) (slrBeta1 x y) σsq := by
      rw [halg]
      exact mul_pos (by positivity) (by linarith)
    linarith [heq2]
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

/-- Conditional Gaussian density `f(y | x; β₀, β₁, σ²) = N(β₀ + β₁ x, σ²)` for simple linear
regression parameterized by `(β₀, β₁, ⟨σ², hσ⟩)`. -/
noncomputable def slrGaussianDensity (θ : ℝ × ℝ × {v : ℝ // 0 < v}) (xy : ℝ × ℝ) : ℝ :=
  ProbabilityTheory.gaussianPDFReal (θ.1 + θ.2.1 * xy.1) (NNReal.mk θ.2.2.val θ.2.2.prop.le) xy.2

lemma slrGaussianDensity_pos (θ : ℝ × ℝ × {v : ℝ // 0 < v}) (xy : ℝ × ℝ) :
    0 < slrGaussianDensity θ xy := by
  refine ProbabilityTheory.gaussianPDFReal_pos _ (NNReal.mk θ.2.2.val θ.2.2.prop.le) _ ?_
  intro h
  exact θ.2.2.prop.ne' (congrArg NNReal.toReal h)

/-- Exact identity between `slrGaussianLogLik` and `Ch09.logLikelihoodSum slrGaussianDensity`. -/
theorem slrGaussianLogLik_eq_logLikelihoodSum {n : ℕ} (x y : Fin n → ℝ) (β₀ β₁ : ℝ)
    {v : ℝ} (hv : 0 < v) :
    slrGaussianLogLik x y β₀ β₁ v =
      Ch09.logLikelihoodSum slrGaussianDensity (β₀, β₁, ⟨v, hv⟩) (fun i ↦ (x i, y i)) := by
  have hlog : ∀ i : Fin n, Real.log (slrGaussianDensity (β₀, β₁, ⟨v, hv⟩) (x i, y i)) =
      -(1 / 2 : ℝ) * Real.log (2 * Real.pi * v) -
        (2 * v)⁻¹ * (y i - (β₀ + β₁ * x i)) ^ 2 := fun i ↦ by
    dsimp only [slrGaussianDensity]
    rw [ProbabilityTheory.gaussianPDFReal_def]
    dsimp only
    change Real.log
      ((√(2 * Real.pi * v))⁻¹ * Real.exp (-(y i - (β₀ + β₁ * x i)) ^ 2 / (2 * v))) = _
    have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi * v) := Real.sqrt_pos.mpr (by positivity)
    rw [Real.log_mul (inv_ne_zero hsqrt_pos.ne') (Real.exp_pos _).ne', Real.log_inv,
      Real.log_sqrt (by positivity), Real.log_exp]
    ring
  simp only [Ch09.logLikelihoodSum, hlog, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum, slrGaussianLogLik, slrObjective]
  ring

/-- **MLE Bridge via `Ch09.IsMLE`** (Wasserman, Theorem 13.7):
on nondegenerate samples `{z : Fin n → ℝ × ℝ // 0 < S_xx ∧ 0 < RSS}`, the OLS + plug-in variance
triple `(β̂₀, β̂₁, RSS / n)` satisfies `Ch09.IsMLE` for `Ch09.likelihoodProd slrGaussianDensity`. -/
theorem slr_ols_isMLE_gaussian (n : ℕ) :
    Ch09.IsMLE
      (fun θ (z : {z : Fin n → ℝ × ℝ //
          0 < slrSxx (fun i ↦ (z i).1) ∧
            0 < slrRSS (fun i ↦ (z i).1) (fun i ↦ (z i).2)}) ↦
        Ch09.likelihoodProd slrGaussianDensity θ z.val)
      (fun z ↦
        let x : Fin n → ℝ := fun i ↦ (z.val i).1
        let y : Fin n → ℝ := fun i ↦ (z.val i).2
        (slrBeta0 x y, slrBeta1 x y,
          ⟨slrRSS x y / n,
            div_pos z.prop.2 (Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun hn0 ↦ by
              have : IsEmpty (Fin n) := by simp [hn0]
              have hs := z.prop.1
              simp [slrSxx] at hs))⟩)) := by
  intro ⟨z, hx, hrss⟩ ⟨β₀, β₁, ⟨v, hv⟩⟩
  let x : Fin n → ℝ := fun i ↦ (z i).1
  let y : Fin n → ℝ := fun i ↦ (z i).2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (pos_of_slrSxx_pos hx)
  change Ch09.likelihoodProd slrGaussianDensity (β₀, β₁, ⟨v, hv⟩) (fun i ↦ (x i, y i)) ≤
    Ch09.likelihoodProd slrGaussianDensity
      (slrBeta0 x y, slrBeta1 x y, ⟨slrRSS x y / n, div_pos hrss hn_pos⟩) (fun i ↦ (x i, y i))
  rw [Ch09.likelihoodProd_eq_exp_logLikelihoodSum fun i ↦ slrGaussianDensity_pos _ _,
    Ch09.likelihoodProd_eq_exp_logLikelihoodSum fun i ↦ slrGaussianDensity_pos _ _,
    Real.exp_le_exp, ← slrGaussianLogLik_eq_logLikelihoodSum x y β₀ β₁ hv,
    ← slrGaussianLogLik_eq_logLikelihoodSum x y (slrBeta0 x y) (slrBeta1 x y)
      (div_pos hrss hn_pos)]
  exact (slr_ols_eq_mle_joint_unique x y hx hrss hv).1

/-! ### Ref 13.13: Multiple Regression Unbiased `σ̂²`, Gaussian MVN Law & Lindeberg CLT -/

/-- **Hat (Projection) Matrix** `H = X (Xᵀ X)⁻¹ Xᵀ` (Wasserman, §13.3 / Theorem 13.13). -/
noncomputable def hatMatrix {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  X * (Xᵀ * X)⁻¹ * Xᵀ

/-- **Multiple Regression Residual Sum of Squares** `RSS = ‖y - X β̂‖₂²`
(Wasserman, Theorem 13.13). -/
noncomputable def multipleRSS {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) : ℝ :=
  olsObjective X (WithLp.toLp 2 y) (WithLp.toLp 2 (multipleOLS X y))

/-- **Unbiased Variance Estimator for Multiple Regression** `σ̂² = RSS / (n - p)`
(Wasserman, Theorem 13.13). -/
noncomputable def multipleSigmaSqHat {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) : ℝ :=
  multipleRSS X y / ((n : ℝ) - p)

theorem hatMatrix_isSymm {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) :
    (hatMatrix X)ᵀ = hatMatrix X := by
  have hinv_symm : ((Xᵀ * X)⁻¹)ᵀ = (Xᵀ * X)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_transpose]
  simp only [hatMatrix, Matrix.transpose_mul, Matrix.transpose_transpose, hinv_symm,
    Matrix.mul_assoc]

theorem hatMatrix_mul_self {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (hpd : (Xᵀ * X).PosDef) :
    hatMatrix X * hatMatrix X = hatMatrix X := by
  have hdet : IsUnit (Xᵀ * X).det := isUnit_iff_ne_zero.mpr hpd.det_pos.ne'
  have hinv : (Xᵀ * X)⁻¹ * (Xᵀ * X) = 1 := Matrix.nonsing_inv_mul _ hdet
  calc hatMatrix X * hatMatrix X
      = (X * (Xᵀ * X)⁻¹) * (Xᵀ * X) * (Xᵀ * X)⁻¹ * Xᵀ := by
        simp only [hatMatrix, Matrix.mul_assoc]
    _ = X * ((Xᵀ * X)⁻¹ * (Xᵀ * X)) * (Xᵀ * X)⁻¹ * Xᵀ := by simp only [Matrix.mul_assoc]
    _ = X * (Xᵀ * X)⁻¹ * Xᵀ := by rw [hinv, Matrix.mul_one]

theorem hatMatrix_mul_design {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (hpd : (Xᵀ * X).PosDef) :
    hatMatrix X * X = X := by
  have hdet : IsUnit (Xᵀ * X).det := isUnit_iff_ne_zero.mpr hpd.det_pos.ne'
  have hinv : (Xᵀ * X)⁻¹ * (Xᵀ * X) = 1 := Matrix.nonsing_inv_mul _ hdet
  calc hatMatrix X * X
      = X * ((Xᵀ * X)⁻¹ * (Xᵀ * X)) := by simp only [hatMatrix, Matrix.mul_assoc]
    _ = X := by rw [hinv, Matrix.mul_one]

theorem hatMatrix_trace {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (hpd : (Xᵀ * X).PosDef) :
    (hatMatrix X).trace = p := by
  have hdet : IsUnit (Xᵀ * X).det := isUnit_iff_ne_zero.mpr hpd.det_pos.ne'
  have hinv : (Xᵀ * X) * (Xᵀ * X)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
  calc (hatMatrix X).trace
      = ((X * (Xᵀ * X)⁻¹) * Xᵀ).trace := rfl
    _ = (Xᵀ * (X * (Xᵀ * X)⁻¹)).trace := Matrix.trace_mul_comm _ _
    _ = ((Xᵀ * X) * (Xᵀ * X)⁻¹).trace := by rw [Matrix.mul_assoc]
    _ = (1 : Matrix (Fin p) (Fin p) ℝ).trace := by rw [hinv]
    _ = p := by simp

/-- **Unbiasedness of `σ̂² = RSS / (n - p)` in Multiple Regression** (Wasserman, Theorem 13.13):
for `p < n`, `(Xᵀ X).PosDef`, `𝔼[ε] = 0`, and `Cov(ε) = σ² I_n`,
`𝔼[RSS] = (n - p) σ²` and `𝔼[σ̂²] = σ²`. -/
theorem multipleOLS_sigmaSqHat_unbiased {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n p : ℕ} (hp : p < n) (X : Matrix (Fin n) (Fin p) ℝ)
    (hpd : (Xᵀ * X).PosDef) (β : Fin p → ℝ) (σ : ℝ) {ε : Ω → Fin n → ℝ}
    (hmem : ∀ i, MemLp (fun ω ↦ ε ω i) 2 μ)
    (hzero : ∀ i, μ[fun ω ↦ ε ω i] = 0)
    (hcov : Ch14.rvCovMatrix μ ε = σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) :
    let Y : Ω → Fin n → ℝ := fun ω ↦ X *ᵥ β + ε ω
    μ[fun ω ↦ multipleRSS X (Y ω)] = ((n : ℝ) - p) * σ ^ 2 ∧
      μ[fun ω ↦ multipleSigmaSqHat X (Y ω)] = σ ^ 2 := by
  intro Y
  let M : Matrix (Fin n) (Fin n) ℝ := 1 - hatMatrix X
  have hH_symm : (hatMatrix X)ᵀ = hatMatrix X := hatMatrix_isSymm X
  have hH_idem : hatMatrix X * hatMatrix X = hatMatrix X := hatMatrix_mul_self X hpd
  have hM_symm : Mᵀ = M := by simp only [M, Matrix.transpose_sub, Matrix.transpose_one, hH_symm]
  have hM_idem : M * M = M := by
    calc M * M = 1 - hatMatrix X - hatMatrix X + hatMatrix X * hatMatrix X := by
          simp only [M, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
          noncomm_ring
      _ = M := by rw [hH_idem]; simp only [M]; noncomm_ring
  have hres_eq (ω : Ω) :
      Y ω - X *ᵥ multipleOLS X (Y ω) = M *ᵥ ε ω := by
    have hHX : hatMatrix X *ᵥ (X *ᵥ β) = X *ᵥ β := by
      rw [Matrix.mulVec_mulVec, hatMatrix_mul_design X hpd]
    have hMY : Y ω - X *ᵥ multipleOLS X (Y ω) = M *ᵥ Y ω := by
      simp only [M, Matrix.sub_mulVec, Matrix.one_mulVec, multipleOLS, hatMatrix,
        Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have hMβ : M *ᵥ (X *ᵥ β) = 0 := by
      simp only [M, Matrix.sub_mulVec, Matrix.one_mulVec, hHX, sub_self]
    rw [hMY]
    change M *ᵥ (X *ᵥ β + ε ω) = M *ᵥ ε ω
    rw [Matrix.mulVec_add, hMβ, zero_add]
  have hrss_eq (ω : Ω) :
      multipleRSS X (Y ω) = ∑ i : Fin n, ∑ j : Fin n, M i j * (ε ω i * ε ω j) := by
    have hnorm : multipleRSS X (Y ω) = (M *ᵥ ε ω) ⬝ᵥ (M *ᵥ ε ω) := by
      dsimp only [multipleRSS, olsObjective]
      rw [EuclideanSpace.norm_sq_eq]
      simp only [WithLp.ofLp_sub, Real.norm_eq_abs, sq_abs, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : (Y ω - X *ᵥ multipleOLS X (Y ω)) i = (M *ᵥ ε ω) i := congrFun (hres_eq ω) i
      rw [sq, hi]
    have hquad : (M *ᵥ ε ω) ⬝ᵥ (M *ᵥ ε ω) = ε ω ⬝ᵥ (M *ᵥ ε ω) := by
      rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hM_symm, Matrix.mulVec_mulVec, hM_idem,
        dotProduct_comm]
    rw [hnorm, hquad]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hcov_ij : ∀ i j : Fin n, μ[fun ω ↦ ε ω i * ε ω j] = if i = j then σ ^ 2 else 0 := by
    intro i j
    have hc := congrFun (congrFun hcov i) j
    simp only [Ch14.rvCovMatrix, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply] at hc
    rw [Ch03.covariance_eq_sub (hmem i) (hmem j), hzero i, hzero j, mul_zero, sub_zero] at hc
    linarith [hc, show (if i = j then (1 : ℝ) else 0) * σ ^ 2 =
      if i = j then σ ^ 2 else 0 by split_ifs <;> ring]
  have hrss_exp : μ[fun ω ↦ multipleRSS X (Y ω)] = ((n : ℝ) - p) * σ ^ 2 := by
    simp_rw [hrss_eq]
    rw [integral_finset_sum' (f := fun i ω ↦ ∑ j : Fin n, M i j * (ε ω i * ε ω j))
      fun i _ ↦ integrable_finset_sum' fun j _ ↦
        ((hmem i).integrable_mul (hmem j)).const_mul _]
    have hinner : ∀ i : Fin n,
        μ[fun ω ↦ ∑ j : Fin n, M i j * (ε ω i * ε ω j)] =
          M i i * σ ^ 2 := fun i ↦ by
      rw [integral_finset_sum' (f := fun j ω ↦ M i j * (ε ω i * ε ω j))
        fun j _ ↦ ((hmem i).integrable_mul (hmem j)).const_mul _]
      simp_rw [integral_const_mul, hcov_ij]
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    simp_rw [hinner, ← Finset.sum_mul]
    have htr : ∑ i : Fin n, M i i = (n : ℝ) - p := by
      change M.trace = (n : ℝ) - p
      simp only [M, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, hatMatrix_trace X hpd]
    rw [htr]
  have hnp : (0 : ℝ) < (n : ℝ) - p := by
    have : (p : ℝ) < n := Nat.cast_lt.mpr hp
    linarith
  refine ⟨hrss_exp, ?_⟩
  simp only [multipleSigmaSqHat, integral_div, hrss_exp]
  field_simp [hnp.ne']

/-- **Exact Gaussian Distribution of Multiple OLS** (Wasserman, Theorem 13.13):
if `ε ~ N(0, σ² I_n)` and `(Xᵀ X).PosDef`, then `β̂ ~ N(β, σ² (Xᵀ X)⁻¹)`. -/
theorem multipleOLS_hasLaw_multivariateGaussian {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (hpd : (Xᵀ * X).PosDef)
    (β : Fin p → ℝ) (σ : ℝ) {ε : Ω → Fin n → ℝ}
    (hε : HasLaw (fun ω ↦ WithLp.toLp 2 (ε ω))
      (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))) μ) :
    HasLaw (fun ω ↦ WithLp.toLp 2 (multipleOLS X (X *ᵥ β + ε ω)))
      (multivariateGaussian (WithLp.toLp 2 β) (σ ^ 2 • (Xᵀ * X)⁻¹)) μ := by
  have hdet : IsUnit (Xᵀ * X).det := isUnit_iff_ne_zero.mpr hpd.det_pos.ne'
  have hinv_l : (Xᵀ * X)⁻¹ * (Xᵀ * X) = 1 := Matrix.nonsing_inv_mul _ hdet
  have hinv_symm : ((Xᵀ * X)⁻¹)ᵀ = (Xᵀ * X)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_transpose]
  let A : Matrix (Fin p) (Fin n) ℝ := (Xᵀ * X)⁻¹ * Xᵀ
  have hS_psd : (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg σ)
  have haff := Ch14.mvn_affine hε hS_psd A (WithLp.toLp 2 β)
  have hfun : (fun ω ↦ A.toEuclideanLin (WithLp.toLp 2 (ε ω)) + WithLp.toLp 2 β) =
      fun ω ↦ WithLp.toLp 2 (multipleOLS X (X *ᵥ β + ε ω)) := by
    ext ω j
    simp only [WithLp.ofLp_add, Matrix.toLpLin_apply, multipleOLS, Matrix.mulVec_add, Pi.add_apply,
      A]
    have hβ : ((Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ (X *ᵥ β))) j = β j := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, hinv_l, Matrix.one_mulVec]
    rw [hβ, Matrix.mulVec_mulVec]
    ring
  have hmean : A.toEuclideanLin 0 + WithLp.toLp 2 β = WithLp.toLp 2 β := by
    rw [map_zero, zero_add]
  have hcov_eq : A * (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) * Aᵀ = σ ^ 2 • (Xᵀ * X)⁻¹ := by
    have hAT : Aᵀ = X * (Xᵀ * X)⁻¹ := by
      simp only [A, Matrix.transpose_mul, Matrix.transpose_transpose, hinv_symm]
    calc A * (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) * Aᵀ
        = σ ^ 2 • (A * (1 : Matrix (Fin n) (Fin n) ℝ) * Aᵀ) := by
          simp [Matrix.mul_smul, Matrix.smul_mul]
      _ = σ ^ 2 • (((Xᵀ * X)⁻¹ * (Xᵀ * X)) * (Xᵀ * X)⁻¹) := by
          rw [Matrix.mul_one, hAT]
          simp only [A, Matrix.mul_assoc]
      _ = σ ^ 2 • (Xᵀ * X)⁻¹ := by rw [hinv_l, Matrix.one_mul]
  rwa [hfun, hmean, hcov_eq] at haff

private lemma tendstoInDistribution_matrix_comp_of_tendsto {Ω : ℕ → Type*} {Ω' : Type*} {p : ℕ}
    [∀ k, MeasurableSpace (Ω k)] [MeasurableSpace Ω']
    {P : ∀ k, Measure (Ω k)} [∀ k, IsProbabilityMeasure (P k)]
    {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {A : ℕ → Matrix (Fin p) (Fin p) ℝ} {A₀ : Matrix (Fin p) (Fin p) ℝ}
    {U : ∀ k, Ω k → EuclideanSpace ℝ (Fin p)} {Z : Ω' → EuclideanSpace ℝ (Fin p)}
    (hU : TendstoInDistribution U atTop Z P μ') (hA : Tendsto A atTop (𝓝 A₀)) :
    TendstoInDistribution (fun k ω ↦ (A k).toEuclideanLin (U k ω)) atTop
      (fun ω ↦ A₀.toEuclideanLin (Z ω)) P μ' := by
  let L : ℕ → EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p) := fun k ↦
    (A k).toEuclideanLin.toContinuousLinearMap
  let L₀ : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
    A₀.toEuclideanLin.toContinuousLinearMap
  have hmeas_k : ∀ k, AEMeasurable (fun ω ↦ L k (U k ω)) (P k) := fun k ↦
    (L k).continuous.measurable.comp_aemeasurable (hU.forall_aemeasurable k)
  have hmeas_0 : AEMeasurable (fun ω ↦ L₀ (Z ω)) μ' :=
    L₀.continuous.measurable.comp_aemeasurable hU.aemeasurable_limit
  refine ⟨hmeas_k, hmeas_0, ?_⟩
  refine tendsto_iff_forall_lipschitz_integral_tendsto.mpr ?_
  rintro F ⟨M, hF_bd⟩ ⟨K, hF_lip⟩
  have hM_nn : 0 ≤ M := (dist_nonneg (x := F 0) (y := F 0)).trans (hF_bd 0 0)
  have hbase : TendstoInDistribution (fun k ω ↦ L₀ (U k ω)) atTop (fun ω ↦ L₀ (Z ω)) P μ' :=
    hU.continuous_comp L₀.continuous
  have hbase_lip : Tendsto
      (fun k ↦ ∫ x, F x ∂((⟨(P k).map (fun ω ↦ L₀ (U k ω)), inferInstance⟩ :
        ProbabilityMeasure (EuclideanSpace ℝ (Fin p))) : Measure _))
      atTop (𝓝 (∫ x, F x ∂((⟨μ'.map (fun ω ↦ L₀ (Z ω)), inferInstance⟩ :
        ProbabilityMeasure (EuclideanSpace ℝ (Fin p))) : Measure _))) :=
    (tendsto_iff_forall_lipschitz_integral_tendsto.mp hbase.tendsto)
      F ⟨M, hF_bd⟩ ⟨K, hF_lip⟩
  have hF_bd_0 : ∀ x, |F x - F 0| ≤ M := fun x ↦ by
    rw [← Real.dist_eq]
    exact hF_bd x 0
  have hF_int_k : ∀ k A', Integrable (fun ω ↦ F ((A' : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin
      (U k ω))) (P k) := fun k A' ↦ by
    refine Integrable.of_bound
      ((hF_lip.continuous.comp
        A'.toEuclideanLin.continuous_of_finiteDimensional).measurable.comp_aemeasurable
        (hU.forall_aemeasurable k)).aestronglyMeasurable (‖F 0‖ + M)
      (ae_of_all _ fun ω ↦ ?_)
    have htri :=
      (abs_sub_abs_le_abs_sub (F (A'.toEuclideanLin (U k ω))) (F 0)).trans (hF_bd _ 0)
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    linarith [htri]
  rw [Metric.tendsto_atTop] at hbase_lip ⊢
  intro ε hε
  obtain rfl | hK_pos := eq_zero_or_pos K
  · have hF_const : ∀ x, F x = F 0 := fun x ↦ by
      have hd := hF_lip.dist_le_mul x 0
      simp only [NNReal.coe_zero, zero_mul] at hd
      exact dist_eq_zero.mp (le_antisymm hd dist_nonneg)
    have heq_map (k : ℕ) (B : Matrix (Fin p) (Fin p) ℝ) :
        ∫ x, F x ∂(P k).map (fun ω ↦ B.toEuclideanLin (U k ω)) = F 0 := by
      have hae : AEMeasurable (fun ω ↦ B.toEuclideanLin (U k ω)) (P k) :=
        B.toEuclideanLin.continuous_of_finiteDimensional.measurable.comp_aemeasurable
          (hU.forall_aemeasurable k)
      rw [integral_map hae hF_lip.continuous.aestronglyMeasurable]
      simp [hF_const, probReal_univ]
    have heq_0 : ∫ x, F x ∂μ'.map (fun ω ↦ L₀ (Z ω)) = F 0 := by
      rw [integral_map hmeas_0 hF_lip.continuous.aestronglyMeasurable]
      simp [hF_const, probReal_univ]
    refine ⟨0, fun k _ ↦ ?_⟩
    change dist (∫ x, F x ∂(P k).map (fun ω ↦ (A k).toEuclideanLin (U k ω)))
      (∫ x, F x ∂μ'.map (fun ω ↦ L₀ (Z ω))) < ε
    rwa [heq_map k (A k), heq_0, dist_self]
  have hZnorm : AEMeasurable (fun ω ↦ ‖Z ω‖) μ' :=
    continuous_norm.measurable.comp_aemeasurable hU.aemeasurable_limit
  have h_inter : (⋂ R : ℕ, {ω : Ω' | (R : ℝ) < ‖Z ω‖}) = ∅ := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall,
      not_lt]
    exact exists_nat_ge ‖Z ω‖
  have h_tendsto_zero : Tendsto (fun R : ℕ ↦ μ' {ω : Ω' | (R : ℝ) < ‖Z ω‖}) atTop (𝓝 0) := by
    rw [← measure_empty (μ := μ'), ← h_inter]
    exact tendsto_measure_iInter_atTop (fun R ↦ nullMeasurableSet_lt aemeasurable_const hZnorm)
      (fun k m hkm ω (hω : (m : ℝ) < ‖Z ω‖) ↦
        show (k : ℝ) < ‖Z ω‖ from lt_of_le_of_lt (Nat.cast_le.mpr hkm) hω)
      ⟨0, measure_ne_top _ _⟩
  let η : ℝ := ε / (4 * (M + 1))
  have hη_pos : 0 < η := by positivity
  obtain ⟨R, hR⟩ :=
    (h_tendsto_zero.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hη_pos))).exists
  let φ : BoundedContinuousFunction (EuclideanSpace ℝ (Fin p)) ℝ :=
    BoundedContinuousFunction.mkOfBound
      ⟨fun x ↦ max 0 (min 1 (‖x‖ - (R : ℝ))), by fun_prop⟩ 1
      fun x y ↦ by
        rw [Real.dist_eq, abs_le]
        dsimp only [ContinuousMap.coe_mk]
        have hx0 : 0 ≤ max (0 : ℝ) (min 1 (‖x‖ - (R : ℝ))) := le_max_left _ _
        have hx1 : max (0 : ℝ) (min 1 (‖x‖ - (R : ℝ))) ≤ 1 :=
          max_le zero_le_one (min_le_left _ _)
        have hy0 : 0 ≤ max (0 : ℝ) (min 1 (‖y‖ - (R : ℝ))) := le_max_left _ _
        have hy1 : max (0 : ℝ) (min 1 (‖y‖ - (R : ℝ))) ≤ 1 :=
          max_le zero_le_one (min_le_left _ _)
        constructor <;> linarith
  have hφ_nn : ∀ x, 0 ≤ φ x := fun x ↦ le_max_left _ _
  have hφ_le1 : ∀ x, φ x ≤ 1 := fun x ↦ max_le zero_le_one (min_le_left _ _)
  have h_intZ_lt : ∫ ω, φ (Z ω) ∂μ' < η := by
    have hsZ : NullMeasurableSet {ω : Ω' | (R : ℝ) < ‖Z ω‖} μ' :=
      nullMeasurableSet_lt aemeasurable_const hZnorm
    have hint_φ : Integrable (fun ω ↦ φ (Z ω)) μ' :=
      Integrable.of_bound
        (φ.continuous.measurable.comp_aemeasurable hU.aemeasurable_limit).aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (hφ_nn _)]; exact hφ_le1 _)
    have hle_ind : ∫ ω, φ (Z ω) ∂μ' ≤
        ∫ ω, Set.indicator {ω' : Ω' | (R : ℝ) < ‖Z ω'‖} (fun _ ↦ (1 : ℝ)) ω ∂μ' := by
      refine integral_mono hint_φ ((integrable_const (1 : ℝ)).indicator₀ hsZ) fun ω ↦ ?_
      rw [Set.indicator_apply]
      split_ifs with hω
      · exact hφ_le1 _
      · have hle : ‖Z ω‖ ≤ (R : ℝ) := not_lt.mp (show ¬((R : ℝ) < ‖Z ω‖) from hω)
        exact max_le le_rfl (min_le_of_right_le (by linarith))
    have heq_real : ∫ ω, Set.indicator {ω' : Ω' | (R : ℝ) < ‖Z ω'‖} (fun _ ↦ (1 : ℝ)) ω ∂μ' =
        μ'.real {ω' : Ω' | (R : ℝ) < ‖Z ω'‖} := by
      rw [integral_indicator₀ hsZ, setIntegral_const, smul_eq_mul, mul_one]
    have hreal : μ'.real {ω' : Ω' | (R : ℝ) < ‖Z ω'‖} < η := by
      rw [measureReal_def]
      have hlt := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hR
      exact hlt.trans_eq (ENNReal.toReal_ofReal hη_pos.le)
    exact hle_ind.trans_lt (heq_real ▸ hreal)
  have hφ_tend : Tendsto (fun k ↦ ∫ ω, φ (U k ω) ∂(P k)) atTop (𝓝 (∫ ω, φ (Z ω) ∂μ')) :=
    (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
      hU.forall_aemeasurable hU.aemeasurable_limit).mp hU φ
  obtain ⟨N₁, hN₁⟩ := (hφ_tend.eventually (Iio_mem_nhds h_intZ_lt)).exists_forall_of_atTop
  obtain ⟨N₂, hN₂⟩ := hbase_lip (ε / 2) (half_pos hε)
  have hA_ent : Tendsto (fun k ↦ ∑ i : Fin p, ∑ j : Fin p, |(A k - A₀) i j|) atTop (𝓝 0) := by
    have hsum_tend : ∀ (s : Finset (Fin p)) (f : Fin p → ℕ → ℝ),
        (∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) →
        Tendsto (fun k ↦ ∑ i ∈ s, f i k) atTop (𝓝 0) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => intro _ _; simp
      | @insert i s hi ih =>
        intro f hf
        have h1 := (hf i (Finset.mem_insert_self i s)).add
          (ih f fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
        simpa only [Finset.sum_insert hi, add_zero] using h1
    refine hsum_tend Finset.univ _ fun i _ ↦ hsum_tend Finset.univ _ fun j _ ↦ ?_
    have h1 := ((continuous_apply j).comp (continuous_apply i)).continuousAt.tendsto.comp hA
    have h2 : Continuous fun x : ℝ ↦ |x - A₀ i j| := (continuous_id.sub continuous_const).abs
    have ht := h2.continuousAt.tendsto.comp h1
    change Tendsto (fun k ↦ |(A k - A₀) i j|) atTop (𝓝 |A₀ i j - A₀ i j|) at ht
    simpa only [sub_self, abs_zero] using ht
  let δA : ℝ := ε / (4 * (K : ℝ) * ((R : ℝ) + 2))
  have hδA_pos : 0 < δA := by positivity
  obtain ⟨N₃, hN₃⟩ :=
    (hA_ent.eventually (Iio_mem_nhds hδA_pos)).exists_forall_of_atTop
  refine ⟨max N₁ (max N₂ N₃), fun k hk ↦ ?_⟩
  have hk1 : N₁ ≤ k := le_trans (le_max_left _ _) hk
  have hk2 : N₂ ≤ k := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hk)
  have hk3 : N₃ ≤ k := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hk)
  have hop : ∀ u : EuclideanSpace ℝ (Fin p),
      ‖(A k).toEuclideanLin u - A₀.toEuclideanLin u‖ ≤
        (∑ i : Fin p, ∑ j : Fin p, |(A k - A₀) i j|) * ‖u‖ := fun u ↦ by
    have hsub : (A k).toEuclideanLin u - A₀.toEuclideanLin u =
        (A k - A₀).toEuclideanLin u := by
      ext i
      simp only [PiLp.sub_apply, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.sub_mulVec,
        Pi.sub_apply]
    rw [hsub]
    calc ‖(A k - A₀).toEuclideanLin u‖
        = ‖∑ i : Fin p, (((A k - A₀) *ᵥ u.ofLp) i) •
            WithLp.toLp 2 (Pi.single i (1 : ℝ))‖ := by
          congr 1
          ext m
          rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single m]
          · simp [Matrix.toLpLin_apply, Matrix.sub_mulVec]
          · intro i _ hi
            simp [hi.symm]
          · intro hm; exact absurd (Finset.mem_univ m) hm
      _ ≤ ∑ i : Fin p, ‖(((A k - A₀) *ᵥ u.ofLp) i) •
            (WithLp.toLp 2 (Pi.single i (1 : ℝ)) : EuclideanSpace ℝ (Fin p))‖ :=
          norm_sum_le _ _
      _ = ∑ i : Fin p, |(A k - A₀) *ᵥ u.ofLp| i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have h1 : ‖(WithLp.toLp 2 (Pi.single i (1 : ℝ)) : EuclideanSpace ℝ (Fin p))‖ = 1 := by
            rw [EuclideanSpace.norm_eq, Finset.sum_eq_single i] <;> simp
          rw [norm_smul, Real.norm_eq_abs, h1, mul_one]
          rfl
      _ ≤ ∑ i : Fin p, ∑ j : Fin p, |(A k - A₀) i j| * ‖u‖ := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          calc |∑ j : Fin p, (A k - A₀) i j * u j|
              ≤ ∑ j : Fin p, |(A k - A₀) i j * u j| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ j : Fin p, |(A k - A₀) i j| * ‖u‖ := by
                refine Finset.sum_le_sum fun j _ ↦ ?_
                rw [abs_mul]
                exact mul_le_mul_of_nonneg_left
                  (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le u j) (abs_nonneg _)
      _ = (∑ i : Fin p, ∑ j : Fin p, |(A k - A₀) i j|) * ‖u‖ := by
          simp_rw [← Finset.sum_mul]
  let S_big : Set (Ω k) := {ω | ((R : ℝ) + 1) < ‖U k ω‖}
  have hS_meas : NullMeasurableSet S_big (P k) := nullMeasurableSet_lt aemeasurable_const
    (continuous_norm.measurable.comp_aemeasurable (hU.forall_aemeasurable k))
  have hP_tail : (P k).real S_big ≤ η := by
    have hint_φk : Integrable (fun ω ↦ φ (U k ω)) (P k) :=
      Integrable.of_bound
        (φ.continuous.measurable.comp_aemeasurable
          (hU.forall_aemeasurable k)).aestronglyMeasurable
        1 (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (hφ_nn _)]; exact hφ_le1 _)
    have hind_le : ∫ ω, Set.indicator S_big (fun _ ↦ (1 : ℝ)) ω ∂(P k) ≤
        ∫ ω, φ (U k ω) ∂(P k) := by
      refine integral_mono ((integrable_const (1 : ℝ)).indicator₀ hS_meas) hint_φk fun ω ↦ ?_
      rw [Set.indicator_apply]
      split_ifs with hω
      · change 1 ≤ max (0 : ℝ) (min 1 (‖U k ω‖ - (R : ℝ)))
        have hgt : (R : ℝ) + 1 < ‖U k ω‖ := hω
        exact le_max_of_le_right (le_min le_rfl (by linarith))
      · exact hφ_nn _
    have heq_ind : ∫ ω, Set.indicator S_big (fun _ ↦ (1 : ℝ)) ω ∂(P k) = (P k).real S_big := by
      rw [integral_indicator₀ hS_meas, setIntegral_const, smul_eq_mul, mul_one]
    exact (heq_ind ▸ hind_le).trans (hN₁ k hk1).le
  have hdiff_int : |∫ ω, F ((A k).toEuclideanLin (U k ω)) ∂(P k) -
      ∫ ω, F (A₀.toEuclideanLin (U k ω)) ∂(P k)| ≤ ε / 2 := by
    have h1 := hF_int_k k (A k)
    have h2 := hF_int_k k A₀
    have h_abs_int : Integrable (fun ω ↦ |F ((A k).toEuclideanLin (U k ω)) -
        F (A₀.toEuclideanLin (U k ω))|) (P k) := (h1.sub h2).norm
    rw [← integral_sub h1 h2]
    calc |∫ ω, F ((A k).toEuclideanLin (U k ω)) - F (A₀.toEuclideanLin (U k ω)) ∂(P k)|
        ≤ ∫ ω, |F ((A k).toEuclideanLin (U k ω)) - F (A₀.toEuclideanLin (U k ω))| ∂(P k) := by
          simp_rw [← Real.norm_eq_abs]
          exact norm_integral_le_integral_norm _
      _ = ∫ ω in S_bigᶜ, |F ((A k).toEuclideanLin (U k ω)) -
            F (A₀.toEuclideanLin (U k ω))| ∂(P k) +
          ∫ ω in S_big, |F ((A k).toEuclideanLin (U k ω)) -
            F (A₀.toEuclideanLin (U k ω))| ∂(P k) := by
          rw [add_comm]
          exact (integral_add_compl₀ hS_meas h_abs_int).symm
      _ ≤ ∫ _ in S_bigᶜ, ε / 4 ∂(P k) + ∫ _ in S_big, M ∂(P k) := by
          gcongr ?_ + ?_
          · refine setIntegral_mono_on₀ h_abs_int.integrableOn integrableOn_const hS_meas.compl
              fun ω hω ↦ ?_
            have hleR : ‖U k ω‖ ≤ (R : ℝ) + 1 := not_lt.mp hω
            have hL := hF_lip.norm_sub_le ((A k).toEuclideanLin (U k ω))
              (A₀.toEuclideanLin (U k ω))
            rw [Real.norm_eq_abs] at hL
            calc |F ((A k).toEuclideanLin (U k ω)) - F (A₀.toEuclideanLin (U k ω))|
                ≤ (K : ℝ) * ‖(A k).toEuclideanLin (U k ω) - A₀.toEuclideanLin (U k ω)‖ := hL
              _ ≤ (K : ℝ) * ((∑ i : Fin p, ∑ j : Fin p, |(A k - A₀) i j|) * ‖U k ω‖) :=
                  mul_le_mul_of_nonneg_left (hop (U k ω)) (NNReal.coe_nonneg K)
              _ ≤ (K : ℝ) * (δA * ((R : ℝ) + 2)) := by
                  refine mul_le_mul_of_nonneg_left (mul_le_mul (hN₃ k hk3).le (by linarith)
                    (norm_nonneg _) hδA_pos.le) (NNReal.coe_nonneg K)
              _ = ε / 4 := by
                  dsimp only [δA]
                  have hK_ne : (K : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hK_pos.ne'
                  field_simp [hK_ne]
          · refine setIntegral_mono h_abs_int.integrableOn integrableOn_const fun ω ↦ ?_
            rw [← Real.dist_eq]
            exact hF_bd _ _
      _ = (ε / 4) * (P k).real S_bigᶜ + M * (P k).real S_big := by
          simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply, Set.univ_inter,
            smul_eq_mul]
          ring
      _ ≤ (ε / 4) * 1 + M * η := by
          gcongr
          exact measureReal_le_one
      _ ≤ ε / 2 := by
          have hM_le : M * η ≤ ε / 4 := by
            dsimp only [η]
            rw [mul_div_assoc', div_le_iff₀ (by positivity)]
            nlinarith [hε, hM_nn]
          linarith
  have hmap_k : ∫ x, F x ∂(P k).map (fun ω ↦ (A k).toEuclideanLin (U k ω)) =
      ∫ ω, F ((A k).toEuclideanLin (U k ω)) ∂(P k) :=
    integral_map (hmeas_k k) hF_lip.continuous.aestronglyMeasurable
  have hmap_0 : ∫ x, F x ∂(P k).map (fun ω ↦ L₀ (U k ω)) =
      ∫ ω, F (A₀.toEuclideanLin (U k ω)) ∂(P k) :=
    integral_map (L₀.continuous.measurable.comp_aemeasurable (hU.forall_aemeasurable k))
      hF_lip.continuous.aestronglyMeasurable
  change dist (∫ x, F x ∂(P k).map (fun ω ↦ (A k).toEuclideanLin (U k ω)))
    (∫ x, F x ∂μ'.map (fun ω ↦ L₀ (Z ω))) < ε
  rw [hmap_k]
  have hbase_k := hN₂ k hk2
  change dist (∫ x, F x ∂(P k).map (fun ω ↦ L₀ (U k ω)))
    (∫ x, F x ∂μ'.map (fun ω ↦ L₀ (Z ω))) < ε / 2 at hbase_k
  rw [hmap_0, Real.dist_eq] at hbase_k
  rw [Real.dist_eq]
  linarith [abs_sub_le (∫ ω, F ((A k).toEuclideanLin (U k ω)) ∂(P k))
    (∫ ω, F (A₀.toEuclideanLin (U k ω)) ∂(P k)) (∫ x, F x ∂μ'.map (fun ω ↦ L₀ (Z ω)))]

/-- **Multivariate Asymptotic Normality of Multiple OLS** (Wasserman, Theorem 13.13):
under triangular-array design `X_k` satisfying `n_k⁻¹ X_kᵀ X_k → Q` (`Q` positive definite),
max row leverage `maxᵢ ‖(√n_k)⁻¹ rowᵢ(X_k)‖ → 0`, `0 < n_k` eventually, and rowwise i.i.d.
mean-zero `L²` errors `ε_{k,i} ~ ν` with variance `σ²`,
`√n_k (β̂_k - β) →ᵈ N(0, σ² Q⁻¹)`. -/
theorem multipleOLS_asymptotically_normal {Ω : ℕ → Type*} {p : ℕ}
    [∀ k, MeasurableSpace (Ω k)]
    (P : ∀ k, Measure (Ω k)) [∀ k, IsProbabilityMeasure (P k)]
    (n : ℕ → ℕ) (hn_pos : ∀ᶠ k in atTop, 0 < n k)
    (X : ∀ k, Matrix (Fin (n k)) (Fin p) ℝ) {Q : Matrix (Fin p) (Fin p) ℝ} (hQ : Q.PosDef)
    (hX_gram : Tendsto (fun k ↦ (n k : ℝ)⁻¹ • ((X k)ᵀ * X k)) atTop (𝓝 Q))
    (hlev : Tendsto (fun k ↦
      ⨆ i : Fin (n k), ‖WithLp.toLp 2 fun j : Fin p ↦ (√(n k : ℝ))⁻¹ * X k i j‖)
      atTop (𝓝 0))
    (β : Fin p → ℝ) {ν : Measure ℝ} [IsProbabilityMeasure ν] {σ : ℝ}
    (ε : ∀ k, Fin (n k) → Ω k → ℝ)
    (hε_indep : ∀ k, iIndepFun (ε k) (P k))
    (hε_law : ∀ k i, HasLaw (ε k i) ν (P k))
    (hν_L2 : MemLp (id : ℝ → ℝ) 2 ν)
    (hν_zero : ∫ z : ℝ, z ∂ν = 0)
    (hν_var : Var[(id : ℝ → ℝ); ν] = σ ^ 2) :
    TendstoInDistribution
      (fun k ω ↦ √(n k : ℝ) •
        WithLp.toLp 2 (multipleOLS (X k) (fun i ↦ (X k *ᵥ β) i + ε k i ω) - β))
      atTop (id : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) P
      (multivariateGaussian 0 (σ ^ 2 • Q⁻¹)) := by
  let S : ℕ → Matrix (Fin p) (Fin p) ℝ := fun k ↦ (n k : ℝ)⁻¹ • ((X k)ᵀ * X k)
  let w : ∀ k, Fin (n k) → EuclideanSpace ℝ (Fin p) := fun k i ↦
    WithLp.toLp 2 fun j : Fin p ↦ (√(n k : ℝ))⁻¹ * X k i j
  let Z_sc : ∀ k, Ω k → EuclideanSpace ℝ (Fin p) := fun k ω ↦ ∑ i : Fin (n k), ε k i ω • w k i
  have hS_det : Tendsto (fun k ↦ (S k).det) atTop (𝓝 Q.det) :=
    continuous_id.matrix_det.continuousAt.tendsto.comp hX_gram
  have hS_det_pos : ∀ᶠ k in atTop, 0 < (S k).det := hS_det.eventually (lt_mem_nhds hQ.det_pos)
  have hgram_ev : Tendsto (fun k ↦ ∑ i : Fin (n k), Matrix.vecMulVec (w k i) (w k i))
      atTop (𝓝 Q) := by
    refine hX_gram.congr' ?_
    filter_upwards [hn_pos] with k hk
    ext j l
    have hnn : (0 : ℝ) ≤ (n k : ℝ) := Nat.cast_nonneg _
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul,
      Matrix.sum_apply, Matrix.vecMulVec_apply, w]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show ((√(n k : ℝ))⁻¹ * X k i j) * ((√(n k : ℝ))⁻¹ * X k i l) =
        ((√(n k : ℝ)) ^ 2)⁻¹ * (X k i j * X k i l) by ring, Real.sq_sqrt hnn]
  have hmax : ∀ δ > 0, ∀ᶠ k in atTop, ∀ i : Fin (n k), ‖w k i‖ ≤ δ := by
    intro δ hδ
    have hsup_lt := hlev.eventually (gt_mem_nhds hδ)
    filter_upwards [hn_pos, hsup_lt] with k hk hsup i
    exact (le_ciSup (Finite.bddAbove_range _) i).trans hsup.le
  have hZ₀_law : HasLaw (id : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
      (multivariateGaussian 0 (Var[(id : ℝ → ℝ); ν] • Q)) (multivariateGaussian 0 (σ ^ 2 • Q)) := by
    rw [hν_var]
    exact ⟨aemeasurable_id, Measure.map_id⟩
  have hclt_sc : TendstoInDistribution Z_sc atTop
      (id : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) P
      (multivariateGaussian 0 (σ ^ 2 • Q)) :=
    TauCeti.tendstoInDistribution_sum_smul_of_tendsto_vecMulVec hε_indep hε_law hν_L2 hν_zero
      hgram_ev hmax hZ₀_law
  have hQ_inv_cont : ContinuousAt Ring.inverse Q.det := by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hQ.det_pos.ne'
  have hS_inv : Tendsto (fun k ↦ (S k)⁻¹) atTop (𝓝 Q⁻¹) :=
    (continuousAt_matrix_inv Q hQ_inv_cont).tendsto.comp hX_gram
  have hclt_lin := tendstoInDistribution_matrix_comp_of_tendsto hclt_sc hS_inv
  have hZ_lim_law : HasLaw (fun z : EuclideanSpace ℝ (Fin p) ↦ Q⁻¹.toEuclideanLin z)
      (multivariateGaussian 0 (σ ^ 2 • Q⁻¹)) (multivariateGaussian 0 (σ ^ 2 • Q)) := by
    have hQ_unit : IsUnit Q.det := isUnit_iff_ne_zero.mpr hQ.det_pos.ne'
    have hQ_inv : Q⁻¹ * Q = 1 := Matrix.nonsing_inv_mul _ hQ_unit
    have hQ_symm : (Q⁻¹)ᵀ = Q⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, hQ.isHermitian.isSymm]
    have hS_psd : (σ ^ 2 • Q).PosSemidef := hQ.posSemidef.smul (sq_nonneg σ)
    have hlin := Ch14.mvn_linear (⟨aemeasurable_id, Measure.map_id⟩ :
      HasLaw id (multivariateGaussian 0 (σ ^ 2 • Q)) (multivariateGaussian 0 (σ ^ 2 • Q)))
      hS_psd Q⁻¹
    have hcov_eq : Q⁻¹ * (σ ^ 2 • Q) * (Q⁻¹)ᵀ = σ ^ 2 • Q⁻¹ := by
      rw [hQ_symm, Matrix.mul_smul, Matrix.smul_mul, hQ_inv, Matrix.one_mul]
    simpa only [Function.id_def, map_zero, hcov_eq] using hlin
  have htarget_eq : ∀ᶠ k in atTop, ∀ ω,
      √(n k : ℝ) • WithLp.toLp 2 (multipleOLS (X k) (fun i ↦ (X k *ᵥ β) i + ε k i ω) - β) =
        (S k)⁻¹.toEuclideanLin (Z_sc k ω) := by
    filter_upwards [hn_pos, hS_det_pos] with k hk hSk_det ω
    have hnk_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr hk
    have hGram_det : ((X k)ᵀ * X k).det ≠ 0 := by
      intro h0
      simp [S, h0] at hSk_det
    have hGram_unit : IsUnit ((X k)ᵀ * X k).det := isUnit_iff_ne_zero.mpr hGram_det
    have hGram_inv : ((X k)ᵀ * X k)⁻¹ * ((X k)ᵀ * X k) = 1 := Matrix.nonsing_inv_mul _ hGram_unit
    have hS_inv_eq : (S k)⁻¹ = (n k : ℝ) • ((X k)ᵀ * X k)⁻¹ := by
      refine Matrix.inv_eq_left_inv ?_
      dsimp only [S]
      rw [Matrix.smul_mul, Matrix.mul_smul, hGram_inv, smul_smul,
        mul_inv_cancel₀ hnk_pos.ne', one_smul]
    have hε_eq : (fun i ↦ (X k *ᵥ β) i + ε k i ω) = X k *ᵥ β + (fun i ↦ ε k i ω) := rfl
    have hols : multipleOLS (X k) (fun i ↦ (X k *ᵥ β) i + ε k i ω) - β =
        ((X k)ᵀ * X k)⁻¹ *ᵥ ((X k)ᵀ *ᵥ (fun i ↦ ε k i ω)) := by
      simp only [multipleOLS, hε_eq, Matrix.mulVec_add]
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, hGram_inv,
        Matrix.one_mulVec, add_sub_cancel_left]
    ext j
    simp only [PiLp.smul_apply, WithLp.ofLp_toLp, hols, smul_eq_mul, Matrix.toLpLin_apply]
    rw [hS_inv_eq]
    have hZ_coord : ∀ l : Fin p, Z_sc k ω l =
        (√(n k : ℝ))⁻¹ * ((X k)ᵀ *ᵥ (fun i ↦ ε k i ω)) l := fun l ↦ by
      simp only [Z_sc, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, w,
        Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    change √(n k : ℝ) * (((X k)ᵀ * X k)⁻¹ *ᵥ ((X k)ᵀ *ᵥ (fun i ↦ ε k i ω))) j =
      (((n k : ℝ) • ((X k)ᵀ * X k)⁻¹) *ᵥ (Z_sc k ω).ofLp) j
    rw [Matrix.smul_mulVec]
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, hZ_coord]
    have hfac : (n k : ℝ) * (√(n k : ℝ))⁻¹ = √(n k : ℝ) := by
      have hs : √(n k : ℝ) ^ 2 = (n k : ℝ) := Real.sq_sqrt hnk_pos.le
      field_simp [(Real.sqrt_pos.mpr hnk_pos).ne']
      exact hs.symm
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    calc √(n k : ℝ) * (((X k)ᵀ * X k)⁻¹ j l * ∑ i, (X k)ᵀ l i * ε k i ω)
        = ((n k : ℝ) * (√(n k : ℝ))⁻¹) *
            (((X k)ᵀ * X k)⁻¹ j l * ∑ i, (X k)ᵀ l i * ε k i ω) := by rw [hfac]
      _ = _ := by ring
  have hmeas_lhs : ∀ k, AEMeasurable (fun ω ↦ √(n k : ℝ) •
      WithLp.toLp 2 (multipleOLS (X k) (fun i ↦ (X k *ᵥ β) i + ε k i ω) - β)) (P k) := by
    intro k
    have hcoord : ∀ j : Fin p, AEMeasurable (fun ω ↦
        multipleOLS (X k) (fun i ↦ (X k *ᵥ β) i + ε k i ω) j - β j) (P k) := fun j ↦ by
      simp only [multipleOLS, Matrix.mulVec, dotProduct]
      have hterm : ∀ i : Fin p, AEMeasurable
          (fun ω ↦ ((X k)ᵀ * X k)⁻¹ j i *
            ∑ l : Fin (n k), (X k)ᵀ i l * ((X k *ᵥ β) l + ε k l ω)) (P k) := fun i ↦ by
        refine (Finset.aemeasurable_fun_sum Finset.univ fun l _ ↦ ?_).const_mul _
        exact (aemeasurable_const.add (hε_law k l).aemeasurable).const_mul _
      exact (Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ hterm i).sub_const _
    exact ((PiLp.continuous_toLp 2 (fun _ : Fin p ↦ ℝ)).measurable.comp_aemeasurable
      (aemeasurable_pi_iff.mpr hcoord)).const_smul (√(n k : ℝ))
  have hlim_eq :
      (⟨(multivariateGaussian 0 (σ ^ 2 • Q)).map (fun z ↦ Q⁻¹.toEuclideanLin z),
          (Measure.isProbabilityMeasure_map_iff hclt_lin.aemeasurable_limit).mpr
            inferInstance⟩ : ProbabilityMeasure (EuclideanSpace ℝ (Fin p))) =
      ⟨(multivariateGaussian 0 (σ ^ 2 • Q⁻¹)).map id, inferInstance⟩ :=
    Subtype.ext (hZ_lim_law.map_eq.trans Measure.map_id.symm)
  refine ⟨hmeas_lhs, aemeasurable_id, ?_⟩
  have hten := hclt_lin.tendsto
  dsimp only [Function.id_def] at hten
  rw [hlim_eq] at hten
  refine hten.congr' ?_
  filter_upwards [htarget_eq] with k hk
  exact Subtype.ext (congrArg (fun g ↦ (P k).map g) (funext hk).symm)

/-! ### Ref 13.18: Parametric AIC, Expected KL Risk, and Gaussian AIC / `C_p` Bridge -/

private lemma tendstoInDistribution_transfer_hasLaw {Ω Ω' Ω'' E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace Ω'']
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure Ω} {μ' : Measure Ω'} {μ'' : Measure Ω''}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] [IsProbabilityMeasure μ'']
    {X : ℕ → Ω → E} {Z₁ : Ω' → E} {Z₂ : Ω'' → E} {m : Measure E}
    (hX : TendstoInDistribution X atTop Z₁ (fun _ ↦ μ) μ')
    (hZ₁ : HasLaw Z₁ m μ') (hZ₂ : HasLaw Z₂ m μ'') :
    TendstoInDistribution X atTop Z₂ (fun _ ↦ μ) μ'' := by
  refine ⟨hX.forall_aemeasurable, hZ₂.aemeasurable, ?_⟩
  have h_eq : (⟨μ'.map Z₁, inferInstance⟩ : ProbabilityMeasure E) =
      ⟨μ''.map Z₂, inferInstance⟩ := Subtype.ext (hZ₁.map_eq.trans hZ₂.map_eq.symm)
  exact h_eq ▸ hX.tendsto

private lemma isBigOP_norm {Ω ι E : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup E]
    {μ : Measure Ω} {X : ι → Ω → E} {l : Filter ι} {r : ι → ℝ}
    (hX : IsBigOP μ X l r) :
    IsBigOP μ (fun i ω ↦ ‖X i ω‖) l r := by
  intro ε hε
  obtain ⟨M, hM, hFM⟩ := hX ε hε
  refine ⟨M, hM, ?_⟩
  filter_upwards [hFM] with i hi
  simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hi

private lemma isLittleOP_norm {Ω ι E : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup E]
    {μ : Measure Ω} {X : ι → Ω → E} {l : Filter ι} {r : ι → ℝ}
    (hX : IsLittleOP μ X l r) :
    IsLittleOP μ (fun i ω ↦ ‖X i ω‖) l r := by
  intro δ hδ
  simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hX δ hδ

private lemma isLittleOP_neg {Ω ι E : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup E]
    {μ : Measure Ω} {X : ι → Ω → E} {l : Filter ι} {r : ι → ℝ} (hX : IsLittleOP μ X l r) :
    IsLittleOP μ (fun i ω ↦ -X i ω) l r := by
  intro δ hδ
  simpa only [norm_neg] using hX δ hδ

private lemma isLittleOP_sub {Ω ι E : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup E]
    {μ : Measure Ω} {X Y : ι → Ω → E} {l : Filter ι} {r : ι → ℝ}
    (hX : IsLittleOP μ X l r) (hY : IsLittleOP μ Y l r) :
    IsLittleOP μ (fun i ω ↦ X i ω - Y i ω) l r := by
  simpa only [sub_eq_add_neg] using hX.add (isLittleOP_neg hY)

private lemma isLittleOP_const_mul {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ι → Ω → ℝ} {l : Filter ι} (c : ℝ)
    (hX : IsLittleOP μ X l (fun _ ↦ 1)) :
    IsLittleOP μ (fun i ω ↦ c * X i ω) l (fun _ ↦ 1) := by
  by_cases hc : c = 0
  · subst hc
    intro δ hδ
    have hempty : ∀ i, {ω : Ω | δ * |(1 : ℝ)| < ‖(0 : ℝ) * X i ω‖} = ∅ := fun i ↦ by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, zero_mul,
        norm_zero]
      exact mul_nonneg hδ.le (abs_nonneg _)
    simp only [hempty, measure_empty]
    exact tendsto_const_nhds
  · intro δ hδ
    have hc_pos : 0 < |c| := abs_pos.mpr hc
    refine (hX (δ / |c|) (div_pos hδ hc_pos)).congr fun i ↦ ?_
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq, abs_one, mul_one, Real.norm_eq_abs, abs_mul,
      div_lt_iff₀' hc_pos]

private lemma isLittleOP_of_norm_le {Ω ι E : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] {μ : Measure Ω} {X : ι → Ω → E} {Y : ι → Ω → ℝ}
    {l : Filter ι} (hle : ∀ᶠ i in l, ∀ ω, ‖X i ω‖ ≤ Y i ω)
    (hY : IsLittleOP μ Y l (fun _ ↦ 1)) :
    IsLittleOP μ X l (fun _ ↦ 1) := by
  intro δ hδ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hY δ hδ)
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [hle] with i hi
  refine measure_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq, abs_one, mul_one] at hω ⊢
  calc δ < ‖X i ω‖ := hω
    _ ≤ Y i ω := hi ω
    _ ≤ ‖Y i ω‖ := Real.le_norm_self _

private lemma isLittleOP_of_eventually_zero {Ω ι E : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] {μ : Measure Ω} {X : ι → Ω → E} {l : Filter ι}
    (hzero : Tendsto (fun i ↦ μ {ω | X i ω ≠ 0}) l (𝓝 0)) :
    IsLittleOP μ X l (fun _ ↦ 1) := by
  intro δ hδ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero
    (fun _ ↦ bot_le) fun i ↦ measure_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq, abs_one, mul_one] at hω ⊢
  intro hx0
  rw [hx0, norm_zero] at hω
  exact hδ.not_ge hω.le

private lemma isLittleOP_inner {Ω ι E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure Ω} {X Y : ι → Ω → E} {l : Filter ι}
    (hX : IsLittleOP μ X l (fun _ ↦ 1)) (hY : IsBigOP μ Y l (fun _ ↦ 1)) :
    IsLittleOP μ (fun i ω ↦ ⟪X i ω, Y i ω⟫) l (fun _ ↦ 1) := by
  have hmul : IsLittleOP μ (fun i ω ↦ ‖Y i ω‖ * ‖X i ω‖) l (fun _ ↦ 1) := by
    simpa only [one_mul] using (isBigOP_norm hY).mul_isLittleOP (isLittleOP_norm hX)
  refine isLittleOP_of_norm_le (.of_forall fun i ω ↦ ?_) hmul
  calc ‖⟪X i ω, Y i ω⟫‖ = |⟪X i ω, Y i ω⟫| := rfl
    _ ≤ ‖X i ω‖ * ‖Y i ω‖ := abs_real_inner_le_norm (X i ω) (Y i ω)
    _ = ‖Y i ω‖ * ‖X i ω‖ := mul_comm _ _

private lemma isLittleOP_congr_fun {Ω ι E : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup E]
    {μ : Measure Ω} {X Y : ι → Ω → E} {l : Filter ι} {r : ι → ℝ}
    (hXY : ∀ i ω, X i ω = Y i ω) (hX : IsLittleOP μ X l r) :
    IsLittleOP μ Y l r := by
  have heq : Y = X := funext fun i ↦ funext fun ω ↦ (hXY i ω).symm
  exact heq ▸ hX

private lemma isLittleOP_finsetSum {Ω ι α E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {μ : Measure Ω} {s : Finset α} {X : α → ι → Ω → E}
    {l : Filter ι} {r : ι → ℝ} (hX : ∀ a ∈ s, IsLittleOP μ (X a) l r) :
    IsLittleOP μ (fun i ω ↦ ∑ a ∈ s, X a i ω) l r := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro δ hδ
      simp only [Finset.sum_empty, norm_zero]
      have hempty : ∀ i, {ω : Ω | δ * |r i| < (0 : ℝ)} = ∅ := fun i ↦ by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        exact mul_nonneg hδ.le (abs_nonneg _)
      simp only [hempty, measure_empty]
      exact tendsto_const_nhds
  | insert a s ha ih =>
      have ha' : IsLittleOP μ (X a) l r := hX a (Finset.mem_insert_self a s)
      have hs' : IsLittleOP μ (fun i ω ↦ ∑ b ∈ s, X b i ω) l r :=
        ih fun b hb ↦ hX b (Finset.mem_insert_of_mem hb)
      refine isLittleOP_congr_fun (fun i ω ↦ (Finset.sum_insert ha).symm) (ha'.add hs')

private lemma matrix_toEuclideanCLM_opNorm_le {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    ‖M.toEuclideanLin.toContinuousLinearMap‖ ≤ ∑ i : Fin m, ∑ j : Fin n, |M i j| := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _) fun x ↦ ?_
  have hdecomp : M.toEuclideanLin x =
      ∑ i : Fin m, ((M *ᵥ x.ofLp) i) • WithLp.toLp 2 (Pi.single i (1 : ℝ)) := by
    ext k
    rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, WithLp.ofLp_sum, Finset.sum_apply,
      Finset.sum_eq_single k]
    · simp only [PiLp.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
    · intro i _ hi
      simp only [PiLp.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hi.symm, mul_zero]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  have hunit : ∀ i : Fin m,
      ‖(WithLp.toLp 2 (Pi.single i (1 : ℝ)) : EuclideanSpace ℝ (Fin m))‖ = 1 := fun i ↦ by
    rw [EuclideanSpace.norm_eq, Finset.sum_eq_single i]
    · simp [Pi.single_eq_same]
    · intro k _ hk
      simp [Pi.single_eq_of_ne hk]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  calc ‖M.toEuclideanLin.toContinuousLinearMap x‖
      = ‖M.toEuclideanLin x‖ := rfl
    _ = ‖∑ i : Fin m, ((M *ᵥ x.ofLp) i) • WithLp.toLp 2 (Pi.single i (1 : ℝ))‖ := by
        rw [hdecomp]
    _ ≤ ∑ i : Fin m, ‖((M *ᵥ x.ofLp) i) •
          (WithLp.toLp 2 (Pi.single i (1 : ℝ)) : EuclideanSpace ℝ (Fin m))‖ := norm_sum_le _ _
    _ = ∑ i : Fin m, |(M *ᵥ x.ofLp) i| := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs, hunit i, mul_one]
    _ ≤ ∑ i : Fin m, ∑ j : Fin n, |M i j| * ‖x‖ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        calc |(M *ᵥ x.ofLp) i| = |∑ j : Fin n, M i j * x j| := rfl
          _ ≤ ∑ j : Fin n, |M i j * x j| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j : Fin n, |M i j| * ‖x‖ := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x j) (abs_nonneg _)
    _ = (∑ i : Fin m, ∑ j : Fin n, |M i j|) * ‖x‖ := by
        simp only [← Finset.sum_mul]

private lemma isLittleOP_matrix_sub_of_tendstoInMeasure {Ω : Type*} {r : ℕ} [MeasurableSpace Ω]
    {μ : Measure Ω} {H : ℕ → Ω → Matrix (Fin r) (Fin r) ℝ} {I₀ : Matrix (Fin r) (Fin r) ℝ}
    (hH_prob : ∀ i j, TendstoInMeasure μ (fun n ω ↦ H n ω i j) atTop (fun _ ↦ I₀ i j)) :
    IsLittleOP μ (fun n ω ↦ (H n ω - I₀).toEuclideanLin.toContinuousLinearMap)
      atTop (fun _ ↦ 1) := by
  have hsum_o1 : IsLittleOP μ (fun n ω ↦ ∑ i : Fin r, ∑ j : Fin r, |H n ω i j - I₀ i j|)
      atTop (fun _ ↦ 1) := by
    refine isLittleOP_finsetSum fun i _ ↦ isLittleOP_finsetSum fun j _ ↦ ?_
    rw [isLittleOP_one_iff_tendstoInMeasure, tendstoInMeasure_iff_norm]
    intro ε hε
    have ht := tendstoInMeasure_iff_dist.mp (hH_prob i j) ε hε
    simp only [Real.dist_eq] at ht
    simpa only [Pi.zero_apply, sub_zero, Real.norm_eq_abs, abs_abs] using ht
  refine isLittleOP_of_norm_le (.of_forall fun n ω ↦ ?_) hsum_o1
  exact (matrix_toEuclideanCLM_opNorm_le (H n ω - I₀)).trans_eq
    (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ rfl)

private lemma euclideanSpace_norm_le_sum_abs {r : ℕ} (v : EuclideanSpace ℝ (Fin r)) :
    ‖v‖ ≤ ∑ k : Fin r, |v k| := by
  have hv : v = ∑ k : Fin r, v k • EuclideanSpace.single k (1 : ℝ) := by
    ext m
    simp [EuclideanSpace.single, Pi.single_apply]
  calc ‖v‖ = ‖∑ k : Fin r, v k • EuclideanSpace.single k (1 : ℝ)‖ := congrArg norm hv
    _ ≤ ∑ k : Fin r, ‖v k • EuclideanSpace.single k (1 : ℝ)‖ := norm_sum_le _ _
    _ = ∑ k : Fin r, |v k| := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one]

private lemma isLittleOP_of_norm_le_on_ball {Ω E Θ : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] [PseudoMetricSpace Θ]
    {μ : Measure Ω} {θ : ℕ → Ω → Θ} {θ₀ : Θ} {r_ball : ℝ} (hr : 0 < r_ball)
    (hcons : Ch06.IsWeaklyConsistent μ θ θ₀)
    {X : ℕ → Ω → E} {Y : ℕ → Ω → ℝ}
    (hle : ∀ᶠ n in atTop, ∀ ω, dist (θ n ω) θ₀ < r_ball → ‖X n ω‖ ≤ Y n ω)
    (hY : IsLittleOP μ Y atTop (fun _ ↦ 1)) :
    IsLittleOP μ X atTop (fun _ ↦ 1) := by
  intro δ hδ
  rw [ENNReal.tendsto_nhds_zero]
  intro γ hγ
  by_cases hγ_top : γ = ⊤
  · exact Eventually.of_forall fun _ ↦ hγ_top ▸ le_top
  have hγ_pos : 0 < γ.toReal := ENNReal.toReal_pos hγ.ne' hγ_top
  have hF_cons := ((tendstoInMeasure_iff_dist.mp hcons) r_ball hr).eventually
    (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hγ_pos)))
  have hF_Y := (hY δ hδ).eventually
    (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hγ_pos)))
  filter_upwards [hle, hF_cons, hF_Y] with n hle_n hcons_n hY_n
  have hsub : {ω | δ * |(1 : ℝ)| < ‖X n ω‖} ⊆
      {ω | r_ball ≤ dist (θ n ω) θ₀} ∪ {ω | δ * |(1 : ℝ)| < ‖Y n ω‖} := by
    intro ω hω
    simp only [Set.mem_union, Set.mem_ofPred_eq, abs_one, mul_one] at hω ⊢
    by_contra! hnot
    have h1 := hle_n ω hnot.1
    have h2 : Y n ω ≤ ‖Y n ω‖ := Real.le_norm_self _
    linarith
  calc μ {ω | δ * |(1 : ℝ)| < ‖X n ω‖}
      ≤ μ ({ω | r_ball ≤ dist (θ n ω) θ₀} ∪ {ω | δ * |(1 : ℝ)| < ‖Y n ω‖}) :=
        measure_mono hsub
    _ ≤ μ {ω | r_ball ≤ dist (θ n ω) θ₀} + μ {ω | δ * |(1 : ℝ)| < ‖Y n ω‖} :=
        measure_union_le _ _
    _ ≤ ENNReal.ofReal (γ.toReal / 2) + ENNReal.ofReal (γ.toReal / 2) :=
        add_le_add hcons_n.le hY_n.le
    _ = γ := by
        rw [← ENNReal.ofReal_add (half_pos hγ_pos).le (half_pos hγ_pos).le, add_halves,
          ENNReal.ofReal_toReal hγ_top]

private lemma wlln_average_tendstoInMeasure {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {P₀ : Measure α}
    {X : ℕ → Ω → α} (hindep : iIndepFun X μ) (hX : ∀ i, HasLaw (X i) P₀ μ)
    {ψ : α → ℝ} (hψ_int : Integrable ψ P₀) :
    TendstoInMeasure μ (fun (n : ℕ) ω ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ψ (X i ω))
      atTop (fun _ ↦ ∫ a, ψ a ∂P₀) := by
  have hXψ_int : Integrable (fun ω ↦ ψ (X 0 ω)) μ := (hX 0).integrable_comp hψ_int
  have hmean : μ[fun ω ↦ ψ (X 0 ω)] = ∫ a, ψ a ∂P₀ := by
    have hm : AEStronglyMeasurable ψ (μ.map (X 0)) := by
      rw [(hX 0).map_eq]
      exact hψ_int.aestronglyMeasurable
    rw [← integral_map (hX 0).aemeasurable hm, (hX 0).map_eq]
  let ψm : α → ℝ := hψ_int.aemeasurable.mk ψ
  have hψm_meas : Measurable ψm := hψ_int.aemeasurable.measurable_mk
  have hψ_ae : ψ =ᵐ[P₀] ψm := hψ_int.aemeasurable.ae_eq_mk
  have hqmp : ∀ i, QuasiMeasurePreserving (X i) μ P₀ := fun i ↦
    ⟨(hX i).aemeasurable, (hX i).map_eq ▸ Measure.AbsolutelyContinuous.rfl⟩
  have hXψ_ae : ∀ i, (fun ω ↦ ψ (X i ω)) =ᵐ[μ] fun ω ↦ ψm (X i ω) := fun i ↦
    (hqmp i).ae hψ_ae
  have hXψ_indep : Pairwise fun i₁ i₂ ↦
      IndepFun (fun ω ↦ ψ (X i₁ ω)) (fun ω ↦ ψ (X i₂ ω)) μ := fun i₁ i₂ hij ↦
    ((hindep.indepFun hij).comp hψm_meas hψm_meas).congr (hXψ_ae i₁).symm (hXψ_ae i₂).symm
  have hψm_map : ∀ i, AEMeasurable ψm (μ.map (X i)) := fun i ↦ by
    rw [(hX i).map_eq]
    exact hψm_meas.aemeasurable
  have hXψ_ident : ∀ i, IdentDistrib (fun ω ↦ ψ (X i ω)) (fun ω ↦ ψ (X 0 ω)) μ μ := fun i ↦ by
    have hae_i : AEMeasurable (fun ω ↦ ψ (X i ω)) μ :=
      (hψm_meas.comp_aemeasurable (hX i).aemeasurable).congr (hXψ_ae i).symm
    have hae_0 : AEMeasurable (fun ω ↦ ψ (X 0 ω)) μ :=
      (hψm_meas.comp_aemeasurable (hX 0).aemeasurable).congr (hXψ_ae 0).symm
    refine ⟨hae_i, hae_0, ?_⟩
    rw [Measure.map_congr (hXψ_ae i), Measure.map_congr (hXψ_ae 0)]
    change Measure.map (ψm ∘ X i) μ = Measure.map (ψm ∘ X 0) μ
    rw [← AEMeasurable.map_map_of_aemeasurable (hψm_map i) (hX i).aemeasurable,
      ← AEMeasurable.map_map_of_aemeasurable (hψm_map 0) (hX 0).aemeasurable,
      (hX i).map_eq, (hX 0).map_eq]
  have hwlln := Ch05.weak_law_of_large_numbers hXψ_int hXψ_indep hXψ_ident
  rw [tendstoInMeasure_iff_dist] at hwlln ⊢
  intro ε hε
  refine (hwlln ε hε).congr fun n ↦ ?_
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, Real.dist_eq, div_eq_mul_inv, mul_comm _ (n : ℝ)⁻¹]
  rw [hmean]

private lemma taylor_second_order_lagrange {f f' f'' : ℝ → ℝ} {a b : ℝ} (hab : a ≠ b)
    (hf : ∀ u ∈ Set.uIcc a b, HasDerivAt f (f' u) u)
    (hf' : ∀ u ∈ Set.uIcc a b, HasDerivAt f' (f'' u) u) :
    ∃ ξ ∈ Set.uIoo a b,
      f b - f a - f' a * (b - a) = (1 / 2) * f'' ξ * (b - a) ^ 2 := by
  let φ : ℝ → ℝ := fun t ↦ f b - f t - f' t * (b - t)
  let ψ : ℝ → ℝ := fun t ↦ (b - t) ^ 2
  have hφ_cont : ContinuousOn φ (Set.uIcc a b) := fun t ht ↦ by
    have hc1 := (hf t ht).continuousAt
    have hc2 := (hf' t ht).continuousAt
    exact (continuousAt_const.sub hc1 |>.sub (hc2.mul (continuousAt_const.sub continuousAt_id)))
      |>.continuousWithinAt
  have hψ_cont : ContinuousOn ψ (Set.uIcc a b) := by fun_prop
  have hφ_deriv : ∀ t ∈ Set.uIoo a b, HasDerivAt φ (-f'' t * (b - t)) t := fun t ht ↦ by
    have ht' : t ∈ Set.uIcc a b := Set.uIoo_subset_uIcc_self ht
    have hb_sub : HasDerivAt (fun u ↦ b - u) (-1) t :=
      ((hasDerivAt_const t b).sub (hasDerivAt_id t)).congr_deriv (by ring)
    have hd_prod : HasDerivAt (fun u ↦ f' u * (b - u))
        (f'' t * (b - t) + f' t * (-1)) t :=
      (hf' t ht').mul hb_sub
    have hd := ((hasDerivAt_const t (f b)).sub (hf t ht')).sub hd_prod
    refine hd.congr_deriv ?_
    ring
  have hψ_deriv : ∀ t ∈ Set.uIoo a b, HasDerivAt ψ (-2 * (b - t)) t := fun t _ ↦ by
    have hb_sub : HasDerivAt (fun u ↦ b - u) (-1) t :=
      ((hasDerivAt_const t b).sub (hasDerivAt_id t)).congr_deriv (by ring)
    have hd := hb_sub.pow 2
    refine hd.congr_deriv ?_
    ring
  let m : ℝ := min a b
  let M : ℝ := max a b
  have hmM : m < M := min_lt_max.mpr hab
  have huIcc : Set.Icc m M = Set.uIcc a b := rfl
  have huIoo : Set.Ioo m M = Set.uIoo a b := rfl
  obtain ⟨ξ, hξ, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope φ (fun t ↦ -f'' t * (b - t))
    hmM (huIcc ▸ hφ_cont) (fun t ht ↦ hφ_deriv t (huIoo ▸ ht))
    ψ (fun t ↦ -2 * (b - t)) (huIcc ▸ hψ_cont) (fun t ht ↦ hψ_deriv t (huIoo ▸ ht))
  have hξ' : ξ ∈ Set.uIoo a b := huIoo ▸ hξ
  have hne : b - ξ ≠ 0 := by
    intro h0
    have hxb : b = ξ := sub_eq_zero.mp h0
    rw [← hxb] at hξ
    rcases le_or_gt a b with hle | hgt
    · simp [m, M, min_eq_left hle, max_eq_right hle] at hξ
    · simp [m, M, min_eq_right hgt.le, max_eq_left hgt.le] at hξ
  have h2ne : -2 * (b - ξ) ≠ 0 := mul_ne_zero (by norm_num) hne
  refine ⟨ξ, hξ', ?_⟩
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · have hm : m = a := min_eq_left hlt.le
    have hM : M = b := max_eq_right hlt.le
    rw [hm, hM] at hratio
    have hφb : φ b = 0 := by simp [φ]
    have hψb : ψ b = 0 := by simp [ψ]
    rw [hφb, hψb] at hratio
    have hmul : (f b - f a - f' a * (b - a)) * (-2 * (b - ξ)) =
        ((1 / 2) * f'' ξ * (b - a) ^ 2) * (-2 * (b - ξ)) := by
      dsimp only [φ, ψ] at hratio
      linarith
    exact mul_right_cancel₀ h2ne hmul
  · have hm : m = b := min_eq_right hgt.le
    have hM : M = a := max_eq_left hgt.le
    rw [hm, hM] at hratio
    have hφb : φ b = 0 := by simp [φ]
    have hψb : ψ b = 0 := by simp [ψ]
    rw [hφb, hψb] at hratio
    have hmul : (f b - f a - f' a * (b - a)) * (-2 * (b - ξ)) =
        ((1 / 2) * f'' ξ * (b - a) ^ 2) * (-2 * (b - ξ)) := by
      dsimp only [φ, ψ] at hratio
      linarith
    exact mul_right_cancel₀ h2ne hmul

private lemma local_log_second_order_taylor {α : Type*} {p : ℕ}
    {f : EuclideanSpace ℝ (Fin p) → α → ℝ} {θ₀ : EuclideanSpace ℝ (Fin p)}
    {r_ball : ℝ}
    (hdiff_log : ∀ u ∈ Metric.ball θ₀ r_ball, ∀ a, DifferentiableAt ℝ (fun w ↦ Real.log (f w a)) u)
    (hdiff_score : ∀ u ∈ Metric.ball θ₀ r_ball, ∀ a (k : Fin p),
      DifferentiableAt ℝ (fun w ↦ (Ch09.vecScore f w a) k) u)
    {M : α → ℝ}
    (hM_lip : ∀ u ∈ Metric.ball θ₀ r_ball, ∀ a (k l : Fin p),
      |Ch09.vecHessianEntry f u a k l - Ch09.vecHessianEntry f θ₀ a k l| ≤ M a * dist u θ₀)
    {u : EuclideanSpace ℝ (Fin p)} (hu : u ∈ Metric.ball θ₀ r_ball) (a : α) :
    let d : EuclideanSpace ℝ (Fin p) := u - θ₀
    |Real.log (f u a) - Real.log (f θ₀ a) - ⟪Ch09.vecScore f θ₀ a, d⟫ -
        (1 / 2) * ∑ k : Fin p, ∑ l : Fin p,
          Ch09.vecHessianEntry f θ₀ a k l * d l * d k| ≤
      (1 / 2) * (p : ℝ) ^ 2 * |M a| * ‖d‖ ^ 3 := by
  intro d
  by_cases hd0 : d = 0
  · have hu_eq : u = θ₀ := sub_eq_zero.mp hd0
    simp [hd0, hu_eq]
  · have hu_ball : dist u θ₀ < r_ball := Metric.mem_ball.mp hu
    have hpt_ball : ∀ t ∈ Set.Icc (0 : ℝ) 1, θ₀ + t • d ∈ Metric.ball θ₀ r_ball := fun t ht ↦ by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
      calc t * ‖d‖ ≤ 1 * ‖d‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg d)
        _ = ‖d‖ := one_mul _
        _ < r_ball := by simpa only [d, ← dist_eq_norm] using hu_ball
    have hγ : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ θ₀ + s • d) d t := fun t ↦ by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const d).const_add θ₀
    have hd_exp : d = ∑ l : Fin p, d l • EuclideanSpace.single l (1 : ℝ) := by
      ext m
      simp [EuclideanSpace.single, Pi.single_apply]
    have h_sc_deriv : ∀ k : Fin p, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ (Ch09.vecScore f (θ₀ + s • d) a) k)
          (∑ l : Fin p, Ch09.vecHessianEntry f (θ₀ + t • d) a k l * d l) t := fun k t ht ↦ by
      have hfd := (hdiff_score (θ₀ + t • d) (hpt_ball t ht) a k).hasFDerivAt
      have hc := hfd.comp_hasDerivAt t (hγ t)
      have hlin : fderiv ℝ (fun w ↦ (Ch09.vecScore f w a) k) (θ₀ + t • d) d =
          ∑ l : Fin p, Ch09.vecHessianEntry f (θ₀ + t • d) a k l * d l := by
        conv_lhs => arg 2; rw [hd_exp]
        rw [map_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [map_smul, smul_eq_mul, mul_comm]
        rfl
      rw [hlin] at hc
      exact hc
    let φ : ℝ → ℝ := fun t ↦ Real.log (f (θ₀ + t • d) a)
    let φ' : ℝ → ℝ := fun t ↦ ∑ k : Fin p, (Ch09.vecScore f (θ₀ + t • d) a) k * d k
    let φ'' : ℝ → ℝ := fun t ↦ ∑ k : Fin p, ∑ l : Fin p,
      Ch09.vecHessianEntry f (θ₀ + t • d) a k l * d l * d k
    have hφ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := fun t ht ↦ by
      have hfd := (hdiff_log (θ₀ + t • d) (hpt_ball t ht) a).hasFDerivAt
      have hc := hfd.comp_hasDerivAt t (hγ t)
      have hlin : fderiv ℝ (fun w ↦ Real.log (f w a)) (θ₀ + t • d) d =
          ∑ k : Fin p, (Ch09.vecScore f (θ₀ + t • d) a) k * d k := by
        conv_lhs => arg 2; rw [hd_exp]
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [map_smul, smul_eq_mul, mul_comm]
        rfl
      rw [hlin] at hc
      exact hc
    have hφ'_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ' (φ'' t) t := fun t ht ↦ by
      refine HasDerivAt.fun_sum fun k _ ↦ ?_
      have hhd := (h_sc_deriv k t ht).mul_const (d k)
      simpa only [Finset.sum_mul] using hhd
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := taylor_second_order_lagrange zero_ne_one
      (fun t ht ↦ hφ_deriv t (Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1) ▸ ht))
      (fun t ht ↦ hφ'_deriv t (Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1) ▸ ht))
    have hξ_Ioo : ξ ∈ Set.Ioo (0 : ℝ) 1 := by
      rwa [Set.uIoo_of_lt (by norm_num : (0 : ℝ) < 1)] at hξ_mem
    have hφ1 : φ 1 = Real.log (f u a) := by
      simp only [φ, one_smul, d, add_sub_cancel]
    have hφ0 : φ 0 = Real.log (f θ₀ a) := by
      simp only [φ, zero_smul, add_zero]
    have hφ'0 : φ' 0 = ⟪Ch09.vecScore f θ₀ a, d⟫ := by
      simp only [φ', zero_smul, add_zero]
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
      exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    have hrem : Real.log (f u a) - Real.log (f θ₀ a) - ⟪Ch09.vecScore f θ₀ a, d⟫ -
        (1 / 2) * ∑ k : Fin p, ∑ l : Fin p, Ch09.vecHessianEntry f θ₀ a k l * d l * d k =
        (1 / 2) * (φ'' ξ - φ'' 0) := by
      rw [← hφ1, ← hφ0, ← hφ'0]
      have hφ''0 : φ'' 0 = ∑ k : Fin p, ∑ l : Fin p,
          Ch09.vecHessianEntry f θ₀ a k l * d l * d k := by
        simp only [φ'', zero_smul, add_zero]
      rw [← hφ''0]
      linarith [hξ_eq]
    have h_ξ_dist : dist (θ₀ + ξ • d) θ₀ ≤ ‖d‖ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hξ_Ioo.1.le]
      calc ξ * ‖d‖ ≤ 1 * ‖d‖ := mul_le_mul_of_nonneg_right hξ_Ioo.2.le (norm_nonneg d)
        _ = ‖d‖ := one_mul _
    rw [hrem, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      mul_assoc (1 / 2 : ℝ), mul_assoc (1 / 2 : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hsub : φ'' ξ - φ'' 0 = ∑ k : Fin p, ∑ l : Fin p,
        (Ch09.vecHessianEntry f (θ₀ + ξ • d) a k l -
          Ch09.vecHessianEntry f θ₀ a k l) * d l * d k := by
      simp only [φ'', zero_smul, add_zero, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hsub]
    calc |∑ k : Fin p, ∑ l : Fin p,
          (Ch09.vecHessianEntry f (θ₀ + ξ • d) a k l -
            Ch09.vecHessianEntry f θ₀ a k l) * d l * d k|
        ≤ ∑ k : Fin p, ∑ l : Fin p,
          |(Ch09.vecHessianEntry f (θ₀ + ξ • d) a k l -
            Ch09.vecHessianEntry f θ₀ a k l) * d l * d k| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun k _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _k : Fin p, ∑ _l : Fin p, |M a| * ‖d‖ ^ 3 := by
          refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ ?_
          rw [abs_mul, abs_mul]
          have hM_i := (hM_lip (θ₀ + ξ • d) (hpt_ball ξ (Set.Ioo_subset_Icc_self hξ_Ioo))
            a k l).trans (mul_le_mul (le_abs_self _) h_ξ_dist dist_nonneg (abs_nonneg _))
          have hdl : |d l| ≤ ‖d‖ := by
            simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le d l
          have hdk : |d k| ≤ ‖d‖ := by
            simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le d k
          calc |Ch09.vecHessianEntry f (θ₀ + ξ • d) a k l -
                  Ch09.vecHessianEntry f θ₀ a k l| * |d l| * |d k|
              ≤ (|M a| * ‖d‖) * ‖d‖ * ‖d‖ := by gcongr
            _ = |M a| * ‖d‖ ^ 3 := by ring
      _ = (p : ℝ) ^ 2 * |M a| * ‖d‖ ^ 3 := by
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          ring

private lemma emp_score_first_order_taylor {α : Type*} {p : ℕ}
    {f : EuclideanSpace ℝ (Fin p) → α → ℝ} {θ₀ : EuclideanSpace ℝ (Fin p)}
    {r_ball : ℝ}
    (hdiff_score : ∀ u ∈ Metric.ball θ₀ r_ball, ∀ a (k : Fin p),
      DifferentiableAt ℝ (fun w ↦ (Ch09.vecScore f w a) k) u)
    {M : α → ℝ}
    (hM_lip : ∀ u ∈ Metric.ball θ₀ r_ball, ∀ a (k l : Fin p),
      |Ch09.vecHessianEntry f u a k l - Ch09.vecHessianEntry f θ₀ a k l| ≤ M a * dist u θ₀)
    {n : ℕ} (hn : 1 ≤ n) (x : ℕ → α) {θ_hat : EuclideanSpace ℝ (Fin p)}
    (hd_ball : dist θ_hat θ₀ < r_ball) :
    let d : EuclideanSpace ℝ (Fin p) := θ_hat - θ₀
    let δ : EuclideanSpace ℝ (Fin p) := √(n : ℝ) • d
    let S_n : EuclideanSpace ℝ (Fin p) :=
      √(n : ℝ) • ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ch09.vecScore f θ₀ (x i))
    let H_emp : Matrix (Fin p) (Fin p) ℝ := Matrix.of fun k j ↦
      -(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Ch09.vecHessianEntry f θ₀ (x i) k j
    let absM : ℝ := (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, |M (x i)|
    ‖H_emp.toEuclideanLin δ +
        √(n : ℝ) • ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ch09.vecScore f θ_hat (x i)) - S_n‖ ≤
      (p : ℝ) ^ 2 * absM * ‖d‖ * ‖δ‖ := by
  intro d δ S_n H_emp absM
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hpt_ball : ∀ t ∈ Set.Icc (0 : ℝ) 1, θ₀ + t • d ∈ Metric.ball θ₀ r_ball := fun t ht ↦ by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
    calc t * ‖d‖ ≤ 1 * ‖d‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg d)
      _ = ‖d‖ := one_mul _
      _ < r_ball := by simpa only [d, ← dist_eq_norm] using hd_ball
  have hγ : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ θ₀ + s • d) d t := fun t ↦ by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const d).const_add θ₀
  have hd_exp : d = ∑ l : Fin p, d l • EuclideanSpace.single l (1 : ℝ) := by
    ext m
    simp [EuclideanSpace.single, Pi.single_apply]
  have h_sc_deriv : ∀ a (k : Fin p) t, t ∈ Set.Icc (0 : ℝ) 1 →
      HasDerivAt (fun s : ℝ ↦ (Ch09.vecScore f (θ₀ + s • d) a) k)
        (∑ l : Fin p, Ch09.vecHessianEntry f (θ₀ + t • d) a k l * d l) t := fun a k t ht ↦ by
    have hfd := (hdiff_score (θ₀ + t • d) (hpt_ball t ht) a k).hasFDerivAt
    have hc := hfd.comp_hasDerivAt t (hγ t)
    have hlin : fderiv ℝ (fun w ↦ (Ch09.vecScore f w a) k) (θ₀ + t • d) d =
        ∑ l : Fin p, Ch09.vecHessianEntry f (θ₀ + t • d) a k l * d l := by
      conv_lhs => arg 2; rw [hd_exp]
      rw [map_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [map_smul, smul_eq_mul, mul_comm]
      rfl
    rwa [← hlin]
  let u₀ : EuclideanSpace ℝ (Fin p) := (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ch09.vecScore f θ₀ (x i)
  let u₁ : EuclideanSpace ℝ (Fin p) :=
    (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ch09.vecScore f θ_hat (x i)
  have hcoord : ∀ k : Fin p, |H_emp.toEuclideanLin d k + u₁ k - u₀ k| ≤
      (p : ℝ) * absM * ‖d‖ ^ 2 := fun k ↦ by
    let Φ : ℝ → ℝ := fun t ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
      (Ch09.vecScore f (θ₀ + t • d) (x i)) k
    have hΦ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt Φ ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        ∑ l : Fin p, Ch09.vecHessianEntry f (θ₀ + t • d) (x i) k l * d l) t :=
      fun t ht ↦ (HasDerivAt.fun_sum fun i _ ↦ h_sc_deriv (x i) k t ht).const_mul (n : ℝ)⁻¹
    have hΦ_cont : ContinuousOn Φ (Set.Icc 0 1) := fun t ht ↦
      (hΦ_deriv t ht).continuousAt.continuousWithinAt
    obtain ⟨t, ht_mem, ht_eq⟩ := exists_hasDerivAt_eq_slope Φ _ zero_lt_one hΦ_cont
      fun t ht ↦ hΦ_deriv t (Set.Ioo_subset_Icc_self ht)
    have hΦ1 : Φ 1 = u₁ k := by
      simp only [Φ, one_smul, u₁, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum,
        Finset.sum_apply, show θ₀ + d = θ_hat by dsimp only [d]; abel]
    have hΦ0 : Φ 0 = u₀ k := by
      simp only [Φ, zero_smul, add_zero, u₀, PiLp.smul_apply, smul_eq_mul,
        WithLp.ofLp_sum, Finset.sum_apply]
    have hu_diff : u₁ k - u₀ k = ∑ l : Fin p, ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        Ch09.vecHessianEntry f (θ₀ + t • d) (x i) k l) * d l := by
      rw [← hΦ1, ← hΦ0]
      rw [sub_zero, div_one, Finset.sum_comm, Finset.mul_sum] at ht_eq
      rw [← ht_eq]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [← Finset.sum_mul, mul_assoc]
    have hH_coord : H_emp.toEuclideanLin d k = ∑ l : Fin p,
        (-(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Ch09.vecHessianEntry f θ₀ (x i) k l) * d l := by
      rfl
    have hsum_eq : H_emp.toEuclideanLin d k + (u₁ k - u₀ k) = ∑ l : Fin p,
        ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
          (Ch09.vecHessianEntry f (θ₀ + t • d) (x i) k l -
            Ch09.vecHessianEntry f θ₀ (x i) k l)) * d l := by
      rw [hH_coord, hu_diff, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.sum_sub_distrib]
      ring
    have h_t_dist : dist (θ₀ + t • d) θ₀ ≤ ‖d‖ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_mem.1.le]
      calc t * ‖d‖ ≤ 1 * ‖d‖ := mul_le_mul_of_nonneg_right ht_mem.2.le (norm_nonneg d)
        _ = ‖d‖ := one_mul _
    rw [show H_emp.toEuclideanLin d k + u₁ k - u₀ k = H_emp.toEuclideanLin d k + (u₁ k - u₀ k)
      by ring, hsum_eq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ l : Fin p, |((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
          (Ch09.vecHessianEntry f (θ₀ + t • d) (x i) k l -
            Ch09.vecHessianEntry f θ₀ (x i) k l)) * d l|
        ≤ ∑ l : Fin p, (absM * ‖d‖) * ‖d‖ := by
          refine Finset.sum_le_sum fun l _ ↦ ?_
          rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
          refine mul_le_mul ?_ (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le d l)
            (abs_nonneg _) (mul_nonneg (mul_nonneg (inv_nonneg.mpr hn_pos.le)
              (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)) (norm_nonneg d))
          calc (n : ℝ)⁻¹ * |∑ i ∈ Finset.range n,
                (Ch09.vecHessianEntry f (θ₀ + t • d) (x i) k l -
                  Ch09.vecHessianEntry f θ₀ (x i) k l)|
              ≤ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, |M (x i)| * ‖d‖ := by
                refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hn_pos.le)
                refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
                have hbd := hM_lip (θ₀ + t • d) (hpt_ball t (Set.Ioo_subset_Icc_self ht_mem))
                  (x i) k l
                exact hbd.trans (mul_le_mul (le_abs_self _) h_t_dist dist_nonneg (abs_nonneg _))
            _ = absM * ‖d‖ := by rw [← Finset.sum_mul, mul_assoc]
      _ = (p : ℝ) * absM * ‖d‖ ^ 2 := by
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          ring
  have hnorm_d : ‖H_emp.toEuclideanLin d + u₁ - u₀‖ ≤ (p : ℝ) ^ 2 * absM * ‖d‖ ^ 2 := by
    calc ‖H_emp.toEuclideanLin d + u₁ - u₀‖
        ≤ ∑ k : Fin p, |(H_emp.toEuclideanLin d + u₁ - u₀) k| :=
          euclideanSpace_norm_le_sum_abs _
      _ ≤ ∑ _k : Fin p, (p : ℝ) * absM * ‖d‖ ^ 2 := Finset.sum_le_sum fun k _ ↦ hcoord k
      _ = (p : ℝ) ^ 2 * absM * ‖d‖ ^ 2 := by
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          ring
  have hsm : H_emp.toEuclideanLin δ +
        √(n : ℝ) • ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ch09.vecScore f θ_hat (x i)) - S_n =
      √(n : ℝ) • (H_emp.toEuclideanLin d + u₁ - u₀) := by
    dsimp only [δ, S_n, u₀, u₁]
    rw [map_smul, smul_sub, smul_add]
  rw [hsm, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg n)]
  calc √(n : ℝ) * ‖H_emp.toEuclideanLin d + u₁ - u₀‖
      ≤ √(n : ℝ) * ((p : ℝ) ^ 2 * absM * ‖d‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hnorm_d (Real.sqrt_nonneg n)
    _ = (p : ℝ) ^ 2 * absM * ‖d‖ * (√(n : ℝ) * ‖d‖) := by ring
    _ = (p : ℝ) ^ 2 * absM * ‖d‖ * ‖δ‖ := by
        rw [show ‖δ‖ = √(n : ℝ) * ‖d‖ by rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg n)]]

/-- **Akaike Information Criterion (AIC)** (Wasserman, Theorem 13.18 / Eq. (13.19)):
`aicScore f p θ_hat x = ℓ_n(θ_hat; x) - p`. -/
noncomputable def aicScore {Θ α : Type*} {n : ℕ} (f : Θ → α → ℝ) (p : ℕ) (θ_hat : Θ)
    (x : Fin n → α) : ℝ :=
  Ch09.logLikelihoodSum f θ_hat x - (p : ℝ)

/-- **Expected Out-of-Sample Single-Observation Log-Likelihood** (Wasserman, Theorem 13.18):
`g(θ) = 𝔼_{θ₀}[log f(X*; θ)]`. -/
noncomputable def expectedLogLik {Θ α : Type*} [MeasurableSpace α] (P : Θ → Measure α)
    (f : Θ → α → ℝ) (θ₀ θ : Θ) : ℝ :=
  ∫ a, Real.log (f θ a) ∂(P θ₀)

/-- **KL Risk Identity for Expected Log-Likelihood** (Wasserman, §13.4 / Eq. (13.19)):
`KL(P_{θ₀} ‖ P_θ) = 𝔼_{θ₀}[log f(X*; θ₀)] - 𝔼_{θ₀}[log f(X*; θ)]`. -/
theorem expectedLogLik_sub_eq_klDiv {Θ α : Type*} [MeasurableSpace α]
    {P : Θ → Measure α} {ν : Measure α} {f : Θ → α → ℝ} {θ₀ θ : Θ}
    [IsProbabilityMeasure (P θ₀)] [IsProbabilityMeasure (P θ)] [SigmaFinite ν]
    (h₀ : TauCeti.HasDensity (P θ₀) ν (f θ₀)) (h₁ : TauCeti.HasDensity (P θ) ν (f θ))
    (hpos₀ : ∀ᵐ a ∂ν, 0 < f θ₀ a) (hpos₁ : ∀ᵐ a ∂ν, 0 < f θ a)
    (hint₀ : Integrable (fun a ↦ Real.log (f θ₀ a)) (P θ₀))
    (hint₁ : Integrable (fun a ↦ Real.log (f θ a)) (P θ₀)) :
    InformationTheory.klDiv (P θ₀) (P θ) =
        ENNReal.ofReal (expectedLogLik P f θ₀ θ₀ - expectedLogLik P f θ₀ θ) ∧
      (InformationTheory.klDiv (P θ₀) (P θ)).toReal =
        expectedLogLik P f θ₀ θ₀ - expectedLogLik P f θ₀ θ := by
  have hpos₀_P : ∀ᵐ a ∂(P θ₀), 0 < f θ₀ a := h₀.absolutelyContinuous.ae_le hpos₀
  have hpos₁_P : ∀ᵐ a ∂(P θ₀), 0 < f θ a := h₀.absolutelyContinuous.ae_le hpos₁
  have hlog_div : (fun a ↦ Real.log (f θ₀ a / f θ a)) =ᵐ[P θ₀]
      fun a ↦ Real.log (f θ₀ a) - Real.log (f θ a) := by
    filter_upwards [hpos₀_P, hpos₁_P] with a ha0 ha1
    exact Real.log_div ha0.ne' ha1.ne'
  have hint_div : Integrable (fun a ↦ Real.log (f θ₀ a / f θ a)) (P θ₀) :=
    (hint₀.sub hint₁).congr hlog_div.symm
  have hkl := Ch09.klDiv_eq_ofReal_integral_log_div h₀ h₁ hpos₁ hint_div
  have hnn := Ch09.integral_log_div_nonneg h₀ h₁ hpos₁ hint_div
  have hint_eq : ∫ a, Real.log (f θ₀ a / f θ a) ∂(P θ₀) =
      expectedLogLik P f θ₀ θ₀ - expectedLogLik P f θ₀ θ := by
    rw [integral_congr_ae hlog_div, integral_sub hint₀ hint₁]
    rfl
  rw [hint_eq] at hkl hnn
  exact ⟨hkl, by rw [hkl, ENNReal.toReal_ofReal hnn]⟩

private lemma expectedLogLik_second_order_taylor {α : Type*} {p : ℕ} [MeasurableSpace α]
    {P : EuclideanSpace ℝ (Fin p) → Measure α} {θ₀ : EuclideanSpace ℝ (Fin p)}
    [IsProbabilityMeasure (P θ₀)] {f : EuclideanSpace ℝ (Fin p) → α → ℝ}
    (hmem : MemLp (Ch09.vecScore f θ₀) 2 (P θ₀))
    (hzero : ∫ a, Ch09.vecScore f θ₀ a ∂(P θ₀) = 0)
    {r_ball : ℝ}
    (hdiff_log : ∀ u ∈ Metric.ball θ₀ r_ball, ∀ a, DifferentiableAt ℝ (fun w ↦ Real.log (f w a)) u)
    (hdiff_score : ∀ u ∈ Metric.ball θ₀ r_ball, ∀ a (k : Fin p),
      DifferentiableAt ℝ (fun w ↦ (Ch09.vecScore f w a) k) u)
    (hlog0_int : Integrable (fun a ↦ Real.log (f θ₀ a)) (P θ₀))
    (hlog_meas : ∀ u ∈ Metric.ball θ₀ r_ball,
      AEStronglyMeasurable (fun a ↦ Real.log (f u a)) (P θ₀))
    (hhess_int : ∀ k l : Fin p, Integrable (fun a ↦ Ch09.vecHessianEntry f θ₀ a k l) (P θ₀))
    (hhess_mean : ∀ k l : Fin p,
      ∫ a, Ch09.vecHessianEntry f θ₀ a k l ∂(P θ₀) = -Ch09.fisherInfoMatrix P f θ₀ k l)
    {M : α → ℝ} (hM_int : Integrable M (P θ₀))
    (hM_lip : ∀ u ∈ Metric.ball θ₀ r_ball, ∀ a (k l : Fin p),
      |Ch09.vecHessianEntry f u a k l - Ch09.vecHessianEntry f θ₀ a k l| ≤ M a * dist u θ₀)
    {u : EuclideanSpace ℝ (Fin p)} (hu : u ∈ Metric.ball θ₀ r_ball) :
    let d : EuclideanSpace ℝ (Fin p) := u - θ₀
    |expectedLogLik P f θ₀ θ₀ - expectedLogLik P f θ₀ u -
        (1 / 2) * ⟪(Ch09.fisherInfoMatrix P f θ₀).toEuclideanLin d, d⟫| ≤
      (1 / 2) * (p : ℝ) ^ 2 * (∫ a, |M a| ∂(P θ₀)) * ‖d‖ ^ 3 := by
  intro d
  let I₀ : Matrix (Fin p) (Fin p) ℝ := Ch09.fisherInfoMatrix P f θ₀
  have hscore_int : Integrable (Ch09.vecScore f θ₀) (P θ₀) := hmem.integrable one_le_two
  have hsc_coord_int : ∀ k : Fin p, Integrable (fun a ↦ (Ch09.vecScore f θ₀ a) k) (P θ₀) :=
    fun k ↦ (EuclideanSpace.proj (𝕜 := ℝ) k).integrable_comp hscore_int
  have hsc_coord_zero : ∀ k : Fin p, ∫ a, (Ch09.vecScore f θ₀ a) k ∂(P θ₀) = 0 := fun k ↦ by
    have hcomm := (EuclideanSpace.proj (𝕜 := ℝ) k).integral_comp_comm hscore_int
    rw [hzero, map_zero] at hcomm
    exact hcomm
  have hinner_int : Integrable (fun a ↦ ⟪Ch09.vecScore f θ₀ a, d⟫) (P θ₀) := by
    have heq : (fun a ↦ ⟪Ch09.vecScore f θ₀ a, d⟫) =
        fun a ↦ ∑ k : Fin p, d k * (Ch09.vecScore f θ₀ a) k := by
      ext a
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    rw [heq]
    exact integrable_finset_sum' fun k _ ↦ (hsc_coord_int k).const_mul (d k)
  have hinner_mean : ∫ a, ⟪Ch09.vecScore f θ₀ a, d⟫ ∂(P θ₀) = 0 := by
    have heq : (fun a ↦ ⟪Ch09.vecScore f θ₀ a, d⟫) =
        fun a ↦ ∑ k : Fin p, d k * (Ch09.vecScore f θ₀ a) k := by
      ext a
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    rw [heq, integral_finset_sum' fun k _ ↦ (hsc_coord_int k).const_mul (d k)]
    simp_rw [integral_const_mul, hsc_coord_zero, mul_zero, Finset.sum_const_zero]
  have hquad_int : Integrable (fun a ↦ (1 / 2) * ∑ k : Fin p, ∑ l : Fin p,
      Ch09.vecHessianEntry f θ₀ a k l * d l * d k) (P θ₀) := by
    refine (integrable_finset_sum' fun k _ ↦ integrable_finset_sum' fun l _ ↦ ?_).const_mul _
    exact ((hhess_int k l).mul_const (d l)).mul_const (d k)
  have hquad_mean : (∫ a, (1 / 2) * ∑ k : Fin p, ∑ l : Fin p,
      Ch09.vecHessianEntry f θ₀ a k l * d l * d k ∂(P θ₀)) =
      -(1 / 2) * ⟪I₀.toEuclideanLin d, d⟫ := by
    rw [integral_const_mul, integral_finset_sum' fun k _ ↦ integrable_finset_sum' fun l _ ↦
      ((hhess_int k l).mul_const (d l)).mul_const (d k)]
    have hrow : ∀ k : Fin p,
        (∫ a, ∑ l : Fin p, Ch09.vecHessianEntry f θ₀ a k l * d l * d k ∂(P θ₀)) =
          ∑ l : Fin p, (-I₀ k l) * d l * d k := fun k ↦ by
      rw [integral_finset_sum' fun l _ ↦ ((hhess_int k l).mul_const (d l)).mul_const (d k)]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [integral_mul_const, integral_mul_const, hhess_mean k l]
    simp_rw [hrow]
    have hqf : ⟪I₀.toEuclideanLin d, d⟫ = ∑ k : Fin p, ∑ l : Fin p, I₀ k l * d l * d k := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change d k * ∑ l : Fin p, I₀ k l * d l = _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hqf]
    simp_rw [neg_mul, Finset.sum_neg_distrib]
    ring
  have hbound_int : Integrable (fun a ↦ (1 / 2) * (p : ℝ) ^ 2 * |M a| * ‖d‖ ^ 3) (P θ₀) := by
    have heq : (fun a ↦ (1 / 2) * (p : ℝ) ^ 2 * |M a| * ‖d‖ ^ 3) =
        fun a ↦ ((1 / 2) * (p : ℝ) ^ 2 * ‖d‖ ^ 3) * |M a| := by ext a; ring
    rw [heq]
    exact hM_int.abs.const_mul _
  have hlog_u_int : Integrable (fun a ↦ Real.log (f u a)) (P θ₀) := by
    let linApprox : α → ℝ := fun a ↦ Real.log (f θ₀ a) + ⟪Ch09.vecScore f θ₀ a, d⟫ +
      (1 / 2) * ∑ k : Fin p, ∑ l : Fin p, Ch09.vecHessianEntry f θ₀ a k l * d l * d k
    have hlin_int : Integrable linApprox (P θ₀) := (hlog0_int.add hinner_int).add hquad_int
    refine (hlin_int.norm.add hbound_int).mono' (hlog_meas u hu) (.of_forall fun a ↦ ?_)
    have hpt := local_log_second_order_taylor hdiff_log hdiff_score hM_lip hu a
    have hsplit : Real.log (f u a) = (Real.log (f u a) - linApprox a) + linApprox a := by
      dsimp only [linApprox]; ring
    have hlin_eq : Real.log (f u a) - linApprox a =
        Real.log (f u a) - Real.log (f θ₀ a) - ⟪Ch09.vecScore f θ₀ a, d⟫ -
          (1 / 2) * ∑ k : Fin p, ∑ l : Fin p, Ch09.vecHessianEntry f θ₀ a k l * d l * d k := by
      dsimp only [linApprox]; ring
    rw [Real.norm_eq_abs]
    calc |Real.log (f u a)|
        = |(Real.log (f u a) - linApprox a) + linApprox a| := congrArg abs hsplit
      _ ≤ |Real.log (f u a) - linApprox a| + |linApprox a| := abs_add_le _ _
      _ ≤ (1 / 2) * (p : ℝ) ^ 2 * |M a| * ‖d‖ ^ 3 + |linApprox a| := by
          gcongr
          simpa only [hlin_eq] using hpt
      _ = ‖linApprox a‖ + (1 / 2) * (p : ℝ) ^ 2 * |M a| * ‖d‖ ^ 3 := by
          rw [Real.norm_eq_abs, add_comm]
  let rem : α → ℝ := fun a ↦ Real.log (f u a) - Real.log (f θ₀ a) -
    ⟪Ch09.vecScore f θ₀ a, d⟫ - (1 / 2) * ∑ k : Fin p, ∑ l : Fin p,
      Ch09.vecHessianEntry f θ₀ a k l * d l * d k
  have hrem_int : Integrable rem (P θ₀) :=
    ((hlog_u_int.sub hlog0_int).sub hinner_int).sub hquad_int
  have hrem_mean : ∫ a, rem a ∂(P θ₀) = -(expectedLogLik P f θ₀ θ₀ - expectedLogLik P f θ₀ u -
      (1 / 2) * ⟪I₀.toEuclideanLin d, d⟫) := by
    dsimp only [rem, expectedLogLik]
    have hsub1 : Integrable (fun a ↦ Real.log (f u a) - Real.log (f θ₀ a)) (P θ₀) :=
      hlog_u_int.sub hlog0_int
    have hsub2 : Integrable (fun a ↦ Real.log (f u a) - Real.log (f θ₀ a) -
        ⟪Ch09.vecScore f θ₀ a, d⟫) (P θ₀) := hsub1.sub hinner_int
    rw [integral_sub hsub2 hquad_int, integral_sub hsub1 hinner_int,
      integral_sub hlog_u_int hlog0_int, hinner_mean, hquad_mean]
    ring
  calc |expectedLogLik P f θ₀ θ₀ - expectedLogLik P f θ₀ u -
          (1 / 2) * ⟪I₀.toEuclideanLin d, d⟫|
      = |-(expectedLogLik P f θ₀ θ₀ - expectedLogLik P f θ₀ u -
          (1 / 2) * ⟪I₀.toEuclideanLin d, d⟫)| := (abs_neg _).symm
    _ = |∫ a, rem a ∂(P θ₀)| := by rw [hrem_mean]
    _ ≤ ∫ a, |rem a| ∂(P θ₀) := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm rem
    _ ≤ ∫ a, (1 / 2) * (p : ℝ) ^ 2 * |M a| * ‖d‖ ^ 3 ∂(P θ₀) :=
        integral_mono hrem_int.abs hbound_int fun a ↦
          local_log_second_order_taylor hdiff_log hdiff_score hM_lip hu a
    _ = (1 / 2) * (p : ℝ) ^ 2 * (∫ a, |M a| ∂(P θ₀)) * ‖d‖ ^ 3 := by
        have heq : (fun a ↦ (1 / 2) * (p : ℝ) ^ 2 * |M a| * ‖d‖ ^ 3) =
            fun a ↦ ((1 / 2) * (p : ℝ) ^ 2 * ‖d‖ ^ 3) * |M a| := by ext a; ring
        rw [heq, integral_const_mul]
        ring

/-- **Chi-Squared Convergence of In-Sample Optimism** (Wasserman, Theorem 13.18):
under standard multiparameter MLE Hessian-Lipschitz regularity and local log-likelihood
integrability, the centered optimism discrepancy
`(ℓ_n(θ̂_n) - n · g(θ̂_n)) - (ℓ_n(θ₀) - n · g(θ₀)) →ᵈ χ²_p`,
where `g(θ) = expectedLogLik P f θ₀ θ` is the expected out-of-sample log-likelihood. -/
theorem aic_optimism_tendstoInDistribution_chiSquared {Ω Ω' α : Type*} {p : ℕ}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace α]
    {μ : Measure Ω} {μ' : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    {P : EuclideanSpace ℝ (Fin p) → Measure α}
    {f : EuclideanSpace ℝ (Fin p) → α → ℝ} {θ₀ : EuclideanSpace ℝ (Fin p)}
    (hI₀ : (Ch09.fisherInfoMatrix P f θ₀).PosDef)
    (hmem : MemLp (Ch09.vecScore f θ₀) 2 (P θ₀))
    (hzero : ∫ a, Ch09.vecScore f θ₀ a ∂(P θ₀) = 0)
    {X : ℕ → Ω → α} (hindep : iIndepFun X μ) (hX : ∀ i, HasLaw (X i) (P θ₀) μ)
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hθ_meas : ∀ n, AEMeasurable (θ_hat n) μ)
    (hll_hat_meas : ∀ n, AEMeasurable
      (fun ω ↦ Ch09.logLikelihoodSum f (θ_hat n ω) (fun i : Fin n ↦ X i.val ω)) μ)
    (hg_hat_meas : ∀ n, AEMeasurable (fun ω ↦ expectedLogLik P f θ₀ (θ_hat n ω)) μ)
    (hcons : Ch06.IsWeaklyConsistent μ θ_hat θ₀)
    (hscore_eq : Tendsto
      (fun n ↦ μ {ω | ∑ i ∈ Finset.range n, Ch09.vecScore f (θ_hat n ω) (X i ω) ≠ 0})
      atTop (𝓝 0))
    {r_ball : ℝ} (hr_ball : 0 < r_ball)
    (hdiff_log : ∀ u ∈ Metric.ball θ₀ r_ball, ∀ a, DifferentiableAt ℝ (fun w ↦ Real.log (f w a)) u)
    (hdiff_score : ∀ u ∈ Metric.ball θ₀ r_ball, ∀ a (k : Fin p),
      DifferentiableAt ℝ (fun w ↦ (Ch09.vecScore f w a) k) u)
    (hlog0_int : Integrable (fun a ↦ Real.log (f θ₀ a)) (P θ₀))
    (hlog_meas : ∀ u ∈ Metric.ball θ₀ r_ball,
      AEStronglyMeasurable (fun a ↦ Real.log (f u a)) (P θ₀))
    (hhess_int : ∀ k l : Fin p, Integrable (fun a ↦ Ch09.vecHessianEntry f θ₀ a k l) (P θ₀))
    (hhess_mean : ∀ k l : Fin p,
      ∫ a, Ch09.vecHessianEntry f θ₀ a k l ∂(P θ₀) = -Ch09.fisherInfoMatrix P f θ₀ k l)
    {M : α → ℝ} (hM_int : Integrable M (P θ₀))
    (hM_lip : ∀ u ∈ Metric.ball θ₀ r_ball, ∀ a (k l : Fin p),
      |Ch09.vecHessianEntry f u a k l - Ch09.vecHessianEntry f θ₀ a k l| ≤ M a * dist u θ₀)
    {W : Ω' → ℝ} (hW : HasLaw W (TauCeti.Probability.chiSquaredMeasure (p : ℝ)) μ') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦
        (Ch09.logLikelihoodSum f (θ_hat n ω) (fun i : Fin n ↦ X i.val ω) -
          (n : ℝ) * expectedLogLik P f θ₀ (θ_hat n ω)) -
        (Ch09.logLikelihoodSum f θ₀ (fun i : Fin n ↦ X i.val ω) -
          (n : ℝ) * expectedLogLik P f θ₀ θ₀))
      atTop W (fun _ ↦ μ) μ' := by
  let I₀ : Matrix (Fin p) (Fin p) ℝ := Ch09.fisherInfoMatrix P f θ₀
  have hP0_prob : IsProbabilityMeasure (P θ₀) := by
    rw [← (hX 0).map_eq]
    exact (Measure.isProbabilityMeasure_map_iff (hX 0).aemeasurable).mpr inferInstance
  let δ_n : ℕ → Ω → EuclideanSpace ℝ (Fin p) := fun n ω ↦ √(n : ℝ) • (θ_hat n ω - θ₀)
  let S_n : ℕ → Ω → EuclideanSpace ℝ (Fin p) := fun n ω ↦
    √(n : ℝ) • ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ch09.vecScore f θ₀ (X i ω))
  let u_hat : ℕ → Ω → EuclideanSpace ℝ (Fin p) := fun n ω ↦
    √(n : ℝ) • ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ch09.vecScore f (θ_hat n ω) (X i ω))
  let H_emp : ℕ → Ω → Matrix (Fin p) (Fin p) ℝ := fun n ω ↦ Matrix.of fun k l ↦
    -(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Ch09.vecHessianEntry f θ₀ (X i ω) k l
  let absM : ℕ → Ω → ℝ := fun n ω ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, |M (X i ω)|
  have hδ_mvn : TendstoInDistribution δ_n atTop (id : EuclideanSpace ℝ (Fin p) → _)
      (fun _ ↦ μ) (multivariateGaussian 0 I₀⁻¹) :=
    Ch09.mle_multiparameter_asymptotically_normal_of_hessian_lipschitz hI₀ hmem hzero hindep hX
      hθ_meas hcons hscore_eq hr_ball hdiff_score hhess_int hhess_mean hM_int hM_lip
      ⟨aemeasurable_id, Measure.map_id⟩
  have hδ_BigO : IsBigOP μ δ_n atTop (fun _ ↦ 1) := IsBigOP.of_tendstoInDistribution hδ_mvn
  have hδ_norm_BigO : IsBigOP μ (fun n ω ↦ ‖δ_n n ω‖) atTop (fun _ ↦ 1) :=
    isBigOP_norm hδ_BigO
  have hd_o1 : IsLittleOP μ (fun n ω ↦ ‖θ_hat n ω - θ₀‖) atTop (fun _ ↦ 1) := by
    rw [isLittleOP_one_iff_tendstoInMeasure, tendstoInMeasure_iff_norm]
    intro ε hε
    refine ((tendstoInMeasure_iff_dist.mp hcons) ε hε).congr fun n ↦ ?_
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq, Pi.zero_apply, sub_zero, Real.norm_eq_abs, abs_norm,
      dist_eq_norm]
  have hM_lim := wlln_average_tendstoInMeasure hindep hX hM_int.abs
  have hM_BigO : IsBigOP μ absM atTop (fun _ ↦ 1) := by
    let C_M : ℝ := (∫ a, |M a| ∂(P θ₀)) + 1
    have hC_M_pos : 0 < C_M := by
      have : 0 ≤ ∫ a, |M a| ∂(P θ₀) := integral_nonneg fun _ ↦ abs_nonneg _
      linarith
    intro ε hε
    refine ⟨C_M, hC_M_pos, ?_⟩
    have h1 := ((tendstoInMeasure_iff_dist.mp hM_lim) 1 zero_lt_one).eventually
      (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hε))
    filter_upwards [h1] with n hn
    refine le_trans (measure_mono fun ω hω ↦ ?_) hn.le
    simp only [Set.mem_ofPred_eq, abs_one, mul_one, Real.norm_eq_abs, Real.dist_eq] at hω ⊢
    rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))] at hω
    have hdiff1 : (1 : ℝ) < absM n ω - ∫ a, |M a| ∂(P θ₀) := by dsimp only [C_M] at hω; linarith
    exact (lt_of_lt_of_le hdiff1 (le_abs_self _)).le
  have hconst_p2 : IsBigOP μ (fun (_ : ℕ) _ ↦ (p : ℝ) ^ 2) atTop (fun (_ : ℕ) ↦ (1 : ℝ)) := by
    intro ε _
    refine ⟨(p : ℝ) ^ 2 + 1, by positivity, .of_forall fun _ ↦ ?_⟩
    have hempty : {ω : Ω | ((p : ℝ) ^ 2 + 1) * |(1 : ℝ)| < ‖(p : ℝ) ^ 2‖} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, abs_one,
        mul_one, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (p : ℝ))]
      linarith
    rw [hempty, measure_empty]
    exact bot_le
  have hCp_BigO : IsBigOP μ (fun n ω ↦ (p : ℝ) ^ 2 * absM n ω) atTop (fun _ ↦ 1) := by
    simpa only [one_mul] using hconst_p2.mul_isBigOP hM_BigO
  have hY1_o1 : IsLittleOP μ (fun n ω ↦ (p : ℝ) ^ 2 * absM n ω * ‖θ_hat n ω - θ₀‖ * ‖δ_n n ω‖)
      atTop (fun _ ↦ 1) := by
    have htmp := hCp_BigO.mul_isBigOP hδ_norm_BigO
    simp only [one_mul] at htmp
    have hm := htmp.mul_isLittleOP hd_o1
    simp only [one_mul] at hm
    exact isLittleOP_congr_fun (fun n ω ↦ by ring) hm
  have hY2_o1 : IsLittleOP μ
      (fun n ω ↦ (1 / 2 : ℝ) * (p : ℝ) ^ 2 * absM n ω * ‖θ_hat n ω - θ₀‖ * ‖δ_n n ω‖ ^ 2)
      atTop (fun _ ↦ 1) := by
    have hδ2 : IsBigOP μ (fun n ω ↦ ‖δ_n n ω‖ * ‖δ_n n ω‖) atTop (fun _ ↦ 1) := by
      simpa only [one_mul] using hδ_norm_BigO.mul_isBigOP hδ_norm_BigO
    have htmp := hCp_BigO.mul_isBigOP hδ2
    simp only [one_mul] at htmp
    have hm := htmp.mul_isLittleOP hd_o1
    simp only [one_mul] at hm
    exact isLittleOP_congr_fun (fun n ω ↦ by ring) (isLittleOP_const_mul (1 / 2 : ℝ) hm)
  have hH_prob : ∀ k l, TendstoInMeasure μ (fun n ω ↦ H_emp n ω k l) atTop (fun _ ↦ I₀ k l) := by
    intro k l
    have hw := wlln_average_tendstoInMeasure hindep hX (hhess_int k l)
    rw [tendstoInMeasure_iff_dist] at hw ⊢
    intro ε hε
    refine (hw ε hε).congr fun n ↦ ?_
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq, H_emp, Matrix.of_apply, Real.dist_eq, hhess_mean k l]
    rw [show -(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Ch09.vecHessianEntry f θ₀ (X i ω) k l - I₀ k l =
      -((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Ch09.vecHessianEntry f θ₀ (X i ω) k l - (-I₀ k l))
      by ring, abs_neg]
  have hDH_o1 : IsLittleOP μ
      (fun n ω ↦ (H_emp n ω - I₀).toEuclideanLin.toContinuousLinearMap) atTop (fun _ ↦ 1) :=
    isLittleOP_matrix_sub_of_tendstoInMeasure hH_prob
  have hDHδ_o1 : IsLittleOP μ (fun n ω ↦ (H_emp n ω - I₀).toEuclideanLin (δ_n n ω))
      atTop (fun _ ↦ 1) := by
    refine isLittleOP_of_norm_le (.of_forall fun n ω ↦ ?_)
      (by simpa only [one_mul] using hδ_norm_BigO.mul_isLittleOP (isLittleOP_norm hDH_o1))
    calc ‖(H_emp n ω - I₀).toEuclideanLin (δ_n n ω)‖
        = ‖(H_emp n ω - I₀).toEuclideanLin.toContinuousLinearMap (δ_n n ω)‖ := rfl
      _ ≤ ‖(H_emp n ω - I₀).toEuclideanLin.toContinuousLinearMap‖ * ‖δ_n n ω‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖δ_n n ω‖ * ‖(H_emp n ω - I₀).toEuclideanLin.toContinuousLinearMap‖ := mul_comm _ _
  have hu_hat_o1 : IsLittleOP μ u_hat atTop (fun _ ↦ 1) := by
    refine isLittleOP_of_eventually_zero ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hscore_eq
      (fun _ ↦ bot_le) fun n ↦ measure_mono fun ω hω ↦ ?_
    simp only [Set.mem_ofPred_eq] at hω ⊢
    intro h0
    apply hω
    dsimp only [u_hat]
    rw [h0, smul_zero, smul_zero]
  have hsc_o1 : IsLittleOP μ
      (fun n ω ↦ (H_emp n ω).toEuclideanLin (δ_n n ω) + u_hat n ω - S_n n ω)
      atTop (fun _ ↦ 1) := by
    refine isLittleOP_of_norm_le_on_ball hr_ball hcons ?_ hY1_o1
    filter_upwards [eventually_ge_atTop 1] with n hn1 ω hdist
    exact emp_score_first_order_taylor hdiff_score hM_lip hn1 (fun i ↦ X i ω) hdist
  have h_ll_rem_o1 : IsLittleOP μ (fun n ω ↦
      (Ch09.logLikelihoodSum f (θ_hat n ω) (fun i : Fin n ↦ X i.val ω) -
        Ch09.logLikelihoodSum f θ₀ (fun i : Fin n ↦ X i.val ω)) -
      (⟪S_n n ω, δ_n n ω⟫ - (1 / 2 : ℝ) * ⟪(H_emp n ω).toEuclideanLin (δ_n n ω), δ_n n ω⟫))
      atTop (fun _ ↦ 1) := by
    refine isLittleOP_of_norm_le_on_ball hr_ball hcons ?_ hY2_o1
    filter_upwards [eventually_ge_atTop 1] with n hn1 ω hdist
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hsqn : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    let d : EuclideanSpace ℝ (Fin p) := θ_hat n ω - θ₀
    have hll_eq : ∀ u : EuclideanSpace ℝ (Fin p),
        Ch09.logLikelihoodSum f u (fun i : Fin n ↦ X i.val ω) =
          ∑ i ∈ Finset.range n, Real.log (f u (X i ω)) := fun u ↦ by
      simp only [Ch09.logLikelihoodSum]
      exact Fin.sum_univ_eq_sum_range (fun i ↦ Real.log (f u (X i ω))) n
    have hsc_sum : ⟪S_n n ω, δ_n n ω⟫ =
        ∑ i ∈ Finset.range n, ⟪Ch09.vecScore f θ₀ (X i ω), d⟫ := by
      have hdot : ⟪∑ i ∈ Finset.range n, Ch09.vecScore f θ₀ (X i ω), d⟫ =
          ∑ i ∈ Finset.range n, ⟪Ch09.vecScore f θ₀ (X i ω), d⟫ := by
        rw [sum_inner]
      have hfac : √(n : ℝ) * (√(n : ℝ) * (n : ℝ)⁻¹) = 1 := by
        calc √(n : ℝ) * (√(n : ℝ) * (n : ℝ)⁻¹) = (√(n : ℝ) * √(n : ℝ)) * (n : ℝ)⁻¹ := by ring
          _ = (n : ℝ) * (n : ℝ)⁻¹ := by rw [hsqn]
          _ = 1 := mul_inv_cancel₀ hn_pos.ne'
      dsimp only [S_n, δ_n, d]
      rw [real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, hdot]
      calc √(n : ℝ) *
            ((n : ℝ)⁻¹ * (√(n : ℝ) * ∑ i ∈ Finset.range n, ⟪Ch09.vecScore f θ₀ (X i ω), d⟫))
          = (√(n : ℝ) * (√(n : ℝ) * (n : ℝ)⁻¹)) *
              ∑ i ∈ Finset.range n, ⟪Ch09.vecScore f θ₀ (X i ω), d⟫ := by ring
        _ = ∑ i ∈ Finset.range n, ⟪Ch09.vecScore f θ₀ (X i ω), d⟫ := by rw [hfac, one_mul]
    have hhess_sum : (1 / 2 : ℝ) * ⟪(H_emp n ω).toEuclideanLin (δ_n n ω), δ_n n ω⟫ =
        -(1 / 2 : ℝ) * ∑ i ∈ Finset.range n, ∑ k : Fin p, ∑ l : Fin p,
          Ch09.vecHessianEntry f θ₀ (X i ω) k l * d l * d k := by
      have hinner_H : ⟪(H_emp n ω).toEuclideanLin (δ_n n ω), δ_n n ω⟫ =
          -∑ i ∈ Finset.range n, ∑ k : Fin p, ∑ l : Fin p,
            Ch09.vecHessianEntry f θ₀ (X i ω) k l * d l * d k := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
        have hk : ∀ k : Fin p, δ_n n ω k * (H_emp n ω).toEuclideanLin (δ_n n ω) k =
            -∑ l : Fin p, ∑ i ∈ Finset.range n,
              Ch09.vecHessianEntry f θ₀ (X i ω) k l * d l * d k := fun k ↦ by
          change (√(n : ℝ) * d k) * (∑ l : Fin p, H_emp n ω k l * (√(n : ℝ) * d l)) = _
          rw [Finset.mul_sum]
          have hadd : ∑ l : Fin p, (√(n : ℝ) * d k) * (H_emp n ω k l * (√(n : ℝ) * d l)) =
              ∑ l : Fin p, -∑ i ∈ Finset.range n,
                Ch09.vecHessianEntry f θ₀ (X i ω) k l * d l * d k := by
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            dsimp only [H_emp]
            rw [Matrix.of_apply]
            have hmul : (√(n : ℝ) * d k) *
                ((-(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Ch09.vecHessianEntry f θ₀ (X i ω) k l) *
                  (√(n : ℝ) * d l)) =
                -((n : ℝ)⁻¹ * (√(n : ℝ) * √(n : ℝ))) *
                  ((∑ i ∈ Finset.range n, Ch09.vecHessianEntry f θ₀ (X i ω) k l) * d l * d k) := by
              ring
            rw [hmul, hsqn, inv_mul_cancel₀ hn_pos.ne', neg_one_mul, ← Finset.sum_mul,
              ← Finset.sum_mul]
          rw [hadd, Finset.sum_neg_distrib]
        calc ∑ k : Fin p, δ_n n ω k * (H_emp n ω).toEuclideanLin (δ_n n ω) k
            = ∑ k : Fin p, -∑ l : Fin p, ∑ i ∈ Finset.range n,
                Ch09.vecHessianEntry f θ₀ (X i ω) k l * d l * d k :=
              Finset.sum_congr rfl fun k _ ↦ hk k
          _ = -∑ k : Fin p, ∑ l : Fin p, ∑ i ∈ Finset.range n,
                Ch09.vecHessianEntry f θ₀ (X i ω) k l * d l * d k := by rw [Finset.sum_neg_distrib]
          _ = -∑ i ∈ Finset.range n, ∑ k : Fin p, ∑ l : Fin p,
                Ch09.vecHessianEntry f θ₀ (X i ω) k l * d l * d k := by
              congr 1
              calc ∑ k : Fin p, ∑ l : Fin p, ∑ i ∈ Finset.range n,
                    Ch09.vecHessianEntry f θ₀ (X i ω) k l * d l * d k
                  = ∑ k : Fin p, ∑ i ∈ Finset.range n, ∑ l : Fin p,
                      Ch09.vecHessianEntry f θ₀ (X i ω) k l * d l * d k :=
                    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
                _ = ∑ i ∈ Finset.range n, ∑ k : Fin p, ∑ l : Fin p,
                      Ch09.vecHessianEntry f θ₀ (X i ω) k l * d l * d k := Finset.sum_comm
      rw [hinner_H]
      ring
    rw [hll_eq (θ_hat n ω), hll_eq θ₀, hsc_sum, hhess_sum, ← Finset.sum_sub_distrib,
      neg_mul, sub_neg_eq_add]
    have hpt_sum : ∑ i ∈ Finset.range n, (Real.log (f (θ_hat n ω) (X i ω)) -
          Real.log (f θ₀ (X i ω))) -
        (∑ i ∈ Finset.range n, ⟪Ch09.vecScore f θ₀ (X i ω), d⟫ +
          (1 / 2 : ℝ) * ∑ i ∈ Finset.range n, ∑ k : Fin p, ∑ l : Fin p,
            Ch09.vecHessianEntry f θ₀ (X i ω) k l * d l * d k) =
        ∑ i ∈ Finset.range n, (Real.log (f (θ_hat n ω) (X i ω)) - Real.log (f θ₀ (X i ω)) -
          ⟪Ch09.vecScore f θ₀ (X i ω), d⟫ -
          (1 / 2 : ℝ) * ∑ k : Fin p, ∑ l : Fin p,
            Ch09.vecHessianEntry f θ₀ (X i ω) k l * d l * d k) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hpt_sum, Real.norm_eq_abs]
    calc |∑ i ∈ Finset.range n, (Real.log (f (θ_hat n ω) (X i ω)) - Real.log (f θ₀ (X i ω)) -
            ⟪Ch09.vecScore f θ₀ (X i ω), d⟫ -
            (1 / 2 : ℝ) * ∑ k : Fin p, ∑ l : Fin p,
              Ch09.vecHessianEntry f θ₀ (X i ω) k l * d l * d k)|
        ≤ ∑ i ∈ Finset.range n, |Real.log (f (θ_hat n ω) (X i ω)) - Real.log (f θ₀ (X i ω)) -
            ⟪Ch09.vecScore f θ₀ (X i ω), d⟫ -
            (1 / 2 : ℝ) * ∑ k : Fin p, ∑ l : Fin p,
              Ch09.vecHessianEntry f θ₀ (X i ω) k l * d l * d k| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range n, (1 / 2 : ℝ) * (p : ℝ) ^ 2 * |M (X i ω)| * ‖d‖ ^ 3 :=
          Finset.sum_le_sum fun i _ ↦
            local_log_second_order_taylor hdiff_log hdiff_score hM_lip
              (Metric.mem_ball.mpr hdist) (X i ω)
      _ = (1 / 2 : ℝ) * (p : ℝ) ^ 2 * absM n ω * ‖d‖ * ‖δ_n n ω‖ ^ 2 := by
          have hsum_M : ∑ i ∈ Finset.range n, |M (X i ω)| = (n : ℝ) * absM n ω := by
            dsimp only [absM]
            rw [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]
          have hδ_sq : ‖δ_n n ω‖ ^ 2 = (n : ℝ) * ‖d‖ ^ 2 := by
            dsimp only [δ_n, d]
            rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg n), mul_pow,
              Real.sq_sqrt hn_pos.le]
          simp only [← Finset.sum_mul, ← Finset.mul_sum, hsum_M, hδ_sq]
          ring
  have hll_quad_o1 : IsLittleOP μ (fun n ω ↦
      (Ch09.logLikelihoodSum f (θ_hat n ω) (fun i : Fin n ↦ X i.val ω) -
        Ch09.logLikelihoodSum f θ₀ (fun i : Fin n ↦ X i.val ω)) -
      (1 / 2 : ℝ) * ⟪I₀.toEuclideanLin (δ_n n ω), δ_n n ω⟫) atTop (fun _ ↦ 1) := by
    have h_inner_DH : IsLittleOP μ
        (fun n ω ↦ ⟪(H_emp n ω - I₀).toEuclideanLin (δ_n n ω), δ_n n ω⟫)
        atTop (fun _ ↦ 1) := isLittleOP_inner hDHδ_o1 hδ_BigO
    have h_inner_u : IsLittleOP μ (fun n ω ↦ ⟪u_hat n ω, δ_n n ω⟫) atTop (fun _ ↦ 1) :=
      isLittleOP_inner hu_hat_o1 hδ_BigO
    have h_inner_sc : IsLittleOP μ
        (fun n ω ↦ ⟪(H_emp n ω).toEuclideanLin (δ_n n ω) + u_hat n ω - S_n n ω, δ_n n ω⟫)
        atTop (fun _ ↦ 1) := isLittleOP_inner hsc_o1 hδ_BigO
    have hcomb := h_ll_rem_o1.add ((isLittleOP_sub h_inner_u h_inner_sc).add
      (isLittleOP_const_mul (1 / 2 : ℝ) h_inner_DH))
    refine isLittleOP_congr_fun (fun n ω ↦ ?_) hcomb
    have hlin_sub : (H_emp n ω - I₀).toEuclideanLin (δ_n n ω) =
        (H_emp n ω).toEuclideanLin (δ_n n ω) - I₀.toEuclideanLin (δ_n n ω) := by
      ext k
      change (∑ l, (H_emp n ω k l - I₀ k l) * δ_n n ω l) =
        (∑ l, H_emp n ω k l * δ_n n ω l) - (∑ l, I₀ k l * δ_n n ω l)
      simp only [sub_mul, Finset.sum_sub_distrib]
    simp_rw [hlin_sub, inner_sub_left, inner_add_left]
    ring
  have hg_quad_o1 : IsLittleOP μ (fun (n : ℕ) ω ↦
      (n : ℝ) * (expectedLogLik P f θ₀ θ₀ - expectedLogLik P f θ₀ (θ_hat n ω)) -
      (1 / 2 : ℝ) * ⟪I₀.toEuclideanLin (δ_n n ω), δ_n n ω⟫) atTop (fun _ ↦ 1) := by
    have hg_rem_o1 : IsLittleOP μ (fun n ω ↦ (1 / 2 : ℝ) * (p : ℝ) ^ 2 *
        (∫ a, |M a| ∂(P θ₀)) * ‖θ_hat n ω - θ₀‖ * ‖δ_n n ω‖ ^ 2) atTop (fun _ ↦ 1) := by
      have hC_int : IsBigOP μ (fun (_ : ℕ) _ ↦ (1 / 2 : ℝ) * (p : ℝ) ^ 2 * ∫ a, |M a| ∂(P θ₀))
          atTop (fun (_ : ℕ) ↦ (1 : ℝ)) := by
        let K : ℝ := (1 / 2 : ℝ) * (p : ℝ) ^ 2 * ∫ a, |M a| ∂(P θ₀)
        intro ε _
        refine ⟨|K| + 1, by positivity, .of_forall fun _ ↦ ?_⟩
        have hempty : {ω : Ω | (|K| + 1) * |(1 : ℝ)| < ‖K‖} = ∅ := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, abs_one,
            mul_one, Real.norm_eq_abs]
          linarith
        rw [hempty, measure_empty]
        exact bot_le
      have hδ2 : IsBigOP μ (fun n ω ↦ ‖δ_n n ω‖ * ‖δ_n n ω‖) atTop (fun _ ↦ 1) := by
        simpa only [one_mul] using hδ_norm_BigO.mul_isBigOP hδ_norm_BigO
      have htmp := hC_int.mul_isBigOP hδ2
      simp only [one_mul] at htmp
      have hm := htmp.mul_isLittleOP hd_o1
      simp only [one_mul] at hm
      exact isLittleOP_congr_fun (fun n ω ↦ by ring) hm
    refine isLittleOP_of_norm_le_on_ball hr_ball hcons ?_ hg_rem_o1
    filter_upwards [eventually_ge_atTop 1] with n hn1 ω hdist
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    let d : EuclideanSpace ℝ (Fin p) := θ_hat n ω - θ₀
    have hpt := expectedLogLik_second_order_taylor hmem hzero hdiff_log hdiff_score hlog0_int
      hlog_meas hhess_int hhess_mean hM_int hM_lip (Metric.mem_ball.mpr hdist)
    have hqd : (n : ℝ) * ((1 / 2 : ℝ) * ⟪I₀.toEuclideanLin d, d⟫) =
        (1 / 2 : ℝ) * ⟪I₀.toEuclideanLin (δ_n n ω), δ_n n ω⟫ := by
      dsimp only [δ_n, d]
      rw [map_smul, real_inner_smul_left, real_inner_smul_right, ← mul_assoc (√(n : ℝ)),
        Real.mul_self_sqrt hn_nn]
      ring
    have heq_mul : (n : ℝ) * (expectedLogLik P f θ₀ θ₀ - expectedLogLik P f θ₀ (θ_hat n ω)) -
        (1 / 2 : ℝ) * ⟪I₀.toEuclideanLin (δ_n n ω), δ_n n ω⟫ =
        (n : ℝ) * (expectedLogLik P f θ₀ θ₀ - expectedLogLik P f θ₀ (θ_hat n ω) -
          (1 / 2 : ℝ) * ⟪I₀.toEuclideanLin d, d⟫) := by
      rw [← hqd]
      ring
    have hδ_sq : ‖δ_n n ω‖ ^ 2 = (n : ℝ) * ‖d‖ ^ 2 := by
      dsimp only [δ_n, d]
      rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg n), mul_pow, Real.sq_sqrt hn_nn]
    rw [Real.norm_eq_abs, heq_mul, abs_mul, abs_of_nonneg hn_nn]
    calc (n : ℝ) * |expectedLogLik P f θ₀ θ₀ - expectedLogLik P f θ₀ (θ_hat n ω) -
            (1 / 2 : ℝ) * ⟪I₀.toEuclideanLin d, d⟫|
        ≤ (n : ℝ) * ((1 / 2 : ℝ) * (p : ℝ) ^ 2 * (∫ a, |M a| ∂(P θ₀)) * ‖d‖ ^ 3) :=
          mul_le_mul_of_nonneg_left hpt hn_nn
      _ = (1 / 2 : ℝ) * (p : ℝ) ^ 2 * (∫ a, |M a| ∂(P θ₀)) * ‖d‖ * ((n : ℝ) * ‖d‖ ^ 2) := by ring
      _ = (1 / 2 : ℝ) * (p : ℝ) ^ 2 * (∫ a, |M a| ∂(P θ₀)) * ‖θ_hat n ω - θ₀‖ *
            ‖δ_n n ω‖ ^ 2 := by rw [hδ_sq]
  let D_n : ℕ → Ω → ℝ := fun n ω ↦
    (Ch09.logLikelihoodSum f (θ_hat n ω) (fun i : Fin n ↦ X i.val ω) -
      (n : ℝ) * expectedLogLik P f θ₀ (θ_hat n ω)) -
    (Ch09.logLikelihoodSum f θ₀ (fun i : Fin n ↦ X i.val ω) -
      (n : ℝ) * expectedLogLik P f θ₀ θ₀)
  have hD_quad_o1 : IsLittleOP μ
      (fun n ω ↦ D_n n ω - ⟪I₀.toEuclideanLin (δ_n n ω), δ_n n ω⟫) atTop (fun _ ↦ 1) := by
    refine isLittleOP_congr_fun (fun n ω ↦ ?_) (hll_quad_o1.add hg_quad_o1)
    dsimp only [D_n]
    ring
  have hD_meas : ∀ n, AEMeasurable (D_n n) μ := fun n ↦ by
    have hlog0_meas : AEMeasurable (fun ω ↦
        Ch09.logLikelihoodSum f θ₀ (fun i : Fin n ↦ X i.val ω)) μ := by
      simp only [Ch09.logLikelihoodSum]
      refine Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ ?_
      have hm : AEMeasurable (fun a ↦ Real.log (f θ₀ a)) (μ.map (X i.val)) := by
        rw [(hX i.val).map_eq]
        exact hlog0_int.aestronglyMeasurable.aemeasurable
      exact hm.comp_aemeasurable (hX i.val).aemeasurable
    exact ((hll_hat_meas n).sub ((hg_hat_meas n).const_mul _)).sub (hlog0_meas.sub_const _)
  let qf : EuclideanSpace ℝ (Fin p) → ℝ := fun w ↦ ⟪I₀.toEuclideanLin w, w⟫
  have hqf_cont : Continuous qf := by
    have hlin : Continuous I₀.toEuclideanLin := LinearMap.continuous_of_finiteDimensional _
    exact continuous_iff_continuousAt.mpr fun x ↦
      (hlin.continuousAt.inner continuousAt_id)
  have hqf_dist : TendstoInDistribution (fun n ω ↦ qf (δ_n n ω)) atTop qf
      (fun _ ↦ μ) (multivariateGaussian 0 I₀⁻¹) :=
    Ch05.continuous_mapping_dist hδ_mvn hqf_cont
  have hI₀_inv : I₀⁻¹.PosDef := Matrix.posDef_inv_iff.mpr hI₀
  have hqf_law : HasLaw qf (TauCeti.Probability.chiSquaredMeasure (p : ℝ))
      (multivariateGaussian 0 I₀⁻¹) := by
    have hbase : HasLaw (id : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
        (multivariateGaussian 0 I₀⁻¹) (multivariateGaussian 0 I₀⁻¹) :=
      ⟨aemeasurable_id, Measure.map_id⟩
    have hm := Ch14.mvn_mahalanobis_chiSquared hbase hI₀_inv
    have hI₀_inv_inv : (I₀⁻¹)⁻¹ = I₀ :=
      Matrix.nonsing_inv_nonsing_inv I₀ (isUnit_iff_ne_zero.mpr hI₀.det_pos.ne')
    have hqf_eq : qf = fun w : EuclideanSpace ℝ (Fin p) ↦
        WithLp.ofLp (w - 0) ⬝ᵥ ((I₀⁻¹)⁻¹ *ᵥ WithLp.ofLp (w - 0)) := by
      ext w
      dsimp only [qf]
      rw [sub_zero, hI₀_inv_inv, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      rfl
    simpa only [hqf_eq, Fintype.card_fin, id_eq] using hm
  have hqf_W : TendstoInDistribution (fun n ω ↦ qf (δ_n n ω)) atTop W (fun _ ↦ μ) μ' :=
    tendstoInDistribution_transfer_hasLaw hqf_dist hqf_law hW
  exact tendstoInDistribution_of_tendstoInMeasure_sub D_n W hqf_W
    (isLittleOP_one_iff_tendstoInMeasure.mp hD_quad_o1) hD_meas

/-- **Asymptotic Unbiasedness of AIC for Expected Out-of-Sample Log-Likelihood**
(Wasserman, Theorem 13.18 / Eq. (13.19)):
under multiparameter MLE regularity (yielding `log (f u ·)` integrability inside
`Metric.ball θ₀ r_ball`, which holds with probability `→ 1` by consistency `hcons`) and
asymptotic uniform integrability of the centered optimism discrepancy `D_n`,
`𝔼[aicScore f p (θ̂_n) X - n · expectedLogLik P f θ₀ (θ̂_n)] → 0` as `n → ∞`.
For the specialization carrying explicit global log-integrability at `θ̂_n ω` everywhere, see
`aic_asymptotically_unbiased_of_hessian_lipschitz_of_integrable` and
`aic_klDiv_asymptotically_unbiased`. -/
theorem aic_asymptotically_unbiased_of_hessian_lipschitz {Ω α : Type*} {p : ℕ}
    [MeasurableSpace Ω] [MeasurableSpace α] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : EuclideanSpace ℝ (Fin p) → Measure α}
    {f : EuclideanSpace ℝ (Fin p) → α → ℝ} {θ₀ : EuclideanSpace ℝ (Fin p)}
    (hI₀ : (Ch09.fisherInfoMatrix P f θ₀).PosDef)
    (hmem : MemLp (Ch09.vecScore f θ₀) 2 (P θ₀))
    (hzero : ∫ a, Ch09.vecScore f θ₀ a ∂(P θ₀) = 0)
    {X : ℕ → Ω → α} (hindep : iIndepFun X μ) (hX : ∀ i, HasLaw (X i) (P θ₀) μ)
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hθ_meas : ∀ n, AEMeasurable (θ_hat n) μ)
    (hll_hat_meas : ∀ n, AEMeasurable
      (fun ω ↦ Ch09.logLikelihoodSum f (θ_hat n ω) (fun i : Fin n ↦ X i.val ω)) μ)
    (hg_hat_meas : ∀ n, AEMeasurable (fun ω ↦ expectedLogLik P f θ₀ (θ_hat n ω)) μ)
    (hcons : Ch06.IsWeaklyConsistent μ θ_hat θ₀)
    (hscore_eq : Tendsto
      (fun n ↦ μ {ω | ∑ i ∈ Finset.range n, Ch09.vecScore f (θ_hat n ω) (X i ω) ≠ 0})
      atTop (𝓝 0))
    {r_ball : ℝ} (hr_ball : 0 < r_ball)
    (hdiff_log : ∀ u ∈ Metric.ball θ₀ r_ball, ∀ a, DifferentiableAt ℝ (fun w ↦ Real.log (f w a)) u)
    (hdiff_score : ∀ u ∈ Metric.ball θ₀ r_ball, ∀ a (k : Fin p),
      DifferentiableAt ℝ (fun w ↦ (Ch09.vecScore f w a) k) u)
    (hlog0_int : Integrable (fun a ↦ Real.log (f θ₀ a)) (P θ₀))
    (hlog_meas : ∀ u ∈ Metric.ball θ₀ r_ball,
      AEStronglyMeasurable (fun a ↦ Real.log (f u a)) (P θ₀))
    (hhess_int : ∀ k l : Fin p, Integrable (fun a ↦ Ch09.vecHessianEntry f θ₀ a k l) (P θ₀))
    (hhess_mean : ∀ k l : Fin p,
      ∫ a, Ch09.vecHessianEntry f θ₀ a k l ∂(P θ₀) = -Ch09.fisherInfoMatrix P f θ₀ k l)
    {M : α → ℝ} (hM_int : Integrable M (P θ₀))
    (hM_lip : ∀ u ∈ Metric.ball θ₀ r_ball, ∀ a (k l : Fin p),
      |Ch09.vecHessianEntry f u a k l - Ch09.vecHessianEntry f θ₀ a k l| ≤ M a * dist u θ₀)
    (hUI : Ch05.AsympUnifIntegrable (fun (n : ℕ) ω ↦
      (Ch09.logLikelihoodSum f (θ_hat n ω) (fun i : Fin n ↦ X i.val ω) -
        (n : ℝ) * expectedLogLik P f θ₀ (θ_hat n ω)) -
      (Ch09.logLikelihoodSum f θ₀ (fun i : Fin n ↦ X i.val ω) -
        (n : ℝ) * expectedLogLik P f θ₀ θ₀)) atTop μ) :
    Tendsto (fun (n : ℕ) ↦ ∫ ω, (aicScore f p (θ_hat n ω) (fun i : Fin n ↦ X i.val ω) -
      (n : ℝ) * expectedLogLik P f θ₀ (θ_hat n ω)) ∂μ) atTop (𝓝 0) := by
  let D_n : ℕ → Ω → ℝ := fun n ω ↦
    (Ch09.logLikelihoodSum f (θ_hat n ω) (fun i : Fin n ↦ X i.val ω) -
      (n : ℝ) * expectedLogLik P f θ₀ (θ_hat n ω)) -
    (Ch09.logLikelihoodSum f θ₀ (fun i : Fin n ↦ X i.val ω) -
      (n : ℝ) * expectedLogLik P f θ₀ θ₀)
  have hχ_prob : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure (p : ℝ)) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg p)
  have hχ_law : HasLaw (id : ℝ → ℝ) (TauCeti.Probability.chiSquaredMeasure (p : ℝ))
      (TauCeti.Probability.chiSquaredMeasure (p : ℝ)) := ⟨aemeasurable_id, Measure.map_id⟩
  have hdist := aic_optimism_tendstoInDistribution_chiSquared hI₀ hmem hzero hindep hX hθ_meas
    hll_hat_meas hg_hat_meas hcons hscore_eq hr_ball hdiff_log hdiff_score hlog0_int hlog_meas
    hhess_int hhess_mean hM_int hM_lip hχ_law
  have hint_lim : Tendsto (fun n ↦ ∫ ω, D_n n ω ∂μ) atTop (𝓝 (p : ℝ)) := by
    have ht := Ch05.tendsto_integral_of_tendstoInDistribution_of_asympUnifIntegrable hdist hUI
    simp only [Function.id_def] at ht
    rwa [TauCeti.Probability.integral_id_chiSquaredMeasure (Nat.cast_nonneg p)] at ht
  obtain ⟨M1, hM1_nn, hM1_ev⟩ := hUI 1 zero_lt_one
  have hD_int : ∀ᶠ n in atTop, Integrable (D_n n) μ := by
    filter_upwards [hM1_ev] with n hn
    let s : Set Ω := {ω | M1 ≤ |D_n n ω|}
    have hs_null : NullMeasurableSet s μ :=
      nullMeasurableSet_le aemeasurable_const
        (continuous_abs.measurable.comp_aemeasurable (hdist.forall_aemeasurable n))
    have hpw : ∀ ω, ‖D_n n ω‖ₑ ≤
        s.indicator (fun ω ↦ ENNReal.ofReal |D_n n ω|) ω + ENNReal.ofReal M1 := fun ω ↦ by
      rw [Real.eNorm_eq_ofReal_abs, Set.indicator_apply]
      split_ifs with hω
      · exact le_self_add
      · exact le_add_of_nonneg_of_le zero_le (ENNReal.ofReal_le_ofReal (not_le.mp hω).le)
    have hfin : ∫⁻ ω, ‖D_n n ω‖ₑ ∂μ < ⊤ := by
      have hle : ∫⁻ ω, ‖D_n n ω‖ₑ ∂μ ≤ ENNReal.ofReal (M1 + 1) := by
        calc ∫⁻ ω, ‖D_n n ω‖ₑ ∂μ
            ≤ ∫⁻ ω, s.indicator (fun ω ↦ ENNReal.ofReal |D_n n ω|) ω + ENNReal.ofReal M1 ∂μ :=
              lintegral_mono hpw
          _ = ∫⁻ ω, s.indicator (fun ω ↦ ENNReal.ofReal |D_n n ω|) ω ∂μ +
                ∫⁻ _ : Ω, ENNReal.ofReal M1 ∂μ := lintegral_add_right _ measurable_const
          _ = (∫⁻ ω in s, ENNReal.ofReal |D_n n ω| ∂μ) + ENNReal.ofReal M1 * μ Set.univ := by
              rw [lintegral_indicator₀ hs_null, lintegral_const]
          _ ≤ ENNReal.ofReal 1 + ENNReal.ofReal M1 := by
              rw [measure_univ, mul_one]
              exact add_le_add hn le_rfl
          _ = ENNReal.ofReal (M1 + 1) := by
              rw [← ENNReal.ofReal_add zero_le_one hM1_nn, add_comm 1 M1]
      exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top
    exact ⟨(hdist.forall_aemeasurable n).aestronglyMeasurable, hfin⟩
  have hlog0_X_int : ∀ n, Integrable
      (fun ω ↦ Ch09.logLikelihoodSum f θ₀ (fun i : Fin n ↦ X i.val ω)) μ := fun n ↦ by
    simp only [Ch09.logLikelihoodSum]
    exact integrable_finset_sum' fun i _ ↦ (hX i.val).integrable_comp hlog0_int
  have hlog0_X_mean : ∀ n,
      (∫ ω, Ch09.logLikelihoodSum f θ₀ (fun i : Fin n ↦ X i.val ω) ∂μ) =
        (n : ℝ) * expectedLogLik P f θ₀ θ₀ := fun n ↦ by
    simp only [Ch09.logLikelihoodSum]
    rw [integral_finset_sum' fun i _ ↦ (hX i.val).integrable_comp hlog0_int]
    have hterm : ∀ i : Fin n,
        (∫ ω, Real.log (f θ₀ (X i.val ω)) ∂μ) = expectedLogLik P f θ₀ θ₀ := fun i ↦ by
      have hm : AEStronglyMeasurable (fun a ↦ Real.log (f θ₀ a)) (μ.map (X i.val)) := by
        rw [(hX i.val).map_eq]
        exact hlog0_int.aestronglyMeasurable
      rw [← integral_map (hX i.val).aemeasurable hm, (hX i.val).map_eq]
      rfl
    simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hcen_int : ∀ n, Integrable (fun ω ↦
      Ch09.logLikelihoodSum f θ₀ (fun i : Fin n ↦ X i.val ω) -
        (n : ℝ) * expectedLogLik P f θ₀ θ₀) μ := fun n ↦
    (hlog0_X_int n).sub (integrable_const _)
  have hcen_mean : ∀ n, (∫ ω, (Ch09.logLikelihoodSum f θ₀ (fun i : Fin n ↦ X i.val ω) -
      (n : ℝ) * expectedLogLik P f θ₀ θ₀) ∂μ) = 0 := fun n ↦ by
    rw [integral_sub (hlog0_X_int n) (integrable_const _), hlog0_X_mean n, integral_const,
      probReal_univ, smul_eq_mul, one_mul, sub_self]
  have haic_eq : ∀ n ω, aicScore f p (θ_hat n ω) (fun i : Fin n ↦ X i.val ω) -
      (n : ℝ) * expectedLogLik P f θ₀ (θ_hat n ω) =
      (D_n n ω - (p : ℝ)) + (Ch09.logLikelihoodSum f θ₀ (fun i : Fin n ↦ X i.val ω) -
        (n : ℝ) * expectedLogLik P f θ₀ θ₀) := fun n ω ↦ by
    dsimp only [aicScore, D_n]
    ring
  have hsub_lim : Tendsto (fun n ↦ ∫ ω, D_n n ω ∂μ - (p : ℝ)) atTop (𝓝 ((p : ℝ) - (p : ℝ))) :=
    hint_lim.sub tendsto_const_nhds
  rw [sub_self] at hsub_lim
  refine hsub_lim.congr' ?_
  filter_upwards [hD_int] with n hDn_int
  simp_rw [haic_eq n]
  have h1 : Integrable (fun ω ↦ D_n n ω - (p : ℝ)) μ := hDn_int.sub (integrable_const _)
  rw [integral_add h1 (hcen_int n), integral_sub hDn_int (integrable_const _),
    integral_const, probReal_univ, smul_eq_mul, one_mul, hcen_mean n, add_zero]

/-- **Asymptotic Unbiasedness of AIC with Explicit Global Log-Integrability at `θ̂_n`**
(Wasserman, Theorem 13.18 / Eq. (13.19)): variant of
`aic_asymptotically_unbiased_of_hessian_lipschitz` explicitly assuming
`Integrable (fun a ↦ Real.log (f (θ_hat n ω) a)) (P θ₀)` globally so the expected
out-of-sample log-likelihood `expectedLogLik P f θ₀ (θ_hat n ω)` is everywhere non-defaulting
even off `Metric.ball θ₀ r_ball`. -/
theorem aic_asymptotically_unbiased_of_hessian_lipschitz_of_integrable {Ω α : Type*} {p : ℕ}
    [MeasurableSpace Ω] [MeasurableSpace α] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : EuclideanSpace ℝ (Fin p) → Measure α}
    {f : EuclideanSpace ℝ (Fin p) → α → ℝ} {θ₀ : EuclideanSpace ℝ (Fin p)}
    (hI₀ : (Ch09.fisherInfoMatrix P f θ₀).PosDef)
    (hmem : MemLp (Ch09.vecScore f θ₀) 2 (P θ₀))
    (hzero : ∫ a, Ch09.vecScore f θ₀ a ∂(P θ₀) = 0)
    {X : ℕ → Ω → α} (hindep : iIndepFun X μ) (hX : ∀ i, HasLaw (X i) (P θ₀) μ)
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hlog_hat_int : ∀ n ω, Integrable (fun a ↦ Real.log (f (θ_hat n ω) a)) (P θ₀))
    (hθ_meas : ∀ n, AEMeasurable (θ_hat n) μ)
    (hll_hat_meas : ∀ n, AEMeasurable
      (fun ω ↦ Ch09.logLikelihoodSum f (θ_hat n ω) (fun i : Fin n ↦ X i.val ω)) μ)
    (hg_hat_meas : ∀ n, AEMeasurable (fun ω ↦ expectedLogLik P f θ₀ (θ_hat n ω)) μ)
    (hcons : Ch06.IsWeaklyConsistent μ θ_hat θ₀)
    (hscore_eq : Tendsto
      (fun n ↦ μ {ω | ∑ i ∈ Finset.range n, Ch09.vecScore f (θ_hat n ω) (X i ω) ≠ 0})
      atTop (𝓝 0))
    {r_ball : ℝ} (hr_ball : 0 < r_ball)
    (hdiff_log : ∀ u ∈ Metric.ball θ₀ r_ball, ∀ a, DifferentiableAt ℝ (fun w ↦ Real.log (f w a)) u)
    (hdiff_score : ∀ u ∈ Metric.ball θ₀ r_ball, ∀ a (k : Fin p),
      DifferentiableAt ℝ (fun w ↦ (Ch09.vecScore f w a) k) u)
    (hlog0_int : Integrable (fun a ↦ Real.log (f θ₀ a)) (P θ₀))
    (hlog_meas : ∀ u ∈ Metric.ball θ₀ r_ball,
      AEStronglyMeasurable (fun a ↦ Real.log (f u a)) (P θ₀))
    (hhess_int : ∀ k l : Fin p, Integrable (fun a ↦ Ch09.vecHessianEntry f θ₀ a k l) (P θ₀))
    (hhess_mean : ∀ k l : Fin p,
      ∫ a, Ch09.vecHessianEntry f θ₀ a k l ∂(P θ₀) = -Ch09.fisherInfoMatrix P f θ₀ k l)
    {M : α → ℝ} (hM_int : Integrable M (P θ₀))
    (hM_lip : ∀ u ∈ Metric.ball θ₀ r_ball, ∀ a (k l : Fin p),
      |Ch09.vecHessianEntry f u a k l - Ch09.vecHessianEntry f θ₀ a k l| ≤ M a * dist u θ₀)
    (hUI : Ch05.AsympUnifIntegrable (fun (n : ℕ) ω ↦
      (Ch09.logLikelihoodSum f (θ_hat n ω) (fun i : Fin n ↦ X i.val ω) -
        (n : ℝ) * expectedLogLik P f θ₀ (θ_hat n ω)) -
      (Ch09.logLikelihoodSum f θ₀ (fun i : Fin n ↦ X i.val ω) -
        (n : ℝ) * expectedLogLik P f θ₀ θ₀)) atTop μ) :
    Tendsto (fun (n : ℕ) ↦ ∫ ω, (aicScore f p (θ_hat n ω) (fun i : Fin n ↦ X i.val ω) -
      (n : ℝ) * expectedLogLik P f θ₀ (θ_hat n ω)) ∂μ) atTop (𝓝 0) :=
  let _ := hlog_hat_int
  aic_asymptotically_unbiased_of_hessian_lipschitz hI₀ hmem hzero hindep hX hθ_meas
    hll_hat_meas hg_hat_meas hcons hscore_eq hr_ball hdiff_log hdiff_score hlog0_int hlog_meas
    hhess_int hhess_mean hM_int hM_lip hUI

/-- **KL Predictive Risk Form of AIC Asymptotic Unbiasedness** (Wasserman, Theorem 13.18 / Eq.
(13.19)): rewriting `expectedLogLik P f θ₀ (θ̂_n)` via `expectedLogLik_sub_eq_klDiv`,
`𝔼[aicScore f p (θ̂_n) X - n · (g(θ₀) - KL(P_{θ₀} ‖ P_{θ̂_n}))] → 0` as `n → ∞`. -/
theorem aic_klDiv_asymptotically_unbiased {Ω α : Type*} {p : ℕ}
    [MeasurableSpace Ω] [MeasurableSpace α] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : EuclideanSpace ℝ (Fin p) → Measure α} {ν : Measure α} [SigmaFinite ν]
    {f : EuclideanSpace ℝ (Fin p) → α → ℝ} {θ₀ : EuclideanSpace ℝ (Fin p)}
    (hI₀ : (Ch09.fisherInfoMatrix P f θ₀).PosDef)
    (hmem : MemLp (Ch09.vecScore f θ₀) 2 (P θ₀))
    (hzero : ∫ a, Ch09.vecScore f θ₀ a ∂(P θ₀) = 0)
    {X : ℕ → Ω → α} (hindep : iIndepFun X μ) (hX : ∀ i, HasLaw (X i) (P θ₀) μ)
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hP_hat : ∀ n ω, IsProbabilityMeasure (P (θ_hat n ω)))
    (hν₀ : TauCeti.HasDensity (P θ₀) ν (f θ₀))
    (hν_hat : ∀ n ω, TauCeti.HasDensity (P (θ_hat n ω)) ν (f (θ_hat n ω)))
    (hpos₀ : ∀ᵐ a ∂ν, 0 < f θ₀ a)
    (hpos_hat : ∀ n ω, ∀ᵐ a ∂ν, 0 < f (θ_hat n ω) a)
    (hlog_hat_int : ∀ n ω, Integrable (fun a ↦ Real.log (f (θ_hat n ω) a)) (P θ₀))
    (hθ_meas : ∀ n, AEMeasurable (θ_hat n) μ)
    (hll_hat_meas : ∀ n, AEMeasurable
      (fun ω ↦ Ch09.logLikelihoodSum f (θ_hat n ω) (fun i : Fin n ↦ X i.val ω)) μ)
    (hg_hat_meas : ∀ n, AEMeasurable (fun ω ↦ expectedLogLik P f θ₀ (θ_hat n ω)) μ)
    (hcons : Ch06.IsWeaklyConsistent μ θ_hat θ₀)
    (hscore_eq : Tendsto
      (fun n ↦ μ {ω | ∑ i ∈ Finset.range n, Ch09.vecScore f (θ_hat n ω) (X i ω) ≠ 0})
      atTop (𝓝 0))
    {r_ball : ℝ} (hr_ball : 0 < r_ball)
    (hdiff_log : ∀ u ∈ Metric.ball θ₀ r_ball, ∀ a, DifferentiableAt ℝ (fun w ↦ Real.log (f w a)) u)
    (hdiff_score : ∀ u ∈ Metric.ball θ₀ r_ball, ∀ a (k : Fin p),
      DifferentiableAt ℝ (fun w ↦ (Ch09.vecScore f w a) k) u)
    (hlog0_int : Integrable (fun a ↦ Real.log (f θ₀ a)) (P θ₀))
    (hlog_meas : ∀ u ∈ Metric.ball θ₀ r_ball,
      AEStronglyMeasurable (fun a ↦ Real.log (f u a)) (P θ₀))
    (hhess_int : ∀ k l : Fin p, Integrable (fun a ↦ Ch09.vecHessianEntry f θ₀ a k l) (P θ₀))
    (hhess_mean : ∀ k l : Fin p,
      ∫ a, Ch09.vecHessianEntry f θ₀ a k l ∂(P θ₀) = -Ch09.fisherInfoMatrix P f θ₀ k l)
    {M : α → ℝ} (hM_int : Integrable M (P θ₀))
    (hM_lip : ∀ u ∈ Metric.ball θ₀ r_ball, ∀ a (k l : Fin p),
      |Ch09.vecHessianEntry f u a k l - Ch09.vecHessianEntry f θ₀ a k l| ≤ M a * dist u θ₀)
    (hUI : Ch05.AsympUnifIntegrable (fun (n : ℕ) ω ↦
      (Ch09.logLikelihoodSum f (θ_hat n ω) (fun i : Fin n ↦ X i.val ω) -
        (n : ℝ) * expectedLogLik P f θ₀ (θ_hat n ω)) -
      (Ch09.logLikelihoodSum f θ₀ (fun i : Fin n ↦ X i.val ω) -
        (n : ℝ) * expectedLogLik P f θ₀ θ₀)) atTop μ) :
    Tendsto (fun (n : ℕ) ↦ ∫ ω,
      (aicScore f p (θ_hat n ω) (fun i : Fin n ↦ X i.val ω) -
        (n : ℝ) * (expectedLogLik P f θ₀ θ₀ -
          (InformationTheory.klDiv (P θ₀) (P (θ_hat n ω))).toReal)) ∂μ) atTop (𝓝 0) := by
  have hP0_prob : IsProbabilityMeasure (P θ₀) := by
    rw [← (hX 0).map_eq]
    exact (Measure.isProbabilityMeasure_map_iff (hX 0).aemeasurable).mpr inferInstance
  have hbase := aic_asymptotically_unbiased_of_hessian_lipschitz hI₀ hmem hzero hindep hX hθ_meas
    hll_hat_meas hg_hat_meas hcons hscore_eq hr_ball hdiff_log hdiff_score hlog0_int hlog_meas
    hhess_int hhess_mean hM_int hM_lip hUI
  refine hbase.congr fun n ↦ integral_congr_ae (.of_forall fun ω ↦ ?_)
  dsimp only
  have hkl := (expectedLogLik_sub_eq_klDiv (h₀ := hν₀) (h₁ := hν_hat n ω) hpos₀
    (hpos_hat n ω) hlog0_int (hlog_hat_int n ω)).2
  rw [hkl, sub_sub_cancel]

/-- **Gaussian Linear-Model AIC** (Wasserman, Theorem 13.18 / Eq. (13.19)):
`aic(L) = ℓ_n - tr(L) = -(n/2) log(2πσ²) - (2σ²)⁻¹ ∑ᵢ (Yᵢ - (L Y)ᵢ)² - L.trace`. -/
noncomputable def gaussianLinearModelAIC {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ)
    (σ : ℝ) (y : Fin n → ℝ) : ℝ :=
  -(n : ℝ) / 2 * Real.log (2 * Real.pi * σ ^ 2) -
    (2 * σ ^ 2)⁻¹ * ∑ i : Fin n, (y i - (L *ᵥ y) i) ^ 2 - L.trace

/-- Exact affine equivalence between `gaussianLinearModelAIC` and Mallows' `linearSmootherCp`:
`gaussianLinearModelAIC L σ y = -(n / 2) log(2πσ²) - (n / (2σ²)) C_p(L, σ, y)`. -/
theorem gaussianLinearModelAIC_eq_sub_cp {n : ℕ} (hn : 0 < n) (L : Matrix (Fin n) (Fin n) ℝ)
    {σ : ℝ} (hσ : σ ≠ 0) (y : Fin n → ℝ) :
    gaussianLinearModelAIC L σ y =
      -(n : ℝ) / 2 * Real.log (2 * Real.pi * σ ^ 2) -
        (n : ℝ) / (2 * σ ^ 2) * linearSmootherCp L σ y := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hsum_sq : ∑ i : Fin n, ((L *ᵥ y) i - y i) ^ 2 = ∑ i : Fin n, (y i - (L *ᵥ y) i) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by ring
  dsimp only [gaussianLinearModelAIC, linearSmootherCp]
  rw [hsum_sq]
  field_simp [hn_ne, hσ]
  ring

/-- **Exact Unbiasedness of Gaussian Linear-Model AIC for Out-of-Sample Gaussian Log-Likelihood**
(Wasserman, Theorem 13.18): for any linear smoother `Ŷ = L Y` applied to `Y` with
`Cov(Y) = σ² I_n` and an independent out-of-sample copy `Y*` with the same marginal means and
second moments, `𝔼[gaussianLinearModelAIC L σ Y] = 𝔼[∑ᵢ log φ(Yᵢ*; (L Y)ᵢ, σ²)]`. -/
theorem gaussianLinearModelAIC_unbiased_kl_predictive {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n)
    (L : Matrix (Fin n) (Fin n) ℝ) {σ : ℝ} (hσ : 0 < σ) (Y Y_star : Ω → Fin n → ℝ)
    (hmem_Y : ∀ i, MemLp (fun ω ↦ Y ω i) 2 μ)
    (hmem_Ys : ∀ i, MemLp (fun ω ↦ Y_star ω i) 2 μ)
    (hcov : Ch14.rvCovMatrix μ Y = σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))
    (hmean_eq : ∀ i, μ[fun ω ↦ Y_star ω i] = μ[fun ω ↦ Y ω i])
    (hmom2_eq : ∀ i, μ[fun ω ↦ Y_star ω i ^ 2] = μ[fun ω ↦ Y ω i ^ 2])
    (hindep : ∀ i, IndepFun (fun ω ↦ (L *ᵥ Y ω) i) (fun ω ↦ Y_star ω i) μ) :
    μ[fun ω ↦ gaussianLinearModelAIC L σ (Y ω)] =
      μ[fun ω ↦ ∑ i : Fin n,
        Real.log (ProbabilityTheory.gaussianPDFReal ((L *ᵥ Y ω) i) (NNReal.mk (σ ^ 2) (sq_nonneg σ))
          (Y_star ω i))] := by
  have hmem_LY : ∀ i, MemLp (fun ω ↦ (L *ᵥ Y ω) i) 2 μ := fun i ↦ by
    simp only [Matrix.mulVec, dotProduct]
    exact memLp_finset_sum' fun j _ ↦ (hmem_Y j).const_mul _
  have hcp_int : Integrable (fun ω ↦ linearSmootherCp L σ (Y ω)) μ := by
    refine (Integrable.const_mul ?_ _).add (integrable_const _)
    exact integrable_finset_sum' fun i _ ↦ ((hmem_LY i).sub (hmem_Y i)).integrable_sq
  have hrtest_int : Integrable
      (fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ((L *ᵥ Y ω) i - Y_star ω i) ^ 2) μ := by
    refine Integrable.const_mul ?_ _
    exact integrable_finset_sum' fun i _ ↦ ((hmem_LY i).sub (hmem_Ys i)).integrable_sq
  have hterm_log : ∀ ω (i : Fin n),
      Real.log (ProbabilityTheory.gaussianPDFReal ((L *ᵥ Y ω) i) (NNReal.mk (σ ^ 2) (sq_nonneg σ))
        (Y_star ω i)) =
        -(1 / 2 : ℝ) * Real.log (2 * Real.pi * σ ^ 2) -
          (2 * σ ^ 2)⁻¹ * ((L *ᵥ Y ω) i - Y_star ω i) ^ 2 := fun ω i ↦ by
    rw [ProbabilityTheory.gaussianPDFReal_def]
    dsimp only
    change Real.log ((√(2 * Real.pi * σ ^ 2))⁻¹ *
      Real.exp (-(Y_star ω i - (L *ᵥ Y ω) i) ^ 2 / (2 * σ ^ 2))) = _
    have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi * σ ^ 2) := Real.sqrt_pos.mpr (by positivity)
    rw [Real.log_mul (inv_ne_zero hsqrt_pos.ne') (Real.exp_pos _).ne', Real.log_inv,
      Real.log_sqrt (by positivity), Real.log_exp]
    ring
  have hsum_log : ∀ ω,
      (∑ i : Fin n, Real.log (ProbabilityTheory.gaussianPDFReal ((L *ᵥ Y ω) i)
          (NNReal.mk (σ ^ 2) (sq_nonneg σ)) (Y_star ω i))) =
        -(n : ℝ) / 2 * Real.log (2 * Real.pi * σ ^ 2) -
          (n : ℝ) / (2 * σ ^ 2) *
            ((n : ℝ)⁻¹ * ∑ i : Fin n, ((L *ᵥ Y ω) i - Y_star ω i) ^ 2) := fun ω ↦ by
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    simp_rw [hterm_log, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum]
    field_simp [hn_ne, hσ.ne']
  have hcp := (linearSmoother_cp_unbiased hn L σ Y Y_star hmem_Y hmem_Ys hcov hmean_eq hmom2_eq
    hindep).2
  simp_rw [gaussianLinearModelAIC_eq_sub_cp hn L hσ.ne', hsum_log]
  rw [integral_sub (integrable_const _) (hcp_int.const_mul _),
    integral_sub (integrable_const _) (hrtest_int.const_mul _)]
  simp_rw [integral_const_mul]
  have hcp' : ∫ ω, linearSmootherCp L σ (Y ω) ∂μ =
      (n : ℝ)⁻¹ * ∫ ω, ∑ i : Fin n, ((L *ᵥ Y ω) i - Y_star ω i) ^ 2 ∂μ := by
    simpa only [integral_const_mul] using hcp
  rw [hcp']

end FidelityExtensions

end AllOfStatistics.Ch13
