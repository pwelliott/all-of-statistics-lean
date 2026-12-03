/-
Copyright (c) 2026 All of Statistics Formalization Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: All of Statistics Formalization Contributors
-/
module

public import AllOfStatistics.Ch06_Models
public import AllOfStatistics.Ch14_Multivariate
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Chapter 13: Linear Regression

Formalization of linear regression and ordinary least squares (OLS) from Chapter 13
of Larry Wasserman's *All of Statistics*.

## Main definitions

* `AllOfStatistics.Ch13.olsObjective`: the residual sum of squares `‖y - X β‖₂²`.
* `AllOfStatistics.Ch13.slrObjective`, `AllOfStatistics.Ch13.slrBeta0`,
  `AllOfStatistics.Ch13.slrBeta1`, `AllOfStatistics.Ch13.slrRSS`,
  `AllOfStatistics.Ch13.slrSigmaSqHat`: simple linear regression estimators and objective.
* `AllOfStatistics.Ch13.slrGaussianLogLik`: Gaussian simple linear regression log-likelihood.
* `AllOfStatistics.Ch13.multipleOLS`: closed-form multiple OLS estimator `(Xᵀ X)⁻¹ Xᵀ Y`.
* `AllOfStatistics.Ch13.linearSmootherCp`: Mallows' `C_p` / Gaussian AIC risk estimator
  for a linear smoother `Ŷ(y) = L y`.

## Main results

* `AllOfStatistics.Ch13.ols_minimizer_iff_normal_eq`: **OLS Normal Equations Characterization** —
  `β_hat` minimizes `olsObjective X y` over `EuclideanSpace ℝ (Fin p)` if and only if
  `Xᵀ *ᵥ (X *ᵥ β_hat.ofLp) = Xᵀ *ᵥ y.ofLp`.
* `AllOfStatistics.Ch13.slr_ols_unique_minimizer`: closed-form simple OLS minimizer (Thm 13.4).
* `AllOfStatistics.Ch13.slr_ols_mean_and_cov`: unbiasedness & exact covariance of SLR (Thm 13.8).
* `AllOfStatistics.Ch13.slr_sigmaSqHat_unbiased`: unbiasedness of `RSS / (n - 2)` (Thm 13.4).
* `AllOfStatistics.Ch13.slr_ols_eq_mle`: equivalence of OLS and Gaussian MLE (Thm 13.7).
* `AllOfStatistics.Ch13.slr_prediction_variance`: prediction error variance `σ²(1 + 1/n + ...)`
  (Thm 13.11).
* `AllOfStatistics.Ch13.slr_ols_weakly_consistent`: weak consistency of simple OLS (Thm 13.9).
* `AllOfStatistics.Ch13.multipleOLS_unique_minimizer`,
  `AllOfStatistics.Ch13.multipleOLS_mean_and_covMatrix`,
  `AllOfStatistics.Ch13.gauss_markov_blue`: multiple OLS optimality, unbiasedness, covariance,
  and the Gauss–Markov BLUE theorem (Thm 13.13 / Ch. 13).
* `AllOfStatistics.Ch13.training_error_optimism_and_bias`: exact optimism identity and downward
  bias of training error (Thm 13.15).
* `AllOfStatistics.Ch13.linearSmoother_cp_unbiased`: exact unbiasedness of Mallows' `C_p` /
  Gaussian AIC effective-degrees-of-freedom risk estimator (Thm 13.18).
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

end AllOfStatistics.Ch13
