/-
Copyright (c) 2026 All of Statistics Formalization Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: All of Statistics Formalization Contributors
-/
module

public import AllOfStatistics.Ch03_Expectation
public import AllOfStatistics.Ch05_Convergence
public import Mathlib.Analysis.Matrix.Order
public import TauCeti.Probability.Distributions.Gaussian.Affine
public import TauCeti.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Gaussian.Projection
public import TauCeti.Probability.Distributions.Multinomial.Basic
public import TauCeti.Probability.Distributions.Multinomial.Marginal
public import TauCeti.Probability.Distributions.Multinomial.Moments

/-!
# Chapter 14: Multivariate Models

Formalization of foundational multivariate statistical results from Chapter 14 (and related
Chapter 2–3 multivariate distribution theorems) of Larry Wasserman's *All of Statistics*:

* **Random Vectors & Covariance Matrices** (Wasserman, Theorem 3.21 & Theorem 14.1):
  `rvMeanVec`, `rvCovMatrix`, `expectation_dotProduct_rv`, `variance_dotProduct_rv`,
  `expectation_mulVec_rv`, and `covMatrix_mulVec_rv`.
* **Multivariate Normal Distribution** (Wasserman, Theorems 2.43–2.44 & Theorem 14.2):
  affine images, standard-Gaussian square-root representation, moments, coordinate marginals,
  and block independence iff cross-covariance vanishes.
* **Multivariate Normal MLE** (Wasserman, Theorem 14.3): exact quadratic-form decomposition,
  uniqueness of `μ̂ = X̄`, and joint optimality of `(X̄, Σ̂)` via spectral matrix divergence.
* **Multinomial Distribution** (Wasserman, Lemma 2.42 & Theorems 14.4–14.6): binomial coordinate
  marginals, exact mean and covariance matrix `n (diag(p) - p pᵀ)`, MLE `p̂ = X / n`, and
  asymptotic normality `√n (p̂ - p) →ᵈ N(0, diag(p) - p pᵀ)`.
-/

@[expose] public section

open Convexity Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped MatrixOrder NNReal RealInnerProductSpace Topology

namespace AllOfStatistics.Ch14

section RandomVectors

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **Mean Vector of a Random Vector** (Wasserman, Section 3.4 & 14.2):
coordinatewise expectation `𝔼[X] = (𝔼[X₁], …, 𝔼[Xₖ])`. -/
noncomputable def rvMeanVec {k : ℕ} (μ : Measure Ω) (X : Ω → Fin k → ℝ) : Fin k → ℝ :=
  fun i ↦ μ[fun ω ↦ X ω i]

/-- **Covariance Matrix of a Random Vector** (Wasserman, Section 3.4 & 14.2):
`(i, j)`-entry `Cov(Xᵢ, Xⱼ)`. -/
noncomputable def rvCovMatrix {k : ℕ} (μ : Measure Ω) (X : Ω → Fin k → ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j ↦ cov[fun ω ↦ X ω i, fun ω ↦ X ω j; μ]

/-- **Expectation of a Linear Form `aᵀ X`** (Wasserman, Theorem 3.21 & Theorem 14.1):
`𝔼[a ⬝ᵥ X] = a ⬝ᵥ 𝔼[X]`. -/
theorem expectation_dotProduct_rv {k : ℕ} {X : Ω → Fin k → ℝ}
    (hX : ∀ i, Integrable (fun ω ↦ X ω i) μ) (a : Fin k → ℝ) :
    μ[fun ω ↦ a ⬝ᵥ X ω] = a ⬝ᵥ rvMeanVec μ X := by
  simp only [dotProduct, rvMeanVec]
  rw [integral_finsetSum _ fun i _ ↦ (hX i).const_mul (a i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_const_mul]

/-- **Variance of a Linear Form `aᵀ X`** (Wasserman, Theorem 3.21 & Theorem 14.1):
`Var(a ⬝ᵥ X) = a ⬝ᵥ (Cov(X) *ᵥ a)`. -/
theorem variance_dotProduct_rv [IsFiniteMeasure μ] {k : ℕ} {X : Ω → Fin k → ℝ}
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 μ) (a : Fin k → ℝ) :
    Var[fun ω ↦ a ⬝ᵥ X ω; μ] = a ⬝ᵥ (rvCovMatrix μ X *ᵥ a) := by
  have haX : ∀ i, MemLp (fun ω ↦ a i * X ω i) 2 μ := fun i ↦ (hX i).const_mul (a i)
  have hmeas : AEMeasurable (fun ω ↦ a ⬝ᵥ X ω) μ := by
    have h1 : (fun ω ↦ a ⬝ᵥ X ω) = fun ω ↦ ∑ i : Fin k, a i * X ω i := by
      ext ω; simp [dotProduct]
    rw [h1]
    exact (Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
      (haX i).aestronglyMeasurable).aemeasurable
  have hsum_eq : (fun ω ↦ a ⬝ᵥ X ω) = ∑ i : Fin k, fun ω ↦ a i * X ω i := by
    ext ω
    simp [dotProduct]
  rw [← covariance_self hmeas, hsum_eq]
  have heq : cov[∑ i : Fin k, fun ω ↦ a i * X ω i, ∑ j : Fin k, fun ω ↦ a j * X ω j; μ] =
      ∑ i : Fin k, ∑ j : Fin k, cov[fun ω ↦ a i * X ω i, fun ω ↦ a j * X ω j; μ] := by
    simpa [Finset.sum_apply] using covariance_sum_sum haX haX
  rw [heq]
  simp only [dotProduct, mulVec, rvCovMatrix, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [covariance_const_mul_left, covariance_const_mul_right]
  ring

/-- **Expectation of a Matrix Transform `A X`** (Wasserman, Theorem 3.21 & Theorem 14.1):
`𝔼[A *ᵥ X] = A *ᵥ 𝔼[X]`. -/
theorem expectation_mulVec_rv {m k : ℕ} {X : Ω → Fin k → ℝ}
    (hX : ∀ j, Integrable (fun ω ↦ X ω j) μ) (A : Matrix (Fin m) (Fin k) ℝ) :
    rvMeanVec μ (fun ω ↦ A *ᵥ X ω) = A *ᵥ rvMeanVec μ X := by
  ext i
  exact expectation_dotProduct_rv hX (A i)

/-- **Covariance Matrix of a Matrix Transform `A X`** (Wasserman, Theorem 3.21 & Theorem 14.1):
`Cov(A *ᵥ X) = A * Cov(X) * Aᵀ`. -/
theorem covMatrix_mulVec_rv [IsFiniteMeasure μ] {m k : ℕ} {X : Ω → Fin k → ℝ}
    (hX : ∀ j, MemLp (fun ω ↦ X ω j) 2 μ) (A : Matrix (Fin m) (Fin k) ℝ) :
    rvCovMatrix μ (fun ω ↦ A *ᵥ X ω) = A * rvCovMatrix μ X * Aᵀ := by
  ext i j
  have hAiX : ∀ l, MemLp (fun ω ↦ A i l * X ω l) 2 μ := fun l ↦ (hX l).const_mul (A i l)
  have hAjX : ∀ r, MemLp (fun ω ↦ A j r * X ω r) 2 μ := fun r ↦ (hX r).const_mul (A j r)
  have hsum_i : (fun ω ↦ (A *ᵥ X ω) i) = ∑ l : Fin k, fun ω ↦ A i l * X ω l := by
    ext ω; simp [mulVec, dotProduct]
  have hsum_j : (fun ω ↦ (A *ᵥ X ω) j) = ∑ r : Fin k, fun ω ↦ A j r * X ω r := by
    ext ω; simp [mulVec, dotProduct]
  simp only [rvCovMatrix, Matrix.of_apply, hsum_i, hsum_j]
  have heq : cov[∑ l : Fin k, fun ω ↦ A i l * X ω l, ∑ r : Fin k, fun ω ↦ A j r * X ω r; μ] =
      ∑ l : Fin k, ∑ r : Fin k, cov[fun ω ↦ A i l * X ω l, fun ω ↦ A j r * X ω r; μ] := by
    simpa [Finset.sum_apply] using covariance_sum_sum hAiX hAjX
  rw [heq]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  rw [covariance_const_mul_left, covariance_const_mul_right]
  ring

end RandomVectors

section MultivariateNormal

variable {ι κ Ω : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [MeasurableSpace Ω] {P : Measure Ω}

/-- **Affine Image of a Multivariate Normal** (Wasserman, Theorem 2.44 & Theorem 14.2):
if `X ~ N(m, S)` with `S` positive semidefinite, then `L X + c ~ N(L m + c, L S Lᵀ)`. -/
theorem mvn_affine {X : Ω → EuclideanSpace ℝ ι} {m : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hX : HasLaw X (multivariateGaussian m S) P) (hS : S.PosSemidef)
    (L : Matrix κ ι ℝ) (c : EuclideanSpace ℝ κ) :
    HasLaw (fun ω ↦ L.toEuclideanLin (X ω) + c)
      (multivariateGaussian (L.toEuclideanLin m + c) (L * S * Lᵀ)) P :=
  hX.affine_multivariateGaussian hS L c

/-- **Linear Image of a Multivariate Normal** (Wasserman, Theorem 2.44 & Theorem 14.2):
if `X ~ N(m, S)` with `S` positive semidefinite, then `L X ~ N(L m, L S Lᵀ)`. -/
theorem mvn_linear {X : Ω → EuclideanSpace ℝ ι} {m : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hX : HasLaw X (multivariateGaussian m S) P) (hS : S.PosSemidef) (L : Matrix κ ι ℝ) :
    HasLaw (fun ω ↦ L.toEuclideanLin (X ω))
      (multivariateGaussian (L.toEuclideanLin m) (L * S * Lᵀ)) P := by
  simpa using mvn_affine hX hS L 0

/-- **Standard-Gaussian Square-Root Representation** (Wasserman, Theorem 2.43 & Theorem 14.2):
for `S` positive semidefinite, `N(m, S)` is the pushforward of the standard Gaussian under
`z ↦ m + S^{1/2} z`. -/
theorem mvn_eq_add_sqrt_stdGaussian (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) :
    multivariateGaussian m S =
      (stdGaussian (EuclideanSpace ℝ ι)).map
        (fun z ↦ m + Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) z) := by
  have h0 := TauCeti.Probability.map_add_smul_multivariateGaussian
    (0 : EuclideanSpace ℝ ι) hS m 1
  simp only [one_smul, add_zero, one_pow] at h0
  rw [← h0, TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt S,
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- **Mean of a Multivariate Normal** (Wasserman, Theorem 14.2): `𝔼[X] = m`. -/
theorem mvn_mean_eq {X : Ω → EuclideanSpace ℝ ι} {m : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hX : HasLaw X (multivariateGaussian m S) P) :
    ∫ ω, X ω ∂P = m :=
  TauCeti.Probability.integral_of_hasLaw_multivariateGaussian hX

/-- **Covariance Matrix of a Multivariate Normal** (Wasserman, Theorem 14.2): `Cov(N(m, S)) = S`. -/
theorem mvn_covMatrix_eq (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    TauCeti.covMatrix (multivariateGaussian m S) = S :=
  TauCeti.Probability.covMatrix_multivariateGaussian m hS

/-- **Coordinate Marginal of a Multivariate Normal** (Wasserman, Theorem 2.44 & Theorem 14.2):
if `X ~ N(m, S)` with `S` positive semidefinite, then the `i`-th coordinate `X_i` follows
`N(m_i, S_{ii})`. -/
theorem mvn_marginal_coord (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (i : ι) :
    (multivariateGaussian m S).map (fun x ↦ x i) = gaussianReal (m i) (S i i).toNNReal :=
  (measurePreserving_eval_multivariateGaussian hS).map_eq

/-- **Block Independence iff Zero Cross-Covariance** (Wasserman, Theorem 2.44 & Theorem 14.2):
two complementary coordinate blocks of `N(m, S)` are independent if and only if their
off-diagonal covariance block vanishes. -/
theorem mvn_indep_block_iff (m : EuclideanSpace ℝ (ι ⊕ κ))
    {S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (hS : S.PosSemidef) :
    IndepFun (fun x ↦ (EuclideanSpace.sumEquivProd x).1)
        (fun x ↦ (EuclideanSpace.sumEquivProd x).2) (multivariateGaussian m S) ↔
      S.submatrix Sum.inl Sum.inr = 0 :=
  TauCeti.Probability.indepFun_sumEquivProd_multivariateGaussian_iff m hS

end MultivariateNormal

section MultivariateNormalMLE

/-- **Sample Mean Vector** of `n` observations in `ℝ^k` (Wasserman, Theorem 14.3):
`X̄ = n⁻¹ ∑_{i < n} X_i`. Takes `0` when `n = 0`. -/
noncomputable def mvnSampleMean {n k : ℕ} (x : Fin n → Fin k → ℝ) : Fin k → ℝ :=
  fun r ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, x i r

/-- **Sample Covariance Matrix (MLE Denominator `n`)** (Wasserman, Theorem 14.3):
`Ŝ = n⁻¹ ∑_{i < n} (X_i - X̄)(X_i - X̄)ᵀ`. -/
noncomputable def mvnSampleCov {n k : ℕ} (x : Fin n → Fin k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun r c ↦
    (n : ℝ)⁻¹ * ∑ i : Fin n, (x i r - mvnSampleMean x r) * (x i c - mvnSampleMean x c)

/-- **Multivariate Normal Log-Likelihood** up to additive sample-size constant
`-(nk/2) log(2π)` (Wasserman, Theorem 14.3):
`ℓ(μ, V) = -(n/2) log det(V) - (1/2) ∑_{i < n} (X_i - μ)ᵀ V⁻¹ (X_i - μ)`. -/
noncomputable def mvnLogLik {n k : ℕ} (x : Fin n → Fin k → ℝ)
    (μ : Fin k → ℝ) (V : Matrix (Fin k) (Fin k) ℝ) : ℝ :=
  -(n : ℝ) / 2 * Real.log V.det - (1 / 2) * ∑ i : Fin n, (x i - μ) ⬝ᵥ (V⁻¹ *ᵥ (x i - μ))

/-- **Quadratic Form Decomposition Around Sample Mean** (Wasserman, Theorem 14.3):
for symmetric `P` and `n > 0`,
`∑ i, (x_i - μ)ᵀ P (x_i - μ) = ∑ i, (x_i - X̄)ᵀ P (x_i - X̄) + n (X̄ - μ)ᵀ P (X̄ - μ)`. -/
theorem mvn_quadForm_decomposition {n k : ℕ} (hn : 0 < n) (x : Fin n → Fin k → ℝ)
    (μ : Fin k → ℝ) {P : Matrix (Fin k) (Fin k) ℝ} (hP : P.IsSymm) :
    ∑ i : Fin n, (x i - μ) ⬝ᵥ (P *ᵥ (x i - μ)) =
      ∑ i : Fin n, (x i - mvnSampleMean x) ⬝ᵥ (P *ᵥ (x i - mvnSampleMean x)) +
        (n : ℝ) * ((mvnSampleMean x - μ) ⬝ᵥ (P *ᵥ (mvnSampleMean x - μ))) := by
  set xbar := mvnSampleMean x
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hsum_zero : ∀ r : Fin k, ∑ i : Fin n, (x i r - xbar r) = 0 := by
    intro r
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      xbar, mvnSampleMean]
    rw [← mul_assoc, mul_inv_cancel₀ hn_ne, one_mul, sub_self]
  have hsplit (i : Fin n) : x i - μ = (x i - xbar) + (xbar - μ) := by
    ext r; simp only [Pi.sub_apply, Pi.add_apply]; ring
  have hcross1 : ∑ i : Fin n, (x i - xbar) ⬝ᵥ (P *ᵥ (xbar - μ)) = 0 := by
    simp only [dotProduct, Pi.sub_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [← Finset.sum_mul, hsum_zero r, zero_mul]
  have hcross2 : ∑ i : Fin n, (xbar - μ) ⬝ᵥ (P *ᵥ (x i - xbar)) = 0 := by
    have hsymm (i : Fin n) :
        (xbar - μ) ⬝ᵥ (P *ᵥ (x i - xbar)) = (x i - xbar) ⬝ᵥ (P *ᵥ (xbar - μ)) := by
      rw [dotProduct_mulVec, dotProduct_comm _ (x i - xbar), ← mulVec_transpose, hP.eq]
    simp_rw [hsymm]
    exact hcross1
  calc ∑ i : Fin n, (x i - μ) ⬝ᵥ (P *ᵥ (x i - μ))
      = ∑ i : Fin n, (((x i - xbar) + (xbar - μ)) ⬝ᵥ (P *ᵥ ((x i - xbar) + (xbar - μ)))) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hsplit i]
    _ = ∑ i : Fin n, ((x i - xbar) ⬝ᵥ (P *ᵥ (x i - xbar)) +
          (x i - xbar) ⬝ᵥ (P *ᵥ (xbar - μ)) + (xbar - μ) ⬝ᵥ (P *ᵥ (x i - xbar)) +
          (xbar - μ) ⬝ᵥ (P *ᵥ (xbar - μ))) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [mulVec_add, dotProduct_add, add_dotProduct]
          ring
    _ = ∑ i : Fin n, (x i - xbar) ⬝ᵥ (P *ᵥ (x i - xbar)) +
          ∑ i : Fin n, (x i - xbar) ⬝ᵥ (P *ᵥ (xbar - μ)) +
          ∑ i : Fin n, (xbar - μ) ⬝ᵥ (P *ᵥ (x i - xbar)) +
          ∑ _i : Fin n, (xbar - μ) ⬝ᵥ (P *ᵥ (xbar - μ)) := by
          simp only [Finset.sum_add_distrib]
    _ = ∑ i : Fin n, (x i - xbar) ⬝ᵥ (P *ᵥ (x i - xbar)) +
          (n : ℝ) * ((xbar - μ) ⬝ᵥ (P *ᵥ (xbar - μ))) := by
          rw [hcross1, hcross2, add_zero, add_zero, Finset.sum_const, Finset.card_fin,
            nsmul_eq_mul]

/-- **Uniqueness of the MVN Mean MLE** (Wasserman, Theorem 14.3):
for `n > 0` and positive definite precision `P`, the sample mean `X̄` minimizes
`∑ i, (x_i - μ)ᵀ P (x_i - μ)` and equality holds if and only if `μ = X̄`. -/
theorem mvn_mle_mean_unique_minimizer {n k : ℕ} (hn : 0 < n) (x : Fin n → Fin k → ℝ)
    (μ : Fin k → ℝ) {P : Matrix (Fin k) (Fin k) ℝ} (hP : P.PosDef) :
    ∑ i : Fin n, (x i - mvnSampleMean x) ⬝ᵥ (P *ᵥ (x i - mvnSampleMean x)) ≤
        ∑ i : Fin n, (x i - μ) ⬝ᵥ (P *ᵥ (x i - μ)) ∧
      (∑ i : Fin n, (x i - mvnSampleMean x) ⬝ᵥ (P *ᵥ (x i - mvnSampleMean x)) =
          ∑ i : Fin n, (x i - μ) ⬝ᵥ (P *ᵥ (x i - μ)) ↔ μ = mvnSampleMean x) := by
  have hdecomp := mvn_quadForm_decomposition hn x μ hP.isHermitian.isSymm
  have hnonneg : 0 ≤ (n : ℝ) * ((mvnSampleMean x - μ) ⬝ᵥ (P *ᵥ (mvnSampleMean x - μ))) :=
    mul_nonneg (Nat.cast_nonneg n) (hP.posSemidef.dotProduct_mulVec_nonneg _)
  refine ⟨by linarith, ⟨fun heq ↦ ?_, fun hmu ↦ by rw [hmu]⟩⟩
  have hzero : (n : ℝ) * ((mvnSampleMean x - μ) ⬝ᵥ (P *ᵥ (mvnSampleMean x - μ))) = 0 := by
    linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hq0 : (mvnSampleMean x - μ) ⬝ᵥ (P *ᵥ (mvnSampleMean x - μ)) = 0 :=
    (mul_eq_zero.mp hzero).resolve_left hn_pos.ne'
  by_contra hne
  have hdiff : mvnSampleMean x - μ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hpos := hP.dotProduct_mulVec_pos hdiff
  simp only [star_trivial] at hpos
  linarith

private lemma quadForm_sum_sampleCov {n k : ℕ} (hn : 0 < n) (x : Fin n → Fin k → ℝ)
    (P : Matrix (Fin k) (Fin k) ℝ) :
    ∑ i : Fin n, (x i - mvnSampleMean x) ⬝ᵥ (P *ᵥ (x i - mvnSampleMean x)) =
      (n : ℝ) * (P * mvnSampleCov x).trace := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have htr : (n : ℝ) * (P * mvnSampleCov x).trace =
      ∑ r : Fin k, ∑ c : Fin k, ∑ i : Fin n,
        P r c * ((x i c - mvnSampleMean x c) * (x i r - mvnSampleMean x r)) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, mvnSampleCov, Matrix.of_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    field_simp [hn_ne]
  rw [htr]
  have hq : ∑ i : Fin n, (x i - mvnSampleMean x) ⬝ᵥ (P *ᵥ (x i - mvnSampleMean x)) =
      ∑ i : Fin n, ∑ r : Fin k, ∑ c : Fin k,
        (x i r - mvnSampleMean x r) * (P r c * (x i c - mvnSampleMean x c)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [dotProduct, mulVec, Pi.sub_apply, Finset.mul_sum]
  rw [hq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma trace_sub_card_sub_log_det_nonneg {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.PosDef) :
    0 ≤ A.trace - (k : ℝ) - Real.log A.det := by
  rw [hA.isHermitian.trace_eq_sum_eigenvalues, hA.isHermitian.det_eq_prod_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  have heig_pos : ∀ j : Fin k, 0 < hA.isHermitian.eigenvalues j := fun j ↦ hA.eigenvalues_pos j
  rw [Real.log_prod (fun j _ ↦ (heig_pos j).ne')]
  have hk : (k : ℝ) = ∑ _j : Fin k, (1 : ℝ) := by simp
  rw [hk, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  have hlog : Real.log (hA.isHermitian.eigenvalues j) ≤ hA.isHermitian.eigenvalues j - 1 :=
    Real.log_le_sub_one_of_pos (heig_pos j)
  linarith

/-- **Joint Optimality of the MVN MLE `(X̄, Ŝ)`** (Wasserman, Theorem 14.3):
for `n > 0` with positive definite sample covariance `Ŝ = mvnSampleCov x`, `(X̄, Ŝ)` maximizes
the multivariate normal log-likelihood over all pairs `(μ, V)` with `V` positive definite. -/
theorem mvn_mle_joint_le {n k : ℕ} (hn : 0 < n) (x : Fin n → Fin k → ℝ)
    (hS : (mvnSampleCov x).PosDef) (μ : Fin k → ℝ)
    {V : Matrix (Fin k) (Fin k) ℝ} (hV : V.PosDef) :
    mvnLogLik x μ V ≤ mvnLogLik x (mvnSampleMean x) (mvnSampleCov x) := by
  set xbar := mvnSampleMean x
  set S := mvnSampleCov x
  have hmean := (mvn_mle_mean_unique_minimizer hn x μ hV.inv).1
  have hq_S : ∑ i : Fin n, (x i - xbar) ⬝ᵥ (V⁻¹ *ᵥ (x i - xbar)) =
      (n : ℝ) * (V⁻¹ * S).trace :=
    quadForm_sum_sampleCov hn x V⁻¹
  have hS_inv_sum : ∑ i : Fin n, (x i - xbar) ⬝ᵥ (S⁻¹ *ᵥ (x i - xbar)) =
      (n : ℝ) * (S⁻¹ * S).trace :=
    quadForm_sum_sampleCov hn x S⁻¹
  have hS_inv_mul : S⁻¹ * S = 1 :=
    Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hS.det_pos.ne')
  have hS_trace : (S⁻¹ * S).trace = (k : ℝ) := by
    rw [hS_inv_mul, Matrix.trace_one, Fintype.card_fin]
  let R : Matrix (Fin k) (Fin k) ℝ := CFC.sqrt S
  have hR_nn : (0 : Matrix (Fin k) (Fin k) ℝ) ≤ R := CFC.sqrt_nonneg S
  have hR_herm : R.IsHermitian := hR_nn.posSemidef.isHermitian
  have hR_mul_R : R * R = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  have hR_det : R.det = √S.det := by
    simpa [R] using hS.posSemidef.det_sqrt
  have hR_det_ne : R.det ≠ 0 := by
    rw [hR_det]
    exact (Real.sqrt_pos.mpr hS.det_pos).ne'
  have hR_inj : Function.Injective R.vecMul := by
    intro u v huv
    have hmulVec : Rᵀ *ᵥ u = Rᵀ *ᵥ v := by
      simpa only [Matrix.mulVec_transpose] using huv
    have hdet_T : Rᵀ.det ≠ 0 := by simpa only [Matrix.det_transpose] using hR_det_ne
    exact Matrix.mulVec_injective_of_det_ne_zero hdet_T hmulVec
  let A : Matrix (Fin k) (Fin k) ℝ := R * V⁻¹ * R
  have hA_pos : A.PosDef := by
    have htmp := hV.inv.mul_mul_conjTranspose_same hR_inj
    simpa only [A, Matrix.conjTranspose_eq_transpose_of_trivial, hR_herm.isSymm.eq] using htmp
  have hA_trace : A.trace = (V⁻¹ * S).trace := by
    calc (R * V⁻¹ * R).trace = (R * (R * V⁻¹)).trace := Matrix.trace_mul_comm (R * V⁻¹) R
      _ = ((R * R) * V⁻¹).trace := by rw [← Matrix.mul_assoc]
      _ = (S * V⁻¹).trace := by rw [hR_mul_R]
      _ = (V⁻¹ * S).trace := Matrix.trace_mul_comm S V⁻¹
  have hA_det : A.det = S.det / V.det := by
    calc A.det = R.det * V⁻¹.det * R.det := by simp [A, Matrix.det_mul]
      _ = (R.det) ^ 2 * V⁻¹.det := by ring
      _ = S.det * (V.det)⁻¹ := by
          rw [hR_det, Real.sq_sqrt hS.det_pos.le, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
      _ = S.det / V.det := div_eq_mul_inv _ _
  have hdiv_nonneg : 0 ≤ (V⁻¹ * S).trace - (k : ℝ) - Real.log (S.det / V.det) := by
    rw [← hA_trace, ← hA_det]
    exact trace_sub_card_sub_log_det_nonneg hA_pos
  have hlog_eq : Real.log (S.det / V.det) = Real.log S.det - Real.log V.det :=
    Real.log_div hS.det_pos.ne' hV.det_pos.ne'
  have hbound : 0 ≤ (n : ℝ) / 2 * ((V⁻¹ * S).trace - (k : ℝ) - (Real.log S.det - Real.log V.det)) :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg n) (by norm_num)) (by linarith)
  simp only [mvnLogLik] at *
  change -(n : ℝ) / 2 * Real.log V.det - (1 / 2) * ∑ i : Fin n, (x i - μ) ⬝ᵥ (V⁻¹ *ᵥ (x i - μ)) ≤
    -(n : ℝ) / 2 * Real.log S.det - (1 / 2) * ∑ i : Fin n, (x i - xbar) ⬝ᵥ (S⁻¹ *ᵥ (x i - xbar))
  rw [hS_inv_sum, hS_trace]
  linarith

end MultivariateNormalMLE

section Multinomial

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]

/-- **Multinomial Coordinate Marginal is Binomial** (Wasserman, Lemma 2.42 & Theorem 14.4):
each cell count `X_j` of `Multinomial(n, p)` follows `Binomial(n, p_j)`. -/
theorem multinomial_marginal_binomial (n : ℕ) (p : StdSimplex NNReal ι) (i : ι) :
    (TauCeti.Probability.multinomialMeasure n p).map (fun k : ι → ℕ ↦ k i) =
      Bin(n, p.multinomialCellProbability i) :=
  TauCeti.Probability.map_eval_multinomialMeasure n p i

/-- **Mean of a Multinomial Cell Count** (Wasserman, Theorem 14.4): `𝔼[X_i] = n p_i`. -/
theorem multinomial_mean (n : ℕ) (p : StdSimplex NNReal ι) (i : ι) :
    ∫ k : ι → ℕ, (k i : ℝ) ∂TauCeti.Probability.multinomialMeasure n p =
      (n : ℝ) * p.weights i :=
  TauCeti.Probability.integral_cast_apply_multinomialMeasure n p i

/-- **Euclidean Mean Vector of the Multinomial Law** (Wasserman, Theorem 14.4):
`𝔼[X] = n p`. -/
theorem multinomial_mean_euclidean (n : ℕ) (p : StdSimplex NNReal ι) :
    ∫ z, z ∂(TauCeti.Probability.multinomialMeasure n p).map
        TauCeti.Probability.multinomialToEuclidean =
      (EuclideanSpace.equiv ι ℝ).symm (fun i ↦ (n : ℝ) * p.weights i) :=
  TauCeti.Probability.integral_id_map_multinomialToEuclidean_multinomialMeasure n p

/-- **Variance of a Multinomial Cell Count** (Wasserman, Theorem 14.4):
`Var(X_i) = n p_i (1 - p_i)`. -/
theorem multinomial_variance (n : ℕ) (p : StdSimplex NNReal ι) (i : ι) :
    Var[fun z : EuclideanSpace ℝ ι ↦ z i;
      (TauCeti.Probability.multinomialMeasure n p).map
        TauCeti.Probability.multinomialToEuclidean] =
      (n : ℝ) * p.weights i * (1 - p.weights i) :=
  TauCeti.Probability.variance_eval_map_multinomialToEuclidean_multinomialMeasure n p i

open scoped Classical in
/-- **Covariance Between Multinomial Cell Counts** (Wasserman, Theorem 14.4):
`Cov(X_i, X_j) = n (δ_{ij} p_i - p_i p_j)`. -/
theorem multinomial_covariance (n : ℕ) (p : StdSimplex NNReal ι) (i j : ι) :
    cov[fun k : ι → ℕ ↦ (k i : ℝ), fun k ↦ (k j : ℝ);
      TauCeti.Probability.multinomialMeasure n p] =
      (n : ℝ) * ((if i = j then (p.weights i : ℝ) else 0) - p.weights i * p.weights j) :=
  TauCeti.Probability.covariance_cast_apply_multinomialMeasure n p i j

open scoped Classical in
/-- **Covariance Matrix of the Multinomial Law** (Wasserman, Theorem 14.4):
`Cov(X) = n (diag(p) - p pᵀ)`. -/
theorem multinomial_covMatrix (n : ℕ) (p : StdSimplex NNReal ι) :
    TauCeti.covMatrix ((TauCeti.Probability.multinomialMeasure n p).map
        TauCeti.Probability.multinomialToEuclidean) =
      (n : ℝ) • (Matrix.diagonal (fun i ↦ (p.weights i : ℝ)) -
        Matrix.vecMulVec (fun i ↦ (p.weights i : ℝ)) fun i ↦ (p.weights i : ℝ)) :=
  TauCeti.Probability.covMatrix_map_multinomialToEuclidean_multinomialMeasure n p

/-- **Multinomial Maximum Likelihood Estimator** (Wasserman, Theorem 14.5):
`p̂_j = X_j / n`. -/
noncomputable def multinomialMLE {k : ℕ} (x : Fin k → ℕ) (n : ℕ) (j : Fin k) : ℝ :=
  (x j : ℝ) / (n : ℝ)

/-- Every coordinate of the multinomial MLE `p̂` is nonnegative. -/
theorem multinomialMLE_nonneg {k : ℕ} (x : Fin k → ℕ) (n : ℕ) (j : Fin k) :
    0 ≤ multinomialMLE x n j :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- When `n = ∑ j, x_j > 0`, the multinomial MLE coordinates sum to `1`. -/
theorem multinomialMLE_sum_eq_one {k : ℕ} (x : Fin k → ℕ) (hx : 0 < ∑ j : Fin k, x j) :
    ∑ j : Fin k, multinomialMLE x (∑ l : Fin k, x l) j = 1 := by
  simp only [multinomialMLE, ← Finset.sum_div]
  have hsum : ∑ j : Fin k, (x j : ℝ) ≠ 0 := by
    have h0 : ((∑ j : Fin k, x j : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hx.ne'
    simpa [Nat.cast_sum] using h0
  push_cast
  exact div_self hsum

/-- **Optimality of the Multinomial MLE** (Wasserman, Theorem 14.5):
for nonzero count totals `n = ∑ j, x_j > 0` and any probability vector `q` strictly positive on
observed cells (`x_j ≠ 0 → 0 < q_j`), `p̂ = x / n` maximizes the multinomial log-likelihood
`∑_{x_j ≠ 0} x_j log q_j`. -/
theorem multinomial_mle_maximizes_logLik {k : ℕ} (x : Fin k → ℕ)
    (hx : 0 < ∑ j : Fin k, x j) {q : Fin k → ℝ} (hq_nn : ∀ j, 0 ≤ q j)
    (hq_sum : ∑ j : Fin k, q j = 1) (hq_supp : ∀ j, x j ≠ 0 → 0 < q j) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ x j ≠ 0), (x j : ℝ) * Real.log (q j) ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ x j ≠ 0),
        (x j : ℝ) * Real.log (multinomialMLE x (∑ l : Fin k, x l) j) := by
  set n : ℕ := ∑ l : Fin k, x l
  set pHat : Fin k → ℝ := multinomialMLE x n
  set S : Finset (Fin k) := Finset.univ.filter fun j : Fin k ↦ x j ≠ 0
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hx
  have hterm : ∀ j ∈ S, (x j : ℝ) * Real.log (q j) - (x j : ℝ) * Real.log (pHat j) ≤
      (n : ℝ) * q j - (x j : ℝ) := by
    intro j hj
    have hj_ne : x j ≠ 0 := (Finset.mem_filter.mp hj).2
    have hxj_pos : (0 : ℝ) < x j := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj_ne)
    have hp_pos : 0 < pHat j := div_pos hxj_pos hn_pos
    have hq_pos : 0 < q j := hq_supp j hj_ne
    have hlog := Real.log_le_sub_one_of_pos (div_pos hq_pos hp_pos)
    rw [Real.log_div hq_pos.ne' hp_pos.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hxj_pos.le
    have hx_eq : (x j : ℝ) * (q j / pHat j - 1) = (n : ℝ) * q j - (x j : ℝ) := by
      simp only [pHat, multinomialMLE]
      field_simp [hxj_pos.ne', hn_pos.ne']
    linarith
  have hsum_le : ∑ j ∈ S, ((x j : ℝ) * Real.log (q j) - (x j : ℝ) * Real.log (pHat j)) ≤
      ∑ j ∈ S, ((n : ℝ) * q j - (x j : ℝ)) :=
    Finset.sum_le_sum hterm
  have hqS : ∑ j ∈ S, q j ≤ ∑ j : Fin k, q j :=
    Finset.sum_le_univ_sum_of_nonneg hq_nn
  have hxS : ∑ j ∈ S, (x j : ℝ) = ∑ j : Fin k, (x j : ℝ) := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
    simp [hj]
  have hbound : ∑ j ∈ S, ((n : ℝ) * q j - (x j : ℝ)) ≤ 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hxS]
    have hqn : (n : ℝ) * ∑ j ∈ S, q j ≤ (n : ℝ) * 1 := by
      have : ∑ j ∈ S, q j ≤ 1 := hq_sum ▸ hqS
      exact mul_le_mul_of_nonneg_left this hn_pos.le
    have hxn : ∑ j : Fin k, (x j : ℝ) = (n : ℝ) := by
      simp [n]
    linarith
  rw [Finset.sum_sub_distrib] at hsum_le
  linarith

/-- **Asymptotic Normality of the Multinomial MLE** (Wasserman, Theorem 14.6):
for i.i.d. one-hot draws `Y_0, Y_1, … ~ Multinomial(1, p)` in `ℝ^k`,
`√n (p̂_n - p) →ᵈ N(0, diag(p) - p pᵀ)`, where `p̂_n = n⁻¹ ∑_{i < n} Y_i`. -/
theorem multinomial_mle_asymptotically_normal {Ω' : Type*} [MeasurableSpace Ω']
    {μ : Measure Ω} {μ' : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    {k : ℕ} (p : StdSimplex NNReal (Fin k)) {Y : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    {Z : Ω' → EuclideanSpace ℝ (Fin k)}
    (hindep : iIndepFun Y μ)
    (hY : ∀ i, HasLaw (Y i)
      ((TauCeti.Probability.multinomialMeasure 1 p).map
        TauCeti.Probability.multinomialToEuclidean) μ)
    (hZ : HasLaw Z
      (multivariateGaussian 0
        (Matrix.diagonal (fun i ↦ (p.weights i : ℝ)) -
          Matrix.vecMulVec (fun i ↦ (p.weights i : ℝ)) fun i ↦ (p.weights i : ℝ))) μ') :
    let pVec : EuclideanSpace ℝ (Fin k) :=
      (EuclideanSpace.equiv (Fin k) ℝ).symm (fun i ↦ (p.weights i : ℝ))
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) • ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Y i ω - pVec))
      atTop Z (fun _ ↦ μ) μ' := by
  intro pVec
  have hmem0 : MemLp (Y 0) 2 μ := by
    have hm := TauCeti.Probability.memLp_id_map_multinomialToEuclidean_multinomialMeasure 1 p
    rw [← (hY 0).map_eq] at hm
    exact (memLp_map_measure_iff hm.aestronglyMeasurable (hY 0).aemeasurable).mp hm
  have hident : ∀ i, IdentDistrib (Y i) (Y 0) μ μ := fun i ↦
    ⟨(hY i).aemeasurable, (hY 0).aemeasurable, by rw [(hY i).map_eq, (hY 0).map_eq]⟩
  have hmean0 : μ[Y 0] = pVec := by
    rw [(hY 0).integral_eq,
      TauCeti.Probability.integral_id_map_multinomialToEuclidean_multinomialMeasure 1 p]
    simp [pVec]
  have hcov0 : TauCeti.covMatrix (μ.map (Y 0)) =
      Matrix.diagonal (fun i ↦ (p.weights i : ℝ)) -
        Matrix.vecMulVec (fun i ↦ (p.weights i : ℝ)) fun i ↦ (p.weights i : ℝ) := by
    rw [(hY 0).map_eq,
      TauCeti.Probability.covMatrix_map_multinomialToEuclidean_multinomialMeasure 1 p]
    ext i j
    simp [Matrix.diagonal_apply]
  have hZ' : HasLaw Z (multivariateGaussian 0 (TauCeti.covMatrix (μ.map (Y 0)))) μ' := by
    rwa [hcov0]
  have hclt := Ch05.multivariate_central_limit_theorem hmem0 hindep hident hZ'
  simpa only [hmean0] using hclt

end Multinomial

end AllOfStatistics.Ch14
