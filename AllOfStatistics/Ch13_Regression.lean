/-
Copyright (c) 2026 All of Statistics Formalization Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: All of Statistics Formalization Contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Chapter 13: Linear Regression

Formalization of linear regression and ordinary least squares (OLS) from Chapter 13
of Larry Wasserman's *All of Statistics*.

## Main definitions

* `AllOfStatistics.Ch13.olsObjective`: the residual sum of squares `‖y - X β‖₂²`.

## Main results

* `AllOfStatistics.Ch13.ols_minimizer_iff_normal_eq`: **OLS Normal Equations Characterization** —
  `β_hat` minimizes `olsObjective X y` over `EuclideanSpace ℝ (Fin p)` if and only if
  `Xᵀ *ᵥ (X *ᵥ β_hat.ofLp) = Xᵀ *ᵥ y.ofLp`.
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

end AllOfStatistics.Ch13
