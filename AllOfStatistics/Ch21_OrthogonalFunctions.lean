/-
Copyright (c) 2026 All of Statistics Formalization Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: All of Statistics Formalization Contributors
-/
module

public import AllOfStatistics.Ch03_Expectation
public import AllOfStatistics.Ch04_Inequalities
public import AllOfStatistics.Ch05_Convergence
public import AllOfStatistics.Ch06_Models
public import Mathlib.MeasureTheory.Integral.Prod
public import TauCeti.Probability.Distributions.Gaussian.Affine
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import TauCeti.Probability.Distributions.Gaussian.PDF
public import TauCeti.Statistics.Nonparametric.GaussianSequence.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Probability.CentralLimitTheorem.Lindeberg

/-!
# Chapter 21: Orthogonal Functions and Wavelets

Formalization of orthogonal series density estimation, orthogonal series regression, the
Gaussian sequence model bridge, Haar wavelets, and universal thresholding from Chapter 21
of Larry Wasserman's *All of Statistics*:

* **21.4, 21.5, 21.6 (`OrthogonalSeriesDensity`)**: Orthonormal systems in `L²(μ_base)`,
  unbiasedness and variance `σ_j² / n` of sample Fourier coefficients, exact `L²` risk
  formula `R(J) = ∑_{j < J} σ_j² / n + ∑_{j ≥ J} β_j²`, unbiasedness of Stein/empirical
  risk estimators, and pointwise/uniform confidence envelopes.
* **21.8, 21.9, 21.11 (`OrthogonalSeriesRegression`)**: Bridge to Tau Ceti's Gaussian
  sequence model (`TauCeti.ellipsoid`, `TauCeti.gaussSeqRisk_diagonal`,
  `TauCeti.gaussSeqMinimax`, `TauCeti.gaussSeqLinearMinimax`), discrete orthonormal series
  regression coefficients (mean, covariance, exact Gaussian law, and asymptotic normality),
  exact `L²` regression risk `J σ² / n + ∑_{j ≥ J} β_j²`, and confidence intervals/bands.
* **21.13 (`haarPhi`, `haarPsi`, `haar_orthonormal`)**: Exact `L²(volume)` orthonormality
  of the Haar scaling function `1_{[0, 1)}` and dyadic Haar wavelets `ψ_{j,k}`.
* **21.15 (`universalThreshold`, `universal_threshold_zeroes_noise`)**: Gaussian Mills'-ratio
  tail bound and union bound showing that universal thresholding `σ √(2 log n)` zeroes pure
  Gaussian noise with probability converging to `1`.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace AllOfStatistics.Ch21

section OrthogonalSeriesDensity

/-- An **orthonormal system** `{φ_j}_{j ∈ ℕ}` in `L²(μ_base)` (Wasserman, §21.1):
every `φ_j` belongs to `L²(μ_base)` and `∫ φ_j φ_k dμ_base = δ_{jk}`. -/
def IsOrthonormalSystem {α : Type*} [MeasurableSpace α] (μ_base : Measure α)
    (φ : ℕ → α → ℝ) : Prop :=
  (∀ j, MemLp (φ j) 2 μ_base) ∧
    ∀ j k, ∫ x, φ j x * φ k x ∂μ_base = if j = k then 1 else 0

/-- True orthogonal expansion coefficient `β_j = ∫ φ_j(x) f(x) dμ_base`. -/
noncomputable def seriesDensityTrueCoeff {α : Type*} [MeasurableSpace α]
    (μ_base : Measure α) (φ : ℕ → α → ℝ) (f : α → ℝ) (j : ℕ) : ℝ :=
  ∫ x, φ j x * f x ∂μ_base

/-- Sample orthogonal coefficient estimator `β̂_j = n⁻¹ ∑_{i < n} φ_j(x_i)`
(Wasserman, §21.2). -/
noncomputable def seriesDensityCoeff {α : Type*} {n : ℕ} (φ : ℕ → α → ℝ)
    (x : Fin n → α) (j : ℕ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, φ j (x i)

/-- Truncated orthogonal series density estimator `f̂_J(t) = ∑_{j < J} β̂_j φ_j(t)`
(Wasserman, §21.2). -/
noncomputable def seriesDensityEstimator {α : Type*} {n : ℕ} (φ : ℕ → α → ℝ)
    (x : Fin n → α) (J : ℕ) (t : α) : ℝ :=
  ∑ j ∈ Finset.range J, seriesDensityCoeff φ x j * φ j t

/-- **Mean and Variance of Orthogonal Series Density Coefficients** (Wasserman, Theorem 21.4):
For `0 < n` and i.i.d. draws `X : Fin n → Ω → α` from law `ν` having density `f` wrt
`μ_base`, if `φ_j ∈ L²(ν)`, then:
`𝔼[β̂_j] = β_j` and `Var(β̂_j) = Var_ν(φ_j) / n`. -/
theorem seriesDensity_coeff_mean_var {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ_base ν : Measure α} {f : α → ℝ}
    {n : ℕ} (hn : 0 < n) {φ : ℕ → α → ℝ} {X : Fin n → Ω → α}
    (hX_meas : ∀ i, Measurable (X i)) (hX_law : ∀ i, P.map (X i) = ν)
    (hX_indep : iIndepFun X P) (hf : TauCeti.HasDensity ν μ_base f)
    (j : ℕ) (hφ_meas : Measurable (φ j)) (hφ_L2 : MemLp (φ j) 2 ν) :
    P[fun ω ↦ seriesDensityCoeff φ (fun i ↦ X i ω) j] =
        seriesDensityTrueCoeff μ_base φ f j ∧
      Var[fun ω ↦ seriesDensityCoeff φ (fun i ↦ X i ω) j; P] = Var[φ j; ν] / n := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hprob_nu : IsProbabilityMeasure ν := by
    have hmap : IsProbabilityMeasure (P.map (X ⟨0, hn⟩)) := inferInstance
    rwa [hX_law ⟨0, hn⟩] at hmap
  have hφ_int_nu : Integrable (φ j) ν := hφ_L2.integrable one_le_two
  have hmean_i (i : Fin n) :
      P[fun ω ↦ φ j (X i ω)] = seriesDensityTrueCoeff μ_base φ f j := by
    rw [← integral_map (hX_meas i).aemeasurable hφ_meas.aestronglyMeasurable, hX_law i]
    exact hf.integral_mul_eq (φ j)
  have hint_i (i : Fin n) : Integrable (fun ω ↦ φ j (X i ω)) P := by
    change Integrable (φ j ∘ X i) P
    rw [← integrable_map_measure hφ_meas.aestronglyMeasurable (hX_meas i).aemeasurable, hX_law i]
    exact hφ_int_nu
  have hmem_i (i : Fin n) : MemLp (fun ω ↦ φ j (X i ω)) 2 P := by
    change MemLp (φ j ∘ X i) 2 P
    rw [← memLp_map_measure_iff hφ_meas.aestronglyMeasurable (hX_meas i).aemeasurable, hX_law i]
    exact hφ_L2
  have hvar_i (i : Fin n) : Var[fun ω ↦ φ j (X i ω); P] = Var[φ j; ν] := by
    change Var[φ j ∘ X i; P] = Var[φ j; ν]
    rw [← variance_map hφ_meas.aemeasurable (hX_meas i).aemeasurable, hX_law i]
  refine ⟨?_, ?_⟩
  · unfold seriesDensityCoeff
    rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hint_i i]
    simp_rw [hmean_i, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp [hn_ne]
  · have hindep_phi : iIndepFun (fun i ω ↦ φ j (X i ω)) P :=
      hX_indep.comp (fun _ ↦ φ j) (fun _ ↦ hφ_meas)
    have hvar_sum :
        Var[∑ i : Fin n, fun ω ↦ φ j (X i ω); P] =
          ∑ i : Fin n, Var[fun ω ↦ φ j (X i ω); P] :=
      Ch03.variance_finset_sum_of_indep (fun _ _ _ _ hij ↦ hindep_phi.indepFun hij)
        (fun i _ ↦ hmem_i i)
    have hsum_fn : (fun ω ↦ ∑ i : Fin n, φ j (X i ω)) = ∑ i : Fin n, fun ω ↦ φ j (X i ω) := by
      ext ω; simp
    unfold seriesDensityCoeff
    rw [variance_const_mul, hsum_fn, hvar_sum]
    simp_rw [hvar_i, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp [hn_ne]

/-- **Exact `L²` Error Decomposition for Orthogonal Series Density Estimators**
(Wasserman, §21.2):
If `{φ_j}` is an orthonormal system in `L²(μ_base)` and `f ∈ L²(μ_base)`, then for any
coefficient vector `a : ℕ → ℝ` and truncation level `J`:
`∫ t, (∑_{j < J} a j * φ j t - f t)^2 dμ_base =`
`∑_{j < J} (a j - β_j)^2 + (∫ t, f t^2 dμ_base - ∑_{j < J} β_j^2)`. -/
theorem seriesDensity_l2_error_identity {α : Type*} [MeasurableSpace α] {μ_base : Measure α}
    {φ : ℕ → α → ℝ} (hφ : IsOrthonormalSystem μ_base φ) {f : α → ℝ} (hf_L2 : MemLp f 2 μ_base)
    (a : ℕ → ℝ) (J : ℕ) :
    ∫ t, (∑ j ∈ Finset.range J, a j * φ j t - f t) ^ 2 ∂μ_base =
      ∑ j ∈ Finset.range J, (a j - seriesDensityTrueCoeff μ_base φ f j) ^ 2 +
        ((∫ t, f t ^ 2 ∂μ_base) -
          ∑ j ∈ Finset.range J, seriesDensityTrueCoeff μ_base φ f j ^ 2) := by
  let S : α → ℝ := fun t ↦ ∑ j ∈ Finset.range J, a j * φ j t
  have hφ_mem (j : ℕ) : MemLp (φ j) 2 μ_base := hφ.1 j
  have hS_eq : S = ∑ j ∈ Finset.range J, fun t ↦ a j * φ j t := by ext t; simp [S]
  have hS_L2 : MemLp S 2 μ_base := by
    rw [hS_eq]
    exact memLp_finsetSum' (Finset.range J) fun j _ ↦ (hφ_mem j).const_mul (a j)
  have hS2_int : Integrable (fun t ↦ S t ^ 2) μ_base := hS_L2.integrable_sq
  have hSf_int : Integrable (fun t ↦ 2 * (S t * f t)) μ_base :=
    (hS_L2.integrable_mul hf_L2).const_mul 2
  have hf2_int : Integrable (fun t ↦ f t ^ 2) μ_base := hf_L2.integrable_sq
  have hS2_eval : ∫ t, S t ^ 2 ∂μ_base = ∑ j ∈ Finset.range J, a j ^ 2 := by
    have h_expand (t : α) :
        S t ^ 2 = ∑ j ∈ Finset.range J, ∑ k ∈ Finset.range J, (a j * a k) * (φ j t * φ k t) := by
      simp only [S, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    have h_int_pair (j k : ℕ) : Integrable (fun t ↦ (a j * a k) * (φ j t * φ k t)) μ_base :=
      ((hφ_mem j).integrable_mul (hφ_mem k)).const_mul _
    calc ∫ t, S t ^ 2 ∂μ_base
        = ∫ t, ∑ j ∈ Finset.range J, ∑ k ∈ Finset.range J, (a j * a k) * (φ j t * φ k t)
            ∂μ_base := by
          refine integral_congr_ae (ae_of_all _ h_expand)
      _ = ∑ j ∈ Finset.range J, ∫ t, ∑ k ∈ Finset.range J, (a j * a k) * (φ j t * φ k t)
            ∂μ_base :=
          integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ h_int_pair j k
      _ = ∑ j ∈ Finset.range J, ∑ k ∈ Finset.range J,
            (a j * a k) * ∫ t, φ j t * φ k t ∂μ_base := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [integral_finsetSum _ fun k _ ↦ h_int_pair j k]
          refine Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
      _ = ∑ j ∈ Finset.range J, ∑ k ∈ Finset.range J,
            (if j = k then a j ^ 2 else 0) := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hφ.2 j k]
          split_ifs with hjk
          · subst hjk; ring
          · simp
      _ = ∑ j ∈ Finset.range J, a j ^ 2 := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          simp [hj]
  have hSf_eval :
      ∫ t, S t * f t ∂μ_base =
        ∑ j ∈ Finset.range J, a j * seriesDensityTrueCoeff μ_base φ f j := by
    have h_expand (t : α) : S t * f t = ∑ j ∈ Finset.range J, a j * (φ j t * f t) := by
      simp only [S, Finset.sum_mul, mul_assoc]
    have h_int_j (j : ℕ) : Integrable (fun t ↦ a j * (φ j t * f t)) μ_base :=
      ((hφ_mem j).integrable_mul hf_L2).const_mul _
    calc ∫ t, S t * f t ∂μ_base
        = ∫ t, ∑ j ∈ Finset.range J, a j * (φ j t * f t) ∂μ_base :=
          integral_congr_ae (ae_of_all _ h_expand)
      _ = ∑ j ∈ Finset.range J, ∫ t, a j * (φ j t * f t) ∂μ_base :=
          integral_finsetSum _ fun j _ ↦ h_int_j j
      _ = ∑ j ∈ Finset.range J, a j * seriesDensityTrueCoeff μ_base φ f j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [integral_const_mul, seriesDensityTrueCoeff]
  have hexp_int :
      ∫ t, (S t - f t) ^ 2 ∂μ_base =
        ∫ t, ((S t ^ 2 - 2 * (S t * f t)) + f t ^ 2) ∂μ_base := by
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    dsimp only
    ring
  have hsub12 :
      ∫ t, (S t ^ 2 - 2 * (S t * f t)) ∂μ_base =
        (∫ t, S t ^ 2 ∂μ_base) - ∫ t, 2 * (S t * f t) ∂μ_base :=
    integral_sub hS2_int hSf_int
  have hadd123 :
      ∫ t, ((S t ^ 2 - 2 * (S t * f t)) + f t ^ 2) ∂μ_base =
        (∫ t, (S t ^ 2 - 2 * (S t * f t)) ∂μ_base) + ∫ t, f t ^ 2 ∂μ_base :=
    integral_add (hS2_int.sub hSf_int) hf2_int
  rw [show (∫ t, (∑ j ∈ Finset.range J, a j * φ j t - f t) ^ 2 ∂μ_base) =
      ∫ t, (S t - f t) ^ 2 ∂μ_base from rfl,
    hexp_int, hadd123, hsub12, integral_const_mul, hS2_eval, hSf_eval]
  have halg :
      (∑ j ∈ Finset.range J, a j ^ 2) -
          2 * ∑ j ∈ Finset.range J, a j * seriesDensityTrueCoeff μ_base φ f j =
        (∑ j ∈ Finset.range J, (a j - seriesDensityTrueCoeff μ_base φ f j) ^ 2) -
          ∑ j ∈ Finset.range J, seriesDensityTrueCoeff μ_base φ f j ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  linarith

/-- **Expected `L²` Risk of Orthogonal Series Density Estimator** (Wasserman, Theorem 21.5):
Under i.i.d. sampling `X : Fin n → Ω → α` from density `f` wrt `μ_base` and an orthonormal
system `φ`, the integrated squared error risk at truncation `J` satisfies:
`𝔼[∫ (f̂_J - f)^2 dμ_base] = ∑_{j < J} Var_ν(φ_j) / n + (∫ f^2 dμ_base - ∑_{j < J} β_j^2)`. -/
theorem seriesDensity_risk_formula {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ_base ν : Measure α} {f : α → ℝ}
    (hf_L2 : MemLp f 2 μ_base) {n : ℕ} (hn : 0 < n) {φ : ℕ → α → ℝ}
    (hφ_ortho : IsOrthonormalSystem μ_base φ) {X : Fin n → Ω → α}
    (hX_meas : ∀ i, Measurable (X i)) (hX_law : ∀ i, P.map (X i) = ν)
    (hX_indep : iIndepFun X P) (hf : TauCeti.HasDensity ν μ_base f)
    (J : ℕ) (hφ_meas : ∀ j ∈ Finset.range J, Measurable (φ j))
    (hφ_L2_nu : ∀ j ∈ Finset.range J, MemLp (φ j) 2 ν) :
    P[fun ω ↦ ∫ t, (seriesDensityEstimator φ (fun i ↦ X i ω) J t - f t) ^ 2 ∂μ_base] =
      (∑ j ∈ Finset.range J, Var[φ j; ν] / n) +
        ((∫ t, f t ^ 2 ∂μ_base) -
          ∑ j ∈ Finset.range J, seriesDensityTrueCoeff μ_base φ f j ^ 2) := by
  have hprob_nu : IsProbabilityMeasure ν := by
    have hmap : IsProbabilityMeasure (P.map (X ⟨0, hn⟩)) := inferInstance
    rwa [hX_law ⟨0, hn⟩] at hmap
  have h_id (ω : Ω) :
      ∫ t, (seriesDensityEstimator φ (fun i ↦ X i ω) J t - f t) ^ 2 ∂μ_base =
        (∑ j ∈ Finset.range J,
          (seriesDensityCoeff φ (fun i ↦ X i ω) j -
            seriesDensityTrueCoeff μ_base φ f j) ^ 2) +
          ((∫ t, f t ^ 2 ∂μ_base) -
            ∑ j ∈ Finset.range J, seriesDensityTrueCoeff μ_base φ f j ^ 2) := by
    simpa only [seriesDensityEstimator] using
      seriesDensity_l2_error_identity hφ_ortho hf_L2 (seriesDensityCoeff φ (fun i ↦ X i ω)) J
  have h_mem_j (j : ℕ) (hj : j ∈ Finset.range J) :
      MemLp (fun ω ↦ seriesDensityCoeff φ (fun i ↦ X i ω) j -
        seriesDensityTrueCoeff μ_base φ f j) 2 P := by
    have h_c_mem : MemLp (fun ω ↦ seriesDensityCoeff φ (fun i ↦ X i ω) j) 2 P := by
      have heq : (fun ω ↦ seriesDensityCoeff φ (fun i ↦ X i ω) j) =
          (n : ℝ)⁻¹ • ∑ i : Fin n, fun ω ↦ φ j (X i ω) := by
        ext ω
        simp [seriesDensityCoeff, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      rw [heq]
      refine MemLp.const_smul (memLp_finsetSum' Finset.univ fun i _ ↦ ?_) _
      change MemLp (φ j ∘ X i) 2 P
      rw [← memLp_map_measure_iff (hφ_meas j hj).aestronglyMeasurable
        (hX_meas i).aemeasurable, hX_law i]
      exact hφ_L2_nu j hj
    exact h_c_mem.sub (memLp_const _)
  have h_mse_j (j : ℕ) (hj : j ∈ Finset.range J) :
      P[fun ω ↦ (seriesDensityCoeff φ (fun i ↦ X i ω) j -
          seriesDensityTrueCoeff μ_base φ f j) ^ 2] = Var[φ j; ν] / n := by
    have hmv := seriesDensity_coeff_mean_var hn hX_meas hX_law hX_indep hf j
      (hφ_meas j hj) (hφ_L2_nu j hj)
    have h_c_mem : MemLp (fun ω ↦ seriesDensityCoeff φ (fun i ↦ X i ω) j) 2 P := by
      have heq : (fun ω ↦ seriesDensityCoeff φ (fun i ↦ X i ω) j) =
          (n : ℝ)⁻¹ • ∑ i : Fin n, fun ω ↦ φ j (X i ω) := by
        ext ω
        simp [seriesDensityCoeff, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      rw [heq]
      refine MemLp.const_smul (memLp_finsetSum' Finset.univ fun i _ ↦ ?_) _
      change MemLp (φ j ∘ X i) 2 P
      rw [← memLp_map_measure_iff (hφ_meas j hj).aestronglyMeasurable
        (hX_meas i).aemeasurable, hX_law i]
      exact hφ_L2_nu j hj
    have hmse := Ch06.mse_eq_bias_sq_add_variance h_c_mem (seriesDensityTrueCoeff μ_base φ f j)
    unfold Ch06.mse Ch06.bias at hmse
    rw [hmv.1, hmv.2, sub_self, zero_pow two_ne_zero, zero_add] at hmse
    exact hmse
  have h_sum_int :
      Integrable (fun ω ↦ ∑ j ∈ Finset.range J,
        (seriesDensityCoeff φ (fun i ↦ X i ω) j -
          seriesDensityTrueCoeff μ_base φ f j) ^ 2) P :=
    integrable_finsetSum _ fun j hj ↦ (h_mem_j j hj).integrable_sq
  calc P[fun ω ↦ ∫ t, (seriesDensityEstimator φ (fun i ↦ X i ω) J t - f t) ^ 2 ∂μ_base]
      = ∫ ω, ((∑ j ∈ Finset.range J,
          (seriesDensityCoeff φ (fun i ↦ X i ω) j -
            seriesDensityTrueCoeff μ_base φ f j) ^ 2) +
          ((∫ t, f t ^ 2 ∂μ_base) -
            ∑ j ∈ Finset.range J, seriesDensityTrueCoeff μ_base φ f j ^ 2)) ∂P := by
        dsimp only
        exact integral_congr_ae (ae_of_all _ h_id)
    _ = (∫ ω, ∑ j ∈ Finset.range J,
          (seriesDensityCoeff φ (fun i ↦ X i ω) j -
            seriesDensityTrueCoeff μ_base φ f j) ^ 2 ∂P) +
          ((∫ t, f t ^ 2 ∂μ_base) -
            ∑ j ∈ Finset.range J, seriesDensityTrueCoeff μ_base φ f j ^ 2) := by
        rw [integral_add h_sum_int (integrable_const _), integral_const, smul_eq_mul,
          probReal_univ, one_mul]
    _ = (∑ j ∈ Finset.range J, Var[φ j; ν] / n) +
          ((∫ t, f t ^ 2 ∂μ_base) -
            ∑ j ∈ Finset.range J, seriesDensityTrueCoeff μ_base φ f j ^ 2) := by
        rw [integral_finsetSum _ fun j hj ↦ (h_mem_j j hj).integrable_sq]
        refine congrArg (· + _) (Finset.sum_congr rfl h_mse_j)

/-- **Infinite-Tail `L²` Risk Formula under Parseval's Identity** (Wasserman, Theorem 21.5):
If `HasSum (fun j ↦ β_j^2) (∫ f^2 dμ_base)`, then:
`𝔼[∫ (f̂_J - f)^2 dμ_base] = ∑_{j < J} Var_ν(φ_j) / n + ∑' k, β_{k + J}^2`. -/
theorem seriesDensity_risk_formula_tsum {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ_base ν : Measure α} {f : α → ℝ}
    (hf_L2 : MemLp f 2 μ_base) {n : ℕ} (hn : 0 < n) {φ : ℕ → α → ℝ}
    (hφ_ortho : IsOrthonormalSystem μ_base φ) {X : Fin n → Ω → α}
    (hX_meas : ∀ i, Measurable (X i)) (hX_law : ∀ i, P.map (X i) = ν)
    (hX_indep : iIndepFun X P) (hf : TauCeti.HasDensity ν μ_base f)
    (hParseval :
      HasSum (fun j ↦ seriesDensityTrueCoeff μ_base φ f j ^ 2) (∫ t, f t ^ 2 ∂μ_base))
    (J : ℕ) (hφ_meas : ∀ j ∈ Finset.range J, Measurable (φ j))
    (hφ_L2_nu : ∀ j ∈ Finset.range J, MemLp (φ j) 2 ν) :
    P[fun ω ↦ ∫ t, (seriesDensityEstimator φ (fun i ↦ X i ω) J t - f t) ^ 2 ∂μ_base] =
      (∑ j ∈ Finset.range J, Var[φ j; ν] / n) +
        ∑' k : ℕ, seriesDensityTrueCoeff μ_base φ f (k + J) ^ 2 := by
  rw [seriesDensity_risk_formula hf_L2 hn hφ_ortho hX_meas hX_law hX_indep hf J hφ_meas hφ_L2_nu]
  have hsum_split :=
    hParseval.summable.sum_add_tsum_nat_add J (f := fun j ↦ seriesDensityTrueCoeff μ_base φ f j ^ 2)
  rw [hParseval.tsum_eq] at hsum_split
  linarith

/-- Stein / unbiased risk score for orthogonal series density estimation
`R̂_stein(J) = ∑_{j < J} (2 σ̂_j^2 / n - β̂_j^2)` (Wasserman, §21.2). -/
noncomputable def seriesDensitySteinRisk {α : Type*} {n : ℕ} (φ : ℕ → α → ℝ)
    (x : Fin n → α) (J : ℕ) : ℝ :=
  ∑ j ∈ Finset.range J,
    (2 * Ch03.sampleVariance (fun i ↦ φ j (x i)) / n - seriesDensityCoeff φ x j ^ 2)

/-- Cutoff-`N` unbiased risk estimator for orthogonal series density estimation:
`R̂_N(J) = ∑_{j < J} σ̂_j^2 / n + ∑_{j ∈ [J, N)} (β̂_j^2 - σ̂_j^2 / n)`
(Wasserman, Theorem 21.5). -/
noncomputable def seriesDensityRiskHat {α : Type*} {n : ℕ} (φ : ℕ → α → ℝ)
    (x : Fin n → α) (J N : ℕ) : ℝ :=
  (∑ j ∈ Finset.range J, Ch03.sampleVariance (fun i ↦ φ j (x i)) / n) +
    ∑ j ∈ Finset.Ico J N,
      (seriesDensityCoeff φ x j ^ 2 - Ch03.sampleVariance (fun i ↦ φ j (x i)) / n)

private lemma seriesDensity_sampleVar_mean {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure α} {n : ℕ} (hn2 : 2 ≤ n)
    {φ_j : α → ℝ} (hφ_meas : Measurable φ_j) (hφ_L2_nu : MemLp φ_j 2 ν)
    {X : Fin n → Ω → α} (hX_meas : ∀ i, Measurable (X i)) (hX_law : ∀ i, P.map (X i) = ν)
    (hX_indep : iIndepFun X P) :
    P[fun ω ↦ Ch03.sampleVariance (fun i ↦ φ_j (X i ω))] = Var[φ_j; ν] ∧
      Integrable (fun ω ↦ Ch03.sampleVariance (fun i ↦ φ_j (X i ω))) P := by
  have hprob_nu : IsProbabilityMeasure ν := by
    have hmap : IsProbabilityMeasure (P.map (X ⟨0, by omega⟩)) := inferInstance
    rwa [hX_law ⟨0, by omega⟩] at hmap
  have hpi : P.map (fun ω i ↦ X i ω) = Measure.pi (fun _ : Fin n ↦ ν) := by
    rw [hX_indep.map_fun_eq_pi_map fun i ↦ (hX_meas i).aemeasurable]
    simp_rw [hX_law]
  let sv : (Fin n → α) → ℝ := fun x ↦ Ch03.sampleVariance (φ_j ∘ x)
  have hsv_meas : Measurable sv := by
    simp only [sv, Ch03.sampleVariance, TauCeti.finiteMean_eq_inv_smul_sum, smul_eq_mul,
      Function.comp_apply]
    refine Measurable.const_mul (Finset.measurable_sum _ fun i _ ↦ ?_) _
    refine (Measurable.sub (hφ_meas.comp (measurable_pi_apply i)) ?_).pow_const 2
    exact Measurable.const_mul (Finset.measurable_sum _ fun k _ ↦
      hφ_meas.comp (measurable_pi_apply k)) _
  have hsv_int_pi : Integrable sv (Measure.pi (fun _ : Fin n ↦ ν)) := by
    have h_eq : sv = fun x ↦ ((n : ℝ) - 1)⁻¹ *
        ∑ i : Fin n, (φ_j (x i) - (n : ℝ)⁻¹ * ∑ k : Fin n, φ_j (x k)) ^ 2 := by
      ext x
      simp [sv, Ch03.sampleVariance, TauCeti.finiteMean_eq_inv_smul_sum, smul_eq_mul]
    rw [h_eq]
    refine (integrable_finsetSum _ fun i _ ↦ ?_).const_mul _
    have h_coord_L2 (k : Fin n) : MemLp (fun x : Fin n → α ↦ φ_j (x k)) 2
        (Measure.pi (fun _ : Fin n ↦ ν)) := by
      have hmap_k :
          (Measure.pi (fun _ : Fin n ↦ ν)).map (fun x : Fin n → α ↦ x k) = ν :=
        (measurePreserving_eval (fun _ : Fin n ↦ ν) k).map_eq
      change MemLp (φ_j ∘ fun x : Fin n → α ↦ x k) 2 _
      rw [← memLp_map_measure_iff hφ_meas.aestronglyMeasurable
        (measurable_pi_apply k).aemeasurable, hmap_k]
      exact hφ_L2_nu
    have h_mean_L2 :
        MemLp (fun x : Fin n → α ↦ (n : ℝ)⁻¹ * ∑ k : Fin n, φ_j (x k)) 2
          (Measure.pi (fun _ : Fin n ↦ ν)) := by
      have heq2 : (fun x : Fin n → α ↦ (n : ℝ)⁻¹ * ∑ k : Fin n, φ_j (x k)) =
          (n : ℝ)⁻¹ • ∑ k : Fin n, fun x : Fin n → α ↦ φ_j (x k) := by
        ext x; simp [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      rw [heq2]
      exact (memLp_finsetSum' Finset.univ fun k _ ↦ h_coord_L2 k).const_smul _
    exact ((h_coord_L2 i).sub h_mean_L2).integrable_sq
  have hsv_int : Integrable (fun ω ↦ sv (fun i ↦ X i ω)) P := by
    change Integrable (sv ∘ fun ω i ↦ X i ω) P
    rw [← integrable_map_measure hsv_meas.aestronglyMeasurable
      (measurable_pi_iff.mpr hX_meas).aemeasurable, hpi]
    exact hsv_int_pi
  have hsv_mean : P[fun ω ↦ sv (fun i ↦ X i ω)] = Var[φ_j; ν] := by
    rw [← integral_map (measurable_pi_iff.mpr hX_meas).aemeasurable
      hsv_meas.aestronglyMeasurable, hpi]
    exact Ch03.integral_sampleVariance_pi (κ := Fin n) (by simp [hn2]) hφ_L2_nu
  exact ⟨hsv_mean, hsv_int⟩

/-- **Unbiasedness of Orthogonal Series Risk Estimators** (Wasserman, Theorem 21.5):
For `2 ≤ n` and i.i.d. observations `X : Fin n → Ω → α` from density `f` wrt `μ_base`:
1. `𝔼[R̂_stein(J)] = R(J) - ∫ f^2 dμ_base`
2. For `J ≤ N`, `𝔼[R̂_N(J)] = ∑_{j < J} Var_ν(φ_j) / n + ∑_{j ∈ [J, N)} β_j^2`. -/
theorem seriesDensity_stein_risk_unbiased {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ_base ν : Measure α} {f : α → ℝ}
    (hf_L2 : MemLp f 2 μ_base) {n : ℕ} (hn2 : 2 ≤ n) {φ : ℕ → α → ℝ}
    (hφ_ortho : IsOrthonormalSystem μ_base φ) {X : Fin n → Ω → α}
    (hX_meas : ∀ i, Measurable (X i)) (hX_law : ∀ i, P.map (X i) = ν)
    (hX_indep : iIndepFun X P) (hf : TauCeti.HasDensity ν μ_base f)
    (J N : ℕ) (hJN : J ≤ N)
    (hφ_meas : ∀ j ∈ Finset.range N, Measurable (φ j))
    (hφ_L2_nu : ∀ j ∈ Finset.range N, MemLp (φ j) 2 ν) :
    P[fun ω ↦ seriesDensitySteinRisk φ (fun i ↦ X i ω) J] =
        P[fun ω ↦ ∫ t, (seriesDensityEstimator φ (fun i ↦ X i ω) J t - f t) ^ 2 ∂μ_base] -
          (∫ t, f t ^ 2 ∂μ_base) ∧
      P[fun ω ↦ seriesDensityRiskHat φ (fun i ↦ X i ω) J N] =
        (∑ j ∈ Finset.range J, Var[φ j; ν] / n) +
          ∑ j ∈ Finset.Ico J N, seriesDensityTrueCoeff μ_base φ f j ^ 2 := by
  have hn : 0 < n := by omega
  have h_coeff_sq (j : ℕ) (hj : j ∈ Finset.range N) :
      P[fun ω ↦ seriesDensityCoeff φ (fun i ↦ X i ω) j ^ 2] =
          Var[φ j; ν] / n + seriesDensityTrueCoeff μ_base φ f j ^ 2 ∧
        Integrable (fun ω ↦ seriesDensityCoeff φ (fun i ↦ X i ω) j ^ 2) P := by
    have hprob_nu : IsProbabilityMeasure ν := by
      have hmap : IsProbabilityMeasure (P.map (X ⟨0, hn⟩)) := inferInstance
      rwa [hX_law ⟨0, hn⟩] at hmap
    have h_c_mem : MemLp (fun ω ↦ seriesDensityCoeff φ (fun i ↦ X i ω) j) 2 P := by
      have heq : (fun ω ↦ seriesDensityCoeff φ (fun i ↦ X i ω) j) =
          (n : ℝ)⁻¹ • ∑ i : Fin n, fun ω ↦ φ j (X i ω) := by
        ext ω
        simp [seriesDensityCoeff, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      rw [heq]
      refine MemLp.const_smul (memLp_finsetSum' Finset.univ fun i _ ↦ ?_) _
      change MemLp (φ j ∘ X i) 2 P
      rw [← memLp_map_measure_iff (hφ_meas j hj).aestronglyMeasurable
        (hX_meas i).aemeasurable, hX_law i]
      exact hφ_L2_nu j hj
    have hmv := seriesDensity_coeff_mean_var hn hX_meas hX_law hX_indep hf j
      (hφ_meas j hj) (hφ_L2_nu j hj)
    have hvar_eq :
        Var[fun ω ↦ seriesDensityCoeff φ (fun i ↦ X i ω) j; P] =
          P[fun ω ↦ seriesDensityCoeff φ (fun i ↦ X i ω) j ^ 2] -
            P[fun ω ↦ seriesDensityCoeff φ (fun i ↦ X i ω) j] ^ 2 :=
      variance_eq_sub h_c_mem
    rw [hmv.1, hmv.2] at hvar_eq
    refine ⟨by linarith, h_c_mem.integrable_sq⟩
  have h_sv (j : ℕ) (hj : j ∈ Finset.range N) :=
    seriesDensity_sampleVar_mean hn2 (hφ_meas j hj) (hφ_L2_nu j hj) hX_meas hX_law hX_indep
  refine ⟨?_, ?_⟩
  · have h_int_stein :
        ∀ j ∈ Finset.range J,
          Integrable (fun ω ↦ 2 * Ch03.sampleVariance (fun i ↦ φ j (X i ω)) / n -
            seriesDensityCoeff φ (fun i ↦ X i ω) j ^ 2) P := fun j hj ↦
      (((h_sv j (Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hj) hJN))).2.const_mul
        2).div_const _).sub
        (h_coeff_sq j (Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hj) hJN))).2
    have h_stein_eval :
        P[fun ω ↦ seriesDensitySteinRisk φ (fun i ↦ X i ω) J] =
          ∑ j ∈ Finset.range J,
            (Var[φ j; ν] / n - seriesDensityTrueCoeff μ_base φ f j ^ 2) := by
      unfold seriesDensitySteinRisk
      rw [integral_finsetSum _ h_int_stein]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjN : j ∈ Finset.range N :=
        Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hj) hJN)
      rw [integral_sub (((h_sv j hjN).2.const_mul 2).div_const _) (h_coeff_sq j hjN).2,
        integral_div, integral_const_mul, (h_sv j hjN).1, (h_coeff_sq j hjN).1]
      ring
    have h_risk := seriesDensity_risk_formula hf_L2 hn hφ_ortho hX_meas hX_law hX_indep hf J
      (fun j hj ↦ hφ_meas j (Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hj) hJN)))
      (fun j hj ↦ hφ_L2_nu j (Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hj) hJN)))
    rw [h_stein_eval, h_risk, Finset.sum_sub_distrib]
    ring
  · have h_int_1 :
        Integrable (fun ω ↦ ∑ j ∈ Finset.range J,
          Ch03.sampleVariance (fun i ↦ φ j (X i ω)) / n) P :=
      integrable_finsetSum _ fun j hj ↦
        (h_sv j (Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hj) hJN))).2.div_const _
    have h_int_2 :
        Integrable (fun ω ↦ ∑ j ∈ Finset.Ico J N,
          (seriesDensityCoeff φ (fun i ↦ X i ω) j ^ 2 -
            Ch03.sampleVariance (fun i ↦ φ j (X i ω)) / n)) P :=
      integrable_finsetSum _ fun j hj ↦
        (h_coeff_sq j (Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)).2.sub
          ((h_sv j (Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)).2.div_const _)
    have h_sum1 :
        P[fun ω ↦ ∑ j ∈ Finset.range J, Ch03.sampleVariance (fun i ↦ φ j (X i ω)) / n] =
          ∑ j ∈ Finset.range J, P[fun ω ↦ Ch03.sampleVariance (fun i ↦ φ j (X i ω)) / n] :=
      integral_finsetSum _ fun j hj ↦
        (h_sv j (Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hj) hJN))).2.div_const _
    have h_sum2 :
        P[fun ω ↦ ∑ j ∈ Finset.Ico J N,
            (seriesDensityCoeff φ (fun i ↦ X i ω) j ^ 2 -
              Ch03.sampleVariance (fun i ↦ φ j (X i ω)) / n)] =
          ∑ j ∈ Finset.Ico J N,
            P[fun ω ↦ seriesDensityCoeff φ (fun i ↦ X i ω) j ^ 2 -
              Ch03.sampleVariance (fun i ↦ φ j (X i ω)) / n] :=
      integral_finsetSum _ fun j hj ↦
        (h_coeff_sq j (Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)).2.sub
          ((h_sv j (Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)).2.div_const _)
    unfold seriesDensityRiskHat
    rw [integral_add h_int_1 h_int_2, h_sum1, h_sum2]
    congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjN : j ∈ Finset.range N :=
        Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hj) hJN)
      rw [integral_div, (h_sv j hjN).1]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjN : j ∈ Finset.range N := Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2
      rw [integral_sub (h_coeff_sq j hjN).2 ((h_sv j hjN).2.div_const _), integral_div,
        (h_coeff_sq j hjN).1, (h_sv j hjN).1]
      ring

/-- **Uniform Finite-Sample Confidence Band for Truncated Orthogonal Series Density**
(Wasserman, §21.2 / Theorem 21.6):
Given bounded orthonormal functions `|φ_j(x)| ≤ M j`, `0 < J`, `0 < n`, and per-coefficient
half-widths `ε j > 0`, with probability at least
`1 - 2 * ∑_{j < J} exp(-n * ε_j^2 / (2 * M_j^2))`, simultaneously for every `t`:
`|f̂_J(t) - f_J(t)| ≤ ∑_{j < J} ε j * |φ j t|`, where
`f_J(t) = ∑_{j < J} β_j φ_j(t)`. -/
theorem seriesDensity_confidence_band {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ_base ν : Measure α} {f : α → ℝ}
    {n J : ℕ} (hn : 0 < n) (hJ : 0 < J) {φ : ℕ → α → ℝ} {X : Fin n → Ω → α}
    (hX_meas : ∀ i, Measurable (X i)) (hX_law : ∀ i, P.map (X i) = ν)
    (hX_indep : iIndepFun X P) (hf : TauCeti.HasDensity ν μ_base f)
    {M ε : ℕ → ℝ} (hM_pos : ∀ j ∈ Finset.range J, 0 < M j)
    (hε_pos : ∀ j ∈ Finset.range J, 0 < ε j)
    (hφ_meas : ∀ j ∈ Finset.range J, Measurable (φ j))
    (hφ_bdd : ∀ j ∈ Finset.range J, ∀ x, |φ j x| ≤ M j)
    (hband_meas : MeasurableSet {ω | ∀ t,
      |seriesDensityEstimator φ (fun i ↦ X i ω) J t -
        ∑ j ∈ Finset.range J, seriesDensityTrueCoeff μ_base φ f j * φ j t| ≤
          ∑ j ∈ Finset.range J, ε j * |φ j t|}) :
    1 - 2 * ∑ j ∈ Finset.range J, Real.exp (-(n : ℝ) * ε j ^ 2 / (2 * M j ^ 2)) ≤
      P.real {ω | ∀ t,
        |seriesDensityEstimator φ (fun i ↦ X i ω) J t -
          ∑ j ∈ Finset.range J, seriesDensityTrueCoeff μ_base φ f j * φ j t| ≤
            ∑ j ∈ Finset.range J, ε j * |φ j t|} := by
  have _ := hJ
  have hprob_nu : IsProbabilityMeasure ν := by
    have hmap : IsProbabilityMeasure (P.map (X ⟨0, hn⟩)) := inferInstance
    rwa [hX_law ⟨0, hn⟩] at hmap
  have h_coeff_tail (j : ℕ) (hj : j ∈ Finset.range J) :
      P.real {ω | ε j ≤ |seriesDensityCoeff φ (fun i ↦ X i ω) j -
          seriesDensityTrueCoeff μ_base φ f j|} ≤
        2 * Real.exp (-(n : ℝ) * ε j ^ 2 / (2 * M j ^ 2)) := by
    have hindep_j : iIndepFun (fun i : Fin n ↦ fun ω ↦ φ j (X i ω)) P :=
      hX_indep.comp (fun _ ↦ φ j) (fun _ ↦ hφ_meas j hj)
    have hmean_j (i : Fin n) :
        P[fun ω ↦ φ j (X i ω)] = seriesDensityTrueCoeff μ_base φ f j := by
      rw [← integral_map (hX_meas i).aemeasurable (hφ_meas j hj).aestronglyMeasurable, hX_law i]
      exact hf.integral_mul_eq (φ j)
    have hbdd_j (i : Fin n) : ∀ᵐ ω ∂P, φ j (X i ω) ∈ Set.Icc (-M j) (M j) :=
      ae_of_all _ fun ω ↦ abs_le.mp (hφ_bdd j hj (X i ω))
    have hhoeff := Ch04.hoeffding_inequality_mean_const_mean (μ := P) hn hindep_j
      (fun i ↦ ((hφ_meas j hj).comp (hX_meas i)).aemeasurable) hbdd_j hmean_j
      (hε_pos j hj).le
    have h_rw :
        {ω | ε j ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, φ j (X i ω) -
            seriesDensityTrueCoeff μ_base φ f j|} =
          {ω | ε j ≤ |seriesDensityCoeff φ (fun i ↦ X i ω) j -
            seriesDensityTrueCoeff μ_base φ f j|} := rfl
    have h_exp_rw :
        -2 * (n : ℝ) * ε j ^ 2 / (M j - -M j) ^ 2 = -(n : ℝ) * ε j ^ 2 / (2 * M j ^ 2) := by
      have hM_ne : M j ≠ 0 := (hM_pos j hj).ne'
      field_simp [hM_ne]
      ring
    rw [h_rw, h_exp_rw] at hhoeff
    exact hhoeff
  have h_compl_sub :
      {ω | ∀ t,
        |seriesDensityEstimator φ (fun i ↦ X i ω) J t -
          ∑ j ∈ Finset.range J, seriesDensityTrueCoeff μ_base φ f j * φ j t| ≤
            ∑ j ∈ Finset.range J, ε j * |φ j t|}ᶜ ⊆
        ⋃ j : Fin J,
          {ω | ε j.val ≤ |seriesDensityCoeff φ (fun i ↦ X i ω) j.val -
            seriesDensityTrueCoeff μ_base φ f j.val|} := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_iUnion, not_exists, Set.mem_ofPred_eq, not_le] at hnot
    apply hω
    intro t
    have h_eq :
        seriesDensityEstimator φ (fun i ↦ X i ω) J t -
          ∑ j ∈ Finset.range J, seriesDensityTrueCoeff μ_base φ f j * φ j t =
            ∑ j ∈ Finset.range J, (seriesDensityCoeff φ (fun i ↦ X i ω) j -
              seriesDensityTrueCoeff μ_base φ f j) * φ j t := by
      unfold seriesDensityEstimator
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [h_eq]
    calc |∑ j ∈ Finset.range J, (seriesDensityCoeff φ (fun i ↦ X i ω) j -
            seriesDensityTrueCoeff μ_base φ f j) * φ j t|
        ≤ ∑ j ∈ Finset.range J, |(seriesDensityCoeff φ (fun i ↦ X i ω) j -
            seriesDensityTrueCoeff μ_base φ f j) * φ j t| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j ∈ Finset.range J, |seriesDensityCoeff φ (fun i ↦ X i ω) j -
            seriesDensityTrueCoeff μ_base φ f j| * |φ j t| := by
          refine Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
      _ ≤ ∑ j ∈ Finset.range J, ε j * |φ j t| := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          exact mul_le_mul_of_nonneg_right
            (le_of_lt (hnot ⟨j, Finset.mem_range.mp hj⟩)) (abs_nonneg _)
  have hfail :
      P.real {ω | ∀ t,
        |seriesDensityEstimator φ (fun i ↦ X i ω) J t -
          ∑ j ∈ Finset.range J, seriesDensityTrueCoeff μ_base φ f j * φ j t| ≤
            ∑ j ∈ Finset.range J, ε j * |φ j t|}ᶜ ≤
        2 * ∑ j ∈ Finset.range J, Real.exp (-(n : ℝ) * ε j ^ 2 / (2 * M j ^ 2)) := by
    calc P.real {ω | ∀ t,
          |seriesDensityEstimator φ (fun i ↦ X i ω) J t -
            ∑ j ∈ Finset.range J, seriesDensityTrueCoeff μ_base φ f j * φ j t| ≤
              ∑ j ∈ Finset.range J, ε j * |φ j t|}ᶜ
        ≤ P.real (⋃ j : Fin J,
            {ω | ε j.val ≤ |seriesDensityCoeff φ (fun i ↦ X i ω) j.val -
              seriesDensityTrueCoeff μ_base φ f j.val|}) := measureReal_mono h_compl_sub
      _ ≤ ∑ j : Fin J, P.real {ω | ε j.val ≤ |seriesDensityCoeff φ (fun i ↦ X i ω) j.val -
            seriesDensityTrueCoeff μ_base φ f j.val|} :=
          measureReal_iUnion_fintype_le _
      _ ≤ ∑ j : Fin J, 2 * Real.exp (-(n : ℝ) * ε j.val ^ 2 / (2 * M j.val ^ 2)) :=
          Finset.sum_le_sum fun j _ ↦ h_coeff_tail j.val (Finset.mem_range.mpr j.isLt)
      _ = ∑ j ∈ Finset.range J, 2 * Real.exp (-(n : ℝ) * ε j ^ 2 / (2 * M j ^ 2)) :=
          Fin.sum_univ_eq_sum_range (fun j ↦ 2 * Real.exp (-(n : ℝ) * ε j ^ 2 / (2 * M j ^ 2))) J
      _ = 2 * ∑ j ∈ Finset.range J, Real.exp (-(n : ℝ) * ε j ^ 2 / (2 * M j ^ 2)) :=
          (Finset.mul_sum _ _ _).symm
  rw [measureReal_compl hband_meas, probReal_univ] at hfail
  linarith

/-- **Pointwise Asymptotic Normal Confidence Interval for Orthogonal Series Density**
(Wasserman, Theorem 21.6):
For fixed `t` and truncation `J`, letting `σ(t)^2 = Var_ν(∑_{j < J} φ_j(t) φ_j(·)) > 0`,
the interval `f̂_J(t) ± z_{α/2} * σ(t) / √n` has asymptotic coverage `1 - α`. -/
theorem seriesDensity_pointwise_clt_interval {Ω α_sp : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α_sp] {P : Measure Ω} [IsProbabilityMeasure P] {μ_base ν : Measure α_sp}
    {f : α_sp → ℝ} {φ : ℕ → α_sp → ℝ} {X : ℕ → Ω → α_sp}
    (hX_meas : ∀ i, Measurable (X i)) (hX_law : ∀ i, P.map (X i) = ν)
    (hX_indep : iIndepFun X P) (hf : TauCeti.HasDensity ν μ_base f) (J : ℕ) (t : α_sp)
    (hφ_meas : ∀ j ∈ Finset.range J, Measurable (φ j))
    (hφ_L2_nu : ∀ j ∈ Finset.range J, MemLp (φ j) 2 ν)
    (hσ_pos : 0 < Var[fun x ↦ ∑ j ∈ Finset.range J, φ j t * φ j x; ν])
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    Tendsto
      (fun n : ℕ ↦ P.real {ω |
        (∑ j ∈ Finset.range J, seriesDensityTrueCoeff μ_base φ f j * φ j t) ∈
          Ch06.normalConfidenceInterval
            (seriesDensityEstimator φ (fun i : Fin n ↦ X i ω) J t)
            (√Var[fun x ↦ ∑ j ∈ Finset.range J, φ j t * φ j x; ν] / √n) α})
      Filter.atTop (𝓝 (1 - α)) := by
  have hprob_nu : IsProbabilityMeasure ν := by
    have hmap : IsProbabilityMeasure (P.map (X 0)) := inferInstance
    rwa [hX_law 0] at hmap
  let g_t : α_sp → ℝ := fun x ↦ ∑ j ∈ Finset.range J, φ j t * φ j x
  have hg_meas : Measurable g_t :=
    Finset.measurable_sum _ fun j hj ↦ (hφ_meas j hj).const_mul (φ j t)
  have hg_L2 : MemLp g_t 2 ν := by
    have hg_eq : g_t = ∑ j ∈ Finset.range J, fun x ↦ φ j t * φ j x := by
      ext x; simp [g_t]
    rw [hg_eq]
    exact memLp_finsetSum' (Finset.range J) fun j hj ↦ (hφ_L2_nu j hj).const_mul (φ j t)
  let Y : ℕ → Ω → ℝ := fun k ω ↦ g_t (X k ω)
  have hY_mem : MemLp (Y 0) 2 P := by
    change MemLp (g_t ∘ X 0) 2 P
    rw [← memLp_map_measure_iff hg_meas.aestronglyMeasurable (hX_meas 0).aemeasurable, hX_law 0]
    exact hg_L2
  have hY_indep : iIndepFun Y P := hX_indep.comp (fun _ ↦ g_t) (fun _ ↦ hg_meas)
  have hY_ident (k : ℕ) : IdentDistrib (Y k) (Y 0) P P := by
    refine ⟨(hg_meas.comp (hX_meas k)).aemeasurable, (hg_meas.comp (hX_meas 0)).aemeasurable, ?_⟩
    change P.map (g_t ∘ X k) = P.map (g_t ∘ X 0)
    rw [← Measure.map_map hg_meas (hX_meas k), ← Measure.map_map hg_meas (hX_meas 0),
      hX_law k, hX_law 0]
  have hY_mean : P[Y 0] = ∑ j ∈ Finset.range J, seriesDensityTrueCoeff μ_base φ f j * φ j t := by
    have h1 : P[Y 0] = ∫ x, g_t x ∂ν := by
      rw [← integral_map (hX_meas 0).aemeasurable hg_meas.aestronglyMeasurable, hX_law 0]
    have h_int_j (j : ℕ) (hj : j ∈ Finset.range J) : Integrable (fun x ↦ φ j t * φ j x) ν :=
      ((hφ_L2_nu j hj).integrable one_le_two).const_mul _
    rw [h1]
    simp only [g_t]
    rw [integral_finsetSum _ h_int_j]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [integral_const_mul, hf.integral_mul_eq (φ j)]
    simp only [seriesDensityTrueCoeff]
    ring
  have hY_var : Var[Y 0; P] = Var[g_t; ν] := by
    change Var[g_t ∘ X 0; P] = Var[g_t; ν]
    rw [← variance_map hg_meas.aemeasurable (hX_meas 0).aemeasurable, hX_law 0]
  have hclt := Ch05.central_limit_theorem_standardized (Z := (id : ℝ → ℝ)) (μ' := gaussianReal 0 1)
    hY_mem (by rw [hY_var]; exact hσ_pos.ne') hY_indep hY_ident ⟨aemeasurable_id, Measure.map_id⟩
  set z : ℝ := Ch06.normalQuantile (1 - α / 2)
  have hz_pos : 0 < z := Ch06.normalQuantile_pos (by linarith [hα.1, hα.2]) (by linarith [hα.1])
  have hfront : gaussianReal 0 1 (frontier (Set.Ioo (-z) z)) = 0 := by
    have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    rw [frontier_Ioo (neg_lt_self hz_pos), ← Set.singleton_union]
    exact measure_union_null (measure_singleton (-z)) (measure_singleton z)
  have hlim := Ch06.tendsto_measureReal_of_null_frontier_gaussianReal (X := fun _ ↦ Ω)
    (μ := fun _ ↦ P) hclt measurableSet_Ioo hfront
  rw [Ch06.measureReal_gaussianReal_Ioo_quantile hα] at hlim
  have hevent (n : ℕ) (hn : 0 < n) :
      {ω | (∑ j ∈ Finset.range J, seriesDensityTrueCoeff μ_base φ f j * φ j t) ∈
          Ch06.normalConfidenceInterval
            (seriesDensityEstimator φ (fun i : Fin n ↦ X i ω) J t)
            (√Var[g_t; ν] / √n) α} =
        {ω | √(n : ℝ) * ((∑ k ∈ Finset.range n, Y k ω) / n - P[Y 0]) / √Var[Y 0; P] ∈
          Set.Ioo (-z) z} := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have h_sqrt_n : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have h_sqrt_v : 0 < √Var[g_t; ν] := Real.sqrt_pos.mpr hσ_pos
    ext ω
    have h_est_eq :
        seriesDensityEstimator φ (fun i : Fin n ↦ X i ω) J t =
          (∑ k ∈ Finset.range n, Y k ω) / n := by
      calc seriesDensityEstimator φ (fun i : Fin n ↦ X i ω) J t
          = ∑ j ∈ Finset.range J, (n : ℝ)⁻¹ * ∑ i : Fin n, (φ j t * φ j (X i ω)) := by
            simp only [seriesDensityEstimator, seriesDensityCoeff, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
            ring
        _ = (n : ℝ)⁻¹ * ∑ j ∈ Finset.range J, ∑ i : Fin n, φ j t * φ j (X i ω) :=
            (Finset.mul_sum _ _ _).symm
        _ = (n : ℝ)⁻¹ * ∑ i : Fin n, Y i ω := by
            rw [Finset.sum_comm]
        _ = (∑ k ∈ Finset.range n, Y k ω) / n := by
            rw [Fin.sum_univ_eq_sum_range (fun k ↦ Y k ω) n, div_eq_inv_mul]
    have hci (a b c : ℝ) : (a - b < c ∧ c < a + b) ↔ |a - c| < b := by
      rw [abs_sub_lt_iff]
      constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    simp only [Set.mem_ofPred_eq, Ch06.normalConfidenceInterval, Set.mem_Ioo, h_est_eq,
      ← hY_mean, hY_var]
    rw [hci, ← abs_lt, abs_div, abs_of_pos h_sqrt_v]
    dsimp only [z]
    constructor
    · intro h
      rw [div_lt_iff₀ h_sqrt_v]
      calc |√(n : ℝ) * ((∑ k ∈ Finset.range n, Y k ω) / n - P[Y 0])|
          = √(n : ℝ) * |((∑ k ∈ Finset.range n, Y k ω) / n - P[Y 0])| := by
            rw [abs_mul, abs_of_pos h_sqrt_n]
        _ < √(n : ℝ) * (Ch06.normalQuantile (1 - α / 2) * (√Var[g_t; ν] / √(n : ℝ))) :=
            mul_lt_mul_of_pos_left h h_sqrt_n
        _ = Ch06.normalQuantile (1 - α / 2) * √Var[g_t; ν] := by field_simp [h_sqrt_n.ne']
    · intro h
      rw [div_lt_iff₀ h_sqrt_v] at h
      calc |((∑ k ∈ Finset.range n, Y k ω) / n - P[Y 0])|
          = (√(n : ℝ))⁻¹ * |√(n : ℝ) * ((∑ k ∈ Finset.range n, Y k ω) / n - P[Y 0])| := by
            rw [abs_mul, abs_of_pos h_sqrt_n]
            field_simp [h_sqrt_n.ne']
        _ < (√(n : ℝ))⁻¹ * (Ch06.normalQuantile (1 - α / 2) * √Var[g_t; ν]) :=
            mul_lt_mul_of_pos_left h (inv_pos.mpr h_sqrt_n)
        _ = Ch06.normalQuantile (1 - α / 2) * (√Var[g_t; ν] / √(n : ℝ)) := by ring
  refine Tendsto.congr' ?_ hlim
  rw [Filter.eventuallyEq_iff_exists_mem]
  exact ⟨Set.Ici 1, Filter.mem_atTop 1, fun n hn ↦ congrArg P.real (hevent n hn).symm⟩

end OrthogonalSeriesDensity

section OrthogonalSeriesRegression

/-- **Gaussian Sequence Truncation Risk Bridge** (Wasserman, §21.3 / Theorem 21.9):
Bridge to `TauCeti.gaussSeqRisk_diagonal`: projecting onto the first `J` coordinates (`c j = 1`
for `j < J`, `0` for `j ≥ J`) achieves exact Gaussian sequence risk
`J * ε^2 + ∑' k, θ (k + J)^2` (with `ε = σ / √n`). -/
theorem gaussSeqRisk_truncation (θ : ℕ → ℝ) (ε : ℝ) (J : ℕ) :
    let c : ℕ → ℝ := fun j ↦ if j < J then 1 else 0
    ∃ hc : Measurable fun y : ℕ → ℝ ↦ fun j ↦ c j * y j,
      TauCeti.gaussSeqRisk (ProbabilityTheory.Kernel.deterministic _ hc) θ ε =
        ENNReal.ofReal ((J : ℝ) * ε ^ 2) + ∑' k : ℕ, ENNReal.ofReal (θ (k + J) ^ 2) := by
  intro c
  obtain ⟨hc, hrisk⟩ := TauCeti.gaussSeqRisk_diagonal c θ ε
  refine ⟨hc, hrisk.trans ?_⟩
  let g : ℕ → ℝ≥0∞ := fun j ↦ ENNReal.ofReal (c j ^ 2 * ε ^ 2 + (1 - c j) ^ 2 * θ j ^ 2)
  have hsplit := Summable.sum_add_tsum_nat_add' (f := g) (k := J) CompleteLattice.summable
  dsimp only [g] at hsplit
  rw [← hsplit]
  congr 1
  · have h_prefix :
        ∑ j ∈ Finset.range J, ENNReal.ofReal (c j ^ 2 * ε ^ 2 + (1 - c j) ^ 2 * θ j ^ 2) =
          ∑ _j ∈ Finset.range J, ENNReal.ofReal (ε ^ 2) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < J := Finset.mem_range.mp hj
      simp [c, hj_lt]
    rw [h_prefix, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg J)]
  · refine tsum_congr fun k ↦ ?_
    have hk : ¬ (k + J < J) := by omega
    simp [c, hk]

/-- **Ellipsoid Minimax Upper Bound via Linear Truncation** (Wasserman, §21.3):
Bridge to `TauCeti.ellipsoid`, `TauCeti.gaussSeqMinimax`, and `TauCeti.gaussSeqLinearMinimax`:
if `a J > 0` and `a j ≥ a J` for all `j ≥ J`, then the minimax risk over `TauCeti.ellipsoid a C`
at noise level `ε` is bounded by `J * ε^2 + C^2 / a J ^ 2`. -/
theorem gaussSeqMinimax_ellipsoid_le (a : ℕ → ℝ) (C ε : ℝ) (J : ℕ) (haJ : 0 < a J)
    (ha_mono : ∀ j, J ≤ j → a J ≤ a j) :
    TauCeti.gaussSeqMinimax (TauCeti.ellipsoid a C) ε ≤
      TauCeti.gaussSeqLinearMinimax (TauCeti.ellipsoid a C) ε ∧
      TauCeti.gaussSeqLinearMinimax (TauCeti.ellipsoid a C) ε ≤
        ENNReal.ofReal ((J : ℝ) * ε ^ 2 + C ^ 2 / a J ^ 2) := by
  refine ⟨TauCeti.gaussSeqMinimax_le_gaussSeqLinearMinimax _ _, ?_⟩
  let c : ℕ → ℝ := fun j ↦ if j < J then 1 else 0
  rw [TauCeti.gaussSeqLinearMinimax_def]
  refine iInf_le_of_le c (iSup₂_le fun θ hθ ↦ ?_)
  let g : ℕ → ℝ≥0∞ := fun j ↦ ENNReal.ofReal (c j ^ 2 * ε ^ 2 + (1 - c j) ^ 2 * θ j ^ 2)
  have hsplit := Summable.sum_add_tsum_nat_add' (f := g) (k := J) CompleteLattice.summable
  dsimp only [g] at hsplit
  rw [← hsplit]
  have h_pref :
      ∑ j ∈ Finset.range J, ENNReal.ofReal (c j ^ 2 * ε ^ 2 + (1 - c j) ^ 2 * θ j ^ 2) =
        ENNReal.ofReal ((J : ℝ) * ε ^ 2) := by
    have h1 :
        ∑ j ∈ Finset.range J, ENNReal.ofReal (c j ^ 2 * ε ^ 2 + (1 - c j) ^ 2 * θ j ^ 2) =
          ∑ _j ∈ Finset.range J, ENNReal.ofReal (ε ^ 2) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp [c, Finset.mem_range.mp hj]
    rw [h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg J)]
  have h_tail :
      ∑' k : ℕ, ENNReal.ofReal (c (k + J) ^ 2 * ε ^ 2 + (1 - c (k + J)) ^ 2 * θ (k + J) ^ 2) ≤
        ENNReal.ofReal (C ^ 2 / a J ^ 2) := by
    have h_term (k : ℕ) :
        ENNReal.ofReal (c (k + J) ^ 2 * ε ^ 2 + (1 - c (k + J)) ^ 2 * θ (k + J) ^ 2) ≤
          ENNReal.ofReal (a J ^ 2)⁻¹ * ENNReal.ofReal (a (k + J) ^ 2 * θ (k + J) ^ 2) := by
      have hk : ¬ (k + J < J) := by omega
      simp only [c, hk, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_mul, sub_zero, one_pow, one_mul, zero_add]
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg _))]
      refine ENNReal.ofReal_le_ofReal ?_
      have ha_sq : a J ^ 2 ≤ a (k + J) ^ 2 :=
        pow_le_pow_left₀ haJ.le (ha_mono (k + J) (Nat.le_add_left J k)) 2
      have haJ2_pos : 0 < a J ^ 2 := sq_pos_of_pos haJ
      calc θ (k + J) ^ 2 = (a J ^ 2)⁻¹ * (a J ^ 2 * θ (k + J) ^ 2) := by
            field_simp [haJ2_pos.ne']
        _ ≤ (a J ^ 2)⁻¹ * (a (k + J) ^ 2 * θ (k + J) ^ 2) := by gcongr
    have h_ell :
        ∑' k : ℕ, ENNReal.ofReal (a (k + J) ^ 2 * θ (k + J) ^ 2) ≤ ENNReal.ofReal (C ^ 2) :=
      calc ∑' k : ℕ, ENNReal.ofReal (a (k + J) ^ 2 * θ (k + J) ^ 2)
          ≤ ∑' j : ℕ, ENNReal.ofReal (a j ^ 2 * θ j ^ 2) := by
            let a_fn : ℕ → ℝ≥0∞ := fun j ↦ ENNReal.ofReal (a j ^ 2 * θ j ^ 2)
            have hsplit_a :=
              Summable.sum_add_tsum_nat_add' (f := a_fn) (k := J) CompleteLattice.summable
            dsimp only [a_fn] at hsplit_a
            rw [← hsplit_a]
            exact le_add_self
        _ ≤ ENNReal.ofReal (C ^ 2) := TauCeti.mem_ellipsoid.mp hθ
    calc ∑' k : ℕ,
          ENNReal.ofReal (c (k + J) ^ 2 * ε ^ 2 + (1 - c (k + J)) ^ 2 * θ (k + J) ^ 2)
        ≤ ∑' k : ℕ, ENNReal.ofReal (a J ^ 2)⁻¹ * ENNReal.ofReal (a (k + J) ^ 2 * θ (k + J) ^ 2) :=
          tsum_le_tsum h_term
      _ = ENNReal.ofReal (a J ^ 2)⁻¹ *
            ∑' k : ℕ, ENNReal.ofReal (a (k + J) ^ 2 * θ (k + J) ^ 2) := ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal (a J ^ 2)⁻¹ * ENNReal.ofReal (C ^ 2) := by gcongr
      _ = ENNReal.ofReal (C ^ 2 / a J ^ 2) := by
          rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg _)), inv_mul_eq_div]
  rw [h_pref]
  calc ENNReal.ofReal ((J : ℝ) * ε ^ 2) +
        ∑' k : ℕ, ENNReal.ofReal (c (k + J) ^ 2 * ε ^ 2 + (1 - c (k + J)) ^ 2 * θ (k + J) ^ 2)
      ≤ ENNReal.ofReal ((J : ℝ) * ε ^ 2) + ENNReal.ofReal (C ^ 2 / a J ^ 2) := by gcongr
    _ = ENNReal.ofReal ((J : ℝ) * ε ^ 2 + C ^ 2 / a J ^ 2) :=
        (ENNReal.ofReal_add (by positivity) (by positivity)).symm

/-- Discrete orthonormal system of `M` basis vectors on design points `{0, ..., n-1}`
(Wasserman, §21.3): `n⁻¹ ∑_{i < n} φ_j(i) φ_k(i) = δ_{jk}` for `j, k < M` (`M ≤ n`). -/
def IsDiscreteOrthonormalOn {n : ℕ} (M : ℕ) (φ : ℕ → Fin n → ℝ) : Prop :=
  ∀ j < M, ∀ k < M, (n : ℝ)⁻¹ * ∑ i : Fin n, φ j i * φ k i = if j = k then 1 else 0

/-- Non-vacuity witness for `IsDiscreteOrthonormalOn`: for any `0 < n`, the scaled canonical
basis vectors `φ_j(i) = √n · 1_{i = j}` (`j < n`) satisfy `IsDiscreteOrthonormalOn n φ`. -/
theorem isDiscreteOrthonormalOn_stdBasis {n : ℕ} (hn : 0 < n) :
    IsDiscreteOrthonormalOn n (fun j (i : Fin n) ↦ if i.val = j then √(n : ℝ) else 0) := by
  intro j hj k _
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let j0 : Fin n := ⟨j, hj⟩
  rw [Finset.sum_eq_single j0]
  · dsimp only
    have h1 : (if j0.val = j then √(n : ℝ) else 0) = √(n : ℝ) := by simp [j0]
    have h2 : (if j0.val = k then √(n : ℝ) else 0) = if j = k then √(n : ℝ) else 0 := rfl
    rw [h1, h2]
    split_ifs with hjk
    · rw [Real.mul_self_sqrt hn_pos.le, inv_mul_cancel₀ hn_pos.ne']
    · simp
  · intro i _ hij
    have hij_val : i.val ≠ j := fun h ↦ hij (Fin.ext h)
    simp [hij_val]
  · intro hmem
    exact absurd (Finset.mem_univ j0) hmem

/-- Empirical orthogonal series regression coefficient
`β̂_j = n⁻¹ ∑_{i < n} φ_j(i) y_i` (Wasserman, §21.3). -/
noncomputable def seriesRegCoeff {n : ℕ} (φ : ℕ → Fin n → ℝ) (y : Fin n → ℝ) (j : ℕ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, φ j i * y i

/-- Truncated orthogonal series regression estimator
`r̂_J(i) = ∑_{j < J} β̂_j φ_j(i)` (Wasserman, §21.3). -/
noncomputable def seriesRegEstimator {n : ℕ} (φ : ℕ → Fin n → ℝ) (y : Fin n → ℝ)
    (J : ℕ) (i : Fin n) : ℝ :=
  ∑ j ∈ Finset.range J, seriesRegCoeff φ y j * φ j i

/-- **Mean, Variance, and Zero Covariance of Orthogonal Regression Coefficients**
(Wasserman, Theorem 21.8):
Under fixed discrete orthonormal design `IsDiscreteOrthonormalOn M φ` (`0 < n`) and
`Y_i = r_i + ε_i` with independent zero-mean homoscedastic errors `Var(ε_i) = σ^2`:
1. `𝔼[β̂_j] = β_j` where `β_j = n⁻¹ ∑_i φ_j(i) r_i` for all `j`
2. `Var(β̂_j) = σ^2 / n` for all `j < M`
3. `cov(β̂_j, β̂_k) = 0` for all `j, k < M` with `j ≠ k`. -/
theorem seriesReg_coeff_mean_var_cov {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n M : ℕ} (hn : 0 < n) {φ : ℕ → Fin n → ℝ}
    (hφ : IsDiscreteOrthonormalOn M φ) (r : Fin n → ℝ) (ε : Fin n → Ω → ℝ)
    (hε_mem : ∀ i, MemLp (ε i) 2 P) (hε_indep : iIndepFun ε P)
    (hε_mean : ∀ i, P[ε i] = 0) {σ : ℝ} (hε_var : ∀ i, Var[ε i; P] = σ ^ 2) :
    (∀ j, P[fun ω ↦ seriesRegCoeff φ (fun i ↦ r i + ε i ω) j] = seriesRegCoeff φ r j) ∧
      (∀ j < M, Var[fun ω ↦ seriesRegCoeff φ (fun i ↦ r i + ε i ω) j; P] = σ ^ 2 / n) ∧
      (∀ j < M, ∀ k < M, j ≠ k → cov[fun ω ↦ seriesRegCoeff φ (fun i ↦ r i + ε i ω) j,
        fun ω ↦ seriesRegCoeff φ (fun i ↦ r i + ε i ω) k; P] = 0) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hε_int (i : Fin n) : Integrable (ε i) P := (hε_mem i).integrable one_le_two
  have h_decomp (j : ℕ) (ω : Ω) :
      seriesRegCoeff φ (fun i ↦ r i + ε i ω) j =
        seriesRegCoeff φ r j + (n : ℝ)⁻¹ * ∑ i : Fin n, φ j i * ε i ω := by
    simp only [seriesRegCoeff, mul_add]
    rw [Finset.sum_add_distrib]
    ring
  have h_noise_mem (j : ℕ) : MemLp (fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, φ j i * ε i ω) 2 P := by
    have heq : (fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, φ j i * ε i ω) =
        (n : ℝ)⁻¹ • ∑ i : Fin n, fun ω ↦ φ j i * ε i ω := by
      ext ω; simp [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    rw [heq]
    exact (memLp_finsetSum' Finset.univ fun i _ ↦ (hε_mem i).const_mul _).const_smul _
  have h_noise_int (j : ℕ) :
      Integrable (fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, φ j i * ε i ω) P :=
    (h_noise_mem j).integrable one_le_two
  have h_noise_mean (j : ℕ) :
      P[fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, φ j i * ε i ω] = 0 := by
    rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ (hε_int i).const_mul _]
    simp_rw [integral_const_mul, hε_mean, mul_zero, Finset.sum_const_zero, mul_zero]
  have h_mean (j : ℕ) :
      P[fun ω ↦ seriesRegCoeff φ (fun i ↦ r i + ε i ω) j] = seriesRegCoeff φ r j := by
    simp_rw [h_decomp j]
    rw [integral_add (integrable_const _) (h_noise_int j), integral_const, smul_eq_mul,
      probReal_univ, one_mul, h_noise_mean j, add_zero]
  have h_var (j : ℕ) (hj : j < M) :
      Var[fun ω ↦ seriesRegCoeff φ (fun i ↦ r i + ε i ω) j; P] = σ ^ 2 / n := by
    have h_eq : (fun ω ↦ seriesRegCoeff φ (fun i ↦ r i + ε i ω) j) =
        fun ω ↦ seriesRegCoeff φ r j + (n : ℝ)⁻¹ * ∑ i : Fin n, φ j i * ε i ω :=
      funext (h_decomp j)
    rw [h_eq, variance_const_add (h_noise_mem j).aestronglyMeasurable]
    have hsum_fn : (fun ω ↦ ∑ i : Fin n, φ j i * ε i ω) = ∑ i : Fin n, fun ω ↦ φ j i * ε i ω := by
      ext ω; simp
    have hind : iIndepFun (fun i ω ↦ φ j i * ε i ω) P :=
      hε_indep.comp (fun i y ↦ φ j i * y) (fun _ ↦ by fun_prop)
    have hvar_sum :
        Var[∑ i : Fin n, fun ω ↦ φ j i * ε i ω; P] = ∑ i : Fin n, Var[fun ω ↦ φ j i * ε i ω; P] :=
      Ch03.variance_finset_sum_of_indep (fun _ _ _ _ hij ↦ hind.indepFun hij)
        fun i _ ↦ (hε_mem i).const_mul _
    rw [variance_const_mul, hsum_fn, hvar_sum]
    simp_rw [variance_const_mul, hε_var]
    have h_ortho : (n : ℝ)⁻¹ * ∑ i : Fin n, φ j i * φ j i = 1 := by
      simpa using hφ j hj j hj
    calc ((n : ℝ)⁻¹) ^ 2 * ∑ i : Fin n, φ j i ^ 2 * σ ^ 2
        = (n : ℝ)⁻¹ * (((n : ℝ)⁻¹ * ∑ i : Fin n, φ j i * φ j i) * σ ^ 2) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
      _ = (n : ℝ)⁻¹ * (1 * σ ^ 2) := by rw [h_ortho]
      _ = σ ^ 2 / n := by ring
  have h_cov (j : ℕ) (hj : j < M) (k : ℕ) (hk : k < M) (hjk : j ≠ k) :
      cov[fun ω ↦ seriesRegCoeff φ (fun i ↦ r i + ε i ω) j,
        fun ω ↦ seriesRegCoeff φ (fun i ↦ r i + ε i ω) k; P] = 0 := by
    have h_eq (m : ℕ) : (fun ω ↦ seriesRegCoeff φ (fun i ↦ r i + ε i ω) m) =
        fun ω ↦ seriesRegCoeff φ r m + (n : ℝ)⁻¹ * ∑ i : Fin n, φ m i * ε i ω :=
      funext (h_decomp m)
    rw [h_eq j, h_eq k, covariance_const_add_left (h_noise_int j) (seriesRegCoeff φ r j),
      covariance_const_add_right (h_noise_int k) (seriesRegCoeff φ r k)]
    rw [Ch03.covariance_eq_sub (h_noise_mem j) (h_noise_mem k), h_noise_mean j, h_noise_mean k,
      mul_zero, sub_zero]
    have h_prod (ω : Ω) :
        ((n : ℝ)⁻¹ * ∑ i : Fin n, φ j i * ε i ω) * ((n : ℝ)⁻¹ * ∑ l : Fin n, φ k l * ε l ω) =
          (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ l : Fin n, (φ j i * φ k l) * (ε i ω * ε l ω) := by
      rw [show ((n : ℝ)⁻¹ * ∑ i : Fin n, φ j i * ε i ω) *
            ((n : ℝ)⁻¹ * ∑ l : Fin n, φ k l * ε l ω) =
          (n : ℝ)⁻¹ ^ 2 * ((∑ i : Fin n, φ j i * ε i ω) *
            (∑ l : Fin n, φ k l * ε l ω)) by ring]
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      ring
    have h_int_il (i l : Fin n) :
        Integrable (fun ω ↦ (φ j i * φ k l) * (ε i ω * ε l ω)) P :=
      ((hε_mem i).integrable_mul (hε_mem l)).const_mul _
    have h_exp_il (i l : Fin n) :
        P[fun ω ↦ (φ j i * φ k l) * (ε i ω * ε l ω)] =
          if i = l then φ j i * φ k i * σ ^ 2 else 0 := by
      rw [integral_const_mul]
      split_ifs with hil
      · subst hil
        have hv := variance_eq_sub (hε_mem i)
        rw [hε_mean i, zero_pow two_ne_zero, sub_zero, hε_var i] at hv
        have hsq : (fun ω ↦ ε i ω * ε i ω) = ε i ^ 2 := by ext ω; simp [sq]
        rw [hsq, hv]
      · have he := Ch03.expectation_mul_of_indepFun (hε_indep.indepFun hil)
          ((hε_mem i).aestronglyMeasurable) ((hε_mem l).aestronglyMeasurable)
        change (φ j i * φ k l) * P[fun ω ↦ ε i ω * ε l ω] = 0
        rw [he, hε_mean i, hε_mean l, mul_zero, mul_zero]
    calc P[fun ω ↦ ((n : ℝ)⁻¹ * ∑ i : Fin n, φ j i * ε i ω) *
            ((n : ℝ)⁻¹ * ∑ l : Fin n, φ k l * ε l ω)]
        = P[fun ω ↦ (n : ℝ)⁻¹ ^ 2 *
            ∑ i : Fin n, ∑ l : Fin n, (φ j i * φ k l) * (ε i ω * ε l ω)] := by
          dsimp only
          exact integral_congr_ae (ae_of_all _ h_prod)
      _ = (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ l : Fin n,
            P[fun ω ↦ (φ j i * φ k l) * (ε i ω * ε l ω)] := by
          rw [integral_const_mul, integral_finsetSum _ fun i _ ↦
            integrable_finsetSum _ fun l _ ↦ h_int_il i l]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦
            integral_finsetSum _ fun l _ ↦ h_int_il i l
      _ = (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ l : Fin n,
            (if i = l then φ j i * φ k i * σ ^ 2 else 0) := by
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ h_exp_il i l
      _ = (n : ℝ)⁻¹ * (((n : ℝ)⁻¹ * ∑ i : Fin n, φ j i * φ k i) * σ ^ 2) := by
          have h_ite (i : Fin n) :
              ∑ l : Fin n, (if i = l then φ j i * φ k i * σ ^ 2 else 0) =
                φ j i * φ k i * σ ^ 2 := by
            rw [Finset.sum_eq_single i (fun l _ hli ↦ by simp [Ne.symm hli])
              (fun hi ↦ absurd (Finset.mem_univ i) hi)]
            simp
          simp_rw [h_ite]
          rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
      _ = (n : ℝ)⁻¹ * ((if j = k then 1 else 0) * σ ^ 2) := by rw [hφ j hj k hk]
      _ = 0 := by simp [hjk]
  exact ⟨h_mean, h_var, h_cov⟩

private lemma hasLaw_finset_sum_mul_gaussianReal {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (s : Finset ι) (c : ι → ℝ)
    (ε : ι → Ω → ℝ) (hε_indep : iIndepFun ε P) {v : ℝ≥0}
    (hε_law : ∀ i, HasLaw (ε i) (gaussianReal 0 v) P) :
    HasLaw (fun ω ↦ ∑ i ∈ s, c i * ε i ω)
      (gaussianReal 0 ((∑ i ∈ s, NNReal.mk (c i ^ 2) (sq_nonneg _)) * v)) P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      refine ⟨aemeasurable_const, ?_⟩
      simp [Measure.map_const, measure_univ, one_smul]
  | @insert a s ha ih =>
      let f : ι → Ω → ℝ := fun i ω ↦ c i * ε i ω
      let g : Ω → ℝ := fun ω ↦ ∑ i ∈ s, c i * ε i ω
      have ha_scale : HasLaw (f a) (gaussianReal 0 (NNReal.mk (c a ^ 2) (sq_nonneg _) * v)) P := by
        refine ⟨(hε_law a).aemeasurable.const_mul _, ?_⟩
        change P.map ((c a * ·) ∘ ε a) = _
        rw [← AEMeasurable.map_map_of_aemeasurable (by fun_prop) (hε_law a).aemeasurable,
          (hε_law a).map_eq, gaussianReal_map_const_mul, mul_zero]
      have hind_f : iIndepFun f P :=
        hε_indep.comp (fun i y ↦ c i * y) (fun _ ↦ by fun_prop)
      have h_aem : ∀ i, AEMeasurable (f i) P :=
        fun i ↦ (hε_law i).aemeasurable.const_mul _
      have hind_sum : IndepFun g (f a) P := by
        have hg_eq : g = ∑ i ∈ s, f i := by ext ω; simp [g, f]
        rw [hg_eq]
        exact hind_f.indepFun_finsetSum_of_notMem₀ h_aem ha
      have h_sum_law := gaussianReal_add_gaussianReal_of_indepFun hind_sum ih ha_scale
      have h_fun_eq : (fun ω ↦ ∑ i ∈ insert a s, c i * ε i ω) = g + f a := by
        ext ω
        simp only [g, f, Pi.add_apply, Finset.sum_insert ha]
        ring
      have h_var_eq :
          (∑ i ∈ insert a s, NNReal.mk (c i ^ 2) (sq_nonneg _)) * v =
            (∑ i ∈ s, NNReal.mk (c i ^ 2) (sq_nonneg _)) * v +
              NNReal.mk (c a ^ 2) (sq_nonneg _) * v := by
        rw [Finset.sum_insert ha, add_mul, add_comm]
      rw [h_fun_eq, h_var_eq]
      refine ⟨(ih.aemeasurable.add ha_scale.aemeasurable), ?_⟩
      simpa only [zero_add] using h_sum_law

/-- **Exact Gaussian Distribution of Orthogonal Series Regression Coefficients**
(Wasserman, Theorem 21.8):
If `ε : Fin n → Ω → ℝ` are independent `N(0, v)` errors and `φ` satisfies
`IsDiscreteOrthonormalOn M φ` (`0 < n`), then for any `j < M`, `β̂_j ~ N(β_j, v / n)`. -/
theorem seriesReg_coeff_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n M : ℕ} (hn : 0 < n) {φ : ℕ → Fin n → ℝ}
    (hφ : IsDiscreteOrthonormalOn M φ) (r : Fin n → ℝ) (ε : Fin n → Ω → ℝ)
    (hε_indep : iIndepFun ε P) {v : ℝ≥0} (hε_law : ∀ i, HasLaw (ε i) (gaussianReal 0 v) P)
    {j : ℕ} (hj : j < M) :
    HasLaw (fun ω ↦ seriesRegCoeff φ (fun i ↦ r i + ε i ω) j)
      (gaussianReal (seriesRegCoeff φ r j) ((n : ℝ≥0)⁻¹ * v)) P := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  let S : Ω → ℝ := fun ω ↦ ∑ i : Fin n, φ j i * ε i ω
  have hS_law :
      HasLaw S (gaussianReal 0 ((∑ i : Fin n, NNReal.mk (φ j i ^ 2) (sq_nonneg _)) * v)) P :=
    hasLaw_finset_sum_mul_gaussianReal Finset.univ (φ j) ε hε_indep hε_law
  have h_sum_sq : (∑ i : Fin n, NNReal.mk (φ j i ^ 2) (sq_nonneg _)) = (n : ℝ≥0) := by
    ext
    simp only [NNReal.coe_sum, NNReal.coe_mk, NNReal.coe_natCast]
    have hjj : (n : ℝ)⁻¹ * ∑ i : Fin n, φ j i * φ j i = 1 := by
      simpa using hφ j hj j hj
    have h1 : (n : ℝ)⁻¹ * ∑ i : Fin n, φ j i ^ 2 = 1 := by
      simpa only [sq] using hjj
    calc ∑ i : Fin n, φ j i ^ 2 = (n : ℝ) * ((n : ℝ)⁻¹ * ∑ i : Fin n, φ j i ^ 2) := by
          field_simp [hn_ne]
      _ = (n : ℝ) := by rw [h1, mul_one]
  rw [h_sum_sq] at hS_law
  have h_aff :
      (fun ω ↦ seriesRegCoeff φ (fun i ↦ r i + ε i ω) j) =
        fun ω ↦ seriesRegCoeff φ r j + (n : ℝ)⁻¹ * S ω := by
    ext ω
    simp only [seriesRegCoeff, S, mul_add]
    rw [Finset.sum_add_distrib]
    ring
  rw [h_aff]
  refine ⟨(hS_law.aemeasurable.const_mul _).const_add _, ?_⟩
  change P.map ((fun z ↦ seriesRegCoeff φ r j + (n : ℝ)⁻¹ * z) ∘ S) = _
  rw [← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hS_law.aemeasurable,
    hS_law.map_eq, TauCeti.Probability.gaussianReal_map_const_add_const_mul, mul_zero, add_zero]
  congr 1
  ext
  push_cast
  field_simp [hn_ne]

/-- **Random-Design Asymptotic Normality for Orthogonal Series Regression Coefficients**
(Wasserman, Theorem 21.8):
For i.i.d. observations `(X_i, Y_i)` where `Var(φ_j(X_0) Y_0) = σ_j^2 > 0`, the normalized
regression coefficient `(√n / σ_j) (β̂_j - 𝔼[φ_j(X_0) Y_0])` converges in distribution to
`N(0, 1)`. -/
theorem seriesReg_coeff_clt {Ω α_sp : Type*} [MeasurableSpace Ω] [MeasurableSpace α_sp]
    {P : Measure Ω} [IsProbabilityMeasure P] (φ_j : α_sp → ℝ) (X : ℕ → Ω → α_sp)
    (Y : ℕ → Ω → ℝ) (hXY_indep : iIndepFun (fun k ω ↦ (X k ω, Y k ω)) P)
    (_hX_meas : ∀ k, Measurable (X k)) (_hY_meas : ∀ k, Measurable (Y k))
    (hφ_meas : Measurable φ_j)
    (hident : ∀ k, IdentDistrib (fun ω ↦ (X k ω, Y k ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    (hL2 : MemLp (fun ω ↦ φ_j (X 0 ω) * Y 0 ω) 2 P)
    (hvar_pos : 0 < Var[fun ω ↦ φ_j (X 0 ω) * Y 0 ω; P]) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦
        √(n : ℝ) * (((∑ k ∈ Finset.range n, φ_j (X k ω) * Y k ω) / (n : ℝ)) -
          P[fun ω ↦ φ_j (X 0 ω) * Y 0 ω]) /
          √Var[fun ω ↦ φ_j (X 0 ω) * Y 0 ω; P])
      Filter.atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 1) := by
  let Z : ℕ → Ω → ℝ := fun k ω ↦ φ_j (X k ω) * Y k ω
  have hg_meas : Measurable fun p : α_sp × ℝ ↦ φ_j p.1 * p.2 :=
    (hφ_meas.comp measurable_fst).mul measurable_snd
  have hZ_indep : iIndepFun Z P :=
    hXY_indep.comp (fun _ p ↦ φ_j p.1 * p.2) (fun _ ↦ hg_meas)
  have hZ_ident (k : ℕ) : IdentDistrib (Z k) (Z 0) P P :=
    (hident k).comp hg_meas
  exact Ch05.central_limit_theorem_standardized (Z := (id : ℝ → ℝ)) (μ' := gaussianReal 0 1)
    hL2 hvar_pos.ne' hZ_indep hZ_ident ⟨aemeasurable_id, Measure.map_id⟩

/-- **Fixed-Design Lindeberg–Feller CLT for Orthogonal Series Regression Coefficients**
(Wasserman, Theorem 21.8):
For a sequence of fixed designs `φ n` with `((n + 1)⁻¹ ∑ i, φ n j i ^ 2) → 1` and independent
zero-mean `L²` errors `ε n i` with variance `σ² > 0` satisfying the triangular-array Lindeberg
condition, `√(n + 1) * (β̂_{n,j} - β_{n,j}) / σ →ᵈ N(0, 1)`. -/
theorem seriesReg_coeff_fixedDesign_clt_of_lindeberg {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (φ : ∀ n, ℕ → Fin (n + 1) → ℝ) (r : ∀ n, Fin (n + 1) → ℝ)
    (ε : ∀ n, Fin (n + 1) → Ω n → ℝ) (j : ℕ) {σ : ℝ} (hσ : 0 < σ)
    (hε_indep : ∀ n, iIndepFun (ε n) (P n))
    (hε_mem : ∀ n (i : Fin (n + 1)), MemLp (ε n i) 2 (P n))
    (hε_mean : ∀ n (i : Fin (n + 1)), (P n)[ε n i] = 0)
    (hε_var : ∀ n (i : Fin (n + 1)), Var[ε n i; P n] = σ ^ 2)
    (hφ_norm : Tendsto (fun n : ℕ ↦
      ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), φ n j i ^ 2) atTop (𝓝 1))
    (hlind : ∀ δ > 0, Tendsto (fun n : ℕ ↦ ∑ i : Fin (n + 1),
      (P n)[{ω | δ ≤ |(φ n j i / (√((n + 1 : ℕ) : ℝ) * σ)) * ε n i ω|}.indicator
        (fun ω ↦ ((φ n j i / (√((n + 1 : ℕ) : ℝ) * σ)) * ε n i ω) ^ 2)])
      atTop (𝓝 0)) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √((n + 1 : ℕ) : ℝ) *
        (seriesRegCoeff (φ n) (fun i ↦ r n i + ε n i ω) j -
          seriesRegCoeff (φ n) (r n) j) / σ)
      atTop (id : ℝ → ℝ) P (gaussianReal 0 1) := by
  let Z : (n : ℕ) → Fin (n + 1) → Ω n → ℝ := fun n i ω ↦
    (φ n j i / (√((n + 1 : ℕ) : ℝ) * σ)) * ε n i ω
  have hsum_eq :
      (fun (n : ℕ) ω ↦ √((n + 1 : ℕ) : ℝ) *
        (seriesRegCoeff (φ n) (fun i ↦ r n i + ε n i ω) j -
          seriesRegCoeff (φ n) (r n) j) / σ) =
        fun n ω ↦ ∑ i : Fin (n + 1), Z n i ω := by
    ext n ω
    have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    have hsqrt_pos : 0 < √((n + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hn_pos
    simp only [seriesRegCoeff, Z, mul_add, Finset.sum_add_distrib, add_sub_cancel_left]
    have h1 :
        √((n + 1 : ℕ) : ℝ) *
            (((n + 1 : ℕ) : ℝ)⁻¹ * ∑ x : Fin (n + 1), φ n j x * ε n x ω) / σ =
          (√((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) * σ)) *
            ∑ x : Fin (n + 1), φ n j x * ε n x ω := by
      field_simp [hn_pos.ne', hσ.ne']
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcoeff :
        √((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) * σ) =
          1 / (√((n + 1 : ℕ) : ℝ) * σ) := by
      rw [div_eq_div_iff (mul_ne_zero hn_pos.ne' hσ.ne') (mul_ne_zero hsqrt_pos.ne' hσ.ne')]
      have hsq : √((n + 1 : ℕ) : ℝ) * √((n + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) :=
        Real.mul_self_sqrt hn_pos.le
      calc √((n + 1 : ℕ) : ℝ) * (√((n + 1 : ℕ) : ℝ) * σ)
          = (√((n + 1 : ℕ) : ℝ) * √((n + 1 : ℕ) : ℝ)) * σ := by ring
        _ = 1 * (((n + 1 : ℕ) : ℝ) * σ) := by rw [hsq, one_mul]
    rw [hcoeff]
    ring
  rw [hsum_eq]
  have hY : HasLaw (id : ℝ → ℝ) (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hZ_indep (n : ℕ) : iIndepFun (Z n) (P n) :=
    (hε_indep n).comp (fun i y ↦ (φ n j i / (√((n + 1 : ℕ) : ℝ) * σ)) * y)
      (fun _ ↦ by fun_prop)
  have hZ_L2 (n : ℕ) (i : Fin (n + 1)) : MemLp (Z n i) 2 (P n) :=
    (hε_mem n i).const_mul _
  have hZ_mean (n : ℕ) (i : Fin (n + 1)) : (P n)[Z n i] = 0 := by
    simp only [Z]
    rw [integral_const_mul, hε_mean n i, mul_zero]
  have hZ_var :
      Tendsto (fun n : ℕ ↦ ∑ i : Fin (n + 1), Var[Z n i; P n]) atTop (𝓝 ((1 : ℝ≥0) : ℝ)) := by
    have heq (n : ℕ) :
        (∑ i : Fin (n + 1), Var[Z n i; P n]) =
          ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), φ n j i ^ 2 := by
      have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
      have hterm (i : Fin (n + 1)) :
          Var[Z n i; P n] = ((n + 1 : ℕ) : ℝ)⁻¹ * φ n j i ^ 2 := by
        simp only [Z]
        rw [variance_const_mul, hε_var n i, div_pow, mul_pow,
          Real.sq_sqrt hn_pos.le]
        field_simp [hn_pos.ne', hσ.ne']
      simp_rw [hterm, ← Finset.mul_sum]
    simpa only [NNReal.coe_one] using hφ_norm.congr fun n ↦ (heq n).symm
  exact hY.tendstoInDistribution_sum_of_lindeberg hZ_indep hZ_L2 hZ_mean hZ_var hlind

/-- **Fixed-Design Asymptotic Normality for Orthogonal Series Regression Coefficients**
(Wasserman, Theorem 21.8):
For uniformly bounded basis evaluations `|φ n j i| ≤ B` with asymptotic unit discrete norm
`((n + 1)⁻¹ ∑ i, φ n j i ^ 2) → 1` and independent identically distributed zero-mean `L²` errors
`ε n i ~ ε₀` (`Var(ε₀) = σ² > 0`), `√(n + 1) * (β̂_{n,j} - β_{n,j}) / σ →ᵈ N(0, 1)`. -/
theorem seriesReg_coeff_fixedDesign_clt {Ω : ℕ → Type*} {Ω₀ : Type*}
    [∀ n, MeasurableSpace (Ω n)] [MeasurableSpace Ω₀]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    (φ : ∀ n, ℕ → Fin (n + 1) → ℝ) (r : ∀ n, Fin (n + 1) → ℝ)
    (ε : ∀ n, Fin (n + 1) → Ω n → ℝ) (ε₀ : Ω₀ → ℝ) (j : ℕ) {σ : ℝ} (hσ : 0 < σ)
    (hε_indep : ∀ n, iIndepFun (ε n) (P n))
    (hε_ident : ∀ n (i : Fin (n + 1)), IdentDistrib (ε n i) ε₀ (P n) P₀)
    (hε₀_L2 : MemLp ε₀ 2 P₀) (hε₀_mean : P₀[ε₀] = 0) (hε₀_var : Var[ε₀; P₀] = σ ^ 2)
    (hφ_bdd : ∃ B : ℝ, ∀ n (i : Fin (n + 1)), |φ n j i| ≤ B)
    (hφ_norm : Tendsto (fun n : ℕ ↦
      ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), φ n j i ^ 2) atTop (𝓝 1)) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √((n + 1 : ℕ) : ℝ) *
        (seriesRegCoeff (φ n) (fun i ↦ r n i + ε n i ω) j -
          seriesRegCoeff (φ n) (r n) j) / σ)
      atTop (id : ℝ → ℝ) P (gaussianReal 0 1) := by
  have hε_mem (n : ℕ) (i : Fin (n + 1)) : MemLp (ε n i) 2 (P n) :=
    (hε_ident n i).memLp_iff.mpr hε₀_L2
  have hε_mean (n : ℕ) (i : Fin (n + 1)) : (P n)[ε n i] = 0 :=
    (hε_ident n i).integral_eq.trans hε₀_mean
  have hε_var (n : ℕ) (i : Fin (n + 1)) : Var[ε n i; P n] = σ ^ 2 :=
    (hε_ident n i).variance_eq.trans hε₀_var
  refine seriesReg_coeff_fixedDesign_clt_of_lindeberg P φ r ε j hσ hε_indep hε_mem hε_mean
    hε_var hφ_norm fun δ hδ ↦ ?_
  rcases hφ_bdd with ⟨B₀, hB₀⟩
  let B : ℝ := max B₀ 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hφ_le (n : ℕ) (i : Fin (n + 1)) : |φ n j i| ≤ B :=
    (hB₀ n i).trans (le_max_left _ _)
  let thresh : ℕ → ℝ := fun n ↦ δ * √((n + 1 : ℕ) : ℝ) * σ / B
  let g : ℕ → ℝ → ℝ := fun n x ↦ if thresh n ≤ |x| then x ^ 2 else 0
  have hg_meas (n : ℕ) : Measurable (g n) :=
    Measurable.ite (measurableSet_le measurable_const continuous_abs.measurable)
      (measurable_id.pow_const 2) measurable_const
  have hterm_le (n : ℕ) (i : Fin (n + 1)) :
      (P n)[{ω | δ ≤ |(φ n j i / (√((n + 1 : ℕ) : ℝ) * σ)) * ε n i ω|}.indicator
          (fun ω ↦ ((φ n j i / (√((n + 1 : ℕ) : ℝ) * σ)) * ε n i ω) ^ 2)] ≤
        (φ n j i ^ 2 / (((n + 1 : ℕ) : ℝ) * σ ^ 2)) * P₀[fun ω ↦ g n (ε₀ ω)] := by
    have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    have hsqrt_pos : 0 < √((n + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hc_pos : 0 < √((n + 1 : ℕ) : ℝ) * σ := mul_pos hsqrt_pos hσ
    have hpt (ω : Ω n) :
        ({ω | δ ≤ |(φ n j i / (√((n + 1 : ℕ) : ℝ) * σ)) * ε n i ω|}.indicator
            (fun ω ↦ ((φ n j i / (√((n + 1 : ℕ) : ℝ) * σ)) * ε n i ω) ^ 2)) ω ≤
          (φ n j i ^ 2 / (((n + 1 : ℕ) : ℝ) * σ ^ 2)) * g n (ε n i ω) := by
      have hsq_eq :
          ((φ n j i / (√((n + 1 : ℕ) : ℝ) * σ)) * ε n i ω) ^ 2 =
            (φ n j i ^ 2 / (((n + 1 : ℕ) : ℝ) * σ ^ 2)) * ε n i ω ^ 2 := by
        rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hn_pos.le]
      by_cases hmem : δ ≤ |(φ n j i / (√((n + 1 : ℕ) : ℝ) * σ)) * ε n i ω|
      · have hε_ge : thresh n ≤ |ε n i ω| := by
          have habs :
              |(φ n j i / (√((n + 1 : ℕ) : ℝ) * σ)) * ε n i ω| ≤
                (B / (√((n + 1 : ℕ) : ℝ) * σ)) * |ε n i ω| := by
            rw [abs_mul, abs_div, abs_of_pos hc_pos]
            exact mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right (hφ_le n i) hc_pos.le) (abs_nonneg _)
          have h1 : δ ≤ (B / (√((n + 1 : ℕ) : ℝ) * σ)) * |ε n i ω| := hmem.trans habs
          dsimp only [thresh]
          rw [div_le_iff₀ hB_pos]
          have h2 : δ * (√((n + 1 : ℕ) : ℝ) * σ) ≤ B * |ε n i ω| := by
            have := mul_le_mul_of_nonneg_left h1 hc_pos.le
            field_simp [hc_pos.ne'] at this
            linarith
          linarith
        rw [Set.indicator_of_mem hmem, hsq_eq]
        simp only [g, hε_ge, ↓reduceIte, le_rfl]
      · rw [Set.indicator_of_notMem hmem]
        refine mul_nonneg (div_nonneg (sq_nonneg _) (by positivity)) ?_
        dsimp only [g]
        split_ifs <;> positivity
    have hint_lhs :
        Integrable ({ω | δ ≤ |(φ n j i / (√((n + 1 : ℕ) : ℝ) * σ)) * ε n i ω|}.indicator
          (fun ω ↦ ((φ n j i / (√((n + 1 : ℕ) : ℝ) * σ)) * ε n i ω) ^ 2)) (P n) := by
      let Zni : Ω n → ℝ := fun ω ↦ (φ n j i / (√((n + 1 : ℕ) : ℝ) * σ)) * ε n i ω
      have hZni_mem : MemLp Zni 2 (P n) := (hε_mem n i).const_mul _
      have hZni_sq : Integrable (fun ω ↦ Zni ω ^ 2) (P n) := hZni_mem.integrable_sq
      have hnull : NullMeasurableSet {ω | δ ≤ |Zni ω|} (P n) :=
        (continuous_abs.measurable.comp_aemeasurable
          hZni_mem.aestronglyMeasurable.aemeasurable).nullMeasurable measurableSet_Ici
      change Integrable ({ω | δ ≤ |Zni ω|}.indicator (fun ω ↦ Zni ω ^ 2)) (P n)
      refine hZni_sq.mono' (hZni_sq.aestronglyMeasurable.indicator₀ hnull) (ae_of_all _ fun ω ↦ ?_)
      by_cases hmem : δ ≤ |Zni ω|
      · rw [Set.indicator_of_mem hmem, Real.norm_of_nonneg (sq_nonneg _)]
      · rw [Set.indicator_of_notMem hmem, norm_zero]
        exact sq_nonneg _
    have hint_rhs :
        Integrable (fun ω ↦ (φ n j i ^ 2 / (((n + 1 : ℕ) : ℝ) * σ ^ 2)) * g n (ε n i ω))
          (P n) := by
      have hg_bound : Integrable (fun ω ↦ g n (ε n i ω)) (P n) := by
        have hg_ae : AEStronglyMeasurable (fun ω ↦ g n (ε n i ω)) (P n) :=
          (hg_meas n).comp_aemeasurable
            (hε_mem n i).aestronglyMeasurable.aemeasurable |>.aestronglyMeasurable
        refine (hε_mem n i).integrable_sq.mono' hg_ae (ae_of_all _ fun ω ↦ ?_)
        dsimp only [g]
        split_ifs
        · rw [Real.norm_of_nonneg (sq_nonneg _)]
        · simp [sq_nonneg]
      exact hg_bound.const_mul _
    have hmono := integral_mono hint_lhs hint_rhs hpt
    have heq_id : (P n)[fun ω ↦ g n (ε n i ω)] = P₀[fun ω ↦ g n (ε₀ ω)] :=
      ((hε_ident n i).comp (hg_meas n)).integral_eq
    refine hmono.trans_eq ?_
    rw [integral_const_mul, heq_id]
  have hsum_le (n : ℕ) :
      (∑ i : Fin (n + 1),
        (P n)[{ω | δ ≤ |(φ n j i / (√((n + 1 : ℕ) : ℝ) * σ)) * ε n i ω|}.indicator
          (fun ω ↦ ((φ n j i / (√((n + 1 : ℕ) : ℝ) * σ)) * ε n i ω) ^ 2)]) ≤
        ((((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), φ n j i ^ 2) / σ ^ 2) *
          P₀[fun ω ↦ g n (ε₀ ω)] := by
    have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm_le n i
    refine h1.trans_eq ?_
    rw [← Finset.sum_mul]
    congr 1
    rw [← Finset.sum_div, div_mul_eq_div_div, div_eq_inv_mul _ ((n + 1 : ℕ) : ℝ)]
  have hg_lim : Tendsto (fun n : ℕ ↦ P₀[fun ω ↦ g n (ε₀ ω)]) atTop (𝓝 0) := by
    have hthresh_top : Tendsto thresh atTop atTop := by
      have h1 : Tendsto (fun n : ℕ ↦ √((n + 1 : ℕ) : ℝ)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      have h2 := h1.const_mul_atTop hδ
      have h3 := h2.atTop_mul_const hσ
      have h4 := h3.atTop_div_const hB_pos
      exact h4
    have h_zero_int : (0 : ℝ) = P₀[fun _ ↦ (0 : ℝ)] := by simp
    rw [h_zero_int]
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ ε₀ ω ^ 2) ?_ hε₀_L2.integrable_sq
      ?_ ?_
    · intro n
      exact ((hg_meas n).comp_aemeasurable
        hε₀_L2.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
    · intro n
      refine ae_of_all _ fun ω ↦ ?_
      dsimp only [g]
      split_ifs
      · rw [Real.norm_of_nonneg (sq_nonneg _)]
      · simp [sq_nonneg]
    · refine ae_of_all _ fun ω ↦ ?_
      rw [tendsto_atTop']
      intro U hU
      have hmem : (0 : ℝ) ∈ U := mem_of_mem_nhds hU
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hthresh_top.eventually_gt_atTop |ε₀ ω|)
      refine ⟨N, fun n hn ↦ ?_⟩
      have hlt : |ε₀ ω| < thresh n := hN n hn
      have hnot : ¬(thresh n ≤ |ε₀ ω|) := not_le.mpr hlt
      simpa [g, hnot] using hmem
  have hrhs_lim :
      Tendsto (fun n : ℕ ↦
        ((((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), φ n j i ^ 2) / σ ^ 2) *
          P₀[fun ω ↦ g n (ε₀ ω)]) atTop (𝓝 0) := by
    have h1 :
        Tendsto (fun n : ℕ ↦
          (((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), φ n j i ^ 2) / σ ^ 2)
          atTop (𝓝 (1 / σ ^ 2)) := hφ_norm.div_const (σ ^ 2)
    simpa only [mul_zero] using h1.mul hg_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs_lim
    (Filter.Eventually.of_forall fun n ↦ Finset.sum_nonneg fun i _ ↦ ?_)
    (Filter.Eventually.of_forall hsum_le)
  exact integral_nonneg fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _

/-- **Fixed-Design CLT under Exact Discrete Orthonormality** (Wasserman, Theorem 21.8):
Specializes `seriesReg_coeff_fixedDesign_clt` to `∀ n, IsDiscreteOrthonormalOn M (φ n)` and
`j < M`, where the discrete normalization condition `((n + 1)⁻¹ ∑ i, φ n j i ^ 2) = 1` holds
identically for all `n`. -/
theorem seriesReg_coeff_fixedDesign_clt_of_orthonormal {Ω : ℕ → Type*} {Ω₀ : Type*}
    [∀ n, MeasurableSpace (Ω n)] [MeasurableSpace Ω₀]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    (φ : ∀ n, ℕ → Fin (n + 1) → ℝ) {M : ℕ}
    (hφ_ortho : ∀ n, IsDiscreteOrthonormalOn M (φ n))
    (r : ∀ n, Fin (n + 1) → ℝ) (ε : ∀ n, Fin (n + 1) → Ω n → ℝ) (ε₀ : Ω₀ → ℝ)
    {j : ℕ} (hj : j < M) {σ : ℝ} (hσ : 0 < σ)
    (hε_indep : ∀ n, iIndepFun (ε n) (P n))
    (hε_ident : ∀ n (i : Fin (n + 1)), IdentDistrib (ε n i) ε₀ (P n) P₀)
    (hε₀_L2 : MemLp ε₀ 2 P₀) (hε₀_mean : P₀[ε₀] = 0) (hε₀_var : Var[ε₀; P₀] = σ ^ 2)
    (hφ_bdd : ∃ B : ℝ, ∀ n (i : Fin (n + 1)), |φ n j i| ≤ B) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √((n + 1 : ℕ) : ℝ) *
        (seriesRegCoeff (φ n) (fun i ↦ r n i + ε n i ω) j -
          seriesRegCoeff (φ n) (r n) j) / σ)
      atTop (id : ℝ → ℝ) P (gaussianReal 0 1) := by
  refine seriesReg_coeff_fixedDesign_clt P φ r ε ε₀ j hσ hε_indep hε_ident hε₀_L2 hε₀_mean
    hε₀_var hφ_bdd ?_
  have h1 (n : ℕ) : ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), φ n j i ^ 2 = 1 := by
    have hjj := hφ_ortho n j hj j hj
    simpa only [sq, ↓reduceIte] using hjj
  simpa only [h1] using tendsto_const_nhds

/-- **Exact `L²` Risk Formula for Orthogonal Series Regression** (Wasserman, Theorem 21.9):
Under `IsDiscreteOrthonormalOn N φ` (`0 < n`), true regression function `r = ∑_{j < N} β_j φ_j`,
`J ≤ N`, and independent zero-mean homoscedastic errors `Var(ε_i) = σ^2`:
`𝔼[n⁻¹ ∑_{i < n} (r̂_J(i) - r(i))^2] = J * σ^2 / n + ∑_{j ∈ [J, N)} β_j^2`. -/
theorem seriesReg_risk_formula {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {φ : ℕ → Fin n → ℝ}
    {J N : ℕ} (hφ : IsDiscreteOrthonormalOn N φ) (β : ℕ → ℝ) (hJN : J ≤ N)
    (ε : Fin n → Ω → ℝ) (hε_mem : ∀ i, MemLp (ε i) 2 P) (hε_indep : iIndepFun ε P)
    (hε_mean : ∀ i, P[ε i] = 0) {σ : ℝ} (hε_var : ∀ i, Var[ε i; P] = σ ^ 2) :
    let r : Fin n → ℝ := fun i ↦ ∑ j ∈ Finset.range N, β j * φ j i
    P[fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
        (seriesRegEstimator φ (fun k ↦ r k + ε k ω) J i - r i) ^ 2] =
      (J : ℝ) * σ ^ 2 / n + ∑ j ∈ Finset.Ico J N, β j ^ 2 := by
  intro r
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hr_coeff (j : ℕ) (hj : j ∈ Finset.range N) : seriesRegCoeff φ r j = β j := by
    simp only [seriesRegCoeff, r]
    have h_swap :
        ∑ i : Fin n, φ j i * ∑ k ∈ Finset.range N, β k * φ k i =
          ∑ k ∈ Finset.range N, β k * ∑ i : Fin n, φ j i * φ k i := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [h_swap, Finset.mul_sum]
    have h_delta :
        ∑ k ∈ Finset.range N, (n : ℝ)⁻¹ * (β k * ∑ i : Fin n, φ j i * φ k i) =
          ∑ k ∈ Finset.range N, (if j = k then β j else 0) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [show (n : ℝ)⁻¹ * (β k * ∑ i : Fin n, φ j i * φ k i) =
        β k * ((n : ℝ)⁻¹ * ∑ i : Fin n, φ j i * φ k i) by ring,
        hφ j (Finset.mem_range.mp hj) k (Finset.mem_range.mp hk)]
      split_ifs with hjk
      · subst hjk; simp
      · simp
    rw [h_delta]
    simp [hj]
  have h_l2 (ω : Ω) :
      (n : ℝ)⁻¹ * ∑ i : Fin n, (seriesRegEstimator φ (fun k ↦ r k + ε k ω) J i - r i) ^ 2 =
        (∑ j ∈ Finset.range J, (seriesRegCoeff φ (fun k ↦ r k + ε k ω) j - β j) ^ 2) +
          ∑ j ∈ Finset.Ico J N, β j ^ 2 := by
    let δ : ℕ → ℝ := fun j ↦
      if j < J then seriesRegCoeff φ (fun k ↦ r k + ε k ω) j - β j else -β j
    have h_diff (i : Fin n) :
        seriesRegEstimator φ (fun k ↦ r k + ε k ω) J i - r i =
          ∑ j ∈ Finset.range N, δ j * φ j i := by
      have h_split :
          ∑ j ∈ Finset.range N, β j * φ j i =
            (∑ j ∈ Finset.range J, β j * φ j i) + ∑ j ∈ Finset.Ico J N, β j * φ j i := by
        rw [← Finset.sum_range_add_sum_Ico _ hJN]
      have h_split2 :
          ∑ j ∈ Finset.range N, δ j * φ j i =
            (∑ j ∈ Finset.range J, (seriesRegCoeff φ (fun k ↦ r k + ε k ω) j - β j) * φ j i) +
              ∑ j ∈ Finset.Ico J N, (-β j) * φ j i := by
        rw [← Finset.sum_range_add_sum_Ico _ hJN]
        congr 1
        · refine Finset.sum_congr rfl fun j hj ↦ ?_
          simp [δ, Finset.mem_range.mp hj]
        · refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hj_not : ¬ (j < J) := not_lt.mpr (Finset.mem_Ico.mp hj).1
          simp [δ, hj_not]
      simp only [seriesRegEstimator, r]
      rw [h_split, h_split2]
      have h1 :
          (∑ j ∈ Finset.range J, seriesRegCoeff φ (fun k ↦ r k + ε k ω) j * φ j i) -
              ∑ j ∈ Finset.range J, β j * φ j i =
            ∑ j ∈ Finset.range J, (seriesRegCoeff φ (fun k ↦ r k + ε k ω) j - β j) * φ j i := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
      have h2 : -(∑ j ∈ Finset.Ico J N, β j * φ j i) = ∑ j ∈ Finset.Ico J N, (-β j) * φ j i := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
      linarith
    have h_orth_norm :
        (n : ℝ)⁻¹ * ∑ i : Fin n, (∑ j ∈ Finset.range N, δ j * φ j i) ^ 2 =
          ∑ j ∈ Finset.range N, δ j ^ 2 := by
      have h_sq (i : Fin n) :
          (∑ j ∈ Finset.range N, δ j * φ j i) ^ 2 =
            ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, (δ j * δ k) * (φ j i * φ k i) := by
        simp only [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        ring
      simp_rw [h_sq]
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_comm (s := Finset.univ)]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mul_sum]
      have h_inner :
          ∑ k ∈ Finset.range N, (n : ℝ)⁻¹ * ∑ i : Fin n, (δ j * δ k) * (φ j i * φ k i) =
            ∑ k ∈ Finset.range N, (if j = k then δ j ^ 2 else 0) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [← Finset.mul_sum, show (n : ℝ)⁻¹ * ((δ j * δ k) * ∑ i : Fin n, φ j i * φ k i) =
          (δ j * δ k) * ((n : ℝ)⁻¹ * ∑ i : Fin n, φ j i * φ k i) by ring,
          hφ j (Finset.mem_range.mp hj) k (Finset.mem_range.mp hk)]
        split_ifs with hjk
        · subst hjk; ring
        · simp
      rw [h_inner]
      simp [hj]
    simp_rw [h_diff]
    rw [h_orth_norm, ← Finset.sum_range_add_sum_Ico _ hJN]
    congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp [δ, Finset.mem_range.mp hj]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_not : ¬ (j < J) := not_lt.mpr (Finset.mem_Ico.mp hj).1
      simp [δ, hj_not]
  have hmv := seriesReg_coeff_mean_var_cov hn hφ r ε hε_mem hε_indep hε_mean hε_var
  have h_mem_j (j : ℕ) : MemLp (fun ω ↦ seriesRegCoeff φ (fun k ↦ r k + ε k ω) j - β j) 2 P := by
    have h_eq : (fun ω ↦ seriesRegCoeff φ (fun k ↦ r k + ε k ω) j - β j) =
        fun ω ↦ (seriesRegCoeff φ r j - β j) + (n : ℝ)⁻¹ * ∑ k : Fin n, φ j k * ε k ω := by
      ext ω
      simp only [seriesRegCoeff, mul_add]
      rw [Finset.sum_add_distrib]
      ring
    rw [h_eq]
    refine (memLp_const _).add ?_
    have heq2 : (fun ω ↦ (n : ℝ)⁻¹ * ∑ k : Fin n, φ j k * ε k ω) =
        (n : ℝ)⁻¹ • ∑ k : Fin n, fun ω ↦ φ j k * ε k ω := by
      ext ω; simp [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    rw [heq2]
    exact (memLp_finsetSum' Finset.univ fun k _ ↦ (hε_mem k).const_mul _).const_smul _
  have h_mse_j (j : ℕ) (hj : j ∈ Finset.range J) :
      P[fun ω ↦ (seriesRegCoeff φ (fun k ↦ r k + ε k ω) j - β j) ^ 2] = σ ^ 2 / n := by
    have hj_lt : j < N := lt_of_lt_of_le (Finset.mem_range.mp hj) hJN
    have hc_mem : MemLp (fun ω ↦ seriesRegCoeff φ (fun k ↦ r k + ε k ω) j) 2 P := by
      have hc_eq : (fun ω ↦ seriesRegCoeff φ (fun k ↦ r k + ε k ω) j) =
          (fun ω ↦ seriesRegCoeff φ (fun k ↦ r k + ε k ω) j - β j) + fun _ ↦ β j := by
        ext ω; simp
      rw [hc_eq]
      exact (h_mem_j j).add (memLp_const _)
    have hmse := Ch06.mse_eq_bias_sq_add_variance hc_mem (β j)
    unfold Ch06.mse Ch06.bias at hmse
    rw [hmv.1 j, hmv.2.1 j hj_lt,
      hr_coeff j (Finset.mem_range.mpr hj_lt),
      sub_self, zero_pow two_ne_zero, zero_add] at hmse
    exact hmse
  have h_sum_int :
      Integrable (fun ω ↦ ∑ j ∈ Finset.range J,
        (seriesRegCoeff φ (fun k ↦ r k + ε k ω) j - β j) ^ 2) P :=
    integrable_finsetSum _ fun j _ ↦ (h_mem_j j).integrable_sq
  calc P[fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
        (seriesRegEstimator φ (fun k ↦ r k + ε k ω) J i - r i) ^ 2]
      = ∫ ω, ((∑ j ∈ Finset.range J,
          (seriesRegCoeff φ (fun k ↦ r k + ε k ω) j - β j) ^ 2) +
          ∑ j ∈ Finset.Ico J N, β j ^ 2) ∂P := by
        dsimp only
        exact integral_congr_ae (ae_of_all _ h_l2)
    _ = (∫ ω, ∑ j ∈ Finset.range J,
          (seriesRegCoeff φ (fun k ↦ r k + ε k ω) j - β j) ^ 2 ∂P) +
          ∑ j ∈ Finset.Ico J N, β j ^ 2 := by
        rw [integral_add h_sum_int (integrable_const _), integral_const, smul_eq_mul,
          probReal_univ, one_mul]
    _ = (∑ j ∈ Finset.range J, σ ^ 2 / n) + ∑ j ∈ Finset.Ico J N, β j ^ 2 := by
        rw [integral_finsetSum _ fun j _ ↦ (h_mem_j j).integrable_sq]
        refine congrArg (· + _) (Finset.sum_congr rfl h_mse_j)
    _ = (J : ℝ) * σ ^ 2 / n + ∑ j ∈ Finset.Ico J N, β j ^ 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

/-- **General `L²` Risk Formula for Orthogonal Series Regression** (Wasserman, Theorem 21.9):
For ANY regression vector `r : Fin n → ℝ` (not necessarily in `span(φ_{<N})`), any discrete
orthonormal system `IsDiscreteOrthonormalOn J φ` (`0 < n`), and independent zero-mean
homoscedastic errors `Var(ε_i) = σ²`,
`𝔼[n⁻¹ ∑_{i < n} (r̂_J(i) - r(i))²] = J σ² / n + (n⁻¹ ∑_i r_i² - ∑_{j < J} β_j²)`,
where `β_j = seriesRegCoeff φ r j` is the discrete orthogonal projection coefficient of `r`. -/
theorem seriesReg_risk_formula_general {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {φ : ℕ → Fin n → ℝ}
    {J : ℕ} (hφ : IsDiscreteOrthonormalOn J φ) (r : Fin n → ℝ) (ε : Fin n → Ω → ℝ)
    (hε_mem : ∀ i, MemLp (ε i) 2 P) (hε_indep : iIndepFun ε P)
    (hε_mean : ∀ i, P[ε i] = 0) {σ : ℝ} (hε_var : ∀ i, Var[ε i; P] = σ ^ 2) :
    P[fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
        (seriesRegEstimator φ (fun k ↦ r k + ε k ω) J i - r i) ^ 2] =
      (J : ℝ) * σ ^ 2 / n +
        ((n : ℝ)⁻¹ * ∑ i : Fin n, r i ^ 2 -
          ∑ j ∈ Finset.range J, seriesRegCoeff φ r j ^ 2) := by
  let tail : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, r i ^ 2 -
    ∑ j ∈ Finset.range J, seriesRegCoeff φ r j ^ 2
  have h_l2 (ω : Ω) :
      (n : ℝ)⁻¹ * ∑ i : Fin n,
          (seriesRegEstimator φ (fun k ↦ r k + ε k ω) J i - r i) ^ 2 =
        (∑ j ∈ Finset.range J,
          (seriesRegCoeff φ (fun k ↦ r k + ε k ω) j - seriesRegCoeff φ r j) ^ 2) + tail := by
    let a : ℕ → ℝ := seriesRegCoeff φ (fun k ↦ r k + ε k ω)
    let S : Fin n → ℝ := fun i ↦ ∑ j ∈ Finset.range J, a j * φ j i
    have hS2 : (n : ℝ)⁻¹ * ∑ i : Fin n, S i ^ 2 = ∑ j ∈ Finset.range J, a j ^ 2 := by
      have h_sq (i : Fin n) :
          S i ^ 2 = ∑ j ∈ Finset.range J, ∑ k ∈ Finset.range J, (a j * a k) * (φ j i * φ k i) := by
        simp only [S, sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        ring
      simp_rw [h_sq]
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_comm (s := Finset.univ)]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mul_sum]
      have h_inner :
          ∑ k ∈ Finset.range J, (n : ℝ)⁻¹ * ∑ i : Fin n, (a j * a k) * (φ j i * φ k i) =
            ∑ k ∈ Finset.range J, (if j = k then a j ^ 2 else 0) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [← Finset.mul_sum, show (n : ℝ)⁻¹ * ((a j * a k) * ∑ i : Fin n, φ j i * φ k i) =
          (a j * a k) * ((n : ℝ)⁻¹ * ∑ i : Fin n, φ j i * φ k i) by ring,
          hφ j (Finset.mem_range.mp hj) k (Finset.mem_range.mp hk)]
        split_ifs with hjk
        · subst hjk; ring
        · simp
      rw [h_inner]
      simp [hj]
    have hSr :
        (n : ℝ)⁻¹ * ∑ i : Fin n, S i * r i =
          ∑ j ∈ Finset.range J, a j * seriesRegCoeff φ r j := by
      have h_exp (i : Fin n) : S i * r i = ∑ j ∈ Finset.range J, a j * (φ j i * r i) := by
        simp only [S, Finset.sum_mul, mul_assoc]
      simp_rw [h_exp]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.mul_sum, seriesRegCoeff]
      ring
    have hexp (i : Fin n) : (S i - r i) ^ 2 = S i ^ 2 - 2 * (S i * r i) + r i ^ 2 := by ring
    have hEst (i : Fin n) : seriesRegEstimator φ (fun k ↦ r k + ε k ω) J i = S i := rfl
    simp_rw [hEst, hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_add, mul_sub]
    rw [← Finset.mul_sum (a := (2 : ℝ)), show (n : ℝ)⁻¹ * (2 * ∑ i : Fin n, S i * r i) =
      2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, S i * r i) by ring, hS2, hSr]
    have halg :
        (∑ j ∈ Finset.range J, a j ^ 2) - 2 * ∑ j ∈ Finset.range J, a j * seriesRegCoeff φ r j =
          (∑ j ∈ Finset.range J, (a j - seriesRegCoeff φ r j) ^ 2) -
            ∑ j ∈ Finset.range J, seriesRegCoeff φ r j ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    dsimp only [tail, a]
    linarith
  have hmv := seriesReg_coeff_mean_var_cov hn hφ r ε hε_mem hε_indep hε_mean hε_var
  have h_mem_j (j : ℕ) :
      MemLp (fun ω ↦ seriesRegCoeff φ (fun k ↦ r k + ε k ω) j - seriesRegCoeff φ r j) 2 P := by
    have h_eq :
        (fun ω ↦ seriesRegCoeff φ (fun k ↦ r k + ε k ω) j - seriesRegCoeff φ r j) =
          (n : ℝ)⁻¹ • ∑ k : Fin n, fun ω ↦ φ j k * ε k ω := by
      ext ω
      simp only [seriesRegCoeff, mul_add, Finset.sum_add_distrib, Pi.smul_apply,
        Finset.sum_apply, smul_eq_mul]
      ring
    rw [h_eq]
    exact (memLp_finsetSum' Finset.univ fun k _ ↦ (hε_mem k).const_mul _).const_smul _
  have h_mse_j (j : ℕ) (hj : j ∈ Finset.range J) :
      P[fun ω ↦ (seriesRegCoeff φ (fun k ↦ r k + ε k ω) j - seriesRegCoeff φ r j) ^ 2] =
        σ ^ 2 / n := by
    have hj_lt : j < J := Finset.mem_range.mp hj
    have hc_mem : MemLp (fun ω ↦ seriesRegCoeff φ (fun k ↦ r k + ε k ω) j) 2 P := by
      have hc_eq :
          (fun ω ↦ seriesRegCoeff φ (fun k ↦ r k + ε k ω) j) =
            (fun ω ↦ seriesRegCoeff φ (fun k ↦ r k + ε k ω) j - seriesRegCoeff φ r j) +
              fun _ ↦ seriesRegCoeff φ r j := by
        ext ω; simp
      rw [hc_eq]
      exact (h_mem_j j).add (memLp_const _)
    have hmse := Ch06.mse_eq_bias_sq_add_variance hc_mem (seriesRegCoeff φ r j)
    unfold Ch06.mse Ch06.bias at hmse
    rw [hmv.1 j, hmv.2.1 j hj_lt, sub_self, zero_pow two_ne_zero, zero_add] at hmse
    exact hmse
  have h_sum_int :
      Integrable (fun ω ↦ ∑ j ∈ Finset.range J,
        (seriesRegCoeff φ (fun k ↦ r k + ε k ω) j - seriesRegCoeff φ r j) ^ 2) P :=
    integrable_finsetSum _ fun j _ ↦ (h_mem_j j).integrable_sq
  calc P[fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
        (seriesRegEstimator φ (fun k ↦ r k + ε k ω) J i - r i) ^ 2]
      = ∫ ω, ((∑ j ∈ Finset.range J,
          (seriesRegCoeff φ (fun k ↦ r k + ε k ω) j - seriesRegCoeff φ r j) ^ 2) +
          tail) ∂P := by
        dsimp only
        exact integral_congr_ae (ae_of_all _ h_l2)
    _ = (∫ ω, ∑ j ∈ Finset.range J,
          (seriesRegCoeff φ (fun k ↦ r k + ε k ω) j - seriesRegCoeff φ r j) ^ 2 ∂P) + tail := by
        rw [integral_add h_sum_int (integrable_const _), integral_const, smul_eq_mul,
          probReal_univ, one_mul]
    _ = (∑ j ∈ Finset.range J, σ ^ 2 / n) + tail := by
        rw [integral_finsetSum _ fun j _ ↦ (h_mem_j j).integrable_sq]
        refine congrArg (· + _) (Finset.sum_congr rfl h_mse_j)
    _ = (J : ℝ) * σ ^ 2 / n + tail := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

/-- **Complete Discrete Orthonormal Basis `L²` Risk Expansion** (Wasserman, Theorem 21.9):
For any regression vector `r : Fin n → ℝ` and any complete discrete orthonormal basis
`IsDiscreteOrthonormalOn n φ` (`0 < n`, `J ≤ n`), Parseval's identity in `ℝⁿ` yields
`𝔼[n⁻¹ ∑_{i < n} (r̂_J(i) - r(i))²] = J σ² / n + ∑_{j ∈ [J, n)} β_j²`. -/
theorem seriesReg_risk_formula_complete {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {φ : ℕ → Fin n → ℝ}
    (hφ : IsDiscreteOrthonormalOn n φ) {J : ℕ} (hJn : J ≤ n) (r : Fin n → ℝ)
    (ε : Fin n → Ω → ℝ) (hε_mem : ∀ i, MemLp (ε i) 2 P) (hε_indep : iIndepFun ε P)
    (hε_mean : ∀ i, P[ε i] = 0) {σ : ℝ} (hε_var : ∀ i, Var[ε i; P] = σ ^ 2) :
    P[fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
        (seriesRegEstimator φ (fun k ↦ r k + ε k ω) J i - r i) ^ 2] =
      (J : ℝ) * σ ^ 2 / n + ∑ j ∈ Finset.Ico J n, seriesRegCoeff φ r j ^ 2 := by
  have hφ_J : IsDiscreteOrthonormalOn J φ :=
    fun j hj k hk ↦ hφ j (lt_of_lt_of_le hj hJn) k (lt_of_lt_of_le hk hJn)
  have hgen := seriesReg_risk_formula_general hn hφ_J r ε hε_mem hε_indep hε_mean hε_var
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let u : Fin n → EuclideanSpace ℝ (Fin n) :=
    fun j ↦ WithLp.toLp 2 (fun i : Fin n ↦ (√(n : ℝ))⁻¹ * φ j.val i)
  have hu : Orthonormal ℝ u := by
    rw [orthonormal_iff_ite]
    intro j k
    have hinner :
        ⟪u j, u k⟫ = (n : ℝ)⁻¹ * ∑ i : Fin n, φ j.val i * φ k.val i := by
      simp only [u, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      field_simp [hn_pos.ne']
      rw [Real.sq_sqrt hn_pos.le]
      ring
    rw [hinner, hφ j.val j.isLt k.val k.isLt]
    simp only [Fin.val_eq_val]
  have hcard : Fintype.card (Fin n) = Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    simp
  let b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
    (basisOfOrthonormalOfCardEqFinrank hu hcard).toOrthonormalBasis
      (by simpa only [coe_basisOfOrthonormalOfCardEqFinrank] using hu)
  have hb_apply (j : Fin n) : b j = u j := by
    simp [b, Module.Basis.coe_toOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank]
  let rVec : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (fun i : Fin n ↦ (√(n : ℝ))⁻¹ * r i)
  have hparseval := b.sum_sq_inner_right rVec
  have h_lhs :
      (∑ j : Fin n, ⟪b j, rVec⟫ ^ 2) =
        ∑ j ∈ Finset.range n, seriesRegCoeff φ r j ^ 2 := by
    have hterm (j : Fin n) : ⟪b j, rVec⟫ = seriesRegCoeff φ r j.val := by
      rw [hb_apply j]
      simp only [u, rVec, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, seriesRegCoeff]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      field_simp [hn_pos.ne']
      rw [Real.sq_sqrt hn_pos.le]
      ring
    simp_rw [hterm]
    exact Fin.sum_univ_eq_sum_range (fun j ↦ seriesRegCoeff φ r j ^ 2) n
  have h_rhs : ‖rVec‖ ^ 2 = (n : ℝ)⁻¹ * ∑ i : Fin n, r i ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [rVec, Real.norm_eq_abs, sq_abs]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_pow, inv_pow, Real.sq_sqrt hn_pos.le]
  have htot : (n : ℝ)⁻¹ * ∑ i : Fin n, r i ^ 2 = ∑ j ∈ Finset.range n, seriesRegCoeff φ r j ^ 2 :=
    (h_lhs.symm.trans hparseval).trans h_rhs |>.symm
  rw [hgen, htot, ← Finset.sum_range_add_sum_Ico (fun j ↦ seriesRegCoeff φ r j ^ 2) hJn]
  ring

/-- **Exact Gaussian Pointwise Confidence Interval for Series Regression** (Wasserman, §21.3 /
21.11):
Under `IsDiscreteOrthonormalOn J φ` (`0 < n`) and independent Gaussian errors `ε_i ~ N(0, v)`
(`0 < v`), for any weight vector `ψ_t : ℕ → ℝ` with `0 < ∑_{j < J} ψ_t(j)^2`, the target
`r_J = ∑_{j < J} β_j ψ_t(j)` lies in
`r̂_J ± z_{α/2} * √((v / n) * ∑_{j < J} ψ_t(j)^2)` with exact probability `1 - α`. -/
theorem seriesReg_confidence_band {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {φ : ℕ → Fin n → ℝ}
    {J : ℕ} (hφ : IsDiscreteOrthonormalOn J φ) (r : Fin n → ℝ) (ε : Fin n → Ω → ℝ)
    (hε_indep : iIndepFun ε P) {v : ℝ≥0} (hv : 0 < v)
    (hε_law : ∀ i, HasLaw (ε i) (gaussianReal 0 v) P) (ψ_t : ℕ → ℝ)
    (hψ_pos : 0 < ∑ j ∈ Finset.range J, ψ_t j ^ 2) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    let r_hat (ω : Ω) : ℝ := ∑ j ∈ Finset.range J, seriesRegCoeff φ (fun i ↦ r i + ε i ω) j * ψ_t j
    let r_J : ℝ := ∑ j ∈ Finset.range J, seriesRegCoeff φ r j * ψ_t j
    let se : ℝ := √((v : ℝ) / n * ∑ j ∈ Finset.range J, ψ_t j ^ 2)
    P.real {ω | r_J ∈ Ch06.normalConfidenceInterval (r_hat ω) se α} = 1 - α := by
  intro r_hat r_J se
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  let w : Fin n → ℝ := fun i ↦ (n : ℝ)⁻¹ * ∑ j ∈ Finset.range J, ψ_t j * φ j i
  have hr_decomp (ω : Ω) : r_hat ω = r_J + ∑ i : Fin n, w i * ε i ω := by
    have hsum_add (j : ℕ) :
        ∑ i : Fin n, (φ j i * r i + φ j i * ε i ω) =
          (∑ i : Fin n, φ j i * r i) + ∑ i : Fin n, φ j i * ε i ω :=
      Finset.sum_add_distrib
    simp only [r_hat, r_J, seriesRegCoeff, w, mul_add]
    simp_rw [hsum_add]
    have h1 :
        ∑ j ∈ Finset.range J,
            ((n : ℝ)⁻¹ * (∑ i : Fin n, φ j i * r i + ∑ i : Fin n, φ j i * ε i ω)) * ψ_t j =
          (∑ j ∈ Finset.range J, ((n : ℝ)⁻¹ * ∑ i : Fin n, φ j i * r i) * ψ_t j) +
            ∑ j ∈ Finset.range J, ((n : ℝ)⁻¹ * ∑ i : Fin n, φ j i * ε i ω) * ψ_t j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
    rw [h1]
    congr 1
    have h2 (j : ℕ) :
        ((n : ℝ)⁻¹ * ∑ i : Fin n, φ j i * ε i ω) * ψ_t j =
          ∑ i : Fin n, (n : ℝ)⁻¹ * (ψ_t j * φ j i) * ε i ω := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    have h3 (i : Fin n) :
        ((n : ℝ)⁻¹ * ∑ j ∈ Finset.range J, ψ_t j * φ j i) * ε i ω =
          ∑ j ∈ Finset.range J, (n : ℝ)⁻¹ * (ψ_t j * φ j i) * ε i ω := by
      rw [Finset.mul_sum, Finset.sum_mul]
    simp_rw [h2, h3]
    exact Finset.sum_comm
  have hS_law := hasLaw_finset_sum_mul_gaussianReal Finset.univ w ε hε_indep hε_law
  have h_w2 : ∑ i : Fin n, w i ^ 2 = (n : ℝ)⁻¹ * ∑ j ∈ Finset.range J, ψ_t j ^ 2 := by
    have h_sq (i : Fin n) :
        w i ^ 2 = (n : ℝ)⁻¹ ^ 2 *
          ∑ j ∈ Finset.range J, ∑ k ∈ Finset.range J, (ψ_t j * ψ_t k) * (φ j i * φ k i) := by
      dsimp only [w]
      rw [mul_pow]
      congr 1
      rw [sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    simp_rw [h_sq, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.range J)]
    rw [Finset.mul_sum]
    calc ∑ j ∈ Finset.range J, (n : ℝ)⁻¹ ^ 2 *
          ∑ k ∈ Finset.range J, ∑ i : Fin n, (ψ_t j * ψ_t k) * (φ j i * φ k i)
        = ∑ j ∈ Finset.range J, (n : ℝ)⁻¹ *
            ∑ k ∈ Finset.range J, (if j = k then ψ_t j ^ 2 else 0) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [← Finset.mul_sum,
            show (n : ℝ)⁻¹ ^ 2 * ((ψ_t j * ψ_t k) * ∑ i : Fin n, φ j i * φ k i) =
              (n : ℝ)⁻¹ * ((ψ_t j * ψ_t k) * ((n : ℝ)⁻¹ * ∑ i : Fin n, φ j i * φ k i)) by ring,
            hφ j (Finset.mem_range.mp hj) k (Finset.mem_range.mp hk)]
          split_ifs with hjk
          · subst hjk; ring
          · simp
      _ = ∑ j ∈ Finset.range J, (n : ℝ)⁻¹ * ψ_t j ^ 2 := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          simp [hj]
      _ = (n : ℝ)⁻¹ * ∑ j ∈ Finset.range J, ψ_t j ^ 2 := (Finset.mul_sum _ _ _).symm
  have hvar_eq :
      (((∑ i : Fin n, NNReal.mk (w i ^ 2) (sq_nonneg _)) * v : ℝ≥0) : ℝ) = se ^ 2 := by
    have hse_nn : 0 ≤ (v : ℝ) / n * ∑ j ∈ Finset.range J, ψ_t j ^ 2 := by positivity
    rw [NNReal.coe_mul, NNReal.coe_sum]
    simp only [NNReal.coe_mk]
    dsimp only [se]
    rw [h_w2, Real.sq_sqrt hse_nn]
    ring
  have hse_pos : 0 < se :=
    Real.sqrt_pos.mpr (mul_pos (div_pos (NNReal.coe_pos.mpr hv) hn_pos) hψ_pos)
  let Z : Ω → ℝ := fun ω ↦ (r_hat ω - r_J) / se
  have hZ_law : HasLaw Z (gaussianReal 0 1) P := by
    have hZ_eq : Z = fun ω ↦ se⁻¹ * ∑ i : Fin n, w i * ε i ω := by
      ext ω
      simp only [Z, hr_decomp ω]
      ring
    rw [hZ_eq]
    refine ⟨hS_law.aemeasurable.const_mul _, ?_⟩
    change P.map ((se⁻¹ * ·) ∘ fun ω ↦ ∑ i : Fin n, w i * ε i ω) = _
    rw [← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hS_law.aemeasurable,
      hS_law.map_eq, gaussianReal_map_const_mul, mul_zero]
    refine congrArg (gaussianReal 0) (NNReal.eq ?_)
    rw [NNReal.coe_mul, NNReal.coe_mk, hvar_eq, NNReal.coe_one]
    field_simp [hse_pos.ne']
  set z : ℝ := Ch06.normalQuantile (1 - α / 2)
  have hevent :
      {ω | r_J ∈ Ch06.normalConfidenceInterval (r_hat ω) se α} =
        {ω | Z ω ∈ Set.Ioo (-z) z} := by
    have hci (a b c : ℝ) : (a - b < c ∧ c < a + b) ↔ |a - c| < b := by
      rw [abs_sub_lt_iff]
      constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    ext ω
    simp only [Set.mem_ofPred_eq, Ch06.normalConfidenceInterval, Set.mem_Ioo, Z]
    rw [hci, ← abs_lt, abs_div, abs_of_pos hse_pos, div_lt_iff₀ hse_pos]
  rw [hevent]
  change P.real (Z ⁻¹' Set.Ioo (-z) z) = 1 - α
  rw [measureReal_def, ← Measure.map_apply_of_aemeasurable hZ_law.aemeasurable measurableSet_Ioo,
    hZ_law.map_eq, ← measureReal_def]
  exact Ch06.measureReal_gaussianReal_Ioo_quantile hα

end OrthogonalSeriesRegression

section HaarWavelets

/-- Father Haar scaling function `φ(x) = 1_{[0, 1)}(x)` (Wasserman, §21.4). -/
noncomputable def haarPhi (x : ℝ) : ℝ :=
  if x ∈ Set.Ico (0 : ℝ) 1 then 1 else 0

/-- Left half of the dyadic interval `[k/2^j, (k+1)/2^j)`. -/
noncomputable def haarLeft (j k : ℕ) : Set ℝ :=
  Set.Ico ((k : ℝ) / (2 : ℝ) ^ j) ((2 * k + 1 : ℝ) / (2 : ℝ) ^ (j + 1))

/-- Right half of the dyadic interval `[k/2^j, (k+1)/2^j)`. -/
noncomputable def haarRight (j k : ℕ) : Set ℝ :=
  Set.Ico ((2 * k + 1 : ℝ) / (2 : ℝ) ^ (j + 1)) (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ j)

/-- Mother Haar wavelet `ψ(x) = 1_{[0, 1/2)}(x) - 1_{[1/2, 1)}(x)` (Wasserman, §21.4). -/
noncomputable def haarMother (x : ℝ) : ℝ :=
  if x ∈ Set.Ico (0 : ℝ) (1 / 2) then 1 else if x ∈ Set.Ico (1 / 2 : ℝ) 1 then -1 else 0

/-- Dyadic Haar wavelet `ψ_{j, k}(x) = 2^(j/2) ψ(2^j x - k)` (Wasserman, §21.4). -/
noncomputable def haarPsi (j k : ℕ) (x : ℝ) : ℝ :=
  (2 : ℝ) ^ ((j : ℝ) / 2) * haarMother ((2 : ℝ) ^ j * x - k)

private lemma haarPsi_eq_indicator (j k : ℕ) (x : ℝ) :
    haarPsi j k x =
      (2 : ℝ) ^ ((j : ℝ) / 2) *
        ((haarLeft j k).indicator 1 x - (haarRight j k).indicator 1 x) := by
  unfold haarPsi haarMother haarLeft haarRight
  have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  have h2j1_pos : (0 : ℝ) < (2 : ℝ) ^ (j + 1) := by positivity
  have h_left :
      ((2 : ℝ) ^ j * x - k ∈ Set.Ico (0 : ℝ) (1 / 2)) ↔
        x ∈ Set.Ico ((k : ℝ) / (2 : ℝ) ^ j) ((2 * k + 1 : ℝ) / (2 : ℝ) ^ (j + 1)) := by
    simp only [Set.mem_Ico]
    have h1 : (k : ℝ) / (2 : ℝ) ^ j ≤ x ↔ (0 : ℝ) ≤ (2 : ℝ) ^ j * x - k := by
      rw [div_le_iff₀ h2j_pos]
      constructor <;> intro h <;> linarith
    have h2 : x < (2 * k + 1 : ℝ) / (2 : ℝ) ^ (j + 1) ↔ (2 : ℝ) ^ j * x - k < 1 / 2 := by
      rw [lt_div_iff₀ h2j1_pos, pow_succ]
      constructor <;> intro h <;> linarith
    exact (and_congr h1 h2).symm
  have h_right :
      ((2 : ℝ) ^ j * x - k ∈ Set.Ico (1 / 2 : ℝ) 1) ↔
        x ∈ Set.Ico ((2 * k + 1 : ℝ) / (2 : ℝ) ^ (j + 1))
          (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ j) := by
    simp only [Set.mem_Ico]
    have h1 : (2 * k + 1 : ℝ) / (2 : ℝ) ^ (j + 1) ≤ x ↔ 1 / 2 ≤ (2 : ℝ) ^ j * x - k := by
      rw [div_le_iff₀ h2j1_pos, pow_succ]
      constructor <;> intro h <;> linarith
    have h2 : x < ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ j ↔ (2 : ℝ) ^ j * x - k < 1 := by
      rw [lt_div_iff₀ h2j_pos]
      push_cast
      constructor <;> intro h <;> linarith
    exact (and_congr h1 h2).symm
  by_cases hl : (2 : ℝ) ^ j * x - k ∈ Set.Ico (0 : ℝ) (1 / 2)
  · have hl' := h_left.mp hl
    have hr' : x ∉ haarRight j k := by
      intro ⟨h1, _⟩; linarith [hl'.2]
    change (2 : ℝ) ^ ((j : ℝ) / 2) * (if _ then _ else _) = _
    dsimp only [haarLeft, haarRight] at hl' hr' ⊢
    simp only [hl, ↓reduceIte, Set.indicator_of_mem hl', Set.indicator_of_notMem hr',
      Pi.one_apply, sub_zero]
  · have hl' : x ∉ haarLeft j k := fun h ↦ hl (h_left.mpr h)
    by_cases hr : (2 : ℝ) ^ j * x - k ∈ Set.Ico (1 / 2 : ℝ) 1
    · have hr' := h_right.mp hr
      dsimp only [haarLeft, haarRight] at hl' hr' ⊢
      simp only [hl, hr, ↓reduceIte, Set.indicator_of_notMem hl', Set.indicator_of_mem hr',
        Pi.one_apply, zero_sub, mul_neg, mul_one]
    · have hr' : x ∉ haarRight j k := fun h ↦ hr (h_right.mpr h)
      dsimp only [haarLeft, haarRight] at hl' hr' ⊢
      simp only [hl, hr, ↓reduceIte, Set.indicator_of_notMem hl', Set.indicator_of_notMem hr',
        sub_self, mul_zero]

private lemma integral_haarPsi_eq_zero (j k : ℕ) : ∫ x, haarPsi j k x = 0 := by
  have heq : (fun x ↦ haarPsi j k x) =
      fun x ↦ (2 : ℝ) ^ ((j : ℝ) / 2) *
        ((haarLeft j k).indicator (fun _ ↦ (1 : ℝ)) x -
          (haarRight j k).indicator (fun _ ↦ (1 : ℝ)) x) := by
    ext x; exact haarPsi_eq_indicator j k x
  have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  have h2j1_pos : (0 : ℝ) < (2 : ℝ) ^ (j + 1) := by positivity
  have hle_L : (k : ℝ) / (2 : ℝ) ^ j ≤ (2 * k + 1 : ℝ) / (2 : ℝ) ^ (j + 1) := by
    rw [div_le_div_iff₀ h2j_pos h2j1_pos, pow_succ]
    linarith [h2j_pos]
  have hle_R : (2 * k + 1 : ℝ) / (2 : ℝ) ^ (j + 1) ≤ ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ j := by
    rw [div_le_div_iff₀ h2j1_pos h2j_pos, pow_succ]
    push_cast
    linarith [h2j_pos]
  have hiL : Integrable ((haarLeft j k).indicator (fun _ ↦ (1 : ℝ))) volume := by
    dsimp only [haarLeft]
    rw [integrable_indicator_iff measurableSet_Ico]
    exact integrableOn_const (hs := by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
  have hiR : Integrable ((haarRight j k).indicator (fun _ ↦ (1 : ℝ))) volume := by
    dsimp only [haarRight]
    rw [integrable_indicator_iff measurableSet_Ico]
    exact integrableOn_const (hs := by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
  have hvL : ∫ x, (haarLeft j k).indicator (fun _ ↦ (1 : ℝ)) x =
      (2 * k + 1 : ℝ) / (2 : ℝ) ^ (j + 1) - (k : ℝ) / (2 : ℝ) ^ j := by
    dsimp only [haarLeft]
    rw [integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul, mul_one]
    exact Real.volume_real_Ico_of_le hle_L
  have hvR : ∫ x, (haarRight j k).indicator (fun _ ↦ (1 : ℝ)) x =
      ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ j - (2 * k + 1 : ℝ) / (2 : ℝ) ^ (j + 1) := by
    dsimp only [haarRight]
    rw [integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul, mul_one]
    exact Real.volume_real_Ico_of_le hle_R
  rw [heq, integral_const_mul, integral_sub hiL hiR, hvL, hvR, pow_succ]
  push_cast
  field_simp [h2j_pos.ne']
  ring

/-- **Orthonormality of the Haar Wavelet System on `[0, 1)`** (Wasserman, §21.4):
1. `∫ x, haarPhi x ^ 2 = 1`
2. `∫ x, haarPhi x * haarPsi j k x = 0` for `k < 2^j`
3. `∫ x, haarPsi j₁ k₁ x * haarPsi j₂ k₂ x = if j₁ = j₂ ∧ k₁ = k₂ then 1 else 0`
   for `k₁ < 2^j₁` and `k₂ < 2^j₂`. -/
theorem haar_orthonormal :
    (∫ x, haarPhi x ^ 2 = 1) ∧
      (∀ j k : ℕ, k < 2 ^ j → ∫ x, haarPhi x * haarPsi j k x = 0) ∧
      (∀ j₁ k₁ j₂ k₂ : ℕ, k₁ < 2 ^ j₁ → k₂ < 2 ^ j₂ →
        ∫ x, haarPsi j₁ k₁ x * haarPsi j₂ k₂ x =
          if j₁ = j₂ ∧ k₁ = k₂ then 1 else 0) := by
  have hphi_sq : ∫ x, haarPhi x ^ 2 = 1 := by
    have h_eq : (fun x ↦ haarPhi x ^ 2) = (Set.Ico (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) := by
      ext x
      simp only [haarPhi, Set.indicator]
      split_ifs <;> norm_num
    rw [h_eq, integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Ico_of_le zero_le_one, sub_zero]
  have h_supp (j k : ℕ) (x : ℝ) (hx : haarPsi j k x ≠ 0) :
      x ∈ Set.Ico ((k : ℝ) / (2 : ℝ) ^ j) (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ j) := by
    rw [haarPsi_eq_indicator] at hx
    by_contra hx_not
    apply hx
    have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    have h2j1_pos : (0 : ℝ) < (2 : ℝ) ^ (j + 1) := by positivity
    have hl : x ∉ haarLeft j k := by
      intro h
      apply hx_not
      refine ⟨h.1, h.2.trans_le ?_⟩
      rw [div_le_div_iff₀ h2j1_pos h2j_pos, pow_succ]
      push_cast; linarith
    have hr : x ∉ haarRight j k := by
      intro h
      apply hx_not
      refine ⟨le_trans ?_ h.1, h.2⟩
      rw [div_le_div_iff₀ h2j_pos h2j1_pos, pow_succ]
      linarith
    simp [hl, hr]
  have hphi_psi (j k : ℕ) (hk : k < 2 ^ j) : ∫ x, haarPhi x * haarPsi j k x = 0 := by
    have heq : (fun x ↦ haarPhi x * haarPsi j k x) = fun x ↦ haarPsi j k x := by
      ext x
      by_cases h0 : haarPsi j k x = 0
      · simp [h0]
      · have hs := h_supp j k x h0
        have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
        have h0_le : 0 ≤ (k : ℝ) / (2 : ℝ) ^ j := div_nonneg (Nat.cast_nonneg _) h2j_pos.le
        have h1_le : ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ j ≤ 1 := by
          rw [div_le_one h2j_pos]
          exact_mod_cast hk
        have hx01 : x ∈ Set.Ico (0 : ℝ) 1 := ⟨h0_le.trans hs.1, hs.2.trans_le h1_le⟩
        simp [haarPhi, hx01]
    rw [heq]
    exact integral_haarPsi_eq_zero j k
  have h_same (j k : ℕ) : ∫ x, haarPsi j k x * haarPsi j k x = 1 := by
    have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    have h2j1_pos : (0 : ℝ) < (2 : ℝ) ^ (j + 1) := by positivity
    have heq :
        (fun x ↦ haarPsi j k x * haarPsi j k x) =
          fun x ↦ (2 : ℝ) ^ j * ((haarLeft j k).indicator (fun _ ↦ (1 : ℝ)) x +
            (haarRight j k).indicator (fun _ ↦ (1 : ℝ)) x) := by
      ext x
      rw [haarPsi_eq_indicator]
      have h_pow : ((2 : ℝ) ^ ((j : ℝ) / 2)) ^ 2 = (2 : ℝ) ^ j := by
        calc ((2 : ℝ) ^ ((j : ℝ) / 2)) ^ 2 = ((2 : ℝ) ^ ((j : ℝ) / 2)) ^ (2 : ℝ) := by norm_cast
          _ = (2 : ℝ) ^ (((j : ℝ) / 2) * 2) := (Real.rpow_mul zero_le_two _ _).symm
          _ = (2 : ℝ) ^ (j : ℝ) := by ring_nf
          _ = (2 : ℝ) ^ j := Real.rpow_natCast 2 j
      by_cases hl : x ∈ haarLeft j k
      · have hr : x ∉ haarRight j k := fun h ↦ by linarith [hl.2, h.1]
        simp only [Set.indicator_of_mem hl, Set.indicator_of_notMem hr, Pi.one_apply, sub_zero,
          mul_one, add_zero]
        nlinarith [h_pow]
      · by_cases hr : x ∈ haarRight j k
        · simp only [Set.indicator_of_notMem hl, Set.indicator_of_mem hr, Pi.one_apply, zero_sub,
            mul_neg, mul_one, zero_add]
          nlinarith [h_pow]
        · simp [hl, hr]
    have hle_L : (k : ℝ) / (2 : ℝ) ^ j ≤ (2 * k + 1 : ℝ) / (2 : ℝ) ^ (j + 1) := by
      rw [div_le_div_iff₀ h2j_pos h2j1_pos, pow_succ]; linarith
    have hle_R : (2 * k + 1 : ℝ) / (2 : ℝ) ^ (j + 1) ≤ ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ j := by
      rw [div_le_div_iff₀ h2j1_pos h2j_pos, pow_succ]; push_cast; linarith
    have hiL : Integrable ((haarLeft j k).indicator (fun _ ↦ (1 : ℝ))) volume := by
      dsimp only [haarLeft]
      rw [integrable_indicator_iff measurableSet_Ico]
      exact integrableOn_const (hs := by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
    have hiR : Integrable ((haarRight j k).indicator (fun _ ↦ (1 : ℝ))) volume := by
      dsimp only [haarRight]
      rw [integrable_indicator_iff measurableSet_Ico]
      exact integrableOn_const (hs := by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
    have hvL : ∫ x, (haarLeft j k).indicator (fun _ ↦ (1 : ℝ)) x =
        (2 * k + 1 : ℝ) / (2 : ℝ) ^ (j + 1) - (k : ℝ) / (2 : ℝ) ^ j := by
      dsimp only [haarLeft]
      rw [integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul, mul_one]
      exact Real.volume_real_Ico_of_le hle_L
    have hvR : ∫ x, (haarRight j k).indicator (fun _ ↦ (1 : ℝ)) x =
        ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ j - (2 * k + 1 : ℝ) / (2 : ℝ) ^ (j + 1) := by
      dsimp only [haarRight]
      rw [integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul, mul_one]
      exact Real.volume_real_Ico_of_le hle_R
    rw [heq, integral_const_mul, integral_add hiL hiR, hvL, hvR]
    push_cast
    field_simp [h2j_pos.ne', h2j1_pos.ne']
    rw [pow_succ]
    ring
  have h_diff_lt (j₁ k₁ j₂ k₂ : ℕ) (hj : j₁ < j₂) :
      ∫ x, haarPsi j₁ k₁ x * haarPsi j₂ k₂ x = 0 := by
    let D : ℕ := j₂ - (j₁ + 1)
    have hD : j₂ = j₁ + 1 + D := by omega
    let q : ℕ := k₂ / 2 ^ D
    have hq1 : q * 2 ^ D ≤ k₂ := Nat.div_mul_le_self k₂ (2 ^ D)
    have hq2 : k₂ + 1 ≤ (q + 1) * 2 ^ D :=
      Nat.succ_le_of_lt ((Nat.lt_div_mul_add (a := k₂) (b := 2 ^ D) (by positivity)).trans_eq
        (by ring))
    have h2j1_pos : (0 : ℝ) < (2 : ℝ) ^ j₁ := by positivity
    have h2j1s_pos : (0 : ℝ) < (2 : ℝ) ^ (j₁ + 1) := by positivity
    have h2j2_pos : (0 : ℝ) < (2 : ℝ) ^ j₂ := by positivity
    have h_sub_q :
        Set.Ico ((k₂ : ℝ) / (2 : ℝ) ^ j₂) (((k₂ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ j₂) ⊆
          Set.Ico ((q : ℝ) / (2 : ℝ) ^ (j₁ + 1)) (((q + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (j₁ + 1)) := by
      intro x ⟨hx1, hx2⟩
      have hpow : (2 : ℝ) ^ j₂ = (2 : ℝ) ^ (j₁ + 1) * (2 : ℝ) ^ D := by
        rw [hD, pow_add]
      constructor
      · refine le_trans ?_ hx1
        rw [div_le_div_iff₀ h2j1s_pos h2j2_pos, hpow]
        have hq1r : ((q : ℝ) * (2 : ℝ) ^ D) ≤ k₂ := by exact_mod_cast hq1
        calc (q : ℝ) * ((2 : ℝ) ^ (j₁ + 1) * (2 : ℝ) ^ D)
            = ((q : ℝ) * (2 : ℝ) ^ D) * (2 : ℝ) ^ (j₁ + 1) := by ring
          _ ≤ (k₂ : ℝ) * (2 : ℝ) ^ (j₁ + 1) := by gcongr
      · refine lt_of_lt_of_le hx2 ?_
        rw [div_le_div_iff₀ h2j2_pos h2j1s_pos, hpow]
        have hq2r : ((k₂ + 1 : ℕ) : ℝ) ≤ ((q + 1 : ℕ) : ℝ) * (2 : ℝ) ^ D := by
          exact_mod_cast hq2
        calc ((k₂ + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (j₁ + 1)
            ≤ (((q + 1 : ℕ) : ℝ) * (2 : ℝ) ^ D) * (2 : ℝ) ^ (j₁ + 1) := by gcongr
          _ = ((q + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (j₁ + 1) * (2 : ℝ) ^ D) := by ring
    by_cases hL : q = 2 * k₁
    · have heq :
          (fun x ↦ haarPsi j₁ k₁ x * haarPsi j₂ k₂ x) =
            fun x ↦ (2 : ℝ) ^ ((j₁ : ℝ) / 2) * haarPsi j₂ k₂ x := by
        ext x
        by_cases h0 : haarPsi j₂ k₂ x = 0
        · simp [h0]
        · have hx := h_sub_q (h_supp j₂ k₂ x h0)
          rw [hL] at hx
          have hxl : x ∈ haarLeft j₁ k₁ := by
            rw [haarLeft, Set.mem_Ico]
            rw [Set.mem_Ico] at hx
            refine ⟨le_trans (le_of_eq ?_) hx.1, ?_⟩
            · rw [pow_succ]; push_cast; field_simp [h2j1_pos.ne']
            · convert hx.2 using 2; push_cast; ring
          have hxr : x ∉ haarRight j₁ k₁ := fun h ↦ by linarith [hxl.2, h.1]
          rw [haarPsi_eq_indicator j₁ k₁ x]
          simp [hxl, hxr]
      rw [heq, integral_const_mul, integral_haarPsi_eq_zero, mul_zero]
    · by_cases hR : q = 2 * k₁ + 1
      · have heq :
            (fun x ↦ haarPsi j₁ k₁ x * haarPsi j₂ k₂ x) =
              fun x ↦ (-(2 : ℝ) ^ ((j₁ : ℝ) / 2)) * haarPsi j₂ k₂ x := by
          ext x
          by_cases h0 : haarPsi j₂ k₂ x = 0
          · simp [h0]
          · have hx := h_sub_q (h_supp j₂ k₂ x h0)
            rw [hR] at hx
            have hxr : x ∈ haarRight j₁ k₁ := by
              rw [haarRight, Set.mem_Ico]
              rw [Set.mem_Ico] at hx
              refine ⟨?_, ?_⟩
              · convert hx.1 using 1; push_cast; ring
              · refine lt_of_lt_of_eq hx.2 ?_
                rw [div_eq_div_iff h2j1s_pos.ne' h2j1_pos.ne', pow_succ]
                push_cast; ring
            have hxl : x ∉ haarLeft j₁ k₁ := fun h ↦ by linarith [h.2, hxr.1]
            rw [haarPsi_eq_indicator j₁ k₁ x]
            simp [hxl, hxr, neg_mul]
        rw [heq, integral_const_mul, integral_haarPsi_eq_zero, mul_zero]
      · have heq : (fun x ↦ haarPsi j₁ k₁ x * haarPsi j₂ k₂ x) = fun _ ↦ 0 := by
          ext x
          by_cases h2 : haarPsi j₂ k₂ x = 0
          · simp [h2]
          · by_cases h1 : haarPsi j₁ k₁ x = 0
            · simp [h1]
            · have hx2 := h_sub_q (h_supp j₂ k₂ x h2)
              have hx1 := h_supp j₁ k₁ x h1
              exfalso
              have h_cases : q + 1 ≤ 2 * k₁ ∨ 2 * k₁ + 2 ≤ q := by omega
              rcases h_cases with hlt | hgt
              · have h_ub : ((q + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (j₁ + 1) ≤ (k₁ : ℝ) / (2 : ℝ) ^ j₁ := by
                  rw [div_le_div_iff₀ h2j1s_pos h2j1_pos, pow_succ]
                  have hlt_r : ((q + 1 : ℕ) : ℝ) ≤ 2 * k₁ := by exact_mod_cast hlt
                  nlinarith
                linarith [hx1.1, hx2.2]
              · have h_lb : (((k₁ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ j₁) ≤ (q : ℝ) / (2 : ℝ) ^ (j₁ + 1) := by
                  rw [div_le_div_iff₀ h2j1_pos h2j1s_pos, pow_succ]
                  have hgt_r : (2 * k₁ + 2 : ℝ) ≤ q := by exact_mod_cast hgt
                  push_cast
                  nlinarith
                linarith [hx1.2, hx2.1]
        rw [heq, integral_zero]
  refine ⟨hphi_sq, hphi_psi, ?_⟩
  intro j₁ k₁ j₂ k₂ _ _
  rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
  · have hne : ¬ (j₁ = j₂ ∧ k₁ = k₂) := fun ⟨h, _⟩ ↦ hlt.ne h
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
    exact h_diff_lt j₁ k₁ j₂ k₂ hlt
  · by_cases hk : k₁ = k₂
    · subst hk
      simp [h_same]
    · have hne : ¬ (j₁ = j₁ ∧ k₁ = k₂) := fun ⟨_, h⟩ ↦ hk h
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
      have heq : (fun x ↦ haarPsi j₁ k₁ x * haarPsi j₁ k₂ x) = fun _ ↦ 0 := by
        ext x
        by_cases h1 : haarPsi j₁ k₁ x = 0
        · simp [h1]
        · by_cases h2 : haarPsi j₁ k₂ x = 0
          · simp [h2]
          · have hx1 := h_supp j₁ k₁ x h1
            have hx2 := h_supp j₁ k₂ x h2
            exfalso
            have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j₁ := by positivity
            rcases Nat.lt_or_gt_of_ne hk with hlt | hgt
            · have : ((k₁ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ j₁ ≤ (k₂ : ℝ) / (2 : ℝ) ^ j₁ := by
                rw [div_le_div_iff_of_pos_right h2j_pos]
                exact_mod_cast hlt
              linarith [hx1.2, hx2.1]
            · have : ((k₂ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ j₁ ≤ (k₁ : ℝ) / (2 : ℝ) ^ j₁ := by
                rw [div_le_div_iff_of_pos_right h2j_pos]
                exact_mod_cast hgt
              linarith [hx1.1, hx2.2]
      rw [heq, integral_zero]
  · have hne : ¬ (j₁ = j₂ ∧ k₁ = k₂) := fun ⟨h, _⟩ ↦ hgt.ne' h
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
    simp_rw [mul_comm (haarPsi j₁ k₁ _) (haarPsi j₂ k₂ _)]
    exact h_diff_lt j₂ k₂ j₁ k₁ hgt

/-- Index type for the complete Haar orthonormal wavelet basis on `[0, 1)`:
`none` represents the father scaling function `φ = 1_{[0, 1)}`, and `some ⟨j, k⟩` represents
the dyadic mother wavelet `ψ_{j, k}` (`k < 2^j`). -/
abbrev HaarIndex : Type :=
  Option (Σ j : ℕ, Fin (2 ^ j))

/-- Lebesgue measure restricted to `[0, 1)` (probability space for `L²([0, 1))`). -/
noncomputable def haarMeasure : Measure ℝ :=
  volume.restrict (Set.Ico (0 : ℝ) 1)

instance isProbabilityMeasure_haarMeasure : IsProbabilityMeasure haarMeasure :=
  ⟨by rw [haarMeasure, Measure.restrict_apply_univ, Real.volume_Ico, sub_zero, ENNReal.ofReal_one]⟩

/-- Underlying real function `ℝ → ℝ` of the Haar basis element `idx`. -/
noncomputable def haarFun : HaarIndex → ℝ → ℝ
  | none => haarPhi
  | some ⟨j, k⟩ => haarPsi j k.val

lemma measurable_haarFun (idx : HaarIndex) : Measurable (haarFun idx) := by
  rcases idx with _ | ⟨j, k⟩
  · exact Measurable.ite measurableSet_Ico measurable_const measurable_const
  · have heq : haarFun (some ⟨j, k⟩) = fun x ↦
        (2 : ℝ) ^ ((j : ℝ) / 2) *
          ((haarLeft j k.val).indicator 1 x - (haarRight j k.val).indicator 1 x) :=
      funext (haarPsi_eq_indicator j k.val)
    rw [heq]
    exact ((measurable_one.indicator measurableSet_Ico).sub
      (measurable_one.indicator measurableSet_Ico)).const_mul _

lemma memLp_haarFun (idx : HaarIndex) : MemLp (haarFun idx) 2 haarMeasure := by
  rcases idx with _ | ⟨j, k⟩
  · refine MemLp.of_bound (measurable_haarFun none).aestronglyMeasurable 1 (ae_of_all _ fun x ↦ ?_)
    simp only [haarFun, haarPhi, Real.norm_eq_abs]
    split_ifs <;> norm_num
  · refine MemLp.of_bound (measurable_haarFun (some ⟨j, k⟩)).aestronglyMeasurable
      ((2 : ℝ) ^ ((j : ℝ) / 2)) (ae_of_all _ fun x ↦ ?_)
    simp only [haarFun, haarPsi_eq_indicator, Real.norm_eq_abs, abs_mul]
    have hpow : 0 ≤ (2 : ℝ) ^ ((j : ℝ) / 2) := by positivity
    rw [abs_of_nonneg hpow]
    refine mul_le_of_le_one_right hpow ?_
    by_cases hl : x ∈ haarLeft j k.val
    · have hr : x ∉ haarRight j k.val := fun h ↦ by linarith [hl.2, h.1]
      simp [hl, hr]
    · by_cases hr : x ∈ haarRight j k.val
      · simp [hl, hr]
      · simp [hl, hr]

/-- Haar wavelet basis element embedded in `Lp ℝ 2 haarMeasure`. -/
noncomputable def haarBasisFun (idx : HaarIndex) : Lp ℝ 2 haarMeasure :=
  (memLp_haarFun idx).toLp (haarFun idx)

private lemma haarBasisFun_coeFn (idx : HaarIndex) :
    (haarBasisFun idx : ℝ → ℝ) =ᵐ[haarMeasure] haarFun idx :=
  (memLp_haarFun idx).coeFn_toLp

private lemma haarFun_eq_zero_of_notMem (idx : HaarIndex) {x : ℝ} (hx : x ∉ Set.Ico (0 : ℝ) 1) :
    haarFun idx x = 0 := by
  rcases idx with _ | ⟨j, k⟩
  · simp [haarFun, haarPhi, hx]
  · rw [haarFun, haarPsi_eq_indicator]
    have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    have h2j1_pos : (0 : ℝ) < (2 : ℝ) ^ (j + 1) := by positivity
    have hl : x ∉ haarLeft j k.val := by
      intro h
      apply hx
      refine ⟨le_trans (div_nonneg (Nat.cast_nonneg _) h2j_pos.le) h.1, lt_of_lt_of_le h.2 ?_⟩
      rw [div_le_one h2j1_pos, pow_succ]
      have hk : (2 * k.val + 1 : ℝ) ≤ 2 * (2 ^ j : ℝ) := by
        have hk_lt : k.val + 1 ≤ 2 ^ j := k.isLt
        have : (k.val : ℝ) + 1 ≤ (2 : ℝ) ^ j := by exact_mod_cast hk_lt
        linarith
      linarith
    have hr : x ∉ haarRight j k.val := by
      intro h
      apply hx
      refine ⟨le_trans (div_nonneg (by positivity) h2j1_pos.le) h.1, lt_of_lt_of_le h.2 ?_⟩
      rw [div_le_one h2j_pos]
      exact_mod_cast k.isLt
    simp [hl, hr]

/-- **Orthonormality of the Haar System in `L²([0, 1))`** (Wasserman, Theorem 21.13). -/
theorem orthonormal_haarBasisFun : Orthonormal ℝ haarBasisFun := by
  rw [orthonormal_iff_ite]
  intro idx₁ idx₂
  rw [L2.inner_def]
  have hae :
      (fun x ↦ ⟪haarBasisFun idx₁ x, haarBasisFun idx₂ x⟫) =ᵐ[haarMeasure]
        fun x ↦ haarFun idx₁ x * haarFun idx₂ x := by
    filter_upwards [haarBasisFun_coeFn idx₁, haarBasisFun_coeFn idx₂] with x h1 h2
    simp only [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [integral_congr_ae hae]
  have hvol :
      ∫ x, haarFun idx₁ x * haarFun idx₂ x ∂haarMeasure =
        ∫ x, haarFun idx₁ x * haarFun idx₂ x := by
    change ∫ x in Set.Ico (0 : ℝ) 1, haarFun idx₁ x * haarFun idx₂ x = _
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
    simp [haarFun_eq_zero_of_notMem idx₁ hx]
  rw [hvol]
  rcases idx₁ with _ | ⟨j₁, k₁⟩ <;> rcases idx₂ with _ | ⟨j₂, k₂⟩
  · simpa [haarFun, sq] using haar_orthonormal.1
  · simpa [haarFun] using haar_orthonormal.2.1 j₂ k₂.val k₂.isLt
  · simp only [reduceCtorEq, ↓reduceIte, haarFun, mul_comm]
    exact haar_orthonormal.2.1 j₁ k₁.val k₁.isLt
  · simp only [haarFun]
    rw [haar_orthonormal.2.2 j₁ k₁.val j₂ k₂.val k₁.isLt k₂.isLt]
    by_cases hj : j₁ = j₂
    · subst hj
      by_cases hk : k₁ = k₂
      · subst hk; simp
      · have hval : k₁.val ≠ k₂.val := fun h ↦ hk (Fin.ext h)
        simp [hk, hval]
    · simp [hj]

private noncomputable def dyadicIco (J k : ℕ) : Set ℝ :=
  Set.Ico ((k : ℝ) / (2 : ℝ) ^ J) (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ J)

private noncomputable def dyadicIndLp (J k : ℕ) : Lp ℝ 2 haarMeasure :=
  indicatorConstLp (2 : ℝ≥0∞) (measurableSet_Ico : MeasurableSet (dyadicIco J k))
    (measure_ne_top haarMeasure _) (1 : ℝ)

private lemma dyadicIndLp_coeFn (J k : ℕ) :
    (dyadicIndLp J k : ℝ → ℝ) =ᵐ[haarMeasure] (dyadicIco J k).indicator (fun _ ↦ (1 : ℝ)) :=
  indicatorConstLp_coeFn

private lemma dyadic_indicator_mem_haarSpan :
    ∀ J k : ℕ, k < 2 ^ J → dyadicIndLp J k ∈ Submodule.span ℝ (Set.range haarBasisFun) := by
  intro J
  induction J with
  | zero =>
      intro k hk
      have hk0 : k = 0 := by omega
      subst hk0
      have heq : dyadicIndLp 0 0 = haarBasisFun none := by
        apply Lp.ext
        filter_upwards [dyadicIndLp_coeFn 0 0, haarBasisFun_coeFn none] with x h1 h2
        rw [h1, h2]
        have hset : dyadicIco 0 0 = Set.Ico (0 : ℝ) 1 := by simp [dyadicIco]
        rw [hset]
        by_cases hx : x ∈ Set.Ico (0 : ℝ) 1 <;> simp [haarFun, haarPhi, hx]
      rw [heq]
      exact Submodule.subset_span ⟨none, rfl⟩
  | succ J ih =>
      intro k hk
      let q : ℕ := k / 2
      have hq : q < 2 ^ J := by
        have hpow : 2 ^ (J + 1) = 2 ^ J * 2 := by ring
        omega
      have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ J := by positivity
      have h2j1_pos : (0 : ℝ) < (2 : ℝ) ^ (J + 1) := by positivity
      have h_pow_cancel : (2 : ℝ) ^ (-(J : ℝ) / 2) * (2 : ℝ) ^ ((J : ℝ) / 2) = 1 := by
        rw [← Real.rpow_add two_pos, show (-(J : ℝ) / 2) + ((J : ℝ) / 2) = 0 by ring,
          Real.rpow_zero]
      have hq_span := ih q hq
      have hpsi_span :
          haarBasisFun (some ⟨J, ⟨q, hq⟩⟩) ∈ Submodule.span ℝ (Set.range haarBasisFun) :=
        Submodule.subset_span ⟨some ⟨J, ⟨q, hq⟩⟩, rfl⟩
      rcases Nat.mod_two_eq_zero_or_one k with hk_even | hk_odd
      · have hk_eq : k = 2 * q := by omega
        have hset : dyadicIco (J + 1) k = haarLeft J q := by
          simp only [dyadicIco, haarLeft, hk_eq]
          push_cast
          congr 1
          rw [pow_succ]
          field_simp [h2j_pos.ne']
        have h_lp :
            dyadicIndLp (J + 1) k =
              (1 / 2 : ℝ) • dyadicIndLp J q +
                ((1 / 2 : ℝ) * (2 : ℝ) ^ (-(J : ℝ) / 2)) •
                  haarBasisFun (some ⟨J, ⟨q, hq⟩⟩) := by
          apply Lp.ext
          filter_upwards [dyadicIndLp_coeFn (J + 1) k,
            Lp.coeFn_add ((1 / 2 : ℝ) • dyadicIndLp J q)
              (((1 / 2 : ℝ) * (2 : ℝ) ^ (-(J : ℝ) / 2)) •
                haarBasisFun (some ⟨J, ⟨q, hq⟩⟩)),
            Lp.coeFn_smul (1 / 2 : ℝ) (dyadicIndLp J q),
            Lp.coeFn_smul ((1 / 2 : ℝ) * (2 : ℝ) ^ (-(J : ℝ) / 2))
              (haarBasisFun (some ⟨J, ⟨q, hq⟩⟩)),
            dyadicIndLp_coeFn J q,
            haarBasisFun_coeFn (some ⟨J, ⟨q, hq⟩⟩)] with
              x h0 hadd hs1 hs2 hq_ae hpsi_ae
          rw [h0, hadd, Pi.add_apply, hs1, hs2, Pi.smul_apply, Pi.smul_apply, hq_ae, hpsi_ae,
            smul_eq_mul, smul_eq_mul, hset]
          simp only [haarFun, haarPsi_eq_indicator]
          have h_sub_disj :
              (haarLeft J q).indicator (fun _ ↦ (1 : ℝ)) x +
                  (haarRight J q).indicator (fun _ ↦ (1 : ℝ)) x =
                (dyadicIco J q).indicator (fun _ ↦ (1 : ℝ)) x := by
            have hL_sub : haarLeft J q ⊆ dyadicIco J q := fun y hy ↦ by
              refine ⟨hy.1, lt_of_lt_of_le hy.2 ?_⟩
              rw [div_le_div_iff₀ h2j1_pos h2j_pos, pow_succ]
              push_cast; linarith
            have hR_sub : haarRight J q ⊆ dyadicIco J q := fun y hy ↦ by
              refine ⟨le_trans ?_ hy.1, hy.2⟩
              rw [div_le_div_iff₀ h2j_pos h2j1_pos, pow_succ]
              linarith
            by_cases hl : x ∈ haarLeft J q
            · have hr : x ∉ haarRight J q := fun h ↦ by linarith [hl.2, h.1]
              have hd : x ∈ dyadicIco J q := hL_sub hl
              simp [hl, hr, hd]
            · by_cases hr : x ∈ haarRight J q
              · have hd : x ∈ dyadicIco J q := hR_sub hr
                simp [hl, hr, hd]
              · have hd : x ∉ dyadicIco J q := fun h ↦ by
                  rcases lt_or_ge x ((2 * q + 1 : ℝ) / (2 : ℝ) ^ (J + 1)) with hlt | hge
                  · exact hl ⟨h.1, hlt⟩
                  · exact hr ⟨hge, h.2⟩
                simp [hl, hr, hd]
          calc (haarLeft J q).indicator (fun _ ↦ (1 : ℝ)) x
              = (1 / 2 : ℝ) * ((haarLeft J q).indicator (fun _ ↦ (1 : ℝ)) x +
                    (haarRight J q).indicator (fun _ ↦ (1 : ℝ)) x) +
                  (1 / 2 : ℝ) * ((haarLeft J q).indicator (fun _ ↦ (1 : ℝ)) x -
                    (haarRight J q).indicator (fun _ ↦ (1 : ℝ)) x) := by ring
            _ = (1 / 2 : ℝ) * (dyadicIco J q).indicator (fun _ ↦ (1 : ℝ)) x +
                  ((1 / 2 : ℝ) * (2 : ℝ) ^ (-(J : ℝ) / 2)) *
                    ((2 : ℝ) ^ ((J : ℝ) / 2) *
                      ((haarLeft J q).indicator (fun _ ↦ (1 : ℝ)) x -
                        (haarRight J q).indicator (fun _ ↦ (1 : ℝ)) x)) := by
                  rw [h_sub_disj]
                  have heq_mul :
                      ((1 / 2 : ℝ) * (2 : ℝ) ^ (-(J : ℝ) / 2)) * ((2 : ℝ) ^ ((J : ℝ) / 2) *
                        ((haarLeft J q).indicator (fun _ ↦ (1 : ℝ)) x -
                          (haarRight J q).indicator (fun _ ↦ (1 : ℝ)) x)) =
                        (1 / 2 : ℝ) * ((haarLeft J q).indicator (fun _ ↦ (1 : ℝ)) x -
                          (haarRight J q).indicator (fun _ ↦ (1 : ℝ)) x) := by
                    rw [← mul_assoc, mul_assoc (1 / 2 : ℝ), h_pow_cancel, mul_one]
                  rw [heq_mul]
        rw [h_lp]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ hq_span)
          (Submodule.smul_mem _ _ hpsi_span)
      · have hk_eq : k = 2 * q + 1 := by omega
        have hset : dyadicIco (J + 1) k = haarRight J q := by
          simp only [dyadicIco, haarRight, hk_eq]
          push_cast
          congr 1
          rw [pow_succ]
          field_simp [h2j_pos.ne']
          ring
        have h_lp :
            dyadicIndLp (J + 1) k =
              (1 / 2 : ℝ) • dyadicIndLp J q -
                ((1 / 2 : ℝ) * (2 : ℝ) ^ (-(J : ℝ) / 2)) •
                  haarBasisFun (some ⟨J, ⟨q, hq⟩⟩) := by
          apply Lp.ext
          filter_upwards [dyadicIndLp_coeFn (J + 1) k,
            Lp.coeFn_sub ((1 / 2 : ℝ) • dyadicIndLp J q)
              (((1 / 2 : ℝ) * (2 : ℝ) ^ (-(J : ℝ) / 2)) •
                haarBasisFun (some ⟨J, ⟨q, hq⟩⟩)),
            Lp.coeFn_smul (1 / 2 : ℝ) (dyadicIndLp J q),
            Lp.coeFn_smul ((1 / 2 : ℝ) * (2 : ℝ) ^ (-(J : ℝ) / 2))
              (haarBasisFun (some ⟨J, ⟨q, hq⟩⟩)),
            dyadicIndLp_coeFn J q,
            haarBasisFun_coeFn (some ⟨J, ⟨q, hq⟩⟩)] with
              x h0 hsub hs1 hs2 hq_ae hpsi_ae
          rw [h0, hsub, Pi.sub_apply, hs1, hs2, Pi.smul_apply, Pi.smul_apply, hq_ae, hpsi_ae,
            smul_eq_mul, smul_eq_mul, hset]
          simp only [haarFun, haarPsi_eq_indicator]
          have h_sub_disj :
              (haarLeft J q).indicator (fun _ ↦ (1 : ℝ)) x +
                  (haarRight J q).indicator (fun _ ↦ (1 : ℝ)) x =
                (dyadicIco J q).indicator (fun _ ↦ (1 : ℝ)) x := by
            have hL_sub : haarLeft J q ⊆ dyadicIco J q := fun y hy ↦ by
              refine ⟨hy.1, lt_of_lt_of_le hy.2 ?_⟩
              rw [div_le_div_iff₀ h2j1_pos h2j_pos, pow_succ]
              push_cast; linarith
            have hR_sub : haarRight J q ⊆ dyadicIco J q := fun y hy ↦ by
              refine ⟨le_trans ?_ hy.1, hy.2⟩
              rw [div_le_div_iff₀ h2j_pos h2j1_pos, pow_succ]
              linarith
            by_cases hl : x ∈ haarLeft J q
            · have hr : x ∉ haarRight J q := fun h ↦ by linarith [hl.2, h.1]
              have hd : x ∈ dyadicIco J q := hL_sub hl
              simp [hl, hr, hd]
            · by_cases hr : x ∈ haarRight J q
              · have hd : x ∈ dyadicIco J q := hR_sub hr
                simp [hl, hr, hd]
              · have hd : x ∉ dyadicIco J q := fun h ↦ by
                  rcases lt_or_ge x ((2 * q + 1 : ℝ) / (2 : ℝ) ^ (J + 1)) with hlt | hge
                  · exact hl ⟨h.1, hlt⟩
                  · exact hr ⟨hge, h.2⟩
                simp [hl, hr, hd]
          calc (haarRight J q).indicator (fun _ ↦ (1 : ℝ)) x
              = (1 / 2 : ℝ) * ((haarLeft J q).indicator (fun _ ↦ (1 : ℝ)) x +
                    (haarRight J q).indicator (fun _ ↦ (1 : ℝ)) x) -
                  (1 / 2 : ℝ) * ((haarLeft J q).indicator (fun _ ↦ (1 : ℝ)) x -
                    (haarRight J q).indicator (fun _ ↦ (1 : ℝ)) x) := by ring
            _ = (1 / 2 : ℝ) * (dyadicIco J q).indicator (fun _ ↦ (1 : ℝ)) x -
                  ((1 / 2 : ℝ) * (2 : ℝ) ^ (-(J : ℝ) / 2)) *
                    ((2 : ℝ) ^ ((J : ℝ) / 2) *
                      ((haarLeft J q).indicator (fun _ ↦ (1 : ℝ)) x -
                        (haarRight J q).indicator (fun _ ↦ (1 : ℝ)) x)) := by
                  rw [h_sub_disj]
                  have heq_mul :
                      ((1 / 2 : ℝ) * (2 : ℝ) ^ (-(J : ℝ) / 2)) * ((2 : ℝ) ^ ((J : ℝ) / 2) *
                        ((haarLeft J q).indicator (fun _ ↦ (1 : ℝ)) x -
                          (haarRight J q).indicator (fun _ ↦ (1 : ℝ)) x)) =
                        (1 / 2 : ℝ) * ((haarLeft J q).indicator (fun _ ↦ (1 : ℝ)) x -
                          (haarRight J q).indicator (fun _ ↦ (1 : ℝ)) x) := by
                    rw [← mul_assoc, mul_assoc (1 / 2 : ℝ), h_pow_cancel, mul_one]
                  rw [heq_mul]
        rw [h_lp]
        exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hq_span)
          (Submodule.smul_mem _ _ hpsi_span)

private lemma dyadicIco_disjoint {J k₁ k₂ : ℕ} (hk : k₁ ≠ k₂) :
    Disjoint (dyadicIco J k₁) (dyadicIco J k₂) := by
  have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ J := by positivity
  rw [Set.disjoint_left]
  intro x h1 h2
  rcases Nat.lt_or_gt_of_ne hk with hlt | hgt
  · have hle : ((k₁ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ J ≤ (k₂ : ℝ) / (2 : ℝ) ^ J := by
      rw [div_le_div_iff_of_pos_right h2j_pos]
      exact_mod_cast hlt
    linarith [h1.2, h2.1]
  · have hle : ((k₂ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ J ≤ (k₁ : ℝ) / (2 : ℝ) ^ J := by
      rw [div_le_div_iff_of_pos_right h2j_pos]
      exact_mod_cast hgt
    linarith [h1.1, h2.2]

private lemma indicatorConstLp_biUnion_dyadic (J : ℕ) (s : Finset ℕ) :
    indicatorConstLp (2 : ℝ≥0∞)
      (Finset.measurableSet_biUnion s fun k _ ↦
        (measurableSet_Ico : MeasurableSet (dyadicIco J k)))
      (measure_ne_top haarMeasure _) (1 : ℝ) =
      ∑ k ∈ s, dyadicIndLp J k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [indicatorConstLp_empty]
  | @insert a s ha ih =>
      have hdisj : Disjoint (dyadicIco J a) (⋃ k ∈ s, dyadicIco J k) :=
        Set.disjoint_iUnion₂_right.mpr fun k hk ↦ dyadicIco_disjoint fun heq ↦ ha (heq ▸ hk)
      have hma : MeasurableSet (dyadicIco J a) := measurableSet_Ico
      have hms : MeasurableSet (⋃ k ∈ s, dyadicIco J k) :=
        Finset.measurableSet_biUnion s fun k _ ↦ measurableSet_Ico
      have hm_ins : MeasurableSet (⋃ k ∈ insert a s, dyadicIco J k) :=
        Finset.measurableSet_biUnion (insert a s) fun k _ ↦ measurableSet_Ico
      have hU := indicatorConstLp_disjoint_union (p := (2 : ℝ≥0∞)) (μ := haarMeasure)
        hma hms (measure_ne_top haarMeasure _) (measure_ne_top haarMeasure _) hdisj (1 : ℝ)
      have hbi : (⋃ k ∈ insert a s, dyadicIco J k) =
          dyadicIco J a ∪ ⋃ k ∈ s, dyadicIco J k :=
        Finset.set_biUnion_insert a s (dyadicIco J)
      rw [Finset.sum_insert ha, ← ih]
      change indicatorConstLp (2 : ℝ≥0∞) hm_ins (measure_ne_top haarMeasure _) (1 : ℝ) =
        indicatorConstLp (2 : ℝ≥0∞) hma (measure_ne_top haarMeasure _) (1 : ℝ) +
          indicatorConstLp (2 : ℝ≥0∞) hms (measure_ne_top haarMeasure _) (1 : ℝ)
      rw [← hU]
      have h1 : (indicatorConstLp (2 : ℝ≥0∞) hm_ins (measure_ne_top haarMeasure _) (1 : ℝ) :
          ℝ → ℝ) =ᵐ[haarMeasure]
            (⋃ k ∈ insert a s, dyadicIco J k).indicator (fun _ ↦ (1 : ℝ)) :=
        indicatorConstLp_coeFn
      have h2 : (indicatorConstLp (2 : ℝ≥0∞) (hma.union hms)
          (measure_ne_top haarMeasure _) (1 : ℝ) : ℝ → ℝ) =ᵐ[haarMeasure]
            (dyadicIco J a ∪ ⋃ k ∈ s, dyadicIco J k).indicator (fun _ ↦ (1 : ℝ)) :=
        indicatorConstLp_coeFn
      apply Lp.ext
      filter_upwards [h1, h2] with x hx1 hx2
      rw [hx1, hx2, hbi]

/-- **Completeness of the Haar Wavelet System in `L²([0, 1))`** (Wasserman, Theorem 21.13):
the orthogonal complement of the linear span of `haarBasisFun` in `Lp ℝ 2 haarMeasure` is `⊥`. -/
theorem haar_span_orthogonal_eq_bot :
    (Submodule.span ℝ (Set.range haarBasisFun))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro g hg
  have hIco_01 (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
      ∫ x in Set.Ico a b, g x ∂haarMeasure = 0 := by
    let u : Lp ℝ 2 haarMeasure :=
      indicatorConstLp (2 : ℝ≥0∞) (measurableSet_Ico : MeasurableSet (Set.Ico a b))
        (measure_ne_top haarMeasure _) (1 : ℝ)
    rw [← L2.inner_indicatorConstLp_one (measurableSet_Ico : MeasurableSet (Set.Ico a b))
      (measure_ne_top haarMeasure _) g]
    change ⟪u, g⟫ = 0
    have h_abs_le (J : ℕ) : |⟪u, g⟫| ≤ √(2 / (2 : ℝ) ^ J) * ‖g‖ := by
      have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ J := by positivity
      let k₁ : ℕ := ⌈a * (2 : ℝ) ^ J⌉₊
      let k₂ : ℕ := ⌊b * (2 : ℝ) ^ J⌋₊
      let S_J : Set ℝ := ⋃ k ∈ Finset.Ico k₁ k₂, dyadicIco J k
      have hSJ_meas : MeasurableSet S_J :=
        Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_Ico
      let u_J : Lp ℝ 2 haarMeasure :=
        indicatorConstLp (2 : ℝ≥0∞) hSJ_meas (measure_ne_top haarMeasure _) (1 : ℝ)
      have huJ_mem : u_J ∈ Submodule.span ℝ (Set.range haarBasisFun) := by
        have hsum : u_J = ∑ k ∈ Finset.Ico k₁ k₂, dyadicIndLp J k :=
          indicatorConstLp_biUnion_dyadic J (Finset.Ico k₁ k₂)
        rw [hsum]
        refine Submodule.sum_mem _ fun k hk ↦ dyadic_indicator_mem_haarSpan J k ?_
        have hk_lt : k < k₂ := (Finset.mem_Ico.mp hk).2
        have hk2_le : k₂ ≤ 2 ^ J := by
          dsimp only [k₂]
          have hle : b * (2 : ℝ) ^ J ≤ ((2 ^ J : ℕ) : ℝ) := by
            calc b * (2 : ℝ) ^ J ≤ 1 * (2 : ℝ) ^ J := by gcongr
              _ = ((2 ^ J : ℕ) : ℝ) := by norm_num
          exact (Nat.floor_mono hle).trans_eq (Nat.floor_natCast _)
        exact lt_of_lt_of_le hk_lt hk2_le
      have h_orth : ⟪u_J, g⟫ = 0 := (Submodule.mem_orthogonal _ g).mp hg u_J huJ_mem
      have hSJ_sub : S_J ⊆ Set.Ico a b := by
        intro x hx
        simp only [S_J, Set.mem_iUnion, Finset.mem_Ico, dyadicIco, Set.mem_Ico] at hx
        rcases hx with ⟨k, ⟨hk1, hk2⟩, hx1, hx2⟩
        have ha_le : a ≤ (k : ℝ) / (2 : ℝ) ^ J := by
          rw [le_div_iff₀ h2j_pos]
          exact (Nat.le_ceil (a * (2 : ℝ) ^ J)).trans (Nat.cast_le.mpr hk1)
        have hb_ge : ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ J ≤ b := by
          rw [div_le_iff₀ h2j_pos]
          have h1 : ((k + 1 : ℕ) : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast hk2
          exact h1.trans (Nat.floor_le (mul_nonneg (ha.trans hab) h2j_pos.le))
        exact ⟨ha_le.trans hx1, lt_of_lt_of_le hx2 hb_ge⟩
      have h_diff_lp :
          u - u_J = indicatorConstLp (2 : ℝ≥0∞)
            ((measurableSet_Ico : MeasurableSet (Set.Ico a b)).diff hSJ_meas)
            (measure_ne_top haarMeasure _) (1 : ℝ) := by
        have h1 : (u : ℝ → ℝ) =ᵐ[haarMeasure] (Set.Ico a b).indicator (fun _ ↦ (1 : ℝ)) :=
          indicatorConstLp_coeFn
        have h2 : (u_J : ℝ → ℝ) =ᵐ[haarMeasure] S_J.indicator (fun _ ↦ (1 : ℝ)) :=
          indicatorConstLp_coeFn
        have hdiff : (indicatorConstLp (2 : ℝ≥0∞)
            ((measurableSet_Ico : MeasurableSet (Set.Ico a b)).diff hSJ_meas)
            (measure_ne_top haarMeasure _) (1 : ℝ) : ℝ → ℝ) =ᵐ[haarMeasure]
              ((Set.Ico a b) \ S_J).indicator (fun _ ↦ (1 : ℝ)) :=
          indicatorConstLp_coeFn
        apply Lp.ext
        filter_upwards [Lp.coeFn_sub u u_J, h1, h2, hdiff] with x hsub hx1 hx2 hxdiff
        rw [hsub, Pi.sub_apply, hx1, hx2, hxdiff]
        by_cases hxab : x ∈ Set.Ico a b
        · by_cases hxS : x ∈ S_J <;> simp [hxab, hxS]
        · have hxS : x ∉ S_J := fun h ↦ hxab (hSJ_sub h)
          simp [hxab, hxS]
      have h_norm_diff : ‖u - u_J‖ = √(haarMeasure.real ((Set.Ico a b) \ S_J)) := by
        rw [h_diff_lp, norm_indicatorConstLp (by norm_num) (by norm_num)]
        simp [Real.sqrt_eq_rpow]
      have h_meas_diff : haarMeasure.real ((Set.Ico a b) \ S_J) ≤ 2 / (2 : ℝ) ^ J := by
        have hIco_sub : Set.Ico a b ⊆ Set.Ico (0 : ℝ) 1 :=
          fun x hx ↦ ⟨ha.trans hx.1, lt_of_lt_of_le hx.2 hb⟩
        have h_haar_eq (T : Set ℝ) (hT : T ⊆ Set.Ico (0 : ℝ) 1) :
            haarMeasure.real T = volume.real T := by
          rw [haarMeasure, measureReal_def, Measure.restrict_apply' measurableSet_Ico,
            Set.inter_eq_left.mpr hT, measureReal_def]
        rw [h_haar_eq _ (Set.sdiff_subset.trans hIco_sub)]
        rcases lt_or_ge k₁ k₂ with hlt | hge
        · have hsub_cov :
              (Set.Ico a b) \ S_J ⊆
                Set.Ico a ((k₁ : ℝ) / (2 : ℝ) ^ J) ∪ Set.Ico ((k₂ : ℝ) / (2 : ℝ) ^ J) b := by
            intro x ⟨hxab, hxS⟩
            by_cases hx1 : x < (k₁ : ℝ) / (2 : ℝ) ^ J
            · exact Or.inl ⟨hxab.1, hx1⟩
            · push Not at hx1
              by_cases hx2 : (k₂ : ℝ) / (2 : ℝ) ^ J ≤ x
              · exact Or.inr ⟨hx2, hxab.2⟩
              · push Not at hx2
                exfalso
                apply hxS
                let k : ℕ := ⌊x * (2 : ℝ) ^ J⌋₊
                have hx_nn : 0 ≤ x := ha.trans hxab.1
                have hk1 : k₁ ≤ k := by
                  rw [Nat.le_floor_iff (mul_nonneg hx_nn h2j_pos.le)]
                  exact (div_le_iff₀ h2j_pos).mp hx1
                have hk2 : k < k₂ := by
                  rw [Nat.floor_lt (mul_nonneg hx_nn h2j_pos.le)]
                  exact (lt_div_iff₀ h2j_pos).mp hx2
                refine Set.mem_iUnion₂.mpr ⟨k, Finset.mem_Ico.mpr ⟨hk1, hk2⟩, ?_⟩
                refine ⟨(div_le_iff₀ h2j_pos).mpr (Nat.floor_le (mul_nonneg hx_nn h2j_pos.le)),
                  (lt_div_iff₀ h2j_pos).mpr ?_⟩
                simpa only [Nat.cast_add, Nat.cast_one] using
                  Nat.lt_floor_add_one (x * (2 : ℝ) ^ J)
          have h1_le : volume.real (Set.Ico a ((k₁ : ℝ) / (2 : ℝ) ^ J)) ≤ 1 / (2 : ℝ) ^ J := by
            rw [Real.volume_real_Ico]
            refine max_le ?_ (by positivity)
            have hceil : (k₁ : ℝ) < a * (2 : ℝ) ^ J + 1 := Nat.ceil_lt_add_one (by positivity)
            rw [sub_le_iff_le_add, div_le_iff₀ h2j_pos, add_mul, one_div_mul_cancel h2j_pos.ne']
            linarith
          have h2_le : volume.real (Set.Ico ((k₂ : ℝ) / (2 : ℝ) ^ J) b) ≤ 1 / (2 : ℝ) ^ J := by
            rw [Real.volume_real_Ico]
            refine max_le ?_ (by positivity)
            have hfl : b * (2 : ℝ) ^ J < (k₂ : ℝ) + 1 := Nat.lt_floor_add_one _
            have hdiv : b - 1 / (2 : ℝ) ^ J ≤ (k₂ : ℝ) / (2 : ℝ) ^ J := by
              rw [le_div_iff₀ h2j_pos, sub_mul, one_div_mul_cancel h2j_pos.ne']
              linarith
            linarith
          have h_cov_fin :
              volume (Set.Ico a ((k₁ : ℝ) / (2 : ℝ) ^ J) ∪
                Set.Ico ((k₂ : ℝ) / (2 : ℝ) ^ J) b) ≠ ⊤ :=
            (measure_union_lt_top
              (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top)
              (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top)).ne
          calc volume.real ((Set.Ico a b) \ S_J)
              ≤ volume.real (Set.Ico a ((k₁ : ℝ) / (2 : ℝ) ^ J) ∪
                  Set.Ico ((k₂ : ℝ) / (2 : ℝ) ^ J) b) :=
                measureReal_mono hsub_cov h_cov_fin
            _ ≤ volume.real (Set.Ico a ((k₁ : ℝ) / (2 : ℝ) ^ J)) +
                  volume.real (Set.Ico ((k₂ : ℝ) / (2 : ℝ) ^ J) b) :=
                measureReal_union_le _ _
            _ ≤ 1 / (2 : ℝ) ^ J + 1 / (2 : ℝ) ^ J := add_le_add h1_le h2_le
            _ = 2 / (2 : ℝ) ^ J := by ring
        · have hfl : b * (2 : ℝ) ^ J < (k₂ : ℝ) + 1 := Nat.lt_floor_add_one _
          have hceil : (k₁ : ℝ) < a * (2 : ℝ) ^ J + 1 := Nat.ceil_lt_add_one (by positivity)
          have hk_le : (k₂ : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast hge
          have hba : b - a ≤ 2 / (2 : ℝ) ^ J := by
            rw [le_div_iff₀ h2j_pos]
            linarith
          calc volume.real ((Set.Ico a b) \ S_J)
              ≤ volume.real (Set.Ico a b) :=
                measureReal_mono Set.sdiff_subset
                  (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
            _ = b - a := Real.volume_real_Ico_of_le hab
            _ ≤ 2 / (2 : ℝ) ^ J := hba
      calc |⟪u, g⟫| = |⟪u - u_J, g⟫| := by rw [inner_sub_left, h_orth, sub_zero]
        _ ≤ ‖u - u_J‖ * ‖g‖ := abs_real_inner_le_norm (u - u_J) g
        _ = √(haarMeasure.real ((Set.Ico a b) \ S_J)) * ‖g‖ := by rw [h_norm_diff]
        _ ≤ √(2 / (2 : ℝ) ^ J) * ‖g‖ := by gcongr
    have h_lim : Tendsto (fun J : ℕ ↦ √(2 / (2 : ℝ) ^ J) * ‖g‖) atTop (𝓝 0) := by
      have hpow : Tendsto (fun J : ℕ ↦ (2 / (2 : ℝ) ^ J)) atTop (𝓝 0) := by
        have hhalf : Tendsto (fun J : ℕ ↦ (1 / 2 : ℝ) ^ J) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
        simpa [div_eq_mul_inv, inv_pow] using hhalf.const_mul (2 : ℝ)
      have hsqrt : Tendsto (fun J : ℕ ↦ √(2 / (2 : ℝ) ^ J)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, Real.sqrt_zero] using
          (Real.continuous_sqrt.tendsto 0).comp hpow
      simpa using hsqrt.mul_const ‖g‖
    have h_zero : |⟪u, g⟫| ≤ 0 := ge_of_tendsto h_lim (Eventually.of_forall h_abs_le)
    exact abs_nonpos_iff.mp h_zero
  have hIco_all (a b : ℝ) (_hab : a < b) : ∫ x in Set.Ico a b, g x ∂haarMeasure = 0 := by
    have hinter : Set.Ico a b ∩ Set.Ico (0 : ℝ) 1 = Set.Ico (max a 0) (min b 1) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Ico, max_le_iff, lt_min_iff]
      tauto
    have hinter2 : Set.Ico (max a 0) (min b 1) ∩ Set.Ico (0 : ℝ) 1 =
        Set.Ico (max a 0) (min b 1) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Ico, max_le_iff, lt_min_iff]
      tauto
    have hres : haarMeasure.restrict (Set.Ico a b) =
        haarMeasure.restrict (Set.Ico (max a 0) (min b 1)) := by
      rw [haarMeasure, Measure.restrict_restrict measurableSet_Ico,
        Measure.restrict_restrict measurableSet_Ico, hinter, hinter2]
    change ∫ x, g x ∂(haarMeasure.restrict (Set.Ico a b)) = 0
    rw [hres]
    by_cases hle : max a 0 ≤ min b 1
    · exact hIco_01 (max a 0) (min b 1) (le_max_right _ _) hle (min_le_right _ _)
    · push Not at hle
      rw [Set.Ico_eq_empty_of_le hle.le, Measure.restrict_empty, integral_zero_measure]
  have huniv : ∫ x, g x ∂haarMeasure = 0 := by
    have hres : haarMeasure.restrict (Set.Ico (0 : ℝ) 1) = haarMeasure := by
      rw [haarMeasure, Measure.restrict_restrict measurableSet_Ico, Set.inter_self]
    calc ∫ x, g x ∂haarMeasure
        = ∫ x in Set.Ico (0 : ℝ) 1, g x ∂haarMeasure := by
          rw [hres]
      _ = 0 := hIco_01 0 1 le_rfl zero_le_one le_rfl
  have hg_int : Integrable (⇑g) haarMeasure := (Lp.memLp g).integrable one_le_two
  let gp : ℝ → ℝ := fun x ↦ max (g x) 0
  let gm : ℝ → ℝ := fun x ↦ max (-(g x)) 0
  have hgp_eq : gp = fun x ↦ (g x + |g x|) / 2 := by
    ext x
    dsimp only [gp]
    rcases le_total (g x) 0 with hx | hx
    · simp only [max_eq_right hx, abs_of_nonpos hx]
      ring
    · simp only [max_eq_left hx, abs_of_nonneg hx]
      ring
  have hgm_eq : gm = fun x ↦ (-g x + |g x|) / 2 := by
    ext x
    dsimp only [gm]
    rcases le_total (-g x) 0 with hx | hx
    · simp only [max_eq_right hx, abs_of_nonneg (neg_nonpos.mp hx)]
      ring
    · simp only [max_eq_left hx, abs_of_nonpos (neg_nonneg.mp hx)]
      ring
  have hgp_int : Integrable gp haarMeasure := by
    rw [hgp_eq]
    exact (hg_int.add hg_int.abs).div_const 2
  have hgm_int : Integrable gm haarMeasure := by
    rw [hgm_eq]
    exact (hg_int.neg.add hg_int.abs).div_const 2
  have hsub_eq (x : ℝ) : gp x - gm x = g x := by
    dsimp only [gp, gm]
    rcases le_total (g x) 0 with hx | hx
    · have hnx : 0 ≤ -g x := neg_nonneg.mpr hx
      simp [max_eq_right hx, max_eq_left hnx]
    · have hnx : -g x ≤ 0 := neg_nonpos.mpr hx
      simp [max_eq_left hx, max_eq_right hnx]
  have hgp_ae : AEMeasurable (fun x ↦ ENNReal.ofReal (gp x)) haarMeasure :=
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable hgp_int.aemeasurable
  have hgm_ae : AEMeasurable (fun x ↦ ENNReal.ofReal (gm x)) haarMeasure :=
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable hgm_int.aemeasurable
  let μp : Measure ℝ := haarMeasure.withDensity (fun x ↦ ENNReal.ofReal (gp x))
  let μm : Measure ℝ := haarMeasure.withDensity (fun x ↦ ENNReal.ofReal (gm x))
  have hgp_nn : ∀ᵐ x ∂haarMeasure, 0 ≤ gp x := ae_of_all _ fun x ↦ le_max_right _ _
  have hgm_nn : ∀ᵐ x ∂haarMeasure, 0 ≤ gm x := ae_of_all _ fun x ↦ le_max_right _ _
  have hint_univ : ∫ x, gp x ∂haarMeasure = ∫ x, gm x ∂haarMeasure := by
    have hdiff : ∫ x, gp x ∂haarMeasure - ∫ x, gm x ∂haarMeasure = ∫ x, g x ∂haarMeasure := by
      rw [← integral_sub hgp_int hgm_int]
      exact integral_congr_ae (ae_of_all _ hsub_eq)
    linarith [huniv]
  have hμ_univ : μp Set.univ = μm Set.univ := by
    rw [withDensity_apply _ MeasurableSet.univ, withDensity_apply _ MeasurableSet.univ,
      setLIntegral_univ, setLIntegral_univ, ← ofReal_integral_eq_lintegral_ofReal hgp_int hgp_nn,
      ← ofReal_integral_eq_lintegral_ofReal hgm_int hgm_nn, hint_univ]
  have _ : IsFiniteMeasure μp := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hgp_int hgp_nn]
    exact ENNReal.ofReal_lt_top
  have hμ_Ico : ∀ ⦃a b : ℝ⦄, a < b → μp (Set.Ico a b) = μm (Set.Ico a b) := by
    intro a b hab
    have hint_Ico : ∫ x in Set.Ico a b, gp x ∂haarMeasure =
        ∫ x in Set.Ico a b, gm x ∂haarMeasure := by
      have hdiff : ∫ x in Set.Ico a b, gp x ∂haarMeasure -
          ∫ x in Set.Ico a b, gm x ∂haarMeasure = ∫ x in Set.Ico a b, g x ∂haarMeasure := by
        rw [← integral_sub hgp_int.integrableOn hgm_int.integrableOn]
        exact integral_congr_ae (ae_of_all _ hsub_eq)
      linarith [hIco_all a b hab]
    rw [withDensity_apply _ measurableSet_Ico, withDensity_apply _ measurableSet_Ico,
      ← ofReal_integral_eq_lintegral_ofReal hgp_int.integrableOn
        (ae_of_all _ fun x ↦ le_max_right _ _),
      ← ofReal_integral_eq_lintegral_ofReal hgm_int.integrableOn
        (ae_of_all _ fun x ↦ le_max_right _ _),
      hint_Ico]
  have hμ_eq : μp = μm := Measure.ext_of_Ico_finite μp μm hμ_univ hμ_Ico
  have hdens_eq :
      (fun x ↦ ENNReal.ofReal (gp x)) =ᵐ[haarMeasure] fun x ↦ ENNReal.ofReal (gm x) :=
    (withDensity_eq_iff_of_sigmaFinite hgp_ae hgm_ae).mp hμ_eq
  apply Lp.ext
  filter_upwards [hdens_eq, Lp.coeFn_zero ℝ 2 haarMeasure] with x hx hz
  have hgp_eq_gm : gp x = gm x :=
    (ENNReal.ofReal_eq_ofReal_iff (le_max_right _ _) (le_max_right _ _)).mp hx
  have hg0 : g x = 0 := by rw [← hsub_eq x, hgp_eq_gm, sub_self]
  rw [hg0, hz, Pi.zero_apply]

/-- **Haar Wavelet Hilbert Basis for `L²([0, 1))`** (Wasserman, Theorem 21.13). -/
noncomputable def haarHilbertBasis : HilbertBasis HaarIndex ℝ (Lp ℝ 2 haarMeasure) :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_haarBasisFun haar_span_orthogonal_eq_bot

/-- **Density of the Haar Wavelet Span in `L²([0, 1))`** (Wasserman, Theorem 21.13). -/
theorem haar_dense_span :
    (Submodule.span ℝ (Set.range haarBasisFun)).topologicalClosure = ⊤ := by
  simpa only [haarHilbertBasis, HilbertBasis.coe_mkOfOrthogonalEqBot] using
    haarHilbertBasis.dense_span

/-- **Parseval's Identity for the Haar Wavelet Basis on `L²([0, 1))`**
(Wasserman, Theorem 21.13). -/
theorem haar_parseval (f : Lp ℝ 2 haarMeasure) :
    HasSum (fun idx : HaarIndex ↦ ‖⟪haarHilbertBasis idx, f⟫‖ ^ 2) (‖f‖ ^ 2) :=
  haarHilbertBasis.hasSum_norm_inner_sq f

/-- **`L²([0, 1))` Haar Wavelet Expansion** (Wasserman, Theorem 21.13). -/
theorem haar_hasSum_expansion (f : Lp ℝ 2 haarMeasure) :
    HasSum (fun idx : HaarIndex ↦ ⟪haarHilbertBasis idx, f⟫ • haarHilbertBasis idx) f := by
  simpa only [HilbertBasis.repr_apply_apply] using haarHilbertBasis.hasSum_repr f

end HaarWavelets

section WaveletThresholding

/-- **Donoho–Johnstone Universal Threshold** `λ_n = σ √(2 log n)` (Wasserman, Theorem 21.15). -/
noncomputable def universalThreshold (n : ℕ) (σ : ℝ) : ℝ :=
  σ * √(2 * Real.log n)

/-- **Two-Sided Standard Gaussian Mills' Ratio Tail Bound** (Wasserman, Theorem 21.15):
For any `0 < r`,
`P(|Z| > r) < √(2 / π) * r⁻¹ * exp(-r^2 / 2)` for `Z ~ N(0, 1)`. -/
theorem gaussianReal_abs_gt_lt {r : ℝ} (hr : 0 < r) :
    (gaussianReal 0 1).real {x : ℝ | r < |x|} <
      √(2 / Real.pi) * r⁻¹ * Real.exp (-r ^ 2 / 2) := by
  have h_split : {x : ℝ | r < |x|} = Set.Iio (-r) ∪ Set.Ioi r := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iio, Set.mem_Ioi, lt_abs]
    constructor
    · rintro (h | h)
      · exact Or.inr h
      · exact Or.inl (by linarith)
    · rintro (h | h)
      · exact Or.inr (by linarith)
      · exact Or.inl h
  have h_disj : Disjoint (Set.Iio (-r)) (Set.Ioi r) :=
    Set.disjoint_iff.mpr fun _ ⟨h1, h2⟩ ↦ by linarith [Set.mem_Iio.mp h1, Set.mem_Ioi.mp h2]
  have h_symm : (gaussianReal 0 1).real (Set.Iio (-r)) = (gaussianReal 0 1).real (Set.Ioi r) := by
    have hmap : (gaussianReal 0 1).map (fun x : ℝ ↦ (-1 : ℝ) * x) = gaussianReal 0 1 := by
      rw [gaussianReal_map_const_mul, mul_zero]
      refine congrArg (gaussianReal 0) (NNReal.eq ?_)
      norm_num
    have hpre : (fun x : ℝ ↦ (-1 : ℝ) * x) ⁻¹' (Set.Ioi r) = Set.Iio (-r) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio]
      constructor <;> intro h <;> linarith
    have h_map_apply :
        ((gaussianReal 0 1).map (fun x : ℝ ↦ (-1 : ℝ) * x)) (Set.Ioi r) =
          (gaussianReal 0 1) ((fun x : ℝ ↦ (-1 : ℝ) * x) ⁻¹' (Set.Ioi r)) :=
      Measure.map_apply_of_aemeasurable (by fun_prop) measurableSet_Ioi
    calc (gaussianReal 0 1).real (Set.Iio (-r))
        = (gaussianReal 0 1).real ((fun x : ℝ ↦ (-1 : ℝ) * x) ⁻¹' (Set.Ioi r)) := by rw [hpre]
      _ = ((gaussianReal 0 1).map (fun x : ℝ ↦ (-1 : ℝ) * x)).real (Set.Ioi r) := by
          rw [measureReal_def, ← h_map_apply, ← measureReal_def]
      _ = (gaussianReal 0 1).real (Set.Ioi r) := by rw [hmap]
  have h_upper :
      (gaussianReal 0 1).real (Set.Ioi r) < gaussianPDFReal 0 1 r / r := by
    rw [TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 one_ne_zero r, zero_sub,
      NNReal.coe_one, Real.sqrt_one, div_one, TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
    exact TauCeti.Probability.one_sub_cdf_gaussianReal_lt_gaussianPDFReal_div hr
  have h_union :
      (gaussianReal 0 1).real {x : ℝ | r < |x|} = 2 * (gaussianReal 0 1).real (Set.Ioi r) := by
    rw [h_split, measureReal_union h_disj measurableSet_Ioi, h_symm, two_mul]
  have h_rhs :
      2 * (gaussianPDFReal 0 1 r / r) = √(2 / Real.pi) * r⁻¹ * Real.exp (-r ^ 2 / 2) := by
    rw [gaussianPDFReal_def]
    dsimp only
    simp only [NNReal.coe_one, mul_one, sub_zero]
    have h2pi_pos : 0 < √(2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    have h_const : 2 * (√(2 * Real.pi))⁻¹ = √(2 / Real.pi) := by
      have h1 : 2 * (√(2 * Real.pi))⁻¹ = √(2 ^ 2 / (2 * Real.pi)) := by
        rw [Real.sqrt_div (by positivity), Real.sqrt_sq zero_le_two, div_eq_mul_inv]
      have h2 : (2 : ℝ) ^ 2 / (2 * Real.pi) = 2 / Real.pi := by
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        field_simp [hpi]
      rw [h1, h2]
    rw [← h_const]
    ring
  rw [h_union, ← h_rhs]
  exact mul_lt_mul_of_pos_left h_upper two_pos

/-- **Universal Thresholding Zeroes Pure Gaussian Noise** (Wasserman, Theorem 21.15):
1. For any `n ≥ 2`, `0 < σ`, and standard normal variables `Z_0, ..., Z_{n-1} ~ N(0, 1)`:
   `P(∃ i < n, |σ Z_i| > σ √(2 log n)) ≤ √(2 / π) / √(2 log n)`.
2. Consequently, for any sequence of models `(P_n, Z_n)` with `Z_{n, i} ~ N(0, 1)`:
   `P_n(∃ i < n, |σ Z_{n, i}| > universalThreshold n σ) → 0` as `n → ∞`. -/
theorem universal_threshold_zeroes_noise_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (hn : 2 ≤ n) {σ : ℝ} (hσ : 0 < σ)
    (Z : Fin n → Ω → ℝ) (hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P) :
    P.real {ω | ∃ i : Fin n, universalThreshold n σ < |σ * Z i ω|} ≤
      √(2 / Real.pi) / √(2 * Real.log n) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast lt_of_lt_of_le (by norm_num) hn
  have h1n : (1 : ℝ) < n := by exact_mod_cast lt_of_lt_of_le (by norm_num) hn
  have hlog : 0 < Real.log n := Real.log_pos h1n
  set r : ℝ := √(2 * Real.log n)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hexp_eq : Real.exp (-r ^ 2 / 2) = (n : ℝ)⁻¹ := by
    have hr2 : r ^ 2 = 2 * Real.log n := Real.sq_sqrt (by positivity)
    rw [hr2, show -(2 * Real.log n) / 2 = -Real.log n by ring, Real.exp_neg,
      Real.exp_log hn_pos]
  have h_event :
      {ω | ∃ i : Fin n, universalThreshold n σ < |σ * Z i ω|} =
        ⋃ i : Fin n, Z i ⁻¹' {x : ℝ | r < |x|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage, universalThreshold,
      abs_mul, abs_of_pos hσ]
    refine exists_congr fun i ↦ ?_
    exact ⟨fun h ↦ lt_of_mul_lt_mul_left h hσ.le, fun h ↦ mul_lt_mul_of_pos_left h hσ⟩
  have h_term (i : Fin n) :
      P.real (Z i ⁻¹' {x : ℝ | r < |x|}) ≤ √(2 / Real.pi) * r⁻¹ * (n : ℝ)⁻¹ := by
    have hmeas : MeasurableSet {x : ℝ | r < |x|} :=
      measurableSet_lt measurable_const continuous_abs.measurable
    rw [measureReal_def, ← Measure.map_apply_of_aemeasurable (hZ i).aemeasurable hmeas,
      (hZ i).map_eq, ← measureReal_def]
    exact (gaussianReal_abs_gt_lt hr_pos).le.trans_eq (by rw [hexp_eq])
  rw [h_event]
  calc P.real (⋃ i : Fin n, Z i ⁻¹' {x : ℝ | r < |x|})
      ≤ ∑ i : Fin n, P.real (Z i ⁻¹' {x : ℝ | r < |x|}) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _i : Fin n, √(2 / Real.pi) * r⁻¹ * (n : ℝ)⁻¹ :=
        Finset.sum_le_sum fun i _ ↦ h_term i
    _ = √(2 / Real.pi) / r := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        field_simp [hn_pos.ne', hr_pos.ne']

/-- Asymptotic statement of **Universal Thresholding Zeroes Pure Gaussian Noise**
(Wasserman, Theorem 21.15):
For `0 < σ` and marginal standard normal noise coordinates `Z_n i ~ N(0, 1)` under `P_n`,
`P_n(∃ i < n, |σ Z_{n, i}| > σ √(2 log n)) → 0` as `n → ∞`. -/
theorem universal_threshold_zeroes_noise {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)] {σ : ℝ} (hσ : 0 < σ)
    (Z : ∀ n, Fin n → Ω n → ℝ)
    (hZ : ∀ n (i : Fin n), HasLaw (Z n i) (gaussianReal 0 1) (P n)) :
    Tendsto (fun n : ℕ ↦ (P n).real {ω | ∃ i : Fin n, universalThreshold n σ < |σ * Z n i ω|})
      Filter.atTop (𝓝 0) := by
  have h_lim : Tendsto (fun n : ℕ ↦ √(2 / Real.pi) / √(2 * Real.log n)) Filter.atTop (𝓝 0) := by
    have hlog : Tendsto (fun n : ℕ ↦ Real.log n) Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have h2log : Tendsto (fun n : ℕ ↦ 2 * Real.log n) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop two_pos hlog
    have hsqrt : Tendsto (fun n : ℕ ↦ √(2 * Real.log n)) Filter.atTop Filter.atTop :=
      Real.tendsto_sqrt_atTop.comp h2log
    exact tendsto_const_nhds.div_atTop hsqrt
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_lim
    (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  rw [Filter.eventually_atTop]
  exact ⟨2, fun n hn ↦ universal_threshold_zeroes_noise_bound hn hσ (Z n) (hZ n)⟩

/-- **Hard Thresholding Operator** `η_λ(x) = x · 1_{|x| > λ}` (Wasserman, §21.4). -/
noncomputable def hardThreshold (lam x : ℝ) : ℝ :=
  if |x| ≤ lam then 0 else x

/-- **Soft Thresholding Operator** `η_λ(x) = sgn(x) (|x| - λ)_+` (Wasserman, §21.4). -/
noncomputable def softThreshold (lam x : ℝ) : ℝ :=
  if |x| ≤ lam then 0 else if 0 ≤ x then x - lam else x + lam

/-- **Universal Thresholding Zeroes Pure Gaussian Noise (Thresholding Corollary)**
(Wasserman, Theorem 21.15):
For `0 < σ` and marginal standard normal noise coordinates `Z_n i ~ N(0, 1)` under `P_n`, both
the hard-thresholded and soft-thresholded noise vectors vanish identically with probability
converging to `1` as `n → ∞`. -/
theorem universal_threshold_hard_soft_zeroes_noise {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    {σ : ℝ} (hσ : 0 < σ) (Z : ∀ n, Fin n → Ω n → ℝ)
    (hZ : ∀ n (i : Fin n), HasLaw (Z n i) (gaussianReal 0 1) (P n)) :
    Tendsto
        (fun n : ℕ ↦ (P n).real
          {ω | ∀ i : Fin n, hardThreshold (universalThreshold n σ) (σ * Z n i ω) = 0})
        Filter.atTop (𝓝 1) ∧
      Tendsto
        (fun n : ℕ ↦ (P n).real
          {ω | ∀ i : Fin n, softThreshold (universalThreshold n σ) (σ * Z n i ω) = 0})
        Filter.atTop (𝓝 1) := by
  have hzero := universal_threshold_zeroes_noise P hσ Z hZ
  have h_le_eq (n : ℕ) :
      {ω | ∀ i : Fin n, |σ * Z n i ω| ≤ universalThreshold n σ} =
        ({ω | ∃ i : Fin n, universalThreshold n σ < |σ * Z n i ω|})ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_exists, not_lt]
  have h_hard_eq (n : ℕ) :
      {ω | ∀ i : Fin n, hardThreshold (universalThreshold n σ) (σ * Z n i ω) = 0} =
        {ω | ∀ i : Fin n, |σ * Z n i ω| ≤ universalThreshold n σ} := by
    ext ω
    simp only [Set.mem_ofPred_eq, hardThreshold]
    refine forall_congr' fun i ↦ ?_
    split_ifs with h
    · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
    · constructor
      · intro hx
        rw [hx, abs_zero] at h
        exact absurd (mul_nonneg hσ.le (Real.sqrt_nonneg _)) h
      · intro hle
        exact absurd hle h
  have h_soft_eq (n : ℕ) :
      {ω | ∀ i : Fin n, softThreshold (universalThreshold n σ) (σ * Z n i ω) = 0} =
        {ω | ∀ i : Fin n, |σ * Z n i ω| ≤ universalThreshold n σ} := by
    ext ω
    simp only [Set.mem_ofPred_eq, softThreshold]
    refine forall_congr' fun i ↦ ?_
    split_ifs with h hpos
    · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
    · constructor
      · intro hx
        have hnn : 0 ≤ universalThreshold n σ := mul_nonneg hσ.le (Real.sqrt_nonneg _)
        have heq : σ * Z n i ω = universalThreshold n σ := by linarith
        have habs : |σ * Z n i ω| = universalThreshold n σ := by
          rw [heq, abs_of_nonneg hnn]
        exact absurd habs.le h
      · intro hle
        exact absurd hle h
    · constructor
      · intro hx
        have hnn : 0 ≤ universalThreshold n σ := mul_nonneg hσ.le (Real.sqrt_nonneg _)
        have heq : σ * Z n i ω = -universalThreshold n σ := by linarith
        have habs : |σ * Z n i ω| = universalThreshold n σ := by
          rw [heq, abs_neg, abs_of_nonneg hnn]
        exact absurd habs.le h
      · intro hle
        exact absurd hle h
  have h_null (n : ℕ) :
      NullMeasurableSet {ω | ∃ i : Fin n, universalThreshold n σ < |σ * Z n i ω|} (P n) := by
    have hi (i : Fin n) :
        NullMeasurableSet {ω | universalThreshold n σ < |σ * Z n i ω|} (P n) := by
      have hae : AEMeasurable (fun ω ↦ |σ * Z n i ω|) (P n) :=
        continuous_abs.measurable.comp_aemeasurable ((hZ n i).aemeasurable.const_mul σ)
      exact hae.nullMeasurable measurableSet_Ioi
    simpa [Set.ofPred_exists] using NullMeasurableSet.iUnion hi
  have h_prob (n : ℕ) :
      (P n).real {ω | ∀ i : Fin n, |σ * Z n i ω| ≤ universalThreshold n σ} =
        1 - (P n).real {ω | ∃ i : Fin n, universalThreshold n σ < |σ * Z n i ω|} := by
    rw [h_le_eq n, measureReal_def, measureReal_def,
      measure_compl₀ (h_null n) (measure_ne_top (P n) _),
      ENNReal.toReal_sub_of_le (measure_mono (Set.subset_univ _)) (measure_ne_top (P n) _),
      measure_univ, ENNReal.toReal_one]
  have h_lim_le :
      Tendsto (fun n : ℕ ↦ (P n).real {ω | ∀ i : Fin n, |σ * Z n i ω| ≤ universalThreshold n σ})
        Filter.atTop (𝓝 1) := by
    simp_rw [h_prob]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hzero
  exact ⟨by simpa only [h_hard_eq] using h_lim_le, by simpa only [h_soft_eq] using h_lim_le⟩

end WaveletThresholding

end AllOfStatistics.Ch21
