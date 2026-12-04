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
public import AllOfStatistics.Ch14_Multivariate
public import Mathlib.MeasureTheory.Integral.Prod
public import TauCeti.Probability.Distributions.Chi.Gaussian
public import TauCeti.Probability.Distributions.Gaussian.Affine
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import TauCeti.Probability.Distributions.Gaussian.PDF
public import TauCeti.Probability.Quantile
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
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Probability.CentralLimitTheorem.Lindeberg
import TauCeti.Probability.CentralLimitTheorem.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Isotropic
import TauCeti.Probability.StrongLaw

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
open scoped ENNReal NNReal ProbabilityTheory RealInnerProductSpace Topology Matrix

namespace AllOfStatistics.Ch21

section SimultaneousBandHelpers

/-- **Generalized Cauchy–Schwarz Inequality for Positive Definite Matrices**:
if `S : Matrix (Fin k) (Fin k) ℝ` is positive definite, then
`|v ⬝ᵥ u| ≤ √(v ⬝ᵥ (S⁻¹ *ᵥ v)) * √(u ⬝ᵥ (S *ᵥ u))`. -/
theorem abs_dotProduct_le_sqrt_quadForm_posDef {k : ℕ} {S : Matrix (Fin k) (Fin k) ℝ}
    (hS : S.PosDef) (v u : Fin k → ℝ) :
    |v ⬝ᵥ u| ≤ √(v ⬝ᵥ (S⁻¹ *ᵥ v)) * √(u ⬝ᵥ (S *ᵥ u)) := by
  have hS_inv : S⁻¹.PosDef := hS.inv
  have hvv : 0 ≤ v ⬝ᵥ (S⁻¹ *ᵥ v) := hS_inv.posSemidef.dotProduct_mulVec_nonneg v
  by_cases hu : u = 0
  · subst hu
    simp
  · have ha_pos : 0 < u ⬝ᵥ (S *ᵥ u) := hS.dotProduct_mulVec_pos hu
    let Su : Fin k → ℝ := S *ᵥ u
    let t : ℝ := (v ⬝ᵥ u) / (u ⬝ᵥ Su)
    have hmul_inv : S⁻¹ * S = 1 :=
      Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hS.det_pos.ne')
    have hinvSu : S⁻¹ *ᵥ Su = u := by
      dsimp only [Su]
      rw [Matrix.mulVec_mulVec, hmul_inv, Matrix.one_mulVec]
    have hS_sym : Sᵀ = S := by simpa using hS.isHermitian.eq
    have hSu_invv : Su ⬝ᵥ (S⁻¹ *ᵥ v) = v ⬝ᵥ u := by
      calc Su ⬝ᵥ (S⁻¹ *ᵥ v) = (S *ᵥ u) ⬝ᵥ (S⁻¹ *ᵥ v) := rfl
        _ = (u ᵥ* Sᵀ) ⬝ᵥ (S⁻¹ *ᵥ v) := by rw [← Matrix.vecMul_transpose]
        _ = u ⬝ᵥ (Sᵀ *ᵥ (S⁻¹ *ᵥ v)) :=
            (Matrix.dotProduct_mulVec u Sᵀ (S⁻¹ *ᵥ v)).symm
        _ = u ⬝ᵥ (S *ᵥ (S⁻¹ *ᵥ v)) := by rw [hS_sym]
        _ = u ⬝ᵥ ((S * S⁻¹) *ᵥ v) := by rw [Matrix.mulVec_mulVec]
        _ = u ⬝ᵥ (1 *ᵥ v) := by
            rw [Matrix.mul_nonsing_inv S (isUnit_iff_ne_zero.mpr hS.det_pos.ne')]
        _ = u ⬝ᵥ v := by rw [Matrix.one_mulVec]
        _ = v ⬝ᵥ u := dotProduct_comm u v
    have hq_nn : 0 ≤ (v - t • Su) ⬝ᵥ (S⁻¹ *ᵥ (v - t • Su)) :=
      hS_inv.posSemidef.dotProduct_mulVec_nonneg _
    have hexpand :
        (v - t • Su) ⬝ᵥ (S⁻¹ *ᵥ (v - t • Su)) =
          v ⬝ᵥ (S⁻¹ *ᵥ v) - 2 * t * (v ⬝ᵥ u) + t ^ 2 * (u ⬝ᵥ Su) := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hinvSu, sub_dotProduct, dotProduct_sub,
        dotProduct_sub, smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct,
        hSu_invv, dotProduct_comm v u, dotProduct_comm Su u]
      dsimp only [Su]
      ring
    have hdisc : (v ⬝ᵥ u) ^ 2 ≤ (v ⬝ᵥ (S⁻¹ *ᵥ v)) * (u ⬝ᵥ Su) := by
      rw [hexpand] at hq_nn
      have hsimp :
          v ⬝ᵥ (S⁻¹ *ᵥ v) - 2 * t * (v ⬝ᵥ u) + t ^ 2 * (u ⬝ᵥ Su) =
            v ⬝ᵥ (S⁻¹ *ᵥ v) - (v ⬝ᵥ u) ^ 2 / (u ⬝ᵥ Su) := by
        dsimp only [t]
        field_simp [ha_pos.ne']
        ring
      rw [hsimp, sub_nonneg, div_le_iff₀ ha_pos] at hq_nn
      exact hq_nn
    calc |v ⬝ᵥ u| = √((v ⬝ᵥ u) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ √((v ⬝ᵥ (S⁻¹ *ᵥ v)) * (u ⬝ᵥ Su)) := Real.sqrt_le_sqrt hdisc
      _ = √(v ⬝ᵥ (S⁻¹ *ᵥ v)) * √(u ⬝ᵥ (S *ᵥ u)) := Real.sqrt_mul hvv _

private lemma chiSquaredMeasure_quantile_pos {k : ℝ} (hk : 0 < k) {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    0 < (TauCeti.Probability.chiSquaredMeasure k).quantile (1 - α) := by
  have : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure k) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hk.le
  have hcdf0 : ProbabilityTheory.cdf (TauCeti.Probability.chiSquaredMeasure k) 0 = 0 := by
    rw [ProbabilityTheory.cdf_eq_real, measureReal_eq_zero_iff]
    have hae := ae_iff.mp (TauCeti.Probability.ae_pos_chiSquaredMeasure hk)
    simpa only [Set.Iic_def, not_lt] using hae
  exact (Measure.lt_quantile_iff _ (by linarith [hα.2]) (by linarith [hα.1])).mpr
    (by rw [hcdf0]; linarith [hα.2])

private lemma measureReal_chiSquaredMeasure_Iic_quantile {k : ℝ} (hk : 0 < k) {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    (TauCeti.Probability.chiSquaredMeasure k).real
        (Set.Iic ((TauCeti.Probability.chiSquaredMeasure k).quantile (1 - α))) = 1 - α := by
  have : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure k) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hk.le
  have : NullSingletonClass (TauCeti.Probability.chiSquaredMeasure k) :=
    TauCeti.Probability.nullSingletonClass_chiSquaredMeasure hk
  rw [← ProbabilityTheory.cdf_eq_real,
    Measure.cdf_quantile_of_noAtoms _ (by linarith [hα.2]) (by linarith [hα.1])]

private lemma tendstoInDistribution_of_hasLaw_eq {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂]
    {ν : Measure ℝ} {Q : ∀ n, Ω n → ℝ} {Z : Ω₁ → ℝ} {W : Ω₂ → ℝ}
    (hQ : TendstoInDistribution Q atTop Z P μ₁) (hZ : HasLaw Z ν μ₁)
    (hW : HasLaw W ν μ₂) :
    TendstoInDistribution Q atTop W P μ₂ := by
  refine ⟨hQ.forall_aemeasurable, hW.aemeasurable, ?_⟩
  have heq : (⟨μ₂.map W, inferInstance⟩ : ProbabilityMeasure ℝ) =
      ⟨μ₁.map Z, inferInstance⟩ := by
    ext s hs
    simp [hW.map_eq, hZ.map_eq]
  rw [heq]
  exact hQ.tendsto

private lemma tendsto_measureReal_Iic_chiSquared {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {Q : ∀ n, Ω n → ℝ} {W : Ω' → ℝ} {k : ℝ} (hk : 0 < k)
    (hQ : TendstoInDistribution Q atTop W P μ')
    (hW : HasLaw W (TauCeti.Probability.chiSquaredMeasure k) μ') (x : ℝ) :
    Tendsto (fun n ↦ (P n).real {ω | Q n ω ≤ x}) atTop
      (𝓝 ((TauCeti.Probability.chiSquaredMeasure k).real (Set.Iic x))) := by
  have hfront : (μ'.map W) (frontier (Set.Iic x)) = 0 := by
    rw [hW.map_eq, frontier_Iic]
    exact TauCeti.Probability.chiSquaredMeasure_singleton hk x
  have hlim := MeasureTheory.ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    hQ.tendsto hfront
  have hreal := (ENNReal.tendsto_toReal (measure_ne_top (μ'.map W) (Set.Iic x))).comp hlim
  have hmass : ((μ'.map W) (Set.Iic x)).toReal =
      (TauCeti.Probability.chiSquaredMeasure k).real (Set.Iic x) := by
    rw [← measureReal_def, hW.map_eq]
  rw [hmass] at hreal
  refine hreal.congr fun n ↦ ?_
  change ((P n).map (Q n)).real (Set.Iic x) = (P n).real {ω | Q n ω ≤ x}
  rw [measureReal_def, Measure.map_apply_of_aemeasurable (hQ.forall_aemeasurable n)
    measurableSet_Iic]
  rfl

private lemma tendsto_measureReal_Iic_chiSquared_quantile {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {Q : ∀ n, Ω n → ℝ} {W : Ω' → ℝ} {k : ℝ} (hk : 0 < k)
    (hQ : TendstoInDistribution Q atTop W P μ')
    (hW : HasLaw W (TauCeti.Probability.chiSquaredMeasure k) μ')
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n ↦ (P n).real
        {ω | Q n ω ≤ (TauCeti.Probability.chiSquaredMeasure k).quantile (1 - α)})
      atTop (𝓝 (1 - α)) := by
  have h := tendsto_measureReal_Iic_chiSquared hk hQ hW
    ((TauCeti.Probability.chiSquaredMeasure k).quantile (1 - α))
  rwa [measureReal_chiSquaredMeasure_Iic_quantile hk hα] at h

end SimultaneousBandHelpers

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

/-- **Multivariate Asymptotic Normality of Orthogonal Series Density Coefficients**
(Wasserman, §21.2 / Theorem 21.6):
For i.i.d. draws `X : ℕ → Ω → α_sp` from `ν` with density `f` wrt `μ_base`, truncation
`0 < J`, and measurable `φ j ∈ L²(ν)` (`j < J`), letting
`Σ_{jk} = cov_ν(φ_j, φ_k)`, the centered scaled coefficient vector
`√n (β̂_n - β)` converges in distribution to `N(0, Σ)`. -/
theorem seriesDensity_coeff_vec_clt {Ω α_sp : Type*} [MeasurableSpace Ω] [MeasurableSpace α_sp]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ_base ν : Measure α_sp} {f : α_sp → ℝ}
    {φ : ℕ → α_sp → ℝ} {X : ℕ → Ω → α_sp}
    (hX_meas : ∀ i, Measurable (X i)) (hX_law : ∀ i, P.map (X i) = ν)
    (hX_indep : iIndepFun X P) (hf : TauCeti.HasDensity ν μ_base f) (J : ℕ)
    (hφ_meas : ∀ j ∈ Finset.range J, Measurable (φ j))
    (hφ_L2_nu : ∀ j ∈ Finset.range J, MemLp (φ j) 2 ν) :
    let covMat : Matrix (Fin J) (Fin J) ℝ := Matrix.of fun j k ↦ cov[φ j.val, φ k.val; ν]
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ WithLp.toLp 2 fun j : Fin J ↦
        √(n : ℝ) * (seriesDensityCoeff φ (fun i : Fin n ↦ X i ω) j.val -
          seriesDensityTrueCoeff μ_base φ f j.val))
      Filter.atTop (id : EuclideanSpace ℝ (Fin J) → EuclideanSpace ℝ (Fin J))
      (fun _ ↦ P) (multivariateGaussian 0 covMat) := by
  intro covMat
  have hprob_nu : IsProbabilityMeasure ν := by
    have hmap : IsProbabilityMeasure (P.map (X 0)) := inferInstance
    rwa [hX_law 0] at hmap
  let s : α_sp → EuclideanSpace ℝ (Fin J) :=
    fun x ↦ WithLp.toLp 2 (fun j : Fin J ↦ φ j.val x)
  have hs_meas : Measurable s :=
    (PiLp.continuous_toLp 2 (fun _ : Fin J ↦ ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun j ↦ hφ_meas j.val (Finset.mem_range.mpr j.isLt))
  have hs_L2_nu : MemLp s 2 ν := by
    have hsum_mem : MemLp (fun x ↦ ∑ j : Fin J, |φ j.val x|) 2 ν := by
      have heq :
          (fun x ↦ ∑ j : Fin J, |φ j.val x|) = ∑ j : Fin J, fun x ↦ |φ j.val x| := by
        ext x; simp
      rw [heq]
      exact memLp_finsetSum' Finset.univ fun j _ ↦
        (hφ_L2_nu j.val (Finset.mem_range.mpr j.isLt)).abs
    refine hsum_mem.mono hs_meas.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    have hsq_le : ‖s x‖ ^ 2 ≤ (∑ j : Fin J, |φ j.val x|) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [s, Real.norm_eq_abs, sq_abs]
      calc ∑ j : Fin J, φ j.val x ^ 2 = ∑ j : Fin J, |φ j.val x| ^ 2 := by
            refine Finset.sum_congr rfl fun j _ ↦ (sq_abs _).symm
        _ ≤ (∑ j : Fin J, |φ j.val x|) ^ 2 :=
            Finset.sum_sq_le_sq_sum_of_nonneg fun j _ ↦ abs_nonneg _
    have hnorm_sum : ‖∑ j : Fin J, |φ j.val x|‖ = ∑ j : Fin J, |φ j.val x| :=
      Real.norm_of_nonneg (Finset.sum_nonneg fun j _ ↦ abs_nonneg _)
    rw [hnorm_sum, ← Real.sqrt_sq (norm_nonneg (s x)),
      ← Real.sqrt_sq (Finset.sum_nonneg fun j _ ↦ abs_nonneg (φ j.val x))]
    exact Real.sqrt_le_sqrt hsq_le
  let Y : ℕ → Ω → EuclideanSpace ℝ (Fin J) := fun k ω ↦ s (X k ω)
  have hY_mem : MemLp (Y 0) 2 P := by
    change MemLp (s ∘ X 0) 2 P
    rw [← memLp_map_measure_iff hs_meas.aestronglyMeasurable (hX_meas 0).aemeasurable, hX_law 0]
    exact hs_L2_nu
  have hY_indep : iIndepFun Y P := hX_indep.comp (fun _ ↦ s) (fun _ ↦ hs_meas)
  have hY_ident (k : ℕ) : IdentDistrib (Y k) (Y 0) P P := by
    refine ⟨(hs_meas.comp (hX_meas k)).aemeasurable,
      (hs_meas.comp (hX_meas 0)).aemeasurable, ?_⟩
    change P.map (s ∘ X k) = P.map (s ∘ X 0)
    rw [← Measure.map_map hs_meas (hX_meas k), ← Measure.map_map hs_meas (hX_meas 0),
      hX_law k, hX_law 0]
  have hcov : TauCeti.covMatrix (P.map (Y 0)) = covMat := by
    ext j k
    rw [TauCeti.covMatrix_apply]
    change cov[fun z : EuclideanSpace ℝ (Fin J) ↦ z j,
        fun z : EuclideanSpace ℝ (Fin J) ↦ z k; P.map (s ∘ X 0)] =
      cov[φ j.val, φ k.val; ν]
    rw [← Measure.map_map hs_meas (hX_meas 0), hX_law 0,
      ProbabilityTheory.covariance_map_fun (by fun_prop) (by fun_prop) hs_meas.aemeasurable]
  have hmean :
      P[Y 0] = WithLp.toLp 2 (fun j : Fin J ↦ seriesDensityTrueCoeff μ_base φ f j.val) := by
    ext j
    rw [eval_integral_piLp (q := 2) (hY_mem.integrable one_le_two).eval_piLp j]
    have h1 : P[fun ω ↦ Y 0 ω j] = ∫ x, φ j.val x ∂ν := by
      change P[fun ω ↦ φ j.val (X 0 ω)] = ∫ x, φ j.val x ∂ν
      rw [← integral_map (hX_meas 0).aemeasurable
        (hφ_meas j.val (Finset.mem_range.mpr j.isLt)).aestronglyMeasurable, hX_law 0]
    rw [h1, hf.integral_mul_eq (φ j.val)]
    rfl
  have hZ : HasLaw (id : EuclideanSpace ℝ (Fin J) → EuclideanSpace ℝ (Fin J))
      (multivariateGaussian 0 (TauCeti.covMatrix (P.map (Y 0))))
      (multivariateGaussian 0 covMat) := by
    rw [hcov]
    exact ⟨aemeasurable_id, Measure.map_id⟩
  have hclt := AllOfStatistics.Ch05.multivariate_central_limit_theorem hY_mem hY_indep hY_ident hZ
  refine hclt.congr (fun n ↦ ?_) Filter.EventuallyEq.rfl
  by_cases hn : n = 0
  · subst hn
    exact .of_forall fun ω ↦ by ext j; simp
  · refine .of_forall fun ω ↦ ?_
    ext j
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, seriesDensityCoeff, hmean]
    have hsum_j :
        (WithLp.ofLp (∑ k ∈ Finset.range n, Y k ω)) j =
          ∑ k ∈ Finset.range n, φ j.val (X k ω) := by
      have h1 :
          WithLp.ofLp (∑ k ∈ Finset.range n, Y k ω) =
            ∑ k ∈ Finset.range n, WithLp.ofLp (Y k ω) := by
        induction Finset.range n using Finset.induction_on with
        | empty => rfl
        | insert a s ha ih => simp [Finset.sum_insert ha, ih]
      rw [h1, Finset.sum_apply]
    have hfin : ∑ i : Fin n, φ j.val (X i ω) = ∑ k ∈ Finset.range n, φ j.val (X k ω) :=
      Fin.sum_univ_eq_sum_range (fun k ↦ φ j.val (X k ω)) n
    have hcoord : (WithLp.ofLp ((n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, Y k ω)) j =
        (n : ℝ)⁻¹ * ∑ i : Fin n, φ j.val (X i ω) := by
      simp only [PiLp.smul_apply, smul_eq_mul]
      rw [hsum_j, hfin]
    change √(n : ℝ) * ((WithLp.ofLp ((n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, Y k ω)) j -
        seriesDensityTrueCoeff μ_base φ f j.val) = _
    rw [hcoord]

/-- **Chi-Squared Limit of the Series Density Mahalanobis Statistic**
(Wasserman, Theorem 21.6):
when `Σ_{jk} = cov_ν(φ_j, φ_k)` is positive definite (`0 < J`),
`n (β̂_n - β)ᵀ Σ⁻¹ (β̂_n - β) →ᵈ χ²_J`. -/
theorem seriesDensity_mahalanobis_tendsto_chiSquared {Ω Ω' α_sp : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [MeasurableSpace α_sp] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ' : Measure Ω'} [IsProbabilityMeasure μ'] {μ_base ν : Measure α_sp}
    {f : α_sp → ℝ} {φ : ℕ → α_sp → ℝ} {X : ℕ → Ω → α_sp} {W : Ω' → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hX_law : ∀ i, P.map (X i) = ν)
    (hX_indep : iIndepFun X P) (hf : TauCeti.HasDensity ν μ_base f) {J : ℕ}
    (hφ_meas : ∀ j ∈ Finset.range J, Measurable (φ j))
    (hφ_L2_nu : ∀ j ∈ Finset.range J, MemLp (φ j) 2 ν)
    (hcovPos : (Matrix.of fun j k : Fin J ↦ cov[φ j.val, φ k.val; ν]).PosDef)
    (hW : HasLaw W (TauCeti.Probability.chiSquaredMeasure (J : ℝ)) μ') :
    let covMat : Matrix (Fin J) (Fin J) ℝ := Matrix.of fun j k ↦ cov[φ j.val, φ k.val; ν]
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ (n : ℝ) *
        (fun j : Fin J ↦ seriesDensityCoeff φ (fun i : Fin n ↦ X i ω) j.val -
          seriesDensityTrueCoeff μ_base φ f j.val) ⬝ᵥ
          (covMat⁻¹ *ᵥ (fun j : Fin J ↦
            seriesDensityCoeff φ (fun i : Fin n ↦ X i ω) j.val -
              seriesDensityTrueCoeff μ_base φ f j.val)))
      Filter.atTop W (fun _ ↦ P) μ' := by
  intro covMat
  have hclt := seriesDensity_coeff_vec_clt hX_meas hX_law hX_indep hf J hφ_meas hφ_L2_nu
  let qf : EuclideanSpace ℝ (Fin J) → ℝ :=
    fun v ↦ WithLp.ofLp v ⬝ᵥ (covMat⁻¹ *ᵥ WithLp.ofLp v)
  have hqf_cont : Continuous qf := by
    change Continuous fun v : EuclideanSpace ℝ (Fin J) ↦
      WithLp.ofLp v ⬝ᵥ (covMat⁻¹ *ᵥ WithLp.ofLp v)
    fun_prop
  have hq_dist := hclt.continuous_comp hqf_cont
  have hchi_law : HasLaw qf (TauCeti.Probability.chiSquaredMeasure (J : ℝ))
      (multivariateGaussian 0 covMat) := by
    have h0 := Ch14.mvn_mahalanobis_chiSquared
      (P := multivariateGaussian (0 : EuclideanSpace ℝ (Fin J)) covMat)
      ⟨aemeasurable_id, Measure.map_id⟩ hcovPos
    simpa only [qf, id_eq, sub_zero, Fintype.card_fin] using h0
  have hq_id := tendstoInDistribution_of_hasLaw_eq hq_dist hchi_law hW
  refine hq_id.congr (fun n ↦ .of_forall fun ω ↦ ?_) Filter.EventuallyEq.rfl
  dsimp only [Function.comp_apply, qf]
  have hscale :
      (fun j : Fin J ↦ √(n : ℝ) * (seriesDensityCoeff φ (fun i : Fin n ↦ X i ω) j.val -
        seriesDensityTrueCoeff μ_base φ f j.val)) =
      √(n : ℝ) • (fun j : Fin J ↦ seriesDensityCoeff φ (fun i : Fin n ↦ X i ω) j.val -
        seriesDensityTrueCoeff μ_base φ f j.val) := rfl
  rw [hscale, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg n)]

/-- **Asymptotic Simultaneous `L²` & Scheffé Confidence Band for Orthogonal Series Density**
(Wasserman, Theorem 21.6):
when `Σ_{jk} = cov_ν(φ_j, φ_k)` is positive definite (`0 < J`) and `c_α = χ²_{J, 1-α}`:
1. The scaled ellipsoid `n (β̂_n - β)ᵀ Σ⁻¹ (β̂_n - β) ≤ c_α` has asymptotic coverage
   `1 - α`.
2. Simultaneously for **all** `t : α_sp`, without extra measurability hypotheses,
   `|f̂_J(t) - f̄_J(t)| ≤ √c_α * √(n⁻¹ * φ_J(t)ᵀ Σ φ_J(t))` holds with asymptotic
   probability at least `1 - α`. -/
theorem seriesDensity_simultaneous_asymptotic_band {Ω α_sp : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α_sp] {P : Measure Ω} [IsProbabilityMeasure P] {μ_base ν : Measure α_sp}
    {f : α_sp → ℝ} {φ : ℕ → α_sp → ℝ} {X : ℕ → Ω → α_sp}
    (hX_meas : ∀ i, Measurable (X i)) (hX_law : ∀ i, P.map (X i) = ν)
    (hX_indep : iIndepFun X P) (hf : TauCeti.HasDensity ν μ_base f) {J : ℕ} (hJ : 0 < J)
    (hφ_meas : ∀ j ∈ Finset.range J, Measurable (φ j))
    (hφ_L2_nu : ∀ j ∈ Finset.range J, MemLp (φ j) 2 ν)
    (hcovPos : (Matrix.of fun j k : Fin J ↦ cov[φ j.val, φ k.val; ν]).PosDef)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    let covMat : Matrix (Fin J) (Fin J) ℝ := Matrix.of fun j k ↦ cov[φ j.val, φ k.val; ν]
    let c_α : ℝ := (TauCeti.Probability.chiSquaredMeasure (J : ℝ)).quantile (1 - α)
    let f_J (t : α_sp) : ℝ :=
      ∑ j ∈ Finset.range J, seriesDensityTrueCoeff μ_base φ f j * φ j t
    let se (n : ℕ) (t : α_sp) : ℝ :=
      √((n : ℝ)⁻¹ *
        ((fun j : Fin J ↦ φ j.val t) ⬝ᵥ (covMat *ᵥ fun j : Fin J ↦ φ j.val t)))
    Tendsto
        (fun n : ℕ ↦ P.real {ω | (n : ℝ) *
          (fun j : Fin J ↦ seriesDensityCoeff φ (fun i : Fin n ↦ X i ω) j.val -
            seriesDensityTrueCoeff μ_base φ f j.val) ⬝ᵥ
            (covMat⁻¹ *ᵥ (fun j : Fin J ↦
              seriesDensityCoeff φ (fun i : Fin n ↦ X i ω) j.val -
                seriesDensityTrueCoeff μ_base φ f j.val)) ≤ c_α})
        Filter.atTop (𝓝 (1 - α)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
        1 - α - ε ≤ P.real {ω | ∀ t : α_sp,
          |seriesDensityEstimator φ (fun i : Fin n ↦ X i ω) J t - f_J t| ≤
            √c_α * se n t} := by
  intro covMat c_α f_J se
  have hJ_pos : (0 : ℝ) < J := Nat.cast_pos.mpr hJ
  have hc_pos : 0 < c_α := chiSquaredMeasure_quantile_pos hJ_pos hα
  have : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure (J : ℝ)) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg J)
  have hW_id : HasLaw (id : ℝ → ℝ) (TauCeti.Probability.chiSquaredMeasure (J : ℝ))
      (TauCeti.Probability.chiSquaredMeasure (J : ℝ)) := ⟨aemeasurable_id, Measure.map_id⟩
  have hlim := tendsto_measureReal_Iic_chiSquared_quantile hJ_pos
    (seriesDensity_mahalanobis_tendsto_chiSquared hX_meas hX_law hX_indep hf hφ_meas hφ_L2_nu
      hcovPos hW_id)
    hW_id hα
  refine ⟨hlim, fun ε hε ↦ ?_⟩
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      1 - α - ε < P.real {ω | (n : ℝ) *
        (fun j : Fin J ↦ seriesDensityCoeff φ (fun i : Fin n ↦ X i ω) j.val -
          seriesDensityTrueCoeff μ_base φ f j.val) ⬝ᵥ
          (covMat⁻¹ *ᵥ (fun j : Fin J ↦
            seriesDensityCoeff φ (fun i : Fin n ↦ X i ω) j.val -
              seriesDensityTrueCoeff μ_base φ f j.val)) ≤ c_α} :=
    hlim.eventually (lt_mem_nhds (by linarith : 1 - α - ε < 1 - α))
  filter_upwards [hev, Filter.eventually_ge_atTop 1] with n hn h1n
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one h1n)
  refine hn.le.trans (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _))
  dsimp only [Set.mem_ofPred_eq] at hω ⊢
  intro t
  let v : Fin J → ℝ := fun j ↦
    seriesDensityCoeff φ (fun i : Fin n ↦ X i ω) j.val -
      seriesDensityTrueCoeff μ_base φ f j.val
  let u : Fin J → ℝ := fun j ↦ φ j.val t
  have hdiff_eq :
      seriesDensityEstimator φ (fun i : Fin n ↦ X i ω) J t - f_J t = v ⬝ᵥ u := by
    simp only [seriesDensityEstimator, f_J, dotProduct, v, u]
    rw [← Finset.sum_sub_distrib, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hcs := abs_dotProduct_le_sqrt_quadForm_posDef hcovPos v u
  have hq_le : v ⬝ᵥ (covMat⁻¹ *ᵥ v) ≤ c_α / n := (le_div_iff₀' hn_pos).mpr hω
  rw [hdiff_eq]
  calc |v ⬝ᵥ u| ≤ √(v ⬝ᵥ (covMat⁻¹ *ᵥ v)) * √(u ⬝ᵥ (covMat *ᵥ u)) := hcs
    _ ≤ √(c_α / n) * √(u ⬝ᵥ (covMat *ᵥ u)) :=
        mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hq_le) (Real.sqrt_nonneg _)
    _ = √c_α * se n t :=
        by rw [div_eq_mul_inv, Real.sqrt_mul hc_pos.le, mul_assoc,
          ← Real.sqrt_mul (inv_nonneg.mpr hn_pos.le)]

/-- **Simultaneous Asymptotic Confidence Band for the True Density `f`** (Wasserman,
Theorem 21.6):
adding any uniform truncation-bias envelope `|f t - ∑_{j < J} β_j φ_j t| ≤ B t` to the
Scheffé asymptotic half-width yields simultaneous asymptotic coverage at level `1 - α`
for the true density `f(t)` across all `t : α_sp`. -/
theorem seriesDensity_simultaneous_asymptotic_band_true {Ω α_sp : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α_sp] {P : Measure Ω} [IsProbabilityMeasure P] {μ_base ν : Measure α_sp}
    {f : α_sp → ℝ} {φ : ℕ → α_sp → ℝ} {X : ℕ → Ω → α_sp}
    (hX_meas : ∀ i, Measurable (X i)) (hX_law : ∀ i, P.map (X i) = ν)
    (hX_indep : iIndepFun X P) (hf : TauCeti.HasDensity ν μ_base f) {J : ℕ} (hJ : 0 < J)
    (hφ_meas : ∀ j ∈ Finset.range J, Measurable (φ j))
    (hφ_L2_nu : ∀ j ∈ Finset.range J, MemLp (φ j) 2 ν)
    (hcovPos : (Matrix.of fun j k : Fin J ↦ cov[φ j.val, φ k.val; ν]).PosDef)
    (B : α_sp → ℝ)
    (hbias : ∀ t : α_sp,
      |f t - ∑ j ∈ Finset.range J, seriesDensityTrueCoeff μ_base φ f j * φ j t| ≤ B t)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    let covMat : Matrix (Fin J) (Fin J) ℝ := Matrix.of fun j k ↦ cov[φ j.val, φ k.val; ν]
    let c_α : ℝ := (TauCeti.Probability.chiSquaredMeasure (J : ℝ)).quantile (1 - α)
    let se (n : ℕ) (t : α_sp) : ℝ :=
      √((n : ℝ)⁻¹ *
        ((fun j : Fin J ↦ φ j.val t) ⬝ᵥ (covMat *ᵥ fun j : Fin J ↦ φ j.val t)))
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
      1 - α - ε ≤ P.real {ω | ∀ t : α_sp,
        |seriesDensityEstimator φ (fun i : Fin n ↦ X i ω) J t - f t| ≤
          √c_α * se n t + B t} := by
  intro covMat c_α se ε hε
  have hband := (seriesDensity_simultaneous_asymptotic_band hX_meas hX_law hX_indep hf hJ hφ_meas
    hφ_L2_nu hcovPos hα).2 ε hε
  refine hband.mono fun n hn ↦
    hn.trans (measureReal_mono (fun ω hω t ↦ ?_) (measure_ne_top P _))
  dsimp only [Set.mem_ofPred_eq] at hω ⊢
  calc |seriesDensityEstimator φ (fun i : Fin n ↦ X i ω) J t - f t|
      = |(seriesDensityEstimator φ (fun i : Fin n ↦ X i ω) J t -
          ∑ j ∈ Finset.range J, seriesDensityTrueCoeff μ_base φ f j * φ j t) -
          (f t - ∑ j ∈ Finset.range J, seriesDensityTrueCoeff μ_base φ f j * φ j t)| := by
        ring_nf
    _ ≤ |seriesDensityEstimator φ (fun i : Fin n ↦ X i ω) J t -
          ∑ j ∈ Finset.range J, seriesDensityTrueCoeff μ_base φ f j * φ j t| +
        |f t - ∑ j ∈ Finset.range J, seriesDensityTrueCoeff μ_base φ f j * φ j t| :=
        abs_sub _ _
    _ ≤ √c_α * se n t + B t := add_le_add (hω t) (hbias t)

/-- Empirical covariance matrix `Σ̂ₙ` of the truncated basis vector
`(φ_0(X_i), ..., φ_{J-1}(X_i))` (Wasserman, §21.2 / Theorem 21.6):
`(Σ̂ₙ)_{jk} = n⁻¹ ∑_{i < n} φ_j(X_i) φ_k(X_i) - β̂_j β̂_k`. -/
noncomputable def seriesDensityEmpCov {α_sp : Type*} {n J : ℕ} (φ : ℕ → α_sp → ℝ)
    (x : Fin n → α_sp) : Matrix (Fin J) (Fin J) ℝ :=
  Matrix.of fun j k ↦
    ((n : ℝ)⁻¹ * ∑ i : Fin n, φ j.val (x i) * φ k.val (x i)) -
      seriesDensityCoeff φ x j.val * seriesDensityCoeff φ x k.val

private lemma measurable_matrix_inv_entries {k : ℕ} :
    Measurable fun A : Fin k → Fin k → ℝ ↦ fun j r : Fin k ↦ (Matrix.of A)⁻¹ j r := by
  rw [measurable_pi_iff]
  intro j
  rw [measurable_pi_iff]
  intro r
  have heq (A : Fin k → Fin k → ℝ) :
      (Matrix.of A)⁻¹ j r = ((Matrix.of A).det)⁻¹ * (Matrix.of A).adjugate j r := by
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  simp_rw [heq]
  have hdet : Measurable fun A : Fin k → Fin k → ℝ ↦ (Matrix.of A).det :=
    (Continuous.matrix_det (continuous_matrixOf.mpr continuous_id)).measurable
  have hadj : Measurable fun A : Fin k → Fin k → ℝ ↦ (Matrix.of A).adjugate j r :=
    ((continuous_apply r).comp ((continuous_apply j).comp
      (Continuous.matrix_adjugate (continuous_matrixOf.mpr continuous_id)))).measurable
  exact hdet.inv.mul hadj

private lemma continuousAt_matrix_inv_entries {k : ℕ} {A₀ : Fin k → Fin k → ℝ}
    (hdet0 : (Matrix.of A₀).det ≠ 0) :
    ContinuousAt
      (fun A : Fin k → Fin k → ℝ ↦ fun j r : Fin k ↦ (Matrix.of A)⁻¹ j r) A₀ := by
  rw [continuousAt_pi]
  intro j
  rw [continuousAt_pi]
  intro r
  have hdet_cont : ContinuousAt (fun A : Fin k → Fin k → ℝ ↦ (Matrix.of A).det) A₀ :=
    (Continuous.matrix_det (continuous_matrixOf.mpr continuous_id)).continuousAt
  have hadj_cont :
      ContinuousAt (fun A : Fin k → Fin k → ℝ ↦ (Matrix.of A).adjugate j r) A₀ :=
    ((continuous_apply r).comp ((continuous_apply j).comp
      (Continuous.matrix_adjugate (continuous_matrixOf.mpr continuous_id)))).continuousAt
  have hform : ContinuousAt (fun A : Fin k → Fin k → ℝ ↦
      ((Matrix.of A).det)⁻¹ * (Matrix.of A).adjugate j r) A₀ :=
    (hdet_cont.inv₀ hdet0).mul hadj_cont
  refine hform.congr (Filter.Eventually.of_forall fun A ↦ ?_)
  dsimp only
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']

private lemma seriesDensityEmpCov_tendsto_ae {Ω α_sp : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α_sp] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure α_sp}
    {φ : ℕ → α_sp → ℝ} {X : ℕ → Ω → α_sp}
    (hX_meas : ∀ i, Measurable (X i)) (hX_law : ∀ i, P.map (X i) = ν)
    (hX_indep : iIndepFun X P) (J : ℕ)
    (hφ_meas : ∀ j ∈ Finset.range J, Measurable (φ j))
    (hφ_L2_nu : ∀ j ∈ Finset.range J, MemLp (φ j) 2 ν) :
    ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ fun j k : Fin J ↦
          seriesDensityEmpCov (J := J) φ (fun i : Fin n ↦ X i ω) j k)
        Filter.atTop (𝓝 (fun j k : Fin J ↦ cov[φ j.val, φ k.val; ν])) := by
  have hprob_nu : IsProbabilityMeasure ν := by
    have hmap : IsProbabilityMeasure (P.map (X 0)) := inferInstance
    rwa [hX_law 0] at hmap
  have hslln_1 (j : Fin J) :
      ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, φ j.val (X i ω))
        Filter.atTop (𝓝 (ν[φ j.val])) := by
    let Y : ℕ → Ω → ℝ := fun i ω ↦ φ j.val (X i ω)
    have hφj_meas := hφ_meas j.val (Finset.mem_range.mpr j.isLt)
    have hφj_L2 := hφ_L2_nu j.val (Finset.mem_range.mpr j.isLt)
    have hY_int : Integrable (Y 0) P := by
      change Integrable (φ j.val ∘ X 0) P
      rw [← integrable_map_measure hφj_meas.aestronglyMeasurable (hX_meas 0).aemeasurable,
        hX_law 0]
      exact hφj_L2.integrable one_le_two
    have hY_indep : Pairwise fun a b ↦ IndepFun (Y a) (Y b) P := fun _ _ hab ↦
      (hX_indep.comp (fun _ ↦ φ j.val) (fun _ ↦ hφj_meas)).indepFun hab
    have hY_ident (i : ℕ) : IdentDistrib (Y i) (Y 0) P P := by
      refine ⟨(hφj_meas.comp (hX_meas i)).aemeasurable,
        (hφj_meas.comp (hX_meas 0)).aemeasurable, ?_⟩
      change P.map (φ j.val ∘ X i) = P.map (φ j.val ∘ X 0)
      rw [← Measure.map_map hφj_meas (hX_meas i), ← Measure.map_map hφj_meas (hX_meas 0),
        hX_law i, hX_law 0]
    have hmean : P[Y 0] = ν[φ j.val] := by
      change ∫ ω, φ j.val (X 0 ω) ∂P = ν[φ j.val]
      rw [← integral_map (hX_meas 0).aemeasurable hφj_meas.aestronglyMeasurable, hX_law 0]
    filter_upwards [ProbabilityTheory.strong_law_ae_real Y hY_int hY_indep hY_ident] with ω hω
    rw [hmean] at hω
    refine hω.congr fun n ↦ ?_
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ φ j.val (X k ω)) n, div_eq_inv_mul]
  have hslln_2 (j k : Fin J) :
      ∀ᵐ ω ∂P, Tendsto
        (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, φ j.val (X i ω) * φ k.val (X i ω))
        Filter.atTop (𝓝 (ν[fun x ↦ φ j.val x * φ k.val x])) := by
    let Y : ℕ → Ω → ℝ := fun i ω ↦ φ j.val (X i ω) * φ k.val (X i ω)
    have hφj_meas := hφ_meas j.val (Finset.mem_range.mpr j.isLt)
    have hφk_meas := hφ_meas k.val (Finset.mem_range.mpr k.isLt)
    have hφjk_meas : Measurable fun x ↦ φ j.val x * φ k.val x := hφj_meas.mul hφk_meas
    have hφj_L2 := hφ_L2_nu j.val (Finset.mem_range.mpr j.isLt)
    have hφk_L2 := hφ_L2_nu k.val (Finset.mem_range.mpr k.isLt)
    have hY_int : Integrable (Y 0) P := by
      change Integrable ((fun x ↦ φ j.val x * φ k.val x) ∘ X 0) P
      rw [← integrable_map_measure hφjk_meas.aestronglyMeasurable (hX_meas 0).aemeasurable,
        hX_law 0]
      exact hφj_L2.integrable_mul hφk_L2
    have hY_indep : Pairwise fun a b ↦ IndepFun (Y a) (Y b) P := fun _ _ hab ↦
      (hX_indep.comp (fun _ x ↦ φ j.val x * φ k.val x) (fun _ ↦ hφjk_meas)).indepFun hab
    have hY_ident (i : ℕ) : IdentDistrib (Y i) (Y 0) P P := by
      refine ⟨(hφjk_meas.comp (hX_meas i)).aemeasurable,
        (hφjk_meas.comp (hX_meas 0)).aemeasurable, ?_⟩
      change P.map ((fun x ↦ φ j.val x * φ k.val x) ∘ X i) =
        P.map ((fun x ↦ φ j.val x * φ k.val x) ∘ X 0)
      rw [← Measure.map_map hφjk_meas (hX_meas i), ← Measure.map_map hφjk_meas (hX_meas 0),
        hX_law i, hX_law 0]
    have hmean : P[Y 0] = ν[fun x ↦ φ j.val x * φ k.val x] := by
      change ∫ ω, φ j.val (X 0 ω) * φ k.val (X 0 ω) ∂P =
        ν[fun x ↦ φ j.val x * φ k.val x]
      rw [← integral_map (hX_meas 0).aemeasurable hφjk_meas.aestronglyMeasurable, hX_law 0]
    filter_upwards [ProbabilityTheory.strong_law_ae_real Y hY_int hY_indep hY_ident] with ω hω
    rw [hmean] at hω
    refine hω.congr fun n ↦ ?_
    rw [Fin.sum_univ_eq_sum_range (fun m ↦ φ j.val (X m ω) * φ k.val (X m ω)) n,
      div_eq_inv_mul]
  have hall_1 : ∀ᵐ ω ∂P, ∀ j : Fin J,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, φ j.val (X i ω))
        Filter.atTop (𝓝 (ν[φ j.val])) :=
    ae_all_iff.mpr hslln_1
  have hall_2 : ∀ᵐ ω ∂P, ∀ j k : Fin J,
      Tendsto
        (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, φ j.val (X i ω) * φ k.val (X i ω))
        Filter.atTop (𝓝 (ν[fun x ↦ φ j.val x * φ k.val x])) :=
    ae_all_iff.mpr fun j ↦ ae_all_iff.mpr fun k ↦ hslln_2 j k
  filter_upwards [hall_1, hall_2] with ω h1 h2
  rw [tendsto_pi_nhds]
  intro j
  rw [tendsto_pi_nhds]
  intro k
  have hcov_eq : cov[φ j.val, φ k.val; ν] =
      ν[fun x ↦ φ j.val x * φ k.val x] - ν[φ j.val] * ν[φ k.val] :=
    Ch03.covariance_eq_sub (hφ_L2_nu j.val (Finset.mem_range.mpr j.isLt))
      (hφ_L2_nu k.val (Finset.mem_range.mpr k.isLt))
  rw [hcov_eq]
  exact (h2 j k).sub ((h1 j).mul (h1 k))

/-- **Data-Driven Plug-in Simultaneous Confidence Band for Orthogonal Series Density**
(Wasserman, Theorem 21.6):
replacing the unknown covariance matrix `Σ` with the empirical plug-in matrix `Σ̂ₙ` preserves
both exact asymptotic coverage `1 - α` of the studentized Mahalanobis ellipsoid and
simultaneous asymptotic Scheffé coverage over all `t : α_sp`. -/
theorem seriesDensity_simultaneous_asymptotic_band_plugin {Ω α_sp : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α_sp] {P : Measure Ω} [IsProbabilityMeasure P] {μ_base ν : Measure α_sp}
    {f : α_sp → ℝ} {φ : ℕ → α_sp → ℝ} {X : ℕ → Ω → α_sp}
    (hX_meas : ∀ i, Measurable (X i)) (hX_law : ∀ i, P.map (X i) = ν)
    (hX_indep : iIndepFun X P) (hf : TauCeti.HasDensity ν μ_base f) {J : ℕ} (hJ : 0 < J)
    (hφ_meas : ∀ j ∈ Finset.range J, Measurable (φ j))
    (hφ_L2_nu : ∀ j ∈ Finset.range J, MemLp (φ j) 2 ν)
    (hcovPos : (Matrix.of fun j k : Fin J ↦ cov[φ j.val, φ k.val; ν]).PosDef)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    let covHat (n : ℕ) (ω : Ω) : Matrix (Fin J) (Fin J) ℝ :=
      seriesDensityEmpCov φ (fun i : Fin n ↦ X i ω)
    let c_α : ℝ := (TauCeti.Probability.chiSquaredMeasure (J : ℝ)).quantile (1 - α)
    let f_J (t : α_sp) : ℝ :=
      ∑ j ∈ Finset.range J, seriesDensityTrueCoeff μ_base φ f j * φ j t
    let se_hat (n : ℕ) (ω : Ω) (t : α_sp) : ℝ :=
      √((n : ℝ)⁻¹ * ((fun j : Fin J ↦ φ j.val t) ⬝ᵥ
        (covHat n ω *ᵥ fun j : Fin J ↦ φ j.val t)))
    Tendsto
        (fun n : ℕ ↦ P.real {ω | (covHat n ω).PosDef ∧ (n : ℝ) *
          (fun j : Fin J ↦ seriesDensityCoeff φ (fun i : Fin n ↦ X i ω) j.val -
            seriesDensityTrueCoeff μ_base φ f j.val) ⬝ᵥ
            ((covHat n ω)⁻¹ *ᵥ (fun j : Fin J ↦
              seriesDensityCoeff φ (fun i : Fin n ↦ X i ω) j.val -
                seriesDensityTrueCoeff μ_base φ f j.val)) ≤ c_α})
        Filter.atTop (𝓝 (1 - α)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
        1 - α - ε ≤ P.real {ω | ∀ t : α_sp,
          |seriesDensityEstimator φ (fun i : Fin n ↦ X i ω) J t - f_J t| ≤
            √c_α * se_hat n ω t} := by
  intro covHat c_α f_J se_hat
  let cov₀ : Fin J → Fin J → ℝ := fun j k ↦ cov[φ j.val, φ k.val; ν]
  let covMat : Matrix (Fin J) (Fin J) ℝ := Matrix.of cov₀
  have hcov_meas (n : ℕ) :
      Measurable fun ω ↦ fun j k : Fin J ↦ (covHat n ω) j k := by
    rw [measurable_pi_iff]
    intro j
    rw [measurable_pi_iff]
    intro k
    have h_m (m : ℕ) (i : Fin m) : Measurable fun ω ↦ φ j.val (X i ω) :=
      (hφ_meas j.val (Finset.mem_range.mpr j.isLt)).comp (hX_meas i)
    have h_mk (m : ℕ) (i : Fin m) : Measurable fun ω ↦ φ k.val (X i ω) :=
      (hφ_meas k.val (Finset.mem_range.mpr k.isLt)).comp (hX_meas i)
    dsimp only [covHat, seriesDensityEmpCov, Matrix.of_apply, seriesDensityCoeff]
    exact (((Finset.measurable_sum Finset.univ fun i _ ↦
        (h_m n i).mul (h_mk n i)).const_mul _).sub
      (((Finset.measurable_sum Finset.univ fun i _ ↦ h_m n i).const_mul _).mul
        ((Finset.measurable_sum Finset.univ fun i _ ↦ h_mk n i).const_mul _)))
  have hcov_inv_meas (n : ℕ) :
      Measurable fun ω ↦ fun j k : Fin J ↦ (covHat n ω)⁻¹ j k :=
    measurable_matrix_inv_entries.comp (hcov_meas n)
  have hcov_ae := seriesDensityEmpCov_tendsto_ae hX_meas hX_law hX_indep J hφ_meas hφ_L2_nu
  have hcov_inv_ae :
      ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ fun j k : Fin J ↦ (covHat n ω)⁻¹ j k)
        Filter.atTop (𝓝 (fun j k : Fin J ↦ covMat⁻¹ j k)) := by
    have hcont : ContinuousAt
        (fun A : Fin J → Fin J → ℝ ↦ fun j k : Fin J ↦ (Matrix.of A)⁻¹ j k) cov₀ :=
      continuousAt_matrix_inv_entries hcovPos.det_pos.ne'
    filter_upwards [hcov_ae] with ω hω
    exact hcont.tendsto.comp hω
  have hcov_inv_prob :
      TendstoInMeasure P (fun n ω ↦ fun j k : Fin J ↦ (covHat n ω)⁻¹ j k)
        Filter.atTop (fun _ j k ↦ covMat⁻¹ j k) :=
    AllOfStatistics.Ch05.tendstoInMeasure_of_tendsto_ae
      (fun n ↦ (hcov_inv_meas n).aestronglyMeasurable) hcov_inv_ae
  have hclt := seriesDensity_coeff_vec_clt hX_meas hX_law hX_indep hf J hφ_meas hφ_L2_nu
  let g_qf : EuclideanSpace ℝ (Fin J) × (Fin J → Fin J → ℝ) → ℝ :=
    fun p ↦ WithLp.ofLp p.1 ⬝ᵥ (Matrix.of p.2 *ᵥ WithLp.ofLp p.1)
  have hg_cont : Continuous g_qf := by
    change Continuous fun p : EuclideanSpace ℝ (Fin J) × (Fin J → Fin J → ℝ) ↦
      WithLp.ofLp p.1 ⬝ᵥ (Matrix.of p.2 *ᵥ WithLp.ofLp p.1)
    fun_prop
  have hslutsky := hclt.continuous_comp_prodMk_of_tendstoInMeasure_const hg_cont
    hcov_inv_prob (fun n ↦ (hcov_inv_meas n).aemeasurable)
  have hchi_law :
      HasLaw (fun v : EuclideanSpace ℝ (Fin J) ↦ g_qf (v, fun j k ↦ covMat⁻¹ j k))
        (TauCeti.Probability.chiSquaredMeasure (J : ℝ)) (multivariateGaussian 0 covMat) := by
    have h0 := Ch14.mvn_mahalanobis_chiSquared
      (P := multivariateGaussian (0 : EuclideanSpace ℝ (Fin J)) covMat)
      ⟨aemeasurable_id, Measure.map_id⟩ hcovPos
    have heq_cov : Matrix.of (fun j k : Fin J ↦ covMat⁻¹ j k) = covMat⁻¹ := by
      ext j k
      rfl
    simpa only [g_qf, id_eq, sub_zero, Fintype.card_fin, heq_cov] using h0
  let Q_hat : ℕ → Ω → ℝ := fun n ω ↦ (n : ℝ) *
    (fun j : Fin J ↦ seriesDensityCoeff φ (fun i : Fin n ↦ X i ω) j.val -
      seriesDensityTrueCoeff μ_base φ f j.val) ⬝ᵥ
      ((covHat n ω)⁻¹ *ᵥ (fun j : Fin J ↦
        seriesDensityCoeff φ (fun i : Fin n ↦ X i ω) j.val -
          seriesDensityTrueCoeff μ_base φ f j.val))
  have hQ_hat_dist :
      TendstoInDistribution Q_hat Filter.atTop
        (fun v : EuclideanSpace ℝ (Fin J) ↦ g_qf (v, fun j k ↦ covMat⁻¹ j k))
        (fun _ ↦ P) (multivariateGaussian 0 covMat) := by
    refine hslutsky.congr (fun n ↦ .of_forall fun ω ↦ ?_) Filter.EventuallyEq.rfl
    dsimp only [Function.comp_apply, g_qf, Q_hat]
    have hscale :
        (fun j : Fin J ↦ √(n : ℝ) * (seriesDensityCoeff φ (fun i : Fin n ↦ X i ω) j.val -
          seriesDensityTrueCoeff μ_base φ f j.val)) =
        √(n : ℝ) • (fun j : Fin J ↦ seriesDensityCoeff φ (fun i : Fin n ↦ X i ω) j.val -
          seriesDensityTrueCoeff μ_base φ f j.val) := rfl
    rw [hscale, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg n)]
    rfl
  have hJ_pos : (0 : ℝ) < J := Nat.cast_pos.mpr hJ
  have hc_pos : 0 < c_α := chiSquaredMeasure_quantile_pos hJ_pos hα
  have hQ_prob := tendsto_measureReal_Iic_chiSquared_quantile hJ_pos hQ_hat_dist hchi_law hα
  have hpos_def_tendsto :
      Tendsto (fun n : ℕ ↦ P.real {ω | ¬ (covHat n ω).PosDef}) Filter.atTop (𝓝 0) := by
    obtain ⟨δ, hδ_pos, hδ_open⟩ := Metric.isOpen_iff.mp
      (TauCeti.isOpen_strictlyAccretiveEntries (n := Fin J)) cov₀
      (TauCeti.mem_strictlyAccretiveEntries.mpr fun x hx ↦ hcovPos.dotProduct_mulVec_pos hx)
    have hcov_prob := AllOfStatistics.Ch05.tendstoInMeasure_of_tendsto_ae
      (fun n ↦ (hcov_meas n).aestronglyMeasurable) hcov_ae
    have htail := (AllOfStatistics.Ch05.tendstoInProb_iff_forall_eps.mp hcov_prob) δ hδ_pos
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa [ENNReal.toReal_zero] using (ENNReal.tendsto_toReal (by simp)).comp htail)
      (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      (Eventually.of_forall fun n ↦ ?_)
    have hsub : {ω | ¬ (covHat n ω).PosDef} ⊆
        {ω | δ ≤ ‖(fun j k : Fin J ↦ (covHat n ω) j k) - cov₀‖} := by
      intro ω hω
      by_contra hnot
      simp only [Set.mem_ofPred_eq, not_le] at hnot
      have hdist : dist (fun j k : Fin J ↦ (covHat n ω) j k) cov₀ < δ := by
        simpa only [dist_eq_norm] using hnot
      have hacc := hδ_open hdist
      rw [TauCeti.mem_strictlyAccretiveEntries] at hacc
      have hsym : (covHat n ω).IsHermitian := by
        rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm.ext_iff]
        intro j k
        simp only [covHat, seriesDensityEmpCov, Matrix.of_apply]
        ring_nf
        simp_rw [mul_comm (φ k.val _) (φ j.val _)]
      exact hω (Matrix.PosDef.of_dotProduct_mulVec_pos hsym fun x hx ↦ hacc x hx)
    rw [Function.comp_apply, ← measureReal_def]
    exact measureReal_mono hsub (measure_ne_top P _)
  have hconj :
      Tendsto (fun n : ℕ ↦ P.real {ω | (covHat n ω).PosDef ∧ Q_hat n ω ≤ c_α})
        Filter.atTop (𝓝 (1 - α)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa only [sub_zero] using hQ_prob.sub hpos_def_tendsto)
      hQ_prob (Eventually.of_forall fun n ↦ ?_) (Eventually.of_forall fun n ↦ ?_)
    · have hsub1 : {ω | Q_hat n ω ≤ c_α} ⊆
          {ω | (covHat n ω).PosDef ∧ Q_hat n ω ≤ c_α} ∪
            {ω | ¬ (covHat n ω).PosDef} := by
        intro ω hω
        by_cases hp : (covHat n ω).PosDef
        · exact Or.inl ⟨hp, hω⟩
        · exact Or.inr hp
      have h1 := (measureReal_mono hsub1 (measure_ne_top P _)).trans (measureReal_union_le _ _)
      linarith
    · exact measureReal_mono (fun _ h ↦ h.2) (measure_ne_top P _)
  refine ⟨hconj, fun ε hε ↦ ?_⟩
  have hev := hconj.eventually (lt_mem_nhds (by linarith : 1 - α - ε < 1 - α))
  filter_upwards [hev, Filter.eventually_ge_atTop 1] with n hn h1n
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one h1n)
  refine hn.le.trans (measureReal_mono (fun ω ⟨hpos, hq⟩ ↦ ?_) (measure_ne_top P _))
  dsimp only [Set.mem_ofPred_eq]
  intro t
  let v : Fin J → ℝ := fun j ↦
    seriesDensityCoeff φ (fun i : Fin n ↦ X i ω) j.val -
      seriesDensityTrueCoeff μ_base φ f j.val
  let u : Fin J → ℝ := fun j ↦ φ j.val t
  have hdiff_eq :
      seriesDensityEstimator φ (fun i : Fin n ↦ X i ω) J t - f_J t = v ⬝ᵥ u := by
    simp only [seriesDensityEstimator, f_J, dotProduct, v, u]
    rw [← Finset.sum_sub_distrib, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hcs := abs_dotProduct_le_sqrt_quadForm_posDef hpos v u
  have hq_le : v ⬝ᵥ ((covHat n ω)⁻¹ *ᵥ v) ≤ c_α / n := (le_div_iff₀' hn_pos).mpr hq
  rw [hdiff_eq]
  calc |v ⬝ᵥ u|
      ≤ √(v ⬝ᵥ ((covHat n ω)⁻¹ *ᵥ v)) * √(u ⬝ᵥ (covHat n ω *ᵥ u)) := hcs
    _ ≤ √(c_α / n) * √(u ⬝ᵥ (covHat n ω *ᵥ u)) :=
        mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hq_le) (Real.sqrt_nonneg _)
    _ = √c_α * se_hat n ω t :=
        by rw [div_eq_mul_inv, Real.sqrt_mul hc_pos.le, mul_assoc,
          ← Real.sqrt_mul (inv_nonneg.mpr hn_pos.le)]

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

/-- **Sobolev Ellipsoid Minimax Convergence Rate** (Wasserman, §21.2 / §21.3):
for a Sobolev ellipsoid `Θ_m(C) = {θ : ∑_j j^{2m} θ_j² ≤ C²}` of smoothness `m ≥ 1` and
noise level `0 < ε ≤ C`, choosing `J = ⌈(C / ε)^{2/(2m+1)}⌉` yields the minimax rate
`O(C^{2/(2m+1)} ε^{4m/(2m+1)})`. -/
theorem gaussSeqMinimax_sobolev_ellipsoid_le {m : ℕ} (hm : 1 ≤ m) {C ε : ℝ} (hε : 0 < ε)
    (hεC : ε ≤ C) :
    let a : ℕ → ℝ := fun j ↦ (j : ℝ) ^ m
    TauCeti.gaussSeqMinimax (TauCeti.ellipsoid a C) ε ≤
        TauCeti.gaussSeqLinearMinimax (TauCeti.ellipsoid a C) ε ∧
      TauCeti.gaussSeqLinearMinimax (TauCeti.ellipsoid a C) ε ≤
        ENNReal.ofReal
          (3 * C ^ ((2 : ℝ) / (2 * (m : ℝ) + 1)) *
            ε ^ ((4 * (m : ℝ)) / (2 * (m : ℝ) + 1))) := by
  intro a
  have hC_pos : 0 < C := lt_of_lt_of_le hε hεC
  let d : ℝ := 2 * (m : ℝ) + 1
  have hd_pos : 0 < d := by positivity
  let p : ℝ := 2 / d
  let q : ℝ := (4 * (m : ℝ)) / d
  have hp_nonneg : 0 ≤ p := by positivity
  have h_one_le : 1 ≤ C / ε := (one_le_div hε).mpr hεC
  let r : ℝ := (C / ε) ^ p
  have hr_ge_one : 1 ≤ r := Real.one_le_rpow h_one_le hp_nonneg
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr_ge_one
  let J : ℕ := Nat.ceil r
  have hJ_pos_nat : 0 < J := Nat.ceil_pos.mpr hr_pos
  have hJ_pos : (0 : ℝ) < J := Nat.cast_pos.mpr hJ_pos_nat
  have haJ : 0 < a J := pow_pos hJ_pos m
  have ha_mono : ∀ j, J ≤ j → a J ≤ a j := fun j hj ↦
    pow_le_pow_left₀ (Nat.cast_nonneg J) (Nat.cast_le.mpr hj) m
  have hgen := gaussSeqMinimax_ellipsoid_le a C ε J haJ ha_mono
  refine ⟨hgen.1, hgen.2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hJr1 : r ≤ (J : ℝ) := Nat.le_ceil r
  have hJr2 : (J : ℝ) ≤ 2 * r := by
    have hlt : (J : ℝ) < r + 1 := Nat.ceil_lt_add_one (le_trans zero_le_one hr_ge_one)
    linarith
  have hr_div : r = C ^ p / ε ^ p := Real.div_rpow hC_pos.le hε.le p
  have hterm1 : (J : ℝ) * ε ^ 2 ≤ 2 * C ^ p * ε ^ q := by
    have h2eq : (ε : ℝ) ^ 2 / ε ^ p = ε ^ q := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hε.le, ← Real.rpow_natCast ε 2,
        ← Real.rpow_add hε]
      congr 1
      dsimp only [p, q, d]
      field_simp [hd_pos.ne']
      ring
    calc (J : ℝ) * ε ^ 2 ≤ (2 * r) * ε ^ 2 := mul_le_mul_of_nonneg_right hJr2 (sq_nonneg ε)
      _ = 2 * C ^ p * (ε ^ 2 / ε ^ p) := by
          rw [hr_div]
          ring
      _ = 2 * C ^ p * ε ^ q := by rw [h2eq]
  have hterm2 : C ^ 2 / a J ^ 2 ≤ C ^ p * ε ^ q := by
    have haJ_ge : r ^ m ≤ a J := pow_le_pow_left₀ hr_pos.le hJr1 m
    have hrm_pos : 0 < r ^ m := pow_pos hr_pos m
    have hpow_m2 : (r ^ m) ^ 2 = (C / ε) ^ q := by
      calc (r ^ m) ^ 2 = r ^ (2 * m) := by ring
        _ = r ^ ((2 * m : ℕ) : ℝ) := (Real.rpow_natCast r (2 * m)).symm
        _ = (C / ε) ^ (p * ((2 * m : ℕ) : ℝ)) :=
            (Real.rpow_mul (div_pos hC_pos hε).le p ((2 * m : ℕ) : ℝ)).symm
        _ = (C / ε) ^ q := by
            congr 1
            push_cast
            dsimp only [p, q, d]
            ring
    have hCeq : C ^ 2 / C ^ q = C ^ p := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hC_pos.le, ← Real.rpow_natCast C 2,
        ← Real.rpow_add hC_pos]
      congr 1
      dsimp only [p, q, d]
      field_simp [hd_pos.ne']
      ring
    calc C ^ 2 / a J ^ 2 ≤ C ^ 2 / (r ^ m) ^ 2 := by
          gcongr
      _ = C ^ 2 / (C / ε) ^ q := by rw [hpow_m2]
      _ = (C ^ 2 / C ^ q) * ε ^ q := by
          rw [Real.div_rpow hC_pos.le hε.le q]
          have hεq_ne : ε ^ q ≠ 0 := (Real.rpow_pos_of_pos hε q).ne'
          have hCq_ne : C ^ q ≠ 0 := (Real.rpow_pos_of_pos hC_pos q).ne'
          field_simp [hεq_ne, hCq_ne]
      _ = C ^ p * ε ^ q := by rw [hCeq]
  calc (J : ℝ) * ε ^ 2 + C ^ 2 / a J ^ 2
      ≤ 2 * C ^ p * ε ^ q + C ^ p * ε ^ q := add_le_add hterm1 hterm2
    _ = 3 * C ^ p * ε ^ q := by ring

/-- **Sample-Size Sobolev Minimax Rate `O(n^{-2m/(2m+1)})`** (Wasserman, §21.2 / §21.3):
at noise level `ε = σ / √n` (`σ / √n ≤ C`, `0 < σ`, `0 < n`), the minimax risk over the
Sobolev ellipsoid `Θ_m(C)` is `O(C^{2/(2m+1)} σ^{4m/(2m+1)} n^{-2m/(2m+1)})`. -/
theorem gaussSeqMinimax_sobolev_rate_sampleSize {m : ℕ} (hm : 1 ≤ m) {C σ : ℝ} {n : ℕ}
    (hσ : 0 < σ) (hn : 0 < n) (hεC : σ / √(n : ℝ) ≤ C) :
    let a : ℕ → ℝ := fun j ↦ (j : ℝ) ^ m
    TauCeti.gaussSeqMinimax (TauCeti.ellipsoid a C) (σ / √(n : ℝ)) ≤
      ENNReal.ofReal
        (3 * C ^ ((2 : ℝ) / (2 * (m : ℝ) + 1)) * σ ^ ((4 * (m : ℝ)) / (2 * (m : ℝ) + 1)) *
          (n : ℝ) ^ (-(2 * (m : ℝ)) / (2 * (m : ℝ) + 1))) := by
  intro a
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hε_pos : 0 < σ / √(n : ℝ) := div_pos hσ hsqrt_pos
  have hbase := (gaussSeqMinimax_sobolev_ellipsoid_le hm hε_pos hεC).2
  have hle := (gaussSeqMinimax_sobolev_ellipsoid_le hm hε_pos hεC).1.trans hbase
  refine hle.trans_eq (congrArg ENNReal.ofReal ?_)
  let q : ℝ := (4 * (m : ℝ)) / (2 * (m : ℝ) + 1)
  have hpow : (σ / √(n : ℝ)) ^ q =
      σ ^ q * (n : ℝ) ^ (-(2 * (m : ℝ)) / (2 * (m : ℝ) + 1)) := by
    rw [Real.div_rpow hσ.le hsqrt_pos.le q, div_eq_mul_inv, Real.sqrt_eq_rpow,
      ← Real.rpow_mul hn_pos.le, ← Real.rpow_neg hn_pos.le]
    congr 2
    dsimp only [q]
    ring
  rw [hpow]
  ring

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

/-- **Exact `L²` Chi-Squared Law for Gaussian Series Regression** (Wasserman, Theorem 21.11):
under `IsDiscreteOrthonormalOn J φ` (`0 < n`, `0 < J`) and independent `N(0, v)` errors (`0 < v`),
`(n / v) * ∑_{j < J} (β̂_j - β_j)² ~ χ²_J`. -/
theorem seriesReg_gaussian_l2_chiSquared {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n J : ℕ} (hn : 0 < n) {φ : ℕ → Fin n → ℝ}
    (hφ : IsDiscreteOrthonormalOn J φ) (r : Fin n → ℝ) (ε : Fin n → Ω → ℝ)
    (hε_indep : iIndepFun ε P) {v : ℝ≥0} (hv : 0 < v)
    (hε_law : ∀ i, HasLaw (ε i) (gaussianReal 0 v) P) :
    HasLaw
      (fun ω ↦ (n : ℝ) / (v : ℝ) * ∑ j ∈ Finset.range J,
        (seriesRegCoeff φ (fun i ↦ r i + ε i ω) j - seriesRegCoeff φ r j) ^ 2)
      (TauCeti.Probability.chiSquaredMeasure (J : ℝ)) P := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr hv
  have hpi : HasLaw (fun ω i ↦ ε i ω)
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 v) P := hε_indep.hasLaw_pi hε_law
  have hvec : HasLaw (fun ω ↦ WithLp.toLp 2 (fun i ↦ ε i ω))
      (multivariateGaussian 0 ((v : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))) P := by
    have hmap := EuclideanSpace.map_pi_gaussianReal_eq_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin n)) v
    have h0 : (Measure.pi fun i : Fin n ↦ gaussianReal ((0 : EuclideanSpace ℝ (Fin n)) i) v) =
        Measure.pi fun _ : Fin n ↦ gaussianReal 0 v := rfl
    rw [h0] at hmap
    exact (HasLaw.mk
      (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).measurable.aemeasurable hmap).comp hpi
  let A : Matrix (Fin J) (Fin n) ℝ := Matrix.of fun j i ↦ (n : ℝ)⁻¹ * φ j.val i
  let S : Matrix (Fin J) (Fin J) ℝ := ((v : ℝ) / n) • (1 : Matrix (Fin J) (Fin J) ℝ)
  have hAS : A * ((v : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) * Aᵀ = S := by
    ext j k
    simp only [S, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.transpose_apply,
      A, Matrix.of_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    have h1 :
        ∑ x : Fin n, ((n : ℝ)⁻¹ * φ j.val x * (v : ℝ)) * ((n : ℝ)⁻¹ * φ k.val x) =
          ((v : ℝ) / n) * ((n : ℝ)⁻¹ * ∑ x : Fin n, φ j.val x * φ k.val x) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [h1, hφ j.val j.isLt k.val k.isLt]
    simp only [Fin.val_eq_val]
    split_ifs <;> ring
  have hS_semidef : ((v : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul v.coe_nonneg
  have hS_pos : S.PosDef := Matrix.PosDef.one.smul (div_pos hv_pos hn_pos)
  have hlin := Ch14.mvn_linear hvec hS_semidef A
  rw [hAS] at hlin
  have hS_inv : S⁻¹ = ((n : ℝ) / (v : ℝ)) • (1 : Matrix (Fin J) (Fin J) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    ext j k
    simp only [S, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    split_ifs with hjk
    · subst hjk
      field_simp [hn_pos.ne', hv_pos.ne']
    · simp
  have hmah := Ch14.mvn_mahalanobis_chiSquared hlin hS_pos
  simp only [map_zero, sub_zero, Fintype.card_fin] at hmah
  refine hmah.congr (Eventually.of_forall fun ω ↦ ?_)
  have hcoord (j : Fin J) :
      (A.toEuclideanLin (WithLp.toLp 2 (fun i ↦ ε i ω))) j =
        seriesRegCoeff φ (fun i ↦ r i + ε i ω) j.val - seriesRegCoeff φ r j.val := by
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, A, Matrix.of_apply,
      seriesRegCoeff, mul_add, Finset.sum_add_distrib]
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum]
    ring
  rw [hS_inv]
  simp only [dotProduct, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
  symm
  calc ∑ j : Fin J,
        (A.toEuclideanLin (WithLp.toLp 2 (fun i ↦ ε i ω))) j *
          ((n : ℝ) / (v : ℝ) * (A.toEuclideanLin (WithLp.toLp 2 (fun i ↦ ε i ω))) j)
      = (n : ℝ) / (v : ℝ) * ∑ j : Fin J,
          (seriesRegCoeff φ (fun i ↦ r i + ε i ω) j.val - seriesRegCoeff φ r j.val) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hcoord j]
        ring
    _ = (n : ℝ) / (v : ℝ) * ∑ j ∈ Finset.range J,
          (seriesRegCoeff φ (fun i ↦ r i + ε i ω) j - seriesRegCoeff φ r j) ^ 2 := by
        congr 1
        exact Fin.sum_univ_eq_sum_range (fun j ↦
          (seriesRegCoeff φ (fun i ↦ r i + ε i ω) j - seriesRegCoeff φ r j) ^ 2) J

/-- **Exact Simultaneous Gaussian Scheffé Confidence Band for Series Regression**
(Wasserman, Theorem 21.11):
under `IsDiscreteOrthonormalOn J φ` (`0 < n`, `0 < J`) and independent `N(0, v)` errors (`0 < v`),
letting `c_α = χ²_{J, 1-α}` and evaluating at any basis `ψ : ι_x → ℕ → ℝ`:
1. The scaled `L²` coefficient ellipsoid `(n / v) ∑_{j < J} (β̂_j - β_j)² ≤ c_α` has exact
   probability `1 - α`.
2. Simultaneously for **all** `x : ι_x`, without any extra measurability hypothesis,
   `|r̂_J(x) - r̄_J(x)| ≤ √c_α * √((v / n) ∑_{j < J} ψ x j ^ 2)` holds with
   probability ≥ `1 - α`. -/
theorem seriesReg_gaussian_simultaneous_band {Ω ι_x : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n J : ℕ} (hn : 0 < n) (hJ : 0 < J)
    {φ : ℕ → Fin n → ℝ} (hφ : IsDiscreteOrthonormalOn J φ) (r : Fin n → ℝ)
    (ε : Fin n → Ω → ℝ) (hε_indep : iIndepFun ε P) {v : ℝ≥0} (hv : 0 < v)
    (hε_law : ∀ i, HasLaw (ε i) (gaussianReal 0 v) P) (ψ : ι_x → ℕ → ℝ)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    let c_α : ℝ := (TauCeti.Probability.chiSquaredMeasure (J : ℝ)).quantile (1 - α)
    let r_hat (ω : Ω) (x : ι_x) : ℝ :=
      ∑ j ∈ Finset.range J, seriesRegCoeff φ (fun i ↦ r i + ε i ω) j * ψ x j
    let r_J (x : ι_x) : ℝ := ∑ j ∈ Finset.range J, seriesRegCoeff φ r j * ψ x j
    let se (x : ι_x) : ℝ := √((v : ℝ) / n * ∑ j ∈ Finset.range J, ψ x j ^ 2)
    P.real {ω | (n : ℝ) / (v : ℝ) * ∑ j ∈ Finset.range J,
          (seriesRegCoeff φ (fun i ↦ r i + ε i ω) j - seriesRegCoeff φ r j) ^ 2 ≤ c_α} =
        1 - α ∧
      1 - α ≤ P.real {ω | ∀ x : ι_x, |r_hat ω x - r_J x| ≤ √c_α * se x} := by
  intro c_α r_hat r_J se
  have hJ_pos : (0 : ℝ) < J := Nat.cast_pos.mpr hJ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr hv
  have hc_pos : 0 < c_α := chiSquaredMeasure_quantile_pos hJ_pos hα
  have hlaw := seriesReg_gaussian_l2_chiSquared hn hφ r ε hε_indep hv hε_law
  have hexact :
      P.real {ω | (n : ℝ) / (v : ℝ) * ∑ j ∈ Finset.range J,
          (seriesRegCoeff φ (fun i ↦ r i + ε i ω) j - seriesRegCoeff φ r j) ^ 2 ≤ c_α} =
        1 - α := by
    change P.real ((fun ω ↦ (n : ℝ) / (v : ℝ) * ∑ j ∈ Finset.range J,
        (seriesRegCoeff φ (fun i ↦ r i + ε i ω) j - seriesRegCoeff φ r j) ^ 2) ⁻¹'
          Set.Iic c_α) = 1 - α
    rw [measureReal_def, ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Iic,
      hlaw.map_eq, ← measureReal_def]
    exact measureReal_chiSquaredMeasure_Iic_quantile hJ_pos hα
  refine ⟨hexact, ?_⟩
  rw [← hexact]
  refine measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _)
  dsimp only [Set.mem_ofPred_eq] at hω ⊢
  intro x
  let d : Fin J → ℝ := fun j ↦
    seriesRegCoeff φ (fun i ↦ r i + ε i ω) j.val - seriesRegCoeff φ r j.val
  let u : Fin J → ℝ := fun j ↦ ψ x j.val
  have hdiff : r_hat ω x - r_J x = d ⬝ᵥ u := by
    simp only [r_hat, r_J, dotProduct, d, u]
    rw [← Finset.sum_sub_distrib, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hcs := abs_dotProduct_le_sqrt_quadForm_posDef (Matrix.PosDef.one (n := Fin J)) d u
  simp only [inv_one, Matrix.one_mulVec] at hcs
  have hd_sq : d ⬝ᵥ d = ∑ j ∈ Finset.range J,
      (seriesRegCoeff φ (fun i ↦ r i + ε i ω) j - seriesRegCoeff φ r j) ^ 2 := by
    simp only [dotProduct, d, ← sq]
    exact Fin.sum_univ_eq_sum_range (fun j ↦
      (seriesRegCoeff φ (fun i ↦ r i + ε i ω) j - seriesRegCoeff φ r j) ^ 2) J
  have hu_sq : u ⬝ᵥ u = ∑ j ∈ Finset.range J, ψ x j ^ 2 := by
    simp only [dotProduct, u, ← sq]
    exact Fin.sum_univ_eq_sum_range (fun j ↦ ψ x j ^ 2) J
  have hle_dd : d ⬝ᵥ d ≤ c_α * ((v : ℝ) / n) := by
    rw [hd_sq]
    have h1 : d ⬝ᵥ d = ((v : ℝ) / n) * ((n : ℝ) / (v : ℝ) * ∑ j ∈ Finset.range J,
        (seriesRegCoeff φ (fun i ↦ r i + ε i ω) j - seriesRegCoeff φ r j) ^ 2) := by
      rw [hd_sq]
      field_simp [hn_pos.ne', hv_pos.ne']
    rw [hd_sq] at h1
    calc ∑ j ∈ Finset.range J,
          (seriesRegCoeff φ (fun i ↦ r i + ε i ω) j - seriesRegCoeff φ r j) ^ 2
        = ((v : ℝ) / n) * ((n : ℝ) / (v : ℝ) * ∑ j ∈ Finset.range J,
            (seriesRegCoeff φ (fun i ↦ r i + ε i ω) j - seriesRegCoeff φ r j) ^ 2) := h1
      _ ≤ ((v : ℝ) / n) * c_α := mul_le_mul_of_nonneg_left hω (by positivity)
      _ = c_α * ((v : ℝ) / n) := mul_comm _ _
  rw [hdiff]
  calc |d ⬝ᵥ u| ≤ √(d ⬝ᵥ d) * √(u ⬝ᵥ u) := hcs
    _ ≤ √(c_α * ((v : ℝ) / n)) * √(∑ j ∈ Finset.range J, ψ x j ^ 2) := by
        rw [← hu_sq]
        exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hle_dd) (Real.sqrt_nonneg _)
    _ = √c_α * se x :=
        by rw [Real.sqrt_mul hc_pos.le, mul_assoc, ← Real.sqrt_mul (by positivity)]

/-- **Fixed-Design Multivariate Asymptotic Normality for Series Regression Coefficients**
(Wasserman, Theorem 21.8 / Theorem 21.11):
for triangular arrays with asymptotically orthonormal bounded design vectors `φ n` and i.i.d.
zero-mean `L²` errors `ε n i ~ ν` (`Var(ν) = σ²`), the centered scaled coefficient vector
`√(n + 1) (β̂_n - β_n)` converges in distribution to `N(0, σ² I_J)`. -/
theorem seriesReg_fixedDesign_multivariate_clt {Ω : ℕ → Type*} {Ω₀ : Type*}
    [∀ n, MeasurableSpace (Ω n)] [MeasurableSpace Ω₀]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    (φ : ∀ n, ℕ → Fin (n + 1) → ℝ) (r : ∀ n, Fin (n + 1) → ℝ)
    (ε : ∀ n, Fin (n + 1) → Ω n → ℝ) (ε₀ : Ω₀ → ℝ) (J : ℕ) {σ : ℝ}
    (hε_indep : ∀ n, iIndepFun (ε n) (P n))
    (hε_ident : ∀ n (i : Fin (n + 1)), IdentDistrib (ε n i) ε₀ (P n) P₀)
    (hε₀_L2 : MemLp ε₀ 2 P₀) (hε₀_mean : P₀[ε₀] = 0)
    (hε₀_var : Var[ε₀; P₀] = σ ^ 2)
    (hφ_bdd : ∃ B : ℝ, ∀ n (j : Fin J) (i : Fin (n + 1)), |φ n j.val i| ≤ B)
    (hφ_gram : ∀ j k : Fin J,
      Tendsto
        (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ *
          ∑ i : Fin (n + 1), φ n j.val i * φ n k.val i)
        Filter.atTop (𝓝 (if j = k then 1 else 0))) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ WithLp.toLp 2 fun j : Fin J ↦ √((n + 1 : ℕ) : ℝ) *
        (seriesRegCoeff (φ n) (fun i ↦ r n i + ε n i ω) j.val -
          seriesRegCoeff (φ n) (r n) j.val))
      Filter.atTop (id : EuclideanSpace ℝ (Fin J) → EuclideanSpace ℝ (Fin J)) P
      (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin J) (Fin J) ℝ))) := by
  let ν : Measure ℝ := P₀.map ε₀
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hε₀_L2.aestronglyMeasurable.aemeasurable).mpr
      inferInstance
  have hlaw (n : ℕ) (i : Fin (n + 1)) : HasLaw (ε n i) ν (P n) :=
    ⟨(hε_ident n i).aemeasurable_fst, (hε_ident n i).map_eq⟩
  have hν_L2 : MemLp (id : ℝ → ℝ) 2 ν :=
    (memLp_map_measure_iff aestronglyMeasurable_id
      hε₀_L2.aestronglyMeasurable.aemeasurable).mpr hε₀_L2
  have hν_mean : ∫ u, u ∂ν = 0 :=
    (integral_map hε₀_L2.aestronglyMeasurable.aemeasurable
      aestronglyMeasurable_id).trans hε₀_mean
  have hν_var : Var[(id : ℝ → ℝ); ν] = σ ^ 2 :=
    (variance_map aemeasurable_id hε₀_L2.aestronglyMeasurable.aemeasurable).trans hε₀_var
  let w (n : ℕ) (i : Fin (n + 1)) : EuclideanSpace ℝ (Fin J) :=
    WithLp.toLp 2 (fun j : Fin J ↦ (√((n + 1 : ℕ) : ℝ))⁻¹ * φ n j.val i)
  have hgram :
      Tendsto (fun n : ℕ ↦ ∑ i : Fin (n + 1), Matrix.vecMulVec (w n i) (w n i))
        Filter.atTop (𝓝 (1 : Matrix (Fin J) (Fin J) ℝ)) := by
    have hgram_entries :
        Tendsto (fun n : ℕ ↦ fun j k : Fin J ↦
            (∑ i : Fin (n + 1), Matrix.vecMulVec (w n i).ofLp (w n i).ofLp) j k)
          Filter.atTop (𝓝 fun j k : Fin J ↦ (1 : Matrix (Fin J) (Fin J) ℝ) j k) := by
      rw [tendsto_pi_nhds]
      intro j
      rw [tendsto_pi_nhds]
      intro k
      have heq (n : ℕ) :
          (∑ i : Fin (n + 1), Matrix.vecMulVec (w n i) (w n i)) j k =
            ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), φ n j.val i * φ n k.val i := by
        have hn_nn : (0 : ℝ) ≤ (n + 1 : ℕ) := by positivity
        simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, w]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [show ((√((n + 1 : ℕ) : ℝ))⁻¹ * φ n j.val i) *
              ((√((n + 1 : ℕ) : ℝ))⁻¹ * φ n k.val i) =
            ((√((n + 1 : ℕ) : ℝ)) ^ 2)⁻¹ * (φ n j.val i * φ n k.val i) by ring,
          Real.sq_sqrt hn_nn]
      simp_rw [heq]
      simpa [Matrix.one_apply] using hφ_gram j k
    exact ((Continuous.matrixOf (f := (id : (Fin J → Fin J → ℝ) → Fin J → Fin J → ℝ))
      continuous_id).continuousAt.tendsto).comp hgram_entries
  have hmax : ∀ δ > 0, ∀ᶠ n in Filter.atTop, ∀ i : Fin (n + 1), ‖w n i‖ ≤ δ := by
    rcases hφ_bdd with ⟨B₀, hB₀⟩
    let B : ℝ := max B₀ 1
    have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    intro δ hδ
    have hlim_bd :
        Tendsto (fun n : ℕ ↦ √(J : ℝ) * B / √((n + 1 : ℕ) : ℝ))
          Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
    filter_upwards [hlim_bd.eventually (gt_mem_nhds hδ)] with n hn i
    have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    have hsq : ‖w n i‖ ^ 2 ≤ (√(J : ℝ) * B / √((n + 1 : ℕ) : ℝ)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [w, Real.norm_eq_abs, sq_abs]
      calc ∑ j : Fin J, ((√((n + 1 : ℕ) : ℝ))⁻¹ * φ n j.val i) ^ 2
          ≤ ∑ _j : Fin J, ((√((n + 1 : ℕ) : ℝ))⁻¹ * B) ^ 2 := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [mul_pow, mul_pow]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [← sq_abs (φ n j.val i)]
            exact pow_le_pow_left₀ (abs_nonneg _) ((hB₀ n j i).trans (le_max_left _ _)) 2
        _ = (J : ℝ) * ((√((n + 1 : ℕ) : ℝ))⁻¹ * B) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = (√(J : ℝ) * B / √((n + 1 : ℕ) : ℝ)) ^ 2 := by
            rw [div_pow, mul_pow, mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg J)]
            ring
    have hnorm_le : ‖w n i‖ ≤ √(J : ℝ) * B / √((n + 1 : ℕ) : ℝ) := by
      have hbd_nn : 0 ≤ √(J : ℝ) * B / √((n + 1 : ℕ) : ℝ) := by positivity
      rw [← Real.sqrt_sq (norm_nonneg (w n i)), ← Real.sqrt_sq hbd_nn]
      exact Real.sqrt_le_sqrt hsq
    exact hnorm_le.trans hn.le
  have hZ : HasLaw (id : EuclideanSpace ℝ (Fin J) → EuclideanSpace ℝ (Fin J))
      (multivariateGaussian 0 (Var[(id : ℝ → ℝ); ν] • (1 : Matrix (Fin J) (Fin J) ℝ)))
      (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin J) (Fin J) ℝ))) := by
    rw [hν_var]
    exact ⟨aemeasurable_id, Measure.map_id⟩
  have hclt := TauCeti.tendstoInDistribution_sum_smul_of_tendsto_vecMulVec
    hε_indep hlaw hν_L2 hν_mean hgram hmax hZ
  refine hclt.congr (fun n ↦ .of_forall fun ω ↦ ?_) Filter.EventuallyEq.rfl
  ext j
  have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have hsum_j :
      (WithLp.ofLp (∑ i : Fin (n + 1), ε n i ω • w n i)) j =
        ∑ i : Fin (n + 1), ε n i ω * ((√((n + 1 : ℕ) : ℝ))⁻¹ * φ n j.val i) := by
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, w]
  change (WithLp.ofLp (∑ i : Fin (n + 1), ε n i ω • w n i)) j =
    √((n + 1 : ℕ) : ℝ) * (seriesRegCoeff (φ n) (fun i ↦ r n i + ε n i ω) j.val -
      seriesRegCoeff (φ n) (r n) j.val)
  rw [hsum_j]
  dsimp only [seriesRegCoeff]
  have hfac :
      √((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)⁻¹ = (√((n + 1 : ℕ) : ℝ))⁻¹ := by
    have hsq : √((n + 1 : ℕ) : ℝ) ^ 2 = ((n + 1 : ℕ) : ℝ) := Real.sq_sqrt hn_pos.le
    field_simp [(Real.sqrt_pos.mpr hn_pos).ne']
    exact hsq
  calc ∑ i : Fin (n + 1), ε n i ω * ((√((n + 1 : ℕ) : ℝ))⁻¹ * φ n j.val i)
      = (√((n + 1 : ℕ) : ℝ))⁻¹ * ∑ i : Fin (n + 1), φ n j.val i * ε n i ω := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
    _ = (√((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)⁻¹) *
          ∑ i : Fin (n + 1), φ n j.val i * ε n i ω := by rw [hfac]
    _ = √((n + 1 : ℕ) : ℝ) *
          (((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), φ n j.val i * (r n i + ε n i ω) -
            ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), φ n j.val i * r n i) := by
        simp only [mul_add, Finset.sum_add_distrib]
        ring

/-- **Chi-Squared Limit of the Fixed-Design Series Regression `L²` Statistic**
(Wasserman, Theorem 21.11):
under the conditions of `seriesReg_fixedDesign_multivariate_clt` (`σ > 0`),
`((n + 1) / σ²) ∑_{j < J} (β̂_{n,j} - β_{n,j})² →ᵈ χ²_J`. -/
theorem seriesReg_fixedDesign_l2_tendsto_chiSquared {Ω : ℕ → Type*} {Ω₀ Ω' : Type*}
    [∀ n, MeasurableSpace (Ω n)] [MeasurableSpace Ω₀] [MeasurableSpace Ω']
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {μ' : Measure Ω'}
    [IsProbabilityMeasure μ']
    (φ : ∀ n, ℕ → Fin (n + 1) → ℝ) (r : ∀ n, Fin (n + 1) → ℝ)
    (ε : ∀ n, Fin (n + 1) → Ω n → ℝ) (ε₀ : Ω₀ → ℝ) (J : ℕ) {σ : ℝ}
    (hσ : 0 < σ)
    (hε_indep : ∀ n, iIndepFun (ε n) (P n))
    (hε_ident : ∀ n (i : Fin (n + 1)), IdentDistrib (ε n i) ε₀ (P n) P₀)
    (hε₀_L2 : MemLp ε₀ 2 P₀) (hε₀_mean : P₀[ε₀] = 0)
    (hε₀_var : Var[ε₀; P₀] = σ ^ 2)
    (hφ_bdd : ∃ B : ℝ, ∀ n (j : Fin J) (i : Fin (n + 1)), |φ n j.val i| ≤ B)
    (hφ_gram : ∀ j k : Fin J,
      Tendsto
        (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ *
          ∑ i : Fin (n + 1), φ n j.val i * φ n k.val i)
        Filter.atTop (𝓝 (if j = k then 1 else 0)))
    {W : Ω' → ℝ} (hW : HasLaw W (TauCeti.Probability.chiSquaredMeasure (J : ℝ)) μ') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ ((n + 1 : ℕ) : ℝ) / σ ^ 2 * ∑ j ∈ Finset.range J,
        (seriesRegCoeff (φ n) (fun i ↦ r n i + ε n i ω) j - seriesRegCoeff (φ n) (r n) j) ^ 2)
      Filter.atTop W P μ' := by
  let S : Matrix (Fin J) (Fin J) ℝ := σ ^ 2 • (1 : Matrix (Fin J) (Fin J) ℝ)
  have hS_pos : S.PosDef := Matrix.PosDef.one.smul (sq_pos_of_pos hσ)
  have hS_inv : S⁻¹ = (σ ^ 2)⁻¹ • (1 : Matrix (Fin J) (Fin J) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    ext j k
    simp only [S, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    split_ifs with hjk
    · subst hjk
      rw [mul_one, inv_mul_cancel₀ (sq_pos_of_pos hσ).ne']
    · simp
  have hclt := seriesReg_fixedDesign_multivariate_clt P φ r ε ε₀ J
    hε_indep hε_ident hε₀_L2 hε₀_mean hε₀_var hφ_bdd hφ_gram
  let qf : EuclideanSpace ℝ (Fin J) → ℝ :=
    fun v ↦ WithLp.ofLp v ⬝ᵥ (S⁻¹ *ᵥ WithLp.ofLp v)
  have hqf_cont : Continuous qf := by
    change Continuous fun v : EuclideanSpace ℝ (Fin J) ↦
      WithLp.ofLp v ⬝ᵥ (S⁻¹ *ᵥ WithLp.ofLp v)
    fun_prop
  have hq_dist := hclt.continuous_comp hqf_cont
  have hchi_law : HasLaw qf (TauCeti.Probability.chiSquaredMeasure (J : ℝ))
      (multivariateGaussian 0 S) := by
    have h0 := Ch14.mvn_mahalanobis_chiSquared
      (P := multivariateGaussian (0 : EuclideanSpace ℝ (Fin J)) S)
      ⟨aemeasurable_id, Measure.map_id⟩ hS_pos
    simpa only [qf, id_eq, sub_zero, Fintype.card_fin] using h0
  refine (tendstoInDistribution_of_hasLaw_eq hq_dist hchi_law hW).congr
    (fun n ↦ .of_forall fun ω ↦ ?_) Filter.EventuallyEq.rfl
  dsimp only [Function.comp_apply, qf]
  rw [hS_inv]
  simp only [dotProduct, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
  have hsq : (√((n + 1 : ℕ) : ℝ)) ^ 2 = ((n + 1 : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
  calc ∑ j : Fin J,
        (√((n + 1 : ℕ) : ℝ) * (seriesRegCoeff (φ n) (fun i ↦ r n i + ε n i ω) j.val -
          seriesRegCoeff (φ n) (r n) j.val)) *
          ((σ ^ 2)⁻¹ * (√((n + 1 : ℕ) : ℝ) *
            (seriesRegCoeff (φ n) (fun i ↦ r n i + ε n i ω) j.val -
              seriesRegCoeff (φ n) (r n) j.val)))
      = ((n + 1 : ℕ) : ℝ) / σ ^ 2 * ∑ j : Fin J,
          (seriesRegCoeff (φ n) (fun i ↦ r n i + ε n i ω) j.val -
            seriesRegCoeff (φ n) (r n) j.val) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have heq :
            (√((n + 1 : ℕ) : ℝ) * (seriesRegCoeff (φ n) (fun i ↦ r n i + ε n i ω) j.val -
              seriesRegCoeff (φ n) (r n) j.val)) *
              ((σ ^ 2)⁻¹ * (√((n + 1 : ℕ) : ℝ) *
                (seriesRegCoeff (φ n) (fun i ↦ r n i + ε n i ω) j.val -
                  seriesRegCoeff (φ n) (r n) j.val))) =
              ((√((n + 1 : ℕ) : ℝ)) ^ 2 * (σ ^ 2)⁻¹) *
                (seriesRegCoeff (φ n) (fun i ↦ r n i + ε n i ω) j.val -
                  seriesRegCoeff (φ n) (r n) j.val) ^ 2 := by ring
        rw [heq, hsq, div_eq_mul_inv]
    _ = ((n + 1 : ℕ) : ℝ) / σ ^ 2 * ∑ j ∈ Finset.range J,
          (seriesRegCoeff (φ n) (fun i ↦ r n i + ε n i ω) j -
            seriesRegCoeff (φ n) (r n) j) ^ 2 := by
        congr 1
        exact Fin.sum_univ_eq_sum_range (fun j ↦
          (seriesRegCoeff (φ n) (fun i ↦ r n i + ε n i ω) j -
            seriesRegCoeff (φ n) (r n) j) ^ 2) J

/-- **Asymptotic Simultaneous `L²` & Scheffé Confidence Band for Non-Gaussian Series Regression**
(Wasserman, Theorem 21.11):
under the fixed-design Lindeberg conditions (`0 < J`, `0 < σ`), for any evaluation basis
`ψ : ℕ → ι_x → ℕ → ℝ` and `c_α = χ²_{J, 1-α}`:
1. `((n + 1) / σ²) ∑_{j < J} (β̂_{n,j} - β_{n,j})² ≤ c_α` converges to `1 - α`.
2. Simultaneously for **all** `x : ι_x`, without any extra measurability hypothesis,
   `|r̂_J(x) - r̄_J(x)| ≤ √c_α * √((σ² / (n + 1)) ∑_{j < J} ψ n x j ^ 2)` holds with
   asymptotic probability at least `1 - α`. -/
theorem seriesReg_simultaneous_asymptotic_band {Ω : ℕ → Type*} {Ω₀ ι_x : Type*}
    [∀ n, MeasurableSpace (Ω n)] [MeasurableSpace Ω₀]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    (φ : ∀ n, ℕ → Fin (n + 1) → ℝ) (r : ∀ n, Fin (n + 1) → ℝ)
    (ε : ∀ n, Fin (n + 1) → Ω n → ℝ) (ε₀ : Ω₀ → ℝ) {J : ℕ} (hJ : 0 < J)
    {σ : ℝ} (hσ : 0 < σ)
    (hε_indep : ∀ n, iIndepFun (ε n) (P n))
    (hε_ident : ∀ n (i : Fin (n + 1)), IdentDistrib (ε n i) ε₀ (P n) P₀)
    (hε₀_L2 : MemLp ε₀ 2 P₀) (hε₀_mean : P₀[ε₀] = 0)
    (hε₀_var : Var[ε₀; P₀] = σ ^ 2)
    (hφ_bdd : ∃ B : ℝ, ∀ n (j : Fin J) (i : Fin (n + 1)), |φ n j.val i| ≤ B)
    (hφ_gram : ∀ j k : Fin J,
      Tendsto
        (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ *
          ∑ i : Fin (n + 1), φ n j.val i * φ n k.val i)
        Filter.atTop (𝓝 (if j = k then 1 else 0)))
    (ψ : ℕ → ι_x → ℕ → ℝ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    let c_α : ℝ := (TauCeti.Probability.chiSquaredMeasure (J : ℝ)).quantile (1 - α)
    let r_hat (n : ℕ) (ω : Ω n) (x : ι_x) : ℝ :=
      ∑ j ∈ Finset.range J, seriesRegCoeff (φ n) (fun i ↦ r n i + ε n i ω) j * ψ n x j
    let r_J (n : ℕ) (x : ι_x) : ℝ :=
      ∑ j ∈ Finset.range J, seriesRegCoeff (φ n) (r n) j * ψ n x j
    let se (n : ℕ) (x : ι_x) : ℝ :=
      √(σ ^ 2 / ((n + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range J, ψ n x j ^ 2)
    Tendsto
        (fun n : ℕ ↦ (P n).real {ω | ((n + 1 : ℕ) : ℝ) / σ ^ 2 * ∑ j ∈ Finset.range J,
          (seriesRegCoeff (φ n) (fun i ↦ r n i + ε n i ω) j -
            seriesRegCoeff (φ n) (r n) j) ^ 2 ≤ c_α})
        Filter.atTop (𝓝 (1 - α)) ∧
      ∀ ξ : ℝ, 0 < ξ → ∀ᶠ n : ℕ in Filter.atTop,
        1 - α - ξ ≤ (P n).real {ω | ∀ x : ι_x,
          |r_hat n ω x - r_J n x| ≤ √c_α * se n x} := by
  intro c_α r_hat r_J se
  have hJ_pos : (0 : ℝ) < J := Nat.cast_pos.mpr hJ
  have hc_pos : 0 < c_α := chiSquaredMeasure_quantile_pos hJ_pos hα
  have : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure (J : ℝ)) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg J)
  have hW_id : HasLaw (id : ℝ → ℝ) (TauCeti.Probability.chiSquaredMeasure (J : ℝ))
      (TauCeti.Probability.chiSquaredMeasure (J : ℝ)) := ⟨aemeasurable_id, Measure.map_id⟩
  have hQ := seriesReg_fixedDesign_l2_tendsto_chiSquared P φ r ε ε₀ J hσ
    hε_indep hε_ident hε₀_L2 hε₀_mean hε₀_var hφ_bdd hφ_gram hW_id
  have hlim := tendsto_measureReal_Iic_chiSquared_quantile hJ_pos hQ hW_id hα
  refine ⟨hlim, fun ξ hξ ↦ ?_⟩
  have hev := hlim.eventually (lt_mem_nhds (by linarith : 1 - α - ξ < 1 - α))
  filter_upwards [hev] with n hn
  have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  refine hn.le.trans (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top (P n) _))
  dsimp only [Set.mem_ofPred_eq] at hω ⊢
  intro x
  let d : Fin J → ℝ := fun j ↦
    seriesRegCoeff (φ n) (fun i ↦ r n i + ε n i ω) j.val - seriesRegCoeff (φ n) (r n) j.val
  let u : Fin J → ℝ := fun j ↦ ψ n x j.val
  have hdiff : r_hat n ω x - r_J n x = d ⬝ᵥ u := by
    simp only [r_hat, r_J, dotProduct, d, u]
    rw [← Finset.sum_sub_distrib, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hcs := abs_dotProduct_le_sqrt_quadForm_posDef (Matrix.PosDef.one (n := Fin J)) d u
  simp only [inv_one, Matrix.one_mulVec] at hcs
  have hd_sq : d ⬝ᵥ d = ∑ j ∈ Finset.range J,
      (seriesRegCoeff (φ n) (fun i ↦ r n i + ε n i ω) j -
        seriesRegCoeff (φ n) (r n) j) ^ 2 := by
    simp only [dotProduct, d, ← sq]
    exact Fin.sum_univ_eq_sum_range (fun j ↦
      (seriesRegCoeff (φ n) (fun i ↦ r n i + ε n i ω) j -
        seriesRegCoeff (φ n) (r n) j) ^ 2) J
  have hu_sq : u ⬝ᵥ u = ∑ j ∈ Finset.range J, ψ n x j ^ 2 := by
    simp only [dotProduct, u, ← sq]
    exact Fin.sum_univ_eq_sum_range (fun j ↦ ψ n x j ^ 2) J
  have hle_dd : d ⬝ᵥ d ≤ c_α * (σ ^ 2 / ((n + 1 : ℕ) : ℝ)) := by
    rw [hd_sq]
    have h1 : d ⬝ᵥ d = (σ ^ 2 / ((n + 1 : ℕ) : ℝ)) * (((n + 1 : ℕ) : ℝ) / σ ^ 2 *
        ∑ j ∈ Finset.range J, (seriesRegCoeff (φ n) (fun i ↦ r n i + ε n i ω) j -
          seriesRegCoeff (φ n) (r n) j) ^ 2) := by
      rw [hd_sq]
      field_simp [hn_pos.ne', hσ.ne']
    rw [hd_sq] at h1
    calc ∑ j ∈ Finset.range J,
          (seriesRegCoeff (φ n) (fun i ↦ r n i + ε n i ω) j -
            seriesRegCoeff (φ n) (r n) j) ^ 2
        = (σ ^ 2 / ((n + 1 : ℕ) : ℝ)) * (((n + 1 : ℕ) : ℝ) / σ ^ 2 *
            ∑ j ∈ Finset.range J, (seriesRegCoeff (φ n) (fun i ↦ r n i + ε n i ω) j -
              seriesRegCoeff (φ n) (r n) j) ^ 2) := h1
      _ ≤ (σ ^ 2 / ((n + 1 : ℕ) : ℝ)) * c_α := mul_le_mul_of_nonneg_left hω (by positivity)
      _ = c_α * (σ ^ 2 / ((n + 1 : ℕ) : ℝ)) := mul_comm _ _
  rw [hdiff]
  calc |d ⬝ᵥ u| ≤ √(d ⬝ᵥ d) * √(u ⬝ᵥ u) := hcs
    _ ≤ √(c_α * (σ ^ 2 / ((n + 1 : ℕ) : ℝ))) *
          √(∑ j ∈ Finset.range J, ψ n x j ^ 2) := by
        rw [← hu_sq]
        exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hle_dd) (Real.sqrt_nonneg _)
    _ = √c_α * se n x :=
        by rw [Real.sqrt_mul hc_pos.le, mul_assoc, ← Real.sqrt_mul (by positivity)]

/-- **Data-Driven Studentized Simultaneous Confidence Band for Series Regression**
(Wasserman, Theorem 21.11):
replacing the unknown noise standard deviation `σ` with any consistent estimator `σ̂ₙ →^P σ`
preserves both exact asymptotic coverage `1 - α` of the studentized `L²` coefficient ellipsoid and
simultaneous asymptotic Scheffé coverage over all `x : ι_x` (requiring `σ̂ₙ(ω) > 0`). -/
theorem seriesReg_simultaneous_asymptotic_band_studentized {Ω : ℕ → Type*} {Ω₀ ι_x : Type*}
    [∀ n, MeasurableSpace (Ω n)] [MeasurableSpace Ω₀]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    (φ : ∀ n, ℕ → Fin (n + 1) → ℝ) (r : ∀ n, Fin (n + 1) → ℝ)
    (ε : ∀ n, Fin (n + 1) → Ω n → ℝ) (ε₀ : Ω₀ → ℝ) {J : ℕ} (hJ : 0 < J)
    {σ : ℝ} (hσ : 0 < σ)
    (hε_indep : ∀ n, iIndepFun (ε n) (P n))
    (hε_ident : ∀ n (i : Fin (n + 1)), IdentDistrib (ε n i) ε₀ (P n) P₀)
    (hε₀_L2 : MemLp ε₀ 2 P₀) (hε₀_mean : P₀[ε₀] = 0)
    (hε₀_var : Var[ε₀; P₀] = σ ^ 2)
    (hφ_bdd : ∃ B : ℝ, ∀ n (j : Fin J) (i : Fin (n + 1)), |φ n j.val i| ≤ B)
    (hφ_gram : ∀ j k : Fin J,
      Tendsto
        (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ *
          ∑ i : Fin (n + 1), φ n j.val i * φ n k.val i)
        Filter.atTop (𝓝 (if j = k then 1 else 0)))
    (σHat : ∀ n, Ω n → ℝ)
    (hσHat : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n : ℕ ↦ (P n).real {ω | δ ≤ |σHat n ω - σ|}) Filter.atTop (𝓝 0))
    (ψ : ℕ → ι_x → ℕ → ℝ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    let c_α : ℝ := (TauCeti.Probability.chiSquaredMeasure (J : ℝ)).quantile (1 - α)
    let r_hat (n : ℕ) (ω : Ω n) (x : ι_x) : ℝ :=
      ∑ j ∈ Finset.range J, seriesRegCoeff (φ n) (fun i ↦ r n i + ε n i ω) j * ψ n x j
    let r_J (n : ℕ) (x : ι_x) : ℝ :=
      ∑ j ∈ Finset.range J, seriesRegCoeff (φ n) (r n) j * ψ n x j
    let se_hat (n : ℕ) (ω : Ω n) (x : ι_x) : ℝ :=
      √((σHat n ω) ^ 2 / ((n + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range J, ψ n x j ^ 2)
    Tendsto
        (fun n : ℕ ↦ (P n).real {ω | 0 < σHat n ω ∧
          ((n + 1 : ℕ) : ℝ) / (σHat n ω) ^ 2 * ∑ j ∈ Finset.range J,
            (seriesRegCoeff (φ n) (fun i ↦ r n i + ε n i ω) j -
              seriesRegCoeff (φ n) (r n) j) ^ 2 ≤ c_α})
        Filter.atTop (𝓝 (1 - α)) ∧
      ∀ ξ : ℝ, 0 < ξ → ∀ᶠ n : ℕ in Filter.atTop,
        1 - α - ξ ≤ (P n).real {ω | 0 < σHat n ω ∧ ∀ x : ι_x,
          |r_hat n ω x - r_J n x| ≤ √c_α * se_hat n ω x} := by
  intro c_α r_hat r_J se_hat
  have hJ_pos : (0 : ℝ) < J := Nat.cast_pos.mpr hJ
  have hc_pos : 0 < c_α := chiSquaredMeasure_quantile_pos hJ_pos hα
  let νc : Measure ℝ := TauCeti.Probability.chiSquaredMeasure (J : ℝ)
  have : IsProbabilityMeasure νc :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg J)
  have : NullSingletonClass νc := TauCeti.Probability.nullSingletonClass_chiSquaredMeasure hJ_pos
  have hcdf_cont : Continuous (ProbabilityTheory.cdf νc) := Measure.continuous_cdf_of_noAtoms νc
  have hW_id : HasLaw (id : ℝ → ℝ) νc νc := ⟨aemeasurable_id, Measure.map_id⟩
  have hQ_dist := seriesReg_fixedDesign_l2_tendsto_chiSquared P φ r ε ε₀ J hσ
    hε_indep hε_ident hε₀_L2 hε₀_mean hε₀_var hφ_bdd hφ_gram hW_id
  let Q (n : ℕ) (ω : Ω n) : ℝ := ((n + 1 : ℕ) : ℝ) / σ ^ 2 * ∑ j ∈ Finset.range J,
    (seriesRegCoeff (φ n) (fun i ↦ r n i + ε n i ω) j - seriesRegCoeff (φ n) (r n) j) ^ 2
  let Q_hat (n : ℕ) (ω : Ω n) : ℝ :=
    ((n + 1 : ℕ) : ℝ) / (σHat n ω) ^ 2 * ∑ j ∈ Finset.range J,
      (seriesRegCoeff (φ n) (fun i ↦ r n i + ε n i ω) j - seriesRegCoeff (φ n) (r n) j) ^ 2
  have hcov_ball :
      Tendsto (fun n : ℕ ↦ (P n).real {ω | 0 < σHat n ω ∧ Q_hat n ω ≤ c_α})
        Filter.atTop (𝓝 (1 - α)) := by
    rw [Metric.tendsto_nhds]
    intro ξ hξ
    have hcont_lo :
        ContinuousAt (fun η : ℝ ↦ ProbabilityTheory.cdf νc (c_α / (1 + η))) 0 := by
      refine hcdf_cont.continuousAt.comp ?_
      exact continuousAt_const.div (continuousAt_const.add continuousAt_id) (by norm_num)
    have hcont_hi :
        ContinuousAt (fun η : ℝ ↦ ProbabilityTheory.cdf νc (c_α / (1 - η))) 0 := by
      refine hcdf_cont.continuousAt.comp ?_
      exact continuousAt_const.div (continuousAt_const.sub continuousAt_id) (by norm_num)
    have hcdf_c : ProbabilityTheory.cdf νc c_α = 1 - α := by
      rw [ProbabilityTheory.cdf_eq_real]
      exact measureReal_chiSquaredMeasure_Iic_quantile hJ_pos hα
    obtain ⟨η₁, hη₁_pos, hη₁_bd⟩ :=
      Metric.continuousAt_iff.mp hcont_lo (ξ / 3) (by positivity)
    obtain ⟨η₂, hη₂_pos, hη₂_bd⟩ :=
      Metric.continuousAt_iff.mp hcont_hi (ξ / 3) (by positivity)
    let η : ℝ := min (1 / 2) (min (η₁ / 2) (η₂ / 2))
    have hη_pos : 0 < η :=
      lt_min (by norm_num) (lt_min (half_pos hη₁_pos) (half_pos hη₂_pos))
    have hη_lt_one : η < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have hη_lt1 : dist η 0 < η₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hη_pos]
      exact lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (half_lt_self hη₁_pos)
    have hη_lt2 : dist η 0 < η₂ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hη_pos]
      exact lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (half_lt_self hη₂_pos)
    have hcdf_lo_bd : |ProbabilityTheory.cdf νc (c_α / (1 + η)) - (1 - α)| < ξ / 3 := by
      simpa only [Real.dist_eq, add_zero, div_one, hcdf_c] using hη₁_bd hη_lt1
    have hcdf_hi_bd : |ProbabilityTheory.cdf νc (c_α / (1 - η)) - (1 - α)| < ξ / 3 := by
      simpa only [Real.dist_eq, sub_zero, div_one, hcdf_c] using hη₂_bd hη_lt2
    have hratio_cont : ContinuousAt (fun s : ℝ ↦ (σ / s) ^ 2) σ :=
      ((continuousAt_const.div continuousAt_id hσ.ne').pow 2)
    obtain ⟨δ₀, hδ₀_pos, hδ₀_bd⟩ :=
      Metric.continuousAt_iff.mp hratio_cont η hη_pos
    let δ : ℝ := min (σ / 2) δ₀
    have hδ_pos : 0 < δ := lt_min (half_pos hσ) hδ₀_pos
    have h_good_ratio {s : ℝ} (hs : |s - σ| < δ) :
        0 < s ∧ 1 - η ≤ (σ / s) ^ 2 ∧ (σ / s) ^ 2 ≤ 1 + η := by
      have hs_pos : 0 < s := by
        have h1 : |s - σ| < σ / 2 := hs.trans_le (min_le_left _ _)
        linarith [(abs_lt.mp h1).1]
      have hd_s : dist s σ < δ₀ := by
        rw [Real.dist_eq]
        exact hs.trans_le (min_le_right _ _)
      have hrb := hδ₀_bd hd_s
      rw [div_self hσ.ne', one_pow, Real.dist_eq] at hrb
      exact ⟨hs_pos, by linarith [(abs_lt.mp hrb).1], by linarith [(abs_lt.mp hrb).2]⟩
    have hQ_lo := tendsto_measureReal_Iic_chiSquared hJ_pos hQ_dist hW_id (c_α / (1 + η))
    have hQ_hi := tendsto_measureReal_Iic_chiSquared hJ_pos hQ_dist hW_id (c_α / (1 - η))
    rw [← ProbabilityTheory.cdf_eq_real] at hQ_lo hQ_hi
    have hev_lo := (Metric.tendsto_nhds.mp hQ_lo) (ξ / 3) (by positivity)
    have hev_hi := (Metric.tendsto_nhds.mp hQ_hi) (ξ / 3) (by positivity)
    have hev_sig := (Metric.tendsto_nhds.mp (hσHat δ hδ_pos)) (ξ / 3) (by positivity)
    filter_upwards [hev_lo, hev_hi, hev_sig] with n hn_lo hn_hi hn_sig
    rw [Real.dist_eq] at hn_lo hn_hi hn_sig ⊢
    rw [sub_zero, abs_of_nonneg measureReal_nonneg] at hn_sig
    let Good : Set (Ω n) := {ω | |σHat n ω - σ| < δ}
    have hbad_le : (P n).real Goodᶜ < ξ / 3 := by
      have hsub_bad : Goodᶜ ⊆ {ω | δ ≤ |σHat n ω - σ|} :=
        fun ω hω ↦ not_lt.mp (show ¬ |σHat n ω - σ| < δ from hω)
      exact (measureReal_mono hsub_bad (measure_ne_top (P n) _)).trans_lt hn_sig
    have hsub_lower : {ω | Q n ω ≤ c_α / (1 + η)} ⊆
        {ω | 0 < σHat n ω ∧ Q_hat n ω ≤ c_α} ∪ Goodᶜ := by
      intro ω hω
      by_cases hgood : ω ∈ Good
      · refine Or.inl ?_
        obtain ⟨hs_pos, _, hup⟩ := h_good_ratio hgood
        refine ⟨hs_pos, ?_⟩
        have hq_eq : Q_hat n ω = Q n ω * (σ / σHat n ω) ^ 2 := by
          dsimp only [Q_hat, Q]
          field_simp [hs_pos.ne', hσ.ne']
        have hq_nn : 0 ≤ Q n ω := mul_nonneg (by positivity)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        change Q_hat n ω ≤ c_α
        rw [hq_eq]
        calc Q n ω * (σ / σHat n ω) ^ 2 ≤ (c_α / (1 + η)) * (1 + η) :=
              mul_le_mul hω hup (by positivity) (by positivity)
          _ = c_α := by field_simp [(by linarith [hη_pos] : 1 + η ≠ 0)]
      · exact Or.inr hgood
    have hsub_upper : {ω | 0 < σHat n ω ∧ Q_hat n ω ≤ c_α} ⊆
        {ω | Q n ω ≤ c_α / (1 - η)} ∪ Goodᶜ := by
      intro ω ⟨hs_pos, hω⟩
      by_cases hgood : ω ∈ Good
      · refine Or.inl ?_
        obtain ⟨_, hlo, _⟩ := h_good_ratio hgood
        have hq_eq : Q_hat n ω = Q n ω * (σ / σHat n ω) ^ 2 := by
          dsimp only [Q_hat, Q]
          field_simp [hs_pos.ne', hσ.ne']
        have hq_nn : 0 ≤ Q n ω := mul_nonneg (by positivity)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        have h1m_pos : 0 < 1 - η := by linarith [hη_lt_one]
        calc Q n ω = Q n ω * (1 - η) / (1 - η) := by field_simp [h1m_pos.ne']
          _ ≤ Q n ω * (σ / σHat n ω) ^ 2 / (1 - η) := by
              exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlo hq_nn) h1m_pos.le
          _ = Q_hat n ω / (1 - η) := by rw [← hq_eq]
          _ ≤ c_α / (1 - η) := div_le_div_of_nonneg_right hω h1m_pos.le
      · exact Or.inr hgood
    have hm_lo := (measureReal_mono hsub_lower (measure_ne_top (P n) _)).trans
      (measureReal_union_le _ _)
    have hm_hi := (measureReal_mono hsub_upper (measure_ne_top (P n) _)).trans
      (measureReal_union_le _ _)
    rw [abs_lt] at hn_lo hn_hi hcdf_lo_bd hcdf_hi_bd ⊢
    constructor <;> linarith
  refine ⟨hcov_ball, fun ξ hξ ↦ ?_⟩
  have hev := hcov_ball.eventually (lt_mem_nhds (by linarith : 1 - α - ξ < 1 - α))
  filter_upwards [hev] with n hn
  have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  refine hn.le.trans (measureReal_mono (fun ω ⟨hs_pos, hω⟩ ↦ ?_) (measure_ne_top (P n) _))
  dsimp only [Set.mem_ofPred_eq] at hω ⊢
  refine ⟨hs_pos, fun x ↦ ?_⟩
  let d : Fin J → ℝ := fun j ↦
    seriesRegCoeff (φ n) (fun i ↦ r n i + ε n i ω) j.val - seriesRegCoeff (φ n) (r n) j.val
  let u : Fin J → ℝ := fun j ↦ ψ n x j.val
  have hdiff : r_hat n ω x - r_J n x = d ⬝ᵥ u := by
    simp only [r_hat, r_J, dotProduct, d, u]
    rw [← Finset.sum_sub_distrib, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hcs := abs_dotProduct_le_sqrt_quadForm_posDef (Matrix.PosDef.one (n := Fin J)) d u
  simp only [inv_one, Matrix.one_mulVec] at hcs
  have hd_sq : d ⬝ᵥ d = ∑ j ∈ Finset.range J,
      (seriesRegCoeff (φ n) (fun i ↦ r n i + ε n i ω) j -
        seriesRegCoeff (φ n) (r n) j) ^ 2 := by
    simp only [dotProduct, d, ← sq]
    exact Fin.sum_univ_eq_sum_range (fun j ↦
      (seriesRegCoeff (φ n) (fun i ↦ r n i + ε n i ω) j -
        seriesRegCoeff (φ n) (r n) j) ^ 2) J
  have hu_sq : u ⬝ᵥ u = ∑ j ∈ Finset.range J, ψ n x j ^ 2 := by
    simp only [dotProduct, u, ← sq]
    exact Fin.sum_univ_eq_sum_range (fun j ↦ ψ n x j ^ 2) J
  have hle_dd : d ⬝ᵥ d ≤ c_α * ((σHat n ω) ^ 2 / ((n + 1 : ℕ) : ℝ)) := by
    rw [hd_sq]
    have h1 : d ⬝ᵥ d = ((σHat n ω) ^ 2 / ((n + 1 : ℕ) : ℝ)) * Q_hat n ω := by
      dsimp only [Q_hat]
      rw [hd_sq]
      field_simp [hn_pos.ne', hs_pos.ne']
    rw [hd_sq] at h1
    calc ∑ j ∈ Finset.range J,
          (seriesRegCoeff (φ n) (fun i ↦ r n i + ε n i ω) j -
            seriesRegCoeff (φ n) (r n) j) ^ 2
        = ((σHat n ω) ^ 2 / ((n + 1 : ℕ) : ℝ)) * Q_hat n ω := h1
      _ ≤ ((σHat n ω) ^ 2 / ((n + 1 : ℕ) : ℝ)) * c_α :=
          mul_le_mul_of_nonneg_left hω (by positivity)
      _ = c_α * ((σHat n ω) ^ 2 / ((n + 1 : ℕ) : ℝ)) := mul_comm _ _
  rw [hdiff]
  calc |d ⬝ᵥ u| ≤ √(d ⬝ᵥ d) * √(u ⬝ᵥ u) := hcs
    _ ≤ √(c_α * ((σHat n ω) ^ 2 / ((n + 1 : ℕ) : ℝ))) *
          √(∑ j ∈ Finset.range J, ψ n x j ^ 2) := by
        rw [← hu_sq]
        exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hle_dd) (Real.sqrt_nonneg _)
    _ = √c_α * se_hat n ω x :=
        by rw [Real.sqrt_mul hc_pos.le, mul_assoc, ← Real.sqrt_mul (by positivity)]

/-- **Simultaneous Asymptotic Confidence Band for the True Regression Function `r`**
(Wasserman, Theorem 21.11):
adding any uniform truncation-bias envelope `|r_true n x - r̄_J n x| ≤ B n x` to the
studentized Scheffé asymptotic half-width yields simultaneous asymptotic coverage at level `1 - α`
for `r_true` across all evaluation points `x : ι_x`. -/
theorem seriesReg_simultaneous_asymptotic_band_true {Ω : ℕ → Type*} {Ω₀ ι_x : Type*}
    [∀ n, MeasurableSpace (Ω n)] [MeasurableSpace Ω₀]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    (φ : ∀ n, ℕ → Fin (n + 1) → ℝ) (r : ∀ n, Fin (n + 1) → ℝ)
    (ε : ∀ n, Fin (n + 1) → Ω n → ℝ) (ε₀ : Ω₀ → ℝ) {J : ℕ} (hJ : 0 < J)
    {σ : ℝ} (hσ : 0 < σ)
    (hε_indep : ∀ n, iIndepFun (ε n) (P n))
    (hε_ident : ∀ n (i : Fin (n + 1)), IdentDistrib (ε n i) ε₀ (P n) P₀)
    (hε₀_L2 : MemLp ε₀ 2 P₀) (hε₀_mean : P₀[ε₀] = 0)
    (hε₀_var : Var[ε₀; P₀] = σ ^ 2)
    (hφ_bdd : ∃ B : ℝ, ∀ n (j : Fin J) (i : Fin (n + 1)), |φ n j.val i| ≤ B)
    (hφ_gram : ∀ j k : Fin J,
      Tendsto
        (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ *
          ∑ i : Fin (n + 1), φ n j.val i * φ n k.val i)
        Filter.atTop (𝓝 (if j = k then 1 else 0)))
    (σHat : ∀ n, Ω n → ℝ)
    (hσHat : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n : ℕ ↦ (P n).real {ω | δ ≤ |σHat n ω - σ|}) Filter.atTop (𝓝 0))
    (ψ : ℕ → ι_x → ℕ → ℝ) (r_true : ℕ → ι_x → ℝ) (B : ℕ → ι_x → ℝ)
    (hbias : ∀ n (x : ι_x),
      |r_true n x - ∑ j ∈ Finset.range J, seriesRegCoeff (φ n) (r n) j * ψ n x j| ≤ B n x)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    let c_α : ℝ := (TauCeti.Probability.chiSquaredMeasure (J : ℝ)).quantile (1 - α)
    let r_hat (n : ℕ) (ω : Ω n) (x : ι_x) : ℝ :=
      ∑ j ∈ Finset.range J, seriesRegCoeff (φ n) (fun i ↦ r n i + ε n i ω) j * ψ n x j
    let se_hat (n : ℕ) (ω : Ω n) (x : ι_x) : ℝ :=
      √((σHat n ω) ^ 2 / ((n + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range J, ψ n x j ^ 2)
    ∀ ξ : ℝ, 0 < ξ → ∀ᶠ n : ℕ in Filter.atTop,
      1 - α - ξ ≤ (P n).real {ω | 0 < σHat n ω ∧ ∀ x : ι_x,
        |r_hat n ω x - r_true n x| ≤ √c_α * se_hat n ω x + B n x} := by
  intro c_α r_hat se_hat ξ hξ
  have hband := (seriesReg_simultaneous_asymptotic_band_studentized P φ r ε ε₀ hJ hσ
    hε_indep hε_ident hε₀_L2 hε₀_mean hε₀_var hφ_bdd hφ_gram
    σHat hσHat ψ hα).2 ξ hξ
  refine hband.mono fun n hn ↦
    hn.trans (measureReal_mono (fun ω ⟨hs_pos, hω⟩ ↦ ?_) (measure_ne_top (P n) _))
  refine ⟨hs_pos, fun x ↦ ?_⟩
  calc |r_hat n ω x - r_true n x|
      = |(r_hat n ω x - ∑ j ∈ Finset.range J, seriesRegCoeff (φ n) (r n) j * ψ n x j) -
          (r_true n x - ∑ j ∈ Finset.range J, seriesRegCoeff (φ n) (r n) j * ψ n x j)| := by
        ring_nf
    _ ≤ |r_hat n ω x - ∑ j ∈ Finset.range J, seriesRegCoeff (φ n) (r n) j * ψ n x j| +
        |r_true n x - ∑ j ∈ Finset.range J, seriesRegCoeff (φ n) (r n) j * ψ n x j| :=
        abs_sub _ _
    _ ≤ √c_α * se_hat n ω x + B n x := add_le_add (hω x) (hbias n x)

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
