/-
Copyright (c) 2026 All of Statistics Formalization Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: All of Statistics Formalization Contributors
-/
module

public import AllOfStatistics.Ch03_Expectation
public import AllOfStatistics.Foundations.StochasticOrder
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.Probability.CentralLimitTheorem
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.StrongLaw
public import TauCeti.Probability.CentralLimitTheorem.Multivariate

import AllOfStatistics.Ch04_Inequalities
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Measure.FiniteMeasure.UniformIntegrable
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.MeasureTheory.Measure.Tight.Moment
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Stein.Solution
import TauCeti.Probability.Moments.Determinacy
import TauCeti.Probability.Moments.WeakConvergence

/-!
# Chapter 5: Convergence of Random Variables

Formalization of limit theorems and asymptotic tools from Chapter 5 of Larry Wasserman's
*All of Statistics*:
- **Modes of Convergence** and their hierarchy (Wasserman, Theorems 5.4 & 5.17)
- **Continuous Mapping Theorem** (a.s., in probability, in distribution) and **Slutsky's Theorem**
  for addition, multiplication, and division (Wasserman, Theorem 5.5)
- **Weak & Strong Laws of Large Numbers** (Wasserman, Theorems 5.6 & 5.18, bridged to Mathlib)
- **Univariate & Multivariate Central Limit Theorems** (Wasserman, Theorems 5.8 and 5.12,
  bridged to Mathlib and Tau Ceti)
- **General (Multivariate / Normed-Space) Delta Method** and Gaussian specialization
  (Wasserman, Theorem 5.15)
- **Univariate Delta Method** and its Gaussian specialization (Wasserman, Theorem 5.13)
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix NNReal Topology

namespace AllOfStatistics.Ch05

section DeltaMethod

variable {Ω Ω' ι E F : Type*}
  [MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ : Measure Ω} {μ' : Measure Ω'}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [SecondCountableTopology F] [MeasurableSpace F]
  [BorelSpace F]
  {l : Filter ι} [l.IsCountablyGenerated]

/-- **General (Multivariate / Normed-Space) Delta Method** (Wasserman, Theorem 5.15):
Suppose `aᵢ → +∞` and `aᵢ • (Tᵢ - θ) → Z` in distribution in a normed space `E`.
If `g : E → F` is Fréchet differentiable at `θ` with derivative `L : E →L[ℝ] F`,
and each `g ∘ Tᵢ` is `μ`-a.e. measurable, then
`aᵢ • (g (Tᵢ) - g θ) → L (Z)` in distribution. -/
theorem delta_method {a : ι → ℝ} {T : ι → Ω → E} {θ : E} {Z : Ω' → E}
    {g : E → F} {L : E →L[ℝ] F}
    (ha : Tendsto a l atTop)
    (hT : TendstoInDistribution (fun i ω ↦ a i • (T i ω - θ)) l Z (fun _ ↦ μ) μ')
    (hg : HasFDerivAt g L θ)
    (hgT : ∀ i, AEMeasurable (fun ω ↦ g (T i ω)) μ) :
    TendstoInDistribution (fun i ω ↦ a i • (g (T i ω) - g θ)) l (fun ω ↦ L (Z ω))
      (fun _ ↦ μ) μ' := by
  -- Step 1: By Continuous Mapping Theorem, L (aᵢ • (Tᵢ - θ)) → L(Z) in distribution.
  have hL_dist : TendstoInDistribution (fun i ω ↦ L (a i • (T i ω - θ))) l (fun ω ↦ L (Z ω))
      (fun _ ↦ μ) μ' :=
    hT.continuous_comp L.continuous
  -- Step 2: By tightness, aᵢ • (Tᵢ - θ) = O_p(1), hence Tᵢ - θ → 0 in probability.
  have hBigO : IsBigOP μ (fun i ω ↦ a i • (T i ω - θ)) l (fun _ ↦ 1) :=
    IsBigOP.of_tendstoInDistribution hT
  have ha_pos : ∀ᶠ i in l, 0 < a i := ha.eventually (Ioi_mem_atTop 0)
  have h_inv_zero : Tendsto (fun i ↦ (a i)⁻¹) l (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ha
  have h_sub_o1 : IsLittleOP μ (fun i ω ↦ T i ω - θ) l (fun _ ↦ 1) := by
    have hsmul := hBigO.smul_tendsto_zero h_inv_zero
    intro δ hδ
    refine (hsmul δ hδ).congr' ?_
    filter_upwards [ha_pos] with i hi
    congr 1; ext ω
    simp [inv_smul_smul₀ hi.ne']
  -- Step 3: Show the Taylor remainder aᵢ • (g(Tᵢ) - g θ - L(Tᵢ - θ)) → 0 in probability.
  have h_rem_o1 : IsLittleOP μ
      (fun i ω ↦ a i • (g (T i ω) - g θ) - L (a i • (T i ω - θ))) l (fun _ ↦ 1) := by
    intro ε hε
    rw [ENNReal.tendsto_nhds_zero]
    intro γ hγ
    by_cases hγ_top : γ = ∞
    · exact Eventually.of_forall fun _ ↦ hγ_top ▸ le_top
    have hγ_pos : 0 < γ.toReal := ENNReal.toReal_pos hγ.ne' hγ_top
    obtain ⟨M, hM, hFM⟩ := hBigO (γ.toReal / 2) (half_pos hγ_pos)
    -- Use HasFDerivAt: for η = ε / M > 0, ∃ δ > 0 s.t.
    -- ‖x - θ‖ < δ → ‖g x - g θ - L(x - θ)‖ ≤ (ε / M) ‖x - θ‖
    have h_fderiv := Asymptotics.isLittleO_iff.mp hg.isLittleO (div_pos hε hM)
    rw [Metric.eventually_nhds_iff] at h_fderiv
    obtain ⟨δ, hδ, hδ_bound⟩ := h_fderiv
    have hFδ := (h_sub_o1 (δ / 2) (half_pos hδ)).eventually
      (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hγ_pos)))
    filter_upwards [ha_pos, hFM, hFδ] with i hai hiM hiδ
    have hsub : {ω | ε * |(1 : ℝ)| < ‖a i • (g (T i ω) - g θ) - L (a i • (T i ω - θ))‖} ⊆
        {ω | M * |(1 : ℝ)| < ‖a i • (T i ω - θ)‖} ∪
        {ω | (δ / 2) * |(1 : ℝ)| < ‖T i ω - θ‖} := by
      intro ω hω
      simp only [mem_union, mem_ofPred_eq, abs_one, mul_one] at hω ⊢
      by_contra hnot
      push Not at hnot
      have hdist : dist (T i ω) θ < δ := by
        rw [dist_eq_norm]
        linarith
      have hrem := hδ_bound hdist
      have h_eq : a i • (g (T i ω) - g θ) - L (a i • (T i ω - θ)) =
          a i • (g (T i ω) - g θ - L (T i ω - θ)) := by
        rw [map_smul, ← smul_sub]
      rw [h_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hai] at hω
      have hbound : a i * ‖g (T i ω) - g θ - L (T i ω - θ)‖ ≤ ε := by
        calc a i * ‖g (T i ω) - g θ - L (T i ω - θ)‖
          _ ≤ a i * ((ε / M) * ‖T i ω - θ‖) :=
            mul_le_mul_of_nonneg_left hrem hai.le
          _ = (ε / M) * (a i * ‖T i ω - θ‖) := by ring
          _ = (ε / M) * ‖a i • (T i ω - θ)‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hai]
          _ ≤ (ε / M) * M := mul_le_mul_of_nonneg_left hnot.1 (by positivity)
          _ = ε := div_mul_cancel₀ ε hM.ne'
      linarith
    calc μ {ω | ε * |(1 : ℝ)| < ‖a i • (g (T i ω) - g θ) - L (a i • (T i ω - θ))‖}
      _ ≤ μ ({ω | M * |(1 : ℝ)| < ‖a i • (T i ω - θ)‖} ∪
            {ω | (δ / 2) * |(1 : ℝ)| < ‖T i ω - θ‖}) := measure_mono hsub
      _ ≤ μ {ω | M * |(1 : ℝ)| < ‖a i • (T i ω - θ)‖} +
            μ {ω | (δ / 2) * |(1 : ℝ)| < ‖T i ω - θ‖} := measure_union_le _ _
      _ ≤ ENNReal.ofReal (γ.toReal / 2) + ENNReal.ofReal (γ.toReal / 2) := add_le_add hiM hiδ.le
      _ = γ := by
        rw [← ENNReal.ofReal_add (half_pos hγ_pos).le (half_pos hγ_pos).le, add_halves,
          ENNReal.ofReal_toReal hγ_top]
  -- Step 4: Conclude by Slutsky's perturbation lemma
  -- (`tendstoInDistribution_of_tendstoInMeasure_sub`)
  have h_rem_prob : TendstoInMeasure μ
      ((fun i ω ↦ a i • (g (T i ω) - g θ)) - (fun i ω ↦ L (a i • (T i ω - θ)))) l 0 :=
    isLittleOP_one_iff_tendstoInMeasure.mp h_rem_o1
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ hL_dist h_rem_prob fun i ↦ ?_
  exact ((hgT i).sub aemeasurable_const).const_smul (a i)

/-- **Univariate Delta Method** (Wasserman, Theorem 5.13):
If `aᵢ → +∞`, `aᵢ * (Tᵢ - θ) → Z` in distribution in `ℝ`, and `g : ℝ → ℝ` has derivative
`g'` at `θ`, then `aᵢ * (g (Tᵢ) - g θ) → g' * Z` in distribution. -/
theorem delta_method_real {a : ι → ℝ} {T : ι → Ω → ℝ} {θ : ℝ} {Z : Ω' → ℝ}
    {g : ℝ → ℝ} {g' : ℝ}
    (ha : Tendsto a l atTop)
    (hT : TendstoInDistribution (fun i ω ↦ a i * (T i ω - θ)) l Z (fun _ ↦ μ) μ')
    (hg : HasDerivAt g g' θ)
    (hgT : ∀ i, AEMeasurable (fun ω ↦ g (T i ω)) μ) :
    TendstoInDistribution (fun i ω ↦ a i * (g (T i ω) - g θ)) l (fun ω ↦ g' * Z ω)
      (fun _ ↦ μ) μ' := by
  have h := delta_method (E := ℝ) (F := ℝ) ha
    (by simpa [smul_eq_mul] using hT) hg.hasFDerivAt hgT
  simpa [smul_eq_mul, mul_comm] using h

/-- **Univariate Gaussian Delta Method** (Wasserman, Theorem 5.13, normal limit form):
If `√n * (Tₙ - θ) → N(0, v)` in distribution and `g` is differentiable at `θ` with
derivative `g'`, then `√n * (g(Tₙ) - g θ) → N(0, (g')² * v)` in distribution. -/
theorem delta_method_gaussianReal {Ω'' : Type*} [MeasurableSpace Ω'']
    {μ'' : Measure Ω''} [IsProbabilityMeasure μ'']
    {T : ℕ → Ω → ℝ} {θ : ℝ} {Z : Ω' → ℝ} {W : Ω'' → ℝ}
    {v : ℝ≥0} {g : ℝ → ℝ} {g' : ℝ}
    (hZ : HasLaw Z (gaussianReal 0 v) μ')
    (hW : HasLaw W (gaussianReal 0 (NNReal.mk (g' ^ 2) (sq_nonneg _) * v)) μ'')
    (hT : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * (T n ω - θ)) atTop Z
      (fun _ ↦ μ) μ')
    (hg : HasDerivAt g g' θ)
    (hgT : ∀ n, AEMeasurable (fun ω ↦ g (T n ω)) μ) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * (g (T n ω) - g θ)) atTop W
      (fun _ ↦ μ) μ'' := by
  have ha : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h1 := delta_method_real ha hT hg hgT
  have h_law_mul : μ'.map (fun ω ↦ g' * Z ω) = μ''.map W := by
    change Measure.map ((fun x ↦ g' * x) ∘ Z) μ' = μ''.map W
    rw [hW.map_eq, ← AEMeasurable.map_map_of_aemeasurable (measurable_const_mul g').aemeasurable
      hZ.aemeasurable, hZ.map_eq, gaussianReal_map_const_mul]
    simp [mul_zero]
  refine ⟨h1.forall_aemeasurable, hW.aemeasurable, ?_⟩
  have h_eq : (⟨μ'.map (fun ω ↦ g' * Z ω), inferInstance⟩ : ProbabilityMeasure ℝ) =
      ⟨μ''.map W, inferInstance⟩ := Subtype.ext h_law_mul
  exact h_eq ▸ h1.tendsto

/-- **Scalar Multivariate Gaussian Delta Method** (Wasserman, Theorem 5.15):
If `√n • (Tₙ - θ) →ᵈ N(0, Σ)` in `ℝᵖ` (`S.PosSemidef`) and `g : ℝᵖ → ℝ` is Fréchet
differentiable at `θ` with gradient `∇g` (`L x = ∑ j, x j * L (e_j)`), then
`√n * (g(Tₙ) - g θ) →ᵈ N(0, ∇gᵀ Σ ∇g)`. -/
theorem delta_method_multivariateGaussian_real {Ω'' : Type*} [MeasurableSpace Ω'']
    {μ'' : Measure Ω''} [IsProbabilityMeasure μ''] {p : ℕ}
    {T : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {θ : EuclideanSpace ℝ (Fin p)}
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef)
    {W : Ω' → EuclideanSpace ℝ (Fin p)} (hW : HasLaw W (multivariateGaussian 0 S) μ')
    (hT : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (T n ω - θ)) atTop W
      (fun _ ↦ μ) μ')
    {g : EuclideanSpace ℝ (Fin p) → ℝ} {L : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ}
    (hg : HasFDerivAt g L θ) (hgT : ∀ n, AEMeasurable (fun ω ↦ g (T n ω)) μ)
    {Z : Ω'' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0
      (((fun j : Fin p ↦ L (EuclideanSpace.single j 1)) ⬝ᵥ
        (S *ᵥ fun j : Fin p ↦ L (EuclideanSpace.single j 1)))).toNNReal) μ'') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * (g (T n ω) - g θ)) atTop Z
      (fun _ ↦ μ) μ'' := by
  have ha : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hdelta := delta_method ha hT hg hgT
  let grad : Fin p → ℝ := fun j ↦ L (EuclideanSpace.single j 1)
  let J : Matrix (Fin 1) (Fin p) ℝ := Matrix.of fun _ j ↦ grad j
  have hL_eq : ∀ x : EuclideanSpace ℝ (Fin p), L x = (J.toEuclideanLin x) 0 := by
    intro x
    have hx : x = ∑ j : Fin p, x j • EuclideanSpace.single j (1 : ℝ) := by
      ext i
      simp [EuclideanSpace.single, Pi.single_apply]
    conv_lhs => rw [hx, map_sum]
    simp only [map_smul, smul_eq_mul, J, Matrix.toEuclideanLin, grad]
    change ∑ j : Fin p, x j * L (EuclideanSpace.single j 1) =
      ((Matrix.of fun (_ : Fin 1) j ↦ L (EuclideanSpace.single j 1)) *ᵥ x.ofLp) 0
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have haff := hW.affine_multivariateGaussian hS J 0
  have hS_J : (J * S * Jᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hS.mul_mul_conjTranspose_same J
  have hvar_eq : (J * S * Jᵀ) 0 0 = grad ⬝ᵥ (S *ᵥ grad) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, J, Matrix.of_apply, dotProduct,
      Matrix.mulVec, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [mul_assoc, ← Finset.mul_sum]
  have hlaw_L : μ'.map (fun ω ↦ L (W ω)) = μ''.map Z := by
    have hfun : (fun ω ↦ L (W ω)) = (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) ∘
        (fun ω ↦ J.toEuclideanLin (W ω) + 0) := by
      ext ω; simp [hL_eq]
    rw [hfun]
    have hcont0 : Continuous (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) :=
      (EuclideanSpace.proj 0).continuous
    rw [← AEMeasurable.map_map_of_aemeasurable hcont0.measurable.aemeasurable
      haff.aemeasurable, haff.map_eq]
    have hm := (measurePreserving_eval_multivariateGaussian
      (μ := J.toEuclideanLin 0 + 0) hS_J (i := 0)).map_eq
    simpa [hvar_eq, hZ.map_eq] using hm
  refine ⟨by simpa [smul_eq_mul] using hdelta.forall_aemeasurable, hZ.aemeasurable, ?_⟩
  have h_eq : (⟨μ'.map (fun ω ↦ L (W ω)), inferInstance⟩ : ProbabilityMeasure ℝ) =
      ⟨μ''.map Z, inferInstance⟩ := Subtype.ext hlaw_L
  simpa [smul_eq_mul] using h_eq ▸ hdelta.tendsto

/-- **Vector Multivariate Gaussian Delta Method** (Wasserman, Theorem 5.15):
If `√n • (Tₙ - θ) →ᵈ N(0, Σ)` in `ℝᵖ` and `g : ℝᵖ → ℝ^q` is Fréchet differentiable at `θ`
with Jacobian matrix `J : Matrix (Fin q) (Fin p) ℝ`, then
`√n • (g(Tₙ) - g θ) →ᵈ N(0, J Σ Jᵀ)`. -/
theorem delta_method_multivariateGaussian {Ω'' : Type*} [MeasurableSpace Ω'']
    {μ'' : Measure Ω''} [IsProbabilityMeasure μ''] {p q : ℕ}
    {T : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {θ : EuclideanSpace ℝ (Fin p)}
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef)
    {W : Ω' → EuclideanSpace ℝ (Fin p)} (hW : HasLaw W (multivariateGaussian 0 S) μ')
    (hT : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (T n ω - θ)) atTop W
      (fun _ ↦ μ) μ')
    {g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q)}
    {J : Matrix (Fin q) (Fin p) ℝ}
    (hg : HasFDerivAt g J.toEuclideanLin.toContinuousLinearMap θ)
    (hgT : ∀ n, AEMeasurable (fun ω ↦ g (T n ω)) μ)
    {Z : Ω'' → EuclideanSpace ℝ (Fin q)}
    (hZ : HasLaw Z (multivariateGaussian 0 (J * S * Jᵀ)) μ'') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (g (T n ω) - g θ)) atTop Z
      (fun _ ↦ μ) μ'' := by
  have ha : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hdelta := delta_method ha hT hg hgT
  have haff := hW.affine_multivariateGaussian hS J 0
  have hlaw : μ'.map (fun ω ↦ J.toEuclideanLin.toContinuousLinearMap (W ω)) = μ''.map Z := by
    simpa [hZ.map_eq] using haff.map_eq
  refine ⟨hdelta.forall_aemeasurable, hZ.aemeasurable, ?_⟩
  have h_eq : (⟨μ'.map (fun ω ↦ J.toEuclideanLin.toContinuousLinearMap (W ω)),
      inferInstance⟩ : ProbabilityMeasure (EuclideanSpace ℝ (Fin q))) =
      ⟨μ''.map Z, inferInstance⟩ := Subtype.ext hlaw
  exact h_eq ▸ hdelta.tendsto

end DeltaMethod

section IndexedDeltaMethod

private theorem tendstoInDistribution_of_isLittleOPIndexed_sub {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (μ i)] {Ω' F : Type*} [MeasurableSpace Ω']
    {μ' : Measure Ω'} [IsProbabilityMeasure μ'] [MeasurableSpace F] [SeminormedAddCommGroup F]
    [SecondCountableTopology F] [BorelSpace F] {l : Filter ι} [l.IsCountablyGenerated]
    {A B : ∀ i, Ω i → F} {Z : Ω' → F}
    (hAZ : TendstoInDistribution A l Z μ μ')
    (hsub : IsLittleOPIndexed μ (fun i ω ↦ B i ω - A i ω) l (fun _ ↦ 1))
    (hB : ∀ i, AEMeasurable (B i) (μ i)) :
    TendstoInDistribution B l Z μ μ' := by
  have hZ : AEMeasurable Z μ' := hAZ.aemeasurable_limit
  have hA : ∀ i, AEMeasurable (A i) (μ i) := hAZ.forall_aemeasurable
  let x₀ : F := 0
  let μB : ι → ProbabilityMeasure F := fun i ↦
    ⟨(μ i).map (B i), (Measure.isProbabilityMeasure_map_iff (hB i)).mpr inferInstance⟩
  let μZ : ProbabilityMeasure F :=
    ⟨μ'.map Z, (Measure.isProbabilityMeasure_map_iff hZ).mpr inferInstance⟩
  suffices hlim : Tendsto μB l (𝓝 μZ) from ⟨hB, hZ, hlim⟩
  rw [tendsto_iff_forall_lipschitz_integral_tendsto]
  rintro F_lip ⟨M, hF_bd⟩ ⟨L, hF_lip⟩
  change Tendsto (fun i ↦ ∫ ω, F_lip ω ∂((μ i).map (B i))) l
    (𝓝 (∫ ω, F_lip ω ∂(μ'.map Z)))
  have hF_cont : Continuous F_lip := hF_lip.continuous
  obtain rfl | hL := eq_zero_or_pos L
  · simp only [LipschitzWith.zero_iff] at hF_lip
    have hconst : F_lip = fun _ ↦ F_lip x₀ := funext fun y ↦ hF_lip y x₀
    rw [hconst]
    simp only [integral_const, probReal_univ, one_smul, tendsto_const_nhds]
  simp_rw [Metric.tendsto_nhds, Real.dist_eq]
  suffices ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l,
      |∫ ω, F_lip ω ∂((μ i).map (B i)) - ∫ ω, F_lip ω ∂(μ'.map Z)| < L * ε by
    intro ε hε
    convert this (ε / L) (by positivity) using 2
    field_simp
  intro ε hε
  have h_bd_val : ∀ y : F, ‖F_lip y‖ ≤ ‖F_lip x₀‖ + M := fun y ↦ by
    have h1 := hF_bd y x₀
    rw [Real.dist_eq] at h1
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    linarith [abs_sub_abs_le_abs_sub (F_lip y) (F_lip x₀)]
  have h_le : ∀ i, |∫ ω, F_lip ω ∂((μ i).map (B i)) - ∫ ω, F_lip ω ∂(μ'.map Z)| ≤
      (L : ℝ) * (ε / 2) + M * (μ i).real {x | ε / 2 ≤ ‖B i x - A i x‖} +
        |∫ ω, F_lip ω ∂((μ i).map (A i)) - ∫ ω, F_lip ω ∂(μ'.map Z)| := by
    intro i
    refine (abs_sub_le (∫ ω, F_lip ω ∂((μ i).map (B i)))
      (∫ ω, F_lip ω ∂((μ i).map (A i))) (∫ ω, F_lip ω ∂(μ'.map Z))).trans ?_
    gcongr
    have h_int_B : Integrable (fun x ↦ F_lip (B i x)) (μ i) :=
      Integrable.of_bound (hF_cont.measurable.comp_aemeasurable (hB i)).aestronglyMeasurable
        (‖F_lip x₀‖ + M) (ae_of_all _ fun a ↦ h_bd_val (B i a))
    have h_int_A : Integrable (fun x ↦ F_lip (A i x)) (μ i) :=
      Integrable.of_bound (hF_cont.measurable.comp_aemeasurable (hA i)).aestronglyMeasurable
        (‖F_lip x₀‖ + M) (ae_of_all _ fun a ↦ h_bd_val (A i a))
    have h_int_sub : Integrable (fun a ↦ ‖F_lip (B i a) - F_lip (A i a)‖) (μ i) :=
      (h_int_B.sub h_int_A).norm
    have hS : NullMeasurableSet {x | ‖B i x - A i x‖ < ε / 2} (μ i) :=
      nullMeasurableSet_lt (continuous_norm.measurable.comp_aemeasurable ((hB i).sub (hA i)))
        aemeasurable_const
    rw [integral_map (hB i) hF_cont.aestronglyMeasurable,
      integral_map (hA i) hF_cont.aestronglyMeasurable,
      ← integral_sub h_int_B h_int_A, ← Real.norm_eq_abs]
    calc ‖∫ a, (F_lip (B i a) - F_lip (A i a)) ∂(μ i)‖
        ≤ ∫ a, ‖F_lip (B i a) - F_lip (A i a)‖ ∂(μ i) := norm_integral_le_integral_norm _
      _ = ∫ a in {x | ‖B i x - A i x‖ < ε / 2}, ‖F_lip (B i a) - F_lip (A i a)‖ ∂(μ i) +
            ∫ a in {x | ε / 2 ≤ ‖B i x - A i x‖},
              ‖F_lip (B i a) - F_lip (A i a)‖ ∂(μ i) := by
          symm
          simp_rw [← not_lt]
          exact integral_add_compl₀ hS h_int_sub
      _ ≤ ∫ _ in {x | ‖B i x - A i x‖ < ε / 2}, (L : ℝ) * (ε / 2) ∂(μ i) +
            ∫ _ in {x | ε / 2 ≤ ‖B i x - A i x‖}, M ∂(μ i) := by
          refine add_le_add ?_ ?_
          · refine setIntegral_mono_on₀ h_int_sub.integrableOn integrableOn_const hS fun x hx ↦ ?_
            exact hF_lip.norm_sub_le_of_le hx.le
          · refine setIntegral_mono h_int_sub.integrableOn integrableOn_const fun a ↦ ?_
            rw [Real.norm_eq_abs, ← Real.dist_eq]
            exact hF_bd (B i a) (A i a)
      _ = (L : ℝ) * (ε / 2) * (μ i).real {x | ‖B i x - A i x‖ < ε / 2} +
            M * (μ i).real {x | ε / 2 ≤ ‖B i x - A i x‖} := by
          simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply,
            Set.univ_inter, smul_eq_mul]
          ring
      _ ≤ (L : ℝ) * (ε / 2) + M * (μ i).real {x | ε / 2 ≤ ‖B i x - A i x‖} := by
          have hle1 : (μ i).real {x | ‖B i x - A i x‖ < ε / 2} ≤ 1 := measureReal_le_one
          have hnn : (0 : ℝ) ≤ (L : ℝ) * (ε / 2) := by positivity
          exact add_le_add (mul_le_of_le_one_right hnn hle1) le_rfl
  let μA : ι → ProbabilityMeasure F := fun i ↦
    ⟨(μ i).map (A i), (Measure.isProbabilityMeasure_map_iff (hA i)).mpr inferInstance⟩
  have hXZ_tend : Tendsto μA l (𝓝 μZ) := hAZ.tendsto
  rw [tendsto_iff_forall_lipschitz_integral_tendsto] at hXZ_tend
  have hF_tend : Tendsto
      (fun i ↦ |∫ ω, F_lip ω ∂((μ i).map (A i)) - ∫ ω, F_lip ω ∂(μ'.map Z)|) l (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp (hXZ_tend F_lip ⟨M, hF_bd⟩ ⟨L, hF_lip⟩)
  have h_sub_real :
      Tendsto (fun i ↦ (μ i).real {x | ε / 2 ≤ ‖B i x - A i x‖}) l (𝓝 0) := by
    have h4 : Tendsto (fun i ↦ (μ i).real {x | (ε / 4) * |(1 : ℝ)| < ‖B i x - A i x‖})
        l (𝓝 0) := by
      simp_rw [measureReal_def]
      rw [← ENNReal.toReal_zero]
      exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hsub (ε / 4) (by linarith))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h4
      (fun _ ↦ measureReal_nonneg) (fun i ↦ measureReal_mono fun x hx ↦ ?_)
    simp only [mem_ofPred_eq, abs_one, mul_one] at hx ⊢
    linarith
  have h_tend : Tendsto (fun i ↦ (L : ℝ) * (ε / 2) +
      M * (μ i).real {x | ε / 2 ≤ ‖B i x - A i x‖} +
        |∫ ω, F_lip ω ∂((μ i).map (A i)) - ∫ ω, F_lip ω ∂(μ'.map Z)|)
      l (𝓝 ((L : ℝ) * ε / 2)) := by
    have hlim_eq : (L : ℝ) * (ε / 2) + M * 0 + 0 = (L : ℝ) * ε / 2 := by ring
    rw [← hlim_eq]
    exact (tendsto_const_nhds.add (h_sub_real.const_mul M)).add hF_tend
  have hlt : (L : ℝ) * ε / 2 < L * ε := half_lt_self (by positivity)
  filter_upwards [h_tend.eventually_lt_const hlt] with i hi using (h_le i).trans_lt hi

/-- **Indexed-Space General (Multivariate / Normed-Space) Delta Method** (Wasserman, Theorem 5.15):
on arbitrary `ι`-indexed probability spaces `(Ωᵢ, μᵢ)` (including `ℕ`-indexed sample spaces), if
`aᵢ → +∞`, `aᵢ • (Tᵢ - θ) → Z` in distribution, `g : E → F` has Fréchet derivative `L` at `θ`,
and each `g ∘ Tᵢ` is `μᵢ`-a.e. measurable, then `aᵢ • (g (Tᵢ) - g θ) → L (Z)` in distribution. -/
theorem delta_method_indexed {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    {Ω' E F : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [SecondCountableTopology F] [MeasurableSpace F]
    [BorelSpace F] {l : Filter ι} [l.IsCountablyGenerated] {a : ι → ℝ} {T : ∀ i, Ω i → E}
    {θ : E} {Z : Ω' → E} {g : E → F} {L : E →L[ℝ] F}
    (ha : Tendsto a l atTop)
    (hT : TendstoInDistribution (fun i ω ↦ a i • (T i ω - θ)) l Z μ μ')
    (hg : HasFDerivAt g L θ)
    (hgT : ∀ i, AEMeasurable (fun ω ↦ g (T i ω)) (μ i)) :
    TendstoInDistribution (fun i ω ↦ a i • (g (T i ω) - g θ)) l (fun ω ↦ L (Z ω)) μ μ' := by
  have hL_dist : TendstoInDistribution (fun i ω ↦ L (a i • (T i ω - θ))) l
      (fun ω ↦ L (Z ω)) μ μ' :=
    hT.continuous_comp L.continuous
  have hBigO : IsBigOPIndexed μ (fun i ω ↦ a i • (T i ω - θ)) l (fun _ ↦ 1) :=
    IsBigOPIndexed.of_tendstoInDistribution hT
  have ha_pos : ∀ᶠ i in l, 0 < a i := ha.eventually (Ioi_mem_atTop 0)
  have h_inv_zero : Tendsto (fun i ↦ (a i)⁻¹) l (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ha
  have h_sub_o1 : IsLittleOPIndexed μ (fun i ω ↦ T i ω - θ) l (fun _ ↦ 1) := by
    have hsmul := hBigO.smul_tendsto_zero h_inv_zero
    intro δ hδ
    refine (hsmul δ hδ).congr' ?_
    filter_upwards [ha_pos] with i hi
    congr 1; ext ω
    simp [inv_smul_smul₀ hi.ne']
  have h_rem_o1 : IsLittleOPIndexed μ
      (fun i ω ↦ a i • (g (T i ω) - g θ) - L (a i • (T i ω - θ))) l (fun _ ↦ 1) := by
    intro ε hε
    rw [ENNReal.tendsto_nhds_zero]
    intro γ hγ
    by_cases hγ_top : γ = ∞
    · exact Eventually.of_forall fun _ ↦ hγ_top ▸ le_top
    have hγ_pos : 0 < γ.toReal := ENNReal.toReal_pos hγ.ne' hγ_top
    obtain ⟨M, hM, hFM⟩ := hBigO (γ.toReal / 2) (half_pos hγ_pos)
    have h_fderiv := Asymptotics.isLittleO_iff.mp hg.isLittleO (div_pos hε hM)
    rw [Metric.eventually_nhds_iff] at h_fderiv
    obtain ⟨δ, hδ, hδ_bound⟩ := h_fderiv
    have hFδ := (h_sub_o1 (δ / 2) (half_pos hδ)).eventually
      (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hγ_pos)))
    filter_upwards [ha_pos, hFM, hFδ] with i hai hiM hiδ
    have hsub : {ω | ε * |(1 : ℝ)| < ‖a i • (g (T i ω) - g θ) - L (a i • (T i ω - θ))‖} ⊆
        {ω | M * |(1 : ℝ)| < ‖a i • (T i ω - θ)‖} ∪
        {ω | (δ / 2) * |(1 : ℝ)| < ‖T i ω - θ‖} := by
      intro ω hω
      simp only [mem_union, mem_ofPred_eq, abs_one, mul_one] at hω ⊢
      by_contra hnot
      push Not at hnot
      have hdist : dist (T i ω) θ < δ := by
        rw [dist_eq_norm]
        linarith
      have hrem := hδ_bound hdist
      have h_eq : a i • (g (T i ω) - g θ) - L (a i • (T i ω - θ)) =
          a i • (g (T i ω) - g θ - L (T i ω - θ)) := by
        rw [map_smul, ← smul_sub]
      rw [h_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hai] at hω
      have hbound : a i * ‖g (T i ω) - g θ - L (T i ω - θ)‖ ≤ ε := by
        calc a i * ‖g (T i ω) - g θ - L (T i ω - θ)‖
          _ ≤ a i * ((ε / M) * ‖T i ω - θ‖) :=
            mul_le_mul_of_nonneg_left hrem hai.le
          _ = (ε / M) * (a i * ‖T i ω - θ‖) := by ring
          _ = (ε / M) * ‖a i • (T i ω - θ)‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hai]
          _ ≤ (ε / M) * M := mul_le_mul_of_nonneg_left hnot.1 (by positivity)
          _ = ε := div_mul_cancel₀ ε hM.ne'
      linarith
    calc μ i {ω | ε * |(1 : ℝ)| < ‖a i • (g (T i ω) - g θ) - L (a i • (T i ω - θ))‖}
      _ ≤ μ i ({ω | M * |(1 : ℝ)| < ‖a i • (T i ω - θ)‖} ∪
            {ω | (δ / 2) * |(1 : ℝ)| < ‖T i ω - θ‖}) := measure_mono hsub
      _ ≤ μ i {ω | M * |(1 : ℝ)| < ‖a i • (T i ω - θ)‖} +
            μ i {ω | (δ / 2) * |(1 : ℝ)| < ‖T i ω - θ‖} := measure_union_le _ _
      _ ≤ ENNReal.ofReal (γ.toReal / 2) + ENNReal.ofReal (γ.toReal / 2) := add_le_add hiM hiδ.le
      _ = γ := by
        rw [← ENNReal.ofReal_add (half_pos hγ_pos).le (half_pos hγ_pos).le, add_halves,
          ENNReal.ofReal_toReal hγ_top]
  exact tendstoInDistribution_of_isLittleOPIndexed_sub hL_dist h_rem_o1 fun i ↦
    ((hgT i).sub aemeasurable_const).const_smul (a i)

/-- **Indexed-Space Univariate Delta Method** (Wasserman, Theorem 5.13):
across `(Ωᵢ, μᵢ)`, if `aᵢ → +∞`, `aᵢ * (Tᵢ - θ) → Z` in distribution in `ℝ`, and `g : ℝ → ℝ` has
derivative `g'` at `θ`, then `aᵢ * (g (Tᵢ) - g θ) → g' * Z` in distribution. -/
theorem delta_method_real_indexed {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {l : Filter ι} [l.IsCountablyGenerated] {a : ι → ℝ} {T : ∀ i, Ω i → ℝ} {θ : ℝ}
    {Z : Ω' → ℝ} {g : ℝ → ℝ} {g' : ℝ}
    (ha : Tendsto a l atTop)
    (hT : TendstoInDistribution (fun i ω ↦ a i * (T i ω - θ)) l Z μ μ')
    (hg : HasDerivAt g g' θ)
    (hgT : ∀ i, AEMeasurable (fun ω ↦ g (T i ω)) (μ i)) :
    TendstoInDistribution (fun i ω ↦ a i * (g (T i ω) - g θ)) l (fun ω ↦ g' * Z ω) μ μ' := by
  have h := delta_method_indexed (E := ℝ) (F := ℝ) ha
    (by simpa [smul_eq_mul] using hT) hg.hasFDerivAt hgT
  simpa [smul_eq_mul, mul_comm] using h

/-- **Indexed-Space Univariate Gaussian Delta Method** (Wasserman, Theorem 5.13):
across `(Ωₙ, μₙ)`, if `√n * (Tₙ - θ) →ᵈ N(0, v)` and `g` is differentiable at `θ` with
derivative `g'`, then `√n * (g(Tₙ) - g θ) →ᵈ N(0, (g')² * v)`. -/
theorem delta_method_gaussianReal_indexed {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {Ω' Ω'' : Type*} [MeasurableSpace Ω'] [MeasurableSpace Ω'']
    {μ' : Measure Ω'} {μ'' : Measure Ω''} [IsProbabilityMeasure μ'] [IsProbabilityMeasure μ'']
    {T : ∀ n, Ω n → ℝ} {θ : ℝ} {Z : Ω' → ℝ} {W : Ω'' → ℝ}
    {v : ℝ≥0} {g : ℝ → ℝ} {g' : ℝ}
    (hZ : HasLaw Z (gaussianReal 0 v) μ')
    (hW : HasLaw W (gaussianReal 0 (NNReal.mk (g' ^ 2) (sq_nonneg _) * v)) μ'')
    (hT : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * (T n ω - θ)) atTop Z μ μ')
    (hg : HasDerivAt g g' θ)
    (hgT : ∀ n, AEMeasurable (fun ω ↦ g (T n ω)) (μ n)) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * (g (T n ω) - g θ)) atTop W μ μ'' := by
  have ha : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h1 := delta_method_real_indexed ha hT hg hgT
  have h_law_mul : μ'.map (fun ω ↦ g' * Z ω) = μ''.map W := by
    change Measure.map ((fun x ↦ g' * x) ∘ Z) μ' = μ''.map W
    rw [hW.map_eq, ← AEMeasurable.map_map_of_aemeasurable (measurable_const_mul g').aemeasurable
      hZ.aemeasurable, hZ.map_eq, gaussianReal_map_const_mul]
    simp [mul_zero]
  refine ⟨h1.forall_aemeasurable, hW.aemeasurable, ?_⟩
  have h_eq : (⟨μ'.map (fun ω ↦ g' * Z ω), inferInstance⟩ : ProbabilityMeasure ℝ) =
      ⟨μ''.map W, inferInstance⟩ := Subtype.ext h_law_mul
  exact h_eq ▸ h1.tendsto

/-- **Indexed-Space Scalar Multivariate Gaussian Delta Method** (Wasserman, Theorem 5.15):
across `(Ωₙ, μₙ)`, if `√n • (Tₙ - θ) →ᵈ N(0, Σ)` in `ℝᵖ` and `g : ℝᵖ → ℝ` has Fréchet
derivative `L` at `θ`, then `√n * (g(Tₙ) - g θ) →ᵈ N(0, ∇gᵀ Σ ∇g)`. -/
theorem delta_method_multivariateGaussian_real_indexed {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {Ω' Ω'' : Type*} [MeasurableSpace Ω'] [MeasurableSpace Ω'']
    {μ' : Measure Ω'} {μ'' : Measure Ω''} [IsProbabilityMeasure μ'] [IsProbabilityMeasure μ'']
    {p : ℕ} {T : ∀ n, Ω n → EuclideanSpace ℝ (Fin p)} {θ : EuclideanSpace ℝ (Fin p)}
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef)
    {W : Ω' → EuclideanSpace ℝ (Fin p)} (hW : HasLaw W (multivariateGaussian 0 S) μ')
    (hT : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (T n ω - θ)) atTop W μ μ')
    {g : EuclideanSpace ℝ (Fin p) → ℝ} {L : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ}
    (hg : HasFDerivAt g L θ) (hgT : ∀ n, AEMeasurable (fun ω ↦ g (T n ω)) (μ n))
    {Z : Ω'' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0
      (((fun j : Fin p ↦ L (EuclideanSpace.single j 1)) ⬝ᵥ
        (S *ᵥ fun j : Fin p ↦ L (EuclideanSpace.single j 1)))).toNNReal) μ'') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * (g (T n ω) - g θ)) atTop Z μ μ'' := by
  have ha : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hdelta := delta_method_indexed ha hT hg hgT
  let grad : Fin p → ℝ := fun j ↦ L (EuclideanSpace.single j 1)
  let J : Matrix (Fin 1) (Fin p) ℝ := Matrix.of fun _ j ↦ grad j
  have hL_eq : ∀ x : EuclideanSpace ℝ (Fin p), L x = (J.toEuclideanLin x) 0 := by
    intro x
    have hx : x = ∑ j : Fin p, x j • EuclideanSpace.single j (1 : ℝ) := by
      ext i
      simp [EuclideanSpace.single, Pi.single_apply]
    conv_lhs => rw [hx, map_sum]
    simp only [map_smul, smul_eq_mul, J, Matrix.toEuclideanLin, grad]
    change ∑ j : Fin p, x j * L (EuclideanSpace.single j 1) =
      ((Matrix.of fun (_ : Fin 1) j ↦ L (EuclideanSpace.single j 1)) *ᵥ x.ofLp) 0
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have haff := hW.affine_multivariateGaussian hS J 0
  have hS_J : (J * S * Jᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hS.mul_mul_conjTranspose_same J
  have hvar_eq : (J * S * Jᵀ) 0 0 = grad ⬝ᵥ (S *ᵥ grad) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, J, Matrix.of_apply, dotProduct,
      Matrix.mulVec, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [mul_assoc, ← Finset.mul_sum]
  have hlaw_L : μ'.map (fun ω ↦ L (W ω)) = μ''.map Z := by
    have hfun : (fun ω ↦ L (W ω)) = (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) ∘
        (fun ω ↦ J.toEuclideanLin (W ω) + 0) := by
      ext ω; simp [hL_eq]
    rw [hfun]
    have hcont0 : Continuous (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) :=
      (EuclideanSpace.proj 0).continuous
    rw [← AEMeasurable.map_map_of_aemeasurable hcont0.measurable.aemeasurable
      haff.aemeasurable, haff.map_eq]
    have hm := (measurePreserving_eval_multivariateGaussian
      (μ := J.toEuclideanLin 0 + 0) hS_J (i := 0)).map_eq
    simpa [hvar_eq, hZ.map_eq] using hm
  refine ⟨by simpa [smul_eq_mul] using hdelta.forall_aemeasurable, hZ.aemeasurable, ?_⟩
  have h_eq : (⟨μ'.map (fun ω ↦ L (W ω)), inferInstance⟩ : ProbabilityMeasure ℝ) =
      ⟨μ''.map Z, inferInstance⟩ := Subtype.ext hlaw_L
  simpa [smul_eq_mul] using h_eq ▸ hdelta.tendsto

/-- **Indexed-Space Vector Multivariate Gaussian Delta Method** (Wasserman, Theorem 5.15):
across `(Ωₙ, μₙ)`, if `√n • (Tₙ - θ) →ᵈ N(0, Σ)` in `ℝᵖ` and `g : ℝᵖ → ℝ^q` is Fréchet
differentiable at `θ` with Jacobian `J`, then `√n • (g(Tₙ) - g θ) →ᵈ N(0, J Σ Jᵀ)`. -/
theorem delta_method_multivariateGaussian_indexed {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {Ω' Ω'' : Type*} [MeasurableSpace Ω'] [MeasurableSpace Ω'']
    {μ' : Measure Ω'} {μ'' : Measure Ω''} [IsProbabilityMeasure μ'] [IsProbabilityMeasure μ'']
    {p q : ℕ} {T : ∀ n, Ω n → EuclideanSpace ℝ (Fin p)} {θ : EuclideanSpace ℝ (Fin p)}
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef)
    {W : Ω' → EuclideanSpace ℝ (Fin p)} (hW : HasLaw W (multivariateGaussian 0 S) μ')
    (hT : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (T n ω - θ)) atTop W μ μ')
    {g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q)}
    {J : Matrix (Fin q) (Fin p) ℝ}
    (hg : HasFDerivAt g J.toEuclideanLin.toContinuousLinearMap θ)
    (hgT : ∀ n, AEMeasurable (fun ω ↦ g (T n ω)) (μ n))
    {Z : Ω'' → EuclideanSpace ℝ (Fin q)}
    (hZ : HasLaw Z (multivariateGaussian 0 (J * S * Jᵀ)) μ'') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (g (T n ω) - g θ)) atTop Z μ μ'' := by
  have ha : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hdelta := delta_method_indexed ha hT hg hgT
  have haff := hW.affine_multivariateGaussian hS J 0
  have hlaw : μ'.map (fun ω ↦ J.toEuclideanLin.toContinuousLinearMap (W ω)) = μ''.map Z := by
    simpa [hZ.map_eq] using haff.map_eq
  refine ⟨hdelta.forall_aemeasurable, hZ.aemeasurable, ?_⟩
  have h_eq : (⟨μ'.map (fun ω ↦ J.toEuclideanLin.toContinuousLinearMap (W ω)),
      inferInstance⟩ : ProbabilityMeasure (EuclideanSpace ℝ (Fin q))) =
      ⟨μ''.map Z, inferInstance⟩ := Subtype.ext hlaw
  exact h_eq ▸ hdelta.tendsto

end IndexedDeltaMethod

section SlutskyAndLLN

variable {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ : Measure Ω} {μ' : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
  {l : Filter ι} [l.IsCountablyGenerated]

/-- **Slutsky's Theorem (Addition)** (Wasserman, Theorem 5.5(c)):
If `Xᵢ → Z` in distribution and `Yᵢ → c` in probability, then `Xᵢ + Yᵢ → Z + c`
in distribution. -/
theorem slutsky_add {X Y : ι → Ω → ℝ} {Z : Ω' → ℝ} {c : ℝ}
    (hX : TendstoInDistribution X l Z (fun _ ↦ μ) μ')
    (hY : TendstoInMeasure μ Y l (fun _ ↦ c))
    (hY_meas : ∀ i, AEMeasurable (Y i) μ) :
    TendstoInDistribution (fun i ω ↦ X i ω + Y i ω) l (fun ω ↦ Z ω + c) (fun _ ↦ μ) μ' :=
  hX.add_of_tendstoInMeasure_const hY hY_meas

/-- **Slutsky's Theorem (Multiplication)** (Wasserman, Theorem 5.5(e)):
If `Xᵢ → Z` in distribution and `Yᵢ → c` in probability, then `Xᵢ * Yᵢ → c * Z`
in distribution. -/
theorem slutsky_mul {X Y : ι → Ω → ℝ} {Z : Ω' → ℝ} {c : ℝ}
    (hX : TendstoInDistribution X l Z (fun _ ↦ μ) μ')
    (hY : TendstoInMeasure μ Y l (fun _ ↦ c))
    (hY_meas : ∀ i, AEMeasurable (Y i) μ) :
    TendstoInDistribution (fun i ω ↦ X i ω * Y i ω) l (fun ω ↦ c * Z ω) (fun _ ↦ μ) μ' := by
  simpa [mul_comm] using
    hX.continuous_comp_prodMk_of_tendstoInMeasure_const
      (g := fun p : ℝ × ℝ ↦ p.1 * p.2) (by fun_prop) hY hY_meas

/-- **Slutsky's Theorem (Division)** (Wasserman, Theorem 5.5(e), (g)):
If `Xᵢ → Z` in distribution and `Yᵢ → c ≠ 0` in probability, then `Xᵢ / Yᵢ → Z / c`
in distribution. -/
theorem slutsky_div {X Y : ι → Ω → ℝ} {Z : Ω' → ℝ} {c : ℝ}
    (hX : TendstoInDistribution X l Z (fun _ ↦ μ) μ')
    (hY : TendstoInMeasure μ Y l (fun _ ↦ c))
    (hc : c ≠ 0)
    (hY_meas : ∀ i, AEMeasurable (Y i) μ) :
    TendstoInDistribution (fun i ω ↦ X i ω / Y i ω) l (fun ω ↦ Z ω / c)
      (fun _ ↦ μ) μ' := by
  have hY_inv : TendstoInMeasure μ (fun i ω ↦ (Y i ω)⁻¹) l (fun _ ↦ c⁻¹) := by
    rw [tendstoInMeasure_iff_dist] at hY ⊢
    intro ε hε
    obtain ⟨δ, hδ, hδ_cont⟩ := Metric.continuousAt_iff.mp (continuousAt_inv₀ hc) ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hY δ hδ)
      (fun _ ↦ bot_le) (fun i ↦ measure_mono fun ω hω ↦ ?_)
    simp only [mem_ofPred_eq] at hω ⊢
    by_contra! hlt
    exact hω.not_gt (hδ_cont hlt)
  have hmul := slutsky_mul hX hY_inv (fun i ↦ (hY_meas i).inv)
  simpa only [div_eq_mul_inv, mul_comm c⁻¹] using hmul

/-- **Weak Law of Large Numbers (WLLN)** (Wasserman, Theorem 5.6):
For i.i.d. integrable real random variables `X : ℕ → Ω → ℝ`, the sample mean
`(1 / n) ∑_{k < n} Xₖ` converges in probability to `𝔼[X₀]`. -/
theorem weak_law_of_large_numbers {X : ℕ → Ω → ℝ}
    (hint : Integrable (X 0) μ)
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) :
    TendstoInMeasure μ (fun n ω ↦ (∑ k ∈ Finset.range n, X k ω) / (n : ℝ)) atTop
      (fun _ ↦ μ[X 0]) := by
  have hae := ProbabilityTheory.strong_law_ae_real X hint hindep hident
  refine tendstoInMeasure_of_tendsto_ae (fun n ↦ ?_) hae
  simpa only [div_eq_mul_inv] using
    (Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
      (hident k).aestronglyMeasurable_fst).mul_const (n : ℝ)⁻¹

end SlutskyAndLLN

section ModesOfConvergence

/-- **L² Convergence Implies Convergence in Probability** (Wasserman, Theorem 5.4(a)):
If `Xᵢ - Z ∈ L²(μ)` for all `i` and `∫ ‖Xᵢ - Z‖² dμ → 0`, then `Xᵢ → Z` in
measure. Holds on arbitrary seminormed spaces and arbitrary measure spaces along any filter. -/
theorem tendstoInMeasure_of_tendsto_l2 {Ω ι E : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] {μ : Measure Ω} {l : Filter ι}
    {X : ι → Ω → E} {Z : Ω → E}
    (hL2 : ∀ i, MemLp (fun ω ↦ X i ω - Z ω) 2 μ)
    (hlim : Tendsto (fun i ↦ ∫ ω, ‖X i ω - Z ω‖ ^ 2 ∂μ) l (𝓝 0)) :
    TendstoInMeasure μ X l Z := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have hbound : Tendsto
      (fun i ↦ ENNReal.ofReal ((∫ ω, ‖X i ω - Z ω‖ ^ 2 ∂μ) / ε ^ 2)) l (𝓝 0) := by
    simpa only [zero_div, ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal (hlim.div_const (ε ^ 2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
    (fun _ ↦ bot_le) fun i ↦ ?_
  have h_mem : MemLp (fun ω ↦ ‖X i ω - Z ω‖) 2 μ :=
    (hL2 i).congr_eNorm (hL2 i).aestronglyMeasurable.norm (.of_forall fun _ ↦ by simp)
  have h_int : Integrable (fun ω ↦ ‖X i ω - Z ω‖ ^ 2) μ := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using
      h_mem.integrable_norm_pow two_ne_zero
  have h_markov := (h_int.div_const (ε ^ 2)).measure_le_integral
    (.of_forall fun _ ↦ by positivity) (f := fun ω ↦ ‖X i ω - Z ω‖ ^ 2 / ε ^ 2)
    (s := {ω | ε ≤ ‖X i ω - Z ω‖}) fun ω hω ↦ by
      simp only [mem_ofPred_eq] at hω
      exact (one_le_div (sq_pos_of_pos hε)).2 (pow_le_pow_left₀ hε.le hω 2)
  simpa only [integral_div] using h_markov

/-- **Almost Sure Convergence Implies Convergence in Probability** (Wasserman, Theorem 5.17(a)):
On a finite measure space, almost everywhere convergence along a countably generated filter
implies convergence in measure. -/
theorem tendstoInMeasure_of_tendsto_ae {Ω ι E : Type*} [MeasurableSpace Ω]
    [PseudoEMetricSpace E] {μ : Measure Ω} [IsFiniteMeasure μ]
    {l : Filter ι} [l.IsCountablyGenerated] {X : ι → Ω → E} {Z : Ω → E}
    (hX : ∀ i, AEStronglyMeasurable (X i) μ)
    (hXZ : ∀ᵐ ω ∂μ, Tendsto (fun i ↦ X i ω) l (𝓝 (Z ω))) :
    TendstoInMeasure μ X l Z := by
  intro ε hε
  refine tendsto_iff_seq_tendsto.2 fun u hu ↦ ?_
  exact MeasureTheory.tendstoInMeasure_of_tendsto_ae (fun n ↦ hX (u n))
    (hXZ.mono fun ω hω ↦ hω.comp hu) ε hε

/-- **Convergence in Probability Implies Convergence in Distribution**
(Wasserman, Theorem 5.4(b)):
If `Xᵢ → Z` in probability along a countably generated filter `l` on a probability space,
then `Xᵢ → Z` in distribution. -/
theorem tendstoInDistribution_of_tendstoInMeasure {Ω ι E : Type*} [MeasurableSpace Ω]
    [PseudoEMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {l : Filter ι} [l.IsCountablyGenerated]
    {X : ι → Ω → E} {Z : Ω → E}
    (hX : ∀ i, AEMeasurable (X i) μ) (hZ : AEMeasurable Z μ)
    (h : TendstoInMeasure μ X l Z) :
    TendstoInDistribution X l Z (fun _ ↦ μ) μ := by
  rcases l.eq_or_neBot with rfl | _
  · exact ⟨hX, hZ, tendsto_bot⟩
  · exact h.tendstoInDistribution hX

/-- **Convergence in Distribution to a Constant Implies Convergence in Probability**
(Wasserman, Theorem 5.4(c)):
If `Xᵢ → c` in distribution to a constant `c`, then `Xᵢ → c` in probability. -/
theorem tendstoInMeasure_const_of_tendstoInDistribution_const {Ω Ω' ι E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    [PseudoEMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure Ω} {μ' : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    {l : Filter ι} {X : ι → Ω → E} {c : E}
    (h : TendstoInDistribution X l (fun _ : Ω' ↦ c) (fun _ ↦ μ) μ') :
    TendstoInMeasure μ X l (fun _ ↦ c) := by
  intro ε hε
  let F : Set E := {x : E | ε ≤ edist x c}
  have hF_closed : IsClosed F :=
    isClosed_le continuous_const (continuous_edist.comp (continuous_id.prodMk continuous_const))
  have h_limsup : l.limsup (fun i ↦ μ {ω | ε ≤ edist (X i ω) c}) ≤ 0 := by
    have h_port := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h.tendsto hF_closed
    have h_map_Z : (μ'.map (fun _ : Ω' ↦ c)) F = 0 := by
      rw [Measure.map_apply measurable_const hF_closed.measurableSet]
      have h_empty : (fun _ : Ω' ↦ c) ⁻¹' F = ∅ := by
        ext ω
        simp [F, hε.not_ge]
      rw [h_empty, measure_empty]
    have h_map_X (i : ι) : (μ.map (X i)) F = μ {ω | ε ≤ edist (X i ω) c} := by
      rw [Measure.map_apply_of_aemeasurable (h.forall_aemeasurable i) hF_closed.measurableSet]
      rfl
    change l.limsup (fun i ↦ (μ.map (X i)) F) ≤ (μ'.map (fun _ : Ω' ↦ c)) F at h_port
    simpa only [h_map_X, h_map_Z] using h_port
  exact ENNReal.tendsto_nhds_zero.2 fun δ hδ ↦
    (eventually_lt_of_limsup_lt (h_limsup.trans_lt hδ)).mono fun _ hi ↦ hi.le

end ModesOfConvergence

section ContinuousMapping

/-- **Continuous Mapping Theorem (Almost Sure)** (Wasserman, Theorem 5.5, a.s. form):
If `Xᵢ → Z` almost surely and `g` is continuous, then `g(Xᵢ) → g(Z)` almost surely. -/
theorem continuous_mapping_ae {Ω ι E F : Type*} [MeasurableSpace Ω]
    [TopologicalSpace E] [TopologicalSpace F] {μ : Measure Ω} {l : Filter ι}
    {X : ι → Ω → E} {Z : Ω → E} {g : E → F}
    (hg : Continuous g) (h : ∀ᵐ ω ∂μ, Tendsto (fun i ↦ X i ω) l (𝓝 (Z ω))) :
    ∀ᵐ ω ∂μ, Tendsto (fun i ↦ g (X i ω)) l (𝓝 (g (Z ω))) :=
  h.mono fun ω hω ↦ (hg.tendsto (Z ω)).comp hω

/-- **Continuous Mapping Theorem (In Probability)** (Wasserman, Theorem 5.5(f)):
On a finite measure space, if `Xᵢ → Z` in probability, each `Xᵢ` is a.e. strongly measurable,
and `g` is continuous, then `g(Xᵢ) → g(Z)` in probability. -/
theorem continuous_mapping_prob {Ω ι E F : Type*} [MeasurableSpace Ω]
    [PseudoEMetricSpace E] [PseudoEMetricSpace F]
    {μ : Measure Ω} [IsFiniteMeasure μ] {l : Filter ι}
    {X : ι → Ω → E} {Z : Ω → E} {g : E → F}
    (hg : Continuous g) (hX : ∀ i, AEStronglyMeasurable (X i) μ)
    (h : TendstoInMeasure μ X l Z) :
    TendstoInMeasure μ (fun i ω ↦ g (X i ω)) l (fun ω ↦ g (Z ω)) := by
  classical
  rw [tendstoInMeasure_iff_tendsto_toNNReal]
  intro ε hε
  by_contra hbad
  obtain ⟨s, hs, hfreq⟩ := not_tendsto_iff_exists_frequently_notMem.1 hbad
  obtain ⟨δ, hδ, hsub⟩ := NNReal.nhds_zero_basis.mem_iff.1 hs
  let r : ℕ → ℝ≥0∞ := fun n ↦ (2⁻¹ : ℝ≥0∞) ^ n
  have hr : Tendsto r atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  have hselect (n : ℕ) : ∃ i, μ {ω | r n ≤ edist (X i ω) (Z ω)} ≤ r n ∧
      δ ≤ (μ {ω | ε ≤ edist (g (X i ω)) (g (Z ω))}).toNNReal := by
    have hrpos : 0 < r n := ENNReal.pow_pos (by norm_num) _
    have hevent := (h (r n) hrpos).eventually (gt_mem_nhds hrpos)
    obtain ⟨i, hi, hri⟩ := (hfreq.and_eventually hevent).exists
    exact ⟨i, hri.le, Set.notMem_Iio.1 (Set.notMem_subset hsub hi)⟩
  choose ns hbound hbadbound using hselect
  have hseq : TendstoInMeasure μ (fun n ↦ X (ns n)) atTop Z := by
    intro η hη
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hr
      (Eventually.of_forall fun _ ↦ bot_le) ?_
    filter_upwards [hr.eventually_lt_const hη] with n hn
    exact (measure_mono fun ω hω ↦ hn.le.trans hω).trans (hbound n)
  obtain ⟨ks, _, hlim⟩ := hseq.exists_seq_tendsto_ae
  have hcomp := MeasureTheory.tendstoInMeasure_of_tendsto_ae
    (fun n ↦ hg.comp_aestronglyMeasurable (hX (ns (ks n))))
    (hlim.mono fun ω hω ↦ (hg.tendsto (Z ω)).comp hω)
  have hzero := tendstoInMeasure_iff_tendsto_toNNReal.mp hcomp ε hε
  exact (not_lt_of_ge (ge_of_tendsto' hzero fun n ↦ hbadbound (ks n))) hδ

/-- **Continuous Mapping Theorem (In Distribution)** (Wasserman, Theorem 5.5(g)):
If `Xᵢ → Z` in distribution and `g` is continuous, then `g(Xᵢ) → g(Z)` in distribution. -/
theorem continuous_mapping_dist {Ω Ω' ι E F : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [TopologicalSpace F] [MeasurableSpace F] [BorelSpace F]
    {μ : Measure Ω} {μ' : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    {l : Filter ι} {X : ι → Ω → E} {Z : Ω' → E} {g : E → F}
    (h : TendstoInDistribution X l Z (fun _ ↦ μ) μ') (hg : Continuous g) :
    TendstoInDistribution (fun i ω ↦ g (X i ω)) l (fun ω ↦ g (Z ω)) (fun _ ↦ μ) μ' :=
  h.continuous_comp hg

end ContinuousMapping

section StrongLawAndCLT

/-- **Strong Law of Large Numbers (SLLN)** (Wasserman, Theorem 5.18):
For pairwise independent, identically distributed, integrable real random variables
`X : ℕ → Ω → ℝ`, the sample mean `(1 / n) ∑_{k < n} Xₖ` converges almost surely to
`𝔼[X₀]`. -/
theorem strong_law_of_large_numbers {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hint : Integrable (X 0) μ)
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun n ↦ (∑ k ∈ Finset.range n, X k ω) / (n : ℝ)) atTop (𝓝 μ[X 0]) :=
  ProbabilityTheory.strong_law_ae_real X hint hindep hident

/-- **Univariate Central Limit Theorem (CLT)** (Wasserman, Theorem 5.8):
For i.i.d. square-integrable real random variables `X : ℕ → Ω → ℝ`, the scaled centred
sample mean `√n * (X̄ₙ - 𝔼[X₀])` converges in distribution to `N(0, Var(X₀))`. -/
theorem central_limit_theorem {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {μ' : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ}
    (hX : MemLp (X 0) 2 μ)
    (hindep : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hZ : HasLaw Z (gaussianReal 0 Var[X 0; μ].toNNReal) μ') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦
        √(n : ℝ) * ((∑ k ∈ Finset.range n, X k ω) / (n : ℝ) - μ[X 0]))
      atTop Z (fun _ ↦ μ) μ' := by
  have hclt := ProbabilityTheory.tendstoInDistribution_inv_sqrt_mul_sum_sub hZ hX hindep hident
  refine hclt.congr (fun n ↦ .of_forall fun ω ↦ ?_) EventuallyEq.rfl
  by_cases hn : n = 0
  · simp [hn]
  · have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hsq : √(n : ℝ) ≠ 0 :=
      Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
    field_simp
    rw [Real.sq_sqrt (Nat.cast_nonneg n)]

/-- **Standardized Univariate Central Limit Theorem** (Wasserman, Theorem 5.8, `N(0, 1)` form):
For i.i.d. square-integrable real random variables `X : ℕ → Ω → ℝ` with nonzero variance,
`√n * (X̄ₙ - 𝔼[X₀]) / √Var(X₀)` converges in distribution to `N(0, 1)`. -/
theorem central_limit_theorem_standardized {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {μ' : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ}
    (hX : MemLp (X 0) 2 μ)
    (hvar : Var[X 0; μ] ≠ 0)
    (hindep : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hZ : HasLaw Z (gaussianReal 0 1) μ') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦
        √(n : ℝ) * ((∑ k ∈ Finset.range n, X k ω) / (n : ℝ) - μ[X 0]) / √Var[X 0; μ])
      atTop Z (fun _ ↦ μ) μ' := by
  have hW :
      HasLaw (fun ω ↦ √Var[X 0; μ] * Z ω) (gaussianReal 0 Var[X 0; μ].toNNReal) μ' := by
    refine ⟨(measurable_const_mul _).aemeasurable.comp_aemeasurable hZ.aemeasurable, ?_⟩
    change Measure.map ((fun x ↦ √Var[X 0; μ] * x) ∘ Z) μ' =
      gaussianReal 0 Var[X 0; μ].toNNReal
    rw [← AEMeasurable.map_map_of_aemeasurable (measurable_const_mul _).aemeasurable
      hZ.aemeasurable, hZ.map_eq, gaussianReal_map_const_mul]
    simp only [mul_zero]
    congr 1
    ext
    simp [Real.sq_sqrt (variance_nonneg _ _), Real.coe_toNNReal _ (variance_nonneg _ _)]
  have hclt := central_limit_theorem hX hindep hident hW
  have hcont := hclt.continuous_comp (g := fun x : ℝ ↦ x / √Var[X 0; μ]) (by fun_prop)
  have hsd : √Var[X 0; μ] ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne (variance_nonneg _ _) hvar.symm)
  refine hcont.congr (fun _ ↦ EventuallyEq.rfl) (.of_forall fun ω ↦ ?_)
  simp [hsd]

/-- **Multivariate Central Limit Theorem** (Wasserman, Theorem 5.12):
For i.i.d. square-integrable random vectors `X : ℕ → Ω → EuclideanSpace ℝ κ`,
the scaled centred sample mean `√n • (n⁻¹ • ∑_{k < n} Xₖ - 𝔼[X₀])` converges in
distribution to `multivariateGaussian 0 (covMatrix (μ.map (X 0)))`
(allowing singular covariance matrices). -/
theorem multivariate_central_limit_theorem {Ω Ω' κ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {μ' : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    [Fintype κ] [DecidableEq κ]
    {X : ℕ → Ω → EuclideanSpace ℝ κ} {Z : Ω' → EuclideanSpace ℝ κ}
    (hX : MemLp (X 0) 2 μ)
    (hindep : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hZ : HasLaw Z (multivariateGaussian 0 (TauCeti.covMatrix (μ.map (X 0)))) μ') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦
        √(n : ℝ) • ((n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, X k ω - μ[X 0]))
      atTop Z (fun _ ↦ μ) μ' := by
  have hclt := TauCeti.tendstoInDistribution_inv_sqrt_smul_sum_sub_euclidean
    hident hindep hX hZ
  refine hclt.congr (fun n ↦ .of_forall fun ω ↦ ?_) EventuallyEq.rfl
  by_cases hn : n = 0
  · simp [hn]
  · have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hsq : √(n : ℝ) ≠ 0 :=
      Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
    have hsum : ∑ k ∈ Finset.range n, (X k ω - μ[X 0]) =
        (∑ k ∈ Finset.range n, X k ω) - (n : ℝ) • μ[X 0] := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, Nat.cast_smul_eq_nsmul]
    dsimp only
    rw [hsum, smul_sub, smul_sub, smul_smul, smul_smul]
    have h1 : (√(n : ℝ))⁻¹ = √(n : ℝ) * (n : ℝ)⁻¹ := by
      calc (√(n : ℝ))⁻¹ = √(n : ℝ) * (√(n : ℝ) * √(n : ℝ))⁻¹ := by field_simp
        _ = √(n : ℝ) * (n : ℝ)⁻¹ := by rw [← sq, Real.sq_sqrt (Nat.cast_nonneg n)]
    rw [h1, mul_assoc, inv_mul_cancel₀ hn', mul_one]

end StrongLawAndCLT

section ModesAndArithmetic

/-- **Convergence in Probability** (Wasserman, Definition 5.1(a)):
`Xᵢ →ᵖ Z` along filter `l` under measure `μ`. -/
def TendstoInProb {Ω ι E : Type*} [MeasurableSpace Ω] [PseudoEMetricSpace E]
    (μ : Measure Ω) (X : ι → Ω → E) (l : Filter ι) (Z : Ω → E) : Prop :=
  TendstoInMeasure μ X l Z

/-- **Convergence in Distribution** (Wasserman, Definition 5.1(b)):
`Xᵢ →ᵈ Z` along filter `l` with probability laws `μ` and limit law `μ'`. -/
def TendstoInDist {Ω Ω' ι E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (X : ι → Ω → E) (l : Filter ι) (Z : Ω' → E)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (μ' : Measure Ω') [IsProbabilityMeasure μ'] : Prop :=
  TendstoInDistribution X l Z (fun _ ↦ μ) μ'

/-- **Convergence in Distribution on Index-Dependent Sample Spaces** (Wasserman, Def. 5.1(b)):
`Xᵢ →ᵈ Z` where each `Xᵢ` may live on its own probability space `(Ω i, μ i)`. -/
def TendstoInDistIndexed {ι Ω' E : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] [MeasurableSpace Ω']
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (X : (i : ι) → Ω i → E) (l : Filter ι) (Z : Ω' → E)
    (μ : (i : ι) → Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    (μ' : Measure Ω') [IsProbabilityMeasure μ'] : Prop :=
  TendstoInDistribution X l Z μ μ'

/-- **CDF Continuity-Point Equivalence for Convergence in Distribution**
(Wasserman, Definition 5.1(b)): along a countably generated filter `l`, real random variables
`Xᵢ` converge in distribution to `Z` if and only if `F_{Xᵢ}(x) → F_Z(x)` at every continuity
point `x` of `F_Z`. -/
theorem tendstoInDistIndexed_iff_tendsto_cdf {ι Ω' : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] [MeasurableSpace Ω']
    {μ : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {l : Filter ι} [l.IsCountablyGenerated]
    {X : (i : ι) → Ω i → ℝ} {Z : Ω' → ℝ}
    (hX : ∀ i, AEMeasurable (X i) (μ i)) (hZ : AEMeasurable Z μ') :
    TendstoInDistIndexed X l Z μ μ' ↔
      ∀ x : ℝ, ContinuousAt (cdf (μ'.map Z)) x →
        Tendsto (fun i ↦ cdf ((μ i).map (X i)) x) l (𝓝 (cdf (μ'.map Z) x)) :=
  tendstoInDistribution_iff_forall_continuousAt_tendsto_cdf hX hZ

/-- **CDF Continuity-Point Equivalence for Fixed-Space Convergence in Distribution**
(Wasserman, Definition 5.1(b)): specialization of `tendstoInDistIndexed_iff_tendsto_cdf`
to a common sample space `(Ω, μ)`. -/
theorem tendstoInDist_iff_tendsto_cdf {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} [IsProbabilityMeasure μ] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {l : Filter ι} [l.IsCountablyGenerated] {X : ι → Ω → ℝ} {Z : Ω' → ℝ}
    (hX : ∀ i, AEMeasurable (X i) μ) (hZ : AEMeasurable Z μ') :
    TendstoInDist X l Z μ μ' ↔
      ∀ x : ℝ, ContinuousAt (cdf (μ'.map Z)) x →
        Tendsto (fun i ↦ cdf (μ.map (X i)) x) l (𝓝 (cdf (μ'.map Z) x)) :=
  tendstoInDistIndexed_iff_tendsto_cdf hX hZ

/-- **Pointwise CDF Convergence Characterization for Atomless Limits**
(Wasserman, Definition 5.1(b)): when `μ'.map Z` has no atoms, convergence in distribution
is equivalent to pointwise convergence of CDFs everywhere. -/
theorem tendstoInDistIndexed_iff_tendsto_cdf_of_noAtoms {ι Ω' : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] [MeasurableSpace Ω']
    {μ : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {l : Filter ι} [l.IsCountablyGenerated]
    {X : (i : ι) → Ω i → ℝ} {Z : Ω' → ℝ}
    (hX : ∀ i, AEMeasurable (X i) (μ i)) (hZ : AEMeasurable Z μ')
    [NullSingletonClass (μ'.map Z)] :
    TendstoInDistIndexed X l Z μ μ' ↔
      ∀ x : ℝ, Tendsto (fun i ↦ cdf ((μ i).map (X i)) x) l (𝓝 (cdf (μ'.map Z) x)) :=
  tendstoInDistribution_iff_tendsto_cdf hX hZ

/-- **Almost Sure Convergence** (Wasserman, Definition 5.1 / §5.2):
`Xᵢ → Z` `μ`-almost surely along filter `l`. -/
def TendstoAE {Ω ι E : Type*} [MeasurableSpace Ω] [TopologicalSpace E]
    (μ : Measure Ω) (X : ι → Ω → E) (l : Filter ι) (Z : Ω → E) : Prop :=
  ∀ᵐ ω ∂μ, Tendsto (fun i ↦ X i ω) l (𝓝 (Z ω))

/-- **Tail-Probability Characterization of Convergence in Probability**
(Wasserman, Definition 5.1(a)):
`Xᵢ →ᵖ Z` iff `∀ ε > 0, μ {ω | ε ≤ ‖X i ω - Z ω‖} → 0`. -/
theorem tendstoInProb_iff_forall_eps {Ω ι E : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] {μ : Measure Ω} {l : Filter ι}
    {X : ι → Ω → E} {Z : Ω → E} :
    TendstoInProb μ X l Z ↔
      ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ μ {ω | ε ≤ ‖X i ω - Z ω‖}) l (𝓝 0) :=
  tendstoInMeasure_iff_norm

/-- **Convergence in Quadratic Mean (`L²`)** (Wasserman, Definition 5.2):
`Xᵢ →^{qm} Z` along filter `l` under `μ`. -/
def TendstoInQM {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : ι → Ω → ℝ) (l : Filter ι) (Z : Ω → ℝ) : Prop :=
  (∀ i, MemLp (fun ω ↦ X i ω - Z ω) 2 μ) ∧
    Tendsto (fun i ↦ ∫ ω, (X i ω - Z ω) ^ 2 ∂μ) l (𝓝 0)

/-- **`eLpNorm` Characterization of Convergence in Quadratic Mean** (Wasserman, Definition 5.2):
`Xᵢ →^{qm} Z` iff `Xᵢ - Z ∈ L²(μ)` and `eLpNorm (Xᵢ - Z) 2 μ → 0`. -/
theorem tendstoInQM_iff_eLpNorm {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {l : Filter ι} {X : ι → Ω → ℝ} {Z : Ω → ℝ} :
    TendstoInQM μ X l Z ↔
      (∀ i, MemLp (fun ω ↦ X i ω - Z ω) 2 μ) ∧
        Tendsto (fun i ↦ eLpNorm (fun ω ↦ X i ω - Z ω) 2 μ) l (𝓝 0) := by
  constructor
  · rintro ⟨hL2, hlim⟩
    refine ⟨hL2, ?_⟩
    have hpow : ∀ i, eLpNorm (fun ω ↦ X i ω - Z ω) 2 μ =
        (ENNReal.ofReal (∫ ω, (X i ω - Z ω) ^ 2 ∂μ)) ^ (1 / 2 : ℝ) := by
      intro i
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        (hL2 i).aestronglyMeasurable]
      simp only [ENNReal.toReal_ofNat]
      congr 1
      have hint : Integrable (fun ω ↦ (X i ω - Z ω) ^ 2) μ := (hL2 i).integrable_sq
      rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _)]
      refine lintegral_congr fun ω ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two,
        ← ENNReal.ofReal_pow (abs_nonneg (X i ω - Z ω)) 2, sq_abs]
    simp_rw [hpow]
    have h0 : (0 : ℝ≥0∞) = (ENNReal.ofReal 0) ^ (1 / 2 : ℝ) := by simp
    rw [h0]
    exact ((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto (ENNReal.ofReal 0)).comp
      (ENNReal.tendsto_ofReal hlim)
  · rintro ⟨hL2, hlim⟩
    refine ⟨hL2, ?_⟩
    have hpow : ∀ i, ENNReal.ofReal (∫ ω, (X i ω - Z ω) ^ 2 ∂μ) =
        (eLpNorm (fun ω ↦ X i ω - Z ω) 2 μ) ^ (2 : ℝ) := by
      intro i
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        (hL2 i).aestronglyMeasurable]
      simp only [ENNReal.toReal_ofNat, one_div]
      rw [← ENNReal.rpow_mul, inv_mul_cancel₀ two_ne_zero, ENNReal.rpow_one]
      have hint : Integrable (fun ω ↦ (X i ω - Z ω) ^ 2) μ := (hL2 i).integrable_sq
      rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _)]
      refine lintegral_congr fun ω ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two,
        ← ENNReal.ofReal_pow (abs_nonneg (X i ω - Z ω)) 2, sq_abs]
    have hlim2 : Tendsto (fun i ↦ ENNReal.ofReal (∫ ω, (X i ω - Z ω) ^ 2 ∂μ)) l (𝓝 0) := by
      simp_rw [hpow]
      simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos two_pos] using
        ((ENNReal.continuous_rpow_const (y := (2 : ℝ))).tendsto (0 : ℝ≥0∞)).comp hlim
    have h_toReal := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim2
    simp only [Function.comp_def, ENNReal.toReal_zero] at h_toReal
    exact h_toReal.congr fun i ↦
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)

/-- **Joint Convergence in Probability on Products** (helper for Theorem 5.5):
if `Xᵢ →ᵖ Z` and `Yᵢ →ᵖ W`, then `(Xᵢ, Yᵢ) →ᵖ (Z, W)`. -/
theorem tendstoInMeasure_prodMk {Ω ι E F : Type*} [MeasurableSpace Ω]
    [PseudoEMetricSpace E] [PseudoEMetricSpace F] {μ : Measure Ω} {l : Filter ι}
    {X : ι → Ω → E} {Y : ι → Ω → F} {Z : Ω → E} {W : Ω → F}
    (hX : TendstoInMeasure μ X l Z) (hY : TendstoInMeasure μ Y l W) :
    TendstoInMeasure μ (fun i ω ↦ (X i ω, Y i ω)) l (fun ω ↦ (Z ω, W ω)) := by
  intro ε hε
  have hsum : Tendsto (fun i ↦
      μ {ω | ε ≤ edist (X i ω) (Z ω)} + μ {ω | ε ≤ edist (Y i ω) (W ω)}) l (𝓝 0) := by
    simpa using (hX ε hε).add (hY ε hε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ bot_le) fun i ↦ ?_
  calc μ {ω | ε ≤ edist (X i ω, Y i ω) (Z ω, W ω)}
      = μ {ω | ε ≤ edist (X i ω) (Z ω) ⊔ edist (Y i ω) (W ω)} := by rfl
    _ ≤ μ ({ω | ε ≤ edist (X i ω) (Z ω)} ∪ {ω | ε ≤ edist (Y i ω) (W ω)}) := by
          refine measure_mono fun ω hω ↦ ?_
          simp only [mem_union, mem_ofPred_eq, le_sup_iff] at hω ⊢
          exact hω
    _ ≤ μ {ω | ε ≤ edist (X i ω) (Z ω)} + μ {ω | ε ≤ edist (Y i ω) (W ω)} :=
          measure_union_le _ _

private theorem tendstoInProb_comp₂ {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {l : Filter ι} {X Y : ι → Ω → ℝ} {Z W : Ω → ℝ}
    (g : ℝ → ℝ → ℝ) (hg : Continuous fun p : ℝ × ℝ ↦ g p.1 p.2)
    (hXm : ∀ i, AEStronglyMeasurable (X i) μ) (hYm : ∀ i, AEStronglyMeasurable (Y i) μ)
    (hX : TendstoInMeasure μ X l Z) (hY : TendstoInMeasure μ Y l W) :
    TendstoInMeasure μ (fun i ω ↦ g (X i ω) (Y i ω)) l (fun ω ↦ g (Z ω) (W ω)) := by
  classical
  rw [tendstoInMeasure_iff_tendsto_toNNReal]
  intro ε hε
  by_contra hbad
  obtain ⟨s, hs, hfreq⟩ := not_tendsto_iff_exists_frequently_notMem.1 hbad
  obtain ⟨δ, hδ, hsub⟩ := NNReal.nhds_zero_basis.mem_iff.1 hs
  let r : ℕ → ℝ≥0∞ := fun n ↦ (2⁻¹ : ℝ≥0∞) ^ n
  have hr : Tendsto r atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  have hselect (n : ℕ) : ∃ i, μ {ω | r n ≤ edist (X i ω) (Z ω)} ≤ r n ∧
      μ {ω | r n ≤ edist (Y i ω) (W ω)} ≤ r n ∧
      δ ≤ (μ {ω | ε ≤ edist (g (X i ω) (Y i ω)) (g (Z ω) (W ω))}).toNNReal := by
    have hrpos : 0 < r n := ENNReal.pow_pos (by norm_num) _
    have heventX := (hX (r n) hrpos).eventually (gt_mem_nhds hrpos)
    have heventY := (hY (r n) hrpos).eventually (gt_mem_nhds hrpos)
    obtain ⟨i, hi, hiX, hiY⟩ := (hfreq.and_eventually (heventX.and heventY)).exists
    exact ⟨i, hiX.le, hiY.le, Set.notMem_Iio.1 (Set.notMem_subset hsub hi)⟩
  choose ns hboundX hboundY hbadbound using hselect
  have hseqX : TendstoInMeasure μ (fun n ↦ X (ns n)) atTop Z := by
    intro η hη
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hr
      (Eventually.of_forall fun _ ↦ bot_le) ?_
    filter_upwards [hr.eventually_lt_const hη] with n hn
    exact (measure_mono fun ω hω ↦ hn.le.trans hω).trans (hboundX n)
  have hseqY : TendstoInMeasure μ (fun n ↦ Y (ns n)) atTop W := by
    intro η hη
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hr
      (Eventually.of_forall fun _ ↦ bot_le) ?_
    filter_upwards [hr.eventually_lt_const hη] with n hn
    exact (measure_mono fun ω hω ↦ hn.le.trans hω).trans (hboundY n)
  obtain ⟨ks₁, hks₁, hlimX⟩ := hseqX.exists_seq_tendsto_ae
  have hseqY1 : TendstoInMeasure μ (fun m ↦ Y (ns (ks₁ m))) atTop W :=
    hseqY.comp hks₁.tendsto_atTop
  obtain ⟨ks₂, _, hlimY⟩ := hseqY1.exists_seq_tendsto_ae
  have hlim_g : ∀ᵐ ω ∂μ,
      Tendsto (fun m ↦ g (X (ns (ks₁ (ks₂ m))) ω) (Y (ns (ks₁ (ks₂ m))) ω))
        atTop (𝓝 (g (Z ω) (W ω))) := by
    filter_upwards [hlimX, hlimY] with ω hωX hωY
    have hX2 : Tendsto (fun m ↦ X (ns (ks₁ (ks₂ m))) ω) atTop (𝓝 (Z ω)) :=
      hωX.comp (StrictMono.tendsto_atTop ‹_›)
    exact (hg.tendsto (Z ω, W ω)).comp (hX2.prodMk_nhds hωY)
  have hg_meas : ∀ m,
      AEStronglyMeasurable (fun ω ↦ g (X (ns (ks₁ (ks₂ m))) ω) (Y (ns (ks₁ (ks₂ m))) ω)) μ :=
    fun m ↦ hg.comp_aestronglyMeasurable
      ((hXm (ns (ks₁ (ks₂ m)))).prodMk (hYm (ns (ks₁ (ks₂ m)))))
  have hcomp := MeasureTheory.tendstoInMeasure_of_tendsto_ae hg_meas hlim_g
  have hzero := tendstoInMeasure_iff_tendsto_toNNReal.mp hcomp ε hε
  exact (not_lt_of_ge (ge_of_tendsto' hzero fun m ↦ hbadbound (ks₁ (ks₂ m)))) hδ

/-- **Arithmetic of Convergence in Probability (Addition)** (Wasserman, Theorem 5.5(a)):
if `Xᵢ →ᵖ Z` and `Yᵢ →ᵖ W` on a finite measure space, then `Xᵢ + Yᵢ →ᵖ Z + W`. -/
theorem tendstoInProb_add {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {l : Filter ι} {X Y : ι → Ω → ℝ} {Z W : Ω → ℝ}
    (hXm : ∀ i, AEStronglyMeasurable (X i) μ) (hYm : ∀ i, AEStronglyMeasurable (Y i) μ)
    (hX : TendstoInProb μ X l Z) (hY : TendstoInProb μ Y l W) :
    TendstoInProb μ (fun i ω ↦ X i ω + Y i ω) l (fun ω ↦ Z ω + W ω) :=
  tendstoInProb_comp₂ (· + ·) continuous_add hXm hYm hX hY

/-- **Arithmetic of Convergence in Probability (Subtraction)** (Wasserman, Theorem 5.5):
if `Xᵢ →ᵖ Z` and `Yᵢ →ᵖ W` on a finite measure space, then `Xᵢ - Yᵢ →ᵖ Z - W`. -/
theorem tendstoInProb_sub {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {l : Filter ι} {X Y : ι → Ω → ℝ} {Z W : Ω → ℝ}
    (hXm : ∀ i, AEStronglyMeasurable (X i) μ) (hYm : ∀ i, AEStronglyMeasurable (Y i) μ)
    (hX : TendstoInProb μ X l Z) (hY : TendstoInProb μ Y l W) :
    TendstoInProb μ (fun i ω ↦ X i ω - Y i ω) l (fun ω ↦ Z ω - W ω) :=
  tendstoInProb_comp₂ (· - ·) continuous_sub hXm hYm hX hY

/-- **Arithmetic of Convergence in Probability (Scalar Multiplication)**
(Wasserman, Theorem 5.5): if `Xᵢ →ᵖ Z`, then `c * Xᵢ →ᵖ c * Z`. -/
theorem tendstoInProb_const_mul {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {l : Filter ι} {X : ι → Ω → ℝ} {Z : Ω → ℝ} (c : ℝ)
    (hXm : ∀ i, AEStronglyMeasurable (X i) μ) (hX : TendstoInProb μ X l Z) :
    TendstoInProb μ (fun i ω ↦ c * X i ω) l (fun ω ↦ c * Z ω) :=
  continuous_mapping_prob (continuous_const.mul continuous_id) hXm hX

/-- **Arithmetic of Convergence in Probability (Multiplication)** (Wasserman, Theorem 5.5(a)):
if `Xᵢ →ᵖ Z` and `Yᵢ →ᵖ W` on a finite measure space, then `Xᵢ * Yᵢ →ᵖ Z * W`. -/
theorem tendstoInProb_mul {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {l : Filter ι} {X Y : ι → Ω → ℝ} {Z W : Ω → ℝ}
    (hXm : ∀ i, AEStronglyMeasurable (X i) μ) (hYm : ∀ i, AEStronglyMeasurable (Y i) μ)
    (hX : TendstoInProb μ X l Z) (hY : TendstoInProb μ Y l W) :
    TendstoInProb μ (fun i ω ↦ X i ω * Y i ω) l (fun ω ↦ Z ω * W ω) :=
  tendstoInProb_comp₂ (· * ·) continuous_mul hXm hYm hX hY

/-- **Reciprocal Convergence in Probability** (helper for Theorem 5.5(e)):
if `Yᵢ →ᵖ W` on a finite measure space and `μ {ω | W ω = 0} = 0`,
then `Yᵢ⁻¹ →ᵖ W⁻¹`. -/
theorem tendstoInProb_inv {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {l : Filter ι} {Y : ι → Ω → ℝ} {W : Ω → ℝ}
    (hYm : ∀ i, AEStronglyMeasurable (Y i) μ) (hW0 : ∀ᵐ ω ∂μ, W ω ≠ 0)
    (hY : TendstoInProb μ Y l W) :
    TendstoInProb μ (fun i ω ↦ (Y i ω)⁻¹) l (fun ω ↦ (W ω)⁻¹) := by
  classical
  rw [TendstoInProb, tendstoInMeasure_iff_tendsto_toNNReal]
  intro ε hε
  by_contra hbad
  obtain ⟨s, hs, hfreq⟩ := not_tendsto_iff_exists_frequently_notMem.1 hbad
  obtain ⟨δ, hδ, hsub⟩ := NNReal.nhds_zero_basis.mem_iff.1 hs
  let r : ℕ → ℝ≥0∞ := fun n ↦ (2⁻¹ : ℝ≥0∞) ^ n
  have hr : Tendsto r atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  have hselect (n : ℕ) : ∃ i, μ {ω | r n ≤ edist (Y i ω) (W ω)} ≤ r n ∧
      δ ≤ (μ {ω | ε ≤ edist ((Y i ω)⁻¹) ((W ω)⁻¹)}).toNNReal := by
    have hrpos : 0 < r n := ENNReal.pow_pos (by norm_num) _
    have hevent := (hY (r n) hrpos).eventually (gt_mem_nhds hrpos)
    obtain ⟨i, hi, hri⟩ := (hfreq.and_eventually hevent).exists
    exact ⟨i, hri.le, Set.notMem_Iio.1 (Set.notMem_subset hsub hi)⟩
  choose ns hbound hbadbound using hselect
  have hseq : TendstoInMeasure μ (fun n ↦ Y (ns n)) atTop W := by
    intro η hη
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hr
      (Eventually.of_forall fun _ ↦ bot_le) ?_
    filter_upwards [hr.eventually_lt_const hη] with n hn
    exact (measure_mono fun ω hω ↦ hn.le.trans hω).trans (hbound n)
  obtain ⟨ks, _, hlim⟩ := hseq.exists_seq_tendsto_ae
  have hae_inv : ∀ᵐ ω ∂μ,
      Tendsto (fun m ↦ (Y (ns (ks m)) ω)⁻¹) atTop (𝓝 ((W ω)⁻¹)) := by
    filter_upwards [hlim, hW0] with ω hω hWne
    exact hω.inv₀ hWne
  have hinv_meas : ∀ m, AEStronglyMeasurable (fun ω ↦ (Y (ns (ks m)) ω)⁻¹) μ := fun m ↦
    (measurable_inv.comp_aemeasurable (hYm (ns (ks m))).aemeasurable).aestronglyMeasurable
  have hcomp := MeasureTheory.tendstoInMeasure_of_tendsto_ae hinv_meas hae_inv
  have hzero := tendstoInMeasure_iff_tendsto_toNNReal.mp hcomp ε hε
  exact (not_lt_of_ge (ge_of_tendsto' hzero fun m ↦ hbadbound (ks m))) hδ

/-- **Arithmetic of Convergence in Probability (Division)** (Wasserman, Theorem 5.5):
if `Xᵢ →ᵖ Z`, `Yᵢ →ᵖ W`, and `W ≠ 0` a.e. on a finite measure space,
then `Xᵢ / Yᵢ →ᵖ Z / W`. -/
theorem tendstoInProb_div {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {l : Filter ι} {X Y : ι → Ω → ℝ} {Z W : Ω → ℝ}
    (hXm : ∀ i, AEStronglyMeasurable (X i) μ) (hYm : ∀ i, AEStronglyMeasurable (Y i) μ)
    (hX : TendstoInProb μ X l Z) (hY : TendstoInProb μ Y l W) (hW0 : ∀ᵐ ω ∂μ, W ω ≠ 0) :
    TendstoInProb μ (fun i ω ↦ X i ω / Y i ω) l (fun ω ↦ Z ω / W ω) := by
  have hinv_m : ∀ i, AEStronglyMeasurable (fun ω ↦ (Y i ω)⁻¹) μ :=
    fun i ↦ (measurable_inv.comp_aemeasurable (hYm i).aemeasurable).aestronglyMeasurable
  simpa only [div_eq_mul_inv] using
    tendstoInProb_mul hXm hinv_m hX (tendstoInProb_inv hYm hW0 hY)

/-- **Arithmetic of Convergence in Quadratic Mean (Addition)** (Wasserman, Theorem 5.5):
if `Xᵢ →^{qm} Z` and `Yᵢ →^{qm} W`, then `Xᵢ + Yᵢ →^{qm} Z + W`. -/
theorem tendstoInQM_add {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {l : Filter ι}
    {X Y : ι → Ω → ℝ} {Z W : Ω → ℝ}
    (hX : TendstoInQM μ X l Z) (hY : TendstoInQM μ Y l W) :
    TendstoInQM μ (fun i ω ↦ X i ω + Y i ω) l (fun ω ↦ Z ω + W ω) := by
  have hL2 : ∀ i, MemLp (fun ω ↦ (X i ω + Y i ω) - (Z ω + W ω)) 2 μ := by
    intro i
    have heq : (fun ω ↦ (X i ω + Y i ω) - (Z ω + W ω)) =
        (fun ω ↦ X i ω - Z ω) + (fun ω ↦ Y i ω - W ω) := by
      ext ω
      simp only [Pi.add_apply]
      ring
    rw [heq]
    exact (hX.1 i).add (hY.1 i)
  refine ⟨hL2, ?_⟩
  have hsum : Tendsto
      (fun i ↦ 2 * ∫ ω, (X i ω - Z ω) ^ 2 ∂μ + 2 * ∫ ω, (Y i ω - W ω) ^ 2 ∂μ)
      l (𝓝 0) := by
    simpa using (hX.2.const_mul 2).add (hY.2.const_mul 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) fun i ↦ ?_
  have hintX : Integrable (fun ω ↦ (X i ω - Z ω) ^ 2) μ := (hX.1 i).integrable_sq
  have hintY : Integrable (fun ω ↦ (Y i ω - W ω) ^ 2) μ := (hY.1 i).integrable_sq
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hintX.const_mul 2)
    (hintY.const_mul 2)]
  refine integral_mono ((hL2 i).integrable_sq)
    ((hintX.const_mul 2).add (hintY.const_mul 2)) fun ω ↦ ?_
  dsimp only
  nlinarith [sq_nonneg ((X i ω - Z ω) - (Y i ω - W ω))]

/-- **Arithmetic of Convergence in Quadratic Mean (Scalar Multiplication)**
(Wasserman, Theorem 5.5): if `Xᵢ →^{qm} Z`, then `c * Xᵢ →^{qm} c * Z`. -/
theorem tendstoInQM_const_mul {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {l : Filter ι}
    {X : ι → Ω → ℝ} {Z : Ω → ℝ} (c : ℝ) (hX : TendstoInQM μ X l Z) :
    TendstoInQM μ (fun i ω ↦ c * X i ω) l (fun ω ↦ c * Z ω) := by
  have hL2 : ∀ i, MemLp (fun ω ↦ c * X i ω - c * Z ω) 2 μ := by
    intro i
    convert (hX.1 i).const_mul c using 1
    ext ω
    ring
  refine ⟨hL2, ?_⟩
  have hsq : ∀ i, ∫ ω, (c * X i ω - c * Z ω) ^ 2 ∂μ = c ^ 2 * ∫ ω, (X i ω - Z ω) ^ 2 ∂μ := by
    intro i
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ by ring)
  simp_rw [hsq]
  simpa using hX.2.const_mul (c ^ 2)

/-- **Scaling of Convergence in Distribution** (Wasserman, Theorem 5.5):
if `Xᵢ →ᵈ Z`, then `c * Xᵢ →ᵈ c * Z`. -/
theorem tendstoInDist_const_mul {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {μ' : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    {l : Filter ι} {X : ι → Ω → ℝ} {Z : Ω' → ℝ} (c : ℝ)
    (hX : TendstoInDistribution X l Z (fun _ ↦ μ) μ') :
    TendstoInDistribution (fun i ω ↦ c * X i ω) l (fun ω ↦ c * Z ω) (fun _ ↦ μ) μ' :=
  continuous_mapping_dist hX (continuous_const.mul continuous_id)

/-- **`L²` Convergence Implies `L¹` Convergence** (Wasserman, Theorem 5.17(b)):
if `Xᵢ →^{qm} Z` on a finite measure space, then `𝔼|Xᵢ - Z| → 0`. -/
theorem tendsto_l1_of_tendsto_l2 {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {l : Filter ι} {X : ι → Ω → ℝ} {Z : Ω → ℝ}
    (hX : TendstoInQM μ X l Z) :
    Tendsto (fun i ↦ ∫ ω, |X i ω - Z ω| ∂μ) l (𝓝 0) := by
  have hcs : ∀ i, (∫ ω, |X i ω - Z ω| ∂μ) ≤
      √(∫ ω, (X i ω - Z ω) ^ 2 ∂μ) * √(μ.real Set.univ) := by
    intro i
    have h := AllOfStatistics.Ch04.cauchy_schwarz_rv (hX.1 i) (memLp_const (1 : ℝ))
    simpa [mul_one, integral_const, smul_eq_mul] using h
  have hbound : Tendsto
      (fun i ↦ √(∫ ω, (X i ω - Z ω) ^ 2 ∂μ) * √(μ.real Set.univ)) l (𝓝 0) := by
    simpa using ((Real.continuous_sqrt.tendsto 0).comp hX.2).mul_const √(μ.real Set.univ)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
    (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) hcs

/-- **`L¹` Convergence Implies Convergence in Probability** (Wasserman, Theorem 5.17(b)):
if `Xᵢ - Z` is integrable and `𝔼|Xᵢ - Z| → 0`, then `Xᵢ →ᵖ Z`. -/
theorem tendstoInMeasure_of_tendsto_l1 {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {l : Filter ι} {X : ι → Ω → ℝ} {Z : Ω → ℝ}
    (hInt : ∀ i, Integrable (fun ω ↦ |X i ω - Z ω|) μ)
    (hlim : Tendsto (fun i ↦ ∫ ω, |X i ω - Z ω| ∂μ) l (𝓝 0)) :
    TendstoInMeasure μ X l Z := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have hbound : Tendsto
      (fun i ↦ ENNReal.ofReal ((∫ ω, |X i ω - Z ω| ∂μ) / ε)) l (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (hlim.div_const ε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
    (fun _ ↦ bot_le) fun i ↦ ?_
  have h_markov := ((hInt i).div_const ε).measure_le_integral
    (.of_forall fun _ ↦ by positivity) (f := fun ω ↦ |X i ω - Z ω| / ε)
    (s := {ω | ε ≤ ‖X i ω - Z ω‖}) fun ω hω ↦ by
      simp only [mem_ofPred_eq, Real.norm_eq_abs] at hω ⊢
      exact (one_le_div hε).2 hω
  simpa only [integral_div] using h_markov

end ModesAndArithmetic

section StudentizedAndWeakConvergence

/-- Sample mean `(1 / n) ∑_{k < n} Xₖ`. -/
noncomputable def sampleMeanNat {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (∑ k ∈ Finset.range n, X k ω) / (n : ℝ)

/-- Bessel-corrected sample variance `(n - 1)⁻¹ ∑_{k < n} (Xₖ - X̄ₙ)²`. -/
noncomputable def sampleVarNat {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ((n : ℝ) - 1)⁻¹ * ∑ k ∈ Finset.range n, (X k ω - sampleMeanNat X n ω) ^ 2

theorem sampleVarNat_eq_sampleVariance {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    sampleVarNat X n ω = Ch03.sampleVariance (fun k : Fin n ↦ X k ω) := by
  simp only [sampleVarNat, sampleMeanNat, Ch03.sampleVariance, Fintype.card_fin]
  by_cases hn : n = 0
  · subst hn
    simp
  · congr 1
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hmean : TauCeti.finiteMean ℝ (fun j : Fin n ↦ X j ω) =
        (∑ j ∈ Finset.range n, X j ω) / (n : ℝ) := by
      rw [TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin, smul_eq_mul,
        Fin.sum_univ_eq_sum_range (fun j ↦ X j ω) n, div_eq_inv_mul]
    rw [hmean]

/-- **Almost Sure & In-Probability Consistency of Sample Variance** (helper for Theorem 5.10):
for i.i.d. square-integrable `X`, `Sₙ² → Var(X₀)` almost surely and in probability. -/
theorem sampleVarNat_tendsto_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hX : MemLp (X 0) 2 μ) (hindep : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ sampleVarNat X n ω) atTop (𝓝 Var[X 0; μ]) := by
  let m : ℝ := μ[X 0]
  let Y : ℕ → Ω → ℝ := fun k ω ↦ (X k ω - m) ^ 2
  have hXint : Integrable (X 0) μ := hX.integrable one_le_two
  have hYint : Integrable (Y 0) μ := (hX.sub (memLp_const m)).integrable_sq
  have hYmean : μ[Y 0] = Var[X 0; μ] := (variance_eq_integral hX.aemeasurable).symm
  have hYindep : Pairwise fun i j ↦ IndepFun (Y i) (Y j) μ := by
    intro i j hij
    exact ((hindep.indepFun hij).comp (measurable_id.sub_const m |>.pow_const 2)
      (measurable_id.sub_const m |>.pow_const 2))
  have hYident : ∀ i, IdentDistrib (Y i) (Y 0) μ μ := fun i ↦
    (hident i).comp ((measurable_id.sub_const m).pow_const 2)
  have hslln1 := strong_law_of_large_numbers hXint (fun _ _ hij ↦ hindep.indepFun hij) hident
  have hslln2 := strong_law_of_large_numbers hYint hYindep hYident
  rw [hYmean] at hslln2
  have hratio : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) - 1)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun n : ℕ ↦ (1 - (n : ℝ)⁻¹)⁻¹) atTop (𝓝 ((1 - (0 : ℝ))⁻¹)) := by
      refine (Tendsto.sub tendsto_const_nhds
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).inv₀ ?_
      norm_num
    simp only [sub_zero, inv_one] at hinv
    refine hinv.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn0]
  filter_upwards [hslln1, hslln2] with ω hω1 hω2
  have h_alg : ∀ᶠ n : ℕ in atTop,
      sampleVarNat X n ω =
        ((n : ℝ) / ((n : ℝ) - 1)) *
          ((∑ k ∈ Finset.range n, Y k ω) / (n : ℝ) - (sampleMeanNat X n ω - m) ^ 2) := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn1 : (n : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hsum_id : ∑ k ∈ Finset.range n, (X k ω - m) =
        (n : ℝ) * (sampleMeanNat X n ω - m) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      simp only [sampleMeanNat]
      field_simp [hn0]
    have hsum_sq : ∑ k ∈ Finset.range n, (X k ω - sampleMeanNat X n ω) ^ 2 =
        (∑ k ∈ Finset.range n, Y k ω) - (n : ℝ) * (sampleMeanNat X n ω - m) ^ 2 := by
      have hterm : ∀ k ∈ Finset.range n, (X k ω - sampleMeanNat X n ω) ^ 2 =
          Y k ω - 2 * (sampleMeanNat X n ω - m) * (X k ω - m) +
            (sampleMeanNat X n ω - m) ^ 2 := fun k _ ↦ by
        dsimp [Y]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, hsum_id, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    simp only [sampleVarNat, hsum_sq]
    field_simp [hn0, hn1]
  have hlim_sub : Tendsto
      (fun n ↦ (∑ k ∈ Finset.range n, Y k ω) / (n : ℝ) - (sampleMeanNat X n ω - m) ^ 2)
      atTop (𝓝 (Var[X 0; μ] - (m - m) ^ 2)) :=
    hω2.sub ((hω1.sub tendsto_const_nhds).pow 2)
  rw [sub_self, zero_pow two_ne_zero, sub_zero] at hlim_sub
  simpa using (hratio.mul hlim_sub).congr' (h_alg.mono fun _ h ↦ h.symm)

/-- **Studentized Central Limit Theorem** (Wasserman, Theorem 5.10):
for i.i.d. square-integrable `X` with `Var(X₀) > 0` and sample standard deviation
`Sₙ = √(sampleVarNat X n)`, `√n * (X̄ₙ - 𝔼[X₀]) / Sₙ →ᵈ N(0, 1)`. -/
theorem studentized_clt {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {μ' : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ}
    (hX : MemLp (X 0) 2 μ) (hvar : 0 < Var[X 0; μ])
    (hindep : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hZ : HasLaw Z (gaussianReal 0 1) μ') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦
        √(n : ℝ) * (sampleMeanNat X n ω - μ[X 0]) / √(sampleVarNat X n ω))
      atTop Z (fun _ ↦ μ) μ' := by
  have hae := sampleVarNat_tendsto_ae hX hindep hident
  have hmeas_var : ∀ n, AEStronglyMeasurable (fun ω ↦ sampleVarNat X n ω) μ := by
    intro n
    simp only [sampleVarNat, sampleMeanNat, div_eq_mul_inv]
    refine (Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦ ?_).const_mul _
    exact (((hident k).aestronglyMeasurable_fst).sub
      ((Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦
        (hident j).aestronglyMeasurable_fst).mul_const _)).pow 2
  have hprob_var : TendstoInMeasure μ (fun n ω ↦ sampleVarNat X n ω) atTop
      (fun _ ↦ Var[X 0; μ]) :=
    tendstoInMeasure_of_tendsto_ae hmeas_var hae
  have hratio_prob : TendstoInMeasure μ (fun n ω ↦ √(sampleVarNat X n ω) / √Var[X 0; μ])
      atTop (fun _ ↦ (1 : ℝ)) := by
    have hcont : Continuous (fun s : ℝ ↦ √s / √Var[X 0; μ]) :=
      Real.continuous_sqrt.div_const _
    have h1 : √Var[X 0; μ] / √Var[X 0; μ] = 1 :=
      div_self (Real.sqrt_pos.mpr hvar).ne'
    have hcmp := continuous_mapping_prob hcont hmeas_var hprob_var
    simpa only [h1] using hcmp
  have hmeas_ratio : ∀ n, AEStronglyMeasurable
      (fun ω ↦ √(sampleVarNat X n ω) / √Var[X 0; μ]) μ :=
    fun n ↦ (Real.continuous_sqrt.div_const _).comp_aestronglyMeasurable (hmeas_var n)
  have hclt := central_limit_theorem_standardized hX hvar.ne' hindep hident hZ
  have hdiv := slutsky_div hclt hratio_prob one_ne_zero (fun n ↦ (hmeas_ratio n).aemeasurable)
  refine hdiv.congr (fun n ↦ .of_forall fun ω ↦ ?_) (.of_forall fun ω ↦ ?_)
  · dsimp only
    rw [sampleMeanNat, div_div_div_cancel_right₀ (Real.sqrt_pos.mpr hvar).ne']
  · simp

/-- **Asymptotic Uniform Integrability** (Wasserman, Definition 5.19):
the upper tail integrals `∫⁻_{|Xᵢ| ≥ M} |Xᵢ| dμ` vanish uniformly eventually as `M → ∞`.
Using `∫⁻` ensures eventual integrability without Bochner zero-totalization vacuity. -/
def AsympUnifIntegrable {Ω ι : Type*} [MeasurableSpace Ω]
    (X : ι → Ω → ℝ) (l : Filter ι) (μ : Measure Ω) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 ≤ M ∧
    ∀ᶠ i in l, ∫⁻ ω in {ω | M ≤ |X i ω|}, ENNReal.ofReal |X i ω| ∂μ ≤ ENNReal.ofReal ε

/-- Every `UniformIntegrable` family (`L¹`) on a finite measure space is asymptotically
uniformly integrable in the sense of `AsympUnifIntegrable`. -/
theorem asympUnifIntegrable_of_uniformIntegrable {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {l : Filter ι} {X : ι → Ω → ℝ}
    (hUI : UniformIntegrable X 1 μ) :
    AsympUnifIntegrable X l μ := by
  intro ε hε
  obtain ⟨δ, hδ, hδ_bound⟩ := unifIntegrable_iff.mp hUI.unifIntegrable (ENNReal.ofReal ε)
    (ENNReal.ofReal_pos.mpr hε)
  by_cases hδ_top : δ = ∞
  · refine ⟨0, le_rfl, Eventually.of_forall fun i ↦ ?_⟩
    have hμs : μ {ω | (0 : ℝ) ≤ |X i ω|} ≤ δ := hδ_top ▸ le_top
    have hle := hδ_bound i {ω | (0 : ℝ) ≤ |X i ω|} hμs
    rw [eLpNorm_one_eq_lintegral_eNorm (hUI.aestronglyMeasurable i).restrict] at hle
    simpa only [Real.eNorm_eq_ofReal_abs] using hle
  have hδ_pos : 0 < δ.toReal := ENNReal.toReal_pos hδ.ne' hδ_top
  let C : ℝ := (⨆ i, eLpNorm (X i) 1 μ).toReal
  let M : ℝ := (C + 1) / δ.toReal
  have hC_nn : 0 ≤ C := ENNReal.toReal_nonneg
  have hM_pos : 0 < M := div_pos (by linarith) hδ_pos
  have hC_top : (⨆ i, eLpNorm (X i) 1 μ) ≠ ⊤ := hUI.iSup_eLpNorm_lt.ne
  refine ⟨M, hM_pos.le, Eventually.of_forall fun i ↦ ?_⟩
  have hL1 : ∫⁻ ω, ENNReal.ofReal |X i ω| ∂μ ≤ ENNReal.ofReal C := by
    have he := (eLpNorm_one_eq_lintegral_eNorm (hUI.aestronglyMeasurable i)).symm.le.trans
      ((le_iSup (fun j ↦ eLpNorm (X j) 1 μ) i).trans_eq (ENNReal.ofReal_toReal hC_top).symm)
    simpa only [Real.eNorm_eq_ofReal_abs] using he
  have hμs : μ {ω | M ≤ |X i ω|} ≤ δ := by
    have hm := mul_meas_ge_le_lintegral₀ (μ := μ)
      ((continuous_abs.measurable.comp_aemeasurable
        (hUI.aestronglyMeasurable i).aemeasurable).ennreal_ofReal) (ENNReal.ofReal M)
    have hsub : {ω | M ≤ |X i ω|} ⊆ {ω | ENNReal.ofReal M ≤ ENNReal.ofReal |X i ω|} :=
      fun _ h ↦ ENNReal.ofReal_le_ofReal h
    have hmul : ENNReal.ofReal M * μ {ω | M ≤ |X i ω|} ≤ ENNReal.ofReal C :=
      (mul_le_mul' le_rfl (measure_mono hsub)).trans hm |>.trans hL1
    have hdiv : μ {ω | M ≤ |X i ω|} ≤ ENNReal.ofReal C / ENNReal.ofReal M :=
      (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hM_pos).ne')
        (Or.inl ENNReal.ofReal_ne_top)).mpr (by rwa [mul_comm])
    refine hdiv.trans ?_
    rw [← ENNReal.ofReal_div_of_pos hM_pos, ← ENNReal.ofReal_toReal hδ_top]
    refine ENNReal.ofReal_le_ofReal ?_
    dsimp only [M]
    have hC1 : C / (C + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    calc C / ((C + 1) / δ.toReal) = (C / (C + 1)) * δ.toReal := by
          rw [div_div_eq_mul_div, div_mul_eq_mul_div, mul_comm C δ.toReal]
      _ ≤ 1 * δ.toReal := mul_le_mul_of_nonneg_right hC1 hδ_pos.le
      _ = δ.toReal := one_mul _
  have hle := hδ_bound i {ω | M ≤ |X i ω|} hμs
  rw [eLpNorm_one_eq_lintegral_eNorm (hUI.aestronglyMeasurable i).restrict] at hle
  simpa only [Real.eNorm_eq_ofReal_abs] using hle

/-- **Convergence of Expectations Under Asymptotic Uniform Integrability**
(Wasserman, Theorem 5.19):
if `Xᵢ →ᵈ Z` along `l` and `{Xᵢ}` is asymptotically uniformly integrable, then
`Xᵢ` is eventually integrable, `Z` is integrable, and `𝔼[Xᵢ] → 𝔼[Z]`. -/
theorem tendsto_integral_of_tendstoInDistribution_of_asympUnifIntegrable
    {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {μ' : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    {l : Filter ι} {X : ι → Ω → ℝ} {Z : Ω' → ℝ}
    (hdist : TendstoInDistribution X l Z (fun _ ↦ μ) μ')
    (hUI : AsympUnifIntegrable X l μ) :
    Tendsto (fun i ↦ ∫ ω, X i ω ∂μ) l (𝓝 (∫ ω, Z ω ∂μ')) := by
  rcases l.eq_or_neBot with rfl | _
  · exact tendsto_bot
  let μsP : ι → ProbabilityMeasure ℝ := fun i ↦
    ⟨μ.map (X i), (Measure.isProbabilityMeasure_map_iff
      (hdist.forall_aemeasurable i)).mpr inferInstance⟩
  let νP : ProbabilityMeasure ℝ :=
    ⟨μ'.map Z, (Measure.isProbabilityMeasure_map_iff hdist.aemeasurable_limit).mpr inferInstance⟩
  let μs : ι → FiniteMeasure ℝ := ProbabilityMeasure.toFiniteMeasure ∘ μsP
  let ν : FiniteMeasure ℝ := ProbabilityMeasure.toFiniteMeasure νP
  have hμs_coe (i : ι) : (μs i : Measure ℝ) = μ.map (X i) := rfl
  have hν_coe : (ν : Measure ℝ) = μ'.map Z := rfl
  have hweak : Tendsto μs l (𝓝 ν) :=
    (ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds l).1 hdist.tendsto
  obtain ⟨M1, hM1_nn, hM1_ev⟩ := hUI 1 zero_lt_one
  have htot_ev : ∀ᶠ i in l, ∫⁻ ω, ‖X i ω‖ₑ ∂μ ≤ ENNReal.ofReal (M1 + 1) := by
    filter_upwards [hM1_ev] with i hi
    let s : Set Ω := {ω | M1 ≤ |X i ω|}
    have hs_null : NullMeasurableSet s μ :=
      nullMeasurableSet_le aemeasurable_const
        (continuous_abs.measurable.comp_aemeasurable (hdist.forall_aemeasurable i))
    have hpw : ∀ ω, ‖X i ω‖ₑ ≤
        s.indicator (fun ω ↦ ENNReal.ofReal |X i ω|) ω + ENNReal.ofReal M1 := by
      intro ω
      rw [Real.eNorm_eq_ofReal_abs, Set.indicator_apply]
      split_ifs with hω
      · exact le_self_add
      · have hlt : |X i ω| < M1 := not_le.mp hω
        exact le_add_of_nonneg_of_le zero_le (ENNReal.ofReal_le_ofReal hlt.le)
    calc ∫⁻ ω, ‖X i ω‖ₑ ∂μ
        ≤ ∫⁻ ω, s.indicator (fun ω ↦ ENNReal.ofReal |X i ω|) ω + ENNReal.ofReal M1 ∂μ :=
          lintegral_mono hpw
      _ = ∫⁻ ω, s.indicator (fun ω ↦ ENNReal.ofReal |X i ω|) ω ∂μ +
            ∫⁻ _ : Ω, ENNReal.ofReal M1 ∂μ :=
          lintegral_add_right _ measurable_const
      _ = (∫⁻ ω in s, ENNReal.ofReal |X i ω| ∂μ) + ENNReal.ofReal M1 * μ Set.univ := by
          rw [lintegral_indicator₀ hs_null, lintegral_const]
      _ ≤ ENNReal.ofReal 1 + ENNReal.ofReal M1 := by
          rw [measure_univ, mul_one]
          exact add_le_add hi le_rfl
      _ = ENNReal.ofReal (M1 + 1) := by
          rw [← ENNReal.ofReal_add zero_le_one hM1_nn, add_comm 1 M1]
  have hpart {g : ℝ → ℝ≥0} (hg : Continuous g) (hgabs : ∀ x : ℝ, (g x : ℝ) ≤ |x|)
      (hgcut : ∀ R : ℝ, 1 ≤ R → ∀ x : ℝ, R ≤ (g x : ℝ) → R ≤ |x|) :
      Tendsto (fun i ↦ ∫⁻ x, (g x : ℝ≥0∞) ∂(μs i : Measure ℝ)) l
        (𝓝 (∫⁻ x, (g x : ℝ≥0∞) ∂(ν : Measure ℝ))) := by
    refine TauCeti.tendsto_lintegral_of_forall_exists_setLIntegral_le hg hweak fun ε hε ↦ ?_
    by_cases hε_top : ε = ⊤
    · refine ⟨0, Eventually.of_forall fun i ↦ ?_⟩
      simp [hε_top]
    have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
    obtain ⟨M, _, hM_ev⟩ := hUI ε.toReal hε_pos
    let R : ℝ≥0 := ⟨max M 1, by positivity⟩
    have hR1 : 1 ≤ (R : ℝ) := le_max_right _ _
    have hRM : M ≤ (R : ℝ) := le_max_left _ _
    refine ⟨R, ?_⟩
    filter_upwards [hM_ev] with i hi
    let A : Set ℝ := {x : ℝ | R ≤ g x}
    have hA_meas : MeasurableSet A := measurableSet_le measurable_const hg.measurable
    have hmap : ∫⁻ x in A, (g x : ℝ≥0∞) ∂(μ.map (X i)) =
        ∫⁻ ω, (A.indicator fun x ↦ (g x : ℝ≥0∞)) (X i ω) ∂μ := by
      rw [← lintegral_indicator hA_meas]
      exact lintegral_map'
        ((hg.measurable.coe_nnreal_ennreal.indicator hA_meas).aemeasurable)
        (hdist.forall_aemeasurable i)
    have hmono : ∫⁻ ω, (A.indicator fun x ↦ (g x : ℝ≥0∞)) (X i ω) ∂μ ≤
        ∫⁻ ω in {ω | M ≤ |X i ω|}, ENNReal.ofReal |X i ω| ∂μ := by
      have hsM_null : NullMeasurableSet {ω | M ≤ |X i ω|} μ :=
        nullMeasurableSet_le aemeasurable_const
          (continuous_abs.measurable.comp_aemeasurable (hdist.forall_aemeasurable i))
      rw [← lintegral_indicator₀ hsM_null]
      refine lintegral_mono fun ω ↦ ?_
      rw [Set.indicator_apply, Set.indicator_apply]
      split_ifs with h1 h2
      · have hg1 : ENNReal.ofReal (g (X i ω) : ℝ) ≤ ENNReal.ofReal |X i ω| :=
          ENNReal.ofReal_le_ofReal (hgabs (X i ω))
        simpa [ENNReal.ofReal_coe_nnreal] using hg1
      · exfalso
        have hRx : (R : ℝ) ≤ (g (X i ω) : ℝ) := by exact_mod_cast h1
        exact h2 (hRM.trans (hgcut R hR1 (X i ω) hRx))
      · exact bot_le
      · exact le_rfl
    rw [hμs_coe]
    exact hmap.le.trans (hmono.trans (hi.trans_eq (ENNReal.ofReal_toReal hε_top)))
  have hpos := hpart continuous_real_toNNReal
    (fun x ↦ by
      rw [Real.coe_toNNReal']
      exact max_le (le_abs_self x) (abs_nonneg x))
    (fun R hR x hx ↦ by
      have hpos_x : 0 < x := by
        by_contra! hx0
        rw [Real.coe_toNNReal', max_eq_right hx0] at hx
        linarith
      rw [Real.coe_toNNReal x hpos_x.le] at hx
      exact hx.trans (le_abs_self x))
  have hneg := hpart (continuous_real_toNNReal.comp continuous_neg)
    (fun x ↦ by
      dsimp only [Function.comp_def]
      rw [Real.coe_toNNReal']
      exact max_le (neg_le_abs x) (abs_nonneg x))
    (fun R hR x hx ↦ by
      dsimp only [Function.comp_def] at hx
      have hpos_nx : 0 < -x := by
        by_contra! hx0
        simp only [Real.coe_toNNReal'] at hx
        rw [max_eq_right hx0] at hx
        linarith
      rw [Real.coe_toNNReal (-x) hpos_nx.le] at hx
      exact hx.trans (neg_le_abs x))
  have hbound_pos : ∀ᶠ i in l,
      ∫⁻ x, (x.toNNReal : ℝ≥0∞) ∂(μs i : Measure ℝ) ≤ ENNReal.ofReal (M1 + 1) := by
    filter_upwards [htot_ev] with i hi
    have hmap : ∫⁻ x, (x.toNNReal : ℝ≥0∞) ∂(μ.map (X i)) =
        ∫⁻ ω, ((X i ω).toNNReal : ℝ≥0∞) ∂μ :=
      lintegral_map' continuous_real_toNNReal.measurable.coe_nnreal_ennreal.aemeasurable
        (hdist.forall_aemeasurable i)
    rw [hμs_coe]
    refine hmap.le.trans ((lintegral_mono fun ω ↦ ?_).trans hi)
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal']
    exact ENNReal.ofReal_le_ofReal (max_le (le_abs_self _) (abs_nonneg _))
  have hbound_neg : ∀ᶠ i in l,
      ∫⁻ x, ((-x).toNNReal : ℝ≥0∞) ∂(μs i : Measure ℝ) ≤ ENNReal.ofReal (M1 + 1) := by
    filter_upwards [htot_ev] with i hi
    have hmap : ∫⁻ x, ((-x).toNNReal : ℝ≥0∞) ∂(μ.map (X i)) =
        ∫⁻ ω, ((-X i ω).toNNReal : ℝ≥0∞) ∂μ :=
      lintegral_map'
        (continuous_real_toNNReal.comp continuous_neg).measurable.coe_nnreal_ennreal.aemeasurable
        (hdist.forall_aemeasurable i)
    rw [hμs_coe]
    refine hmap.le.trans ((lintegral_mono fun ω ↦ ?_).trans hi)
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal']
    exact ENNReal.ofReal_le_ofReal (max_le (neg_le_abs _) (abs_nonneg _))
  have hν_pos_lt : ∫⁻ x, (x.toNNReal : ℝ≥0∞) ∂(ν : Measure ℝ) < ⊤ :=
    (le_of_tendsto hpos hbound_pos).trans_lt ENNReal.ofReal_lt_top
  have hν_neg_lt : ∫⁻ x, ((-x).toNNReal : ℝ≥0∞) ∂(ν : Measure ℝ) < ⊤ :=
    (le_of_tendsto hneg hbound_neg).trans_lt ENNReal.ofReal_lt_top
  have hν_int : Integrable (id : ℝ → ℝ) (ν : Measure ℝ) := by
    refine ⟨measurable_id.aestronglyMeasurable, ?_⟩
    change ∫⁻ x : ℝ, ‖x‖ₑ ∂(ν : Measure ℝ) < ⊤
    have hle : (∫⁻ x : ℝ, ‖x‖ₑ ∂(ν : Measure ℝ)) ≤
        ∫⁻ x : ℝ, (x.toNNReal : ℝ≥0∞) + ((-x).toNNReal : ℝ≥0∞) ∂(ν : Measure ℝ) := by
      refine lintegral_mono fun x ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_add (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (by
        rcases le_total 0 x with hx | hx
        · simp [abs_of_nonneg hx, hx]
        · simp [abs_of_nonpos hx, hx])
    rw [lintegral_add_left continuous_real_toNNReal.measurable.coe_nnreal_ennreal] at hle
    exact hle.trans_lt (ENNReal.add_lt_top.mpr ⟨hν_pos_lt, hν_neg_lt⟩)
  have hν_eq : ∫ ω, Z ω ∂μ' =
      (∫⁻ x, (x.toNNReal : ℝ≥0∞) ∂(ν : Measure ℝ)).toReal -
        (∫⁻ x, ((-x).toNNReal : ℝ≥0∞) ∂(ν : Measure ℝ)).toReal := by
    have hmapZ : ∫ ω, Z ω ∂μ' = ∫ x : ℝ, id x ∂(ν : Measure ℝ) := by
      rw [hν_coe]
      exact (integral_map hdist.aemeasurable_limit measurable_id.aestronglyMeasurable).symm
    rw [hmapZ, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hν_int]
    rfl
  have hXi_eq : ∀ᶠ i in l, ∫ ω, X i ω ∂μ =
      (∫⁻ x, (x.toNNReal : ℝ≥0∞) ∂(μs i : Measure ℝ)).toReal -
        (∫⁻ x, ((-x).toNNReal : ℝ≥0∞) ∂(μs i : Measure ℝ)).toReal := by
    filter_upwards [htot_ev] with i hi
    have hXi_int : Integrable (X i) μ :=
      ⟨(hdist.forall_aemeasurable i).aestronglyMeasurable, hi.trans_lt ENNReal.ofReal_lt_top⟩
    have hXi_map_int : Integrable (id : ℝ → ℝ) (μs i : Measure ℝ) := by
      rw [hμs_coe]
      exact (integrable_map_measure measurable_id.aestronglyMeasurable
        (hdist.forall_aemeasurable i)).mpr hXi_int
    have hmapX : ∫ ω, X i ω ∂μ = ∫ x : ℝ, id x ∂(μs i : Measure ℝ) := by
      rw [hμs_coe]
      exact (integral_map (hdist.forall_aemeasurable i) measurable_id.aestronglyMeasurable).symm
    rw [hmapX, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hXi_map_int]
    rfl
  rw [hν_eq]
  have hsub := ((ENNReal.tendsto_toReal hν_pos_lt.ne).comp hpos).sub
    ((ENNReal.tendsto_toReal hν_neg_lt.ne).comp hneg)
  exact hsub.congr' (hXi_eq.mono fun _ h ↦ h.symm)

/-- **Vitali Convergence Theorem (In Probability + Uniform Integrability)**
(Wasserman, Theorem 5.19):
if `Xₙ →ᵖ Z` on a probability space and `{Xₙ}` is `L¹`-uniformly integrable, then
`Z ∈ L¹` and `𝔼[Xₙ] → 𝔼[Z]`. -/
theorem tendsto_integral_of_tendstoInMeasure_of_unifIntegrable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} {Z : Ω → ℝ}
    (hX : ∀ n, AEStronglyMeasurable (X n) μ)
    (hZ : AEMeasurable Z μ)
    (hprob : TendstoInMeasure μ X atTop Z)
    (hUI : UniformIntegrable X 1 μ) :
    Tendsto (fun n ↦ ∫ ω, X n ω ∂μ) atTop (𝓝 (∫ ω, Z ω ∂μ)) :=
  tendsto_integral_of_tendstoInDistribution_of_asympUnifIntegrable
    (tendstoInDistribution_of_tendstoInMeasure (fun n ↦ (hX n).aemeasurable) hZ hprob)
    (asympUnifIntegrable_of_uniformIntegrable hUI)

/-- **Moment Generating Function Continuity Lemma** (Wasserman, Lemma 5.20):
if `M_{μᵢ}(t) → M_μ(t)` on an open interval `(-δ, δ)` around `0` and `M_μ(t) < ∞` on `(-δ, δ)`,
then `μᵢ → μ` weakly as probability measures on `ℝ`. -/
theorem tendsto_of_tendsto_mgf {ι : Type*} {l : Filter ι}
    {μs : ι → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ} {δ : ℝ} (hδ : 0 < δ)
    (h_exp_lim : ∀ t ∈ Set.Ioo (-δ) δ,
      Integrable (fun x : ℝ ↦ Real.exp (t * x)) (μ : Measure ℝ))
    (hmgf : ∀ t ∈ Set.Ioo (-δ) δ,
      Tendsto (fun i ↦ mgf id (μs i : Measure ℝ) t) l (𝓝 (mgf id (μ : Measure ℝ) t))) :
    Tendsto μs l (𝓝 μ) := by
  set t₀ : ℝ := δ / 2 with ht₀_def
  have ht₀_pos : 0 < t₀ := half_pos hδ
  have ht₀_mem : t₀ ∈ Set.Ioo (-δ) δ := ⟨by linarith, by linarith⟩
  have hnt₀_mem : -t₀ ∈ Set.Ioo (-δ) δ := ⟨by linarith, by linarith⟩
  have h_pos_pos : 0 < mgf id (μ : Measure ℝ) t₀ := mgf_pos (h_exp_lim t₀ ht₀_mem)
  have h_pos_neg : 0 < mgf id (μ : Measure ℝ) (-t₀) := mgf_pos (h_exp_lim (-t₀) hnt₀_mem)
  have h_ev_pos : ∀ᶠ i in l,
      Integrable (fun x : ℝ ↦ Real.exp (t₀ * x)) (μs i : Measure ℝ) := by
    filter_upwards [(hmgf t₀ ht₀_mem).eventually (lt_mem_nhds h_pos_pos)] with i hi
    exact mgf_pos_iff.mp hi
  have h_ev_neg : ∀ᶠ i in l,
      Integrable (fun x : ℝ ↦ Real.exp ((-t₀) * x)) (μs i : Measure ℝ) := by
    filter_upwards [(hmgf (-t₀) hnt₀_mem).eventually (lt_mem_nhds h_pos_neg)] with i hi
    exact mgf_pos_iff.mp hi
  let C_real : ℝ := mgf id (μ : Measure ℝ) t₀ + mgf id (μ : Measure ℝ) (-t₀) + 1
  have hC_pos : 0 < C_real := by linarith
  let C : ℝ≥0 := C_real.toNNReal
  have hC_coe : (C : ℝ) = C_real := Real.coe_toNNReal C_real hC_pos.le
  have h_ev_sum : ∀ᶠ i in l,
      mgf id (μs i : Measure ℝ) t₀ + mgf id (μs i : Measure ℝ) (-t₀) ≤ C_real := by
    have hsum : Tendsto
        (fun i ↦ mgf id (μs i : Measure ℝ) t₀ + mgf id (μs i : Measure ℝ) (-t₀))
        l (𝓝 (mgf id (μ : Measure ℝ) t₀ + mgf id (μ : Measure ℝ) (-t₀))) :=
      (hmgf t₀ ht₀_mem).add (hmgf (-t₀) hnt₀_mem)
    exact hsum.eventually (eventually_le_nhds (lt_add_one _))
  have h_quad_exp : ∀ x : ℝ,
      x ^ 2 ≤ (4 / t₀ ^ 2) * (Real.exp (t₀ * x) + Real.exp (-t₀ * x)) := by
    have h_u : ∀ u : ℝ, 0 ≤ u → u ^ 2 / 4 ≤ Real.exp u := by
      intro u hu
      have h1 : 0 ≤ u / 2 + 1 := by linarith
      have h2 := pow_le_pow_left₀ h1 (Real.add_one_le_exp (u / 2)) 2
      have hsq : (Real.exp (u / 2)) ^ 2 = Real.exp u := by
        rw [← Real.exp_natCast_mul]
        congr 1
        ring
      have hle : u ^ 2 / 4 ≤ (u / 2 + 1) ^ 2 := by nlinarith
      exact hle.trans (h2.trans_eq hsq)
    intro x
    have hsum_le : (t₀ * x) ^ 2 / 4 ≤ Real.exp (t₀ * x) + Real.exp (-t₀ * x) := by
      rcases le_total 0 (t₀ * x) with hx | hx
      · exact (h_u (t₀ * x) hx).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
      · have hnx : 0 ≤ -t₀ * x := by linarith
        have h1 : (-t₀ * x) ^ 2 / 4 ≤ Real.exp (-t₀ * x) := h_u (-t₀ * x) hnx
        have hsq : (-t₀ * x) ^ 2 = (t₀ * x) ^ 2 := by ring
        rw [hsq] at h1
        exact h1.trans (le_add_of_nonneg_left (Real.exp_pos _).le)
    rw [mul_pow] at hsum_le
    have ht₀2 : 0 < t₀ ^ 2 := sq_pos_of_pos ht₀_pos
    rw [div_mul_eq_mul_div, le_div_iff₀ ht₀2]
    nlinarith
  let s : Set ι := {i |
    Integrable (fun x : ℝ ↦ Real.exp (t₀ * x)) (μs i : Measure ℝ) ∧
    Integrable (fun x : ℝ ↦ Real.exp ((-t₀) * x)) (μs i : Measure ℝ) ∧
    mgf id (μs i : Measure ℝ) t₀ + mgf id (μs i : Measure ℝ) (-t₀) ≤ C_real}
  have hs : s ∈ l := h_ev_pos.and (h_ev_neg.and h_ev_sum)
  have hcomp : IsCompact (closure (μs '' s)) := by
    refine isCompact_closure_of_isTightMeasureSet
      (TauCeti.isTightMeasureSet_of_lintegral_edist_rpow_le (0 : ℝ) two_pos
        (C := ENNReal.ofReal ((4 / t₀ ^ 2) * C_real)) ENNReal.ofReal_ne_top ?_)
    rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    have hint_sum : Integrable (fun x : ℝ ↦ Real.exp (t₀ * x) + Real.exp (-t₀ * x))
        (μs i : Measure ℝ) := hi.1.add (by simpa only [neg_mul] using hi.2.1)
    have hle_lint : ∫⁻ x : ℝ, edist x 0 ^ (2 : ℝ) ∂(μs i : Measure ℝ) ≤
        ∫⁻ x : ℝ, ENNReal.ofReal ((4 / t₀ ^ 2) * (Real.exp (t₀ * x) + Real.exp (-t₀ * x)))
          ∂(μs i : Measure ℝ) := by
      refine lintegral_mono fun x ↦ ?_
      rw [edist_dist, dist_zero_right, Real.norm_eq_abs,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg x) zero_le_two, Real.rpow_two, sq_abs]
      exact ENNReal.ofReal_le_ofReal (h_quad_exp x)
    refine hle_lint.trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hint_sum.const_mul _)
      (ae_of_all _ fun _ ↦ by positivity), integral_const_mul]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [integral_add hi.1 (by simpa only [neg_mul] using hi.2.1)]
    simpa only [mgf, id_eq] using hi.2.2
  refine hcomp.tendsto_nhds_of_unique_mapClusterPt
    (mem_of_superset hs fun i hi ↦ subset_closure (mem_image_of_mem μs hi)) fun ν _ hν ↦ ?_
  obtain ⟨U, hU, hνU⟩ := mapClusterPt_iff_ultrafilter.mp hν
  have hνU' := (ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds _).1 hνU
  have hν_mgf : ∀ t ∈ Set.Ioo (-t₀ / 2) (t₀ / 2),
      mgf id (ν : Measure ℝ) t = mgf id (μ : Measure ℝ) t := by
    intro t ⟨ht_low, ht_high⟩
    have hC_bound : ∀ᶠ i in U,
        ∫⁻ x : ℝ, ‖Real.exp (t * x)‖ₑ ^ (2 : ℝ) ∂(μs i : Measure ℝ) ≤ C := by
      filter_upwards [hU hs] with i hi
      have hint_sum : Integrable (fun x : ℝ ↦ Real.exp (t₀ * x) + Real.exp (-t₀ * x))
          (μs i : Measure ℝ) := hi.1.add (by simpa only [neg_mul] using hi.2.1)
      have hpw : ∀ x : ℝ, ‖Real.exp (t * x)‖ₑ ^ (2 : ℝ) ≤
          ENNReal.ofReal (Real.exp (t₀ * x) + Real.exp (-t₀ * x)) := by
        intro x
        rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.exp_pos _),
          ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le zero_le_two,
          Real.rpow_two, sq, ← Real.exp_add, ← two_mul, ← mul_assoc]
        refine ENNReal.ofReal_le_ofReal ?_
        rcases le_total 0 x with hx | hx
        · have h_exp : Real.exp ((2 * t) * x) ≤ Real.exp (t₀ * x) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hx)
          exact h_exp.trans (le_add_of_nonneg_right (Real.exp_pos _).le)
        · have h_exp : Real.exp ((2 * t) * x) ≤ Real.exp ((-t₀) * x) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right (by linarith) hx)
          exact h_exp.trans (by simpa only [neg_mul] using
            le_add_of_nonneg_left (Real.exp_pos (t₀ * x)).le)
      refine (lintegral_mono hpw).trans ?_
      rw [← ofReal_integral_eq_lintegral_ofReal hint_sum (ae_of_all _ fun _ ↦ by positivity),
        integral_add hi.1 (by simpa only [neg_mul] using hi.2.1)]
      have hle : ∫ x, Real.exp (t₀ * x) ∂(μs i : Measure ℝ) +
          ∫ x, Real.exp (-t₀ * x) ∂(μs i : Measure ℝ) ≤ (C : ℝ) := by
        rw [hC_coe]
        simpa only [mgf, id_eq] using hi.2.2
      exact (ENNReal.ofReal_le_ofReal hle).trans_eq ENNReal.ofReal_coe_nnreal
    have h_lim_U1 := TauCeti.tendsto_integral_of_rpow_bound
      (f := fun x : ℝ ↦ Real.exp (t * x)) (by fun_prop) hνU' one_lt_two hC_bound
    have ht_mem : t ∈ Set.Ioo (-δ) δ := ⟨by linarith, by linarith⟩
    have h_lim_U2 := (hmgf t ht_mem).mono_left hU
    have heq : ∫ x, Real.exp (t * x) ∂(ν : Measure ℝ) = mgf id (μ : Measure ℝ) t :=
      tendsto_nhds_unique h_lim_U1 h_lim_U2
    simpa only [mgf, id_eq] using heq
  have hint0 : (0 : ℝ) ∈ interior (integrableExpSet id (μ : Measure ℝ)) := by
    have hsub : Set.Ioo (-δ) δ ⊆ integrableExpSet id (μ : Measure ℝ) :=
      fun t ht ↦ h_exp_lim t ht
    exact interior_mono hsub (by rw [isOpen_Ioo.interior_eq]; exact ⟨neg_lt_zero.mpr hδ, hδ⟩)
  have hev_mgf : mgf id (μ : Measure ℝ) =ᶠ[𝓝 0] mgf id (ν : Measure ℝ) := by
    refine Filter.eventually_of_mem
      (Ioo_mem_nhds (by linarith : -t₀ / 2 < 0) (by linarith : (0 : ℝ) < t₀ / 2))
      fun t ht ↦ (hν_mgf t ht).symm
  exact ProbabilityMeasure.toMeasure_injective (TauCeti.Measure.ext_of_mgf hint0 hev_mgf).symm

/-- **Moment Generating Function Continuity Lemma (Random Variable Form)**
(Wasserman, Lemma 5.20):
if `M_{Xᵢ}(t) → M_Z(t)` on `(-δ, δ)` with `M_Z(t) < ∞` on `(-δ, δ)`, then `Xᵢ →ᵈ Z`. -/
theorem tendstoInDistribution_of_tendsto_mgf {Ω Ω' ι : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {μ' : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    {l : Filter ι} {X : ι → Ω → ℝ} {Z : Ω' → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hXm : ∀ i, AEMeasurable (X i) μ) (hZm : AEMeasurable Z μ')
    (h_exp_lim : ∀ t ∈ Set.Ioo (-δ) δ, Integrable (fun ω ↦ Real.exp (t * Z ω)) μ')
    (hmgf : ∀ t ∈ Set.Ioo (-δ) δ, Tendsto (fun i ↦ mgf (X i) μ t) l (𝓝 (mgf Z μ' t))) :
    TendstoInDistribution X l Z (fun _ ↦ μ) μ' := by
  let μs : ι → ProbabilityMeasure ℝ := fun i ↦
    ⟨μ.map (X i), (Measure.isProbabilityMeasure_map_iff (hXm i)).mpr inferInstance⟩
  let ν : ProbabilityMeasure ℝ :=
    ⟨μ'.map Z, (Measure.isProbabilityMeasure_map_iff hZm).mpr inferInstance⟩
  have h_exp_map : ∀ t ∈ Set.Ioo (-δ) δ,
      Integrable (fun x : ℝ ↦ Real.exp (t * x)) (ν : Measure ℝ) := by
    intro t ht
    exact (integrable_map_measure (measurable_const_mul t).exp.aestronglyMeasurable hZm).mpr
      (h_exp_lim t ht)
  have hmgf_map : ∀ t ∈ Set.Ioo (-δ) δ,
      Tendsto (fun i ↦ mgf id (μs i : Measure ℝ) t) l (𝓝 (mgf id (ν : Measure ℝ) t)) := by
    intro t ht
    have hL : (fun i ↦ mgf (X i) μ t) = (fun i ↦ mgf id (μs i : Measure ℝ) t) :=
      funext fun i ↦ congrFun (mgf_id_map (hXm i)).symm t
    have hR : mgf Z μ' t = mgf id (ν : Measure ℝ) t := congrFun (mgf_id_map hZm).symm t
    rw [← hL, ← hR]
    exact hmgf t ht
  exact ⟨hXm, hZm, tendsto_of_tendsto_mgf hδ h_exp_map hmgf_map⟩

end StudentizedAndWeakConvergence

section BerryEsseen

private lemma be_integrable_sum {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {s : Finset ι} {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω
      exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma be_integral_sum {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {s : Finset ι} {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, ∑ i ∈ s, f i ω ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω
      exact Finset.sum_insert ha
    rw [heq, integral_add (hf a (Finset.mem_insert_self a s))
      (be_integrable_sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma be_memLp_sum {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {s : Finset ι} {f : ι → Ω → ℝ} {p : ℝ≥0∞} (hf : ∀ i ∈ s, MemLp (f i) p μ) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) p μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω
      exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_eq_sub_of_hasDerivAt_ne {F F' : ℝ → ℝ} {z a b : ℝ}
    (hcont : Continuous F) (hint : IntervalIntegrable F' volume a b)
    (hderiv : ∀ x, x ≠ z → HasDerivAt F (F' x) x) :
    ∫ x in a..b, F' x = F b - F a := by
  have hle : ∀ u v : ℝ, u ≤ v → IntervalIntegrable F' volume u v →
      ∫ x in u..v, F' x = F v - F u := by
    intro u v huv huv_int
    by_cases hz : z ∈ Set.Ioo u v
    · have huz : u ≤ z := hz.1.le
      have hzv : z ≤ v := hz.2.le
      have hint1 : IntervalIntegrable F' volume u z :=
        huv_int.mono_set (by
          rw [Set.uIcc_of_le huz, Set.uIcc_of_le huv]
          exact Set.Icc_subset_Icc_right hzv)
      have hint2 : IntervalIntegrable F' volume z v :=
        huv_int.mono_set (by
          rw [Set.uIcc_of_le hzv, Set.uIcc_of_le huv]
          exact Set.Icc_subset_Icc_left huz)
      have h1 : ∫ x in u..z, F' x = F z - F u :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huz hcont.continuousOn
          (fun x hx ↦ hderiv x hx.2.ne) hint1
      have h2 : ∫ x in z..v, F' x = F v - F z :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hzv hcont.continuousOn
          (fun x hx ↦ hderiv x hx.1.ne') hint2
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, h1, h2]
      ring
    · refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv hcont.continuousOn
        (fun x hx ↦ hderiv x (fun hxz ↦ hz (by rw [← hxz]; exact hx))) huv_int
  rcases le_total a b with hab | hba
  · exact hle a b hab hint
  · rw [intervalIntegral.integral_symm, hle b a hba hint.symm, neg_sub]

private noncomputable def beTest (z w : ℝ) : ℝ :=
  (Set.Iic z).indicator (fun _ ↦ (1 : ℝ)) w

private noncomputable def beSteinF (z w : ℝ) : ℝ :=
  TauCeti.Probability.steinSolution (beTest z) w

private noncomputable def beSteinG (z w : ℝ) : ℝ :=
  w * beSteinF z w

private noncomputable def beSteinD (z w : ℝ) : ℝ :=
  beSteinG z w + beTest z w - cdf (gaussianReal 0 1) z

private lemma beTest_measurable (z : ℝ) : Measurable (beTest z) :=
  measurable_const.indicator measurableSet_Iic

private lemma beTest_integrable (z : ℝ) : Integrable (beTest z) (gaussianReal 0 1) :=
  (integrable_const (1 : ℝ)).indicator measurableSet_Iic

private lemma integral_beTest (z : ℝ) :
    ∫ x, beTest z x ∂gaussianReal 0 1 = cdf (gaussianReal 0 1) z := by
  simp only [beTest]
  rw [integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_one, cdf_eq_real]

private lemma beSteinF_eq_of_le {z w : ℝ} (wz : w ≤ z) :
    beSteinF z w =
      √(2 * Real.pi) * Real.exp (w ^ 2 / 2) *
        cdf (gaussianReal 0 1) w * (1 - cdf (gaussianReal 0 1) z) := by
  rw [beSteinF, TauCeti.Probability.steinSolution_def, integral_beTest]
  have hcongr : Set.EqOn
      (fun t ↦ (beTest z t - cdf (gaussianReal 0 1) z) * Real.exp (-(t ^ 2 / 2)))
      (fun t ↦ (√(2 * Real.pi) * (1 - cdf (gaussianReal 0 1) z)) * gaussianPDFReal 0 1 t)
      (Set.Iic w) := by
    intro t ht
    have htz : t ≤ z := ht.trans wz
    simp only [beTest]
    rw [Set.indicator_of_mem htz, TauCeti.Probability.exp_neg_sq_div_two_eq_mul_gaussianPDFReal]
    ring
  rw [setIntegral_congr_fun measurableSet_Iic hcongr, integral_const_mul,
    TauCeti.Probability.integral_Iic_gaussianPDFReal 0 one_ne_zero w,
    ← TauCeti.Probability.cdf_gaussianReal_eq 0 one_ne_zero w]
  ring

private lemma beSteinF_eq_of_ge {z w : ℝ} (zw : z ≤ w) :
    beSteinF z w =
      √(2 * Real.pi) * Real.exp (w ^ 2 / 2) *
        cdf (gaussianReal 0 1) z * (1 - cdf (gaussianReal 0 1) w) := by
  rw [beSteinF, TauCeti.Probability.steinSolution_eq_neg_integral_Ioi (beTest_integrable z) w,
    integral_beTest]
  have hcongr : Set.EqOn
      (fun t ↦ (beTest z t - cdf (gaussianReal 0 1) z) * Real.exp (-(t ^ 2 / 2)))
      (fun t ↦ -(√(2 * Real.pi) * cdf (gaussianReal 0 1) z) * gaussianPDFReal 0 1 t)
      (Set.Ioi w) := by
    intro t ht
    have htz : ¬ t ≤ z := not_le_of_gt (zw.trans_lt ht)
    simp only [beTest]
    rw [Set.indicator_of_notMem htz, TauCeti.Probability.exp_neg_sq_div_two_eq_mul_gaussianPDFReal]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    TauCeti.Probability.integral_Ioi_gaussianPDFReal_eq_cdf 0 one_ne_zero w]
  have harg : (0 - w) / √((1 : ℝ≥0) : ℝ) = -w := by simp
  rw [harg, TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
  ring

private lemma continuous_beSteinF (z : ℝ) : Continuous (beSteinF z) := by
  let g : ℝ → ℝ :=
    fun t ↦ (beTest z t - ∫ x, beTest z x ∂gaussianReal 0 1) * Real.exp (-(t ^ 2 / 2))
  have hg : Integrable g :=
    TauCeti.Probability.integrable_steinSolution_integrand (beTest_integrable z)
  have hprim : Continuous (fun w ↦ ∫ t in (0 : ℝ)..w, g t) := hg.continuous_primitive 0
  have heq : (fun w ↦ Real.exp (w ^ 2 / 2) * ((∫ t in Set.Iic 0, g t) + ∫ t in (0 : ℝ)..w, g t)) =
      beSteinF z := by
    ext w
    have hI : (∫ t in Set.Iic 0, g t) + ∫ t in (0 : ℝ)..w, g t = ∫ t in Set.Iic w, g t := by
      rw [← intervalIntegral.integral_Iic_sub_Iic hg.integrableOn hg.integrableOn]
      ring
    rw [hI, beSteinF, TauCeti.Probability.steinSolution_def]
  rw [← heq]
  fun_prop

private lemma beSteinF_nonneg (z w : ℝ) : 0 ≤ beSteinF z w := by
  have hΦ0 : ∀ x, 0 ≤ cdf (gaussianReal 0 1) x := cdf_nonneg _
  have hΦ1 : ∀ x, 0 ≤ 1 - cdf (gaussianReal 0 1) x := fun x ↦ sub_nonneg.mpr (cdf_le_one _ x)
  rcases le_total w z with hwz | hzw
  · rw [beSteinF_eq_of_le hwz]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le) (hΦ0 w)) (hΦ1 z)
  · rw [beSteinF_eq_of_ge hzw]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le) (hΦ0 z)) (hΦ1 w)

private lemma exp_mul_one_sub_cdf_le_half {r : ℝ} (hr : 0 ≤ r) :
    Real.exp (r ^ 2 / 2) * (1 - cdf (gaussianReal 0 1) r) ≤ 1 / 2 := by
  have h := TauCeti.Probability.one_sub_cdf_gaussianReal_le_exp_div_two hr
  calc Real.exp (r ^ 2 / 2) * (1 - cdf (gaussianReal 0 1) r)
      ≤ Real.exp (r ^ 2 / 2) * (Real.exp (-r ^ 2 / 2) / 2) :=
        mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ = (Real.exp (r ^ 2 / 2) * Real.exp (-(r ^ 2 / 2))) / 2 := by rw [neg_div]; ring
    _ = 1 / 2 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

private lemma beSteinF_le (z w : ℝ) : beSteinF z w ≤ 3 / 2 := by
  have hΦ0 : ∀ x, 0 ≤ cdf (gaussianReal 0 1) x := cdf_nonneg _
  have hΦ1 : ∀ x, cdf (gaussianReal 0 1) x ≤ 1 := cdf_le_one _
  have hΦsub1 : ∀ x, 1 - cdf (gaussianReal 0 1) x ≤ 1 := fun x ↦ by linarith [hΦ0 x]
  have hsqrt_le : √(2 * Real.pi) ≤ 3 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.pi_lt_four]⟩
  have hbase : √(2 * Real.pi) / 2 ≤ 3 / 2 := by linarith
  have hmono := monotone_cdf (gaussianReal 0 1)
  have hneg_le : w ≤ 0 → Real.exp (w ^ 2 / 2) * cdf (gaussianReal 0 1) w ≤ 1 / 2 := by
    intro hw
    have hw' : 0 ≤ -w := neg_nonneg.mpr hw
    have hcdf : cdf (gaussianReal 0 1) w = 1 - cdf (gaussianReal 0 1) (-w) := by
      simpa only [neg_neg] using (TauCeti.Probability.cdf_gaussianReal_zero_one_neg (-w))
    rw [hcdf, show w ^ 2 = (-w) ^ 2 by ring]
    exact exp_mul_one_sub_cdf_le_half hw'
  refine le_trans ?_ hbase
  rcases le_total w z with hwz | hzw <;> rcases le_or_gt w 0 with hw0 | hw0
  · rw [beSteinF_eq_of_le hwz]
    calc √(2 * Real.pi) * Real.exp (w ^ 2 / 2) * cdf (gaussianReal 0 1) w *
          (1 - cdf (gaussianReal 0 1) z)
        = √(2 * Real.pi) * (Real.exp (w ^ 2 / 2) * cdf (gaussianReal 0 1) w) *
            (1 - cdf (gaussianReal 0 1) z) := by ring
      _ ≤ √(2 * Real.pi) * (1 / 2) * 1 := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (hneg_le hw0) (by positivity))
            (hΦsub1 z) (by linarith [hΦ1 z]) (by positivity)
      _ = √(2 * Real.pi) / 2 := by ring
  · rw [beSteinF_eq_of_le hwz]
    have hsub : 1 - cdf (gaussianReal 0 1) z ≤ 1 - cdf (gaussianReal 0 1) w :=
      sub_le_sub_left (hmono hwz) 1
    have hpre : 0 ≤ √(2 * Real.pi) * Real.exp (w ^ 2 / 2) * cdf (gaussianReal 0 1) w :=
      mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le) (hΦ0 w)
    calc √(2 * Real.pi) * Real.exp (w ^ 2 / 2) * cdf (gaussianReal 0 1) w *
          (1 - cdf (gaussianReal 0 1) z)
        ≤ √(2 * Real.pi) * Real.exp (w ^ 2 / 2) * cdf (gaussianReal 0 1) w *
            (1 - cdf (gaussianReal 0 1) w) := mul_le_mul_of_nonneg_left hsub hpre
      _ = √(2 * Real.pi) * (Real.exp (w ^ 2 / 2) * (1 - cdf (gaussianReal 0 1) w)) *
            cdf (gaussianReal 0 1) w := by ring
      _ ≤ √(2 * Real.pi) * (1 / 2) * 1 := by
          refine mul_le_mul
            (mul_le_mul_of_nonneg_left (exp_mul_one_sub_cdf_le_half hw0.le) (by positivity))
            (hΦ1 w) (hΦ0 w) (by positivity)
      _ = √(2 * Real.pi) / 2 := by ring
  · rw [beSteinF_eq_of_ge hzw]
    have hle_cdf : cdf (gaussianReal 0 1) z ≤ cdf (gaussianReal 0 1) w := hmono hzw
    have hpre1 : 0 ≤ √(2 * Real.pi) * Real.exp (w ^ 2 / 2) :=
      mul_nonneg (by positivity) (Real.exp_pos _).le
    have hpre2 : 0 ≤ 1 - cdf (gaussianReal 0 1) w := by linarith [hΦ1 w]
    calc √(2 * Real.pi) * Real.exp (w ^ 2 / 2) * cdf (gaussianReal 0 1) z *
          (1 - cdf (gaussianReal 0 1) w)
        ≤ √(2 * Real.pi) * (Real.exp (w ^ 2 / 2) * cdf (gaussianReal 0 1) w) * 1 := by
          have := mul_le_mul (mul_le_mul_of_nonneg_left hle_cdf hpre1) (hΦsub1 w) hpre2
            (mul_nonneg hpre1 (hΦ0 w))
          linarith
      _ ≤ √(2 * Real.pi) * (1 / 2) * 1 := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hneg_le hw0) (by positivity)) zero_le_one
      _ = √(2 * Real.pi) / 2 := by ring
  · rw [beSteinF_eq_of_ge hzw]
    calc √(2 * Real.pi) * Real.exp (w ^ 2 / 2) * cdf (gaussianReal 0 1) z *
          (1 - cdf (gaussianReal 0 1) w)
        = √(2 * Real.pi) * (Real.exp (w ^ 2 / 2) * (1 - cdf (gaussianReal 0 1) w)) *
            cdf (gaussianReal 0 1) z := by ring
      _ ≤ √(2 * Real.pi) * (1 / 2) * 1 := by
          refine mul_le_mul
            (mul_le_mul_of_nonneg_left (exp_mul_one_sub_cdf_le_half hw0.le) (by positivity))
            (hΦ1 z) (hΦ0 z) (by positivity)
      _ = √(2 * Real.pi) / 2 := by ring

private lemma mul_exp_one_sub_cdf_le_one {r : ℝ} (hr : 0 < r) :
    r * (√(2 * Real.pi) * Real.exp (r ^ 2 / 2) * (1 - cdf (gaussianReal 0 1) r)) ≤ 1 := by
  have hm := TauCeti.Probability.one_sub_cdf_gaussianReal_lt_gaussianPDFReal_div hr
  rw [TauCeti.Probability.gaussianPDFReal_zero_one] at hm
  have hprod : r * (√(2 * Real.pi) * Real.exp (r ^ 2 / 2) *
      ((√(2 * Real.pi))⁻¹ * Real.exp (-(r ^ 2 / 2)) / r)) = 1 := by
    have hπ : √(2 * Real.pi) ≠ 0 := by positivity
    have he1 : Real.exp (r ^ 2 / 2) * Real.exp (-(r ^ 2 / 2)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc r * (√(2 * Real.pi) * Real.exp (r ^ 2 / 2) *
          ((√(2 * Real.pi))⁻¹ * Real.exp (-(r ^ 2 / 2)) / r))
        = (r * r⁻¹) * (√(2 * Real.pi) * (√(2 * Real.pi))⁻¹) *
            (Real.exp (r ^ 2 / 2) * Real.exp (-(r ^ 2 / 2))) := by ring
      _ = 1 := by rw [mul_inv_cancel₀ hr.ne', mul_inv_cancel₀ hπ, he1]; ring
  have hm' : r * (√(2 * Real.pi) * Real.exp (r ^ 2 / 2) * (1 - cdf (gaussianReal 0 1) r)) ≤
      r * (√(2 * Real.pi) * Real.exp (r ^ 2 / 2) *
        ((√(2 * Real.pi))⁻¹ * Real.exp (-(r ^ 2 / 2)) / r)) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hm.le (mul_nonneg (by positivity) (Real.exp_pos _).le)) hr.le
  exact hm'.trans_eq hprod

private lemma beSteinG_bounds (z w : ℝ) :
    -(1 - cdf (gaussianReal 0 1) z) ≤ beSteinG z w ∧ beSteinG z w ≤ cdf (gaussianReal 0 1) z := by
  have hΦ0 : ∀ x, 0 ≤ cdf (gaussianReal 0 1) x := cdf_nonneg _
  have hΦ1 : ∀ x, cdf (gaussianReal 0 1) x ≤ 1 := cdf_le_one _
  have hmono := monotone_cdf (gaussianReal 0 1)
  have hf_nn : 0 ≤ beSteinF z w := beSteinF_nonneg z w
  rcases lt_trichotomy w 0 with hw | rfl | hw
  · have hg_np : beSteinG z w ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hw.le hf_nn
    refine ⟨?_, hg_np.trans (hΦ0 z)⟩
    have hle_pos : -w * beSteinF z w ≤ 1 - cdf (gaussianReal 0 1) z := by
      have hnw : 0 < -w := neg_pos.mpr hw
      have hΦneg : cdf (gaussianReal 0 1) w = 1 - cdf (gaussianReal 0 1) (-w) := by
        simpa only [neg_neg] using (TauCeti.Probability.cdf_gaussianReal_zero_one_neg (-w))
      have hf_le : beSteinF z w ≤
          √(2 * Real.pi) * Real.exp ((-w) ^ 2 / 2) *
            (1 - cdf (gaussianReal 0 1) (-w)) * (1 - cdf (gaussianReal 0 1) z) := by
        rcases le_total w z with hwz | hzw
        · rw [beSteinF_eq_of_le hwz, hΦneg, show w ^ 2 = (-w) ^ 2 by ring]
        · rw [beSteinF_eq_of_ge hzw, show w ^ 2 = (-w) ^ 2 by ring]
          have h1 : cdf (gaussianReal 0 1) z ≤ cdf (gaussianReal 0 1) w := hmono hzw
          have h2 : 1 - cdf (gaussianReal 0 1) w ≤ 1 - cdf (gaussianReal 0 1) z :=
            sub_le_sub_left h1 1
          have hpre : 0 ≤ √(2 * Real.pi) * Real.exp ((-w) ^ 2 / 2) :=
            mul_nonneg (by positivity) (Real.exp_pos _).le
          calc √(2 * Real.pi) * Real.exp ((-w) ^ 2 / 2) * cdf (gaussianReal 0 1) z *
                (1 - cdf (gaussianReal 0 1) w)
              ≤ √(2 * Real.pi) * Real.exp ((-w) ^ 2 / 2) * cdf (gaussianReal 0 1) w *
                  (1 - cdf (gaussianReal 0 1) z) :=
                mul_le_mul (mul_le_mul_of_nonneg_left h1 hpre) h2 (by linarith [hΦ1 w])
                  (mul_nonneg hpre (hΦ0 w))
            _ = √(2 * Real.pi) * Real.exp ((-w) ^ 2 / 2) *
                  (1 - cdf (gaussianReal 0 1) (-w)) * (1 - cdf (gaussianReal 0 1) z) := by
                rw [hΦneg]
      calc -w * beSteinF z w
          ≤ (1 - cdf (gaussianReal 0 1) z) *
              (-w * (√(2 * Real.pi) * Real.exp ((-w) ^ 2 / 2) *
                (1 - cdf (gaussianReal 0 1) (-w)))) := by
            have := mul_le_mul_of_nonneg_left hf_le hnw.le
            linarith
        _ ≤ (1 - cdf (gaussianReal 0 1) z) * 1 :=
            mul_le_mul_of_nonneg_left (mul_exp_one_sub_cdf_le_one hnw) (by linarith [hΦ1 z])
        _ = 1 - cdf (gaussianReal 0 1) z := mul_one _
    rw [beSteinG]
    linarith
  · simp only [beSteinG, zero_mul]
    exact ⟨by linarith [hΦ1 z], hΦ0 z⟩
  · have hg_nn : 0 ≤ beSteinG z w := mul_nonneg hw.le hf_nn
    refine ⟨by linarith [hΦ1 z], ?_⟩
    have hf_le : beSteinF z w ≤
        √(2 * Real.pi) * Real.exp (w ^ 2 / 2) *
          cdf (gaussianReal 0 1) z * (1 - cdf (gaussianReal 0 1) w) := by
      rcases le_total z w with hzw | hwz
      · rw [beSteinF_eq_of_ge hzw]
      · rw [beSteinF_eq_of_le hwz]
        have h1 : cdf (gaussianReal 0 1) w ≤ cdf (gaussianReal 0 1) z := hmono hwz
        have h2 : 1 - cdf (gaussianReal 0 1) z ≤ 1 - cdf (gaussianReal 0 1) w :=
          sub_le_sub_left h1 1
        have hpre : 0 ≤ √(2 * Real.pi) * Real.exp (w ^ 2 / 2) :=
          mul_nonneg (by positivity) (Real.exp_pos _).le
        exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hpre) h2 (by linarith [hΦ1 z])
          (mul_nonneg hpre (hΦ0 z))
    calc beSteinG z w = w * beSteinF z w := rfl
      _ ≤ cdf (gaussianReal 0 1) z *
            (w * (√(2 * Real.pi) * Real.exp (w ^ 2 / 2) * (1 - cdf (gaussianReal 0 1) w))) := by
          have := mul_le_mul_of_nonneg_left hf_le hw.le
          linarith
      _ ≤ cdf (gaussianReal 0 1) z * 1 :=
          mul_le_mul_of_nonneg_left (mul_exp_one_sub_cdf_le_one hw) (hΦ0 z)
      _ = cdf (gaussianReal 0 1) z := mul_one _

private lemma abs_beSteinG_sub_le_one (z a b : ℝ) : |beSteinG z a - beSteinG z b| ≤ 1 := by
  have ha := beSteinG_bounds z a
  have hb := beSteinG_bounds z b
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma abs_beSteinD_le_one (z w : ℝ) : |beSteinD z w| ≤ 1 := by
  have hg := beSteinG_bounds z w
  rw [beSteinD, beTest]
  rcases le_or_gt w z with hwz | hzw
  · rw [Set.indicator_of_mem hwz]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [Set.indicator_of_notMem (not_le_of_gt hzw)]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma beSteinD_measurable (z : ℝ) : Measurable (beSteinD z) :=
  ((measurable_id.mul (continuous_beSteinF z).measurable).add (beTest_measurable z)).sub_const _

private lemma continuousAt_beTest_of_ne {z w : ℝ} (hwz : w ≠ z) :
    ContinuousAt (beTest z) w := by
  rcases lt_or_gt_of_ne hwz with hlt | hgt
  · have hev : beTest z =ᶠ[𝓝 w] fun _ ↦ (1 : ℝ) := by
      filter_upwards [Iio_mem_nhds hlt] with x hx
      exact Set.indicator_of_mem hx.le _
    exact continuousAt_const.congr hev.symm
  · have hev : beTest z =ᶠ[𝓝 w] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hgt] with x hx
      exact Set.indicator_of_notMem (not_le_of_gt hx) _
    exact continuousAt_const.congr hev.symm

private lemma hasDerivAt_beSteinF {z w : ℝ} (hwz : w ≠ z) :
    HasDerivAt (beSteinF z) (beSteinD z w) w := by
  have h := TauCeti.Probability.hasDerivAt_steinSolution
    (beTest_integrable z) (continuousAt_beTest_of_ne hwz)
  rw [integral_beTest] at h
  exact h

private lemma hasDerivAt_beSteinG {z w : ℝ} (hwz : w ≠ z) :
    HasDerivAt (beSteinG z) (beSteinF z w + w * beSteinD z w) w := by
  have h : HasDerivAt (fun x : ℝ ↦ x * beSteinF z x) (1 * beSteinF z w + w * beSteinD z w) w :=
    (hasDerivAt_id' w).fun_mul (hasDerivAt_beSteinF hwz)
  rw [one_mul] at h
  exact h

private lemma beSteinF_sub (z w u : ℝ) :
    beSteinF z (w + u) - beSteinF z w = ∫ t in (0 : ℝ)..u, beSteinD z (w + t) := by
  have hint : IntervalIntegrable (beSteinD z) volume w (w + u) :=
    (intervalIntegrable_const (c := 1)).mono_fun'
      (beSteinD_measurable z).aestronglyMeasurable.restrict
      (ae_of_all _ fun s ↦ by simpa only [Real.norm_eq_abs] using abs_beSteinD_le_one z s)
  have hftc := integral_eq_sub_of_hasDerivAt_ne (continuous_beSteinF z) hint
    (fun _ hx ↦ hasDerivAt_beSteinF hx)
  rw [← hftc, intervalIntegral.integral_comp_add_left (beSteinD z) w, add_zero]

private lemma beSteinG_sub_le (z w u : ℝ) :
    |beSteinG z (w + u) - beSteinG z w| ≤ (5 / 2 + |w|) * |u| := by
  by_cases hu : 1 < |u|
  · have h1 : |beSteinG z (w + u) - beSteinG z w| ≤ 1 := abs_beSteinG_sub_le_one z _ _
    nlinarith [abs_nonneg w]
  have hu_le : |u| ≤ 1 := le_of_not_gt hu
  let g' : ℝ → ℝ := fun s ↦ beSteinF z s + s * beSteinD z s
  have hg'_meas : Measurable g' :=
    (continuous_beSteinF z).measurable.add (measurable_id.mul (beSteinD_measurable z))
  have hg'_bd : ∀ s ∈ Set.uIcc w (w + u), |g' s| ≤ 5 / 2 + |w| := by
    intro s hs'
    have hs_dist : |s - w| ≤ |u| := by
      rcases Set.mem_uIcc.mp hs' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg (by linarith)]
        linarith
      · rw [abs_of_nonpos (sub_nonpos.mpr h2), abs_of_nonpos (by linarith)]
        linarith
    have hs_abs : |s| ≤ |w| + 1 := by
      calc |s| = |(s - w) + w| := by ring_nf
        _ ≤ |s - w| + |w| := abs_add_le _ _
        _ ≤ 1 + |w| := add_le_add (hs_dist.trans hu_le) le_rfl
        _ = |w| + 1 := add_comm _ _
    have htri : |g' s| ≤ |beSteinF z s| + |s| * |beSteinD z s| :=
      (abs_add_le _ _).trans_eq (by rw [abs_mul])
    have hf_abs : |beSteinF z s| ≤ 3 / 2 := by
      rw [abs_of_nonneg (beSteinF_nonneg z s)]
      exact beSteinF_le z s
    have hd_abs : |s| * |beSteinD z s| ≤ (|w| + 1) * 1 :=
      mul_le_mul hs_abs (abs_beSteinD_le_one z s) (abs_nonneg _) (by positivity)
    linarith
  have hg'_int : IntervalIntegrable g' volume w (w + u) :=
    (intervalIntegrable_const (c := 5 / 2 + |w|)).mono_fun'
      hg'_meas.aestronglyMeasurable.restrict
      ((ae_restrict_mem measurableSet_uIoc).mono fun s hs ↦ by
        dsimp only
        rw [Real.norm_eq_abs]
        exact hg'_bd s (Set.uIoc_subset_uIcc hs))
  have hcontG : Continuous (beSteinG z) := continuous_id.mul (continuous_beSteinF z)
  have hftc := integral_eq_sub_of_hasDerivAt_ne hcontG hg'_int
    (fun _ hx ↦ hasDerivAt_beSteinG hx)
  rw [← hftc]
  have hbd : ∀ s ∈ Set.uIoc w (w + u), ‖g' s‖ ≤ 5 / 2 + |w| := fun s hs ↦ by
    rw [Real.norm_eq_abs]
    exact hg'_bd s (Set.uIoc_subset_uIcc hs)
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  simpa only [Real.norm_eq_abs, add_sub_cancel_left] using hnorm

private noncomputable def beConcFun (a b δ w : ℝ) : ℝ :=
  let c := (a + b) / 2
  let L := (b - a) / 2 + δ
  max (-L) (min L (w - c))

private lemma beConcFun_continuous (a b δ : ℝ) : Continuous (beConcFun a b δ) := by
  unfold beConcFun
  fun_prop

private lemma beConcFun_mono (a b δ : ℝ) : Monotone (beConcFun a b δ) := fun _ _ h ↦
  max_le_max_left _ (min_le_min_left _ (sub_le_sub_right h _))

private lemma abs_beConcFun_le {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ) (w : ℝ) :
    |beConcFun a b δ w| ≤ (b - a) / 2 + δ := by
  unfold beConcFun
  have hL : 0 ≤ (b - a) / 2 + δ := by linarith
  exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma beConcFun_mul_diff_nonneg (a b δ x y : ℝ) :
    0 ≤ y * (beConcFun a b δ (x + y) - beConcFun a b δ x) := by
  rcases le_total y 0 with hy | hy
  · have hle : beConcFun a b δ (x + y) ≤ beConcFun a b δ x :=
      beConcFun_mono a b δ (by linarith)
    exact mul_nonneg_of_nonpos_of_nonpos hy (sub_nonpos.mpr hle)
  · have hle : beConcFun a b δ x ≤ beConcFun a b δ (x + y) :=
      beConcFun_mono a b δ (by linarith)
    exact mul_nonneg hy (sub_nonneg.mpr hle)

private lemma beConcFun_mul_diff_ge {a b δ x : ℝ} (hx : x ∈ Set.Icc a b) (hδ : 0 < δ) (y : ℝ) :
    |y| * min |y| δ ≤ y * (beConcFun a b δ (x + y) - beConcFun a b δ x) := by
  unfold beConcFun
  dsimp only
  set c := (a + b) / 2 with hc_def
  set L := (b - a) / 2 + δ with hL_def
  have hba : a ≤ b := hx.1.trans hx.2
  have hLpos : -L ≤ L := by dsimp only [L]; linarith
  have hx_abs : |x - c| ≤ (b - a) / 2 := by
    dsimp only [c]
    rw [abs_le]
    constructor <;> linarith [hx.1, hx.2]
  have hx1 : -L ≤ x - c := by
    dsimp only [c, L]
    linarith [hx.1, hx.2]
  have hx2 : x - c ≤ L := by
    dsimp only [c, L]
    linarith [hx.1, hx.2]
  have hfx : max (-L) (min L (x - c)) = x - c := by
    rw [min_eq_right hx2, max_eq_right hx1]
  rw [hfx]
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy]
    have hdiff : min y δ ≤ max (-L) (min L (x + y - c)) - (x - c) := by
      rcases le_or_gt (x + y - c) L with hxy | hxy
      · have h2 : -L ≤ x + y - c := by linarith
        rw [min_eq_right hxy, max_eq_right h2]
        have : x + y - c - (x - c) = y := by ring
        rw [this]
        exact min_le_left y δ
      · rw [min_eq_left hxy.le, max_eq_right hLpos]
        have hδle : δ ≤ L - (x - c) := by
          dsimp only [c, L]
          linarith [hx.1, hx.2]
        exact (min_le_right y δ).trans hδle
    exact mul_le_mul_of_nonneg_left hdiff hy
  · rw [abs_of_nonpos hy]
    have hdiff : min (-y) δ ≤ (x - c) - max (-L) (min L (x + y - c)) := by
      rcases le_or_gt (-L) (x + y - c) with hxy | hxy
      · have h1 : x + y - c ≤ L := by linarith
        rw [min_eq_right h1, max_eq_right hxy]
        have : x - c - (x + y - c) = -y := by ring
        rw [this]
        exact min_le_left (-y) δ
      · have h1 : x + y - c ≤ L := hxy.le.trans hLpos
        rw [min_eq_right h1, max_eq_left hxy.le]
        have hδle : δ ≤ (x - c) - (-L) := by
          dsimp only [c, L]
          linarith [hx.1, hx.2]
        exact (min_le_right (-y) δ).trans hδle
    have := mul_le_mul_of_nonneg_left hdiff (neg_nonneg.mpr hy)
    linarith

private lemma sq_sub_mul_min_le_cube {δ u : ℝ} (hδ : 0 < δ) (hu : 0 ≤ u) :
    u ^ 2 - u * min u δ ≤ u ^ 3 / (4 * δ) := by
  rcases le_total u δ with hud | hdu
  · rw [min_eq_left hud, ← sq, sub_self]
    positivity
  · rw [min_eq_right hdu, le_div_iff₀ (by linarith)]
    nlinarith [mul_nonneg hu (sq_nonneg (u - 2 * δ))]

private lemma be_cube_lower_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n) {Y : Ω → ℝ}
    (hY3 : MemLp Y 3 μ) (hY_sq : ∫ ω, Y ω ^ 2 ∂μ = (n : ℝ)⁻¹) :
    (√(n : ℝ))⁻¹ ≤ (n : ℝ) * ∫ ω, |Y ω| ^ 3 ∂μ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let s : ℝ := (√(n : ℝ))⁻¹
  have hs_pos : 0 < s := inv_pos.mpr (Real.sqrt_pos.mpr hn_pos)
  have hs_sq : s ^ 2 = (n : ℝ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt hn_pos.le]
  have hpw : ∀ ω, 3 * s * Y ω ^ 2 - s ^ 3 ≤ 2 * |Y ω| ^ 3 := by
    intro ω
    have hdiff : 0 ≤ (|Y ω| - s) ^ 2 * (2 * |Y ω| + s) :=
      mul_nonneg (sq_nonneg _) (by positivity)
    rw [← sq_abs (Y ω)]
    nlinarith
  have hY2 : Integrable (fun ω ↦ Y ω ^ 2) μ :=
    (hY3.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 3)).integrable_sq
  have hY3_int : Integrable (fun ω ↦ |Y ω| ^ 3) μ := by
    simpa only [Real.norm_eq_abs] using hY3.integrable_norm_pow (by norm_num : (3 : ℕ) ≠ 0)
  have hlhs_int : Integrable (fun ω ↦ 3 * s * Y ω ^ 2 - s ^ 3) μ :=
    (hY2.const_mul (3 * s)).sub (integrable_const (s ^ 3))
  have hint := integral_mono hlhs_int (hY3_int.const_mul 2) hpw
  rw [integral_sub (hY2.const_mul (3 * s)) (integrable_const (s ^ 3)),
    integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul,
    hY_sq, ← hs_sq] at hint
  have hs3 : s ^ 3 ≤ ∫ ω, |Y ω| ^ 3 ∂μ := by linarith
  have hmul : (n : ℝ) * s ^ 3 ≤ (n : ℝ) * ∫ ω, |Y ω| ^ 3 ∂μ :=
    mul_le_mul_of_nonneg_left hs3 hn_pos.le
  have hns3 : (n : ℝ) * s ^ 3 = s := by
    calc (n : ℝ) * s ^ 3 = ((n : ℝ) * s ^ 2) * s := by ring
      _ = ((n : ℝ) * (n : ℝ)⁻¹) * s := by rw [hs_sq]
      _ = s := by rw [mul_inv_cancel₀ hn_pos.ne', one_mul]
  rw [hns3] at hmul
  exact hmul

private lemma be_sum_sq_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (_hn : 0 < n) {ξ : Fin n → Ω → ℝ}
    (hξ_indep : iIndepFun ξ μ) (hξ_mem2 : ∀ i, MemLp (ξ i) 2 μ)
    (hξ_mean : ∀ i, μ[ξ i] = 0) (hξ_sq : ∀ i, ∫ ω, (ξ i ω) ^ 2 ∂μ = (n : ℝ)⁻¹)
    (s : Finset (Fin n)) :
    ∫ ω, (∑ j ∈ s, ξ j ω) ^ 2 ∂μ = (s.card : ℝ) * (n : ℝ)⁻¹ := by
  have hint_jk : ∀ j k, Integrable (fun ω ↦ ξ j ω * ξ k ω) μ :=
    fun j k ↦ (hξ_mem2 j).integrable_mul (hξ_mem2 k)
  have heq : (fun ω ↦ (∑ j ∈ s, ξ j ω) ^ 2) = fun ω ↦ ∑ j ∈ s, ∑ k ∈ s, ξ j ω * ξ k ω := by
    ext ω
    rw [sq, Finset.sum_mul_sum]
  rw [heq, be_integral_sum fun j _ ↦ be_integrable_sum fun k _ ↦ hint_jk j k]
  simp_rw [be_integral_sum fun k _ ↦ hint_jk _ k]
  have hcross : ∀ j ∈ s, ∑ k ∈ s, ∫ ω, ξ j ω * ξ k ω ∂μ = (n : ℝ)⁻¹ := by
    intro j hj
    rw [← Finset.add_sum_erase s _ hj,
      show ∫ ω, ξ j ω * ξ j ω ∂μ = ∫ ω, (ξ j ω) ^ 2 ∂μ by simp_rw [sq], hξ_sq j]
    have hzero : ∑ k ∈ s.erase j, ∫ ω, ξ j ω * ξ k ω ∂μ = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hne : j ≠ k := (Finset.mem_erase.mp hk).1.symm
      have hind : IndepFun (ξ j) (ξ k) μ := hξ_indep.indepFun hne
      rw [hind.integral_fun_mul_eq_mul_integral
        (hξ_mem2 j).aestronglyMeasurable (hξ_mem2 k).aestronglyMeasurable,
        hξ_mean j, zero_mul]
    rw [hzero, add_zero]
  rw [Finset.sum_congr rfl hcross, Finset.sum_const, nsmul_eq_mul]

private lemma be_map_leave_one_out_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n) {ξ : Fin n → Ω → ℝ}
    (hξ_indep : iIndepFun ξ μ) (hξ_aem : ∀ i, AEMeasurable (ξ i) μ)
    (hξ_ident : ∀ i, IdentDistrib (ξ i) (ξ ⟨0, hn⟩) μ μ) (i : Fin n) :
    μ.map (fun ω ↦ ∑ j ∈ Finset.univ.erase i, ξ j ω) =
      μ.map (fun ω ↦ ∑ j ∈ Finset.univ.erase ⟨0, hn⟩, ξ j ω) := by
  let i₀ : Fin n := ⟨0, hn⟩
  let e : Fin n ≃ Fin n := Equiv.swap i i₀
  let S : (Fin n → ℝ) → ℝ := fun v ↦ ∑ j ∈ Finset.univ.erase i₀, v j
  have hS : Measurable S := Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j
  have hpi1 : μ.map (fun ω j ↦ ξ j ω) = Measure.pi fun j ↦ μ.map (ξ j) :=
    hξ_indep.map_fun_eq_pi_map hξ_aem
  have hpi2 : μ.map (fun ω j ↦ ξ (e j) ω) = Measure.pi fun j ↦ μ.map (ξ (e j)) :=
    (hξ_indep.precomp e.injective).map_fun_eq_pi_map (fun j ↦ hξ_aem (e j))
  have hpi_eq : μ.map (fun ω j ↦ ξ (e j) ω) = μ.map (fun ω j ↦ ξ j ω) := by
    rw [hpi1, hpi2]
    congr 1
    funext j
    rw [(hξ_ident (e j)).map_eq, (hξ_ident j).map_eq]
  have hmap_left :
      μ.map (fun ω ↦ ∑ j ∈ Finset.univ.erase i, ξ j ω) = (μ.map (fun ω j ↦ ξ (e j) ω)).map S := by
    have hcomp : S ∘ (fun ω j ↦ ξ (e j) ω) = fun ω ↦ ∑ j ∈ Finset.univ.erase i, ξ j ω := by
      ext ω
      simp only [Function.comp_def, S]
      have hset : (Finset.univ.erase i₀).map e.toEmbedding = Finset.univ.erase i := by
        ext j
        simp [e]
      rw [← hset, Finset.sum_map]
      rfl
    rw [← hcomp]
    exact (AEMeasurable.map_map_of_aemeasurable hS.aemeasurable
      (AEMeasurable.of_eval fun j ↦ hξ_aem (e j))).symm
  have hmap_right :
      μ.map (fun ω ↦ ∑ j ∈ Finset.univ.erase i₀, ξ j ω) = (μ.map (fun ω j ↦ ξ j ω)).map S :=
    (AEMeasurable.map_map_of_aemeasurable hS.aemeasurable
      (AEMeasurable.of_eval hξ_aem)).symm
  rw [hmap_left, hmap_right, hpi_eq]

private lemma be_concentration {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n) {ξ : Fin n → Ω → ℝ}
    (hξ_indep : iIndepFun ξ μ) (hξ_ident : ∀ i, IdentDistrib (ξ i) (ξ ⟨0, hn⟩) μ μ)
    (hξ_mem3 : MemLp (ξ ⟨0, hn⟩) 3 μ) (hξ_mean : μ[ξ ⟨0, hn⟩] = 0)
    (hξ_sq : ∫ ω, (ξ ⟨0, hn⟩ ω) ^ 2 ∂μ = (n : ℝ)⁻¹)
    {a b : ℝ} (hab : a ≤ b) :
    μ.real {ω | a ≤ ∑ j ∈ Finset.univ.erase ⟨0, hn⟩, ξ j ω ∧
        ∑ j ∈ Finset.univ.erase ⟨0, hn⟩, ξ j ω ≤ b} ≤
      (b - a) + (n : ℝ) * ∫ ω, |ξ ⟨0, hn⟩ ω| ^ 3 ∂μ := by
  let i₀ : Fin n := ⟨0, hn⟩
  let W : Ω → ℝ := fun ω ↦ ∑ i, ξ i ω
  let Wi : Fin n → Ω → ℝ := fun i ω ↦ ∑ j ∈ Finset.univ.erase i, ξ j ω
  let γ : ℝ := (n : ℝ) * ∫ ω, |ξ i₀ ω| ^ 3 ∂μ
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hξ_mem2 : ∀ i, MemLp (ξ i) 2 μ := fun i ↦
    (hξ_ident i).memLp_iff.mpr (hξ_mem3.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 3))
  have hξ_aem : ∀ i, AEMeasurable (ξ i) μ := fun i ↦ (hξ_mem2 i).aemeasurable
  have hξ_mean_all : ∀ i, μ[ξ i] = 0 := fun i ↦ by rw [(hξ_ident i).integral_eq, hξ_mean]
  have hξ_sq_all : ∀ i, ∫ ω, (ξ i ω) ^ 2 ∂μ = (n : ℝ)⁻¹ := fun i ↦ by
    simpa only [Function.comp_def, id_eq] using
      ((hξ_ident i).comp (measurable_id.pow_const 2)).integral_eq.trans hξ_sq
  have hγ_pos : 0 < γ :=
    (inv_pos.mpr (Real.sqrt_pos.mpr hn_pos)).trans_le (be_cube_lower_bound hn hξ_mem3 hξ_sq)
  let δ : ℝ := γ / 2
  have hδ_pos : 0 < δ := half_pos hγ_pos
  let f : ℝ → ℝ := beConcFun a b δ
  let L : ℝ := (b - a) / 2 + δ
  have hL_nn : 0 ≤ L := by dsimp only [L]; linarith
  have hf_cont : Continuous f := beConcFun_continuous a b δ
  have hf_bd : ∀ w, |f w| ≤ L := abs_beConcFun_le hab hδ_pos
  have hW_mem2 : MemLp W 2 μ := be_memLp_sum fun i _ ↦ hξ_mem2 i
  have hW_int : Integrable W μ := hW_mem2.integrable one_le_two
  have hW_abs_int : Integrable (fun ω ↦ |W ω|) μ := hW_int.abs
  have hW_sq : ∫ ω, (W ω) ^ 2 ∂μ = 1 := by
    have h := be_sum_sq_eq hn hξ_indep hξ_mem2 hξ_mean_all hξ_sq_all Finset.univ
    simpa [W, Fintype.card_fin, mul_inv_cancel₀ hn_pos.ne'] using h
  have hW_abs_le : ∫ ω, |W ω| ∂μ ≤ 1 := by
    have hcs := AllOfStatistics.Ch04.cauchy_schwarz_rv hW_mem2 (memLp_const (1 : ℝ))
    simp only [mul_one, integral_const, probReal_univ, one_smul, one_pow] at hcs
    rw [Real.sqrt_one, mul_one, hW_sq, Real.sqrt_one] at hcs
    exact hcs
  have hupper : ∫ ω, W ω * f (W ω) ∂μ ≤ (b - a) / 2 + γ / 2 := by
    have hWf_int : Integrable (fun ω ↦ W ω * f (W ω)) μ := by
      have hae : AEStronglyMeasurable (fun ω ↦ f (W ω)) μ :=
        (hf_cont.measurable.comp_aemeasurable hW_mem2.aemeasurable).aestronglyMeasurable
      have h := hW_int.bdd_mul hae
        (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hf_bd (W ω))
      exact h.congr (ae_of_all _ fun ω ↦ mul_comm _ _)
    calc ∫ ω, W ω * f (W ω) ∂μ
        ≤ ∫ ω, L * |W ω| ∂μ := by
          refine integral_mono hWf_int (hW_abs_int.const_mul L) fun ω ↦ ?_
          calc W ω * f (W ω) ≤ |W ω * f (W ω)| := le_abs_self _
            _ = |W ω| * |f (W ω)| := abs_mul _ _
            _ ≤ |W ω| * L := mul_le_mul_of_nonneg_left (hf_bd (W ω)) (abs_nonneg _)
            _ = L * |W ω| := mul_comm _ _
      _ = L * ∫ ω, |W ω| ∂μ := integral_const_mul _ _
      _ ≤ L * 1 := mul_le_mul_of_nonneg_left hW_abs_le hL_nn
      _ = (b - a) / 2 + γ / 2 := mul_one _
  have hWi_aem : ∀ i, AEMeasurable (Wi i) μ := fun i ↦
    (be_memLp_sum fun j _ ↦ hξ_mem2 j).aemeasurable
  have h_indep : ∀ i, IndepFun (ξ i) (Wi i) μ := fun i ↦ by
    have h := (hξ_indep.indepFun_finsetSum_of_notMem₀ hξ_aem
      (Finset.notMem_erase i Finset.univ)).symm
    have hWi_eq : (∑ j ∈ Finset.univ.erase i, ξ j) = Wi i := by
      ext ω
      simp [Wi]
    rwa [hWi_eq] at h
  have h_map_Wi : ∀ i, μ.map (Wi i) = μ.map (Wi i₀) :=
    be_map_leave_one_out_eq hn hξ_indep hξ_aem hξ_ident
  have h_term : ∀ i : Fin n,
      (μ.real {ω | Wi i₀ ω ∈ Set.Icc a b}) * (2 * (n : ℝ))⁻¹ ≤ ∫ ω, ξ i ω * f (W ω) ∂μ := by
    intro i
    have hW_split : ∀ ω, W ω = Wi i ω + ξ i ω := fun ω ↦ by
      simp only [W, Wi]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      ring
    have hfW_int : Integrable (fun ω ↦ ξ i ω * f (W ω)) μ := by
      have hae : AEStronglyMeasurable (fun ω ↦ f (W ω)) μ :=
        (hf_cont.measurable.comp_aemeasurable hW_mem2.aemeasurable).aestronglyMeasurable
      have h := ((hξ_mem2 i).integrable one_le_two).bdd_mul hae
        (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hf_bd (W ω))
      exact h.congr (ae_of_all _ fun ω ↦ mul_comm _ _)
    have hfWi_int : Integrable (fun ω ↦ ξ i ω * f (Wi i ω)) μ := by
      have hae : AEStronglyMeasurable (fun ω ↦ f (Wi i ω)) μ :=
        (hf_cont.measurable.comp_aemeasurable (hWi_aem i)).aestronglyMeasurable
      have h := ((hξ_mem2 i).integrable one_le_two).bdd_mul hae
        (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hf_bd (Wi i ω))
      exact h.congr (ae_of_all _ fun ω ↦ mul_comm _ _)
    have hzero : ∫ ω, ξ i ω * f (Wi i ω) ∂μ = 0 := by
      have hind : IndepFun (ξ i) (fun ω ↦ f (Wi i ω)) μ :=
        (h_indep i).comp measurable_id hf_cont.measurable
      have hmul := IndepFun.integral_fun_mul_eq_mul_integral hind
        (hξ_mem2 i).aestronglyMeasurable
        (hf_cont.measurable.comp_aemeasurable (hWi_aem i)).aestronglyMeasurable
      rw [hmul, hξ_mean_all i, zero_mul]
    have heq_sub : ∫ ω, ξ i ω * f (W ω) ∂μ =
        ∫ ω, ξ i ω * (f (Wi i ω + ξ i ω) - f (Wi i ω)) ∂μ := by
      calc ∫ ω, ξ i ω * f (W ω) ∂μ
          = (∫ ω, ξ i ω * f (W ω) ∂μ) - ∫ ω, ξ i ω * f (Wi i ω) ∂μ := by rw [hzero, sub_zero]
        _ = ∫ ω, (ξ i ω * f (W ω) - ξ i ω * f (Wi i ω)) ∂μ :=
            (integral_sub hfW_int hfWi_int).symm
        _ = ∫ ω, ξ i ω * (f (Wi i ω + ξ i ω) - f (Wi i ω)) ∂μ := by
            refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
            dsimp only
            rw [hW_split ω]
            ring
    let Φ₁ : ℝ × ℝ → ℝ := fun p ↦ p.2 * (f (p.1 + p.2) - f p.1)
    let Φ₂ : ℝ × ℝ → ℝ := fun p ↦
      (Set.Icc a b).indicator (fun _ ↦ (1 : ℝ)) p.1 * (|p.2| * min |p.2| δ)
    have hΦ₁_meas : Measurable Φ₁ :=
      measurable_snd.mul ((hf_cont.measurable.comp measurable_add).sub
        (hf_cont.measurable.comp measurable_fst))
    have hΦ₂_meas : Measurable Φ₂ :=
      ((measurable_const.indicator measurableSet_Icc).comp measurable_fst).mul
        ((continuous_abs.measurable.comp measurable_snd).mul
          ((continuous_abs.measurable.comp measurable_snd).min measurable_const))
    have hprod_map : μ.map (fun ω ↦ (Wi i ω, ξ i ω)) = (μ.map (Wi i₀)).prod (μ.map (ξ i₀)) := by
      have h_pair := (indepFun_iff_map_prod_eq_prod_map_map (hWi_aem i) (hξ_aem i)).mp
        (h_indep i).symm
      rw [h_map_Wi i, (hξ_ident i).map_eq] at h_pair
      exact h_pair
    have hpair_aem : AEMeasurable (fun ω ↦ (Wi i ω, ξ i ω)) μ :=
      (hWi_aem i).prodMk (hξ_aem i)
    have hΦ₁_int : Integrable Φ₁ ((μ.map (Wi i₀)).prod (μ.map (ξ i₀))) := by
      rw [← hprod_map]
      refine (integrable_map_measure hΦ₁_meas.aestronglyMeasurable hpair_aem).mpr ?_
      have heq_pw : (Φ₁ ∘ fun ω ↦ (Wi i ω, ξ i ω)) =
          fun ω ↦ ξ i ω * (f (W ω) - f (Wi i ω)) := by
        ext ω
        simp only [Function.comp_apply, Φ₁, hW_split ω]
      rw [heq_pw]
      simp_rw [mul_sub]
      exact hfW_int.sub hfWi_int
    have hξ0_min_int : Integrable (fun u : ℝ ↦ |u| * min |u| δ) (μ.map (ξ i₀)) := by
      refine (integrable_map_measure ?_ (hξ_aem i₀)).mpr ?_
      · exact (continuous_abs.measurable.mul
          (continuous_abs.measurable.min measurable_const)).aestronglyMeasurable
      have hξ0_abs : Integrable (fun ω ↦ |ξ i₀ ω|) μ :=
        ((hξ_mem2 i₀).integrable one_le_two).abs
      refine (hξ0_abs.const_mul δ).mono'
        ((continuous_abs.measurable.comp_aemeasurable (hξ_aem i₀)).mul
          ((continuous_abs.measurable.comp_aemeasurable (hξ_aem i₀)).min
            aemeasurable_const)).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
      simp only [Function.comp_apply]
      rw [Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (abs_nonneg _) (le_min (abs_nonneg _) hδ_pos.le)), mul_comm δ]
      exact mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg _)
    have hΦ₂_int : Integrable Φ₂ ((μ.map (Wi i₀)).prod (μ.map (ξ i₀))) := by
      have h1 : Integrable (fun w : ℝ ↦ (Set.Icc a b).indicator (fun _ ↦ (1 : ℝ)) w)
          (μ.map (Wi i₀)) := (integrable_const (1 : ℝ)).indicator measurableSet_Icc
      exact h1.mul_prod hξ0_min_int
    have hΦ_mono : ∫ p, Φ₂ p ∂((μ.map (Wi i₀)).prod (μ.map (ξ i₀))) ≤
        ∫ p, Φ₁ p ∂((μ.map (Wi i₀)).prod (μ.map (ξ i₀))) := by
      refine integral_mono hΦ₂_int hΦ₁_int fun p ↦ ?_
      dsimp only [Φ₁, Φ₂]
      by_cases hp : p.1 ∈ Set.Icc a b
      · rw [Set.indicator_of_mem hp, one_mul]
        exact beConcFun_mul_diff_ge hp hδ_pos p.2
      · rw [Set.indicator_of_notMem hp, zero_mul]
        exact beConcFun_mul_diff_nonneg a b δ p.1 p.2
    have hmin_ge : (2 * (n : ℝ))⁻¹ ≤ ∫ u : ℝ, |u| * min |u| δ ∂(μ.map (ξ i₀)) := by
      have hmap_min : ∫ u : ℝ, |u| * min |u| δ ∂(μ.map (ξ i₀)) =
          ∫ ω, |ξ i₀ ω| * min |ξ i₀ ω| δ ∂μ := by
        refine integral_map (hξ_aem i₀) ?_
        exact (continuous_abs.measurable.mul
          (continuous_abs.measurable.min measurable_const)).aestronglyMeasurable
      rw [hmap_min]
      have hξ0_3_int : Integrable (fun ω ↦ |ξ i₀ ω| ^ 3) μ := by
        simpa only [Real.norm_eq_abs] using hξ_mem3.integrable_norm_pow (by norm_num : (3 : ℕ) ≠ 0)
      have hξ0_2_int : Integrable (fun ω ↦ (ξ i₀ ω) ^ 2) μ := (hξ_mem2 i₀).integrable_sq
      have hmin_int : Integrable (fun ω ↦ |ξ i₀ ω| * min |ξ i₀ ω| δ) μ :=
        (integrable_map_measure (continuous_abs.measurable.mul
          (continuous_abs.measurable.min measurable_const)).aestronglyMeasurable (hξ_aem i₀)).mp
          hξ0_min_int
      have h_sub_le : ∫ ω, ((ξ i₀ ω) ^ 2 - |ξ i₀ ω| * min |ξ i₀ ω| δ) ∂μ ≤
          ∫ ω, |ξ i₀ ω| ^ 3 / (4 * δ) ∂μ := by
        refine integral_mono (hξ0_2_int.sub hmin_int) (hξ0_3_int.div_const _) fun ω ↦ ?_
        rw [← sq_abs (ξ i₀ ω)]
        exact sq_sub_mul_min_le_cube hδ_pos (abs_nonneg _)
      rw [integral_sub hξ0_2_int hmin_int, integral_div, hξ_sq_all i₀] at h_sub_le
      have hcube_div : (∫ ω, |ξ i₀ ω| ^ 3 ∂μ) / (4 * δ) = (2 * (n : ℝ))⁻¹ := by
        have hγ_def : ∫ ω, |ξ i₀ ω| ^ 3 ∂μ = γ / (n : ℝ) := by
          dsimp only [γ]
          field_simp [hn_pos.ne']
        rw [hγ_def]
        dsimp only [δ]
        field_simp [hγ_pos.ne', hn_pos.ne']
        ring
      have hn_half : (n : ℝ)⁻¹ - (2 * (n : ℝ))⁻¹ = (2 * (n : ℝ))⁻¹ := by
        field_simp [hn_pos.ne']
        ring
      linarith
    have hΦ₁_eq : ∫ p, Φ₁ p ∂((μ.map (Wi i₀)).prod (μ.map (ξ i₀))) =
        ∫ ω, ξ i ω * (f (Wi i ω + ξ i ω) - f (Wi i ω)) ∂μ := by
      rw [← hprod_map]
      exact integral_map hpair_aem hΦ₁_meas.aestronglyMeasurable
    have hΦ₂_eq : ∫ p, Φ₂ p ∂((μ.map (Wi i₀)).prod (μ.map (ξ i₀))) =
        (μ.real {ω | Wi i₀ ω ∈ Set.Icc a b}) * ∫ u : ℝ, |u| * min |u| δ ∂(μ.map (ξ i₀)) := by
      have hmul := integral_prod_mul (μ := μ.map (Wi i₀)) (ν := μ.map (ξ i₀))
        (fun w : ℝ ↦ (Set.Icc a b).indicator (fun _ ↦ (1 : ℝ)) w)
        (fun u : ℝ ↦ |u| * min |u| δ)
      change ∫ p, Φ₂ p ∂((μ.map (Wi i₀)).prod (μ.map (ξ i₀))) = _
      rw [hmul]
      congr 1
      rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one]
      have hmap_eq : (μ.map (Wi i₀)).real (Set.Icc a b) = μ.real {ω | Wi i₀ ω ∈ Set.Icc a b} := by
        simp only [measureReal_def]
        rw [Measure.map_apply_of_aemeasurable (hWi_aem i₀) measurableSet_Icc]
        rfl
      exact hmap_eq
    have _ : IsProbabilityMeasure (μ.map (Wi i₀)) :=
      (Measure.isProbabilityMeasure_map_iff (hWi_aem i₀)).mpr inferInstance
    have h_pos_meas : 0 ≤ μ.real {ω | Wi i₀ ω ∈ Set.Icc a b} := measureReal_nonneg
    calc (μ.real {ω | Wi i₀ ω ∈ Set.Icc a b}) * (2 * (n : ℝ))⁻¹
        ≤ (μ.real {ω | Wi i₀ ω ∈ Set.Icc a b}) * ∫ u : ℝ, |u| * min |u| δ ∂(μ.map (ξ i₀)) :=
          mul_le_mul_of_nonneg_left hmin_ge h_pos_meas
      _ = ∫ p, Φ₂ p ∂((μ.map (Wi i₀)).prod (μ.map (ξ i₀))) := hΦ₂_eq.symm
      _ ≤ ∫ p, Φ₁ p ∂((μ.map (Wi i₀)).prod (μ.map (ξ i₀))) := hΦ_mono
      _ = ∫ ω, ξ i ω * f (W ω) ∂μ := hΦ₁_eq.trans heq_sub.symm
  have hfW_int_all : ∀ i, Integrable (fun ω ↦ ξ i ω * f (W ω)) μ := fun i ↦ by
    have h := ((hξ_mem2 i).integrable one_le_two).bdd_mul
      (hf_cont.measurable.comp_aemeasurable hW_mem2.aemeasurable).aestronglyMeasurable
      (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hf_bd (W ω))
    exact h.congr (ae_of_all _ fun ω ↦ mul_comm _ _)
  have hsum_eq : ∑ i : Fin n, ∫ ω, ξ i ω * f (W ω) ∂μ = ∫ ω, W ω * f (W ω) ∂μ := by
    rw [← be_integral_sum fun i _ ↦ hfW_int_all i]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    simp only [W, Finset.sum_mul]
  have hlower : (1 / 2 : ℝ) * μ.real {ω | Wi i₀ ω ∈ Set.Icc a b} ≤ ∫ ω, W ω * f (W ω) ∂μ := by
    calc (1 / 2 : ℝ) * μ.real {ω | Wi i₀ ω ∈ Set.Icc a b}
        = (n : ℝ) * ((μ.real {ω | Wi i₀ ω ∈ Set.Icc a b}) * (2 * (n : ℝ))⁻¹) := by
          field_simp [hn_pos.ne']
      _ = ∑ _i : Fin n, (μ.real {ω | Wi i₀ ω ∈ Set.Icc a b}) * (2 * (n : ℝ))⁻¹ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ i : Fin n, ∫ ω, ξ i ω * f (W ω) ∂μ := Finset.sum_le_sum fun i _ ↦ h_term i
      _ = ∫ ω, W ω * f (W ω) ∂μ := hsum_eq
  have hset_eq : {ω | a ≤ Wi i₀ ω ∧ Wi i₀ ω ≤ b} = {ω | Wi i₀ ω ∈ Set.Icc a b} := rfl
  change μ.real {ω | Wi i₀ ω ∈ Set.Icc a b} ≤ (b - a) + γ
  linarith

private noncomputable def bePsi (z : ℝ) (ν : Measure ℝ) (t : ℝ) : ℝ :=
  ∫ w, beSteinD z (w + t) ∂ν

private lemma bePsi_stronglyMeasurable (z : ℝ) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    StronglyMeasurable (bePsi z ν) := by
  have hsm : StronglyMeasurable (fun p : ℝ × ℝ ↦ beSteinD z (p.1 + p.2)) :=
    ((beSteinD_measurable z).comp measurable_add).stronglyMeasurable
  exact hsm.integral_prod_left'

private lemma abs_bePsi_le_one (z : ℝ) (ν : Measure ℝ) [IsProbabilityMeasure ν] (t : ℝ) :
    |bePsi z ν t| ≤ 1 := by
  rw [bePsi, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := 1) ?_).trans_eq ?_
  · filter_upwards with w
    simpa only [Real.norm_eq_abs] using abs_beSteinD_le_one z (w + t)
  · simp [probReal_univ]

private lemma bePsi_intervalIntegrable (z : ℝ) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (a b : ℝ) : IntervalIntegrable (bePsi z ν) volume a b :=
  (intervalIntegrable_const (c := 1)).mono_fun'
    (bePsi_stronglyMeasurable z ν).aestronglyMeasurable.restrict
    (ae_of_all _ fun t ↦ by simpa only [Real.norm_eq_abs] using abs_bePsi_le_one z ν t)

private lemma bePsi_swap {z : ℝ} (ν : Measure ℝ) [IsProbabilityMeasure ν] (u : ℝ) :
    ∫ w, (∫ t in (0 : ℝ)..u, beSteinD z (w + t)) ∂ν = ∫ t in (0 : ℝ)..u, bePsi z ν t := by
  let ρ : Measure ℝ := volume.restrict (Set.Ioc (min 0 u) (max 0 u))
  have _ : IsFiniteMeasure ρ := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  have hF_int : Integrable (Function.uncurry fun w t ↦ beSteinD z (w + t)) (ν.prod ρ) := by
    refine Integrable.of_bound
      ((beSteinD_measurable z).comp measurable_add).aestronglyMeasurable 1
      (ae_of_all _ fun p ↦ by
        rw [Real.norm_eq_abs]
        exact abs_beSteinD_le_one z (p.1 + p.2))
  have hswap := MeasureTheory.integral_integral_swap hF_int
  rcases le_total 0 u with hu | hu
  · have hmin : min 0 u = 0 := min_eq_left hu
    have hmax : max 0 u = u := max_eq_right hu
    simp only [intervalIntegral.integral_of_le hu]
    simpa only [ρ, hmin, hmax, bePsi] using hswap
  · have hmin : min 0 u = u := min_eq_right hu
    have hmax : max 0 u = 0 := max_eq_left hu
    simp_rw [intervalIntegral.integral_of_ge hu]
    rw [integral_neg]
    congr 1
    simpa only [ρ, hmin, hmax, bePsi] using hswap

private lemma intervalIntegral_id_zero (u : ℝ) : ∫ t in (0 : ℝ)..u, t = u ^ 2 / 2 := by
  simp

private lemma berry_esseen_standardized {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n) {ξ : Fin n → Ω → ℝ}
    (hξ_indep : iIndepFun ξ μ) (hξ_ident : ∀ i, IdentDistrib (ξ i) (ξ ⟨0, hn⟩) μ μ)
    (hξ_mem3 : MemLp (ξ ⟨0, hn⟩) 3 μ) (hξ_mean : μ[ξ ⟨0, hn⟩] = 0)
    (hξ_sq : ∫ ω, (ξ ⟨0, hn⟩ ω) ^ 2 ∂μ = (n : ℝ)⁻¹) (z : ℝ) :
    |μ.real {ω | ∑ i, ξ i ω ≤ z} - cdf (gaussianReal 0 1) z| ≤
      (31 / 4 : ℝ) * ((n : ℝ) * ∫ ω, |ξ ⟨0, hn⟩ ω| ^ 3 ∂μ) := by
  let i₀ : Fin n := ⟨0, hn⟩
  let W : Ω → ℝ := fun ω ↦ ∑ i, ξ i ω
  let Wi : Fin n → Ω → ℝ := fun i ω ↦ ∑ j ∈ Finset.univ.erase i, ξ j ω
  let γ : ℝ := (n : ℝ) * ∫ ω, |ξ i₀ ω| ^ 3 ∂μ
  let ν₀ : Measure ℝ := μ.map (Wi i₀)
  let ψ : ℝ → ℝ := bePsi z ν₀
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hξ_mem2 : ∀ i, MemLp (ξ i) 2 μ := fun i ↦
    (hξ_ident i).memLp_iff.mpr (hξ_mem3.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 3))
  have hξ_aem : ∀ i, AEMeasurable (ξ i) μ := fun i ↦ (hξ_mem2 i).aemeasurable
  have hξ_mean_all : ∀ i, μ[ξ i] = 0 := fun i ↦ by rw [(hξ_ident i).integral_eq, hξ_mean]
  have hξ_sq_all : ∀ i, ∫ ω, (ξ i ω) ^ 2 ∂μ = (n : ℝ)⁻¹ := fun i ↦ by
    simpa only [Function.comp_def, id_eq] using
      ((hξ_ident i).comp (measurable_id.pow_const 2)).integral_eq.trans hξ_sq
  have hγ_pos : 0 < γ :=
    (inv_pos.mpr (Real.sqrt_pos.mpr hn_pos)).trans_le (be_cube_lower_bound hn hξ_mem3 hξ_sq)
  have hξ0_abs_le : ∫ ω, |ξ i₀ ω| ∂μ ≤ γ := by
    have hcs := AllOfStatistics.Ch04.cauchy_schwarz_rv (hξ_mem2 i₀) (memLp_const (1 : ℝ))
    simp only [mul_one, integral_const, probReal_univ, one_smul, one_pow] at hcs
    rw [Real.sqrt_one, mul_one, hξ_sq_all i₀, Real.sqrt_inv] at hcs
    exact hcs.trans (be_cube_lower_bound hn hξ_mem3 hξ_sq)
  have hW_mem2 : MemLp W 2 μ := be_memLp_sum fun i _ ↦ hξ_mem2 i
  have hW_aem : AEMeasurable W μ := hW_mem2.aemeasurable
  have hWi_aem : ∀ i, AEMeasurable (Wi i) μ := fun i ↦
    (be_memLp_sum fun j _ ↦ hξ_mem2 j).aemeasurable
  have _ : IsProbabilityMeasure ν₀ :=
    (Measure.isProbabilityMeasure_map_iff (hWi_aem i₀)).mpr inferInstance
  have hW0_abs_le : ∫ w : ℝ, |w| ∂ν₀ ≤ 1 := by
    have hmem_W0 : MemLp (Wi i₀) 2 μ := be_memLp_sum fun j _ ↦ hξ_mem2 j
    have hcs := AllOfStatistics.Ch04.cauchy_schwarz_rv hmem_W0 (memLp_const (1 : ℝ))
    have hsq0 : ∫ ω, (Wi i₀ ω) ^ 2 ∂μ ≤ 1 := by
      rw [be_sum_sq_eq hn hξ_indep hξ_mem2 hξ_mean_all hξ_sq_all (Finset.univ.erase i₀),
        Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
      have hcard : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
      calc ((n - 1 : ℕ) : ℝ) * (n : ℝ)⁻¹ ≤ (n : ℝ) * (n : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = 1 := mul_inv_cancel₀ hn_pos.ne'
    simp only [mul_one, integral_const, probReal_univ, one_smul, one_pow] at hcs
    rw [Real.sqrt_one, mul_one] at hcs
    have hW0_1 : ∫ ω, |Wi i₀ ω| ∂μ ≤ 1 := hcs.trans (Real.sqrt_le_one.mpr hsq0)
    rw [integral_map (hWi_aem i₀) continuous_abs.measurable.aestronglyMeasurable]
    exact hW0_1
  have hψ_diff : ∀ y t : ℝ, |ψ y - ψ t| ≤ (9 / 2 : ℝ) * (|y| + |t|) + γ := by
    intro y t
    have hDy : Integrable (fun w ↦ beSteinD z (w + y)) ν₀ :=
      Integrable.of_bound
        ((beSteinD_measurable z).comp (measurable_id.add_const y)).aestronglyMeasurable
        1 (ae_of_all _ fun w ↦ by simpa only [Real.norm_eq_abs] using abs_beSteinD_le_one z (w + y))
    have hDt : Integrable (fun w ↦ beSteinD z (w + t)) ν₀ :=
      Integrable.of_bound
        ((beSteinD_measurable z).comp (measurable_id.add_const t)).aestronglyMeasurable
        1 (ae_of_all _ fun w ↦ by simpa only [Real.norm_eq_abs] using abs_beSteinD_le_one z (w + t))
    let A : Set ℝ := Set.Icc (z - max y t) (z - min y t)
    have hconc : ν₀.real A ≤ |y - t| + γ := by
      have hab : z - max y t ≤ z - min y t := by linarith [min_le_left y t, le_max_left y t]
      have hc := be_concentration hn hξ_indep hξ_ident hξ_mem3 hξ_mean hξ_sq hab
      have hlen : (z - min y t) - (z - max y t) = |y - t| := by
        rcases le_total y t with hyt | hty
        · rw [max_eq_right hyt, min_eq_left hyt, abs_of_nonpos (sub_nonpos.mpr hyt)]
          ring
        · rw [max_eq_left hty, min_eq_right hty, abs_of_nonneg (sub_nonneg.mpr hty)]
          ring
      rw [hlen] at hc
      have hmapA : ν₀.real A = μ.real {ω | Wi i₀ ω ∈ A} := by
        simp only [ν₀, measureReal_def]
        rw [Measure.map_apply_of_aemeasurable (hWi_aem i₀) measurableSet_Icc]
        rfl
      rw [hmapA]
      exact hc
    have hIcc_int : Integrable (fun w : ℝ ↦ A.indicator (fun _ ↦ (1 : ℝ)) w) ν₀ :=
      (integrable_const (1 : ℝ)).indicator measurableSet_Icc
    have hw_int : Integrable (fun w : ℝ ↦ |w|) ν₀ :=
      (integrable_map_measure continuous_abs.measurable.aestronglyMeasurable (hWi_aem i₀)).mpr
        ((be_memLp_sum fun j _ ↦ hξ_mem2 j).integrable one_le_two).abs
    have hrhs_int : Integrable
        (fun w : ℝ ↦ (5 / 2 + |w|) * (|y| + |t|) + A.indicator (fun _ ↦ (1 : ℝ)) w) ν₀ :=
      (((integrable_const (5 / 2 : ℝ)).add hw_int).mul_const _).add hIcc_int
    have hpw : ∀ w : ℝ, |beSteinD z (w + y) - beSteinD z (w + t)| ≤
        (5 / 2 + |w|) * (|y| + |t|) + A.indicator (fun _ ↦ (1 : ℝ)) w := by
      intro w
      have hsplit : beSteinD z (w + y) - beSteinD z (w + t) =
          ((beSteinG z (w + y) - beSteinG z w) - (beSteinG z (w + t) - beSteinG z w)) +
            (beTest z (w + y) - beTest z (w + t)) := by
        simp only [beSteinD]
        ring
      have hg_bd : |(beSteinG z (w + y) - beSteinG z w) - (beSteinG z (w + t) - beSteinG z w)| ≤
          (5 / 2 + |w|) * (|y| + |t|) := by
        calc |(beSteinG z (w + y) - beSteinG z w) - (beSteinG z (w + t) - beSteinG z w)|
            ≤ |beSteinG z (w + y) - beSteinG z w| + |beSteinG z (w + t) - beSteinG z w| :=
              abs_sub _ _
          _ ≤ (5 / 2 + |w|) * |y| + (5 / 2 + |w|) * |t| :=
              add_le_add (beSteinG_sub_le z w y) (beSteinG_sub_le z w t)
          _ = (5 / 2 + |w|) * (|y| + |t|) := by ring
      have hh_bd : |beTest z (w + y) - beTest z (w + t)| ≤ A.indicator (fun _ ↦ (1 : ℝ)) w := by
        by_cases hwA : w ∈ A
        · rw [Set.indicator_of_mem hwA]
          simp only [beTest, Set.indicator_apply]
          split_ifs <;> norm_num
        · rw [Set.indicator_of_notMem hwA]
          have hor : w < z - max y t ∨ z - min y t < w := by
            by_contra hnot
            rw [not_or, not_lt, not_lt] at hnot
            exact hwA hnot
          rcases hor with hlt | hgt
          · have hyz : w + y ≤ z := by linarith [le_max_left y t]
            have htz : w + t ≤ z := by linarith [le_max_right y t]
            simp [beTest, hyz, htz]
          · have hyz : ¬ w + y ≤ z := by linarith [min_le_left y t]
            have htz : ¬ w + t ≤ z := by linarith [min_le_right y t]
            simp [beTest, hyz, htz]
      rw [hsplit]
      exact (abs_add_le _ _).trans (add_le_add hg_bd hh_bd)
    have hsplit_int :
        ∫ w : ℝ, ((5 / 2 + |w|) * (|y| + |t|) + A.indicator (fun _ ↦ (1 : ℝ)) w) ∂ν₀ =
          (5 / 2 + ∫ w, |w| ∂ν₀) * (|y| + |t|) + ν₀.real A := by
      have h1 : Integrable (fun w : ℝ ↦ (5 / 2 + |w|) * (|y| + |t|)) ν₀ :=
        ((integrable_const (5 / 2 : ℝ)).add hw_int).mul_const _
      have h2 : ∫ w : ℝ, (5 / 2 + |w|) * (|y| + |t|) ∂ν₀ =
          (5 / 2 + ∫ w, |w| ∂ν₀) * (|y| + |t|) := by
        rw [integral_mul_const]
        congr 1
        have hadd := integral_add (integrable_const (5 / 2 : ℝ)) hw_int
        simpa only [Pi.add_apply, integral_const, probReal_univ, one_smul] using hadd
      rw [integral_add h1 hIcc_int, h2, integral_indicator measurableSet_Icc, setIntegral_const,
        smul_eq_mul, mul_one]
    calc |ψ y - ψ t|
        = |∫ w, (beSteinD z (w + y) - beSteinD z (w + t)) ∂ν₀| := by
          simp only [ψ, bePsi]
          rw [← integral_sub hDy hDt]
      _ ≤ ∫ w, |beSteinD z (w + y) - beSteinD z (w + t)| ∂ν₀ :=
          abs_integral_le_integral_abs
      _ ≤ ∫ w, ((5 / 2 + |w|) * (|y| + |t|) + A.indicator (fun _ ↦ (1 : ℝ)) w) ∂ν₀ :=
          integral_mono (hDy.sub hDt).abs hrhs_int hpw
      _ = (5 / 2 + ∫ w, |w| ∂ν₀) * (|y| + |t|) + ν₀.real A := hsplit_int
      _ ≤ (5 / 2 + 1) * (|y| + |t|) + (|y - t| + γ) := by
          have h1 : (5 / 2 + ∫ w, |w| ∂ν₀) * (|y| + |t|) ≤ (5 / 2 + 1) * (|y| + |t|) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          exact add_le_add h1 hconc
      _ ≤ (9 / 2 : ℝ) * (|y| + |t|) + γ := by
          have htri : |y - t| ≤ |y| + |t| := abs_sub y t
          linarith
  have h_indep : ∀ i, IndepFun (ξ i) (Wi i) μ := fun i ↦ by
    have h := (hξ_indep.indepFun_finsetSum_of_notMem₀ hξ_aem
      (Finset.notMem_erase i Finset.univ)).symm
    have hWi_eq : (∑ j ∈ Finset.univ.erase i, ξ j) = Wi i := by
      ext ω
      simp [Wi]
    rwa [hWi_eq] at h
  have h_map_Wi : ∀ i, μ.map (Wi i) = ν₀ :=
    be_map_leave_one_out_eq hn hξ_indep hξ_aem hξ_ident
  have hD_sum_eq : μ.real {ω | W ω ≤ z} - cdf (gaussianReal 0 1) z =
      ∫ ω, beSteinD z (W ω) ∂μ - ∫ ω, W ω * beSteinF z (W ω) ∂μ := by
    have hD_int : Integrable (fun ω ↦ beSteinD z (W ω)) μ :=
      Integrable.of_bound ((beSteinD_measurable z).comp_aemeasurable hW_aem).aestronglyMeasurable
        1 (ae_of_all _ fun ω ↦ by simpa only [Real.norm_eq_abs] using abs_beSteinD_le_one z (W ω))
    have hWf_int : Integrable (fun ω ↦ W ω * beSteinF z (W ω)) μ := by
      have hae : AEStronglyMeasurable (fun ω ↦ beSteinF z (W ω)) μ :=
        ((continuous_beSteinF z).measurable.comp_aemeasurable hW_aem).aestronglyMeasurable
      have h := (hW_mem2.integrable one_le_two).bdd_mul hae
        (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (beSteinF_nonneg z (W ω))]
          exact beSteinF_le z (W ω))
      exact h.congr (ae_of_all _ fun ω ↦ mul_comm _ _)
    have hprob_eq : μ.real {ω | W ω ≤ z} = ∫ ω, beTest z (W ω) ∂μ := by
      have hmap : ∫ ω, beTest z (W ω) ∂μ = ∫ x, beTest z x ∂(μ.map W) :=
        (integral_map hW_aem (beTest_measurable z).aestronglyMeasurable).symm
      simp only [beTest] at hmap ⊢
      rw [hmap, integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_one]
      simp only [measureReal_def]
      rw [Measure.map_apply_of_aemeasurable hW_aem measurableSet_Iic]
      rfl
    have hc_eq : ∫ ω, (cdf (gaussianReal 0 1) z : ℝ) ∂μ = cdf (gaussianReal 0 1) z := by
      simp [probReal_univ]
    have h_int_eq : (fun ω ↦ beTest z (W ω) - cdf (gaussianReal 0 1) z) =
        fun ω ↦ beSteinD z (W ω) - W ω * beSteinF z (W ω) := by
      ext ω
      simp only [beSteinD, beSteinG]
      ring
    calc μ.real {ω | W ω ≤ z} - cdf (gaussianReal 0 1) z
        = (∫ ω, beTest z (W ω) ∂μ) - ∫ ω, (cdf (gaussianReal 0 1) z : ℝ) ∂μ := by
          rw [hprob_eq, hc_eq]
      _ = ∫ ω, (beTest z (W ω) - cdf (gaussianReal 0 1) z) ∂μ :=
          (integral_sub (Integrable.of_bound
            ((beTest_measurable z).comp_aemeasurable hW_aem).aestronglyMeasurable 1
            (.of_forall fun ω ↦ by
              simp only [Function.comp_apply, Real.norm_eq_abs, beTest, Set.indicator_apply]
              split_ifs <;> norm_num))
            (integrable_const _)).symm
      _ = ∫ ω, (beSteinD z (W ω) - W ω * beSteinF z (W ω)) ∂μ := by rw [h_int_eq]
      _ = (∫ ω, beSteinD z (W ω) ∂μ) - ∫ ω, W ω * beSteinF z (W ω) ∂μ :=
          integral_sub hD_int hWf_int
  have hED_eq : ∫ ω, beSteinD z (W ω) ∂μ = ∫ ω, ψ (ξ i₀ ω) ∂μ := by
    have hW_split : W = fun ω ↦ Wi i₀ ω + ξ i₀ ω := by
      ext ω
      simp only [W, Wi]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
      ring
    have hprod_map : μ.map (fun ω ↦ (Wi i₀ ω, ξ i₀ ω)) = ν₀.prod (μ.map (ξ i₀)) :=
      (indepFun_iff_map_prod_eq_prod_map_map (hWi_aem i₀) (hξ_aem i₀)).mp (h_indep i₀).symm
    let G : ℝ × ℝ → ℝ := fun p ↦ beSteinD z (p.1 + p.2)
    have hG_int : Integrable G (ν₀.prod (μ.map (ξ i₀))) :=
      Integrable.of_bound ((beSteinD_measurable z).comp measurable_add).aestronglyMeasurable 1
        (.of_forall fun p ↦ by
          simpa only [Real.norm_eq_abs] using abs_beSteinD_le_one z (p.1 + p.2))
    calc ∫ ω, beSteinD z (W ω) ∂μ
        = ∫ ω, G (Wi i₀ ω, ξ i₀ ω) ∂μ := by simp only [G, hW_split]
      _ = ∫ p, G p ∂(μ.map (fun ω ↦ (Wi i₀ ω, ξ i₀ ω))) :=
          (integral_map ((hWi_aem i₀).prodMk (hξ_aem i₀))
            ((beSteinD_measurable z).comp measurable_add).aestronglyMeasurable).symm
      _ = ∫ p, G p ∂(ν₀.prod (μ.map (ξ i₀))) := by rw [hprod_map]
      _ = ∫ u, (∫ w, beSteinD z (w + u) ∂ν₀) ∂(μ.map (ξ i₀)) :=
          integral_prod_symm G hG_int
      _ = ∫ u, ψ u ∂(μ.map (ξ i₀)) := rfl
      _ = ∫ ω, ψ (ξ i₀ ω) ∂μ :=
          integral_map (hξ_aem i₀) (bePsi_stronglyMeasurable z ν₀).aestronglyMeasurable
  have hEWf_eq : ∫ ω, W ω * beSteinF z (W ω) ∂μ =
      (n : ℝ) * ∫ ω, ξ i₀ ω * (∫ t in (0 : ℝ)..(ξ i₀ ω), ψ t) ∂μ := by
    have h_each : ∀ i : Fin n,
        ∫ ω, ξ i ω * beSteinF z (W ω) ∂μ =
          ∫ ω, ξ i₀ ω * (∫ t in (0 : ℝ)..(ξ i₀ ω), ψ t) ∂μ := by
      intro i
      have hW_split : ∀ ω, W ω = Wi i ω + ξ i ω := fun ω ↦ by
        simp only [W, Wi]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        ring
      have hfW_int : Integrable (fun ω ↦ ξ i ω * beSteinF z (W ω)) μ := by
        have hae : AEStronglyMeasurable (fun ω ↦ beSteinF z (W ω)) μ :=
          ((continuous_beSteinF z).measurable.comp_aemeasurable hW_aem).aestronglyMeasurable
        have h := ((hξ_mem2 i).integrable one_le_two).bdd_mul hae
          (.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (beSteinF_nonneg z (W ω))]
            exact beSteinF_le z (W ω))
        exact h.congr (ae_of_all _ fun ω ↦ mul_comm _ _)
      have hfWi_int : Integrable (fun ω ↦ ξ i ω * beSteinF z (Wi i ω)) μ := by
        have hae : AEStronglyMeasurable (fun ω ↦ beSteinF z (Wi i ω)) μ :=
          ((continuous_beSteinF z).measurable.comp_aemeasurable (hWi_aem i)).aestronglyMeasurable
        have h := ((hξ_mem2 i).integrable one_le_two).bdd_mul hae
          (.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (beSteinF_nonneg z (Wi i ω))]
            exact beSteinF_le z (Wi i ω))
        exact h.congr (ae_of_all _ fun ω ↦ mul_comm _ _)
      have hzero : ∫ ω, ξ i ω * beSteinF z (Wi i ω) ∂μ = 0 := by
        have hind : IndepFun (ξ i) (fun ω ↦ beSteinF z (Wi i ω)) μ :=
          (h_indep i).comp measurable_id (continuous_beSteinF z).measurable
        have hmul := IndepFun.integral_fun_mul_eq_mul_integral hind
          (hξ_mem2 i).aestronglyMeasurable
          ((continuous_beSteinF z).measurable.comp_aemeasurable (hWi_aem i)).aestronglyMeasurable
        rw [hmul, hξ_mean_all i, zero_mul]
      have heq_sub : ∫ ω, ξ i ω * beSteinF z (W ω) ∂μ =
          ∫ ω, ξ i ω * (beSteinF z (Wi i ω + ξ i ω) - beSteinF z (Wi i ω)) ∂μ := by
        calc ∫ ω, ξ i ω * beSteinF z (W ω) ∂μ
            = (∫ ω, ξ i ω * beSteinF z (W ω) ∂μ) - ∫ ω, ξ i ω * beSteinF z (Wi i ω) ∂μ := by
              rw [hzero, sub_zero]
          _ = ∫ ω, (ξ i ω * beSteinF z (W ω) - ξ i ω * beSteinF z (Wi i ω)) ∂μ :=
              (integral_sub hfW_int hfWi_int).symm
          _ = ∫ ω, ξ i ω * (beSteinF z (Wi i ω + ξ i ω) - beSteinF z (Wi i ω)) ∂μ := by
              refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
              dsimp only
              rw [hW_split ω]
              ring
      let Φ : ℝ × ℝ → ℝ := fun p ↦ p.2 * (beSteinF z (p.1 + p.2) - beSteinF z p.1)
      have hΦ_cont : Continuous Φ :=
        continuous_snd.mul (((continuous_beSteinF z).comp continuous_add).sub
          ((continuous_beSteinF z).comp continuous_fst))
      have hprod_map : μ.map (fun ω ↦ (Wi i ω, ξ i ω)) = ν₀.prod (μ.map (ξ i₀)) := by
        have h_pair := (indepFun_iff_map_prod_eq_prod_map_map (hWi_aem i) (hξ_aem i)).mp
          (h_indep i).symm
        rw [h_map_Wi i, (hξ_ident i).map_eq] at h_pair
        exact h_pair
      have hpair_aem : AEMeasurable (fun ω ↦ (Wi i ω, ξ i ω)) μ :=
        (hWi_aem i).prodMk (hξ_aem i)
      have hΦ_int : Integrable Φ (ν₀.prod (μ.map (ξ i₀))) := by
        rw [← hprod_map]
        refine (integrable_map_measure hΦ_cont.aestronglyMeasurable hpair_aem).mpr ?_
        have heq_pw : (Φ ∘ fun ω ↦ (Wi i ω, ξ i ω)) =
            fun ω ↦ ξ i ω * (beSteinF z (W ω) - beSteinF z (Wi i ω)) := by
          ext ω
          simp only [Function.comp_apply, Φ, hW_split ω]
        rw [heq_pw]
        simp_rw [mul_sub]
        exact hfW_int.sub hfWi_int
      have hprim_cont : Continuous (fun u : ℝ ↦ ∫ t in (0 : ℝ)..u, ψ t) :=
        intervalIntegral.continuous_primitive (bePsi_intervalIntegrable z ν₀) 0
      have hinner_eq : ∀ u : ℝ,
          ∫ w : ℝ, Φ (w, u) ∂ν₀ = u * ∫ t in (0 : ℝ)..u, ψ t := by
        intro u
        dsimp only [Φ, ψ]
        simp_rw [beSteinF_sub z _ u, integral_const_mul, bePsi_swap ν₀ u]
      rw [heq_sub, ← integral_map hpair_aem hΦ_cont.aestronglyMeasurable, hprod_map,
        integral_prod_symm Φ hΦ_int]
      simp_rw [hinner_eq]
      exact integral_map (hξ_aem i₀) (continuous_id.mul hprim_cont).aestronglyMeasurable
    have hsum_int : ∀ i : Fin n, Integrable (fun ω ↦ ξ i ω * beSteinF z (W ω)) μ := fun i ↦ by
      have hae : AEStronglyMeasurable (fun ω ↦ beSteinF z (W ω)) μ :=
        ((continuous_beSteinF z).measurable.comp_aemeasurable hW_aem).aestronglyMeasurable
      have h := ((hξ_mem2 i).integrable one_le_two).bdd_mul hae
        (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (beSteinF_nonneg z (W ω))]
          exact beSteinF_le z (W ω))
      exact h.congr (ae_of_all _ fun ω ↦ mul_comm _ _)
    calc ∫ ω, W ω * beSteinF z (W ω) ∂μ
        = ∫ ω, ∑ i : Fin n, ξ i ω * beSteinF z (W ω) ∂μ := by
          refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
          simp only [W, Finset.sum_mul]
      _ = ∑ i : Fin n, ∫ ω, ξ i ω * beSteinF z (W ω) ∂μ :=
          be_integral_sum fun i _ ↦ hsum_int i
      _ = ∑ _i : Fin n, ∫ ω, ξ i₀ ω * (∫ t in (0 : ℝ)..(ξ i₀ ω), ψ t) ∂μ :=
          Finset.sum_congr rfl fun i _ ↦ h_each i
      _ = (n : ℝ) * ∫ ω, ξ i₀ ω * (∫ t in (0 : ℝ)..(ξ i₀ ω), ψ t) ∂μ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  let c : ℝ := ∫ ω', ψ (ξ i₀ ω') ∂μ
  have hψξ_int : Integrable (fun ω ↦ ψ (ξ i₀ ω)) μ :=
    Integrable.of_bound
      ((bePsi_stronglyMeasurable z ν₀).measurable.comp_aemeasurable
        (hξ_aem i₀)).aestronglyMeasurable
      1 (.of_forall fun ω ↦ by simpa only [Real.norm_eq_abs] using abs_bePsi_le_one z ν₀ (ξ i₀ ω))
  have hc_eq : (n : ℝ) * ∫ ω, ξ i₀ ω * (∫ _t in (0 : ℝ)..(ξ i₀ ω), c) ∂μ = c := by
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    have h2 : ∫ ω, ξ i₀ ω * (ξ i₀ ω * c) ∂μ = c * ∫ ω, (ξ i₀ ω) ^ 2 ∂μ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ by ring)
    rw [h2, hξ_sq_all i₀]
    field_simp [hn_pos.ne']
  have hc_sub_bd : ∀ u : ℝ, |∫ t in (0 : ℝ)..u, (c - ψ t)| ≤
      ((9 / 2 : ℝ) * ∫ ω', |ξ i₀ ω'| ∂μ + γ) * |u| + (9 / 4 : ℝ) * u ^ 2 := by
    intro u
    let K : ℝ := (9 / 2 : ℝ) * ∫ ω', |ξ i₀ ω'| ∂μ + γ
    have hK_nn : 0 ≤ K := by positivity [hγ_pos.le]
    have hpoint : ∀ t : ℝ, |c - ψ t| ≤ K + (9 / 2 : ℝ) * |t| := by
      intro t
      have hrhs_int : Integrable (fun ω' ↦ (9 / 2 : ℝ) * |ξ i₀ ω'| + ((9 / 2 : ℝ) * |t| + γ)) μ :=
        (((hξ_mem2 i₀).integrable one_le_two).abs.const_mul _).add (integrable_const _)
      have hsub_eq : c - ψ t = ∫ ω', (ψ (ξ i₀ ω') - ψ t) ∂μ := by
        rw [integral_sub hψξ_int (integrable_const (ψ t)), integral_const, probReal_univ,
          one_smul]
      calc |c - ψ t| = |∫ ω', (ψ (ξ i₀ ω') - ψ t) ∂μ| := by rw [hsub_eq]
        _ ≤ ∫ ω', |ψ (ξ i₀ ω') - ψ t| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ ω', ((9 / 2 : ℝ) * |ξ i₀ ω'| + ((9 / 2 : ℝ) * |t| + γ)) ∂μ := by
            refine integral_mono ?_ hrhs_int fun ω' ↦ by linarith [hψ_diff (ξ i₀ ω') t]
            simpa only [Pi.sub_apply] using (hψξ_int.sub (integrable_const (ψ t))).abs
        _ = K + (9 / 2 : ℝ) * |t| := by
            rw [integral_add (((hξ_mem2 i₀).integrable one_le_two).abs.const_mul _)
              (integrable_const _), integral_const_mul, integral_const, probReal_univ, one_smul]
            dsimp only [K]
            ring
    have hint_diff : IntervalIntegrable (fun t ↦ c - ψ t) volume 0 u :=
      intervalIntegrable_const.sub (bePsi_intervalIntegrable z ν₀ 0 u)
    have hcont_lin : Continuous (fun t : ℝ ↦ t) := continuous_id
    rcases le_total 0 u with hu | hu
    · have hint_bd : IntervalIntegrable (fun t ↦ K + (9 / 2 : ℝ) * t) volume 0 u :=
        intervalIntegrable_const.add ((hcont_lin.intervalIntegrable 0 u).const_mul _)
      have hnorm : |∫ t in (0 : ℝ)..u, (c - ψ t)| ≤ ∫ t in (0 : ℝ)..u, |c - ψ t| := by
        simpa only [Real.norm_eq_abs] using
          intervalIntegral.norm_integral_le_integral_norm (f := fun t ↦ c - ψ t) hu
      have hmono : ∫ t in (0 : ℝ)..u, |c - ψ t| ≤ ∫ t in (0 : ℝ)..u, (K + (9 / 2 : ℝ) * t) := by
        refine intervalIntegral.integral_mono_on hu hint_diff.norm hint_bd fun t ht ↦ ?_
        simpa only [abs_of_nonneg ht.1] using hpoint t
      have heval : ∫ t in (0 : ℝ)..u, (K + (9 / 2 : ℝ) * t) = K * |u| + (9 / 4 : ℝ) * u ^ 2 := by
        rw [intervalIntegral.integral_add intervalIntegrable_const
          ((hcont_lin.intervalIntegrable 0 u).const_mul _),
          intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
          intervalIntegral_id_zero, smul_eq_mul, sub_zero, abs_of_nonneg hu]
        ring
      exact hnorm.trans (hmono.trans_eq heval)
    · rw [intervalIntegral.integral_symm, abs_neg]
      have hint_bd : IntervalIntegrable (fun t ↦ K - (9 / 2 : ℝ) * t) volume u 0 :=
        intervalIntegrable_const.sub ((hcont_lin.intervalIntegrable u 0).const_mul _)
      have hnorm : |∫ t in u..0, (c - ψ t)| ≤ ∫ t in u..0, |c - ψ t| := by
        simpa only [Real.norm_eq_abs] using
          intervalIntegral.norm_integral_le_integral_norm (f := fun t ↦ c - ψ t) hu
      have hmono : ∫ t in u..0, |c - ψ t| ≤ ∫ t in u..0, (K - (9 / 2 : ℝ) * t) := by
        refine intervalIntegral.integral_mono_on hu hint_diff.symm.norm hint_bd fun t ht ↦ ?_
        have := hpoint t
        rw [abs_of_nonpos ht.2] at this
        linarith
      have heval : ∫ t in u..0, (K - (9 / 2 : ℝ) * t) = K * |u| + (9 / 4 : ℝ) * u ^ 2 := by
        rw [intervalIntegral.integral_sub intervalIntegrable_const
          ((hcont_lin.intervalIntegrable u 0).const_mul _),
          intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_symm, intervalIntegral_id_zero,
          smul_eq_mul, zero_sub, abs_of_nonpos hu]
        ring
      exact hnorm.trans (hmono.trans_eq heval)
  let Φ_c : Ω → ℝ := fun ω ↦ ξ i₀ ω * (∫ _t in (0 : ℝ)..(ξ i₀ ω), c)
  let Φ_ψ : Ω → ℝ := fun ω ↦ ξ i₀ ω * (∫ t in (0 : ℝ)..(ξ i₀ ω), ψ t)
  have hΦc_int : Integrable Φ_c μ := by
    have h_eq : Φ_c = fun ω ↦ c * (ξ i₀ ω) ^ 2 := by
      ext ω
      simp only [Φ_c, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      ring
    rw [h_eq]
    exact (hξ_mem2 i₀).integrable_sq.const_mul c
  have hΦψ_int : Integrable Φ_ψ μ := by
    have hbd_pw : ∀ ω, |Φ_ψ ω| ≤ (ξ i₀ ω) ^ 2 := by
      intro ω
      have h1 : |∫ t in (0 : ℝ)..(ξ i₀ ω), ψ t| ≤ |ξ i₀ ω| := by
        have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := ξ i₀ ω)
          (f := ψ) (C := 1) fun t _ ↦ by
            simpa only [Real.norm_eq_abs] using abs_bePsi_le_one z ν₀ t
        simpa only [Real.norm_eq_abs, one_mul, sub_zero] using this
      calc |Φ_ψ ω| = |ξ i₀ ω| * |∫ t in (0 : ℝ)..(ξ i₀ ω), ψ t| := abs_mul _ _
        _ ≤ |ξ i₀ ω| * |ξ i₀ ω| := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ = (ξ i₀ ω) ^ 2 := by rw [← sq, sq_abs]
    have hprim : Continuous (fun u : ℝ ↦ ∫ t in (0 : ℝ)..u, ψ t) :=
      intervalIntegral.continuous_primitive (bePsi_intervalIntegrable z ν₀) 0
    refine (hξ_mem2 i₀).integrable_sq.mono' ?_ (.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]
      exact hbd_pw ω)
    exact (hξ_mem2 i₀).aestronglyMeasurable.mul
      (hprim.measurable.comp_aemeasurable (hξ_aem i₀)).aestronglyMeasurable
  have h_err_eq : μ.real {ω | W ω ≤ z} - cdf (gaussianReal 0 1) z =
      (n : ℝ) * ∫ ω, ξ i₀ ω * (∫ t in (0 : ℝ)..(ξ i₀ ω), (c - ψ t)) ∂μ := by
    have h_sub_eq : ∫ ω, ξ i₀ ω * (∫ t in (0 : ℝ)..(ξ i₀ ω), (c - ψ t)) ∂μ =
        (∫ ω, Φ_c ω ∂μ) - ∫ ω, Φ_ψ ω ∂μ := by
      have hint_pw : (fun ω ↦ ξ i₀ ω * (∫ t in (0 : ℝ)..(ξ i₀ ω), (c - ψ t))) =
          fun ω ↦ Φ_c ω - Φ_ψ ω := by
        ext ω
        dsimp only [Φ_c, Φ_ψ]
        rw [intervalIntegral.integral_sub intervalIntegrable_const
          (bePsi_intervalIntegrable z ν₀ 0 (ξ i₀ ω))]
        ring
      rw [hint_pw, integral_sub hΦc_int hΦψ_int]
    rw [hD_sum_eq, hED_eq, hEWf_eq, h_sub_eq, mul_sub, hc_eq]
  let K : ℝ := (9 / 2 : ℝ) * ∫ ω', |ξ i₀ ω'| ∂μ + γ
  have hξ0_3_int : Integrable (fun ω ↦ |ξ i₀ ω| ^ 3) μ := by
    simpa only [Real.norm_eq_abs] using hξ_mem3.integrable_norm_pow (by norm_num : (3 : ℕ) ≠ 0)
  have hξ0_2_int : Integrable (fun ω ↦ (ξ i₀ ω) ^ 2) μ := (hξ_mem2 i₀).integrable_sq
  have h_rhs_int : Integrable (fun ω ↦ K * (ξ i₀ ω) ^ 2 + (9 / 4 : ℝ) * |ξ i₀ ω| ^ 3) μ :=
    (hξ0_2_int.const_mul K).add (hξ0_3_int.const_mul _)
  have h_pw_fin : ∀ ω, |ξ i₀ ω * (∫ t in (0 : ℝ)..(ξ i₀ ω), (c - ψ t))| ≤
      K * (ξ i₀ ω) ^ 2 + (9 / 4 : ℝ) * |ξ i₀ ω| ^ 3 := by
    intro ω
    rw [abs_mul]
    have h1 := hc_sub_bd (ξ i₀ ω)
    calc |ξ i₀ ω| * |∫ t in (0 : ℝ)..(ξ i₀ ω), (c - ψ t)|
        ≤ |ξ i₀ ω| * (K * |ξ i₀ ω| + (9 / 4 : ℝ) * (ξ i₀ ω) ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ = K * |ξ i₀ ω| ^ 2 + (9 / 4 : ℝ) * (|ξ i₀ ω| * (ξ i₀ ω) ^ 2) := by ring
      _ = K * (ξ i₀ ω) ^ 2 + (9 / 4 : ℝ) * |ξ i₀ ω| ^ 3 := by
          rw [sq_abs, ← sq_abs (ξ i₀ ω)]
          ring
  rw [h_err_eq, abs_mul, abs_of_nonneg hn_pos.le]
  calc (n : ℝ) * |∫ ω, ξ i₀ ω * (∫ t in (0 : ℝ)..(ξ i₀ ω), (c - ψ t)) ∂μ|
      ≤ (n : ℝ) * ∫ ω, |ξ i₀ ω * (∫ t in (0 : ℝ)..(ξ i₀ ω), (c - ψ t))| ∂μ :=
        mul_le_mul_of_nonneg_left abs_integral_le_integral_abs hn_pos.le
    _ ≤ (n : ℝ) * ∫ ω, (K * (ξ i₀ ω) ^ 2 + (9 / 4 : ℝ) * |ξ i₀ ω| ^ 3) ∂μ := by
        refine mul_le_mul_of_nonneg_left (integral_mono ?_ h_rhs_int h_pw_fin) hn_pos.le
        exact (hΦc_int.sub hΦψ_int).congr (ae_of_all _ fun ω ↦ by
          dsimp only [Φ_c, Φ_ψ]
          simp only [Pi.sub_apply]
          rw [← mul_sub, ← intervalIntegral.integral_sub intervalIntegrable_const
            (bePsi_intervalIntegrable z ν₀ 0 (ξ i₀ ω))]) |>.abs
    _ = (n : ℝ) * (K * (n : ℝ)⁻¹ + (9 / 4 : ℝ) * (γ / (n : ℝ))) := by
        rw [integral_add (hξ0_2_int.const_mul K) (hξ0_3_int.const_mul _),
          integral_const_mul, integral_const_mul, hξ_sq_all i₀]
        have hcube_eq : ∫ ω, |ξ i₀ ω| ^ 3 ∂μ = γ / (n : ℝ) := by
          dsimp only [γ]
          field_simp [hn_pos.ne']
        rw [hcube_eq]
    _ = K + (9 / 4 : ℝ) * γ := by
        field_simp [hn_pos.ne']
    _ ≤ ((9 / 2 : ℝ) * γ + γ) + (9 / 4 : ℝ) * γ := by
        dsimp only [K]
        linarith
    _ = (31 / 4 : ℝ) * γ := by ring

/-- **Berry–Esseen Inequality (Pointwise Form)** (Wasserman, Theorem 5.11):
for i.i.d. random variables `X₁, ..., Xₙ` (`n ≥ 1`) with mean `𝔼[X₀]`, positive variance
`Var(X₀) = σ² > 0`, and finite third absolute central moment `ρ = 𝔼|X₀ - 𝔼[X₀]|³ < ∞`,
the standardized sample mean satisfies for every `z : ℝ`,
`|ℙ(√n (X̄ₙ - μ) / σ ≤ z) - Φ(z)| ≤ (33 / 4) * ρ / (√n * σ³)`. -/
theorem berry_esseen_pointwise {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → ℝ} {σ : ℝ}
    (hX3 : MemLp (X ⟨0, hn⟩) 3 μ) (hσ : 0 < σ) (hvar : Var[X ⟨0, hn⟩; μ] = σ ^ 2)
    (hindep : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X ⟨0, hn⟩) μ μ) (z : ℝ) :
    |μ.real {ω | √(n : ℝ) * (((n : ℝ)⁻¹ * ∑ i, X i ω) - μ[X ⟨0, hn⟩]) / σ ≤ z} -
        cdf (gaussianReal 0 1) z| ≤
      (33 / 4 : ℝ) * (∫ ω, |X ⟨0, hn⟩ ω - μ[X ⟨0, hn⟩]| ^ 3 ∂μ) / (√(n : ℝ) * σ ^ 3) := by
  let i₀ : Fin n := ⟨0, hn⟩
  let m : ℝ := μ[X i₀]
  let ξ : Fin n → Ω → ℝ := fun i ω ↦ (X i ω - m) / (σ * √(n : ℝ))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsqn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hden_pos : 0 < σ * √(n : ℝ) := mul_pos hσ hsqn_pos
  have hξ_mem3 : MemLp (ξ i₀) 3 μ := by
    have hsub := hX3.sub (memLp_const m)
    simpa only [ξ, div_eq_mul_inv, Pi.sub_apply] using hsub.mul_const (σ * √(n : ℝ))⁻¹
  have hξ_mean : μ[ξ i₀] = 0 := by
    have hX1 : Integrable (X i₀) μ :=
      (hX3.mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 3)).integrable le_rfl
    simp only [ξ, integral_div, integral_sub hX1 (integrable_const m), integral_const,
      probReal_univ, one_smul, sub_self, zero_div, m]
  have hξ_sq : ∫ ω, (ξ i₀ ω) ^ 2 ∂μ = (n : ℝ)⁻¹ := by
    have hX2 : MemLp (X i₀) 2 μ :=
      hX3.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 3)
    have hvar_eq : ∫ ω, (X i₀ ω - m) ^ 2 ∂μ = σ ^ 2 := by
      simpa only [m] using (variance_eq_integral hX2.aemeasurable).symm.trans hvar
    have heq : (fun ω ↦ (ξ i₀ ω) ^ 2) = fun ω ↦ (X i₀ ω - m) ^ 2 / (σ * √(n : ℝ)) ^ 2 := by
      ext ω
      simp only [ξ, div_pow]
    rw [heq, integral_div, hvar_eq, mul_pow, Real.sq_sqrt hn_pos.le]
    field_simp [hσ.ne', hn_pos.ne']
  have hξ_indep : iIndepFun ξ μ :=
    hindep.comp (fun _ x ↦ (x - m) / (σ * √(n : ℝ))) fun _ ↦
      (measurable_id.sub_const m).div_const _
  have hξ_ident : ∀ i, IdentDistrib (ξ i) (ξ i₀) μ μ := fun i ↦
    (hident i).comp ((measurable_id.sub_const m).div_const _)
  have hW_eq : ∀ ω, ∑ i, ξ i ω =
      √(n : ℝ) * (((n : ℝ)⁻¹ * ∑ i, X i ω) - m) / σ := by
    intro ω
    simp only [ξ, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp [hσ.ne', hn_pos.ne', hsqn_pos.ne']
    rw [Real.sq_sqrt hn_pos.le]
    ring
  have hcube_eq : (n : ℝ) * ∫ ω, |ξ i₀ ω| ^ 3 ∂μ =
      (∫ ω, |X i₀ ω - m| ^ 3 ∂μ) / (√(n : ℝ) * σ ^ 3) := by
    have heq : (fun ω ↦ |ξ i₀ ω| ^ 3) =
        fun ω ↦ |X i₀ ω - m| ^ 3 / (σ * √(n : ℝ)) ^ 3 := by
      ext ω
      simp only [ξ, abs_div, abs_of_pos hden_pos, div_pow]
    rw [heq, integral_div]
    have hns3 : (σ * √(n : ℝ)) ^ 3 = σ ^ 3 * ((n : ℝ) * √(n : ℝ)) := by
      calc (σ * √(n : ℝ)) ^ 3 = σ ^ 3 * (√(n : ℝ) ^ 2 * √(n : ℝ)) := by ring
        _ = σ ^ 3 * ((n : ℝ) * √(n : ℝ)) := by rw [Real.sq_sqrt hn_pos.le]
    rw [hns3]
    field_simp [hσ.ne', hn_pos.ne', hsqn_pos.ne']
  have hbe := berry_esseen_standardized hn hξ_indep hξ_ident hξ_mem3 hξ_mean hξ_sq z
  have hset : {ω | √(n : ℝ) * (((n : ℝ)⁻¹ * ∑ i, X i ω) - μ[X ⟨0, hn⟩]) / σ ≤ z} =
      {ω | ∑ i, ξ i ω ≤ z} := by
    ext ω
    simp only [Set.mem_ofPred_eq, ← hW_eq ω, m, i₀]
  rw [hset]
  change |μ.real {ω | ∑ i, ξ i ω ≤ z} - cdf (gaussianReal 0 1) z| ≤
    (33 / 4 : ℝ) * (∫ ω, |X i₀ ω - m| ^ 3 ∂μ) / (√(n : ℝ) * σ ^ 3)
  rw [mul_div_assoc, ← hcube_eq]
  have hrho_nn : 0 ≤ (n : ℝ) * ∫ ω, |ξ i₀ ω| ^ 3 ∂μ :=
    mul_nonneg hn_pos.le (integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) _)
  exact hbe.trans (mul_le_mul_of_nonneg_right (by norm_num) hrho_nn)

/-- **Berry–Esseen Inequality** (Wasserman, Theorem 5.11):
for i.i.d. random variables `X₁, ..., Xₙ` (`n ≥ 1`) with mean `μ`, positive variance
`Var(X₀) = σ² > 0`, and finite third absolute central moment `ρ = 𝔼|X₀ - μ|³ < ∞`,
`sup_z |ℙ(√n (X̄ₙ - μ) / σ ≤ z) - Φ(z)| ≤ (33 / 4) * ρ / (√n * σ³)`. -/
theorem berry_esseen {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → ℝ} {σ : ℝ}
    (hX3 : MemLp (X ⟨0, hn⟩) 3 μ) (hσ : 0 < σ) (hvar : Var[X ⟨0, hn⟩; μ] = σ ^ 2)
    (hindep : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X ⟨0, hn⟩) μ μ) :
    ⨆ z : ℝ,
      |μ.real {ω | √(n : ℝ) * (((n : ℝ)⁻¹ * ∑ i, X i ω) - μ[X ⟨0, hn⟩]) / σ ≤ z} -
          cdf (gaussianReal 0 1) z| ≤
      (33 / 4 : ℝ) * (∫ ω, |X ⟨0, hn⟩ ω - μ[X ⟨0, hn⟩]| ^ 3 ∂μ) / (√(n : ℝ) * σ ^ 3) :=
  ciSup_le fun z ↦ berry_esseen_pointwise hn hX3 hσ hvar hindep hident z

end BerryEsseen

end AllOfStatistics.Ch05
