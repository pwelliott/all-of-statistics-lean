/-
Copyright (c) 2026 All of Statistics Formalization Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: All of Statistics Formalization Contributors
-/
module

public import AllOfStatistics.Foundations.StochasticOrder
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Probability.CentralLimitTheorem
public import Mathlib.Probability.StrongLaw

/-!
# Chapter 5: Convergence of Random Variables

Formalization of limit theorems and asymptotic tools from Chapter 5 of Larry Wasserman's
*All of Statistics*:
- Weak & Strong Laws of Large Numbers (bridged to Mathlib)
- Central Limit Theorem, Continuous Mapping Theorem, and Slutsky's Theorem (bridged to Mathlib)
- **General (Multivariate / Normed-Space) Delta Method** (Wasserman, Theorem 5.15)
- **Univariate Delta Method** and its Gaussian specialization (Wasserman, Theorem 5.13)
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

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

end DeltaMethod

section SlutskyAndLLN

variable {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ : Measure Ω} {μ' : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
  {l : Filter ι} [l.IsCountablyGenerated]

/-- **Slutsky's Theorem (Addition)** (Wasserman, Theorem 5.5(a)):
If `Xᵢ → Z` in distribution and `Yᵢ → c` in probability, then `Xᵢ + Yᵢ → Z + c`
in distribution. -/
theorem slutsky_add {X Y : ι → Ω → ℝ} {Z : Ω' → ℝ} {c : ℝ}
    (hX : TendstoInDistribution X l Z (fun _ ↦ μ) μ')
    (hY : TendstoInMeasure μ Y l (fun _ ↦ c))
    (hY_meas : ∀ i, AEMeasurable (Y i) μ) :
    TendstoInDistribution (fun i ω ↦ X i ω + Y i ω) l (fun ω ↦ Z ω + c) (fun _ ↦ μ) μ' :=
  hX.add_of_tendstoInMeasure_const hY hY_meas

/-- **Slutsky's Theorem (Multiplication)** (Wasserman, Theorem 5.5(b)):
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

end AllOfStatistics.Ch05
