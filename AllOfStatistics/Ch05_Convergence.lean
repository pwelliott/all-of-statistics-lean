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
import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.MeasureTheory.Measure.FiniteMeasure.UniformIntegrable
import TauCeti.MeasureTheory.Measure.Tight.Moment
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

end AllOfStatistics.Ch05
