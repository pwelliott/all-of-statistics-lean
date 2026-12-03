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
public import TauCeti.Probability.CentralLimitTheorem.Multivariate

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

end AllOfStatistics.Ch05
