/-
Copyright (c) 2026 All of Statistics Formalization Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: All of Statistics Formalization Contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Stochastic Order Notation (`o_p` and `O_p`)

Shared asymptotic calculus for convergence in probability and stochastic boundedness
on arbitrary seminormed additive commutative groups, used throughout Chapters 5, 6, 7, 8,
9, 10, 11, 13, 15, and 20 of Larry Wasserman's *All of Statistics*.

## Main definitions

* `AllOfStatistics.IsLittleOP μ X l r`: `Xᵢ = o_p(rᵢ)` along filter `l` under measure `μ`,
  meaning `∀ δ > 0, μ {ω | δ * |r i| < ‖X i ω‖} → 0`.
* `AllOfStatistics.IsBigOP μ X l r`: `Xᵢ = O_p(rᵢ)` along filter `l` under measure `μ`,
  meaning `∀ ε > 0, ∃ M > 0, ∀ᶠ i in l, μ {ω | M * |r i| < ‖X i ω‖} ≤ ENNReal.ofReal ε`.

## Design notes

Using `M * |r i| < ‖X i ω‖` (rather than dividing by `r i`) avoids division-by-zero edge
cases when `r i = 0` for early indices (e.g., `r n = (√n)⁻¹` at `n = 0`), and using strict
inequality `<` ensures `0 = o_p(0)` and `0 = O_p(0)`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace AllOfStatistics

section Definitions

variable {Ω ι E : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup E]

/-- `IsLittleOP μ X l r` states that `Xᵢ = o_p(rᵢ)` along the filter `l` under measure `μ`:
for every `δ > 0`, `μ {ω | δ * |r i| < ‖X i ω‖} → 0` along `l`. -/
def IsLittleOP (μ : Measure Ω) (X : ι → Ω → E) (l : Filter ι) (r : ι → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → Tendsto (fun i ↦ μ {ω | δ * |r i| < ‖X i ω‖}) l (𝓝 0)

/-- `IsBigOP μ X l r` states that `Xᵢ = O_p(rᵢ)` along the filter `l` under measure `μ`:
for every `ε > 0`, there exists `M > 0` such that eventually `μ {ω | M * |r i| < ‖X i ω‖} ≤ ε`. -/
def IsBigOP (μ : Measure Ω) (X : ι → Ω → E) (l : Filter ι) (r : ι → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧
    ∀ᶠ i in l, μ {ω | M * |r i| < ‖X i ω‖} ≤ ENNReal.ofReal ε

end Definitions

section BasicAPI

variable {Ω ι E F : Type*} [MeasurableSpace Ω]
  [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
  {μ : Measure Ω} {l : Filter ι}

/-- `Xᵢ = o_p(1)` is equivalent to `Xᵢ → 0` in probability (`TendstoInMeasure`). -/
theorem isLittleOP_one_iff_tendstoInMeasure {X : ι → Ω → E} :
    IsLittleOP μ X l (fun _ ↦ 1) ↔ TendstoInMeasure μ X l 0 := by
  rw [tendstoInMeasure_iff_norm]
  constructor
  · intro h ε hε
    have hhalf : Tendsto (fun i ↦ μ {ω | (ε / 2) * |(1 : ℝ)| < ‖X i ω‖}) l (𝓝 0) :=
      h (ε / 2) (half_pos hε)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hhalf
      (fun _ ↦ bot_le) (fun i ↦ measure_mono fun ω hω ↦ ?_)
    simp only [mem_ofPred_eq, Pi.zero_apply, sub_zero] at hω ⊢
    have hlt : ε / 2 < ε := half_lt_self hε
    simpa only [abs_one, mul_one] using hlt.trans_le hω
  · intro h δ hδ
    have hle : Tendsto (fun i ↦ μ {ω | δ ≤ ‖X i ω - (0 : Ω → E) ω‖}) l (𝓝 0) := h δ hδ
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hle
      (fun _ ↦ bot_le) (fun i ↦ measure_mono fun ω hω ↦ ?_)
    simp only [mem_ofPred_eq, abs_one, mul_one, Pi.zero_apply, sub_zero] at hω ⊢
    exact hω.le

/-- Scaling characterization of `o_p(r)`: if `rᵢ ≠ 0` eventually, then `Xᵢ = o_p(rᵢ)` iff
`(rᵢ)⁻¹ • Xᵢ → 0` in probability. -/
theorem isLittleOP_iff_tendstoInMeasure_inv_smul [NormedSpace ℝ E]
    {X : ι → Ω → E} {r : ι → ℝ} (hr : ∀ᶠ i in l, r i ≠ 0) :
    IsLittleOP μ X l r ↔ TendstoInMeasure μ (fun i ω ↦ (r i)⁻¹ • X i ω) l 0 := by
  rw [← isLittleOP_one_iff_tendstoInMeasure]
  constructor <;> intro h δ hδ
  · refine (h δ hδ).congr' ?_
    filter_upwards [hr] with i hi
    congr 1; ext ω
    have hpos : 0 < |r i| := abs_pos.mpr hi
    simp only [mem_ofPred_eq, abs_one, mul_one, norm_smul, Real.norm_eq_abs, abs_inv]
    rw [inv_mul_eq_div, lt_div_iff₀ hpos]
  · refine (h δ hδ).congr' ?_
    filter_upwards [hr] with i hi
    congr 1; ext ω
    have hpos : 0 < |r i| := abs_pos.mpr hi
    simp only [mem_ofPred_eq, abs_one, mul_one, norm_smul, Real.norm_eq_abs, abs_inv]
    rw [inv_mul_eq_div, lt_div_iff₀ hpos]

/-- Every `o_p(r)` sequence is `O_p(r)`. -/
theorem IsLittleOP.isBigOP {X : ι → Ω → E} {r : ι → ℝ} (h : IsLittleOP μ X l r) :
    IsBigOP μ X l r := by
  intro ε hε
  refine ⟨1, one_pos, ?_⟩
  have h1 := (h 1 one_pos).eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hε))
  filter_upwards [h1] with i hi using hi.le

/-- `o_p(r)` is closed under pointwise addition. -/
theorem IsLittleOP.add {X Y : ι → Ω → E} {r : ι → ℝ}
    (hX : IsLittleOP μ X l r) (hY : IsLittleOP μ Y l r) :
    IsLittleOP μ (fun i ω ↦ X i ω + Y i ω) l r := by
  intro δ hδ
  have hsum : Tendsto
      (fun i ↦ μ {ω | (δ / 2) * |r i| < ‖X i ω‖} + μ {ω | (δ / 2) * |r i| < ‖Y i ω‖})
      l (𝓝 0) := by
    simpa using (hX (δ / 2) (half_pos hδ)).add (hY (δ / 2) (half_pos hδ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ bot_le) (fun i ↦ ?_)
  calc μ {ω | δ * |r i| < ‖X i ω + Y i ω‖}
    _ ≤ μ ({ω | (δ / 2) * |r i| < ‖X i ω‖} ∪ {ω | (δ / 2) * |r i| < ‖Y i ω‖}) := by
      refine measure_mono fun ω hω ↦ ?_
      simp only [mem_union, mem_ofPred_eq] at hω ⊢
      by_contra hnot
      push Not at hnot
      have htri := norm_add_le (X i ω) (Y i ω)
      linarith
    _ ≤ μ {ω | (δ / 2) * |r i| < ‖X i ω‖} + μ {ω | (δ / 2) * |r i| < ‖Y i ω‖} :=
      measure_union_le _ _

/-- `O_p(r)` is closed under pointwise addition. -/
theorem IsBigOP.add {X Y : ι → Ω → E} {r : ι → ℝ}
    (hX : IsBigOP μ X l r) (hY : IsBigOP μ Y l r) :
    IsBigOP μ (fun i ω ↦ X i ω + Y i ω) l r := by
  intro ε hε
  obtain ⟨MX, hMX, hFX⟩ := hX (ε / 2) (half_pos hε)
  obtain ⟨MY, hMY, hFY⟩ := hY (ε / 2) (half_pos hε)
  refine ⟨MX + MY, add_pos hMX hMY, ?_⟩
  filter_upwards [hFX, hFY] with i hiX hiY
  calc μ {ω | (MX + MY) * |r i| < ‖X i ω + Y i ω‖}
    _ ≤ μ ({ω | MX * |r i| < ‖X i ω‖} ∪ {ω | MY * |r i| < ‖Y i ω‖}) := by
      refine measure_mono fun ω hω ↦ ?_
      simp only [mem_union, mem_ofPred_eq] at hω ⊢
      by_contra hnot
      push Not at hnot
      have htri := norm_add_le (X i ω) (Y i ω)
      linarith
    _ ≤ μ {ω | MX * |r i| < ‖X i ω‖} + μ {ω | MY * |r i| < ‖Y i ω‖} :=
      measure_union_le _ _
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hiX hiY
    _ = ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

/-- If `Xᵢ = O_p(rᵢ)` and `cᵢ → 0` deterministically, then `cᵢ • Xᵢ = o_p(rᵢ)`. -/
theorem IsBigOP.smul_tendsto_zero [NormedSpace ℝ E] {X : ι → Ω → E} {r c : ι → ℝ}
    (hX : IsBigOP μ X l r) (hc : Tendsto c l (𝓝 0)) :
    IsLittleOP μ (fun i ω ↦ c i • X i ω) l r := by
  intro δ hδ
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  by_cases hε_top : ε = ∞
  · exact Eventually.of_forall fun _ ↦ hε_top ▸ le_top
  have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
  obtain ⟨M, hM, hFM⟩ := hX ε.toReal hε_pos
  have hc_ev : ∀ᶠ i in l, |c i| < δ / M := by
    have h_abs : Tendsto (fun i ↦ |c i|) l (𝓝 0) := by simpa using hc.abs
    have := h_abs.eventually (Iio_mem_nhds (div_pos hδ hM))
    filter_upwards [this] with i hi using hi
  filter_upwards [hFM, hc_ev] with i hiM hic
  have hsub : {ω | δ * |r i| < ‖c i • X i ω‖} ⊆ {ω | M * |r i| < ‖X i ω‖} := by
    intro ω hω
    simp only [mem_ofPred_eq, norm_smul, Real.norm_eq_abs] at hω ⊢
    by_contra hle
    push Not at hle
    have h1 : |c i| * ‖X i ω‖ ≤ |c i| * (M * |r i|) :=
      mul_le_mul_of_nonneg_left hle (abs_nonneg _)
    have h2 : |c i| * M ≤ δ := (le_div_iff₀ hM).mp hic.le
    have h3 : |c i| * (M * |r i|) ≤ δ * |r i| := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
    linarith
  exact (measure_mono hsub).trans (by simpa [ENNReal.ofReal_toReal hε_top] using hiM)

/-- If `Xᵢ = O_p(rᵢ)` and `Yᵢ = o_p(sᵢ)` (with `Y` scalar-valued), then `Yᵢ • Xᵢ = o_p(rᵢ * sᵢ)`. -/
theorem IsBigOP.smul_isLittleOP [NormedSpace ℝ E] {X : ι → Ω → E} {Y : ι → Ω → ℝ}
    {r s : ι → ℝ} (hX : IsBigOP μ X l r) (hY : IsLittleOP μ Y l s) :
    IsLittleOP μ (fun i ω ↦ Y i ω • X i ω) l (fun i ↦ r i * s i) := by
  intro δ hδ
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  by_cases hε_top : ε = ∞
  · exact Eventually.of_forall fun _ ↦ hε_top ▸ le_top
  have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
  obtain ⟨M, hM, hFM⟩ := hX (ε.toReal / 2) (half_pos hε_pos)
  have hFY := (hY (δ / M) (div_pos hδ hM)).eventually
    (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hε_pos)))
  filter_upwards [hFM, hFY] with i hiM hiY
  have hsub : {ω | δ * |r i * s i| < ‖Y i ω • X i ω‖} ⊆
      {ω | M * |r i| < ‖X i ω‖} ∪ {ω | (δ / M) * |s i| < ‖Y i ω‖} := by
    intro ω hω
    simp only [mem_union, mem_ofPred_eq, norm_smul, Real.norm_eq_abs, abs_mul] at hω ⊢
    by_contra hnot
    push Not at hnot
    have hmul : |Y i ω| * ‖X i ω‖ ≤ ((δ / M) * |s i|) * (M * |r i|) :=
      mul_le_mul hnot.2 hnot.1 (norm_nonneg _) (by positivity)
    have hsimp : ((δ / M) * |s i|) * (M * |r i|) = δ * (|r i| * |s i|) := by
      field_simp
    linarith
  calc μ {ω | δ * |r i * s i| < ‖Y i ω • X i ω‖}
    _ ≤ μ ({ω | M * |r i| < ‖X i ω‖} ∪ {ω | (δ / M) * |s i| < ‖Y i ω‖}) := measure_mono hsub
    _ ≤ μ {ω | M * |r i| < ‖X i ω‖} + μ {ω | (δ / M) * |s i| < ‖Y i ω‖} :=
      measure_union_le _ _
    _ ≤ ENNReal.ofReal (ε.toReal / 2) + ENNReal.ofReal (ε.toReal / 2) := add_le_add hiM hiY.le
    _ = ε := by
      rw [← ENNReal.ofReal_add (half_pos hε_pos).le (half_pos hε_pos).le, add_halves,
        ENNReal.ofReal_toReal hε_top]

/-- Scalar-product specialization: `O_p(r) * o_p(s) = o_p(r * s)`. -/
theorem IsBigOP.mul_isLittleOP {X Y : ι → Ω → ℝ} {r s : ι → ℝ}
    (hX : IsBigOP μ X l r) (hY : IsLittleOP μ Y l s) :
    IsLittleOP μ (fun i ω ↦ X i ω * Y i ω) l (fun i ↦ r i * s i) := by
  simpa [mul_comm] using hX.smul_isLittleOP hY

/-- If `Xᵢ = O_p(rᵢ)` and `Yᵢ = O_p(sᵢ)` (with `Y` scalar-valued),
then `Yᵢ • Xᵢ = O_p(rᵢ * sᵢ)`. -/
theorem IsBigOP.smul_isBigOP [NormedSpace ℝ E] {X : ι → Ω → E} {Y : ι → Ω → ℝ}
    {r s : ι → ℝ} (hX : IsBigOP μ X l r) (hY : IsBigOP μ Y l s) :
    IsBigOP μ (fun i ω ↦ Y i ω • X i ω) l (fun i ↦ r i * s i) := by
  intro ε hε
  obtain ⟨MX, hMX, hFX⟩ := hX (ε / 2) (half_pos hε)
  obtain ⟨MY, hMY, hFY⟩ := hY (ε / 2) (half_pos hε)
  refine ⟨MX * MY, mul_pos hMX hMY, ?_⟩
  filter_upwards [hFX, hFY] with i hiX hiY
  have hsub : {ω | (MX * MY) * |r i * s i| < ‖Y i ω • X i ω‖} ⊆
      {ω | MX * |r i| < ‖X i ω‖} ∪ {ω | MY * |s i| < ‖Y i ω‖} := by
    intro ω hω
    simp only [mem_union, mem_ofPred_eq, norm_smul, Real.norm_eq_abs, abs_mul] at hω ⊢
    by_contra hnot
    push Not at hnot
    have hmul : |Y i ω| * ‖X i ω‖ ≤ (MY * |s i|) * (MX * |r i|) :=
      mul_le_mul hnot.2 hnot.1 (norm_nonneg _) (by positivity)
    have hsimp : (MY * |s i|) * (MX * |r i|) = (MX * MY) * (|r i| * |s i|) := by ring
    linarith
  calc μ {ω | (MX * MY) * |r i * s i| < ‖Y i ω • X i ω‖}
    _ ≤ μ ({ω | MX * |r i| < ‖X i ω‖} ∪ {ω | MY * |s i| < ‖Y i ω‖}) :=
      measure_mono hsub
    _ ≤ μ {ω | MX * |r i| < ‖X i ω‖} + μ {ω | MY * |s i| < ‖Y i ω‖} :=
      measure_union_le _ _
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hiX hiY
    _ = ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

/-- Scalar-product specialization: `O_p(r) * O_p(s) = O_p(r * s)`. -/
theorem IsBigOP.mul_isBigOP {X Y : ι → Ω → ℝ} {r s : ι → ℝ}
    (hX : IsBigOP μ X l r) (hY : IsBigOP μ Y l s) :
    IsBigOP μ (fun i ω ↦ X i ω * Y i ω) l (fun i ↦ r i * s i) := by
  simpa [mul_comm] using hX.smul_isBigOP hY

/-- Scaling characterization of `O_p(r)`: if `rᵢ ≠ 0` eventually, then `Xᵢ = O_p(rᵢ)` iff
`(rᵢ)⁻¹ • Xᵢ = O_p(1)`. -/
theorem isBigOP_iff_inv_smul [NormedSpace ℝ E]
    {X : ι → Ω → E} {r : ι → ℝ} (hr : ∀ᶠ i in l, r i ≠ 0) :
    IsBigOP μ X l r ↔ IsBigOP μ (fun i ω ↦ (r i)⁻¹ • X i ω) l (fun _ ↦ 1) := by
  constructor <;> intro h ε hε
  · obtain ⟨M, hM, hFM⟩ := h ε hε
    refine ⟨M, hM, ?_⟩
    filter_upwards [hr, hFM] with i hi hPi
    have hset :
        {ω | M * |(1 : ℝ)| < ‖(r i)⁻¹ • X i ω‖} = {ω | M * |r i| < ‖X i ω‖} := by
      ext ω
      simp only [mem_ofPred_eq, abs_one, mul_one, norm_smul, Real.norm_eq_abs, abs_inv]
      rw [inv_mul_eq_div, lt_div_iff₀ (abs_pos.mpr hi)]
    rwa [hset]
  · obtain ⟨M, hM, hFM⟩ := h ε hε
    refine ⟨M, hM, ?_⟩
    filter_upwards [hr, hFM] with i hi hPi
    have hset :
        {ω | M * |r i| < ‖X i ω‖} = {ω | M * |(1 : ℝ)| < ‖(r i)⁻¹ • X i ω‖} := by
      ext ω
      simp only [mem_ofPred_eq, abs_one, mul_one, norm_smul, Real.norm_eq_abs, abs_inv]
      rw [inv_mul_eq_div, lt_div_iff₀ (abs_pos.mpr hi)]
    rwa [hset]

/-- Almost sure convergence to `0` along a countably generated filter on a finite measure space
implies `o_p(1)`. -/
theorem IsLittleOP.of_tendsto_ae [IsFiniteMeasure μ] [l.IsCountablyGenerated]
    {X : ι → Ω → E} (hX : ∀ i, AEStronglyMeasurable (X i) μ)
    (hXZ : ∀ᵐ ω ∂μ, Tendsto (fun i ↦ X i ω) l (𝓝 0)) :
    IsLittleOP μ X l (fun _ ↦ 1) := by
  rw [isLittleOP_one_iff_tendstoInMeasure]
  intro ε hε
  refine tendsto_iff_seq_tendsto.2 fun u hu ↦ ?_
  exact MeasureTheory.tendstoInMeasure_of_tendsto_ae (fun n ↦ hX (u n))
    (hXZ.mono fun ω hω ↦ hω.comp hu) ε hε

/-- Convergence to `0` in `L²` (mean square) implies `o_p(1)` along any filter on any measure
space (by Markov's inequality). -/
theorem IsLittleOP.of_tendsto_l2 {X : ι → Ω → E}
    (hX : ∀ i, MemLp (X i) 2 μ)
    (hlim : Tendsto (fun i ↦ ∫ ω, ‖X i ω‖ ^ 2 ∂μ) l (𝓝 0)) :
    IsLittleOP μ X l (fun _ ↦ 1) := by
  rw [isLittleOP_one_iff_tendstoInMeasure, tendstoInMeasure_iff_norm]
  intro ε hε
  have hbound :
      Tendsto (fun i ↦ ENNReal.ofReal ((∫ ω, ‖X i ω‖ ^ 2 ∂μ) / ε ^ 2))
        l (𝓝 0) := by
    simpa only [zero_div, ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal (hlim.div_const (ε ^ 2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
    (fun _ ↦ bot_le) fun i ↦ ?_
  have h_mem : MemLp (fun ω ↦ ‖X i ω‖) 2 μ :=
    (hX i).congr_eNorm (hX i).aestronglyMeasurable.norm (.of_forall fun _ ↦ by simp)
  have h_int : Integrable (fun ω ↦ ‖X i ω‖ ^ 2) μ := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using
      h_mem.integrable_norm_pow two_ne_zero
  have h_markov := (h_int.div_const (ε ^ 2)).measure_le_integral
    (.of_forall fun _ ↦ by positivity) (f := fun ω ↦ ‖X i ω‖ ^ 2 / ε ^ 2)
    (s := {ω | ε ≤ ‖X i ω - (0 : Ω → E) ω‖}) fun ω hω ↦ by
      simp only [mem_ofPred_eq, Pi.zero_apply, sub_zero] at hω
      exact (one_le_div (sq_pos_of_pos hε)).2 (pow_le_pow_left₀ hε.le hω 2)
  simpa only [integral_div] using h_markov

/-- **Tightness from convergence in distribution**:
If `Xᵢ → Z` in distribution in any seminormed space `E`, then `Xᵢ = O_p(1)`. -/
theorem IsBigOP.of_tendstoInDistribution {Ω' : Type*} [MeasurableSpace Ω']
    {μ' : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    [MeasurableSpace E] [BorelSpace E] {X : ι → Ω → E} {Z : Ω' → E}
    (h : TendstoInDistribution X l Z (fun _ ↦ μ) μ') :
    IsBigOP μ X l (fun _ ↦ 1) := by
  intro ε hε
  have hZnorm : AEMeasurable (fun ω ↦ ‖Z ω‖) μ' :=
    continuous_norm.measurable.comp_aemeasurable h.aemeasurable_limit
  -- By continuity of the probability measure μ' from above, μ' {‖Z‖ > k} → 0 as k → ∞.
  have h_inter : (⋂ k : ℕ, {ω : Ω' | (k : ℝ) < ‖Z ω‖}) = ∅ := by
    ext ω
    simp only [mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall, not_lt]
    exact exists_nat_ge ‖Z ω‖
  have h_tendsto_zero : Tendsto (fun k : ℕ ↦ μ' {ω : Ω' | (k : ℝ) < ‖Z ω‖}) atTop (𝓝 0) := by
    rw [← measure_empty (μ := μ'), ← h_inter]
    refine tendsto_measure_iInter_atTop
      (fun k ↦ nullMeasurableSet_lt aemeasurable_const hZnorm)
      (fun k m hkm ω hω ↦ by
        change (m : ℝ) < ‖Z ω‖ at hω
        change (k : ℝ) < ‖Z ω‖
        exact lt_of_le_of_lt (Nat.cast_le.mpr hkm) hω)
      ⟨0, measure_ne_top _ _⟩
  have h_ev := h_tendsto_zero.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hε)))
  obtain ⟨K, hK⟩ := (Filter.eventually_atTop.mp h_ev)
  have hK0 : μ' {ω : Ω' | (K : ℝ) < ‖Z ω‖} < ENNReal.ofReal (ε / 2) := hK K le_rfl
  -- Construct a bounded continuous ramp f : E → ℝ with 1_{‖x‖ > K + 1} ≤ f(x) ≤ 1_{‖x‖ > K}.
  let f : BoundedContinuousFunction E ℝ :=
    BoundedContinuousFunction.mkOfBound
      ⟨fun x ↦ max 0 (min 1 (‖x‖ - (K : ℝ))), by fun_prop⟩
      1
      (fun x y ↦ by
        change dist (max (0 : ℝ) (min 1 (‖x‖ - (K : ℝ))))
          (max (0 : ℝ) (min 1 (‖y‖ - (K : ℝ)))) ≤ 1
        rw [Real.dist_eq, abs_le]
        have hx0 : 0 ≤ max (0 : ℝ) (min 1 (‖x‖ - (K : ℝ))) := le_max_left _ _
        have hx1 : max (0 : ℝ) (min 1 (‖x‖ - (K : ℝ))) ≤ 1 := max_le zero_le_one (min_le_left _ _)
        have hy0 : 0 ≤ max (0 : ℝ) (min 1 (‖y‖ - (K : ℝ))) := le_max_left _ _
        have hy1 : max (0 : ℝ) (min 1 (‖y‖ - (K : ℝ))) ≤ 1 := max_le zero_le_one (min_le_left _ _)
        constructor <;> linarith)
  have hf_nonneg : ∀ x, 0 ≤ f x := fun x ↦ le_max_left _ _
  have hf_le_one : ∀ x, f x ≤ 1 := fun x ↦ max_le zero_le_one (min_le_left _ _)
  have hf_ge_ind : ∀ x, (K + 1 : ℝ) < ‖x‖ → 1 ≤ f x := by
    intro x hx
    change 1 ≤ max 0 (min 1 (‖x‖ - (K : ℝ)))
    exact le_max_of_le_right (le_min le_rfl (by linarith))
  have hf_le_ind : ∀ x, f x ≤ Set.indicator {x : E | (K : ℝ) < ‖x‖} (fun _ ↦ (1 : ℝ)) x := by
    intro x
    rw [Set.indicator_apply]
    split_ifs with hx
    · exact hf_le_one x
    · have hx' : ‖x‖ ≤ (K : ℝ) := not_lt.mp (show ¬((K : ℝ) < ‖x‖) from hx)
      change max 0 (min 1 (‖x‖ - (K : ℝ))) ≤ 0
      exact max_le le_rfl (min_le_of_right_le (by linarith))
  -- Upper bound on ∫ f(Z) dμ' < ε / 2
  have h_int_Z_lt : ∫ ω, f (Z ω) ∂μ' < ε / 2 := by
    have h_int_fZ : Integrable (fun ω ↦ f (Z ω)) μ' :=
      Integrable.of_bound
        (f.continuous.measurable.comp_aemeasurable h.aemeasurable_limit).aestronglyMeasurable
        1 (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hf_nonneg _)]
          exact hf_le_one _)
    have h_meas_set : NullMeasurableSet {ω : Ω' | (K : ℝ) < ‖Z ω‖} μ' :=
      nullMeasurableSet_lt aemeasurable_const hZnorm
    have h_int_ind : Integrable
        (Set.indicator {ω : Ω' | (K : ℝ) < ‖Z ω‖} (fun _ ↦ (1 : ℝ))) μ' :=
      (integrable_const (1 : ℝ)).indicator₀ h_meas_set
    have h_le1 : ∫ ω, f (Z ω) ∂μ' ≤
        ∫ ω, Set.indicator {ω : Ω' | (K : ℝ) < ‖Z ω‖} (fun _ ↦ (1 : ℝ)) ω ∂μ' :=
      integral_mono h_int_fZ h_int_ind fun ω ↦ by
        simpa [Set.indicator_apply] using hf_le_ind (Z ω)
    have h_eq_real : ∫ ω, Set.indicator {ω : Ω' | (K : ℝ) < ‖Z ω‖} (fun _ ↦ (1 : ℝ)) ω ∂μ' =
        μ'.real {ω : Ω' | (K : ℝ) < ‖Z ω‖} := by
      rw [integral_indicator₀ h_meas_set, setIntegral_const, smul_eq_mul, mul_one]
    have h_real_lt : μ'.real {ω : Ω' | (K : ℝ) < ‖Z ω‖} < ε / 2 := by
      rw [measureReal_def]
      have hlt := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hK0
      exact hlt.trans_eq (ENNReal.toReal_ofReal (half_pos hε).le)
    exact h_le1.trans_lt (h_eq_real ▸ h_real_lt)
  -- By convergence in distribution, ∫ f(Xᵢ) dμ → ∫ f(Z) dμ', so eventually < ε.
  have h_tendsto_f : Tendsto (fun i ↦ ∫ ω, f (X i ω) ∂μ) l (𝓝 (∫ ω, f (Z ω) ∂μ')) :=
    (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
      h.forall_aemeasurable h.aemeasurable_limit).mp h f
  refine ⟨(K : ℝ) + 1, by positivity, ?_⟩
  have h_ev_int := h_tendsto_f.eventually (Iio_mem_nhds (h_int_Z_lt.trans (half_lt_self hε)))
  filter_upwards [h_ev_int] with i hi
  -- Bound μ {‖Xᵢ‖ > K + 1} ≤ ENNReal.ofReal (∫ f(Xᵢ) dμ) ≤ ENNReal.ofReal ε
  have hXnorm : AEMeasurable (fun ω ↦ ‖X i ω‖) μ :=
    continuous_norm.measurable.comp_aemeasurable (h.forall_aemeasurable i)
  have h_int_fX : Integrable (fun ω ↦ f (X i ω)) μ :=
    Integrable.of_bound
      (f.continuous.measurable.comp_aemeasurable (h.forall_aemeasurable i)).aestronglyMeasurable
      1 (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hf_nonneg _)]
        exact hf_le_one _)
  have h_meas_i : NullMeasurableSet {ω : Ω | (K + 1 : ℝ) < ‖X i ω‖} μ :=
    nullMeasurableSet_lt aemeasurable_const hXnorm
  have h_real_le : μ.real {ω : Ω | (K + 1 : ℝ) < ‖X i ω‖} ≤ ∫ ω, f (X i ω) ∂μ := by
    have h_ind_le : ∫ ω, Set.indicator {ω : Ω | (K + 1 : ℝ) < ‖X i ω‖} (fun _ ↦ (1 : ℝ)) ω ∂μ ≤
        ∫ ω, f (X i ω) ∂μ :=
      integral_mono ((integrable_const (1 : ℝ)).indicator₀ h_meas_i) h_int_fX fun ω ↦ by
        rw [Set.indicator_apply]
        split_ifs with hω
        · exact hf_ge_ind (X i ω) hω
        · exact hf_nonneg _
    have h_ind_eq : ∫ ω, Set.indicator {ω : Ω | (K + 1 : ℝ) < ‖X i ω‖} (fun _ ↦ (1 : ℝ)) ω ∂μ =
        μ.real {ω : Ω | (K + 1 : ℝ) < ‖X i ω‖} := by
      rw [integral_indicator₀ h_meas_i, setIntegral_const, smul_eq_mul, mul_one]
    exact h_ind_eq ▸ h_ind_le
  have h_real_lt : μ.real {ω : Ω | ((K : ℝ) + 1) * |(1 : ℝ)| < ‖X i ω‖} ≤ ε := by
    simpa only [abs_one, mul_one] using h_real_le.trans hi.le
  rw [← MeasureTheory.ofReal_measureReal (s := {ω : Ω | ((K : ℝ) + 1) * |(1 : ℝ)| < ‖X i ω‖})]
  exact ENNReal.ofReal_le_ofReal h_real_lt

end BasicAPI

section Indexed

/-- `IsLittleOPIndexed μ X l r` states `Xᵢ = o_p(rᵢ)` across `ι`-indexed probability spaces
`(Ωᵢ, μᵢ)` along filter `l`: for every `δ > 0`, `μᵢ {ω | δ * |r i| < ‖X i ω‖} → 0`. -/
def IsLittleOPIndexed {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {E : Type*} [SeminormedAddCommGroup E] (μ : ∀ i, Measure (Ω i))
    (X : ∀ i, Ω i → E) (l : Filter ι) (r : ι → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → Tendsto (fun i ↦ μ i {ω | δ * |r i| < ‖X i ω‖}) l (𝓝 0)

/-- `IsBigOPIndexed μ X l r` states `Xᵢ = O_p(rᵢ)` across `ι`-indexed probability spaces
`(Ωᵢ, μᵢ)` along filter `l`: for every `ε > 0`, `∃ M > 0` such that eventually
`μᵢ {ω | M * |r i| < ‖X i ω‖} ≤ ENNReal.ofReal ε`. -/
def IsBigOPIndexed {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {E : Type*} [SeminormedAddCommGroup E] (μ : ∀ i, Measure (Ω i))
    (X : ∀ i, Ω i → E) (l : Filter ι) (r : ι → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧
    ∀ᶠ i in l, μ i {ω | M * |r i| < ‖X i ω‖} ≤ ENNReal.ofReal ε

/-- Indexed-space scaling: if `Xᵢ = O_p(rᵢ)` across `(Ωᵢ, μᵢ)` and `cᵢ → 0`, then
`cᵢ • Xᵢ = o_p(rᵢ)`. -/
theorem IsBigOPIndexed.smul_tendsto_zero {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : ∀ i, Measure (Ω i)} {X : ∀ i, Ω i → E} {r c : ι → ℝ} {l : Filter ι}
    (hX : IsBigOPIndexed μ X l r) (hc : Tendsto c l (𝓝 0)) :
    IsLittleOPIndexed μ (fun i ω ↦ c i • X i ω) l r := by
  intro δ hδ
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  by_cases hε_top : ε = ∞
  · exact Eventually.of_forall fun _ ↦ hε_top ▸ le_top
  have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
  obtain ⟨M, hM, hFM⟩ := hX ε.toReal hε_pos
  have hc_ev : ∀ᶠ i in l, |c i| < δ / M := by
    have h_abs : Tendsto (fun i ↦ |c i|) l (𝓝 0) := by simpa using hc.abs
    have := h_abs.eventually (Iio_mem_nhds (div_pos hδ hM))
    filter_upwards [this] with i hi using hi
  filter_upwards [hFM, hc_ev] with i hiM hic
  have hsub : {ω | δ * |r i| < ‖c i • X i ω‖} ⊆ {ω | M * |r i| < ‖X i ω‖} := by
    intro ω hω
    simp only [mem_ofPred_eq, norm_smul, Real.norm_eq_abs] at hω ⊢
    by_contra hle
    push Not at hle
    have h1 : |c i| * ‖X i ω‖ ≤ |c i| * (M * |r i|) :=
      mul_le_mul_of_nonneg_left hle (abs_nonneg _)
    have h2 : |c i| * M ≤ δ := (le_div_iff₀ hM).mp hic.le
    have h3 : |c i| * (M * |r i|) ≤ δ * |r i| := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
    linarith
  exact (measure_mono hsub).trans (by simpa [ENNReal.ofReal_toReal hε_top] using hiM)

/-- **Indexed-Space Tightness from Convergence in Distribution**:
if `Xᵢ → Z` in distribution across `(Ωᵢ, μᵢ)`, then `Xᵢ = O_p(1)`. -/
theorem IsBigOPIndexed.of_tendstoInDistribution {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {Ω' E : Type*} [MeasurableSpace Ω']
    [SeminormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {μ : ∀ i, Measure (Ω i)} {μ' : Measure Ω'}
    [∀ i, IsProbabilityMeasure (μ i)] [IsProbabilityMeasure μ']
    {l : Filter ι} {X : ∀ i, Ω i → E} {Z : Ω' → E}
    (h : TendstoInDistribution X l Z μ μ') :
    IsBigOPIndexed μ X l (fun _ ↦ 1) := by
  intro ε hε
  have hZnorm : AEMeasurable (fun ω ↦ ‖Z ω‖) μ' :=
    continuous_norm.measurable.comp_aemeasurable h.aemeasurable_limit
  have h_inter : (⋂ k : ℕ, {ω : Ω' | (k : ℝ) < ‖Z ω‖}) = ∅ := by
    ext ω
    simp only [mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall, not_lt]
    exact exists_nat_ge ‖Z ω‖
  have h_tendsto_zero : Tendsto (fun k : ℕ ↦ μ' {ω : Ω' | (k : ℝ) < ‖Z ω‖}) atTop (𝓝 0) := by
    rw [← measure_empty (μ := μ'), ← h_inter]
    refine tendsto_measure_iInter_atTop
      (fun k ↦ nullMeasurableSet_lt aemeasurable_const hZnorm)
      (fun k m hkm ω hω ↦ by
        change (m : ℝ) < ‖Z ω‖ at hω
        change (k : ℝ) < ‖Z ω‖
        exact lt_of_le_of_lt (Nat.cast_le.mpr hkm) hω)
      ⟨0, measure_ne_top _ _⟩
  have h_ev := h_tendsto_zero.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hε)))
  obtain ⟨K, hK⟩ := (Filter.eventually_atTop.mp h_ev)
  have hK0 : μ' {ω : Ω' | (K : ℝ) < ‖Z ω‖} < ENNReal.ofReal (ε / 2) := hK K le_rfl
  let f : BoundedContinuousFunction E ℝ :=
    BoundedContinuousFunction.mkOfBound
      ⟨fun x ↦ max 0 (min 1 (‖x‖ - (K : ℝ))), by fun_prop⟩
      1
      (fun x y ↦ by
        change dist (max (0 : ℝ) (min 1 (‖x‖ - (K : ℝ))))
          (max (0 : ℝ) (min 1 (‖y‖ - (K : ℝ)))) ≤ 1
        rw [Real.dist_eq, abs_le]
        have hx0 : 0 ≤ max (0 : ℝ) (min 1 (‖x‖ - (K : ℝ))) := le_max_left _ _
        have hx1 : max (0 : ℝ) (min 1 (‖x‖ - (K : ℝ))) ≤ 1 := max_le zero_le_one (min_le_left _ _)
        have hy0 : 0 ≤ max (0 : ℝ) (min 1 (‖y‖ - (K : ℝ))) := le_max_left _ _
        have hy1 : max (0 : ℝ) (min 1 (‖y‖ - (K : ℝ))) ≤ 1 := max_le zero_le_one (min_le_left _ _)
        constructor <;> linarith)
  have hf_nonneg : ∀ x, 0 ≤ f x := fun x ↦ le_max_left _ _
  have hf_le_one : ∀ x, f x ≤ 1 := fun x ↦ max_le zero_le_one (min_le_left _ _)
  have hf_ge_ind : ∀ x, (K + 1 : ℝ) < ‖x‖ → 1 ≤ f x := by
    intro x hx
    change 1 ≤ max 0 (min 1 (‖x‖ - (K : ℝ)))
    exact le_max_of_le_right (le_min le_rfl (by linarith))
  have hf_le_ind : ∀ x, f x ≤ Set.indicator {x : E | (K : ℝ) < ‖x‖} (fun _ ↦ (1 : ℝ)) x := by
    intro x
    rw [Set.indicator_apply]
    split_ifs with hx
    · exact hf_le_one x
    · have hx' : ‖x‖ ≤ (K : ℝ) := not_lt.mp (show ¬((K : ℝ) < ‖x‖) from hx)
      change max 0 (min 1 (‖x‖ - (K : ℝ))) ≤ 0
      exact max_le le_rfl (min_le_of_right_le (by linarith))
  have h_int_Z_lt : ∫ ω, f (Z ω) ∂μ' < ε / 2 := by
    have h_int_fZ : Integrable (fun ω ↦ f (Z ω)) μ' :=
      Integrable.of_bound
        (f.continuous.measurable.comp_aemeasurable h.aemeasurable_limit).aestronglyMeasurable
        1 (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hf_nonneg _)]
          exact hf_le_one _)
    have h_meas_set : NullMeasurableSet {ω : Ω' | (K : ℝ) < ‖Z ω‖} μ' :=
      nullMeasurableSet_lt aemeasurable_const hZnorm
    have h_int_ind : Integrable
        (Set.indicator {ω : Ω' | (K : ℝ) < ‖Z ω‖} (fun _ ↦ (1 : ℝ))) μ' :=
      (integrable_const (1 : ℝ)).indicator₀ h_meas_set
    have h_le1 : ∫ ω, f (Z ω) ∂μ' ≤
        ∫ ω, Set.indicator {ω : Ω' | (K : ℝ) < ‖Z ω‖} (fun _ ↦ (1 : ℝ)) ω ∂μ' :=
      integral_mono h_int_fZ h_int_ind fun ω ↦ by
        simpa [Set.indicator_apply] using hf_le_ind (Z ω)
    have h_eq_real : ∫ ω, Set.indicator {ω : Ω' | (K : ℝ) < ‖Z ω‖} (fun _ ↦ (1 : ℝ)) ω ∂μ' =
        μ'.real {ω : Ω' | (K : ℝ) < ‖Z ω‖} := by
      rw [integral_indicator₀ h_meas_set, setIntegral_const, smul_eq_mul, mul_one]
    have h_real_lt : μ'.real {ω : Ω' | (K : ℝ) < ‖Z ω‖} < ε / 2 := by
      rw [measureReal_def]
      have hlt := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hK0
      exact hlt.trans_eq (ENNReal.toReal_ofReal (half_pos hε).le)
    exact h_le1.trans_lt (h_eq_real ▸ h_real_lt)
  have h_tendsto_f : Tendsto (fun i ↦ ∫ ω, f (X i ω) ∂μ i) l (𝓝 (∫ ω, f (Z ω) ∂μ')) :=
    (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
      h.forall_aemeasurable h.aemeasurable_limit).mp h f
  refine ⟨(K : ℝ) + 1, by positivity, ?_⟩
  have h_ev_int := h_tendsto_f.eventually (Iio_mem_nhds (h_int_Z_lt.trans (half_lt_self hε)))
  filter_upwards [h_ev_int] with i hi
  have hXnorm : AEMeasurable (fun ω ↦ ‖X i ω‖) (μ i) :=
    continuous_norm.measurable.comp_aemeasurable (h.forall_aemeasurable i)
  have h_int_fX : Integrable (fun ω ↦ f (X i ω)) (μ i) :=
    Integrable.of_bound
      (f.continuous.measurable.comp_aemeasurable (h.forall_aemeasurable i)).aestronglyMeasurable
      1 (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hf_nonneg _)]
        exact hf_le_one _)
  have h_meas_i : NullMeasurableSet {ω : Ω i | (K + 1 : ℝ) < ‖X i ω‖} (μ i) :=
    nullMeasurableSet_lt aemeasurable_const hXnorm
  have h_real_le : (μ i).real {ω : Ω i | (K + 1 : ℝ) < ‖X i ω‖} ≤ ∫ ω, f (X i ω) ∂μ i := by
    have h_ind_le :
        ∫ ω, Set.indicator {ω : Ω i | (K + 1 : ℝ) < ‖X i ω‖} (fun _ ↦ (1 : ℝ)) ω ∂μ i ≤
          ∫ ω, f (X i ω) ∂μ i :=
      integral_mono ((integrable_const (1 : ℝ)).indicator₀ h_meas_i) h_int_fX fun ω ↦ by
        rw [Set.indicator_apply]
        split_ifs with hω
        · exact hf_ge_ind (X i ω) hω
        · exact hf_nonneg _
    have h_ind_eq :
        ∫ ω, Set.indicator {ω : Ω i | (K + 1 : ℝ) < ‖X i ω‖} (fun _ ↦ (1 : ℝ)) ω ∂μ i =
          (μ i).real {ω : Ω i | (K + 1 : ℝ) < ‖X i ω‖} := by
      rw [integral_indicator₀ h_meas_i, setIntegral_const, smul_eq_mul, mul_one]
    exact h_ind_eq ▸ h_ind_le
  have h_real_lt : (μ i).real {ω : Ω i | ((K : ℝ) + 1) * |(1 : ℝ)| < ‖X i ω‖} ≤ ε := by
    simpa only [abs_one, mul_one] using h_real_le.trans hi.le
  rw [← MeasureTheory.ofReal_measureReal
    (s := {ω : Ω i | ((K : ℝ) + 1) * |(1 : ℝ)| < ‖X i ω‖})]
  exact ENNReal.ofReal_le_ofReal h_real_lt

end Indexed

end AllOfStatistics
