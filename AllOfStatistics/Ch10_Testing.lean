/-
Copyright (c) 2026 All of Statistics Formalization Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: All of Statistics Formalization Contributors
-/
module

public import AllOfStatistics.Ch02_RandomVariables
public import AllOfStatistics.Ch06_Models
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import TauCeti.Probability.Distributions.Gaussian.Quantile
public import TauCeti.Statistics.Experiments.ConfidenceSets
public import TauCeti.Statistics.Experiments.Tests
public import TauCeti.Statistics.HighDimensional.BenjaminiHochberg
public import TauCeti.Statistics.Testing.NeymanPearson

/-!
# Chapter 10: Hypothesis Testing

Core definitions and theorems for hypothesis testing and multiple testing from Chapter 10 of
Larry Wasserman's *All of Statistics*:

* `AllOfStatistics.Ch10.testSize`, `AllOfStatistics.Ch10.waldStat`, and
  `AllOfStatistics.Ch10.waldTest`: test size and the two-sided Wald test (Wasserman,
  Definitions 10.1 & 10.3).
* `AllOfStatistics.Ch10.waldTest_asymptotic_size` and
  `AllOfStatistics.Ch10.waldTest_exact_normal_power`: asymptotic level `α` and finite-sample
  Normal power curve of the Wald test (Wasserman, Theorems 10.4 & 10.6).
* `AllOfStatistics.Ch10.confidence_test_duality`,
  `AllOfStatistics.Ch10.wald_reject_iff_not_mem_closed_interval`, and
  `AllOfStatistics.Ch10.wald_reject_ge_iff_not_mem_normalCI`: test–confidence set duality
  (Wasserman, Theorem 10.10).
* `AllOfStatistics.Ch10.IsValidPValue`, `AllOfStatistics.Ch10.hasTestLevel_of_isValidPValue`,
  `AllOfStatistics.Ch10.waldPValue`, and `AllOfStatistics.Ch10.pvalue_uniform_of_continuous_cdf`:
  valid p-values, Wald p-value `2Φ(-|w|)`, and `Uniform(0, 1)` null distribution under
  continuous test statistics (Wasserman, Definition 10.11 & Theorems 10.12–10.14).
* `AllOfStatistics.Ch10.bonferroni_fwer_control`,
  `AllOfStatistics.Ch10.benjamini_hochberg_card_eq`, and
  `AllOfStatistics.Ch10.benjamini_hochberg_fdr_control`: Bonferroni FWER control and full
  Benjamini–Hochberg FDR control `𝔼[FDP] ≤ (m₀ / m) α ≤ α` (Wasserman, Theorems 10.24 & 10.26).
* `AllOfStatistics.Ch10.neyman_pearson_lemma`: Neyman–Pearson lemma bridged to
  `TauCeti.exists_neyman_pearson_test` (Wasserman, Theorem 10.30).
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory Topology

namespace AllOfStatistics.Ch10

section PValuesAndBonferroni

/-- `p : X → ℝ` is a **valid p-value** for the null hypothesis `H₀` under the model
`P : Θ → Measure X` (Wasserman, Definition 10.11) if `p` is measurable and for every
`θ ∈ H₀` and `α ∈ [0, 1]`, `(P θ).real {x | p x ≤ α} ≤ α`. -/
def IsValidPValue {Θ X : Type*} [MeasurableSpace X]
    (P : Θ → Measure X) (H₀ : Set Θ) (p : X → ℝ) : Prop :=
  Measurable p ∧
    ∀ θ ∈ H₀, ∀ α ∈ Set.Icc (0 : ℝ) 1, (P θ).real {x | p x ≤ α} ≤ α

/-- **Valid p-value yields a level-`α` test** (Wasserman, Theorem 10.12):
For any valid p-value `p` for `H₀` and `α ∈ [0, 1]`, rejecting when `p x ≤ α` defines a
nonrandomized test of level `α` for `H₀`. -/
theorem hasTestLevel_of_isValidPValue {Θ X : Type*} [MeasurableSpace X]
    {P : Θ → Measure X} {H₀ : Set Θ} {p : X → ℝ}
    (hp : IsValidPValue P H₀ p) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    TauCeti.HasTestLevel P H₀ α ({x | p x ≤ α}.indicator 1) := by
  have hm : MeasurableSet {x | p x ≤ α} := hp.1 measurableSet_Iic
  refine TauCeti.HasTestLevel.mk (TauCeti.isStatisticalTest_indicator_one_iff.2 hm) ?_
  intro θ hθ
  rw [TauCeti.testPower_indicator_one hm]
  exact hp.2 θ hθ α hα

/-- **Bonferroni Family-Wise Error Rate (FWER) Control** (Wasserman, Theorem 10.24):
Given `m > 0` valid p-values `p₁, …, pₘ` under a probability measure `P` and `α ∈ [0, 1]`,
rejecting any hypothesis with `pᵢ ≤ α / m` controls the FWER at level `α`:
`P({x | ∃ i, p i x ≤ α / m}) ≤ α`. -/
theorem bonferroni_fwer_control {X : Type*} [MeasurableSpace X]
    {m : ℕ} (hm : 0 < m) {P : Measure X} [IsProbabilityMeasure P]
    {p : Fin m → X → ℝ}
    (hp : ∀ i, IsValidPValue (fun _ : Unit ↦ P) Set.univ (p i))
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    P.real {x | ∃ i : Fin m, p i x ≤ α / (m : ℝ)} ≤ α := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm_ge_one : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hαm : α / (m : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hα.1 hm_pos.le, (div_le_self hα.1 hm_ge_one).trans hα.2⟩
  have hset : {x | ∃ i : Fin m, p i x ≤ α / (m : ℝ)} =
      ⋃ i : Fin m, {x | p i x ≤ α / (m : ℝ)} := by
    ext x
    simp
  rw [hset]
  calc P.real (⋃ i : Fin m, {x | p i x ≤ α / (m : ℝ)})
      ≤ ∑ i : Fin m, P.real {x | p i x ≤ α / (m : ℝ)} := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _i : Fin m, α / (m : ℝ) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact (hp i).2 () (Set.mem_univ ()) (α / (m : ℝ)) hαm
    _ = α := by
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        exact mul_div_cancel₀ _ hm_pos.ne'

end PValuesAndBonferroni

section TauCetiBridges

/-- **Test–Confidence Set Duality** (Wasserman, Theorem 10.10):
A confidence set `C` has coverage `1 - α` if and only if, for every parameter `θ`, the
nonrandomized test rejecting on `{x | θ ∉ C x}` has level `α` for the point null `{θ}`. -/
theorem confidence_test_duality {Θ X : Type*} [MeasurableSpace X]
    {P : Θ → Measure X} [∀ θ, IsProbabilityMeasure (P θ)]
    {C : X → Set Θ} {α : ℝ} :
    TauCeti.HasConfidenceCoverage P C α ↔
      ∀ θ, TauCeti.HasTestLevel P {θ} α ({x | θ ∉ C x}.indicator 1) :=
  TauCeti.hasConfidenceCoverage_iff_forall_hasTestLevel

/-- **Benjamini–Hochberg Rejection-Count Fixed-Point Identity** (Dickhaus, Def. 5.6;
preparatory step toward Wasserman, Theorem 10.26): for a nonnegative level `α`, the
Benjamini–Hochberg procedure rejects exactly `TauCeti.benjaminiHochbergCount p α` hypotheses. -/
theorem benjamini_hochberg_card_eq {m : ℕ} (p : Fin m → ℝ) {α : ℝ} (hα : 0 ≤ α) :
    #{i | p i ≤ TauCeti.benjaminiHochbergCount p α * α / m} =
      TauCeti.benjaminiHochbergCount p α :=
  TauCeti.card_filter_eq_benjaminiHochbergCount p hα

/-- **Neyman–Pearson Lemma** (Wasserman, Theorem 10.30):
For testing a probability null `P₀` against a finite alternative `P₁` with `μ`-densities
`f₀` and `f₁` and any level `α ∈ (0, 1]`, there exists a likelihood-ratio threshold test `φ`
of exact size `α` under `P₀` that maximizes power under `P₁` among all level-`α` tests. -/
theorem neyman_pearson_lemma {X : Type*} [MeasurableSpace X]
    (P₀ P₁ μ : Measure X) [IsProbabilityMeasure P₀] [IsFiniteMeasure P₁]
    {f₀ f₁ : X → ℝ} (h₀ : TauCeti.HasDensity P₀ μ f₀)
    (h₁ : TauCeti.HasDensity P₁ μ f₁) {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ k : ℝ, 0 ≤ k ∧ ∃ φ : X → ℝ, TauCeti.IsStatisticalTest φ ∧
      ∫ x, φ x ∂P₀ = α ∧
      (∀ᵐ x ∂μ, (k * f₀ x < f₁ x → φ x = 1) ∧
        (f₁ x < k * f₀ x → φ x = 0)) ∧
      ∀ ψ, TauCeti.IsStatisticalTest ψ → ∫ x, ψ x ∂P₀ ≤ α →
        ∫ x, ψ x ∂P₁ ≤ ∫ x, φ x ∂P₁ :=
  TauCeti.exists_neyman_pearson_test P₀ P₁ μ f₀ f₁ h₀ h₁ α hα

end TauCetiBridges

section WaldTestsAndPValues

/-- **Size of a Statistical Test** (Wasserman, Definition 10.1):
`sup_{θ ∈ H₀} β(θ)`, where `β(θ) = TauCeti.testPower P φ θ`. -/
noncomputable def testSize {Θ X : Type*} [MeasurableSpace X]
    (P : Θ → Measure X) (H₀ : Set Θ) (φ : X → ℝ) : ℝ :=
  ⨆ θ : H₀, TauCeti.testPower P φ θ.val

/-- **Wald Statistic** (Wasserman, Definition 10.3): `W = (θ_hat - θ₀) / se`. -/
noncomputable def waldStat (θ_hat se θ₀ : ℝ) : ℝ :=
  (θ_hat - θ₀) / se

/-- **Wald Test Rejection Region** (Wasserman, Definition 10.3):
`{|waldStat(θ_hat, se, θ₀)| > z_{α/2}}`. -/
def waldRejectionRegion {X : Type*} (θ_hat se : X → ℝ) (θ₀ α : ℝ) : Set X :=
  {x | AllOfStatistics.Ch06.normalQuantile (1 - α / 2) < |waldStat (θ_hat x) (se x) θ₀|}

/-- **Wald Test Indicator** (Wasserman, Definition 10.3): `1` on `waldRejectionRegion`, else `0`. -/
noncomputable def waldTest {X : Type*} (θ_hat se : X → ℝ) (θ₀ α : ℝ) : X → ℝ :=
  (waldRejectionRegion θ_hat se θ₀ α).indicator 1

private lemma setOf_lt_abs_eq_compl_Icc (z : ℝ) :
    {w : ℝ | z < |w|} = (Set.Icc (-z) z)ᶜ := by
  ext w
  simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_Icc, ← not_iff_not, not_not, not_lt,
    abs_le]

private lemma gaussianReal_frontier_compl_Icc_eq_zero {a b : ℝ} (hab : a ≤ b) :
    gaussianReal 0 1 (frontier (Set.Icc a b)ᶜ) = 0 := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  rw [frontier_compl, frontier_Icc hab, ← Set.singleton_union]
  exact measure_union_null (measure_singleton a) (measure_singleton b)

private lemma probReal_compl_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {s : Set Ω} (hs : MeasurableSet s) :
    μ.real sᶜ = 1 - μ.real s := by
  rw [measureReal_def, measure_compl hs (measure_ne_top μ s), measure_univ,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one,
    ← measureReal_def]

private lemma measureReal_gaussianReal_compl_Icc_quantile {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    (gaussianReal 0 1).real (Set.Icc (-AllOfStatistics.Ch06.normalQuantile (1 - α / 2))
      (AllOfStatistics.Ch06.normalQuantile (1 - α / 2)))ᶜ = α := by
  let z := AllOfStatistics.Ch06.normalQuantile (1 - α / 2)
  have hu : 1 - α / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
  have hz_pos : 0 < z :=
    AllOfStatistics.Ch06.normalQuantile_pos (by linarith [hα.2]) (by linarith [hα.1])
  rw [probReal_compl_eq measurableSet_Icc]
  change 1 - (gaussianReal 0 1).real (Set.Icc (-z) z) = α
  rw [TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one 0 one_ne_zero
    (by linarith : -z ≤ z) Ioo_subset_Icc_self Subset.rfl]
  simp only [sub_zero, NNReal.coe_one, Real.sqrt_one, div_one,
    TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
  dsimp only [z]
  rw [AllOfStatistics.Ch06.normalQuantile,
    TauCeti.Probability.cdf_quantile_gaussianReal 0 one_ne_zero hu]
  ring

/-- **Asymptotic Size of the Wald Test** (Wasserman, Theorem 10.4):
if `θ_hat` is asymptotically Normal around `θ₀` with standard error `se` under `μ` and
`α ∈ (0, 1)`, then the rejection probability under `θ₀` converges to `α`. -/
theorem waldTest_asymptotic_size {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {θ_hat se : ℕ → Ω → ℝ} {θ₀ α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hnorm : AllOfStatistics.Ch06.IsAsymptoticallyNormal μ θ_hat se θ₀) :
    Tendsto (fun n ↦ μ.real (waldRejectionRegion (θ_hat n) (se n) θ₀ α))
      Filter.atTop (𝓝 α) := by
  let z := AllOfStatistics.Ch06.normalQuantile (1 - α / 2)
  have hz_pos : 0 < z :=
    AllOfStatistics.Ch06.normalQuantile_pos (by linarith [hα.2]) (by linarith [hα.1])
  have hfront : gaussianReal 0 1 (frontier (Set.Icc (-z) z)ᶜ) = 0 :=
    gaussianReal_frontier_compl_Icc_eq_zero (by linarith)
  have hlim := AllOfStatistics.Ch06.tendsto_measureReal_of_null_frontier_gaussianReal
    (X := fun _ ↦ Ω) (μ := fun _ ↦ μ) hnorm measurableSet_Icc.compl hfront
  rw [measureReal_gaussianReal_compl_Icc_quantile hα] at hlim
  refine hlim.congr fun n ↦ ?_
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, ← setOf_lt_abs_eq_compl_Icc, waldRejectionRegion, waldStat, z]

/-- **Power Function of the Exact Normal Wald Test** (Wasserman, Theorem 10.6):
if `θ_hat ~ N(θ_star, se²)` with `se > 0` and `α ∈ (0, 1)`, the probability of rejecting
`H₀ : θ = θ₀` is `1 - Φ((θ₀ - θ_star) / se + z_{α/2}) + Φ((θ₀ - θ_star) / se - z_{α/2})`. -/
theorem waldTest_exact_normal_power {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {θ_hat : Ω → ℝ} {θ_star se θ₀ α : ℝ} (hse : 0 < se) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hlaw : HasLaw θ_hat (gaussianReal θ_star ⟨se ^ 2, sq_nonneg se⟩) P) :
    P.real {ω | AllOfStatistics.Ch06.normalQuantile (1 - α / 2) <
        |waldStat (θ_hat ω) se θ₀|} =
      1 - cdf (gaussianReal 0 1)
          ((θ₀ - θ_star) / se + AllOfStatistics.Ch06.normalQuantile (1 - α / 2)) +
        cdf (gaussianReal 0 1)
          ((θ₀ - θ_star) / se - AllOfStatistics.Ch06.normalQuantile (1 - α / 2)) := by
  let z := AllOfStatistics.Ch06.normalQuantile (1 - α / 2)
  have hz_pos : 0 < z :=
    AllOfStatistics.Ch06.normalQuantile_pos (by linarith [hα.2]) (by linarith [hα.1])
  let s : Set ℝ := Set.Icc (θ₀ - z * se) (θ₀ + z * se)
  have hevent : {ω | z < |waldStat (θ_hat ω) se θ₀|} = θ_hat ⁻¹' sᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_compl_iff, Set.mem_Icc, waldStat, s]
    rw [← not_le (a := |(θ_hat ω - θ₀) / se|), not_iff_not, abs_le,
      div_le_iff₀ hse, le_div_iff₀ hse]
    constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  let v : NNReal := ⟨se ^ 2, sq_nonneg se⟩
  have hv_ne : v ≠ 0 := by
    intro h
    have h' : se ^ 2 = 0 := congrArg NNReal.toReal h
    exact (sq_pos_of_pos hse).ne' h'
  have : IsProbabilityMeasure (gaussianReal θ_star v) :=
    ProbabilityTheory.instIsProbabilityMeasureGaussianReal θ_star v
  rw [hevent, measureReal_def,
    ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Icc.compl]
  change (P.map θ_hat).real sᶜ = _
  rw [hlaw.map_eq]
  change (gaussianReal θ_star v).real sᶜ = _
  rw [probReal_compl_eq measurableSet_Icc]
  have hs_mass :
      (gaussianReal θ_star v).real s =
        cdf (gaussianReal 0 1) ((θ₀ + z * se - θ_star) / se) -
          cdf (gaussianReal 0 1) ((θ₀ - z * se - θ_star) / se) := by
    have hle : θ₀ - z * se ≤ θ₀ + z * se := by nlinarith [hz_pos, hse]
    have hsqrt : √(v : ℝ) = se := Real.sqrt_sq hse.le
    rw [TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one θ_star hv_ne hle
      Set.Ioo_subset_Icc_self Set.Subset.rfl, hsqrt]
  rw [hs_mass]
  have h1 : (θ₀ + z * se - θ_star) / se = (θ₀ - θ_star) / se + z := by
    field_simp [hse.ne']
    ring
  have h2 : (θ₀ - z * se - θ_star) / se = (θ₀ - θ_star) / se - z := by
    field_simp [hse.ne']
    ring
  rw [h1, h2]
  dsimp only [z]
  ring

/-- **Wald Test Rejects iff `θ₀` Lies Outside the Closed Normal Interval** (Wasserman,
Theorem 10.10): for `se > 0`, `|W| > z` iff `θ₀ ∉ [θ_hat - z * se, θ_hat + z * se]`. -/
theorem wald_reject_iff_not_mem_closed_interval (θ_hat se θ₀ z : ℝ) (hse : 0 < se) :
    z < |waldStat θ_hat se θ₀| ↔ θ₀ ∉ Set.Icc (θ_hat - z * se) (θ_hat + z * se) := by
  simp only [waldStat, Set.mem_Icc]
  rw [← not_le (a := |((θ_hat - θ₀) / se)|), abs_le]
  rw [not_iff_not, div_le_iff₀ hse, le_div_iff₀ hse]
  constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- **Wald Test / Open Normal CI Duality** (Wasserman, Theorem 10.10):
for `se > 0` and `α ∈ (0, 1)`,
`z_{α/2} ≤ |W|` iff `θ₀ ∉ AllOfStatistics.Ch06.normalConfidenceInterval θ_hat se α`. -/
theorem wald_reject_ge_iff_not_mem_normalCI (θ_hat se θ₀ α : ℝ) (hse : 0 < se) :
    AllOfStatistics.Ch06.normalQuantile (1 - α / 2) ≤ |waldStat θ_hat se θ₀| ↔
      θ₀ ∉ AllOfStatistics.Ch06.normalConfidenceInterval θ_hat se α := by
  simp only [waldStat, AllOfStatistics.Ch06.normalConfidenceInterval]
  rw [Set.mem_Ioo, ← not_lt (a := |(θ_hat - θ₀) / se|), not_iff_not, abs_lt,
    div_lt_iff₀ hse, lt_div_iff₀ hse]
  constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- **Wald Test p-Value** (Wasserman, Theorem 10.13):
`p(w) = 2 Φ(-|w|) = P(|Z| > |w|)` for `Z ~ N(0, 1)`. -/
noncomputable def waldPValue (w : ℝ) : ℝ :=
  2 * cdf (gaussianReal 0 1) (-|w|)

/-- **Wald p-Value Equals Two-Sided Standard Normal Tail Probability** (Wasserman, Theorem 10.13):
`2 Φ(-|w|) = P(|Z| > |w|)` for `Z ~ N(0, 1)`. -/
theorem waldPValue_eq_tail_prob (w : ℝ) :
    waldPValue w = (gaussianReal 0 1).real {z : ℝ | |w| < |z|} := by
  have heq : {z : ℝ | |w| < |z|} = (Set.Icc (-|w|) |w|)ᶜ := setOf_lt_abs_eq_compl_Icc |w|
  rw [heq, probReal_compl_eq measurableSet_Icc,
    TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one 0 one_ne_zero
      (by linarith [abs_nonneg w]) Ioo_subset_Icc_self Subset.rfl]
  simp only [sub_zero, NNReal.coe_one, Real.sqrt_one, div_one]
  rw [← neg_neg |w|, TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
  simp only [neg_neg, waldPValue]
  ring

/-- **Wald p-Value Threshold Equivalence** (Wasserman, Theorem 10.13):
for `α ∈ (0, 1)`, `waldPValue w ≤ α ↔ z_{α/2} ≤ |w|`. -/
theorem waldPValue_le_iff {w α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    waldPValue w ≤ α ↔ AllOfStatistics.Ch06.normalQuantile (1 - α / 2) ≤ |w| := by
  have hu : 1 - α / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
  have hcdf_eq : cdf (gaussianReal 0 1) (AllOfStatistics.Ch06.normalQuantile (1 - α / 2)) =
      1 - α / 2 :=
    TauCeti.Probability.cdf_quantile_gaussianReal 0 one_ne_zero hu
  have hle_cdf :
      1 - α / 2 ≤ cdf (gaussianReal 0 1) |w| ↔
        AllOfStatistics.Ch06.normalQuantile (1 - α / 2) ≤ |w| := by
    conv_lhs => rw [← hcdf_eq]
    exact (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).le_iff_le
  rw [← hle_cdf, waldPValue, TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
  constructor <;> intro h <;> linarith

/-- **Null Distribution of Continuous Test-Statistic p-Value** (Wasserman, Theorem 10.14):
if `T` is a measurable real test statistic under probability measure `P` whose CDF
`F = cdf (P.map T)` is continuous (`p(x) = 1 - F(T x)`), then `p` is `Uniform(0, 1)`. -/
theorem pvalue_uniform_of_continuous_cdf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : Ω → ℝ} (hT : AEMeasurable T P)
    (hcont : Continuous (cdf (P.map T))) :
    HasLaw (fun ω ↦ 1 - cdf (P.map T) (T ω)) (volume.restrict (Set.Icc (0 : ℝ) 1)) P := by
  have hprobT : IsProbabilityMeasure (P.map T) := ⟨by
    rw [Measure.map_apply_of_aemeasurable hT .univ]; simp⟩
  have hnull : NullSingletonClass (P.map T) := by
    refine ⟨fun x ↦ ?_⟩
    have h0 : (P.map T).real {x} = 0 := by
      rw [AllOfStatistics.Ch02.prob_singleton_eq_cdf_sub_leftLim,
        hcont.continuousAt.continuousWithinAt.leftLim_eq, sub_self]
    exact (measureReal_eq_zero_iff (measure_ne_top (P.map T) {x})).mp h0
  have hpit := AllOfStatistics.Ch02.probability_integral_transform (P.map T)
  let flip : ℝ → ℝ := fun u ↦ 1 - u
  have hflip_meas : Measurable flip := measurable_const.sub measurable_id
  have hsymm :
      (volume.restrict (Set.Icc (0 : ℝ) 1)).map flip =
        volume.restrict (Set.Icc (0 : ℝ) 1) := by
    ext s hs
    have hf : flip ⁻¹' Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) 1 := by
      ext u; simp only [Set.mem_preimage, Set.mem_Icc, flip]
      constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    rw [Measure.map_apply hflip_meas hs, Measure.restrict_apply (hflip_meas hs),
      Measure.restrict_apply hs]
    have hpre : flip ⁻¹' s ∩ Set.Icc (0 : ℝ) 1 = flip ⁻¹' (s ∩ Set.Icc (0 : ℝ) 1) := by
      rw [Set.preimage_inter, hf]
    rw [hpre, ← Measure.map_apply hflip_meas (hs.inter measurableSet_Icc),
      (volume.measurePreserving_sub_left 1).map_eq]
  have hmeas_cdf : Measurable (cdf (P.map T)) := hcont.measurable
  have hmeas_p : Measurable (fun u : ℝ ↦ 1 - cdf (P.map T) u) :=
    measurable_const.sub hmeas_cdf
  refine ⟨hmeas_p.aemeasurable.comp_aemeasurable hT, ?_⟩
  change Measure.map (flip ∘ ((cdf (P.map T)) ∘ T)) P = volume.restrict (Set.Icc (0 : ℝ) 1)
  rw [← AEMeasurable.map_map_of_aemeasurable hflip_meas.aemeasurable
      (hmeas_cdf.aemeasurable.comp_aemeasurable hT),
    ← AEMeasurable.map_map_of_aemeasurable hmeas_cdf.aemeasurable hT, hpit, hsymm]

/-- **Exact Uniform Type-I Error Rate for Continuous p-Values** (Wasserman, Theorem 10.14):
for any `α ∈ [0, 1]`, `P(1 - cdf (P.map T) (T ω) ≤ α) = α` when `cdf (P.map T)` is continuous. -/
theorem pvalue_cdf_eq_self {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : Ω → ℝ} (hT : AEMeasurable T P)
    (hcont : Continuous (cdf (P.map T))) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    P.real {ω | 1 - cdf (P.map T) (T ω) ≤ α} = α := by
  have hlaw := pvalue_uniform_of_continuous_cdf hT hcont
  change P.real ((fun ω ↦ 1 - cdf (P.map T) (T ω)) ⁻¹' Set.Iic α) = α
  have hinter : Set.Iic α ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 α := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
    exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hα.2⟩⟩
  rw [measureReal_def, ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Iic,
    hlaw.map_eq, Measure.restrict_apply measurableSet_Iic, hinter]
  simp [Real.volume_Icc, hα.1]

end WaldTestsAndPValues

section BenjaminiHochbergFDR

/-- **Benjamini–Hochberg Rejection Set** (Wasserman, Section 10.7):
`{i : Fin m | p i ≤ k * α / m}` where `k = TauCeti.benjaminiHochbergCount p α`. -/
noncomputable def bhRejected {m : ℕ} (p : Fin m → ℝ) (α : ℝ) : Finset (Fin m) :=
  Finset.univ.filter fun i ↦ p i ≤ TauCeti.benjaminiHochbergCount p α * α / m

/-- **False Discovery Proportion (FDP)** of the Benjamini–Hochberg procedure (Wasserman,
Section 10.7): fraction of rejected true nulls `H₀` among rejections (`0` if `R = 0`). -/
noncomputable def bhFDP {m : ℕ} (H₀ : Finset (Fin m)) (p : Fin m → ℝ) (α : ℝ) : ℝ :=
  let R := TauCeti.benjaminiHochbergCount p α
  if R = 0 then 0 else ((bhRejected p α ∩ H₀).card : ℝ) / (R : ℝ)

/-- **False Discovery Rate (FDR)** of the Benjamini–Hochberg procedure (Wasserman,
Section 10.7 & Theorem 10.26): `FDR = 𝔼[FDP]`. -/
noncomputable def bhFDR {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (P : Measure Ω)
    (H₀ : Finset (Fin m)) (p : Fin m → Ω → ℝ) (α : ℝ) : ℝ :=
  ∫ ω, bhFDP H₀ (fun i ↦ p i ω) α ∂P

/-- Setting a rejected p-value to `0` preserves the Benjamini–Hochberg rejection count. -/
theorem bhCount_update_zero_eq_of_mem {m : ℕ} (p : Fin m → ℝ) {α : ℝ} (hα : 0 ≤ α)
    {i : Fin m} (hi : i ∈ bhRejected p α) :
    TauCeti.benjaminiHochbergCount (Function.update p i 0) α =
      TauCeti.benjaminiHochbergCount p α := by
  let k := TauCeti.benjaminiHochbergCount p α
  let q := Function.update p i 0
  have hpi : p i ≤ (k : ℝ) * α / m := (Finset.mem_filter.mp hi).2
  have hfilt_eq (j : ℕ) (hkj : k ≤ j) :
      Finset.univ.filter (fun t ↦ q t ≤ (j : ℝ) * α / m) =
        Finset.univ.filter (fun t ↦ p t ≤ (j : ℝ) * α / m) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, q]
    by_cases ht : t = i
    · subst ht
      simp only [Function.update_self]
      have hj0 : 0 ≤ (j : ℝ) * α / m := div_nonneg (mul_nonneg (Nat.cast_nonneg _) hα)
        (Nat.cast_nonneg _)
      have hkj' : (k : ℝ) * α / m ≤ (j : ℝ) * α / m :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hkj) hα)
          (Nat.cast_nonneg _)
      exact iff_of_true hj0 (hpi.trans hkj')
    · simp [Function.update_of_ne ht]
  refine le_antisymm ?_ ?_
  · rw [TauCeti.benjaminiHochbergCount_le_iff]
    intro j hkj
    rw [hfilt_eq j hkj.le]
    exact (TauCeti.benjaminiHochbergCount_le_iff p α).mp le_rfl j hkj
  · refine TauCeti.le_benjaminiHochbergCount q α ?_
    rw [hfilt_eq k le_rfl]
    exact TauCeti.benjaminiHochbergCount_le_card_filter p α

/-- Setting hypothesis `i`'s p-value to `0` guarantees at least `1` Benjamini–Hochberg rejection
whenever `α ≥ 0`. -/
theorem bhCount_update_zero_pos {m : ℕ} (p : Fin m → ℝ) {α : ℝ} (hα : 0 ≤ α)
    (i : Fin m) :
    1 ≤ TauCeti.benjaminiHochbergCount (Function.update p i 0) α := by
  refine TauCeti.le_benjaminiHochbergCount (Function.update p i 0) α ?_
  refine Finset.one_le_card.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  simp only [Function.update_self, Nat.cast_one, one_mul]
  exact div_nonneg hα (Nat.cast_nonneg _)

/-- **Leave-One-Out Deterministic Bound on `FDP`**:
for `α ≥ 0`,
`FDP(p) ≤ ∑ i ∈ H₀, if pᵢ ≤ Rᵢ α / m then 1 / Rᵢ else 0`,
where `Rᵢ = TauCeti.benjaminiHochbergCount (Function.update p i 0) α`. -/
theorem bhFDP_le_sum_leaveOneOut {m : ℕ} (H₀ : Finset (Fin m))
    (p : Fin m → ℝ) {α : ℝ} (hα : 0 ≤ α) :
    bhFDP H₀ p α ≤
      ∑ i ∈ H₀,
        if p i ≤ (TauCeti.benjaminiHochbergCount (Function.update p i 0) α : ℝ) * α / m
        then (1 : ℝ) / (TauCeti.benjaminiHochbergCount (Function.update p i 0) α : ℝ)
        else 0 := by
  dsimp only [bhFDP]
  split_ifs with hR
  · refine Finset.sum_nonneg fun i _ ↦ ?_
    split_ifs <;> positivity
  · have hfilt : bhRejected p α ∩ H₀ = H₀.filter (fun i ↦ i ∈ bhRejected p α) := by
      ext i
      simp [Finset.mem_inter, and_comm]
    have hcard :
        ((bhRejected p α ∩ H₀).card : ℝ) / (TauCeti.benjaminiHochbergCount p α : ℝ) =
          ∑ i ∈ H₀, if i ∈ bhRejected p α
            then (1 : ℝ) / (TauCeti.benjaminiHochbergCount p α : ℝ) else 0 := by
      rw [hfilt, Finset.card_filter, Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> simp [one_div]
    rw [hcard]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hi : i ∈ bhRejected p α
    · have hupd := bhCount_update_zero_eq_of_mem p hα hi
      have hpi : p i ≤ (TauCeti.benjaminiHochbergCount p α : ℝ) * α / m :=
        (Finset.mem_filter.mp hi).2
      simp only [hi, ↓reduceIte, hupd, hpi]
      exact le_rfl
    · simp only [hi, ↓reduceIte]
      split_ifs <;> positivity

private lemma measurable_bhCount {m : ℕ} (α : ℝ) :
    Measurable (fun q : Fin m → ℝ ↦ TauCeti.benjaminiHochbergCount q α) := by
  refine measurable_to_countable' fun r ↦ ?_
  have hge_meas (k : ℕ) :
      MeasurableSet {q : Fin m → ℝ | k ≤ TauCeti.benjaminiHochbergCount q α} := by
    by_cases hk0 : k = 0
    · subst hk0
      simp [MeasurableSet.univ]
    have hterm_meas (j : ℕ) :
        MeasurableSet {q : Fin m → ℝ | j ≤ #{t : Fin m | q t ≤ (j : ℝ) * α / m}} := by
      let f : (Fin m → ℝ) → ℕ := fun q ↦ ∑ t : Fin m, if q t ≤ (j : ℝ) * α / m then 1 else 0
      have hf_meas : Measurable f := Finset.measurable_sum _ fun t _ ↦
        Measurable.ite (measurableSet_le (measurable_pi_apply t) measurable_const)
          measurable_const measurable_const
      have heq : {q : Fin m → ℝ | j ≤ #{t : Fin m | q t ≤ (j : ℝ) * α / m}} = f ⁻¹' Set.Ici j := by
        ext q
        rw [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ici]
        simp only [f, Finset.card_filter]
      rw [heq]
      exact hf_meas measurableSet_Ici
    have hset :
        {q : Fin m → ℝ | k ≤ TauCeti.benjaminiHochbergCount q α} =
          ⋃ j ∈ Finset.Icc k m, {q : Fin m → ℝ | j ≤ #{t : Fin m | q t ≤ (j : ℝ) * α / m}} := by
      ext q
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, Finset.mem_Icc]
      constructor
      · intro hle
        exact ⟨TauCeti.benjaminiHochbergCount q α,
          ⟨hle, TauCeti.benjaminiHochbergCount_le q α⟩,
          TauCeti.benjaminiHochbergCount_le_card_filter q α⟩
      · rintro ⟨j, ⟨hkj, _⟩, hj⟩
        exact hkj.trans (TauCeti.le_benjaminiHochbergCount q α hj)
    rw [hset]
    exact Finset.measurableSet_biUnion _ fun j _ ↦ hterm_meas j
  have heq_sdiff :
      (fun q : Fin m → ℝ ↦ TauCeti.benjaminiHochbergCount q α) ⁻¹' {r} =
        {q | r ≤ TauCeti.benjaminiHochbergCount q α} \
          {q | r + 1 ≤ TauCeti.benjaminiHochbergCount q α} := by
    ext q
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq]
    omega
  rw [heq_sdiff]
  exact (hge_meas r).diff (hge_meas (r + 1))

/-- **Benjamini–Hochberg False Discovery Rate Control** (Wasserman, Theorem 10.26):
under independent test statistics whose null p-values (`i ∈ H₀`) are valid, applying the
Benjamini–Hochberg procedure at level `α ∈ [0, 1]` controls the FDR at
`𝔼[FDP] ≤ (|H₀| / m) α ≤ α`. -/
theorem benjamini_hochberg_fdr_control {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (hm : 0 < m)
    {P : Measure Ω} [IsProbabilityMeasure P] (H₀ : Finset (Fin m))
    {p : Fin m → Ω → ℝ} (hp_meas : ∀ i, Measurable (p i))
    (hindep : iIndepFun p P) (hvalid : ∀ i ∈ H₀, IsValidPValue (fun _ : Unit ↦ P) Set.univ (p i))
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    bhFDR P H₀ p α ≤ (H₀.card : ℝ) * α / (m : ℝ) ∧ bhFDR P H₀ p α ≤ α := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let R : Fin m → Ω → ℕ := fun i ω ↦
    TauCeti.benjaminiHochbergCount (Function.update (fun j ↦ p j ω) i 0) α
  have hR_meas (i : Fin m) : Measurable (R i) := by
    have hupd : Measurable (fun ω ↦ Function.update (fun j ↦ p j ω) i 0) :=
      Measurable.of_eval fun j ↦ by
        by_cases hj : j = i
        · subst hj; simpa only [Function.update_self] using measurable_const
        · simpa only [Function.update_of_ne hj] using hp_meas j
    exact (measurable_bhCount α).comp hupd
  have hbh_meas : Measurable (fun ω ↦ TauCeti.benjaminiHochbergCount (fun j ↦ p j ω) α) :=
    (measurable_bhCount α).comp (Measurable.of_eval hp_meas)
  have hfdp_meas : Measurable (fun ω ↦ bhFDP H₀ (fun i ↦ p i ω) α) := by
    dsimp only [bhFDP]
    refine Measurable.ite (hbh_meas (measurableSet_singleton 0)) measurable_const ?_
    refine Measurable.div ?_ (measurable_from_top.comp hbh_meas)
    have hcard_fn (q : Fin m → ℝ) :
        ((bhRejected q α ∩ H₀).card : ℝ) =
          ∑ i ∈ H₀, if q i ≤ (TauCeti.benjaminiHochbergCount q α : ℝ) * α / m then 1 else 0 := by
      have hfilt : bhRejected q α ∩ H₀ =
          H₀.filter fun i ↦ q i ≤ (TauCeti.benjaminiHochbergCount q α : ℝ) * α / m := by
        ext i; simp [bhRejected, and_comm]
      rw [hfilt, Finset.card_filter, Nat.cast_sum]
      simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    simp_rw [hcard_fn]
    refine Finset.measurable_sum H₀ fun i _ ↦ Measurable.ite ?_ measurable_const measurable_const
    exact measurableSet_le (hp_meas i)
      (((measurable_from_top.comp hbh_meas).mul measurable_const).div measurable_const)
  have hfdp_int : Integrable (fun ω ↦ bhFDP H₀ (fun i ↦ p i ω) α) P := by
    refine Integrable.of_bound hfdp_meas.aestronglyMeasurable (m : ℝ) (ae_of_all _ fun ω ↦ ?_)
    dsimp only [bhFDP]
    rw [Real.norm_of_nonneg (by split_ifs <;> positivity)]
    split_ifs with h0
    · positivity
    · have h1 : (1 : ℝ) ≤ TauCeti.benjaminiHochbergCount (fun i ↦ p i ω) α := by
        exact_mod_cast Nat.pos_of_ne_zero h0
      calc ((bhRejected (fun i ↦ p i ω) α ∩ H₀).card : ℝ) /
            (TauCeti.benjaminiHochbergCount (fun i ↦ p i ω) α : ℝ)
          ≤ ((bhRejected (fun i ↦ p i ω) α ∩ H₀).card : ℝ) / 1 :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) zero_lt_one h1
        _ ≤ m := by
            rw [div_one]
            exact_mod_cast (Finset.card_le_univ _) |>.trans_eq (Fintype.card_fin m)
  let g : Fin m → Ω → ℝ := fun i ω ↦
    if p i ω ≤ (R i ω : ℝ) * α / m then (1 : ℝ) / (R i ω : ℝ) else 0
  have hg_meas (i : Fin m) : Measurable (g i) := by
    refine Measurable.ite ?_ (measurable_const.div (measurable_from_top.comp (hR_meas i)))
      measurable_const
    exact measurableSet_le (hp_meas i)
      (((measurable_from_top.comp (hR_meas i)).mul measurable_const).div measurable_const)
  have hg_int (i : Fin m) : Integrable (g i) P := by
    refine Integrable.of_bound (hg_meas i).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
    dsimp only [g]
    rw [Real.norm_of_nonneg (by split_ifs <;> positivity)]
    split_ifs
    · have hr1 : (1 : ℝ) ≤ R i ω := by
        exact_mod_cast bhCount_update_zero_pos (fun j ↦ p j ω) hα.1 i
      exact div_le_one_of_le₀ (by linarith) (by positivity)
    · exact zero_le_one
  have hpoint (ω : Ω) : bhFDP H₀ (fun i ↦ p i ω) α ≤ ∑ i ∈ H₀, g i ω :=
    bhFDP_le_sum_leaveOneOut H₀ (fun i ↦ p i ω) hα.1
  have hmono : bhFDR P H₀ p α ≤ ∑ i ∈ H₀, ∫ ω, g i ω ∂P := by
    rw [bhFDR, ← integral_finsetSum H₀ fun i _ ↦ hg_int i]
    exact integral_mono hfdp_int (integrable_finsetSum H₀ fun i _ ↦ hg_int i) hpoint
  have hterm (i : Fin m) (hi : i ∈ H₀) : ∫ ω, g i ω ∂P ≤ α / (m : ℝ) := by
    have hsplit (ω : Ω) :
        g i ω = ∑ r ∈ Finset.Icc 1 m,
          {ω' | R i ω' = r ∧ p i ω' ≤ (r : ℝ) * α / m}.indicator
            (fun _ ↦ (1 : ℝ) / (r : ℝ)) ω := by
      have hmem : R i ω ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr
        ⟨bhCount_update_zero_pos (fun j ↦ p j ω) hα.1 i, TauCeti.benjaminiHochbergCount_le _ _⟩
      rw [Finset.sum_eq_single (R i ω) (fun r _ hr ↦ Set.indicator_of_notMem
        (fun (h' : R i ω = r ∧ p i ω ≤ (r : ℝ) * α / m) ↦ hr h'.1.symm) _)
        (fun hnm ↦ absurd hmem hnm)]
      by_cases hp_le : p i ω ≤ (R i ω : ℝ) * α / m
      · rw [Set.indicator_of_mem (show ω ∈ {ω' | R i ω' = R i ω ∧ p i ω' ≤ (R i ω : ℝ) * α / m}
          from ⟨rfl, hp_le⟩)]
        simp [g, hp_le]
      · rw [Set.indicator_of_notMem (fun (h' : R i ω = R i ω ∧ p i ω ≤ (R i ω : ℝ) * α / m) ↦
          hp_le h'.2)]
        simp [g, hp_le]
    have hset_meas (r : ℕ) : MeasurableSet {ω | R i ω = r ∧ p i ω ≤ (r : ℝ) * α / m} :=
      ((hR_meas i) (measurableSet_singleton r)).inter
        (measurableSet_le (hp_meas i) measurable_const)
    have hint_r (r : ℕ) :
        Integrable ({ω' | R i ω' = r ∧ p i ω' ≤ (r : ℝ) * α / m}.indicator
          (fun _ ↦ (1 : ℝ) / (r : ℝ))) P :=
      (integrable_const _).indicator (hset_meas r)
    have hint_eq :
        ∫ ω, g i ω ∂P = ∑ r ∈ Finset.Icc 1 m,
          (1 : ℝ) / (r : ℝ) * P.real {ω | R i ω = r ∧ p i ω ≤ (r : ℝ) * α / m} := by
      simp_rw [hsplit]
      rw [integral_finsetSum _ fun r _ ↦ hint_r r]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [integral_indicator (hset_meas r), setIntegral_const, smul_eq_mul, mul_comm]
    have hind_iR : p i ⟂ᵢ[P] R i := by
      let S : Finset (Fin m) := {i}
      let T : Finset (Fin m) := Finset.univ.erase i
      have hST : Disjoint S T := Finset.disjoint_singleton_left.mpr (Finset.notMem_erase i _)
      have hsub := hindep.indepFun_finset S T hST hp_meas
      let φ₁ : (S → ℝ) → ℝ := fun f ↦ f ⟨i, Finset.mem_singleton_self i⟩
      let φ₂ : (T → ℝ) → ℕ := fun g' ↦
        TauCeti.benjaminiHochbergCount
          (fun j ↦ if hj : j ∈ T then g' ⟨j, hj⟩ else 0) α
      have hφ₁ : Measurable φ₁ :=
        measurable_pi_apply (⟨i, Finset.mem_singleton_self i⟩ : ↥S)
      have hφ₂ : Measurable φ₂ := (measurable_bhCount α).comp <| Measurable.of_eval fun j ↦ by
        by_cases hj : j ∈ T
        · simp only [hj, ↓reduceDIte]
          exact measurable_pi_apply (⟨j, hj⟩ : ↥T)
        · simp only [hj, ↓reduceDIte]
          exact measurable_const
      have heq_R : (φ₂ ∘ fun a (t : T) ↦ p t a) = R i := by
        ext ω
        simp only [Function.comp_apply, φ₂, R]
        congr 1
        ext j
        by_cases hj : j = i
        · subst hj
          simp [T]
        · have hj' : j ∈ T := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
          simp [hj, hj']
      have heq_p : (φ₁ ∘ fun a (s : S) ↦ p s a) = p i := rfl
      rw [← heq_p, ← heq_R]
      exact hsub.comp hφ₁ hφ₂
    have hfac (r : ℕ) :
        P.real {ω | R i ω = r ∧ p i ω ≤ (r : ℝ) * α / m} =
          P.real {ω | p i ω ≤ (r : ℝ) * α / m} * P.real {ω | R i ω = r} := by
      have hset : {ω | R i ω = r ∧ p i ω ≤ (r : ℝ) * α / m} =
          p i ⁻¹' Set.Iic ((r : ℝ) * α / m) ∩ R i ⁻¹' {r} := by
        ext ω; simp [and_comm]
      rw [hset, measureReal_def, hind_iR.measure_inter_preimage_eq_mul _ _ measurableSet_Iic
        (measurableSet_singleton r), ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
      rfl
    rw [hint_eq]
    have hterm_le (r : ℕ) (hr : r ∈ Finset.Icc 1 m) :
        (1 : ℝ) / (r : ℝ) * P.real {ω | R i ω = r ∧ p i ω ≤ (r : ℝ) * α / m} ≤
          (α / (m : ℝ)) * P.real {ω | R i ω = r} := by
      rw [hfac r]
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      have hrm : r ≤ m := (Finset.mem_Icc.mp hr).2
      have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
      have hrαm : (r : ℝ) * α / m ∈ Set.Icc (0 : ℝ) 1 := by
        refine ⟨div_nonneg (mul_nonneg hr_pos.le hα.1) hm_pos.le, ?_⟩
        rw [div_le_one hm_pos]
        exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hrm) hα.1).trans
          (mul_le_of_le_one_right hm_pos.le hα.2)
      have hp_le := (hvalid i hi).2 () (Set.mem_univ ()) ((r : ℝ) * α / m) hrαm
      have hp_le' : P.real {ω | p i ω ≤ (r : ℝ) * α / m} ≤ (r : ℝ) * α / m := hp_le
      calc (1 : ℝ) / (r : ℝ) * (P.real {ω | p i ω ≤ (r : ℝ) * α / m} * P.real {ω | R i ω = r})
          ≤ (1 : ℝ) / (r : ℝ) * (((r : ℝ) * α / m) * P.real {ω | R i ω = r}) := by
              gcongr
        _ = (α / (m : ℝ)) * P.real {ω | R i ω = r} := by field_simp [hr_pos.ne']
    have hsum_prob : ∑ r ∈ Finset.Icc 1 m, P.real {ω | R i ω = r} = 1 := by
      have hdisj : Set.Pairwise (Finset.Icc 1 m : Set ℕ) fun r₁ r₂ ↦
          Disjoint {ω | R i ω = r₁} {ω | R i ω = r₂} := fun r₁ _ r₂ _ hne ↦
        Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (h1.symm.trans h2)
      rw [← measureReal_biUnion_finset hdisj fun r _ ↦ (hR_meas i) (measurableSet_singleton r)]
      have huniv : (⋃ r ∈ Finset.Icc 1 m, {ω | R i ω = r}) = Set.univ := by
        ext ω
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true, Finset.mem_Icc]
        exact ⟨R i ω, ⟨bhCount_update_zero_pos (fun j ↦ p j ω) hα.1 i,
          TauCeti.benjaminiHochbergCount_le _ _⟩, rfl⟩
      rw [huniv, probReal_univ]
    calc ∑ r ∈ Finset.Icc 1 m,
          (1 : ℝ) / (r : ℝ) * P.real {ω | R i ω = r ∧ p i ω ≤ (r : ℝ) * α / m}
        ≤ ∑ r ∈ Finset.Icc 1 m, (α / (m : ℝ)) * P.real {ω | R i ω = r} :=
            Finset.sum_le_sum hterm_le
      _ = (α / (m : ℝ)) * ∑ r ∈ Finset.Icc 1 m, P.real {ω | R i ω = r} :=
            (Finset.mul_sum _ _ _).symm
      _ = α / (m : ℝ) := by rw [hsum_prob, mul_one]
  have hfdr1 : bhFDR P H₀ p α ≤ (H₀.card : ℝ) * α / (m : ℝ) := by
    calc bhFDR P H₀ p α ≤ ∑ i ∈ H₀, ∫ ω, g i ω ∂P := hmono
      _ ≤ ∑ _i ∈ H₀, α / (m : ℝ) := Finset.sum_le_sum hterm
      _ = (H₀.card : ℝ) * α / (m : ℝ) := by
            simp only [Finset.sum_const, nsmul_eq_mul]; ring
  have hfdr2 : bhFDR P H₀ p α ≤ α := by
    have hm0 : (H₀.card : ℝ) ≤ m := by
      exact_mod_cast (Finset.card_le_univ H₀).trans_eq (Fintype.card_fin m)
    calc bhFDR P H₀ p α ≤ (H₀.card : ℝ) * α / (m : ℝ) := hfdr1
      _ ≤ (m : ℝ) * α / (m : ℝ) := by gcongr; exact hα.1
      _ = α := by field_simp [hm_pos.ne']
  exact ⟨hfdr1, hfdr2⟩

end BenjaminiHochbergFDR

end AllOfStatistics.Ch10
