/-
Copyright (c) 2026 All of Statistics Formalization Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: All of Statistics Formalization Contributors
-/
module

public import AllOfStatistics.Ch02_RandomVariables
public import AllOfStatistics.Ch06_Models
public import AllOfStatistics.Ch09_Parametric
public import AllOfStatistics.Ch19_LogLinearModels
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import TauCeti.Probability.Distributions.Gaussian.Projection
public import TauCeti.Probability.Distributions.Gaussian.Quantile
public import TauCeti.Probability.Quantile
public import TauCeti.Statistics.Experiments.ConfidenceSets
public import TauCeti.Statistics.Experiments.Tests
public import TauCeti.Statistics.HighDimensional.BenjaminiHochberg
public import TauCeti.Statistics.Testing.NeymanPearson
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Multivariate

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
* `AllOfStatistics.Ch10.pearsonGoFStat`, `AllOfStatistics.Ch10.pearsonGoF_tendstoInDistribution`,
  and `AllOfStatistics.Ch10.pearsonGoFTest_asymptotic_size`: Pearson's `χ²` goodness-of-fit test
  and `χ²_{k - 1}` convergence (Wasserman, Definitions/Theorems 10.16–10.17).
* `AllOfStatistics.Ch10.lrtRatio`, `AllOfStatistics.Ch10.lrtStat`,
  `AllOfStatistics.Ch10.logLrtStat`, `AllOfStatistics.Ch10.wilks_chiSquared_of_quad_approx`,
  `AllOfStatistics.Ch10.wilks_theorem_simple_1d`,
  `AllOfStatistics.Ch10.wilks_theorem_multiparameter`, and
  `AllOfStatistics.Ch10.wilks_lrt_test_asymptotic_size`: likelihood ratio test statistics and
  Wilks' theorem in one-parameter and multiparameter models (Wasserman, Definition 10.21 &
  Theorem 10.22).
* `AllOfStatistics.Ch10.bonferroni_fwer_control`,
  `AllOfStatistics.Ch10.benjamini_hochberg_card_eq`, and
  `AllOfStatistics.Ch10.benjamini_hochberg_fdr_control`: Bonferroni FWER control and full
  Benjamini–Hochberg FDR control `𝔼[FDP] ≤ (m₀ / m) α ≤ α` (Wasserman, Theorems 10.24 & 10.26).
* `AllOfStatistics.Ch10.pearsonGoF_composite_tendstoInDistribution` and
  `AllOfStatistics.Ch10.pearsonGoF_composite_test_asymptotic_size`: composite Pearson's
  `χ²_{k - 1 - s}` goodness-of-fit test with `s` estimated parameters (Wasserman, Theorem 10.29).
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

section ChiSquaredQuantiles

/-- **Upper/Lower Chi-Squared Quantile** `χ²_{df, u}`: the `u`-quantile of `chiSquaredMeasure df`.
-/
noncomputable def chiSquaredQuantile (df u : ℝ) : ℝ :=
  (TauCeti.Probability.chiSquaredMeasure df).quantile u

/-- For positive degrees of freedom `df > 0` and `u ∈ (0, 1)`, the chi-squared CDF at the
`u`-quantile equals `u`. -/
theorem cdf_chiSquaredQuantile {df u : ℝ} (hdf : 0 < df) (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    cdf (TauCeti.Probability.chiSquaredMeasure df) (chiSquaredQuantile df u) = u := by
  have : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure df) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hdf.le
  have : NullSingletonClass (TauCeti.Probability.chiSquaredMeasure df) :=
    TauCeti.Probability.nullSingletonClass_chiSquaredMeasure hdf
  exact Measure.cdf_quantile_of_noAtoms _ hu.1 hu.2

/-- **Asymptotic Rejection Probability for Chi-Squared Threshold Tests**:
if `T_n →ᵈ W` with `W ~ χ²_{df}`, `0 < df`, and `α ∈ (0, 1)`, then
`P(T_n > χ²_{df, 1 - α}) → α`. -/
theorem tendsto_prob_gt_chiSquaredQuantile {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {μ' : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    {T : ℕ → Ω → ℝ} {W : Ω' → ℝ} {df α : ℝ} (hdf : 0 < df) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hT : TendstoInDistribution T atTop W (fun _ ↦ μ) μ')
    (hW : HasLaw W (TauCeti.Probability.chiSquaredMeasure df) μ') :
    Tendsto (fun n ↦ μ.real {ω | chiSquaredQuantile df (1 - α) < T n ω}) atTop (𝓝 α) := by
  let c : ℝ := chiSquaredQuantile df (1 - α)
  let s : Set ℝ := Set.Ioi c
  have : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure df) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hdf.le
  have hfront : (μ'.map W) (frontier s) = 0 := by
    rw [hW.map_eq, frontier_Ioi]
    exact TauCeti.Probability.chiSquaredMeasure_singleton hdf c
  have hlim := MeasureTheory.ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    hT.tendsto hfront
  have hreal := (ENNReal.tendsto_toReal (measure_ne_top (μ'.map W) s)).comp hlim
  have hmass : ((μ'.map W) s).toReal = α := by
    rw [← measureReal_def, hW.map_eq]
    change (TauCeti.Probability.chiSquaredMeasure df).real (Set.Ioi c) = α
    rw [← Set.compl_Iic, probReal_compl_eq measurableSet_Iic, ← ProbabilityTheory.cdf_eq_real]
    have hcdf := cdf_chiSquaredQuantile hdf (u := 1 - α) ⟨by linarith [hα.2], by linarith [hα.1]⟩
    change 1 - cdf (TauCeti.Probability.chiSquaredMeasure df) (chiSquaredQuantile df (1 - α)) = α
    rw [hcdf]
    ring
  rw [hmass] at hreal
  refine hreal.congr fun n ↦ ?_
  change (μ.map (T n)).real s = μ.real {ω | c < T n ω}
  rw [measureReal_def, Measure.map_apply_of_aemeasurable (hT.forall_aemeasurable n)
    measurableSet_Ioi]
  rfl

end ChiSquaredQuantiles

section PearsonGoodnessOfFit

open Convexity

/-- **Pearson's Chi-Squared Goodness-of-Fit Statistic** (Wasserman, Definition 10.16):
`X² = ∑_{j ∈ ι} (X_j - n p₀(j))² / (n p₀(j))` for cell counts `x : ι → ℝ`, sample size `n`,
and null cell probabilities `p₀ : ι → ℝ`. -/
noncomputable def pearsonGoFStat {ι : Type*} [Fintype ι] (n : ℝ) (x p₀ : ι → ℝ) : ℝ :=
  ∑ j : ι, (x j - n * p₀ j) ^ 2 / (n * p₀ j)

/-- Proportion-form identity for Pearson's goodness-of-fit statistic:
for `n ≠ 0`, `X² = n ∑_{j ∈ ι} (x_j / n - p₀(j))² / p₀(j)`. -/
theorem pearsonGoFStat_eq_mul_sum {ι : Type*} [Fintype ι] {n : ℝ} (hn : n ≠ 0)
    (x p₀ : ι → ℝ) :
    pearsonGoFStat n x p₀ = n * ∑ j : ι, (x j / n - p₀ j) ^ 2 / p₀ j := by
  rw [pearsonGoFStat, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hpj : p₀ j = 0
  · simp [hpj]
  · field_simp [hn, hpj]

/-- Pearson's goodness-of-fit statistic is nonnegative for `0 ≤ n` and `0 ≤ p₀`. -/
theorem pearsonGoFStat_nonneg {ι : Type*} [Fintype ι] {n : ℝ} (hn : 0 ≤ n)
    (x : ι → ℝ) {p₀ : ι → ℝ} (hp₀ : ∀ j, 0 ≤ p₀ j) :
    0 ≤ pearsonGoFStat n x p₀ :=
  Finset.sum_nonneg fun j _ ↦ div_nonneg (sq_nonneg _) (mul_nonneg hn (hp₀ j))

/-- For `0 < n` and strictly positive `p₀`, Pearson's goodness-of-fit statistic vanishes if and
only if every observed count matches its expected count `n * p₀ j`. -/
theorem pearsonGoFStat_eq_zero_iff {ι : Type*} [Fintype ι] {n : ℝ} (hn : 0 < n)
    (x : ι → ℝ) {p₀ : ι → ℝ} (hp₀ : ∀ j, 0 < p₀ j) :
    pearsonGoFStat n x p₀ = 0 ↔ ∀ j, x j = n * p₀ j := by
  rw [pearsonGoFStat, Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
    div_nonneg (sq_nonneg _) (mul_nonneg hn.le (hp₀ j).le)]
  refine ⟨fun h j ↦ ?_, fun h j _ ↦ by rw [h j, sub_self, zero_pow two_ne_zero, zero_div]⟩
  have hterm := h j (Finset.mem_univ j)
  rw [div_eq_zero_iff] at hterm
  have hsq : (x j - n * p₀ j) ^ 2 = 0 :=
    hterm.resolve_right (mul_pos hn (hp₀ j)).ne'
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- **Asymptotic `χ²_{k - 1}` Distribution of Pearson's Goodness-of-Fit Statistic**
(Wasserman, Theorem 10.17): for i.i.d. one-hot draws `Yᵢ ~ Multinomial(1, p)` with strictly
positive cell probabilities `p` on `k = card ι` cells, `pearsonGoFStat n (∑ k < n, Y k) p`
converges in distribution to `χ²_{k - 1}`. -/
theorem pearsonGoF_tendstoInDistribution {ι Ω Ω' : Type*} [Fintype ι] [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {μ : Measure Ω} {μ' : Measure Ω'}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (p : StdSimplex NNReal ι) (hp : ∀ j, 0 < p.weights j)
    {Y : ℕ → Ω → EuclideanSpace ℝ ι} {W : Ω' → ℝ} (hindep : iIndepFun Y μ)
    (hY : ∀ i, HasLaw (Y i)
      ((TauCeti.Probability.multinomialMeasure 1 p).map
        TauCeti.Probability.multinomialToEuclidean) μ)
    (hW : HasLaw W (TauCeti.Probability.chiSquaredMeasure ((Fintype.card ι : ℝ) - 1)) μ') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ pearsonGoFStat (n : ℝ) (fun j ↦ (∑ k ∈ Finset.range n, Y k ω) j)
        (fun j ↦ (p.weights j : ℝ)))
      atTop W (fun _ ↦ μ) μ' := by
  have hch19 := Ch19.pearson_chiSquared_tendstoInDistribution p hp hindep hY hW
  refine hch19.congr (fun n ↦ .of_forall fun ω ↦ ?_) EventuallyEq.rfl
  by_cases hn : n = 0
  · subst hn
    simp [pearsonGoFStat]
  · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    dsimp only
    rw [pearsonGoFStat_eq_mul_sum hn_ne]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [PiLp.smul_apply, smul_eq_mul, div_eq_inv_mul, mul_comm]

/-- **Pearson's Chi-Squared Goodness-of-Fit Rejection Region** (Wasserman, Theorem 10.17):
`{x | χ²_{k - 1, 1 - α} < pearsonGoFStat n (counts x) p₀}`. -/
def pearsonGoFRejectionRegion {ι X : Type*} [Fintype ι] (n : ℝ)
    (counts : X → ι → ℝ) (p₀ : ι → ℝ) (α : ℝ) : Set X :=
  {x | chiSquaredQuantile ((Fintype.card ι : ℝ) - 1) (1 - α) < pearsonGoFStat n (counts x) p₀}

/-- **Pearson's Chi-Squared Goodness-of-Fit Test Indicator** (Wasserman, Theorem 10.17):
`1` on `pearsonGoFRejectionRegion`, else `0`. -/
noncomputable def pearsonGoFTest {ι X : Type*} [Fintype ι] (n : ℝ)
    (counts : X → ι → ℝ) (p₀ : ι → ℝ) (α : ℝ) : X → ℝ :=
  (pearsonGoFRejectionRegion n counts p₀ α).indicator 1

/-- **Asymptotic Size `α` of Pearson's Goodness-of-Fit Test** (Wasserman, Theorem 10.17):
for `2 ≤ card ι`, `α ∈ (0, 1)`, and i.i.d. one-hot draws `Yᵢ ~ Multinomial(1, p)` with
strictly positive `p`, the rejection probability converges to `α`. -/
theorem pearsonGoFTest_asymptotic_size {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hcard : 2 ≤ Fintype.card ι) {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (p : StdSimplex NNReal ι) (hp : ∀ j, 0 < p.weights j)
    {Y : ℕ → Ω → EuclideanSpace ℝ ι} (hindep : iIndepFun Y μ)
    (hY : ∀ i, HasLaw (Y i)
      ((TauCeti.Probability.multinomialMeasure 1 p).map
        TauCeti.Probability.multinomialToEuclidean) μ) :
    Tendsto
      (fun (n : ℕ) ↦ μ.real (pearsonGoFRejectionRegion (n : ℝ)
        (fun ω j ↦ (∑ k ∈ Finset.range n, Y k ω) j) (fun j ↦ (p.weights j : ℝ)) α))
      atTop (𝓝 α) := by
  have hdf : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hcard
    linarith
  have : IsProbabilityMeasure
      (TauCeti.Probability.chiSquaredMeasure ((Fintype.card ι : ℝ) - 1)) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hdf.le
  have hlaw : HasLaw (id : ℝ → ℝ)
      (TauCeti.Probability.chiSquaredMeasure ((Fintype.card ι : ℝ) - 1))
      (TauCeti.Probability.chiSquaredMeasure ((Fintype.card ι : ℝ) - 1)) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  exact tendsto_prob_gt_chiSquaredQuantile hdf hα
    (pearsonGoF_tendstoInDistribution p hp hindep hY hlaw) hlaw

end PearsonGoodnessOfFit

section LikelihoodRatioAndWilks

/-- **Likelihood Ratio** `(sup_{θ ∈ Θ} L(θ; x)) / (sup_{θ ∈ Θ₀} L(θ; x))`
(Wasserman, Definition 10.21). -/
noncomputable def lrtRatio {Θ X : Type*} (L : Θ → X → ℝ) (Θ₀ : Set Θ) (x : X) : ℝ :=
  (⨆ θ : Θ, L θ x) / (⨆ θ : Θ₀, L θ.val x)

/-- **Likelihood Ratio Test (LRT) Statistic** `λ(x) = 2 log((sup_Θ L) / (sup_{Θ₀} L))`
(Wasserman, Definition 10.21). -/
noncomputable def lrtStat {Θ X : Type*} (L : Θ → X → ℝ) (Θ₀ : Set Θ) (x : X) : ℝ :=
  2 * Real.log (lrtRatio L Θ₀ x)

/-- **Log-Likelihood Ratio Test Statistic** `2 (sup_Θ ℓ(θ; x) - sup_{Θ₀} ℓ(θ; x))`
(Wasserman, Definition 10.21). -/
noncomputable def logLrtStat {Θ X : Type*} (ℓ : Θ → X → ℝ) (Θ₀ : Set Θ) (x : X) : ℝ :=
  2 * ((⨆ θ : Θ, ℓ θ x) - (⨆ θ : Θ₀, ℓ θ.val x))

/-- For a nonempty null set `Θ₀` and bounded-above log-likelihood `ℓ`, `logLrtStat ℓ Θ₀ x ≥ 0`.
-/
theorem logLrtStat_nonneg {Θ X : Type*} {ℓ : Θ → X → ℝ} {Θ₀ : Set Θ} {x : X}
    (hΘ₀ : Θ₀.Nonempty) (hbdd : BddAbove (Set.range fun θ : Θ ↦ ℓ θ x)) :
    0 ≤ logLrtStat ℓ Θ₀ x := by
  have : Nonempty Θ₀ := hΘ₀.to_subtype
  have hle : (⨆ θ : Θ₀, ℓ θ.val x) ≤ ⨆ θ : Θ, ℓ θ x :=
    ciSup_le fun θ ↦ le_ciSup hbdd θ.val
  dsimp only [logLrtStat]
  linarith

/-- For a nonempty null set `Θ₀`, bounded-above likelihood `L`, and strictly positive null
likelihood at some point of `Θ₀`, `1 ≤ lrtRatio L Θ₀ x` and `0 ≤ lrtStat L Θ₀ x`. -/
theorem one_le_lrtRatio {Θ X : Type*} {L : Θ → X → ℝ} {Θ₀ : Set Θ} {x : X}
    (hpos₀ : ∃ θ₀ ∈ Θ₀, 0 < L θ₀ x) (hbdd : BddAbove (Set.range fun θ : Θ ↦ L θ x)) :
    1 ≤ lrtRatio L Θ₀ x := by
  obtain ⟨θ₀, hθ₀, hL₀⟩ := hpos₀
  have : Nonempty Θ₀ := ⟨⟨θ₀, hθ₀⟩⟩
  have hbdd₀ : BddAbove (Set.range fun θ : Θ₀ ↦ L θ.val x) := by
    refine hbdd.mono ?_
    rintro y ⟨θ, rfl⟩
    exact ⟨θ.val, rfl⟩
  have hsup_pos : 0 < ⨆ θ : Θ₀, L θ.val x :=
    lt_of_lt_of_le hL₀ (le_ciSup hbdd₀ ⟨θ₀, hθ₀⟩)
  have hle : (⨆ θ : Θ₀, L θ.val x) ≤ ⨆ θ : Θ, L θ x :=
    ciSup_le fun θ ↦ le_ciSup hbdd θ.val
  exact (one_le_div hsup_pos).2 hle

/-- Under the hypotheses of `one_le_lrtRatio`, `0 ≤ lrtStat L Θ₀ x`. -/
theorem lrtStat_nonneg {Θ X : Type*} {L : Θ → X → ℝ} {Θ₀ : Set Θ} {x : X}
    (hpos₀ : ∃ θ₀ ∈ Θ₀, 0 < L θ₀ x) (hbdd : BddAbove (Set.range fun θ : Θ ↦ L θ x)) :
    0 ≤ lrtStat L Θ₀ x :=
  mul_nonneg zero_le_two (Real.log_nonneg (one_le_lrtRatio hpos₀ hbdd))

private lemma iSup_eq_of_isMLE {Θ X : Type*} {f : Θ → X → ℝ} {θ_hat : X → Θ}
    (hmle : Ch09.IsMLE f θ_hat) (x : X) :
    (⨆ θ : Θ, f θ x) = f (θ_hat x) x := by
  have : Nonempty Θ := ⟨θ_hat x⟩
  exact le_antisymm (ciSup_le fun θ ↦ hmle x θ)
    (le_ciSup ⟨f (θ_hat x) x, Set.forall_mem_range.mpr (hmle x)⟩ (θ_hat x))

/-- When `θ_hat` is an unrestricted MLE of `ℓ` and `θ_hat₀` is a constrained MLE of `ℓ` on
`Θ₀`, `logLrtStat ℓ Θ₀ x = 2 * (ℓ (θ_hat x) x - ℓ (θ_hat₀ x).val x)`. -/
theorem logLrtStat_eq_of_isMLE {Θ X : Type*} {ℓ : Θ → X → ℝ} {Θ₀ : Set Θ}
    {θ_hat : X → Θ} {θ_hat₀ : X → Θ₀}
    (hmle : Ch09.IsMLE ℓ θ_hat)
    (hmle₀ : Ch09.IsMLE (fun (θ : Θ₀) x ↦ ℓ θ.val x) θ_hat₀) (x : X) :
    logLrtStat ℓ Θ₀ x = 2 * (ℓ (θ_hat x) x - ℓ (θ_hat₀ x).val x) := by
  rw [logLrtStat, iSup_eq_of_isMLE hmle x, iSup_eq_of_isMLE hmle₀ x]

/-- Ambient-valued constrained MLE form of `logLrtStat_eq_of_isMLE`. -/
theorem logLrtStat_eq_of_isMLE_on {Θ X : Type*} {ℓ : Θ → X → ℝ} {Θ₀ : Set Θ}
    {θ_hat θ_hat₀ : X → Θ} (hmle : Ch09.IsMLE ℓ θ_hat)
    (hmem₀ : ∀ x, θ_hat₀ x ∈ Θ₀)
    (hmle₀ : ∀ x, ∀ θ ∈ Θ₀, ℓ θ x ≤ ℓ (θ_hat₀ x) x) (x : X) :
    logLrtStat ℓ Θ₀ x = 2 * (ℓ (θ_hat x) x - ℓ (θ_hat₀ x) x) :=
  logLrtStat_eq_of_isMLE hmle (θ_hat₀ := fun y ↦ ⟨θ_hat₀ y, hmem₀ y⟩)
    (fun y θ ↦ hmle₀ y θ.val θ.property) x

/-- When `L = exp ∘ ℓ` and unrestricted and constrained MLEs exist, `lrtStat L Θ₀ x` equals
`logLrtStat ℓ Θ₀ x`. -/
theorem lrtStat_eq_logLrtStat_of_isMLE {Θ X : Type*} {L ℓ : Θ → X → ℝ} {Θ₀ : Set Θ}
    {θ_hat : X → Θ} {θ_hat₀ : X → Θ₀}
    (hL : ∀ θ y, L θ y = Real.exp (ℓ θ y))
    (hmle : Ch09.IsMLE ℓ θ_hat)
    (hmle₀ : Ch09.IsMLE (fun (θ : Θ₀) y ↦ ℓ θ.val y) θ_hat₀) (x : X) :
    lrtStat L Θ₀ x = logLrtStat ℓ Θ₀ x := by
  have hmleL : Ch09.IsMLE L θ_hat := fun y θ ↦ by
    rw [hL, hL]
    exact Real.exp_le_exp.mpr (hmle y θ)
  have hmleL₀ : Ch09.IsMLE (fun (θ : Θ₀) y ↦ L θ.val y) θ_hat₀ := fun y θ ↦ by
    dsimp only
    rw [hL, hL]
    exact Real.exp_le_exp.mpr (hmle₀ y θ)
  rw [lrtStat, lrtRatio, iSup_eq_of_isMLE hmleL x, iSup_eq_of_isMLE hmleL₀ x, hL, hL,
    ← Real.exp_sub, Real.log_exp, logLrtStat_eq_of_isMLE hmle hmle₀ x]

/-- Under strict positivity of a density `f` along sample `x`, the product-likelihood LRT
statistic `lrtStat (Ch09.likelihoodProd f) Θ₀ x` equals
`logLrtStat (Ch09.logLikelihoodSum f) Θ₀ x`. -/
theorem lrtStat_likelihoodProd_eq_logLrtStat {Θ X κ : Type*} [Fintype κ]
    {f : Θ → X → ℝ} {Θ₀ : Set Θ} {θ_hat : (κ → X) → Θ} {θ_hat₀ : (κ → X) → Θ₀}
    {x : κ → X} (hpos : ∀ θ i, 0 < f θ (x i))
    (hmle : Ch09.IsMLE (Ch09.likelihoodProd f) θ_hat)
    (hmle₀ : Ch09.IsMLE (fun (θ : Θ₀) y ↦ Ch09.likelihoodProd f θ.val y) θ_hat₀) :
    lrtStat (Ch09.likelihoodProd f) Θ₀ x =
      logLrtStat (Ch09.logLikelihoodSum f) Θ₀ x := by
  have : Nonempty Θ := ⟨θ_hat x⟩
  have : Nonempty Θ₀ := ⟨θ_hat₀ x⟩
  have hsup : (⨆ θ : Θ, Ch09.likelihoodProd f θ x) =
      Real.exp (Ch09.logLikelihoodSum f (θ_hat x) x) := by
    rw [iSup_eq_of_isMLE hmle x,
      Ch09.likelihoodProd_eq_exp_logLikelihoodSum (fun i ↦ hpos (θ_hat x) i)]
  have hsup₀ : (⨆ θ : Θ₀, Ch09.likelihoodProd f θ.val x) =
      Real.exp (Ch09.logLikelihoodSum f (θ_hat₀ x).val x) := by
    rw [iSup_eq_of_isMLE hmle₀ x,
      Ch09.likelihoodProd_eq_exp_logLikelihoodSum (fun i ↦ hpos (θ_hat₀ x).val i)]
  have hlog_le : ∀ θ : Θ,
      Ch09.logLikelihoodSum f θ x ≤ Ch09.logLikelihoodSum f (θ_hat x) x := fun θ ↦ by
    rw [← Ch09.log_likelihoodProd_eq_logLikelihoodSum (fun i ↦ (hpos θ i).ne'),
      ← Ch09.log_likelihoodProd_eq_logLikelihoodSum (fun i ↦ (hpos (θ_hat x) i).ne')]
    exact Real.log_le_log (Finset.prod_pos fun i _ ↦ hpos θ i) (hmle x θ)
  have hlog_le₀ : ∀ θ : Θ₀,
      Ch09.logLikelihoodSum f θ.val x ≤ Ch09.logLikelihoodSum f (θ_hat₀ x).val x := fun θ ↦ by
    rw [← Ch09.log_likelihoodProd_eq_logLikelihoodSum (fun i ↦ (hpos θ.val i).ne'),
      ← Ch09.log_likelihoodProd_eq_logLikelihoodSum (fun i ↦ (hpos (θ_hat₀ x).val i).ne')]
    exact Real.log_le_log (Finset.prod_pos fun i _ ↦ hpos θ.val i) (hmle₀ x θ)
  have hlog_sup : (⨆ θ : Θ, Ch09.logLikelihoodSum f θ x) =
      Ch09.logLikelihoodSum f (θ_hat x) x :=
    le_antisymm (ciSup_le hlog_le)
      (le_ciSup ⟨Ch09.logLikelihoodSum f (θ_hat x) x,
        Set.forall_mem_range.mpr hlog_le⟩ (θ_hat x))
  have hlog_sup₀ : (⨆ θ : Θ₀, Ch09.logLikelihoodSum f θ.val x) =
      Ch09.logLikelihoodSum f (θ_hat₀ x).val x :=
    le_antisymm (ciSup_le hlog_le₀)
      (le_ciSup ⟨Ch09.logLikelihoodSum f (θ_hat₀ x).val x,
        Set.forall_mem_range.mpr hlog_le₀⟩ (θ_hat₀ x))
  rw [lrtStat, lrtRatio, hsup, hsup₀, ← Real.exp_sub, Real.log_exp,
    logLrtStat, hlog_sup, hlog_sup₀]

end LikelihoodRatioAndWilks

section WilksTheorem

open Matrix
open scoped MatrixOrder RealInnerProductSpace

private lemma tendstoInDistribution_transfer_hasLaw {Ω Ω' Ω'' E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace Ω'']
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure Ω} {μ' : Measure Ω'} {μ'' : Measure Ω''}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] [IsProbabilityMeasure μ'']
    {X : ℕ → Ω → E} {Z₁ : Ω' → E} {Z₂ : Ω'' → E} {m : Measure E}
    (hX : TendstoInDistribution X atTop Z₁ (fun _ ↦ μ) μ')
    (hZ₁ : HasLaw Z₁ m μ') (hZ₂ : HasLaw Z₂ m μ'') :
    TendstoInDistribution X atTop Z₂ (fun _ ↦ μ) μ'' := by
  refine ⟨hX.forall_aemeasurable, hZ₂.aemeasurable, ?_⟩
  have h_eq : (⟨μ'.map Z₁, inferInstance⟩ : ProbabilityMeasure E) =
      ⟨μ''.map Z₂, inferInstance⟩ := Subtype.ext (hZ₁.map_eq.trans hZ₂.map_eq.symm)
  exact h_eq ▸ hX.tendsto

private lemma isBigOP_norm {Ω ι E : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup E]
    {μ : Measure Ω} {X : ι → Ω → E} {l : Filter ι} {r : ι → ℝ}
    (hX : IsBigOP μ X l r) :
    IsBigOP μ (fun i ω ↦ ‖X i ω‖) l r := by
  intro ε hε
  obtain ⟨M, hM, hFM⟩ := hX ε hε
  refine ⟨M, hM, ?_⟩
  filter_upwards [hFM] with i hi
  simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hi

private lemma isLittleOP_norm {Ω ι E : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup E]
    {μ : Measure Ω} {X : ι → Ω → E} {l : Filter ι} {r : ι → ℝ}
    (hX : IsLittleOP μ X l r) :
    IsLittleOP μ (fun i ω ↦ ‖X i ω‖) l r := by
  intro δ hδ
  simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hX δ hδ

private lemma isLittleOP_of_norm_le {Ω ι E : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] {μ : Measure Ω} {X : ι → Ω → E} {Y : ι → Ω → ℝ}
    {l : Filter ι} (hle : ∀ᶠ i in l, ∀ ω, ‖X i ω‖ ≤ Y i ω)
    (hY : IsLittleOP μ Y l (fun _ ↦ 1)) :
    IsLittleOP μ X l (fun _ ↦ 1) := by
  intro δ hδ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hY δ hδ)
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [hle] with i hi
  refine measure_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq, abs_one, mul_one] at hω ⊢
  calc δ < ‖X i ω‖ := hω
    _ ≤ Y i ω := hi ω
    _ ≤ ‖Y i ω‖ := Real.le_norm_self _

private lemma isLittleOP_of_eventually_zero {Ω ι E : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] {μ : Measure Ω} {X : ι → Ω → E} {l : Filter ι}
    (hzero : Tendsto (fun i ↦ μ {ω | X i ω ≠ 0}) l (𝓝 0)) :
    IsLittleOP μ X l (fun _ ↦ 1) := by
  intro δ hδ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero
    (fun _ ↦ bot_le) fun i ↦ measure_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq, abs_one, mul_one] at hω ⊢
  intro hx0
  rw [hx0, norm_zero] at hω
  exact hδ.not_ge hω.le

private lemma isBigOP_clm_comp {Ω ι E F : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure Ω} {X : ι → Ω → E} {l : Filter ι}
    (L : E →L[ℝ] F) (hX : IsBigOP μ X l (fun _ ↦ 1)) :
    IsBigOP μ (fun i ω ↦ L (X i ω)) l (fun _ ↦ 1) := by
  let C : ℝ := max ‖L‖ 1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  intro ε hε
  obtain ⟨M, hM, hFM⟩ := hX ε hε
  refine ⟨C * M, mul_pos hC hM, ?_⟩
  filter_upwards [hFM] with i hi
  refine le_trans (measure_mono fun ω hω ↦ ?_) hi
  simp only [Set.mem_ofPred_eq, abs_one, mul_one] at hω ⊢
  by_contra! hle
  have hL := (L.le_opNorm (X i ω)).trans (mul_le_mul_of_nonneg_left hle (norm_nonneg L))
  have hC_ge : ‖L‖ ≤ C := le_max_left _ _
  have hbound : ‖L (X i ω)‖ ≤ C * M :=
    hL.trans (mul_le_mul_of_nonneg_right hC_ge hM.le)
  exact hω.not_ge hbound

private lemma isLittleOP_clm_comp {Ω ι E F : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure Ω} {X : ι → Ω → E} {l : Filter ι}
    (L : E →L[ℝ] F) (hX : IsLittleOP μ X l (fun _ ↦ 1)) :
    IsLittleOP μ (fun i ω ↦ L (X i ω)) l (fun _ ↦ 1) := by
  let C : ℝ := max ‖L‖ 1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  intro δ hδ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hX (δ / C) (div_pos hδ hC)) (fun _ ↦ bot_le) fun i ↦ measure_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq, abs_one, mul_one] at hω ⊢
  by_contra! hle
  have hL := (L.le_opNorm (X i ω)).trans (mul_le_mul_of_nonneg_left hle (norm_nonneg L))
  have hbound : ‖L (X i ω)‖ ≤ δ := by
    calc ‖L (X i ω)‖ ≤ ‖L‖ * (δ / C) := hL
      _ ≤ C * (δ / C) := mul_le_mul_of_nonneg_right (le_max_left _ _) (div_pos hδ hC).le
      _ = δ := mul_div_cancel₀ δ hC.ne'
  exact hω.not_ge hbound

private lemma isLittleOP_inner {Ω ι E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure Ω} {X Y : ι → Ω → E} {l : Filter ι}
    (hX : IsLittleOP μ X l (fun _ ↦ 1)) (hY : IsBigOP μ Y l (fun _ ↦ 1)) :
    IsLittleOP μ (fun i ω ↦ ⟪X i ω, Y i ω⟫) l (fun _ ↦ 1) := by
  have hmul : IsLittleOP μ (fun i ω ↦ ‖Y i ω‖ * ‖X i ω‖) l (fun _ ↦ 1) := by
    simpa only [one_mul] using (isBigOP_norm hY).mul_isLittleOP (isLittleOP_norm hX)
  refine isLittleOP_of_norm_le (.of_forall fun i ω ↦ ?_) hmul
  calc ‖⟪X i ω, Y i ω⟫‖ = |⟪X i ω, Y i ω⟫| := rfl
    _ ≤ ‖X i ω‖ * ‖Y i ω‖ := abs_real_inner_le_norm (X i ω) (Y i ω)
    _ = ‖Y i ω‖ * ‖X i ω‖ := mul_comm _ _

private lemma isLittleOP_norm_sq_sub {Ω ι E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure Ω} {X Y : ι → Ω → E} {l : Filter ι}
    (hdiff : IsLittleOP μ (fun i ω ↦ X i ω - Y i ω) l (fun _ ↦ 1))
    (hX : IsBigOP μ X l (fun _ ↦ 1)) (hY : IsBigOP μ Y l (fun _ ↦ 1)) :
    IsLittleOP μ (fun i ω ↦ ‖X i ω‖ ^ 2 - ‖Y i ω‖ ^ 2) l (fun _ ↦ 1) := by
  have hsum : IsBigOP μ (fun i ω ↦ X i ω + Y i ω) l (fun _ ↦ 1) := hX.add hY
  have hinner := isLittleOP_inner hdiff hsum
  refine isLittleOP_of_norm_le (.of_forall fun i ω ↦ ?_) (isLittleOP_norm hinner)
  have hid : ‖X i ω‖ ^ 2 - ‖Y i ω‖ ^ 2 = ⟪X i ω - Y i ω, X i ω + Y i ω⟫ := by
    rw [inner_sub_left, inner_add_right, inner_add_right, real_inner_comm (Y i ω) (X i ω),
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    ring
  rw [hid]

private lemma injective_toEuclideanLin_sqrt {r : ℕ} {I₀ : Matrix (Fin r) (Fin r) ℝ}
    (hI₀ : I₀.PosDef) :
    Function.Injective (CFC.sqrt I₀).toEuclideanLin := by
  intro u v huv
  have hmul : (CFC.sqrt I₀).mulVec u.ofLp = (CFC.sqrt I₀).mulVec v.ofLp := by
    have := congrArg WithLp.ofLp huv
    simpa [Matrix.toLpLin_apply] using this
  have hunit : IsUnit (CFC.sqrt I₀) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr hI₀.isUnit_det_sqrt
  exact WithLp.ofLp_injective 2 (Matrix.mulVec_injective_of_isUnit hunit hmul)

/-- **Building Block 8 Core (Quadratic Approximation to `χ²_{r - d₀}`)** (Wasserman,
Theorem 10.22):
given positive-definite `I₀ : Matrix (Fin r) (Fin r) ℝ`, a subspace `V₀` of
`EuclideanSpace ℝ (Fin r)`, a score sequence `S_n →ᵈ N(0, I₀)`, and a measurable test statistic
sequence `lam_n` within `o_p(1)` of `‖I₀^{-1/2} S_n‖² - ‖P_{W₀}(I₀^{-1/2} S_n)‖²` where
`W₀ = V₀.map (CFC.sqrt I₀).toEuclideanLin`, we have
`lam_n →ᵈ chiSquaredMeasure ((r - Module.finrank ℝ V₀ : ℕ) : ℝ)`. -/
theorem wilks_chiSquared_of_quad_approx {Ω Ω' Ω'' : Type*} {r : ℕ}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace Ω'']
    {μ : Measure Ω} {μ' : Measure Ω'} {μ'' : Measure Ω''}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] [IsProbabilityMeasure μ'']
    {I₀ : Matrix (Fin r) (Fin r) ℝ} (hI₀ : I₀.PosDef)
    (V₀ : Submodule ℝ (EuclideanSpace ℝ (Fin r)))
    {S : ℕ → Ω → EuclideanSpace ℝ (Fin r)} {Z : Ω' → EuclideanSpace ℝ (Fin r)}
    {lam : ℕ → Ω → ℝ} {W : Ω'' → ℝ}
    (hZ : HasLaw Z (multivariateGaussian 0 I₀) μ')
    (hS : TendstoInDistribution S atTop Z (fun _ ↦ μ) μ')
    (hlam_meas : ∀ n, AEMeasurable (lam n) μ)
    (happrox :
      let W₀ := V₀.map (CFC.sqrt I₀).toEuclideanLin
      let I₀_inv_sqrt := (CFC.sqrt I₀)⁻¹.toEuclideanLin
      IsLittleOP μ
        (fun n ω ↦ lam n ω -
          (‖I₀_inv_sqrt (S n ω)‖ ^ 2 -
            ‖W₀.orthogonalProjectionOnto (I₀_inv_sqrt (S n ω))‖ ^ 2))
        atTop (fun _ ↦ 1))
    (hW : HasLaw W
      (TauCeti.Probability.chiSquaredMeasure ((r - Module.finrank ℝ V₀ : ℕ) : ℝ)) μ'') :
    TendstoInDistribution lam atTop W (fun _ ↦ μ) μ'' := by
  let W₀ : Submodule ℝ (EuclideanSpace ℝ (Fin r)) := V₀.map (CFC.sqrt I₀).toEuclideanLin
  let I₀_inv_sqrt : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin r) :=
    (CFC.sqrt I₀)⁻¹.toEuclideanLin
  have hinj : Function.Injective (CFC.sqrt I₀).toEuclideanLin :=
    injective_toEuclideanLin_sqrt hI₀
  have hfin_W₀ : Module.finrank ℝ W₀ = Module.finrank ℝ V₀ :=
    (V₀.equivMapOfInjective _ hinj).finrank_eq.symm
  have hfin_orth : Module.finrank ℝ W₀ᗮ = r - Module.finrank ℝ V₀ := by
    have hsum := Submodule.finrank_add_finrank_orthogonal W₀
    have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin r)) = r :=
      finrank_euclideanSpace_fin
    omega
  have hpyth : ∀ z : EuclideanSpace ℝ (Fin r),
      ‖I₀_inv_sqrt z‖ ^ 2 - ‖W₀.orthogonalProjectionOnto (I₀_inv_sqrt z)‖ ^ 2 =
        ‖W₀ᗮ.orthogonalProjectionOnto (I₀_inv_sqrt z)‖ ^ 2 := fun z ↦ by
    have hp := Submodule.norm_sq_eq_add_norm_sq_projection (I₀_inv_sqrt z) W₀
    linarith
  let g : EuclideanSpace ℝ (Fin r) → ℝ := fun z ↦
    ‖I₀_inv_sqrt z‖ ^ 2 - ‖W₀.orthogonalProjectionOnto (I₀_inv_sqrt z)‖ ^ 2
  have hg_eq : g = fun z ↦ ‖W₀ᗮ.orthogonalProjectionOnto (I₀_inv_sqrt z)‖ ^ 2 :=
    funext hpyth
  have hg_cont : Continuous g := by
    have hlin : Continuous I₀_inv_sqrt := LinearMap.continuous_of_finiteDimensional _
    fun_prop
  have hg_dist := Ch05.continuous_mapping_dist hS hg_cont
  have hZw : HasLaw (fun ω ↦ I₀_inv_sqrt (Z ω))
      (stdGaussian (EuclideanSpace ℝ (Fin r))) μ' := by
    have haff := hZ.affine_multivariateGaussian hI₀.posSemidef (CFC.sqrt I₀)⁻¹ 0
    simp only [map_zero, add_zero, hI₀.inv_sqrt_mul_mul_transpose_inv_sqrt,
      multivariateGaussian_zero_one] at haff
    exact haff
  have hg_law : HasLaw (fun ω ↦ g (Z ω))
      (TauCeti.Probability.chiSquaredMeasure ((r - Module.finrank ℝ V₀ : ℕ) : ℝ)) μ' := by
    have hproj := hZw.norm_sq_orthogonalProjectionOnto_stdGaussian W₀ᗮ
    rw [hfin_orth] at hproj
    simpa only [hg_eq] using hproj
  have hg_W : TendstoInDistribution (fun n ω ↦ g (S n ω)) atTop W (fun _ ↦ μ) μ'' :=
    tendstoInDistribution_transfer_hasLaw hg_dist hg_law hW
  exact tendstoInDistribution_of_tendstoInMeasure_sub lam W hg_W
    (isLittleOP_one_iff_tendstoInMeasure.mp happrox) hlam_meas

private lemma taylor_second_order_lagrange {f f' f'' : ℝ → ℝ} {a b : ℝ} (hab : a ≠ b)
    (hf : ∀ u ∈ Set.uIcc a b, HasDerivAt f (f' u) u)
    (hf' : ∀ u ∈ Set.uIcc a b, HasDerivAt f' (f'' u) u) :
    ∃ ξ ∈ Set.uIoo a b,
      f b - f a - f' a * (b - a) = (1 / 2) * f'' ξ * (b - a) ^ 2 := by
  let φ : ℝ → ℝ := fun t ↦ f b - f t - f' t * (b - t)
  let ψ : ℝ → ℝ := fun t ↦ (b - t) ^ 2
  have hφ_cont : ContinuousOn φ (Set.uIcc a b) := fun t ht ↦ by
    have hc1 := (hf t ht).continuousAt
    have hc2 := (hf' t ht).continuousAt
    exact (continuousAt_const.sub hc1 |>.sub (hc2.mul (continuousAt_const.sub continuousAt_id)))
      |>.continuousWithinAt
  have hψ_cont : ContinuousOn ψ (Set.uIcc a b) := by fun_prop
  have hφ_deriv : ∀ t ∈ Set.uIoo a b, HasDerivAt φ (-f'' t * (b - t)) t := fun t ht ↦ by
    have ht' : t ∈ Set.uIcc a b := Set.uIoo_subset_uIcc_self ht
    have hb_sub : HasDerivAt (fun u ↦ b - u) (-1) t :=
      ((hasDerivAt_const t b).sub (hasDerivAt_id t)).congr_deriv (by ring)
    have hd_prod : HasDerivAt (fun u ↦ f' u * (b - u))
        (f'' t * (b - t) + f' t * (-1)) t :=
      (hf' t ht').mul hb_sub
    have hd := ((hasDerivAt_const t (f b)).sub (hf t ht')).sub hd_prod
    refine hd.congr_deriv ?_
    ring
  have hψ_deriv : ∀ t ∈ Set.uIoo a b, HasDerivAt ψ (-2 * (b - t)) t := fun t _ ↦ by
    have hb_sub : HasDerivAt (fun u ↦ b - u) (-1) t :=
      ((hasDerivAt_const t b).sub (hasDerivAt_id t)).congr_deriv (by ring)
    have hd := hb_sub.pow 2
    refine hd.congr_deriv ?_
    ring
  let m : ℝ := min a b
  let M : ℝ := max a b
  have hmM : m < M := min_lt_max.mpr hab
  have huIcc : Set.Icc m M = Set.uIcc a b := rfl
  have huIoo : Set.Ioo m M = Set.uIoo a b := rfl
  obtain ⟨ξ, hξ, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope φ (fun t ↦ -f'' t * (b - t))
    hmM (huIcc ▸ hφ_cont) (fun t ht ↦ hφ_deriv t (huIoo ▸ ht))
    ψ (fun t ↦ -2 * (b - t)) (huIcc ▸ hψ_cont) (fun t ht ↦ hψ_deriv t (huIoo ▸ ht))
  have hξ' : ξ ∈ Set.uIoo a b := huIoo ▸ hξ
  have hne : b - ξ ≠ 0 := by
    intro h0
    have hxb : b = ξ := sub_eq_zero.mp h0
    rw [← hxb] at hξ
    rcases le_or_gt a b with hle | hgt
    · simp [m, M, min_eq_left hle, max_eq_right hle] at hξ
    · simp [m, M, min_eq_right hgt.le, max_eq_left hgt.le] at hξ
  have h2ne : -2 * (b - ξ) ≠ 0 := mul_ne_zero (by norm_num) hne
  refine ⟨ξ, hξ', ?_⟩
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · have hm : m = a := min_eq_left hlt.le
    have hM : M = b := max_eq_right hlt.le
    rw [hm, hM] at hratio
    have hφb : φ b = 0 := by simp [φ]
    have hψb : ψ b = 0 := by simp [ψ]
    rw [hφb, hψb] at hratio
    have hmul : (f b - f a - f' a * (b - a)) * (-2 * (b - ξ)) =
        ((1 / 2) * f'' ξ * (b - a) ^ 2) * (-2 * (b - ξ)) := by
      dsimp only [φ, ψ] at hratio
      linarith
    exact mul_right_cancel₀ h2ne hmul
  · have hm : m = b := min_eq_right hgt.le
    have hM : M = a := max_eq_left hgt.le
    rw [hm, hM] at hratio
    have hφb : φ b = 0 := by simp [φ]
    have hψb : ψ b = 0 := by simp [ψ]
    rw [hφb, hψb] at hratio
    have hmul : (f b - f a - f' a * (b - a)) * (-2 * (b - ξ)) =
        ((1 / 2) * f'' ξ * (b - a) ^ 2) * (-2 * (b - ξ)) := by
      dsimp only [φ, ψ] at hratio
      linarith
    exact mul_right_cancel₀ h2ne hmul

/-- **Wilks' Theorem (1D Simple Null `H₀ : θ = θ₀`)** (Wasserman, Theorem 10.22):
under the one-dimensional MLE regularity hypotheses (`Ch09.RegularDensityModel`, consistent
score-equation root `θ_hat`, differentiability of `log f` and `scoreFunction f` around `θ₀`, and
uniform convergence `n⁻¹ l''_n(t) →^P -I(θ₀)` on a neighborhood of `θ₀`), the log-likelihood
ratio statistic `2 * (l_n(θ_hat n) - l_n(θ₀))` converges in distribution to `χ²_1`. -/
theorem wilks_theorem_simple_1d {Ω Ω' α : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace α] {μ : Measure Ω} {μ' : Measure Ω'}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] {P : ℝ → Measure α} {ν : Measure α}
    {f : ℝ → α → ℝ} {θ₀ : ℝ} (hreg : Ch09.RegularDensityModel P ν f θ₀)
    {X : ℕ → Ω → α} (hindep : iIndepFun X μ) (hX : ∀ i, HasLaw (X i) (P θ₀) μ)
    {θ_hat : ℕ → Ω → ℝ} (hmeas : ∀ n, AEMeasurable (θ_hat n) μ)
    (hlog_meas : ∀ n, AEMeasurable
      (fun ω ↦ Ch09.logLikelihoodSum f (θ_hat n ω) (fun i : Fin n ↦ X i.val ω)) μ)
    (hcons : Ch06.IsWeaklyConsistent μ θ_hat θ₀)
    (hscore_eq : Tendsto
      (fun n ↦ μ {ω | ∑ i ∈ Finset.range n, Ch09.scoreFunction f (θ_hat n ω) (X i ω) ≠ 0})
      atTop (𝓝 0))
    (hlog_diff : ∃ r₁ > 0, ∀ i ω t, t ∈ Metric.ball θ₀ r₁ →
      HasDerivAt (fun u ↦ Real.log (f u (X i ω))) (Ch09.scoreFunction f t (X i ω)) t)
    (hdiff : ∃ r > 0, ∀ i ω t, t ∈ Metric.ball θ₀ r →
      HasDerivAt (fun u ↦ Ch09.scoreFunction f u (X i ω))
        (deriv (fun u ↦ Ch09.scoreFunction f u (X i ω)) t) t)
    (hhess : ∀ ε > 0, ∃ δ > 0, Tendsto (fun (n : ℕ) ↦ μ {ω | ∃ t ∈ Metric.ball θ₀ δ,
      ε ≤ |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        deriv (fun u ↦ Ch09.scoreFunction f u (X i ω)) t +
        TauCeti.fisherInformation P f θ₀|}) atTop (𝓝 0))
    {W : Ω' → ℝ} (hW : HasLaw W (TauCeti.Probability.chiSquaredMeasure 1) μ') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ 2 * (Ch09.logLikelihoodSum f (θ_hat n ω) (fun i : Fin n ↦ X i.val ω) -
        Ch09.logLikelihoodSum f θ₀ (fun i : Fin n ↦ X i.val ω)))
      atTop W (fun _ ↦ μ) μ' := by
  let I₀ : ℝ := TauCeti.fisherInformation P f θ₀
  have hI₀_pos : 0 < I₀ := hreg.fisherInformation_pos
  let μZ : Measure ℝ := gaussianReal 0 I₀⁻¹.toNNReal
  have hZ_law : HasLaw (id : ℝ → ℝ) μZ μZ := ⟨aemeasurable_id, Measure.map_id⟩
  have hnorm := Ch09.mle_asymptotically_normal hreg hindep hX hmeas hcons hscore_eq hdiff hhess
    hZ_law
  have hsq_cont : Continuous (fun z : ℝ ↦ I₀ * z ^ 2) := by fun_prop
  have hsq_dist := Ch05.continuous_mapping_dist hnorm hsq_cont
  have hchi_law : HasLaw (fun z : ℝ ↦ I₀ * z ^ 2) (TauCeti.Probability.chiSquaredMeasure 1) μZ := by
    refine ⟨by fun_prop, ?_⟩
    have hμZ : μZ = (gaussianReal (0 : ℝ) 1).map (√I₀⁻¹ * ·) := by
      rw [gaussianReal_map_const_mul, mul_zero, mul_one]
      dsimp only [μZ]
      congr 1
      apply NNReal.coe_injective
      simp only [NNReal.coe_mk, Real.coe_toNNReal _ (inv_nonneg.mpr hI₀_pos.le),
        Real.sq_sqrt (inv_nonneg.mpr hI₀_pos.le)]
    rw [hμZ, Measure.map_map (by fun_prop) (by fun_prop)]
    have hcomp : (fun z : ℝ ↦ I₀ * z ^ 2) ∘ (√I₀⁻¹ * ·) = fun z : ℝ ↦ z ^ 2 := by
      ext z
      simp only [Function.comp_apply, mul_pow, Real.sq_sqrt (inv_nonneg.mpr hI₀_pos.le)]
      field_simp [hI₀_pos.ne']
    rw [hcomp, TauCeti.Probability.gaussianReal_map_sq]
  have hquad_W : TendstoInDistribution
      (fun (n : ℕ) ω ↦ I₀ * (√(n : ℝ) * (θ_hat n ω - θ₀)) ^ 2) atTop W (fun _ ↦ μ) μ' :=
    tendstoInDistribution_transfer_hasLaw hsq_dist hchi_law hW
  have hquad_BigO : IsBigOP μ (fun (n : ℕ) ω ↦ I₀ * (√(n : ℝ) * (θ_hat n ω - θ₀)) ^ 2)
      atTop (fun _ ↦ 1) :=
    IsBigOP.of_tendstoInDistribution hquad_W
  have hsq_BigO : IsBigOP μ (fun (n : ℕ) ω ↦ (√(n : ℝ) * (θ_hat n ω - θ₀)) ^ 2)
      atTop (fun _ ↦ 1) := by
    intro ε hε
    obtain ⟨M, hM, hFM⟩ := hquad_BigO ε hε
    refine ⟨M / I₀, div_pos hM hI₀_pos, ?_⟩
    filter_upwards [hFM] with n hn
    refine le_trans (measure_mono fun ω hω ↦ ?_) hn
    simp only [Set.mem_ofPred_eq, abs_one, mul_one, Real.norm_eq_abs] at hω ⊢
    rw [abs_of_nonneg (sq_nonneg (√(n : ℝ) * (θ_hat n ω - θ₀)))] at hω
    rw [abs_of_nonneg (mul_nonneg hI₀_pos.le (sq_nonneg (√(n : ℝ) * (θ_hat n ω - θ₀))))]
    exact (div_lt_iff₀' hI₀_pos).mp hω
  obtain ⟨r₁, hr₁, hlog_r₁⟩ := hlog_diff
  obtain ⟨r, hr, hderiv_r⟩ := hdiff
  have happrox : TendstoInMeasure μ
      (fun (n : ℕ) ω ↦
        2 * (Ch09.logLikelihoodSum f (θ_hat n ω) (fun i : Fin n ↦ X i.val ω) -
          Ch09.logLikelihoodSum f θ₀ (fun i : Fin n ↦ X i.val ω)) -
        I₀ * (√(n : ℝ) * (θ_hat n ω - θ₀)) ^ 2)
      atTop 0 := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    rw [ENNReal.tendsto_nhds_zero]
    intro γ hγ
    by_cases hγ_top : γ = ⊤
    · exact Eventually.of_forall fun _ ↦ hγ_top ▸ le_top
    have hγ_pos : 0 < γ.toReal := ENNReal.toReal_pos hγ.ne' hγ_top
    obtain ⟨M, hM, hFM⟩ := hsq_BigO (γ.toReal / 4) (by positivity)
    obtain ⟨δ, hδ, hhess_lim⟩ := hhess (ε / M) (div_pos hε hM)
    let η : ℝ := min (min r₁ r) δ
    have hη : 0 < η := lt_min (lt_min hr₁ hr) hδ
    have hF_cons := ((tendstoInMeasure_iff_dist.mp hcons) η hη).eventually
      (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity : 0 < γ.toReal / 4)))
    have hF_sc := hscore_eq.eventually
      (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity : 0 < γ.toReal / 4)))
    have hF_hess := hhess_lim.eventually
      (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity : 0 < γ.toReal / 4)))
    filter_upwards [eventually_ge_atTop 1, hFM, hF_cons, hF_sc, hF_hess] with
      n hn hM_n hcons_n hsc_n hhess_n
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsub : {ω | ε ≤ ‖2 * (Ch09.logLikelihoodSum f (θ_hat n ω)
        (fun i : Fin n ↦ X i.val ω) -
        Ch09.logLikelihoodSum f θ₀ (fun i : Fin n ↦ X i.val ω)) -
        I₀ * (√(n : ℝ) * (θ_hat n ω - θ₀)) ^ 2 - (0 : Ω → ℝ) ω‖} ⊆
        {ω | M * |(1 : ℝ)| < ‖(√(n : ℝ) * (θ_hat n ω - θ₀)) ^ 2‖} ∪
        {ω | η ≤ dist (θ_hat n ω) θ₀} ∪
        {ω | ∑ i ∈ Finset.range n, Ch09.scoreFunction f (θ_hat n ω) (X i ω) ≠ 0} ∪
        {ω | ∃ t ∈ Metric.ball θ₀ δ, ε / M ≤ |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
          deriv (fun u ↦ Ch09.scoreFunction f u (X i ω)) t + I₀|} := by
      intro ω hω
      simp only [Set.mem_union, Set.mem_ofPred_eq, Pi.zero_apply, sub_zero, Real.norm_eq_abs,
        abs_one, mul_one] at hω ⊢
      by_contra! hnot
      rw [abs_of_nonneg (sq_nonneg (√(n : ℝ) * (θ_hat n ω - θ₀)))] at hnot
      obtain ⟨⟨⟨hM_le, hdist_lt⟩, hsc_zero⟩, hhess_bd⟩ := hnot
      by_cases hθ_eq : θ_hat n ω = θ₀
      · simp only [hθ_eq, sub_self, mul_zero, zero_pow two_ne_zero, mul_zero, abs_zero] at hω
        exact hε.not_ge hω
      · let F : ℝ → ℝ := fun u ↦ ∑ i ∈ Finset.range n, Real.log (f u (X i ω))
        let F' : ℝ → ℝ := fun u ↦ ∑ i ∈ Finset.range n, Ch09.scoreFunction f u (X i ω)
        let F'' : ℝ → ℝ := fun u ↦
          ∑ i ∈ Finset.range n, deriv (fun s ↦ Ch09.scoreFunction f s (X i ω)) u
        have hIcc_sub : Set.uIcc (θ_hat n ω) θ₀ ⊆ Metric.ball θ₀ (min r₁ r) := by
          intro u hu
          rw [Metric.mem_ball, Real.dist_eq]
          have hθ_lt : |θ_hat n ω - θ₀| < min r₁ r := by
            rw [← Real.dist_eq]
            exact hdist_lt.trans_le (min_le_left _ _)
          rcases le_or_gt (θ_hat n ω) θ₀ with hle | hgt
          · rw [Set.uIcc_of_le hle, Set.mem_Icc] at hu
            rw [abs_lt] at hθ_lt ⊢
            constructor <;> linarith
          · rw [Set.uIcc_of_ge hgt.le, Set.mem_Icc] at hu
            rw [abs_lt] at hθ_lt ⊢
            constructor <;> linarith
        have hF_d : ∀ u ∈ Set.uIcc (θ_hat n ω) θ₀, HasDerivAt F (F' u) u := fun u hu ↦
          HasDerivAt.fun_sum fun i _ ↦
            hlog_r₁ i ω u (Metric.ball_subset_ball (min_le_left r₁ r) (hIcc_sub hu))
        have hF'_d : ∀ u ∈ Set.uIcc (θ_hat n ω) θ₀, HasDerivAt F' (F'' u) u := fun u hu ↦
          HasDerivAt.fun_sum fun i _ ↦
            hderiv_r i ω u (Metric.ball_subset_ball (min_le_right r₁ r) (hIcc_sub hu))
        obtain ⟨ξ, hξ_mem, hξ_eq⟩ := taylor_second_order_lagrange hθ_eq hF_d hF'_d
        have hξ_ball : ξ ∈ Metric.ball θ₀ δ := by
          rw [Metric.mem_ball, Real.dist_eq]
          have hθ_δ : |θ_hat n ω - θ₀| < δ := by
            rw [← Real.dist_eq]
            exact hdist_lt.trans_le (min_le_right _ _)
          rcases le_or_gt (θ_hat n ω) θ₀ with hle | hgt
          · rw [Set.uIoo_of_le hle, Set.mem_Ioo] at hξ_mem
            rw [abs_lt] at hθ_δ ⊢
            constructor <;> linarith
          · rw [Set.uIoo_of_ge hgt.le, Set.mem_Ioo] at hξ_mem
            rw [abs_lt] at hθ_δ ⊢
            constructor <;> linarith
        have hF_eq : ∀ u : ℝ,
            Ch09.logLikelihoodSum f u (fun i : Fin n ↦ X i.val ω) = F u := fun u ↦ by
          simp only [Ch09.logLikelihoodSum, F]
          exact Fin.sum_univ_eq_sum_range (fun i ↦ Real.log (f u (X i ω))) n
        have hF'0 : F' (θ_hat n ω) = 0 := hsc_zero
        have hdiff_eq :
            2 * (F (θ_hat n ω) - F θ₀) - I₀ * (√(n : ℝ) * (θ_hat n ω - θ₀)) ^ 2 =
              -((n : ℝ)⁻¹ * F'' ξ + I₀) * (√(n : ℝ) * (θ_hat n ω - θ₀)) ^ 2 := by
          have hsqn : (√(n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
          have h0 : F θ₀ - F (θ_hat n ω) = (1 / 2) * F'' ξ * (θ₀ - θ_hat n ω) ^ 2 := by
            simpa only [hF'0, zero_mul, sub_zero] using hξ_eq
          have hsq_symm : (θ₀ - θ_hat n ω) ^ 2 = (θ_hat n ω - θ₀) ^ 2 := by ring
          rw [hsq_symm] at h0
          calc 2 * (F (θ_hat n ω) - F θ₀) - I₀ * (√(n : ℝ) * (θ_hat n ω - θ₀)) ^ 2
              = -2 * (F θ₀ - F (θ_hat n ω)) - I₀ * ((√(n : ℝ)) ^ 2 * (θ_hat n ω - θ₀) ^ 2) := by
                  ring
            _ = -F'' ξ * (θ_hat n ω - θ₀) ^ 2 - I₀ * ((n : ℝ) * (θ_hat n ω - θ₀) ^ 2) := by
                  rw [h0, hsqn]; ring
            _ = -((n : ℝ)⁻¹ * F'' ξ + I₀) * ((n : ℝ) * (θ_hat n ω - θ₀) ^ 2) := by
                  field_simp [hn_pos.ne']
                  ring
            _ = -((n : ℝ)⁻¹ * F'' ξ + I₀) * (√(n : ℝ) * (θ_hat n ω - θ₀)) ^ 2 := by
                  rw [mul_pow, hsqn]
        have hbd_hess : |(n : ℝ)⁻¹ * F'' ξ + I₀| < ε / M := hhess_bd ξ hξ_ball
        rw [hF_eq, hF_eq, hdiff_eq, abs_mul, abs_neg,
          abs_of_nonneg (sq_nonneg (√(n : ℝ) * (θ_hat n ω - θ₀)))] at hω
        have hle_eps : |(n : ℝ)⁻¹ * F'' ξ + I₀| * (√(n : ℝ) * (θ_hat n ω - θ₀)) ^ 2 < ε := by
          calc |(n : ℝ)⁻¹ * F'' ξ + I₀| * (√(n : ℝ) * (θ_hat n ω - θ₀)) ^ 2
              ≤ |(n : ℝ)⁻¹ * F'' ξ + I₀| * M :=
                mul_le_mul_of_nonneg_left hM_le (abs_nonneg _)
            _ < (ε / M) * M := mul_lt_mul_of_pos_right hbd_hess hM
            _ = ε := div_mul_cancel₀ ε hM.ne'
        linarith
    have h1234 : ∀ A B C D : Set Ω, μ (A ∪ B ∪ C ∪ D) ≤ μ A + μ B + μ C + μ D :=
      fun A B C D ↦ by
        calc μ (A ∪ B ∪ C ∪ D) ≤ μ (A ∪ B ∪ C) + μ D := measure_union_le _ _
          _ ≤ μ (A ∪ B) + μ C + μ D := by gcongr; exact measure_union_le _ _
          _ ≤ μ A + μ B + μ C + μ D := by gcongr; exact measure_union_le _ _
    calc μ {ω | ε ≤ ‖2 * (Ch09.logLikelihoodSum f (θ_hat n ω)
            (fun i : Fin n ↦ X i.val ω) -
            Ch09.logLikelihoodSum f θ₀ (fun i : Fin n ↦ X i.val ω)) -
            I₀ * (√(n : ℝ) * (θ_hat n ω - θ₀)) ^ 2 - (0 : Ω → ℝ) ω‖}
        ≤ _ := (measure_mono hsub).trans (h1234 _ _ _ _)
      _ ≤ ENNReal.ofReal (γ.toReal / 4) + ENNReal.ofReal (γ.toReal / 4) +
            ENNReal.ofReal (γ.toReal / 4) + ENNReal.ofReal (γ.toReal / 4) :=
          add_le_add (add_le_add (add_le_add hM_n hcons_n.le) hsc_n.le) hhess_n.le
      _ = γ := by
          have hq : 0 ≤ γ.toReal / 4 := by positivity
          rw [← ENNReal.ofReal_add hq hq, ← ENNReal.ofReal_add (by positivity) hq,
            ← ENNReal.ofReal_add (by positivity) hq]
          ring_nf
          exact ENNReal.ofReal_toReal hγ_top
  have hlog0_meas : ∀ n, AEMeasurable
      (fun ω ↦ Ch09.logLikelihoodSum f θ₀ (fun i : Fin n ↦ X i.val ω)) μ := by
    intro n
    have hdens0 := hreg.hasDensity.self_of_nhds
    have hf0 : Measurable (fun a ↦ Real.log (f θ₀ a)) := Real.measurable_log.comp hdens0.measurable
    refine Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ ?_
    exact hf0.comp_aemeasurable (hX i.val).aemeasurable
  have hdiff_meas : ∀ n, AEMeasurable
      (fun ω ↦ 2 * (Ch09.logLikelihoodSum f (θ_hat n ω) (fun i : Fin n ↦ X i.val ω) -
        Ch09.logLikelihoodSum f θ₀ (fun i : Fin n ↦ X i.val ω))) μ := fun n ↦
    ((hlog_meas n).sub (hlog0_meas n)).const_mul 2
  exact tendstoInDistribution_of_tendstoInMeasure_sub _ W hquad_W happrox hdiff_meas

/-- **Wilks' Theorem (1D Point-Null `logLrtStat` Form)** (Wasserman, Theorem 10.22):
under the hypotheses of `wilks_theorem_simple_1d`, if `θ_hat_fn n` is an unrestricted MLE of
`Ch09.logLikelihoodSum f` for each `n`, then `logLrtStat (Ch09.logLikelihoodSum f) {θ₀}`
converges in distribution to `χ²_1`. -/
theorem wilks_theorem_simple_1d_logLrtStat {Ω Ω' α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [MeasurableSpace α] {μ : Measure Ω} {μ' : Measure Ω'}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] {P : ℝ → Measure α} {ν : Measure α}
    {f : ℝ → α → ℝ} {θ₀ : ℝ} (hreg : Ch09.RegularDensityModel P ν f θ₀)
    {X : ℕ → Ω → α} (hindep : iIndepFun X μ) (hX : ∀ i, HasLaw (X i) (P θ₀) μ)
    {θ_hat_fn : ∀ n, (Fin n → α) → ℝ}
    (hmle : ∀ n, Ch09.IsMLE (Ch09.logLikelihoodSum f) (θ_hat_fn n))
    (hmeas : ∀ n, AEMeasurable (fun ω ↦ θ_hat_fn n (fun i : Fin n ↦ X i.val ω)) μ)
    (hlog_meas : ∀ n, AEMeasurable (fun ω ↦ Ch09.logLikelihoodSum f
      (θ_hat_fn n (fun i : Fin n ↦ X i.val ω)) (fun i : Fin n ↦ X i.val ω)) μ)
    (hcons : Ch06.IsWeaklyConsistent μ (fun n ω ↦ θ_hat_fn n (fun i : Fin n ↦ X i.val ω)) θ₀)
    (hscore_eq : Tendsto (fun n ↦ μ {ω | ∑ i ∈ Finset.range n,
      Ch09.scoreFunction f (θ_hat_fn n (fun i : Fin n ↦ X i.val ω)) (X i ω) ≠ 0})
      atTop (𝓝 0))
    (hlog_diff : ∃ r₁ > 0, ∀ i ω t, t ∈ Metric.ball θ₀ r₁ →
      HasDerivAt (fun u ↦ Real.log (f u (X i ω))) (Ch09.scoreFunction f t (X i ω)) t)
    (hdiff : ∃ r > 0, ∀ i ω t, t ∈ Metric.ball θ₀ r →
      HasDerivAt (fun u ↦ Ch09.scoreFunction f u (X i ω))
        (deriv (fun u ↦ Ch09.scoreFunction f u (X i ω)) t) t)
    (hhess : ∀ ε > 0, ∃ δ > 0, Tendsto (fun (n : ℕ) ↦ μ {ω | ∃ t ∈ Metric.ball θ₀ δ,
      ε ≤ |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        deriv (fun u ↦ Ch09.scoreFunction f u (X i ω)) t +
        TauCeti.fisherInformation P f θ₀|}) atTop (𝓝 0))
    {W : Ω' → ℝ} (hW : HasLaw W (TauCeti.Probability.chiSquaredMeasure 1) μ') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ logLrtStat (Ch09.logLikelihoodSum f) {θ₀}
        (fun i : Fin n ↦ X i.val ω))
      atTop W (fun _ ↦ μ) μ' := by
  have hwilks := wilks_theorem_simple_1d hreg hindep hX hmeas hlog_meas hcons hscore_eq
    hlog_diff hdiff hhess hW
  refine hwilks.congr (fun n ↦ .of_forall fun ω ↦ ?_) EventuallyEq.rfl
  exact (logLrtStat_eq_of_isMLE_on (hmle n) (fun _ ↦ rfl)
    (fun _ θ hθ ↦ by rw [Set.mem_singleton_iff.mp hθ]) _).symm

private lemma inner_toEuclideanLin_sqrt_self {r : ℕ} {I₀ : Matrix (Fin r) (Fin r) ℝ}
    (hI₀ : I₀.PosDef) (x : EuclideanSpace ℝ (Fin r)) :
    ⟪(CFC.sqrt I₀).toEuclideanLin x, (CFC.sqrt I₀).toEuclideanLin x⟫ =
      ⟪x, I₀.toEuclideanLin x⟫ := by
  have hsymm : (CFC.sqrt I₀)ᵀ = CFC.sqrt I₀ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg I₀)).isHermitian.eq
  have hsq : CFC.sqrt I₀ * CFC.sqrt I₀ = I₀ :=
    CFC.sqrt_mul_sqrt_self I₀ hI₀.posSemidef.nonneg
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, star_trivial]
  simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp]
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm, Matrix.mulVec_mulVec, hsq]

private lemma inner_toEuclideanLin_sqrt_eq {r : ℕ} {I₀ : Matrix (Fin r) (Fin r) ℝ}
    (u v : EuclideanSpace ℝ (Fin r)) :
    ⟪(CFC.sqrt I₀).toEuclideanLin u, v⟫ = ⟪u, (CFC.sqrt I₀).toEuclideanLin v⟫ := by
  have hsymm : (CFC.sqrt I₀)ᵀ = CFC.sqrt I₀ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg I₀)).isHermitian.eq
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, star_trivial]
  simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp]
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm]

private lemma toEuclideanLin_sqrt_inv_sqrt {r : ℕ} {I₀ : Matrix (Fin r) (Fin r) ℝ}
    (hI₀ : I₀.PosDef) (x : EuclideanSpace ℝ (Fin r)) :
    (CFC.sqrt I₀).toEuclideanLin ((CFC.sqrt I₀)⁻¹.toEuclideanLin x) = x := by
  have hmul : CFC.sqrt I₀ * (CFC.sqrt I₀)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ hI₀.isUnit_det_sqrt
  ext i
  simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp]
  rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]

private lemma toEuclideanLin_inv_sqrt_sqrt {r : ℕ} {I₀ : Matrix (Fin r) (Fin r) ℝ}
    (hI₀ : I₀.PosDef) (x : EuclideanSpace ℝ (Fin r)) :
    (CFC.sqrt I₀)⁻¹.toEuclideanLin ((CFC.sqrt I₀).toEuclideanLin x) = x := by
  have hmul : (CFC.sqrt I₀)⁻¹ * CFC.sqrt I₀ = 1 :=
    Matrix.nonsing_inv_mul _ hI₀.isUnit_det_sqrt
  ext i
  simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp]
  rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]

private lemma toEuclideanLin_sqrt_sqrt {r : ℕ} {I₀ : Matrix (Fin r) (Fin r) ℝ}
    (hI₀ : I₀.PosDef) (x : EuclideanSpace ℝ (Fin r)) :
    (CFC.sqrt I₀).toEuclideanLin ((CFC.sqrt I₀).toEuclideanLin x) = I₀.toEuclideanLin x := by
  have hsq : CFC.sqrt I₀ * CFC.sqrt I₀ = I₀ :=
    CFC.sqrt_mul_sqrt_self I₀ hI₀.posSemidef.nonneg
  ext i
  simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp]
  rw [Matrix.mulVec_mulVec, hsq]

private lemma toEuclideanLin_sub {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (A - B).toEuclideanLin x = A.toEuclideanLin x - B.toEuclideanLin x := by
  ext i
  rw [Matrix.toLpLin_apply, PiLp.sub_apply, Matrix.toLpLin_apply, Matrix.toLpLin_apply,
    WithLp.ofLp_toLp, WithLp.ofLp_toLp, WithLp.ofLp_toLp, Matrix.sub_mulVec, Pi.sub_apply]

private lemma posDef_coercivity {r : ℕ} {I₀ : Matrix (Fin r) (Fin r) ℝ} (hI₀ : I₀.PosDef) :
    ∃ c₀ > (0 : ℝ), ∀ x : EuclideanSpace ℝ (Fin r), c₀ * ‖x‖ ^ 2 ≤ ⟪x, I₀.toEuclideanLin x⟫ := by
  let B : EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r) :=
    (CFC.sqrt I₀)⁻¹.toEuclideanLin.toContinuousLinearMap
  let C₁ : ℝ := ‖B‖ + 1
  have hC₁ : 0 < C₁ := by positivity
  refine ⟨(C₁ ^ 2)⁻¹, by positivity, fun x ↦ ?_⟩
  have hx_eq : B ((CFC.sqrt I₀).toEuclideanLin x) = x := toEuclideanLin_inv_sqrt_sqrt hI₀ x
  have hx_le : ‖x‖ ≤ C₁ * ‖(CFC.sqrt I₀).toEuclideanLin x‖ := by
    calc ‖x‖ = ‖B ((CFC.sqrt I₀).toEuclideanLin x)‖ := by rw [hx_eq]
      _ ≤ ‖B‖ * ‖(CFC.sqrt I₀).toEuclideanLin x‖ := B.le_opNorm _
      _ ≤ C₁ * ‖(CFC.sqrt I₀).toEuclideanLin x‖ := by
          gcongr
          linarith
  have hx_sq : ‖x‖ ^ 2 ≤ C₁ ^ 2 * ‖(CFC.sqrt I₀).toEuclideanLin x‖ ^ 2 := by
    calc ‖x‖ ^ 2 ≤ (C₁ * ‖(CFC.sqrt I₀).toEuclideanLin x‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hx_le 2
      _ = C₁ ^ 2 * ‖(CFC.sqrt I₀).toEuclideanLin x‖ ^ 2 := by ring
  rw [← real_inner_self_eq_norm_sq ((CFC.sqrt I₀).toEuclideanLin x),
    inner_toEuclideanLin_sqrt_self hI₀] at hx_sq
  rw [inv_mul_le_iff₀ (sq_pos_of_pos hC₁)]
  exact hx_sq

private lemma matrix_toEuclideanCLM_opNorm_le {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    ‖M.toEuclideanLin.toContinuousLinearMap‖ ≤ ∑ i : Fin m, ∑ j : Fin n, |M i j| := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _) fun x ↦ ?_
  have hdecomp : M.toEuclideanLin x =
      ∑ i : Fin m, ((M *ᵥ x.ofLp) i) • WithLp.toLp 2 (Pi.single i (1 : ℝ)) := by
    ext k
    rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, WithLp.ofLp_sum, Finset.sum_apply,
      Finset.sum_eq_single k]
    · simp only [PiLp.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
    · intro i _ hi
      simp only [PiLp.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hi.symm, mul_zero]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  have hunit : ∀ i : Fin m,
      ‖(WithLp.toLp 2 (Pi.single i (1 : ℝ)) : EuclideanSpace ℝ (Fin m))‖ = 1 := fun i ↦ by
    rw [EuclideanSpace.norm_eq, Finset.sum_eq_single i]
    · simp [Pi.single_eq_same]
    · intro k _ hk
      simp [Pi.single_eq_of_ne hk]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  calc ‖M.toEuclideanLin.toContinuousLinearMap x‖
      = ‖M.toEuclideanLin x‖ := rfl
    _ = ‖∑ i : Fin m, ((M *ᵥ x.ofLp) i) • WithLp.toLp 2 (Pi.single i (1 : ℝ))‖ := by
        rw [hdecomp]
    _ ≤ ∑ i : Fin m, ‖((M *ᵥ x.ofLp) i) •
          (WithLp.toLp 2 (Pi.single i (1 : ℝ)) : EuclideanSpace ℝ (Fin m))‖ := norm_sum_le _ _
    _ = ∑ i : Fin m, |(M *ᵥ x.ofLp) i| := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs, hunit i, mul_one]
    _ ≤ ∑ i : Fin m, ∑ j : Fin n, |M i j| * ‖x‖ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        calc |(M *ᵥ x.ofLp) i| = |∑ j : Fin n, M i j * x j| := rfl
          _ ≤ ∑ j : Fin n, |M i j * x j| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j : Fin n, |M i j| * ‖x‖ := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x j) (abs_nonneg _)
    _ = (∑ i : Fin m, ∑ j : Fin n, |M i j|) * ‖x‖ := by
        simp only [← Finset.sum_mul]

private lemma isLittleOP_congr_fun {Ω ι E : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup E]
    {μ : Measure Ω} {X Y : ι → Ω → E} {l : Filter ι} {r : ι → ℝ}
    (hXY : ∀ i ω, X i ω = Y i ω) (hX : IsLittleOP μ X l r) :
    IsLittleOP μ Y l r := by
  have heq : Y = X := funext fun i ↦ funext fun ω ↦ (hXY i ω).symm
  exact heq ▸ hX

private lemma isLittleOP_finsetSum {Ω ι α E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {μ : Measure Ω} {s : Finset α} {X : α → ι → Ω → E}
    {l : Filter ι} {r : ι → ℝ} (hX : ∀ a ∈ s, IsLittleOP μ (X a) l r) :
    IsLittleOP μ (fun i ω ↦ ∑ a ∈ s, X a i ω) l r := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro δ hδ
      simp only [Finset.sum_empty, norm_zero]
      have hempty : ∀ i, {ω : Ω | δ * |r i| < (0 : ℝ)} = ∅ := fun i ↦ by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        exact mul_nonneg hδ.le (abs_nonneg _)
      simp only [hempty, measure_empty]
      exact tendsto_const_nhds
  | insert a s ha ih =>
      have ha' : IsLittleOP μ (X a) l r := hX a (Finset.mem_insert_self a s)
      have hs' : IsLittleOP μ (fun i ω ↦ ∑ b ∈ s, X b i ω) l r :=
        ih fun b hb ↦ hX b (Finset.mem_insert_of_mem hb)
      refine isLittleOP_congr_fun (fun i ω ↦ (Finset.sum_insert ha).symm) (ha'.add hs')

private lemma isLittleOP_matrix_sub_of_tendstoInMeasure {Ω : Type*} {r : ℕ} [MeasurableSpace Ω]
    {μ : Measure Ω} {H : ℕ → Ω → Matrix (Fin r) (Fin r) ℝ} {I₀ : Matrix (Fin r) (Fin r) ℝ}
    (hH_prob : ∀ i j, TendstoInMeasure μ (fun n ω ↦ H n ω i j) atTop (fun _ ↦ I₀ i j)) :
    IsLittleOP μ (fun n ω ↦ (H n ω - I₀).toEuclideanLin.toContinuousLinearMap)
      atTop (fun _ ↦ 1) := by
  have hsum_o1 : IsLittleOP μ (fun n ω ↦ ∑ i : Fin r, ∑ j : Fin r, |H n ω i j - I₀ i j|)
      atTop (fun _ ↦ 1) := by
    refine isLittleOP_finsetSum fun i _ ↦ isLittleOP_finsetSum fun j _ ↦ ?_
    rw [isLittleOP_one_iff_tendstoInMeasure, tendstoInMeasure_iff_norm]
    intro ε hε
    have ht := tendstoInMeasure_iff_dist.mp (hH_prob i j) ε hε
    simp only [Real.dist_eq] at ht
    simpa only [Pi.zero_apply, sub_zero, Real.norm_eq_abs, abs_abs] using ht
  refine isLittleOP_of_norm_le (.of_forall fun n ω ↦ ?_) hsum_o1
  exact (matrix_toEuclideanCLM_opNorm_le (H n ω - I₀)).trans_eq
    (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ rfl)

private lemma subspace_score_perturbation_isLittleOP {Ω : Type*} {r : ℕ} [MeasurableSpace Ω]
    {μ : Measure Ω} {I₀ : Matrix (Fin r) (Fin r) ℝ} (hI₀ : I₀.PosDef)
    (V₀ : Submodule ℝ (EuclideanSpace ℝ (Fin r)))
    {δ S : ℕ → Ω → EuclideanSpace ℝ (Fin r)} {H : ℕ → Ω → Matrix (Fin r) (Fin r) ℝ}
    (hδ_mem : ∀ n ω, δ n ω ∈ V₀)
    (hS_BigO : IsBigOP μ S atTop (fun _ ↦ 1))
    (hH_prob : ∀ i j, TendstoInMeasure μ (fun n ω ↦ H n ω i j) atTop (fun _ ↦ I₀ i j))
    (h_proj_taylor : IsLittleOP μ
      (fun n ω ↦ V₀.starProjection ((H n ω).toEuclideanLin (δ n ω) - S n ω))
      atTop (fun _ ↦ 1)) :
    let W₀ : Submodule ℝ (EuclideanSpace ℝ (Fin r)) := V₀.map (CFC.sqrt I₀).toEuclideanLin
    let I₀_inv_sqrt : EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r) :=
      (CFC.sqrt I₀)⁻¹.toEuclideanLin.toContinuousLinearMap
    IsLittleOP μ
      (fun n ω ↦ δ n ω - I₀_inv_sqrt (W₀.starProjection (I₀_inv_sqrt (S n ω))))
      atTop (fun _ ↦ 1) := by
  intro W₀ I₀_inv_sqrt
  let δ_star : ℕ → Ω → EuclideanSpace ℝ (Fin r) := fun n ω ↦
    I₀_inv_sqrt (W₀.starProjection (I₀_inv_sqrt (S n ω)))
  let P_lin : EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r) :=
    I₀_inv_sqrt.comp (W₀.starProjection.comp I₀_inv_sqrt)
  have hδ_star_BigO : IsBigOP μ δ_star atTop (fun _ ↦ 1) :=
    isBigOP_clm_comp P_lin hS_BigO
  have hδ_star_mem : ∀ n ω, δ_star n ω ∈ V₀ := fun n ω ↦ by
    have hmemW : W₀.starProjection (I₀_inv_sqrt (S n ω)) ∈ W₀ := by
      rw [Submodule.starProjection_apply]
      exact (W₀.orthogonalProjectionOnto _).property
    rcases hmemW with ⟨v, hv, hv_eq⟩
    have hveq : δ_star n ω = v := by
      dsimp only [δ_star]
      rw [← hv_eq]
      exact toEuclideanLin_inv_sqrt_sqrt hI₀ v
    exact hveq ▸ hv
  have hstar_proj_eq : ∀ n ω,
      V₀.starProjection (I₀.toEuclideanLin (δ_star n ω) - S n ω) = 0 := fun n ω ↦ by
    rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal]
    intro v hv
    let z : EuclideanSpace ℝ (Fin r) := I₀_inv_sqrt (S n ω)
    have hIδ : I₀.toEuclideanLin (δ_star n ω) =
        (CFC.sqrt I₀).toEuclideanLin (W₀.starProjection z) := by
      dsimp only [δ_star, z, I₀_inv_sqrt]
      rw [LinearMap.coe_toContinuousLinearMap', ← toEuclideanLin_sqrt_sqrt hI₀,
        toEuclideanLin_sqrt_inv_sqrt hI₀]
    have hS_eq : S n ω = (CFC.sqrt I₀).toEuclideanLin z :=
      (toEuclideanLin_sqrt_inv_sqrt hI₀ (S n ω)).symm
    rw [hIδ, hS_eq, ← map_sub, ← inner_toEuclideanLin_sqrt_eq]
    have hvW : (CFC.sqrt I₀).toEuclideanLin v ∈ W₀ := ⟨v, hv, rfl⟩
    have horth : z - W₀.starProjection z ∈ W₀ᗮ := Submodule.sub_starProjection_mem_orthogonal z
    have h0 := (Submodule.mem_orthogonal _ _).mp horth _ hvW
    rw [← neg_sub z (W₀.starProjection z), inner_neg_right, h0, neg_zero]
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := posDef_coercivity hI₀
  let D_H : ℕ → Ω → EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r) :=
    fun n ω ↦ (H n ω - I₀).toEuclideanLin.toContinuousLinearMap
  have hDH_o1 : IsLittleOP μ D_H atTop (fun _ ↦ 1) :=
    isLittleOP_matrix_sub_of_tendstoInMeasure hH_prob
  let R : ℕ → Ω → ℝ := fun n ω ↦
    (2 / c₀) * (‖D_H n ω‖ * ‖δ_star n ω‖ +
      ‖V₀.starProjection ((H n ω).toEuclideanLin (δ n ω) - S n ω)‖)
  have hDH_norm : IsLittleOP μ (fun n ω ↦ ‖D_H n ω‖) atTop (fun _ ↦ 1) :=
    isLittleOP_norm hDH_o1
  have hprod_o1 : IsLittleOP μ (fun n ω ↦ ‖D_H n ω‖ * ‖δ_star n ω‖) atTop (fun _ ↦ 1) := by
    refine isLittleOP_congr_fun (fun n ω ↦ mul_comm _ _) ?_
    simpa only [one_mul] using (isBigOP_norm hδ_star_BigO).mul_isLittleOP hDH_norm
  have hR_o1 : IsLittleOP μ R atTop (fun _ ↦ 1) := by
    have hsum_o1 := hprod_o1.add (isLittleOP_norm h_proj_taylor)
    intro ε hε
    have hc2 : 0 < 2 / c₀ := div_pos two_pos hc₀_pos
    refine (hsum_o1 (ε / (2 / c₀)) (div_pos hε hc2)).congr' (Eventually.of_forall fun n ↦ ?_)
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq, abs_one, mul_one, R, Real.norm_eq_abs, abs_mul,
      abs_of_pos hc2]
    rw [abs_of_nonneg (add_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)),
      div_lt_iff₀' hc2]
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro γ hγ
  by_cases hγ_top : γ = ⊤
  · exact Eventually.of_forall fun _ ↦ hγ_top ▸ le_top
  have hγ_pos : 0 < γ.toReal := ENNReal.toReal_pos hγ.ne' hγ_top
  have hF1 := (hDH_o1 (c₀ / 2) (half_pos hc₀_pos)).eventually
    (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hγ_pos)))
  have hF2 := (hR_o1 ε hε).eventually
    (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hγ_pos)))
  filter_upwards [hF1, hF2] with n hn1 hn2
  have hsub : {ω | ε * |(1 : ℝ)| < ‖δ n ω - δ_star n ω‖} ⊆
      {ω | (c₀ / 2) * |(1 : ℝ)| < ‖D_H n ω‖} ∪ {ω | ε * |(1 : ℝ)| < ‖R n ω‖} := by
    intro ω hω
    simp only [Set.mem_union, Set.mem_ofPred_eq, abs_one, mul_one] at hω ⊢
    by_contra! hnot
    obtain ⟨hDH_le, hR_le⟩ := hnot
    let e : EuclideanSpace ℝ (Fin r) := δ n ω - δ_star n ω
    have he_mem : e ∈ V₀ := V₀.sub_mem (hδ_mem n ω) (hδ_star_mem n ω)
    have hcoer : c₀ * ‖e‖ ^ 2 ≤ ⟪e, I₀.toEuclideanLin e⟫ := hc₀ e
    have he_proj : ⟪e, I₀.toEuclideanLin e⟫ = ⟪e, V₀.starProjection (I₀.toEuclideanLin e)⟫ := by
      have h1 : V₀.starProjection e = e := Submodule.starProjection_eq_self_iff.mpr he_mem
      calc ⟪e, I₀.toEuclideanLin e⟫ = ⟪V₀.starProjection e, I₀.toEuclideanLin e⟫ := by rw [h1]
        _ = ⟪e, V₀.starProjection (I₀.toEuclideanLin e)⟫ := by
            rw [Submodule.inner_starProjection_left_eq_right]
    have hDH_apply : D_H n ω (δ n ω) =
        (H n ω).toEuclideanLin (δ n ω) - I₀.toEuclideanLin (δ n ω) :=
      toEuclideanLin_sub _ _ _
    have hsplit : I₀.toEuclideanLin e =
        -(D_H n ω (δ n ω)) + ((H n ω).toEuclideanLin (δ n ω) - S n ω) -
          (I₀.toEuclideanLin (δ_star n ω) - S n ω) := by
      rw [hDH_apply]
      dsimp only [e]
      rw [map_sub]
      abel
    have hproj_eq : V₀.starProjection (I₀.toEuclideanLin e) =
        V₀.starProjection (-(D_H n ω (δ n ω))) +
          V₀.starProjection ((H n ω).toEuclideanLin (δ n ω) - S n ω) := by
      rw [hsplit, map_sub, map_add, hstar_proj_eq n ω, sub_zero]
    have hproj_norm : ∀ x : EuclideanSpace ℝ (Fin r), ‖V₀.starProjection x‖ ≤ ‖x‖ := fun x ↦ by
      have hp := Submodule.norm_sq_eq_add_norm_sq_starProjection x V₀
      have hle : ‖V₀.starProjection x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
        linarith [sq_nonneg ‖V₀ᗮ.starProjection x‖]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hle
    have hδ_norm : ‖δ n ω‖ ≤ ‖e‖ + ‖δ_star n ω‖ := by
      calc ‖δ n ω‖ = ‖e + δ_star n ω‖ := by simp [e]
        _ ≤ ‖e‖ + ‖δ_star n ω‖ := norm_add_le _ _
    have hbd : c₀ * ‖e‖ ^ 2 ≤ ‖e‖ * (‖D_H n ω‖ * (‖e‖ + ‖δ_star n ω‖) +
        ‖V₀.starProjection ((H n ω).toEuclideanLin (δ n ω) - S n ω)‖) := by
      calc c₀ * ‖e‖ ^ 2 ≤ ⟪e, V₀.starProjection (I₀.toEuclideanLin e)⟫ := he_proj ▸ hcoer
        _ ≤ ‖e‖ * ‖V₀.starProjection (I₀.toEuclideanLin e)‖ :=
            (le_abs_self _).trans (abs_real_inner_le_norm _ _)
        _ ≤ ‖e‖ * (‖V₀.starProjection (-(D_H n ω (δ n ω)))‖ +
              ‖V₀.starProjection ((H n ω).toEuclideanLin (δ n ω) - S n ω)‖) := by
            gcongr
            rw [hproj_eq]
            exact norm_add_le _ _
        _ ≤ ‖e‖ * (‖-(D_H n ω (δ n ω))‖ +
              ‖V₀.starProjection ((H n ω).toEuclideanLin (δ n ω) - S n ω)‖) := by
            gcongr
            exact hproj_norm _
        _ ≤ ‖e‖ * (‖D_H n ω‖ * (‖e‖ + ‖δ_star n ω‖) +
              ‖V₀.starProjection ((H n ω).toEuclideanLin (δ n ω) - S n ω)‖) := by
            gcongr
            rw [norm_neg]
            exact ((D_H n ω).le_opNorm (δ n ω)).trans
              (mul_le_mul_of_nonneg_left hδ_norm (norm_nonneg _))
    have he_le_R : ‖e‖ ≤ R n ω := by
      by_cases he0 : e = 0
      · rw [he0, norm_zero]
        dsimp only [R]
        positivity
      · have he_pos : 0 < ‖e‖ := norm_pos_iff.mpr he0
        have hbd' : ‖e‖ * (c₀ * ‖e‖) ≤ ‖e‖ * (‖D_H n ω‖ * (‖e‖ + ‖δ_star n ω‖) +
            ‖V₀.starProjection ((H n ω).toEuclideanLin (δ n ω) - S n ω)‖) := by
          calc ‖e‖ * (c₀ * ‖e‖) = c₀ * ‖e‖ ^ 2 := by ring
            _ ≤ _ := hbd
        have hlin : c₀ * ‖e‖ ≤ ‖D_H n ω‖ * (‖e‖ + ‖δ_star n ω‖) +
            ‖V₀.starProjection ((H n ω).toEuclideanLin (δ n ω) - S n ω)‖ :=
          le_of_mul_le_mul_left hbd' he_pos
        have hDH_mul : ‖D_H n ω‖ * ‖e‖ ≤ (c₀ / 2) * ‖e‖ :=
          mul_le_mul_of_nonneg_right hDH_le (norm_nonneg _)
        have hhalf : (c₀ / 2) * ‖e‖ ≤ ‖D_H n ω‖ * ‖δ_star n ω‖ +
            ‖V₀.starProjection ((H n ω).toEuclideanLin (δ n ω) - S n ω)‖ := by
          linarith
        dsimp only [R]
        calc ‖e‖ = (2 / c₀) * ((c₀ / 2) * ‖e‖) := by field_simp [hc₀_pos.ne']
          _ ≤ (2 / c₀) * (‖D_H n ω‖ * ‖δ_star n ω‖ +
                ‖V₀.starProjection ((H n ω).toEuclideanLin (δ n ω) - S n ω)‖) :=
              mul_le_mul_of_nonneg_left hhalf (by positivity)
    have hR_nonneg : 0 ≤ R n ω := by
      dsimp only [R]
      positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hR_nonneg] at hR_le
    exact hω.not_ge (he_le_R.trans hR_le)
  calc μ {ω | ε * |(1 : ℝ)| < ‖δ n ω - δ_star n ω‖}
      ≤ μ ({ω | (c₀ / 2) * |(1 : ℝ)| < ‖D_H n ω‖} ∪ {ω | ε * |(1 : ℝ)| < ‖R n ω‖}) :=
        measure_mono hsub
    _ ≤ μ {ω | (c₀ / 2) * |(1 : ℝ)| < ‖D_H n ω‖} + μ {ω | ε * |(1 : ℝ)| < ‖R n ω‖} :=
        measure_union_le _ _
    _ ≤ ENNReal.ofReal (γ.toReal / 2) + ENNReal.ofReal (γ.toReal / 2) :=
        add_le_add hn1.le hn2.le
    _ = γ := by
        rw [← ENNReal.ofReal_add (half_pos hγ_pos).le (half_pos hγ_pos).le, add_halves,
          ENNReal.ofReal_toReal hγ_top]

private lemma isLittleOP_neg {Ω ι E : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup E]
    {μ : Measure Ω} {X : ι → Ω → E} {l : Filter ι} {r : ι → ℝ}
    (hX : IsLittleOP μ X l r) :
    IsLittleOP μ (fun i ω ↦ -X i ω) l r := by
  intro δ hδ
  refine (hX δ hδ).congr' (Eventually.of_forall fun i ↦ ?_)
  congr 1; ext ω
  simp only [Set.mem_ofPred_eq, norm_neg]

private lemma isLittleOP_sub {Ω ι E : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup E]
    {μ : Measure Ω} {X Y : ι → Ω → E} {l : Filter ι} {r : ι → ℝ}
    (hX : IsLittleOP μ X l r) (hY : IsLittleOP μ Y l r) :
    IsLittleOP μ (fun i ω ↦ X i ω - Y i ω) l r := by
  simpa only [sub_eq_add_neg] using hX.add (isLittleOP_neg hY)

private lemma isBigOP_neg {Ω ι E : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup E]
    {μ : Measure Ω} {X : ι → Ω → E} {l : Filter ι} {r : ι → ℝ}
    (hX : IsBigOP μ X l r) :
    IsBigOP μ (fun i ω ↦ -X i ω) l r := by
  intro ε hε
  obtain ⟨M, hM, hFM⟩ := hX ε hε
  refine ⟨M, hM, ?_⟩
  filter_upwards [hFM] with i hi
  refine le_trans (le_of_eq ?_) hi
  congr 2
  ext ω
  simp only [norm_neg]

private lemma isBigOP_sub {Ω ι E : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup E]
    {μ : Measure Ω} {X Y : ι → Ω → E} {l : Filter ι} {r : ι → ℝ}
    (hX : IsBigOP μ X l r) (hY : IsBigOP μ Y l r) :
    IsBigOP μ (fun i ω ↦ X i ω - Y i ω) l r := by
  simpa only [sub_eq_add_neg] using hX.add (isBigOP_neg hY)

private lemma isLittleOP_opNorm_apply {Ω ι E F : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure Ω} {A : ι → Ω → E →L[ℝ] F} {X : ι → Ω → E} {l : Filter ι}
    (hA : IsLittleOP μ A l (fun _ ↦ 1)) (hX : IsBigOP μ X l (fun _ ↦ 1)) :
    IsLittleOP μ (fun i ω ↦ A i ω (X i ω)) l (fun _ ↦ 1) := by
  have hmul : IsLittleOP μ (fun i ω ↦ ‖X i ω‖ * ‖A i ω‖) l (fun _ ↦ 1) := by
    simpa only [one_mul] using (isBigOP_norm hX).mul_isLittleOP (isLittleOP_norm hA)
  refine isLittleOP_of_norm_le (.of_forall fun i ω ↦ ?_) hmul
  calc ‖A i ω (X i ω)‖ ≤ ‖A i ω‖ * ‖X i ω‖ := (A i ω).le_opNorm (X i ω)
    _ = ‖X i ω‖ * ‖A i ω‖ := mul_comm _ _

private lemma isBigOP_of_sub_isLittleOP {Ω ι E : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] {μ : Measure Ω} {X Y : ι → Ω → E} {l : Filter ι} {r : ι → ℝ}
    (hdiff : IsLittleOP μ (fun i ω ↦ X i ω - Y i ω) l r) (hY : IsBigOP μ Y l r) :
    IsBigOP μ X l r := by
  simpa only [sub_add_cancel] using hdiff.isBigOP.add hY

private lemma isLittleOP_sq_of_isLittleOP {Ω ι E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {μ : Measure Ω} {X : ι → Ω → E} {l : Filter ι}
    (hX : IsLittleOP μ X l (fun _ ↦ 1)) :
    IsLittleOP μ (fun i ω ↦ ‖X i ω‖ ^ 2) l (fun _ ↦ 1) := by
  have hmul : IsLittleOP μ (fun i ω ↦ ‖X i ω‖ * ‖X i ω‖) l (fun _ ↦ 1) := by
    simpa only [one_mul] using (isBigOP_norm hX.isBigOP).mul_isLittleOP (isLittleOP_norm hX)
  refine isLittleOP_of_norm_le (.of_forall fun i ω ↦ ?_) hmul
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]

private lemma quad_diff_identity {r : ℕ} {I₀ H : Matrix (Fin r) (Fin r) ℝ}
    (hI₀ : I₀.PosDef) (s δ : EuclideanSpace ℝ (Fin r)) :
    2 * ⟪s, δ⟫ - ⟪H.toEuclideanLin δ, δ⟫ =
      (‖(CFC.sqrt I₀)⁻¹.toEuclideanLin s‖ ^ 2 -
        ‖(CFC.sqrt I₀)⁻¹.toEuclideanLin s - (CFC.sqrt I₀).toEuclideanLin δ‖ ^ 2) -
        ⟪(H - I₀).toEuclideanLin δ, δ⟫ := by
  let z := (CFC.sqrt I₀)⁻¹.toEuclideanLin s
  let u := (CFC.sqrt I₀).toEuclideanLin δ
  have hzu : ‖z‖ ^ 2 - ‖z - u‖ ^ 2 = 2 * ⟪z, u⟫ - ‖u‖ ^ 2 := by
    rw [norm_sub_sq_real]
    ring
  have hinner_zu : ⟪z, u⟫ = ⟪s, δ⟫ := by
    dsimp only [z, u]
    rw [← inner_toEuclideanLin_sqrt_eq, toEuclideanLin_sqrt_inv_sqrt hI₀]
  have hnorm_u : ‖u‖ ^ 2 = ⟪I₀.toEuclideanLin δ, δ⟫ := by
    dsimp only [u]
    rw [← real_inner_self_eq_norm_sq, inner_toEuclideanLin_sqrt_self hI₀, real_inner_comm]
  rw [hzu, hinner_zu, hnorm_u, toEuclideanLin_sub, inner_sub_left]
  ring

private lemma wilks_quad_approx_alg {r : ℕ} {I₀ H H₀ : Matrix (Fin r) (Fin r) ℝ}
    (hI₀ : I₀.PosDef) (W₀ : Submodule ℝ (EuclideanSpace ℝ (Fin r)))
    (s δ δ₀ : EuclideanSpace ℝ (Fin r)) (ℓ ℓ₀ ℓθ₀ : ℝ) :
    ((2 * (ℓ - ℓθ₀) - (2 * ⟪s, δ⟫ - ⟪H.toEuclideanLin δ, δ⟫)) -
      ⟪(H - I₀).toEuclideanLin δ, δ⟫ -
      ‖(CFC.sqrt I₀)⁻¹.toEuclideanLin s - (CFC.sqrt I₀).toEuclideanLin δ‖ ^ 2) -
    ((2 * (ℓ₀ - ℓθ₀) - (2 * ⟪s, δ₀⟫ - ⟪H₀.toEuclideanLin δ₀, δ₀⟫)) -
      ⟪(H₀ - I₀).toEuclideanLin δ₀, δ₀⟫ -
      (‖(CFC.sqrt I₀)⁻¹.toEuclideanLin s - (CFC.sqrt I₀).toEuclideanLin δ₀‖ ^ 2 -
        ‖W₀ᗮ.starProjection ((CFC.sqrt I₀)⁻¹.toEuclideanLin s)‖ ^ 2)) =
    2 * (ℓ - ℓ₀) -
      (‖(CFC.sqrt I₀)⁻¹.toEuclideanLin s‖ ^ 2 -
        ‖W₀.orthogonalProjectionOnto ((CFC.sqrt I₀)⁻¹.toEuclideanLin s)‖ ^ 2) := by
  have hq1 := quad_diff_identity hI₀ (H := H) s δ
  have hq0 := quad_diff_identity hI₀ (H := H₀) s δ₀
  have hpy := Submodule.norm_sq_eq_add_norm_sq_projection
    ((CFC.sqrt I₀)⁻¹.toEuclideanLin s) W₀
  have hnorm_orth : ‖W₀ᗮ.starProjection ((CFC.sqrt I₀)⁻¹.toEuclideanLin s)‖ =
      ‖W₀ᗮ.orthogonalProjectionOnto ((CFC.sqrt I₀)⁻¹.toEuclideanLin s)‖ := by
    rw [← Submodule.norm_coe, ← Submodule.starProjection_apply]
  rw [hq1, hq0, hnorm_orth]
  linarith

private lemma wilks_unrest_BigO_and_o1 {Ω : Type*} {r : ℕ} [MeasurableSpace Ω] {μ : Measure Ω}
    {I₀ : Matrix (Fin r) (Fin r) ℝ} (hI₀ : I₀.PosDef)
    {S_n δ_n : ℕ → Ω → EuclideanSpace ℝ (Fin r)} {H_n : ℕ → Ω → Matrix (Fin r) (Fin r) ℝ}
    (hS_BigO : IsBigOP μ S_n atTop (fun _ ↦ 1))
    (hH_prob : ∀ i j, TendstoInMeasure μ (fun n ω ↦ H_n n ω i j) atTop (fun _ ↦ I₀ i j))
    (h_unrest_o1 : IsLittleOP μ
      (fun n ω ↦ (H_n n ω).toEuclideanLin (δ_n n ω) - S_n n ω) atTop (fun _ ↦ 1)) :
    IsBigOP μ δ_n atTop (fun _ ↦ 1) ∧
      IsLittleOP μ (fun n ω ↦
        (CFC.sqrt I₀)⁻¹.toEuclideanLin (S_n n ω) - (CFC.sqrt I₀).toEuclideanLin (δ_n n ω))
        atTop (fun _ ↦ 1) := by
  let I₀_sqrt := (CFC.sqrt I₀).toEuclideanLin.toContinuousLinearMap
  let I₀_inv_sqrt := (CFC.sqrt I₀)⁻¹.toEuclideanLin.toContinuousLinearMap
  let z_n : ℕ → Ω → EuclideanSpace ℝ (Fin r) := fun n ω ↦ I₀_inv_sqrt (S_n n ω)
  have hz_BigO : IsBigOP μ z_n atTop (fun _ ↦ 1) := isBigOP_clm_comp I₀_inv_sqrt hS_BigO
  have htop_proj_o1 : IsLittleOP μ
      (fun n ω ↦ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin r))).starProjection
        ((H_n n ω).toEuclideanLin (δ_n n ω) - S_n n ω)) atTop (fun _ ↦ 1) := by
    simpa only [Submodule.starProjection_top, ContinuousLinearMap.id_apply] using h_unrest_o1
  have hδ_top := subspace_score_perturbation_isLittleOP hI₀ ⊤ (fun _ _ ↦ trivial) hS_BigO
    hH_prob htop_proj_o1
  have hW_top : (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin r))).map (CFC.sqrt I₀).toEuclideanLin = ⊤ :=
    Submodule.eq_top_iff'.mpr fun x ↦ ⟨I₀_inv_sqrt x, trivial, toEuclideanLin_sqrt_inv_sqrt hI₀ x⟩
  have hδ_star_o1 : IsLittleOP μ (fun n ω ↦ δ_n n ω - I₀_inv_sqrt (z_n n ω))
      atTop (fun _ ↦ 1) := by
    simpa only [hW_top, Submodule.starProjection_top, ContinuousLinearMap.id_apply] using hδ_top
  have hδ_star_BigO : IsBigOP μ (fun n ω ↦ I₀_inv_sqrt (z_n n ω)) atTop (fun _ ↦ 1) :=
    isBigOP_clm_comp I₀_inv_sqrt hz_BigO
  refine ⟨isBigOP_of_sub_isLittleOP hδ_star_o1 hδ_star_BigO, ?_⟩
  have hcomp := isLittleOP_neg (isLittleOP_clm_comp I₀_sqrt hδ_star_o1)
  have heq : (fun n ω ↦ -(I₀_sqrt (δ_n n ω - I₀_inv_sqrt (z_n n ω)))) =
      (fun n ω ↦ (CFC.sqrt I₀)⁻¹.toEuclideanLin (S_n n ω) -
        (CFC.sqrt I₀).toEuclideanLin (δ_n n ω)) := by
    funext n ω
    rw [map_sub, show I₀_sqrt (I₀_inv_sqrt (z_n n ω)) = z_n n ω from
      toEuclideanLin_sqrt_inv_sqrt hI₀ (z_n n ω)]
    dsimp only [I₀_sqrt, I₀_inv_sqrt, z_n, LinearMap.coe_toContinuousLinearMap']
    abel
  exact heq ▸ hcomp

private lemma wilks_rest_BigO_and_o1 {Ω : Type*} {r : ℕ} [MeasurableSpace Ω] {μ : Measure Ω}
    {I₀ : Matrix (Fin r) (Fin r) ℝ} (hI₀ : I₀.PosDef)
    (V₀ : Submodule ℝ (EuclideanSpace ℝ (Fin r)))
    {S_n δ₀_n : ℕ → Ω → EuclideanSpace ℝ (Fin r)} {H₀_n : ℕ → Ω → Matrix (Fin r) (Fin r) ℝ}
    (hsub₀ : ∀ n ω, δ₀_n n ω ∈ V₀)
    (hS_BigO : IsBigOP μ S_n atTop (fun _ ↦ 1))
    (hH₀_prob : ∀ i j, TendstoInMeasure μ (fun n ω ↦ H₀_n n ω i j) atTop (fun _ ↦ I₀ i j))
    (h_rest_o1 : IsLittleOP μ
      (fun n ω ↦ V₀.starProjection ((H₀_n n ω).toEuclideanLin (δ₀_n n ω) - S_n n ω))
      atTop (fun _ ↦ 1)) :
    let W₀ : Submodule ℝ (EuclideanSpace ℝ (Fin r)) := V₀.map (CFC.sqrt I₀).toEuclideanLin
    IsBigOP μ δ₀_n atTop (fun _ ↦ 1) ∧
      IsLittleOP μ (fun n ω ↦
        ((CFC.sqrt I₀)⁻¹.toEuclideanLin (S_n n ω) - (CFC.sqrt I₀).toEuclideanLin (δ₀_n n ω)) -
          W₀ᗮ.starProjection ((CFC.sqrt I₀)⁻¹.toEuclideanLin (S_n n ω)))
        atTop (fun _ ↦ 1) := by
  intro W₀
  let I₀_sqrt := (CFC.sqrt I₀).toEuclideanLin.toContinuousLinearMap
  let I₀_inv_sqrt := (CFC.sqrt I₀)⁻¹.toEuclideanLin.toContinuousLinearMap
  let z_n : ℕ → Ω → EuclideanSpace ℝ (Fin r) := fun n ω ↦ I₀_inv_sqrt (S_n n ω)
  have hz_BigO : IsBigOP μ z_n atTop (fun _ ↦ 1) := isBigOP_clm_comp I₀_inv_sqrt hS_BigO
  have hδ₀_star_o1 := subspace_score_perturbation_isLittleOP hI₀ V₀ hsub₀ hS_BigO hH₀_prob h_rest_o1
  have hδ₀_star_BigO : IsBigOP μ (fun n ω ↦ I₀_inv_sqrt (W₀.starProjection (z_n n ω)))
      atTop (fun _ ↦ 1) :=
    isBigOP_clm_comp (I₀_inv_sqrt.comp W₀.starProjection) hz_BigO
  refine ⟨isBigOP_of_sub_isLittleOP hδ₀_star_o1 hδ₀_star_BigO, ?_⟩
  have hcomp := isLittleOP_neg (isLittleOP_clm_comp I₀_sqrt hδ₀_star_o1)
  have heq : (fun n ω ↦ -(I₀_sqrt (δ₀_n n ω - I₀_inv_sqrt (W₀.starProjection (z_n n ω))))) =
      (fun n ω ↦ ((CFC.sqrt I₀)⁻¹.toEuclideanLin (S_n n ω) -
        (CFC.sqrt I₀).toEuclideanLin (δ₀_n n ω)) -
        W₀ᗮ.starProjection ((CFC.sqrt I₀)⁻¹.toEuclideanLin (S_n n ω))) := by
    funext n ω
    have hpy : W₀.starProjection (z_n n ω) = z_n n ω - W₀ᗮ.starProjection (z_n n ω) :=
      eq_sub_of_add_eq (W₀.starProjection_add_starProjection_orthogonal (z_n n ω))
    rw [map_sub, show I₀_sqrt (I₀_inv_sqrt (W₀.starProjection (z_n n ω))) =
      W₀.starProjection (z_n n ω) from toEuclideanLin_sqrt_inv_sqrt hI₀ _, hpy]
    dsimp only [I₀_sqrt, I₀_inv_sqrt, z_n, LinearMap.coe_toContinuousLinearMap']
    abel
  exact heq ▸ hcomp

private lemma wilks_theorem_multiparameter_core {Ω Ω' Ω'' : Type*} {r : ℕ}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace Ω'']
    {μ : Measure Ω} {μ' : Measure Ω'} {μ'' : Measure Ω''}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] [IsProbabilityMeasure μ'']
    {I₀ : Matrix (Fin r) (Fin r) ℝ} (hI₀ : I₀.PosDef)
    (V₀ : Submodule ℝ (EuclideanSpace ℝ (Fin r)))
    {Z : Ω' → EuclideanSpace ℝ (Fin r)} (hZ : HasLaw Z (multivariateGaussian 0 I₀) μ')
    {S_n δ_n δ₀_n : ℕ → Ω → EuclideanSpace ℝ (Fin r)}
    {H_n H₀_n : ℕ → Ω → Matrix (Fin r) (Fin r) ℝ}
    {ℓ ℓ₀ ℓθ₀ : ℕ → Ω → ℝ}
    (hS_clt : TendstoInDistribution S_n atTop Z (fun _ ↦ μ) μ')
    (hsub₀ : ∀ n ω, δ₀_n n ω ∈ V₀)
    (hlog_meas : ∀ n, AEMeasurable (fun ω ↦ ℓ n ω - ℓ₀ n ω) μ)
    (hH_prob : ∀ i j, TendstoInMeasure μ (fun n ω ↦ H_n n ω i j) atTop (fun _ ↦ I₀ i j))
    (hH₀_prob : ∀ i j, TendstoInMeasure μ (fun n ω ↦ H₀_n n ω i j) atTop (fun _ ↦ I₀ i j))
    (h_unrest_o1 : IsLittleOP μ
      (fun n ω ↦ (H_n n ω).toEuclideanLin (δ_n n ω) - S_n n ω) atTop (fun _ ↦ 1))
    (h_rest_o1 : IsLittleOP μ
      (fun n ω ↦ V₀.starProjection ((H₀_n n ω).toEuclideanLin (δ₀_n n ω) - S_n n ω))
      atTop (fun _ ↦ 1))
    (h_ll_taylor : IsLittleOP μ (fun n ω ↦
      2 * (ℓ n ω - ℓθ₀ n ω) -
        (2 * ⟪S_n n ω, δ_n n ω⟫ - ⟪(H_n n ω).toEuclideanLin (δ_n n ω), δ_n n ω⟫))
      atTop (fun _ ↦ 1))
    (h_ll_taylor₀ : IsLittleOP μ (fun n ω ↦
      2 * (ℓ₀ n ω - ℓθ₀ n ω) -
        (2 * ⟪S_n n ω, δ₀_n n ω⟫ - ⟪(H₀_n n ω).toEuclideanLin (δ₀_n n ω), δ₀_n n ω⟫))
      atTop (fun _ ↦ 1))
    {W : Ω'' → ℝ}
    (hW : HasLaw W
      (TauCeti.Probability.chiSquaredMeasure ((r - Module.finrank ℝ V₀ : ℕ) : ℝ)) μ'') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ 2 * (ℓ n ω - ℓ₀ n ω)) atTop W (fun _ ↦ μ) μ'' := by
  have hS_BigO : IsBigOP μ S_n atTop (fun _ ↦ 1) := IsBigOP.of_tendstoInDistribution hS_clt
  let W₀ : Submodule ℝ (EuclideanSpace ℝ (Fin r)) := V₀.map (CFC.sqrt I₀).toEuclideanLin
  have hz_BigO : IsBigOP μ (fun n ω ↦ (CFC.sqrt I₀)⁻¹.toEuclideanLin (S_n n ω))
      atTop (fun _ ↦ 1) :=
    isBigOP_clm_comp ((CFC.sqrt I₀)⁻¹.toEuclideanLin.toContinuousLinearMap) hS_BigO
  obtain ⟨hδ_BigO, hu_unrest_o1⟩ := wilks_unrest_BigO_and_o1 hI₀ hS_BigO hH_prob h_unrest_o1
  obtain ⟨hδ₀_BigO, hu₀_proj_o1⟩ :=
    wilks_rest_BigO_and_o1 hI₀ V₀ hsub₀ hS_BigO hH₀_prob h_rest_o1
  have hDH_o1 : IsLittleOP μ
      (fun n ω ↦ (H_n n ω - I₀).toEuclideanLin.toContinuousLinearMap) atTop (fun _ ↦ 1) :=
    isLittleOP_matrix_sub_of_tendstoInMeasure hH_prob
  have hDH₀_o1 : IsLittleOP μ
      (fun n ω ↦ (H₀_n n ω - I₀).toEuclideanLin.toContinuousLinearMap) atTop (fun _ ↦ 1) :=
    isLittleOP_matrix_sub_of_tendstoInMeasure hH₀_prob
  have hquad_H : IsLittleOP μ
      (fun n ω ↦ ⟪(H_n n ω - I₀).toEuclideanLin (δ_n n ω), δ_n n ω⟫) atTop (fun _ ↦ 1) := by
    simpa only [LinearMap.coe_toContinuousLinearMap'] using
      isLittleOP_inner (isLittleOP_opNorm_apply hDH_o1 hδ_BigO) hδ_BigO
  have hquad_H₀ : IsLittleOP μ
      (fun n ω ↦ ⟪(H₀_n n ω - I₀).toEuclideanLin (δ₀_n n ω), δ₀_n n ω⟫) atTop (fun _ ↦ 1) := by
    simpa only [LinearMap.coe_toContinuousLinearMap'] using
      isLittleOP_inner (isLittleOP_opNorm_apply hDH₀_o1 hδ₀_BigO) hδ₀_BigO
  have hsq_unrest_o1 : IsLittleOP μ
      (fun n ω ↦ ‖(CFC.sqrt I₀)⁻¹.toEuclideanLin (S_n n ω) -
        (CFC.sqrt I₀).toEuclideanLin (δ_n n ω)‖ ^ 2)
      atTop (fun _ ↦ 1) :=
    isLittleOP_sq_of_isLittleOP hu_unrest_o1
  have hu₀_BigO : IsBigOP μ (fun n ω ↦ (CFC.sqrt I₀).toEuclideanLin (δ₀_n n ω))
      atTop (fun _ ↦ 1) :=
    isBigOP_clm_comp ((CFC.sqrt I₀).toEuclideanLin.toContinuousLinearMap) hδ₀_BigO
  have hz_diff_BigO : IsBigOP μ
      (fun n ω ↦ (CFC.sqrt I₀)⁻¹.toEuclideanLin (S_n n ω) -
        (CFC.sqrt I₀).toEuclideanLin (δ₀_n n ω))
      atTop (fun _ ↦ 1) :=
    isBigOP_sub hz_BigO hu₀_BigO
  have hz_orth_BigO : IsBigOP μ
      (fun n ω ↦ W₀ᗮ.starProjection ((CFC.sqrt I₀)⁻¹.toEuclideanLin (S_n n ω)))
      atTop (fun _ ↦ 1) :=
    isBigOP_clm_comp W₀ᗮ.starProjection hz_BigO
  have hsq_rest_o1 : IsLittleOP μ
      (fun n ω ↦ ‖(CFC.sqrt I₀)⁻¹.toEuclideanLin (S_n n ω) -
        (CFC.sqrt I₀).toEuclideanLin (δ₀_n n ω)‖ ^ 2 -
        ‖W₀ᗮ.starProjection ((CFC.sqrt I₀)⁻¹.toEuclideanLin (S_n n ω))‖ ^ 2)
      atTop (fun _ ↦ 1) :=
    isLittleOP_norm_sq_sub hu₀_proj_o1 hz_diff_BigO hz_orth_BigO
  have happrox : IsLittleOP μ
      (fun n ω ↦ 2 * (ℓ n ω - ℓ₀ n ω) -
        (‖(CFC.sqrt I₀)⁻¹.toEuclideanLin (S_n n ω)‖ ^ 2 -
          ‖(V₀.map (CFC.sqrt I₀).toEuclideanLin).orthogonalProjectionOnto
            ((CFC.sqrt I₀)⁻¹.toEuclideanLin (S_n n ω))‖ ^ 2))
      atTop (fun _ ↦ 1) := by
    have h1 := isLittleOP_sub h_ll_taylor hquad_H
    have h2 := isLittleOP_sub h1 hsq_unrest_o1
    have h3 := isLittleOP_sub h_ll_taylor₀ hquad_H₀
    have h4 := isLittleOP_sub h3 hsq_rest_o1
    have h5 := isLittleOP_sub h2 h4
    exact isLittleOP_congr_fun
      (fun n ω ↦ wilks_quad_approx_alg hI₀ W₀ (S_n n ω)
        (δ_n n ω) (δ₀_n n ω) (ℓ n ω) (ℓ₀ n ω) (ℓθ₀ n ω))
      h5
  have hlam_meas : ∀ n, AEMeasurable (fun ω ↦ 2 * (ℓ n ω - ℓ₀ n ω)) μ :=
    fun n ↦ (hlog_meas n).const_mul 2
  exact wilks_chiSquared_of_quad_approx hI₀ V₀ hZ hS_clt hlam_meas happrox hW

/-- **Wilks' Theorem (Multiparameter Affine-Null LRT)** (Wasserman, Theorem 10.22):
given positive-definite Fisher information matrix `I₀ = Ch09.fisherInfoMatrix P f θ₀`,
i.i.d. observations `Xᵢ ~ P θ₀`, an affine null hypothesis `θ₀ + V₀`, consistent/score-Taylor
expansions for the unrestricted estimator `θ_hat` and constrained estimator `θ_hat₀ ∈ θ₀ + V₀`
with first-order conditions and `H_n, H₀_n →^P I₀`, and second-order log-likelihood expansions,
the deviance `2 (ℓ_n(θ_hat n) - ℓ_n(θ_hat₀ n))` converges in distribution to
`χ²_{r - finrank ℝ V₀}`. -/
theorem wilks_theorem_multiparameter {Ω Ω' α : Type*} {r : ℕ}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace α]
    {μ : Measure Ω} {μ' : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    {P : EuclideanSpace ℝ (Fin r) → Measure α}
    {f : EuclideanSpace ℝ (Fin r) → α → ℝ} {θ₀ : EuclideanSpace ℝ (Fin r)}
    (hI₀ : (Ch09.fisherInfoMatrix P f θ₀).PosDef)
    (hmem : MemLp (Ch09.vecScore f θ₀) 2 (P θ₀))
    (hzero : ∫ x, Ch09.vecScore f θ₀ x ∂P θ₀ = 0)
    {X : ℕ → Ω → α} (hindep : iIndepFun X μ) (hX : ∀ i, HasLaw (X i) (P θ₀) μ)
    (V₀ : Submodule ℝ (EuclideanSpace ℝ (Fin r)))
    {θ_hat θ_hat₀ : ℕ → Ω → EuclideanSpace ℝ (Fin r)}
    {H_n H₀_n : ℕ → Ω → Matrix (Fin r) (Fin r) ℝ}
    (hsub₀ : ∀ n ω, θ_hat₀ n ω - θ₀ ∈ V₀)
    (hlog_meas : ∀ n, AEMeasurable (fun ω ↦
      Ch09.logLikelihoodSum f (θ_hat n ω) (fun i : Fin n ↦ X i.val ω) -
      Ch09.logLikelihoodSum f (θ_hat₀ n ω) (fun i : Fin n ↦ X i.val ω)) μ)
    (hH_prob : ∀ i j, TendstoInMeasure μ (fun n ω ↦ H_n n ω i j) atTop
      (fun _ ↦ Ch09.fisherInfoMatrix P f θ₀ i j))
    (hH₀_prob : ∀ i j, TendstoInMeasure μ (fun n ω ↦ H₀_n n ω i j) atTop
      (fun _ ↦ Ch09.fisherInfoMatrix P f θ₀ i j))
    (h_score_taylor :
      let S_n : ℕ → Ω → EuclideanSpace ℝ (Fin r) := fun n ω ↦
        √(n : ℝ) • ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ch09.vecScore f θ₀ (X i ω))
      IsLittleOP μ (fun n ω ↦
        (H_n n ω).toEuclideanLin (√(n : ℝ) • (θ_hat n ω - θ₀)) +
          √(n : ℝ) • ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ch09.vecScore f (θ_hat n ω) (X i ω)) -
          S_n n ω)
        atTop (fun _ ↦ 1))
    (hfoc : Tendsto (fun n ↦
      μ {ω | ∑ i ∈ Finset.range n, Ch09.vecScore f (θ_hat n ω) (X i ω) ≠ 0}) atTop (𝓝 0))
    (h_score_taylor₀ :
      let S_n : ℕ → Ω → EuclideanSpace ℝ (Fin r) := fun n ω ↦
        √(n : ℝ) • ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ch09.vecScore f θ₀ (X i ω))
      IsLittleOP μ (fun n ω ↦ V₀.starProjection (
        (H₀_n n ω).toEuclideanLin (√(n : ℝ) • (θ_hat₀ n ω - θ₀)) +
          √(n : ℝ) • ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ch09.vecScore f (θ_hat₀ n ω) (X i ω)) -
          S_n n ω))
        atTop (fun _ ↦ 1))
    (hfoc₀ : Tendsto (fun n ↦
      μ {ω | V₀.starProjection
        (∑ i ∈ Finset.range n, Ch09.vecScore f (θ_hat₀ n ω) (X i ω)) ≠ 0})
      atTop (𝓝 0))
    (h_ll_taylor :
      let S_n : ℕ → Ω → EuclideanSpace ℝ (Fin r) := fun n ω ↦
        √(n : ℝ) • ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ch09.vecScore f θ₀ (X i ω))
      let δ_n : ℕ → Ω → EuclideanSpace ℝ (Fin r) := fun n ω ↦ √(n : ℝ) • (θ_hat n ω - θ₀)
      IsLittleOP μ (fun n ω ↦
        2 * (Ch09.logLikelihoodSum f (θ_hat n ω) (fun i : Fin n ↦ X i.val ω) -
          Ch09.logLikelihoodSum f θ₀ (fun i : Fin n ↦ X i.val ω)) -
        (2 * ⟪S_n n ω, δ_n n ω⟫ - ⟪(H_n n ω).toEuclideanLin (δ_n n ω), δ_n n ω⟫))
        atTop (fun _ ↦ 1))
    (h_ll_taylor₀ :
      let S_n : ℕ → Ω → EuclideanSpace ℝ (Fin r) := fun n ω ↦
        √(n : ℝ) • ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ch09.vecScore f θ₀ (X i ω))
      let δ₀_n : ℕ → Ω → EuclideanSpace ℝ (Fin r) := fun n ω ↦ √(n : ℝ) • (θ_hat₀ n ω - θ₀)
      IsLittleOP μ (fun n ω ↦
        2 * (Ch09.logLikelihoodSum f (θ_hat₀ n ω) (fun i : Fin n ↦ X i.val ω) -
          Ch09.logLikelihoodSum f θ₀ (fun i : Fin n ↦ X i.val ω)) -
        (2 * ⟪S_n n ω, δ₀_n n ω⟫ - ⟪(H₀_n n ω).toEuclideanLin (δ₀_n n ω), δ₀_n n ω⟫))
        atTop (fun _ ↦ 1))
    {W : Ω' → ℝ}
    (hW : HasLaw W
      (TauCeti.Probability.chiSquaredMeasure ((r - Module.finrank ℝ V₀ : ℕ) : ℝ)) μ') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ 2 * (Ch09.logLikelihoodSum f (θ_hat n ω) (fun i : Fin n ↦ X i.val ω) -
        Ch09.logLikelihoodSum f (θ_hat₀ n ω) (fun i : Fin n ↦ X i.val ω)))
      atTop W (fun _ ↦ μ) μ' := by
  let S_n : ℕ → Ω → EuclideanSpace ℝ (Fin r) := fun n ω ↦
    √(n : ℝ) • ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ch09.vecScore f θ₀ (X i ω))
  let δ_n : ℕ → Ω → EuclideanSpace ℝ (Fin r) := fun n ω ↦ √(n : ℝ) • (θ_hat n ω - θ₀)
  let δ₀_n : ℕ → Ω → EuclideanSpace ℝ (Fin r) := fun n ω ↦ √(n : ℝ) • (θ_hat₀ n ω - θ₀)
  let μZ : Measure (EuclideanSpace ℝ (Fin r)) :=
    multivariateGaussian 0 (Ch09.fisherInfoMatrix P f θ₀)
  have hZ_law : HasLaw (id : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r)) μZ μZ :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hS_clt := Ch09.score_vec_central_limit_theorem hmem hzero hindep hX hZ_law
  have hsc_o1 : IsLittleOP μ (fun (n : ℕ) ω ↦
      √(n : ℝ) • ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ch09.vecScore f (θ_hat n ω) (X i ω)))
      atTop (fun _ ↦ 1) := by
    refine isLittleOP_of_eventually_zero ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hfoc
      (fun _ ↦ bot_le) fun n ↦ measure_mono fun ω hω ↦ ?_
    simp only [Set.mem_ofPred_eq] at hω ⊢
    intro h0
    apply hω
    simp [h0]
  have h_unrest_o1 : IsLittleOP μ
      (fun n ω ↦ (H_n n ω).toEuclideanLin (δ_n n ω) - S_n n ω) atTop (fun _ ↦ 1) := by
    have hsub := isLittleOP_sub h_score_taylor hsc_o1
    refine isLittleOP_congr_fun (fun n ω ↦ ?_) hsub
    dsimp only [S_n, δ_n]
    abel
  have hsc₀_o1 : IsLittleOP μ (fun (n : ℕ) ω ↦
      V₀.starProjection (√(n : ℝ) • ((n : ℝ)⁻¹ •
        ∑ i ∈ Finset.range n, Ch09.vecScore f (θ_hat₀ n ω) (X i ω))))
      atTop (fun _ ↦ 1) := by
    refine isLittleOP_of_eventually_zero ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hfoc₀
      (fun _ ↦ bot_le) fun n ↦ measure_mono fun ω hω ↦ ?_
    simp only [Set.mem_ofPred_eq] at hω ⊢
    intro h0
    apply hω
    simp [map_smul, h0]
  have h_rest_o1 : IsLittleOP μ
      (fun n ω ↦ V₀.starProjection ((H₀_n n ω).toEuclideanLin (δ₀_n n ω) - S_n n ω))
      atTop (fun _ ↦ 1) := by
    have hsub := isLittleOP_sub h_score_taylor₀ hsc₀_o1
    refine isLittleOP_congr_fun (fun n ω ↦ ?_) hsub
    dsimp only [S_n, δ₀_n]
    rw [← map_sub]
    congr 1
    abel
  exact wilks_theorem_multiparameter_core hI₀ V₀ hZ_law hS_clt
    (fun n ω ↦ V₀.smul_mem _ (hsub₀ n ω)) hlog_meas hH_prob hH₀_prob h_unrest_o1 h_rest_o1
    h_ll_taylor h_ll_taylor₀ hW

/-- **Wilks LRT Rejection Region** (Wasserman, Theorem 10.22):
`{x | χ²_{df, 1 - α} < lam x}`. -/
def wilksRejectionRegion {X : Type*} (lam : X → ℝ) (df α : ℝ) : Set X :=
  {x | chiSquaredQuantile df (1 - α) < lam x}

/-- **Wilks LRT Indicator** (Wasserman, Theorem 10.22):
`1` on `wilksRejectionRegion`, else `0`. -/
noncomputable def wilksTest {X : Type*} (lam : X → ℝ) (df α : ℝ) : X → ℝ :=
  (wilksRejectionRegion lam df α).indicator 1

/-- **Asymptotic Size `α` of the Multiparameter LRT** (Wasserman, Theorem 10.22):
under the hypotheses of `wilks_theorem_multiparameter` with `Module.finrank ℝ V₀ < r` and
`α ∈ (0, 1)`, rejecting when `2 (ℓ_n(θ_hat) - ℓ_n(θ_hat₀)) > χ²_{r - d₀, 1 - α}` has
asymptotic rejection probability `α`. -/
theorem wilks_lrt_test_asymptotic_size {Ω α_obs : Type*} {r : ℕ}
    [MeasurableSpace Ω] [MeasurableSpace α_obs] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : EuclideanSpace ℝ (Fin r) → Measure α_obs}
    {f : EuclideanSpace ℝ (Fin r) → α_obs → ℝ} {θ₀ : EuclideanSpace ℝ (Fin r)}
    (hI₀ : (Ch09.fisherInfoMatrix P f θ₀).PosDef)
    (hmem : MemLp (Ch09.vecScore f θ₀) 2 (P θ₀))
    (hzero : ∫ x, Ch09.vecScore f θ₀ x ∂P θ₀ = 0)
    {X : ℕ → Ω → α_obs} (hindep : iIndepFun X μ) (hX : ∀ i, HasLaw (X i) (P θ₀) μ)
    (V₀ : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (hrank : Module.finrank ℝ V₀ < r)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {θ_hat θ_hat₀ : ℕ → Ω → EuclideanSpace ℝ (Fin r)}
    {H_n H₀_n : ℕ → Ω → Matrix (Fin r) (Fin r) ℝ}
    (hsub₀ : ∀ n ω, θ_hat₀ n ω - θ₀ ∈ V₀)
    (hlog_meas : ∀ n, AEMeasurable (fun ω ↦
      Ch09.logLikelihoodSum f (θ_hat n ω) (fun i : Fin n ↦ X i.val ω) -
      Ch09.logLikelihoodSum f (θ_hat₀ n ω) (fun i : Fin n ↦ X i.val ω)) μ)
    (hH_prob : ∀ i j, TendstoInMeasure μ (fun n ω ↦ H_n n ω i j) atTop
      (fun _ ↦ Ch09.fisherInfoMatrix P f θ₀ i j))
    (hH₀_prob : ∀ i j, TendstoInMeasure μ (fun n ω ↦ H₀_n n ω i j) atTop
      (fun _ ↦ Ch09.fisherInfoMatrix P f θ₀ i j))
    (h_score_taylor :
      let S_n : ℕ → Ω → EuclideanSpace ℝ (Fin r) := fun n ω ↦
        √(n : ℝ) • ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ch09.vecScore f θ₀ (X i ω))
      IsLittleOP μ (fun n ω ↦
        (H_n n ω).toEuclideanLin (√(n : ℝ) • (θ_hat n ω - θ₀)) +
          √(n : ℝ) • ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ch09.vecScore f (θ_hat n ω) (X i ω)) -
          S_n n ω)
        atTop (fun _ ↦ 1))
    (hfoc : Tendsto (fun n ↦
      μ {ω | ∑ i ∈ Finset.range n, Ch09.vecScore f (θ_hat n ω) (X i ω) ≠ 0}) atTop (𝓝 0))
    (h_score_taylor₀ :
      let S_n : ℕ → Ω → EuclideanSpace ℝ (Fin r) := fun n ω ↦
        √(n : ℝ) • ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ch09.vecScore f θ₀ (X i ω))
      IsLittleOP μ (fun n ω ↦ V₀.starProjection (
        (H₀_n n ω).toEuclideanLin (√(n : ℝ) • (θ_hat₀ n ω - θ₀)) +
          √(n : ℝ) • ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ch09.vecScore f (θ_hat₀ n ω) (X i ω)) -
          S_n n ω))
        atTop (fun _ ↦ 1))
    (hfoc₀ : Tendsto (fun n ↦
      μ {ω | V₀.starProjection
        (∑ i ∈ Finset.range n, Ch09.vecScore f (θ_hat₀ n ω) (X i ω)) ≠ 0})
      atTop (𝓝 0))
    (h_ll_taylor :
      let S_n : ℕ → Ω → EuclideanSpace ℝ (Fin r) := fun n ω ↦
        √(n : ℝ) • ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ch09.vecScore f θ₀ (X i ω))
      let δ_n : ℕ → Ω → EuclideanSpace ℝ (Fin r) := fun n ω ↦ √(n : ℝ) • (θ_hat n ω - θ₀)
      IsLittleOP μ (fun n ω ↦
        2 * (Ch09.logLikelihoodSum f (θ_hat n ω) (fun i : Fin n ↦ X i.val ω) -
          Ch09.logLikelihoodSum f θ₀ (fun i : Fin n ↦ X i.val ω)) -
        (2 * ⟪S_n n ω, δ_n n ω⟫ - ⟪(H_n n ω).toEuclideanLin (δ_n n ω), δ_n n ω⟫))
        atTop (fun _ ↦ 1))
    (h_ll_taylor₀ :
      let S_n : ℕ → Ω → EuclideanSpace ℝ (Fin r) := fun n ω ↦
        √(n : ℝ) • ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ch09.vecScore f θ₀ (X i ω))
      let δ₀_n : ℕ → Ω → EuclideanSpace ℝ (Fin r) := fun n ω ↦ √(n : ℝ) • (θ_hat₀ n ω - θ₀)
      IsLittleOP μ (fun n ω ↦
        2 * (Ch09.logLikelihoodSum f (θ_hat₀ n ω) (fun i : Fin n ↦ X i.val ω) -
          Ch09.logLikelihoodSum f θ₀ (fun i : Fin n ↦ X i.val ω)) -
        (2 * ⟪S_n n ω, δ₀_n n ω⟫ - ⟪(H₀_n n ω).toEuclideanLin (δ₀_n n ω), δ₀_n n ω⟫))
        atTop (fun _ ↦ 1)) :
    Tendsto (fun n ↦ μ.real (wilksRejectionRegion
      (fun ω ↦ 2 * (Ch09.logLikelihoodSum f (θ_hat n ω) (fun i : Fin n ↦ X i.val ω) -
        Ch09.logLikelihoodSum f (θ_hat₀ n ω) (fun i : Fin n ↦ X i.val ω)))
      ((r - Module.finrank ℝ V₀ : ℕ) : ℝ) α)) atTop (𝓝 α) := by
  have hdf : (0 : ℝ) < ((r - Module.finrank ℝ V₀ : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt hrank
  have : IsProbabilityMeasure
      (TauCeti.Probability.chiSquaredMeasure ((r - Module.finrank ℝ V₀ : ℕ) : ℝ)) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hdf.le
  have hlaw : HasLaw (id : ℝ → ℝ)
      (TauCeti.Probability.chiSquaredMeasure ((r - Module.finrank ℝ V₀ : ℕ) : ℝ))
      (TauCeti.Probability.chiSquaredMeasure ((r - Module.finrank ℝ V₀ : ℕ) : ℝ)) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hwilks := wilks_theorem_multiparameter hI₀ hmem hzero hindep hX V₀ hsub₀ hlog_meas
    hH_prob hH₀_prob h_score_taylor hfoc h_score_taylor₀ hfoc₀ h_ll_taylor h_ll_taylor₀ hlaw
  exact tendsto_prob_gt_chiSquaredQuantile hdf hα hwilks hlaw

/-- **Asymptotic Size `α` of the 1D Simple-Null LRT** (Wasserman, Theorem 10.22):
under the hypotheses of `wilks_theorem_simple_1d` and `α ∈ (0, 1)`, rejecting when
`2 (ℓ_n(θ_hat) - ℓ_n(θ₀)) > χ²_{1, 1 - α}` has asymptotic rejection probability `α`. -/
theorem wilks_simple_1d_test_asymptotic_size {Ω α_obs : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α_obs] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : ℝ → Measure α_obs} {ν : Measure α_obs} {f : ℝ → α_obs → ℝ} {θ₀ : ℝ}
    (hreg : Ch09.RegularDensityModel P ν f θ₀)
    {X : ℕ → Ω → α_obs} (hindep : iIndepFun X μ) (hX : ∀ i, HasLaw (X i) (P θ₀) μ)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {θ_hat : ℕ → Ω → ℝ} (hmeas : ∀ n, AEMeasurable (θ_hat n) μ)
    (hlog_meas : ∀ n, AEMeasurable
      (fun ω ↦ Ch09.logLikelihoodSum f (θ_hat n ω) (fun i : Fin n ↦ X i.val ω)) μ)
    (hcons : Ch06.IsWeaklyConsistent μ θ_hat θ₀)
    (hscore_eq : Tendsto
      (fun n ↦ μ {ω | ∑ i ∈ Finset.range n, Ch09.scoreFunction f (θ_hat n ω) (X i ω) ≠ 0})
      atTop (𝓝 0))
    (hlog_diff : ∃ r₁ > 0, ∀ i ω t, t ∈ Metric.ball θ₀ r₁ →
      HasDerivAt (fun u ↦ Real.log (f u (X i ω))) (Ch09.scoreFunction f t (X i ω)) t)
    (hdiff : ∃ r > 0, ∀ i ω t, t ∈ Metric.ball θ₀ r →
      HasDerivAt (fun u ↦ Ch09.scoreFunction f u (X i ω))
        (deriv (fun u ↦ Ch09.scoreFunction f u (X i ω)) t) t)
    (hhess : ∀ ε > 0, ∃ δ > 0, Tendsto (fun (n : ℕ) ↦ μ {ω | ∃ t ∈ Metric.ball θ₀ δ,
      ε ≤ |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        deriv (fun u ↦ Ch09.scoreFunction f u (X i ω)) t +
        TauCeti.fisherInformation P f θ₀|}) atTop (𝓝 0)) :
    Tendsto (fun n ↦ μ.real (wilksRejectionRegion
      (fun ω ↦ 2 * (Ch09.logLikelihoodSum f (θ_hat n ω) (fun i : Fin n ↦ X i.val ω) -
        Ch09.logLikelihoodSum f θ₀ (fun i : Fin n ↦ X i.val ω))) 1 α))
      atTop (𝓝 α) := by
  have : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure zero_le_one
  have hlaw : HasLaw (id : ℝ → ℝ)
      (TauCeti.Probability.chiSquaredMeasure 1) (TauCeti.Probability.chiSquaredMeasure 1) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hwilks := wilks_theorem_simple_1d hreg hindep hX hmeas hlog_meas hcons hscore_eq
    hlog_diff hdiff hhess hlaw
  exact tendsto_prob_gt_chiSquaredQuantile one_pos hα hwilks hlaw

end WilksTheorem

section CompositePearsonGoodnessOfFit

open Convexity
open scoped RealInnerProductSpace

private lemma compositeGoF_ae_sum_eq_one {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} (p₀ : StdSimplex NNReal ι) {Y : ℕ → Ω → EuclideanSpace ℝ ι}
    (hY : ∀ i, HasLaw (Y i)
      ((TauCeti.Probability.multinomialMeasure 1 p₀).map
        TauCeti.Probability.multinomialToEuclidean) μ) :
    ∀ᵐ ω ∂μ, ∀ k : ℕ, ∑ j : ι, Y k ω j = 1 := by
  classical
  rw [ae_all_iff]
  intro k
  let S : Set (EuclideanSpace ℝ ι) := {x | ∑ j : ι, x j = 1}
  have hS_closed : IsClosed S := by
    have hcont : Continuous (fun x : EuclideanSpace ℝ ι ↦ ∑ j : ι, x j) := by fun_prop
    exact isClosed_eq hcont continuous_const
  rw [ae_iff]
  change μ (Y k ⁻¹' Sᶜ) = 0
  rw [← Measure.map_apply_of_aemeasurable (hY k).aemeasurable hS_closed.measurableSet.compl,
    (hY k).map_eq, Measure.map_apply continuous_of_discreteTopology.measurable
      hS_closed.measurableSet.compl,
    TauCeti.Probability.multinomialMeasure_def, _root_.sum_apply]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  have hdirac : (Measure.dirac m)
      (TauCeti.Probability.multinomialToEuclidean ⁻¹' Sᶜ) = 0 := by
    rw [Measure.dirac_apply' _
      (continuous_of_discreteTopology.measurable hS_closed.measurableSet.compl)]
    have hm_sum : ∑ j : ι, m j = 1 := (Finset.mem_piAntidiag.mp hm).1
    have hm_in : TauCeti.Probability.multinomialToEuclidean m ∈ S := by
      change ∑ j : ι, TauCeti.Probability.multinomialToEuclidean m j = 1
      simp only [TauCeti.Probability.multinomialToEuclidean_apply]
      exact_mod_cast hm_sum
    have hnot : m ∉ TauCeti.Probability.multinomialToEuclidean ⁻¹' Sᶜ := fun h ↦ h hm_in
    exact Set.indicator_of_notMem hnot 1
  rw [smul_apply, smul_eq_mul, hdirac, mul_zero]

private lemma compositeGoF_norm_sq_sqrtProbVec {ι : Type*} [Fintype ι]
    (p₀ : StdSimplex NNReal ι) : ‖Ch19.sqrtProbVec p₀‖ ^ 2 = 1 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Ch19.sqrtProbVec, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (NNReal.coe_nonneg _)]
  norm_cast
  simp

private lemma compositeGoF_finrank_orth_sqrtProbVec {ι : Type*} [Fintype ι]
    (p₀ : StdSimplex NNReal ι) :
    Module.finrank ℝ (Submodule.span ℝ {Ch19.sqrtProbVec p₀})ᗮ = Fintype.card ι - 1 := by
  have hne : Ch19.sqrtProbVec p₀ ≠ 0 := by
    intro h0
    have hsq := compositeGoF_norm_sq_sqrtProbVec p₀
    rw [h0, norm_zero, zero_pow two_ne_zero] at hsq
    exact zero_ne_one hsq
  have hadd := (Submodule.span ℝ {Ch19.sqrtProbVec p₀}).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hne, finrank_euclideanSpace] at hadd
  omega

private lemma compositeGoF_whitening_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p₀ : StdSimplex NNReal ι) (v : EuclideanSpace ℝ ι) (j : ι) :
    (Ch19.whiteningMatrix p₀).toEuclideanLin v j = (√(p₀.weights j : ℝ))⁻¹ * v j := by
  rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp]
  change (Matrix.mulVec (Matrix.diagonal fun i ↦ (√(p₀.weights i : ℝ))⁻¹) v.ofLp) j = _
  rw [Matrix.mulVec_diagonal]

private lemma compositeGoF_whitening_norm_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p₀ : StdSimplex NNReal ι) (v : EuclideanSpace ℝ ι) :
    ‖(Ch19.whiteningMatrix p₀).toEuclideanLin v‖ ^ 2 = ∑ j : ι, v j ^ 2 / (p₀.weights j : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [compositeGoF_whitening_apply, Real.norm_eq_abs, sq_abs, mul_pow, inv_pow,
    Real.sq_sqrt (NNReal.coe_nonneg _), div_eq_inv_mul, mul_comm]

private lemma compositeGoF_norm_le_whitening {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p₀ : StdSimplex NNReal ι) (hp₀ : ∀ j, 0 < p₀.weights j) (v : EuclideanSpace ℝ ι) :
    ‖v‖ ≤ ‖(Ch19.whiteningMatrix p₀).toEuclideanLin v‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, compositeGoF_whitening_norm_sq]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hpj_pos : (0 : ℝ) < (p₀.weights j : ℝ) := hp₀ j
  have hpj_le1 : (p₀.weights j : ℝ) ≤ 1 := by
    have hsum1 : ∑ i : ι, (p₀.weights i : ℝ) = 1 := by
      norm_cast
      simp
    calc (p₀.weights j : ℝ) ≤ ∑ i : ι, (p₀.weights i : ℝ) :=
          Finset.single_le_sum (fun i _ ↦ (p₀.weights i).coe_nonneg) (Finset.mem_univ j)
      _ = 1 := hsum1
  rw [Real.norm_eq_abs, sq_abs]
  simpa only [div_one] using div_le_div_of_nonneg_left (sq_nonneg _) hpj_pos hpj_le1

private lemma compositeGoF_whitening_inj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p₀ : StdSimplex NNReal ι) (hp₀ : ∀ j, 0 < p₀.weights j) :
    Function.Injective (Ch19.whiteningMatrix p₀).toEuclideanLin := by
  intro x y hxy
  ext j
  have hj := congr_arg (fun z : EuclideanSpace ℝ ι ↦ z j) hxy
  rw [compositeGoF_whitening_apply, compositeGoF_whitening_apply] at hj
  have hne : (√(p₀.weights j : ℝ))⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr (hp₀ j))
  exact mul_left_cancel₀ hne hj

private lemma compositeGoF_deriv_sum_zero {ι : Type*} {s : ℕ} [Fintype ι]
    {p : EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ ι} {θ : EuclideanSpace ℝ (Fin s)}
    {J : EuclideanSpace ℝ (Fin s) →L[ℝ] EuclideanSpace ℝ ι}
    (hp_sum : ∀ t, ∑ j : ι, p t j = 1) (hp_deriv : HasFDerivAt p J θ)
    (v : EuclideanSpace ℝ (Fin s)) :
    ∑ j : ι, (J v) j = 0 := by
  let sumLin : EuclideanSpace ℝ ι →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ ∑ j : ι, x j
      map_add' := fun x y ↦ by simp [PiLp.add_apply, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by simp [PiLp.smul_apply, smul_eq_mul, Finset.mul_sum] }
  let sumCLM : EuclideanSpace ℝ ι →L[ℝ] ℝ := sumLin.toContinuousLinearMap
  have hcomp_const : sumCLM ∘ p = fun _ ↦ (1 : ℝ) := funext fun t ↦ hp_sum t
  have hd1 : HasFDerivAt (sumCLM ∘ p) (sumCLM.comp J) θ := sumCLM.hasFDerivAt.comp θ hp_deriv
  have hd2 : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin s) ↦ (1 : ℝ)) 0 θ :=
    hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) θ
  rw [hcomp_const] at hd1
  have h0 := hd1.unique hd2
  simpa [sumCLM, sumLin] using congr_arg (fun f : EuclideanSpace ℝ (Fin s) →L[ℝ] ℝ ↦ f v) h0

private lemma compositeGoF_whitened_range_le {ι : Type*} {s : ℕ} [Fintype ι] [DecidableEq ι]
    (p₀ : StdSimplex NNReal ι) (hp₀ : ∀ j, 0 < p₀.weights j)
    (J₀ : EuclideanSpace ℝ (Fin s) →L[ℝ] EuclideanSpace ℝ ι)
    (hJ₀_sum : ∀ v, ∑ j : ι, (J₀ v) j = 0) :
    let A : EuclideanSpace ℝ (Fin s) →L[ℝ] EuclideanSpace ℝ ι :=
      (Ch19.whiteningMatrix p₀).toEuclideanLin.toContinuousLinearMap.comp J₀
    LinearMap.range (A : EuclideanSpace ℝ (Fin s) →ₗ[ℝ] EuclideanSpace ℝ ι) ≤
      (Submodule.span ℝ {Ch19.sqrtProbVec p₀})ᗮ := by
  intro A
  rintro _ ⟨v, rfl⟩
  rw [Submodule.mem_orthogonal]
  intro y hy
  rcases Submodule.mem_span_singleton.mp hy with ⟨c, rfl⟩
  rw [inner_smul_left, starRingEnd_apply, star_trivial]
  have hinner : ⟪Ch19.sqrtProbVec p₀, A v⟫ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    have hsum : ∑ j : ι, (A v).ofLp j * (Ch19.sqrtProbVec p₀).ofLp j = ∑ j : ι, (J₀ v) j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change A v j * Ch19.sqrtProbVec p₀ j = J₀ v j
      dsimp only [A, ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap']
      rw [compositeGoF_whitening_apply]
      change (√(p₀.weights j : ℝ))⁻¹ * (J₀ v) j * √(p₀.weights j : ℝ) = (J₀ v) j
      have hne : √(p₀.weights j : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (hp₀ j)
      field_simp [hne]
    rw [hsum, hJ₀_sum v]
  rw [show (A : EuclideanSpace ℝ (Fin s) →ₗ[ℝ] EuclideanSpace ℝ ι) v = A v from rfl, hinner,
    mul_zero]

private lemma compositeGoF_finrank_residual {ι : Type*} {s : ℕ} [Fintype ι] [DecidableEq ι]
    (p₀ : StdSimplex NNReal ι) (hp₀ : ∀ j, 0 < p₀.weights j)
    (J₀ : EuclideanSpace ℝ (Fin s) →L[ℝ] EuclideanSpace ℝ ι)
    (hJ₀_inj : Function.Injective J₀) (hJ₀_sum : ∀ v, ∑ j : ι, (J₀ v) j = 0) :
    let A : EuclideanSpace ℝ (Fin s) →L[ℝ] EuclideanSpace ℝ ι :=
      (Ch19.whiteningMatrix p₀).toEuclideanLin.toContinuousLinearMap.comp J₀
    let W : Submodule ℝ (EuclideanSpace ℝ ι) :=
      LinearMap.range (A : EuclideanSpace ℝ (Fin s) →ₗ[ℝ] EuclideanSpace ℝ ι)
    let K : Submodule ℝ (EuclideanSpace ℝ ι) :=
      (Submodule.span ℝ {Ch19.sqrtProbVec p₀} ⊔ W)ᗮ
    Module.finrank ℝ K = Fintype.card ι - 1 - s := by
  intro A W K
  have hA_inj : Function.Injective (A : EuclideanSpace ℝ (Fin s) →ₗ[ℝ] EuclideanSpace ℝ ι) :=
    (compositeGoF_whitening_inj p₀ hp₀).comp hJ₀_inj
  have hW_le : W ≤ (Submodule.span ℝ {Ch19.sqrtProbVec p₀})ᗮ :=
    compositeGoF_whitened_range_le p₀ hp₀ J₀ hJ₀_sum
  have hdisj : Disjoint (Submodule.span ℝ {Ch19.sqrtProbVec p₀}) W := by
    rw [Submodule.disjoint_def]
    intro x hx_span hx_W
    have hx_orth : x ∈ (Submodule.span ℝ {Ch19.sqrtProbVec p₀})ᗮ := hW_le hx_W
    have h0 : ⟪x, x⟫ = 0 := (Submodule.mem_orthogonal _ _).mp hx_orth x hx_span
    exact inner_self_eq_zero.mp h0
  have hfin_W : Module.finrank ℝ W = s := by
    rw [LinearMap.finrank_range_of_inj hA_inj, finrank_euclideanSpace_fin]
  have hne : Ch19.sqrtProbVec p₀ ≠ 0 := by
    intro h0
    have hsq := compositeGoF_norm_sq_sqrtProbVec p₀
    rw [h0, norm_zero, zero_pow two_ne_zero] at hsq
    exact zero_ne_one hsq
  have hfin_sup : Module.finrank ℝ ↥(Submodule.span ℝ {Ch19.sqrtProbVec p₀} ⊔ W) = 1 + s := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span ℝ {Ch19.sqrtProbVec p₀}) W
    rw [hdisj.eq_bot, finrank_bot, add_zero, finrank_span_singleton hne, hfin_W] at h
    exact h
  have hadd := (Submodule.span ℝ {Ch19.sqrtProbVec p₀} ⊔ W).finrank_add_finrank_orthogonal
  rw [hfin_sup, finrank_euclideanSpace] at hadd
  change 1 + s + Module.finrank ℝ K = Fintype.card ι at hadd
  omega

private lemma compositeGoF_residual_proj_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (S₀ W : Submodule ℝ E)
    (hW : W ≤ S₀ᗮ) {w : E} (hw : w ∈ S₀ᗮ) :
    (S₀ ⊔ W)ᗮ.starProjection w = w - W.starProjection w := by
  let K : Submodule ℝ E := (S₀ ⊔ W)ᗮ
  have hK_mem : w - W.starProjection w ∈ K := by
    rw [Submodule.mem_orthogonal]
    intro y hy
    rcases Submodule.mem_sup.mp hy with ⟨y₁, hy₁, y₂, hy₂, rfl⟩
    rw [inner_add_left]
    have h1 : ⟪y₁, w - W.starProjection w⟫ = 0 := by
      have hmem1 : w - W.starProjection w ∈ S₀ᗮ :=
        S₀ᗮ.sub_mem hw
          (hW (by rw [W.starProjection_apply]; exact (W.orthogonalProjectionOnto w).property))
      exact (Submodule.mem_orthogonal _ _).mp hmem1 y₁ hy₁
    have h2 : ⟪y₂, w - W.starProjection w⟫ = 0 :=
      (Submodule.mem_orthogonal _ _).mp (W.sub_starProjection_mem_orthogonal w) y₂ hy₂
    rw [h1, h2, add_zero]
  have hW_mem : W.starProjection w ∈ Kᗮ := by
    rw [Submodule.orthogonal_orthogonal]
    exact Submodule.mem_sup_right (by
      rw [W.starProjection_apply]; exact (W.orthogonalProjectionOnto w).property)
  have hK_fix : K.starProjection (w - W.starProjection w) = w - W.starProjection w :=
    Submodule.starProjection_eq_self_iff.mpr hK_mem
  have hK_zero : K.starProjection (W.starProjection w) = 0 := by
    rw [Submodule.starProjection_apply_eq_zero_iff]
    rw [Submodule.orthogonal_orthogonal] at hW_mem
    exact (Submodule.mem_orthogonal K (W.starProjection w)).mpr fun k hk ↦ by
      rw [real_inner_comm]
      have hk' : k ∈ (S₀ ⊔ W)ᗮ := hk
      exact (Submodule.mem_orthogonal _ _).mp hk' _ hW_mem
  calc K.starProjection w = K.starProjection ((w - W.starProjection w) + W.starProjection w) := by
        rw [sub_add_cancel]
    _ = K.starProjection (w - W.starProjection w) + K.starProjection (W.starProjection w) :=
        map_add _ _ _
    _ = w - W.starProjection w := by rw [hK_fix, hK_zero, add_zero]

private lemma compositeGoF_isBigOP_of_norm_sq {Ω ι E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {μ : Measure Ω} {X : ι → Ω → E} {l : Filter ι}
    (hX_sq : IsBigOP μ (fun i ω ↦ ‖X i ω‖ ^ 2) l (fun _ ↦ 1)) :
    IsBigOP μ X l (fun _ ↦ 1) := by
  intro ε hε
  obtain ⟨M, _, hFM⟩ := hX_sq ε hε
  let M₁ : ℝ := √M + 1
  have hM₁ : 0 < M₁ := by positivity
  refine ⟨M₁, hM₁, ?_⟩
  filter_upwards [hFM] with i hi
  refine le_trans (measure_mono fun ω hω ↦ ?_) hi
  simp only [Set.mem_ofPred_eq, abs_one, mul_one, Real.norm_eq_abs] at hω ⊢
  rw [abs_of_nonneg (sq_nonneg ‖X i ω‖)]
  have hlt : M < ‖X i ω‖ ^ 2 := by
    have hM_le : M ≤ (√M) ^ 2 := by
      rcases le_or_gt M 0 with hle | hgt
      · exact hle.trans (sq_nonneg _)
      · exact (Real.sq_sqrt hgt.le).ge
    have h1 : √M < ‖X i ω‖ := by linarith
    have h2 : (√M) ^ 2 < ‖X i ω‖ ^ 2 := by
      have hnonneg : 0 ≤ √M := Real.sqrt_nonneg M
      nlinarith
    exact hM_le.trans_lt h2
  exact hlt

private lemma compositeGoF_sq_isBigOP {Ω ι E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {μ : Measure Ω} {X : ι → Ω → E} {l : Filter ι}
    (hX : IsBigOP μ X l (fun _ ↦ 1)) :
    IsBigOP μ (fun i ω ↦ ‖X i ω‖ ^ 2) l (fun _ ↦ 1) := by
  intro ε hε
  obtain ⟨M, hM, hFM⟩ := hX ε hε
  refine ⟨M ^ 2, sq_pos_of_pos hM, ?_⟩
  filter_upwards [hFM] with i hi
  refine le_trans (measure_mono fun ω hω ↦ ?_) hi
  simp only [Set.mem_ofPred_eq, abs_one, mul_one, Real.norm_eq_abs] at hω ⊢
  rw [abs_of_nonneg (sq_nonneg ‖X i ω‖)] at hω
  exact (sq_lt_sq₀ hM.le (norm_nonneg _)).mp hω

private lemma compositeGoF_w_n_mem_and_BigO {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [DecidableEq ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (p₀ : StdSimplex NNReal ι) (hp₀ : ∀ j, 0 < p₀.weights j)
    {Y : ℕ → Ω → EuclideanSpace ℝ ι} (hindep : iIndepFun Y μ)
    (hY : ∀ i, HasLaw (Y i)
      ((TauCeti.Probability.multinomialMeasure 1 p₀).map
        TauCeti.Probability.multinomialToEuclidean) μ) :
    let pVec : EuclideanSpace ℝ ι := (EuclideanSpace.equiv ι ℝ).symm fun j ↦ (p₀.weights j : ℝ)
    let w_n : ℕ → Ω → EuclideanSpace ℝ ι := fun (n : ℕ) ω ↦
      (Ch19.whiteningMatrix p₀).toEuclideanLin
        (√(n : ℝ) • ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Y i ω - pVec))
    (∀ᵐ ω ∂μ, ∀ n ≥ 1, w_n n ω ∈ (Submodule.span ℝ {Ch19.sqrtProbVec p₀})ᗮ) ∧
      IsBigOP μ w_n atTop (fun _ ↦ 1) := by
  intro pVec w_n
  have hae_sum : ∀ᵐ ω ∂μ, ∀ k : ℕ, ∑ j : ι, Y k ω j = 1 := compositeGoF_ae_sum_eq_one p₀ hY
  have hae_mem : ∀ᵐ ω ∂μ, ∀ n ≥ 1, w_n n ω ∈ (Submodule.span ℝ {Ch19.sqrtProbVec p₀})ᗮ := by
    filter_upwards [hae_sum] with ω hω n hn
    rw [Submodule.mem_orthogonal]
    intro y hy
    rcases Submodule.mem_span_singleton.mp hy with ⟨c, rfl⟩
    rw [inner_smul_left, starRingEnd_apply, star_trivial]
    have hinner : ⟪Ch19.sqrtProbVec p₀, w_n n ω⟫ = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hpVec_sum : ∑ j : ι, pVec j = 1 := by
        change ∑ j : ι, (p₀.weights j : ℝ) = 1
        norm_cast
        simp
      have hpHat_sum : ∑ j : ι, ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Y i ω) j = 1 := by
        simp only [PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum]
        have hsum_swap : ∑ j : ι, (∑ i ∈ Finset.range n, Y i ω) j =
            ∑ i ∈ Finset.range n, ∑ j : ι, Y i ω j := by
          simp only [WithLp.ofLp_sum, Finset.sum_apply]
          exact Finset.sum_comm
        rw [hsum_swap]
        simp_rw [hω]
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        exact inv_mul_cancel₀ hn_ne
      have hterm : ∑ j : ι, (w_n n ω).ofLp j * (Ch19.sqrtProbVec p₀).ofLp j =
          √(n : ℝ) * ∑ j : ι,
            (((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Y i ω) j - pVec j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        change w_n n ω j * Ch19.sqrtProbVec p₀ j = _
        dsimp only [w_n]
        rw [compositeGoF_whitening_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        change (√(p₀.weights j : ℝ))⁻¹ * (√(n : ℝ) * _) * √(p₀.weights j : ℝ) = _
        have hne : √(p₀.weights j : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (hp₀ j)
        field_simp [hne]
      rw [hterm, Finset.sum_sub_distrib, hpHat_sum, hpVec_sum, sub_self, mul_zero]
    rw [hinner, mul_zero]
  refine ⟨hae_mem, ?_⟩
  let K₀ : Submodule ℝ (EuclideanSpace ℝ ι) := (Submodule.span ℝ {Ch19.sqrtProbVec p₀})ᗮ
  have : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure (Module.finrank ℝ K₀)) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg _)
  have hlaw : HasLaw (id : ℝ → ℝ)
      (TauCeti.Probability.chiSquaredMeasure (Module.finrank ℝ K₀))
      (TauCeti.Probability.chiSquaredMeasure (Module.finrank ℝ K₀)) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hD_meas : ∀ n : ℕ, AEMeasurable (fun ω ↦ ‖K₀.orthogonalProjectionOnto (w_n n ω)‖ ^ 2) μ := by
    intro n
    have hsum_meas : AEMeasurable (fun ω ↦ ∑ i ∈ Finset.range n, Y i ω) μ :=
      Finset.aemeasurable_fun_sum (Finset.range n) fun i _ ↦ (hY i).aemeasurable
    have hcont : Continuous (fun s : EuclideanSpace ℝ ι ↦
        ‖K₀.orthogonalProjectionOnto
          ((Ch19.whiteningMatrix p₀).toEuclideanLin (√(n : ℝ) • ((n : ℝ)⁻¹ • s - pVec)))‖ ^ 2) :=
      by fun_prop
    exact hcont.aemeasurable.comp_aemeasurable hsum_meas
  have hzero_approx : TendstoInMeasure μ
      (fun (n : ℕ) ω ↦ ‖K₀.orthogonalProjectionOnto (w_n n ω)‖ ^ 2 -
        ‖K₀.orthogonalProjectionOnto ((Ch19.whiteningMatrix p₀).toEuclideanLin
          (√(n : ℝ) • ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Y i ω - pVec)))‖ ^ 2)
      atTop 0 := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    dsimp only [w_n]
    have hzero : ∀ (n : ℕ) (ω : Ω),
        ‖K₀.orthogonalProjectionOnto
            ((Ch19.whiteningMatrix p₀).toEuclideanLin
              (√(n : ℝ) • ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Y i ω - pVec)))‖ ^ 2 -
          ‖K₀.orthogonalProjectionOnto
            ((Ch19.whiteningMatrix p₀).toEuclideanLin
              (√(n : ℝ) • ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Y i ω - pVec)))‖ ^ 2 = 0 :=
      fun _ _ ↦ sub_self _
    have hempty : {ω : Ω | ε ≤ (0 : ℝ)} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact hε
    simp only [hzero, Pi.zero_apply, sub_self, norm_zero, hempty, measure_empty]
    exact tendsto_const_nhds
  have hdist_proj := Ch19.wilks_deviance_of_quad_approx p₀ hp₀ hindep hY K₀ le_rfl hlaw
    hD_meas hzero_approx
  have hBigO_proj : IsBigOP μ (fun (n : ℕ) ω ↦ ‖K₀.orthogonalProjectionOnto (w_n n ω)‖ ^ 2)
      atTop (fun _ ↦ 1) :=
    IsBigOP.of_tendstoInDistribution hdist_proj
  have hBigO_sq : IsBigOP μ (fun (n : ℕ) ω ↦ ‖w_n n ω‖ ^ 2) atTop (fun _ ↦ 1) := by
    intro ε hε
    obtain ⟨M, hM, hFM⟩ := hBigO_proj ε hε
    refine ⟨M, hM, ?_⟩
    filter_upwards [hFM, Filter.eventually_ge_atTop 1] with n hn hn1
    have hsub_ae : {ω | M * |(1 : ℝ)| < ‖‖w_n n ω‖ ^ 2‖} ≤ᵐ[μ]
        {ω | M * |(1 : ℝ)| < ‖‖K₀.orthogonalProjectionOnto (w_n n ω)‖ ^ 2‖} := by
      filter_upwards [hae_mem] with ω hω
      intro hmem
      have hproj_eq : K₀.orthogonalProjectionOnto (w_n n ω) = ⟨w_n n ω, hω n hn1⟩ :=
        Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨w_n n ω, hω n hn1⟩
      have hnorm_eq : ‖K₀.orthogonalProjectionOnto (w_n n ω)‖ = ‖w_n n ω‖ := by
        rw [hproj_eq]
        rfl
      simpa only [hnorm_eq] using hmem
    exact (measure_mono_ae hsub_ae).trans hn
  exact compositeGoF_isBigOP_of_norm_sq hBigO_sq

private lemma compositeGoF_local_ball {ι : Type*} {s : ℕ} [Fintype ι]
    (p₀ : StdSimplex NNReal ι) (hp₀ : ∀ j, 0 < p₀.weights j)
    {p : EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ ι} {θ₀ : EuclideanSpace ℝ (Fin s)}
    (hp₀_eq : ∀ j, p θ₀ j = (p₀.weights j : ℝ))
    (hp_sum : ∀ θ, ∑ j : ι, p θ j = 1)
    {J_fn : EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin s) →L[ℝ] EuclideanSpace ℝ ι}
    (hp_deriv : ∃ r₀ > 0, ∀ θ ∈ Metric.ball θ₀ r₀, HasFDerivAt p (J_fn θ) θ)
    (hJ_cont : ContinuousAt J_fn θ₀) {κ : ℝ} (hκ : κ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ η > 0, ∀ θ ∈ Metric.ball θ₀ η,
      (∀ v, ∑ j : ι, (J_fn θ v) j = 0) ∧
      (∀ j, (p₀.weights j : ℝ) / 2 ≤ p θ j ∧
        |p θ j - (p₀.weights j : ℝ)| ≤ κ * (p₀.weights j : ℝ) / 2) ∧
      ‖p θ - p θ₀ - J_fn θ₀ (θ - θ₀)‖ ≤ κ * ‖θ - θ₀‖ ∧
      (∀ v j, |(J_fn θ₀ v) j / (p₀.weights j : ℝ) - (J_fn θ v) j / p θ j| ≤
        (κ / ((Fintype.card ι : ℝ) + 1)) * ‖v‖) := by
  have hne_ι : Nonempty ι := by
    have hsum1 : ∑ j : ι, (p₀.weights j : ℝ) = 1 := by
      norm_cast
      simp
    by_contra h_empty
    rw [not_nonempty_iff] at h_empty
    simp at hsum1
  let p_min : ℝ := Finset.univ.inf' Finset.univ_nonempty fun j ↦ (p₀.weights j : ℝ)
  have hp_min_pos : 0 < p_min := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hp₀ j
  have hp_min_le : ∀ j : ι, p_min ≤ (p₀.weights j : ℝ) := fun j ↦
    Finset.inf'_le (fun i ↦ (p₀.weights i : ℝ)) (Finset.mem_univ j)
  obtain ⟨r₀, hr₀, hderiv_ball⟩ := hp_deriv
  have hp_cont : ContinuousAt p θ₀ := (hderiv_ball θ₀ (Metric.mem_ball_self hr₀)).continuousAt
  let τ : ℝ := κ / ((Fintype.card ι : ℝ) + 1)
  have hτ_pos : 0 < τ := div_pos hκ.1 (by positivity)
  let ε₁ : ℝ := min (min κ 1) (τ * p_min / 2)
  have hε₁_pos : 0 < ε₁ := lt_min (lt_min hκ.1 one_pos) (by positivity)
  let ε₂ : ℝ := min (κ * p_min / 2) ((τ * p_min ^ 2) / (4 * (‖J_fn θ₀‖ + 1)))
  have hε₂_pos : 0 < ε₂ := lt_min (div_pos (mul_pos hκ.1 hp_min_pos) two_pos)
    (div_pos (mul_pos hτ_pos (sq_pos_of_pos hp_min_pos)) (by positivity))
  obtain ⟨δ_J, hδ_J_pos, hJ_ball⟩ := Metric.continuousAt_iff.mp hJ_cont ε₁ hε₁_pos
  obtain ⟨δ_p, hδ_p_pos, hp_ball⟩ := Metric.continuousAt_iff.mp hp_cont ε₂ hε₂_pos
  let η : ℝ := min r₀ (min δ_J δ_p)
  have hη_pos : 0 < η := lt_min hr₀ (lt_min hδ_J_pos hδ_p_pos)
  refine ⟨η, hη_pos, fun θ hθ ↦ ?_⟩
  have hθ_r₀ : θ ∈ Metric.ball θ₀ r₀ :=
    Metric.ball_subset_ball (min_le_left _ _) hθ
  have hθ_J : θ ∈ Metric.ball θ₀ δ_J :=
    Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hθ
  have hθ_p : θ ∈ Metric.ball θ₀ δ_p :=
    Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hθ
  have hJ_diff : ‖J_fn θ - J_fn θ₀‖ ≤ ε₁ :=
    (dist_eq_norm (J_fn θ) (J_fn θ₀) ▸ hJ_ball hθ_J).le
  have hp_diff : ‖p θ - p θ₀‖ ≤ ε₂ :=
    (dist_eq_norm (p θ) (p θ₀) ▸ hp_ball hθ_p).le
  have hsum_θ : ∀ v, ∑ j : ι, (J_fn θ v) j = 0 :=
    compositeGoF_deriv_sum_zero hp_sum (hderiv_ball θ hθ_r₀)
  have hp_coord : ∀ j, (p₀.weights j : ℝ) / 2 ≤ p θ j ∧
      |p θ j - (p₀.weights j : ℝ)| ≤ κ * (p₀.weights j : ℝ) / 2 := fun j ↦ by
    have hcoord_le : |p θ j - (p₀.weights j : ℝ)| ≤ ‖p θ - p θ₀‖ := by
      rw [← hp₀_eq j]
      simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (p θ - p θ₀) j
    have hle_κ : |p θ j - (p₀.weights j : ℝ)| ≤ κ * (p₀.weights j : ℝ) / 2 := by
      calc |p θ j - (p₀.weights j : ℝ)| ≤ ε₂ := hcoord_le.trans hp_diff
        _ ≤ κ * p_min / 2 := min_le_left _ _
        _ ≤ κ * (p₀.weights j : ℝ) / 2 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hp_min_le j) hκ.1.le) two_pos.le
    have hle_half : (p₀.weights j : ℝ) / 2 ≤ p θ j := by
      have habs := abs_sub_le_iff.mp hle_κ
      have hκ1 : κ ≤ 1 := hκ.2.le
      have hpj_nonneg : (0 : ℝ) ≤ (p₀.weights j : ℝ) := (hp₀ j).le
      nlinarith
    exact ⟨hle_half, hle_κ⟩
  have hmvt : ‖p θ - p θ₀ - J_fn θ₀ (θ - θ₀)‖ ≤ κ * ‖θ - θ₀‖ := by
    let g : EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ ι := fun t ↦ p t - J_fn θ₀ t
    have hderiv_g : ∀ t ∈ Metric.ball θ₀ η,
        HasFDerivWithinAt g (J_fn t - J_fn θ₀) (Metric.ball θ₀ η) t := fun t ht ↦ by
      have ht_r₀ : t ∈ Metric.ball θ₀ r₀ := Metric.ball_subset_ball (min_le_left _ _) ht
      exact ((hderiv_ball t ht_r₀).sub (J_fn θ₀).hasFDerivAt).hasFDerivWithinAt
    have hbd_g : ∀ t ∈ Metric.ball θ₀ η, ‖J_fn t - J_fn θ₀‖ ≤ κ := fun t ht ↦ by
      have ht_J : t ∈ Metric.ball θ₀ δ_J :=
        Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) ht
      have hle := (dist_eq_norm (J_fn t) (J_fn θ₀) ▸ hJ_ball ht_J).le
      exact hle.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hlip := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hderiv_g hbd_g
      (convex_ball θ₀ η) (Metric.mem_ball_self hη_pos) hθ
    have hgsub : g θ - g θ₀ = p θ - p θ₀ - J_fn θ₀ (θ - θ₀) := by
      dsimp only [g]
      rw [map_sub]
      abel
    simpa only [hgsub] using hlip
  have hcoeff : ∀ v j, |(J_fn θ₀ v) j / (p₀.weights j : ℝ) - (J_fn θ v) j / p θ j| ≤
      τ * ‖v‖ := fun v j ↦ by
    have hpj_pos : (0 : ℝ) < (p₀.weights j : ℝ) := hp₀ j
    have hpθ_pos : (0 : ℝ) < p θ j := lt_of_lt_of_le (half_pos hpj_pos) (hp_coord j).1
    have hdecomp : (J_fn θ₀ v) j / (p₀.weights j : ℝ) - (J_fn θ v) j / p θ j =
        ((J_fn θ₀ v) j - (J_fn θ v) j) / (p₀.weights j : ℝ) +
          (J_fn θ v) j * (p θ j - (p₀.weights j : ℝ)) / ((p₀.weights j : ℝ) * p θ j) := by
      field_simp [hpj_pos.ne', hpθ_pos.ne']
      ring
    have ht1 : |((J_fn θ₀ v) j - (J_fn θ v) j) / (p₀.weights j : ℝ)| ≤ (τ / 2) * ‖v‖ := by
      rw [abs_div, abs_of_pos hpj_pos]
      have hnum : |(J_fn θ₀ v) j - (J_fn θ v) j| ≤ ‖(J_fn θ₀ - J_fn θ) v‖ := by
        simpa only [FunLike.coe_sub, Pi.sub_apply, PiLp.sub_apply, Real.norm_eq_abs] using
          PiLp.norm_apply_le ((J_fn θ₀ - J_fn θ) v) j
      have hop : ‖J_fn θ₀ - J_fn θ‖ ≤ ε₁ := by simpa only [norm_sub_rev] using hJ_diff
      have hle_num : |(J_fn θ₀ v) j - (J_fn θ v) j| ≤ (τ * p_min / 2) * ‖v‖ := by
        calc |(J_fn θ₀ v) j - (J_fn θ v) j| ≤ ‖(J_fn θ₀ - J_fn θ) v‖ := hnum
          _ ≤ ‖J_fn θ₀ - J_fn θ‖ * ‖v‖ := (J_fn θ₀ - J_fn θ).le_opNorm v
          _ ≤ ε₁ * ‖v‖ := mul_le_mul_of_nonneg_right hop (norm_nonneg _)
          _ ≤ (τ * p_min / 2) * ‖v‖ := mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
      calc |(J_fn θ₀ v) j - (J_fn θ v) j| / (p₀.weights j : ℝ)
          ≤ ((τ * p_min / 2) * ‖v‖) / (p₀.weights j : ℝ) :=
            div_le_div_of_nonneg_right hle_num hpj_pos.le
        _ ≤ ((τ * p_min / 2) * ‖v‖) / p_min :=
            div_le_div_of_nonneg_left (by positivity) hp_min_pos (hp_min_le j)
        _ = (τ / 2) * ‖v‖ := by field_simp [hp_min_pos.ne']
    have ht2 : |(J_fn θ v) j * (p θ j - (p₀.weights j : ℝ)) / ((p₀.weights j : ℝ) * p θ j)| ≤
        (τ / 2) * ‖v‖ := by
      have hden_pos : 0 < (p₀.weights j : ℝ) * p θ j := mul_pos hpj_pos hpθ_pos
      have hden_lb : p_min ^ 2 / 2 ≤ (p₀.weights j : ℝ) * p θ j := by
        have h1 : p_min / 2 ≤ p θ j := by linarith [(hp_coord j).1, hp_min_le j]
        calc p_min ^ 2 / 2 = p_min * (p_min / 2) := by ring
          _ ≤ (p₀.weights j : ℝ) * p θ j :=
            mul_le_mul (hp_min_le j) h1 (by positivity) hpj_pos.le
      have hJ_op : ‖J_fn θ‖ ≤ ‖J_fn θ₀‖ + 1 := by
        have h1 : ‖J_fn θ - J_fn θ₀‖ ≤ 1 :=
          hJ_diff.trans ((min_le_left _ _).trans (min_le_right _ _))
        linarith [norm_sub_norm_le (J_fn θ) (J_fn θ₀)]
      have hJv : |(J_fn θ v) j| ≤ (‖J_fn θ₀‖ + 1) * ‖v‖ := by
        calc |(J_fn θ v) j| ≤ ‖J_fn θ v‖ := by
              simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (J_fn θ v) j
          _ ≤ ‖J_fn θ‖ * ‖v‖ := (J_fn θ).le_opNorm v
          _ ≤ (‖J_fn θ₀‖ + 1) * ‖v‖ := mul_le_mul_of_nonneg_right hJ_op (norm_nonneg _)
      have hpj_err : |p θ j - (p₀.weights j : ℝ)| ≤
          (τ * p_min ^ 2) / (4 * (‖J_fn θ₀‖ + 1)) := by
        have hle : |p θ j - (p₀.weights j : ℝ)| ≤ ‖p θ - p θ₀‖ := by
          rw [← hp₀_eq j]
          simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (p θ - p θ₀) j
        exact (hle.trans hp_diff).trans (min_le_right _ _)
      rw [abs_div, abs_mul, abs_of_pos hden_pos]
      have hnum_le : |(J_fn θ v) j| * |p θ j - (p₀.weights j : ℝ)| ≤
          ((‖J_fn θ₀‖ + 1) * ‖v‖) * ((τ * p_min ^ 2) / (4 * (‖J_fn θ₀‖ + 1))) :=
        mul_le_mul hJv hpj_err (abs_nonneg _) (by positivity)
      calc (|(J_fn θ v) j| * |p θ j - (p₀.weights j : ℝ)|) / ((p₀.weights j : ℝ) * p θ j)
          ≤ (((‖J_fn θ₀‖ + 1) * ‖v‖) * ((τ * p_min ^ 2) / (4 * (‖J_fn θ₀‖ + 1)))) /
              ((p₀.weights j : ℝ) * p θ j) :=
            div_le_div_of_nonneg_right hnum_le hden_pos.le
        _ ≤ (((‖J_fn θ₀‖ + 1) * ‖v‖) * ((τ * p_min ^ 2) / (4 * (‖J_fn θ₀‖ + 1)))) /
              (p_min ^ 2 / 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden_lb
        _ = (τ / 2) * ‖v‖ := by
            have hJ1 : (‖J_fn θ₀‖ + 1 : ℝ) ≠ 0 := by positivity
            field_simp [hp_min_pos.ne', hJ1]
            norm_num
    rw [hdecomp]
    calc |((J_fn θ₀ v) j - (J_fn θ v) j) / (p₀.weights j : ℝ) +
            (J_fn θ v) j * (p θ j - (p₀.weights j : ℝ)) / ((p₀.weights j : ℝ) * p θ j)|
        ≤ |((J_fn θ₀ v) j - (J_fn θ v) j) / (p₀.weights j : ℝ)| +
            |(J_fn θ v) j * (p θ j - (p₀.weights j : ℝ)) / ((p₀.weights j : ℝ) * p θ j)| :=
          abs_add_le _ _
      _ ≤ (τ / 2) * ‖v‖ + (τ / 2) * ‖v‖ := add_le_add ht1 ht2
      _ = τ * ‖v‖ := by ring
  exact ⟨hsum_θ, hp_coord, hmvt, hcoeff⟩

private lemma compositeGoF_det_estimate {ι : Type*} {s : ℕ} [Fintype ι] [DecidableEq ι]
    (p₀ : StdSimplex NNReal ι) (hp₀ : ∀ j, 0 < p₀.weights j)
    {p : EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ ι} {θ₀ θ : EuclideanSpace ℝ (Fin s)}
    {J_fn : EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin s) →L[ℝ] EuclideanSpace ℝ ι}
    (A : EuclideanSpace ℝ (Fin s) →L[ℝ] EuclideanSpace ℝ ι)
    (hA_eq : A = (Ch19.whiteningMatrix p₀).toEuclideanLin.toContinuousLinearMap.comp (J_fn θ₀))
    (W : Submodule ℝ (EuclideanSpace ℝ ι))
    (hW_eq : W = LinearMap.range (A : EuclideanSpace ℝ (Fin s) →ₗ[ℝ] EuclideanSpace ℝ ι))
    (A_pinv : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ (Fin s))
    (hA_pinv_cancel : ∀ v : EuclideanSpace ℝ (Fin s), A_pinv (A v) = v)
    (hA_A_pinv : ∀ z : EuclideanSpace ℝ ι, A (A_pinv z) = W.starProjection z)
    {C_W C_pinv C_tot : ℝ}
    (hC_W : ‖(Ch19.whiteningMatrix p₀).toEuclideanLin.toContinuousLinearMap‖ ≤ C_W)
    (hC_pinv : ‖A_pinv‖ ≤ C_pinv) (hC_pinv_pos : 0 < C_pinv)
    (hC_tot : C_tot = C_W * C_pinv + 2 * C_pinv)
    (pHat : EuclideanSpace ℝ ι) {n : ℕ} (hn : 1 ≤ n) {κ : ℝ} (hκ : κ ∈ Set.Ioo (0 : ℝ) 1)
    (hsum_θ : ∀ v, ∑ j : ι, (J_fn θ v) j = 0)
    (hp_coord : ∀ j, (p₀.weights j : ℝ) / 2 ≤ p θ j ∧
      |p θ j - (p₀.weights j : ℝ)| ≤ κ * (p₀.weights j : ℝ) / 2)
    (hmvt : ‖p θ - p θ₀ - J_fn θ₀ (θ - θ₀)‖ ≤ κ * ‖θ - θ₀‖)
    (hcoeff : ∀ v j, |(J_fn θ₀ v) j / (p₀.weights j : ℝ) - (J_fn θ v) j / p θ j| ≤
      (κ / ((Fintype.card ι : ℝ) + 1)) * ‖v‖)
    (hscore : ∀ v, ∑ j : ι, (pHat j / p θ j) * (J_fn θ v) j = 0)
    (hκ_small : C_tot * κ ≤ 1 / 2) :
    let w : EuclideanSpace ℝ ι :=
      (Ch19.whiteningMatrix p₀).toEuclideanLin (√(n : ℝ) • (pHat - p θ₀))
    let δ : EuclideanSpace ℝ (Fin s) := √(n : ℝ) • (θ - θ₀)
    let B : EuclideanSpace ℝ ι := √(n : ℝ) • (pHat - p θ)
    ‖δ - A_pinv w‖ ≤ (2 * C_pinv * C_tot) * κ * ‖w‖ ∧
    ‖(Ch19.whiteningMatrix p₀).toEuclideanLin B - (w - W.starProjection w)‖ ≤
      (4 * C_tot + C_W * C_pinv) * κ * ‖w‖ ∧
    |pearsonGoFStat (n : ℝ) (fun j ↦ (n : ℝ) * pHat j) (fun j ↦ p θ j) -
      ‖(Ch19.whiteningMatrix p₀).toEuclideanLin B‖ ^ 2| ≤
      κ * ‖(Ch19.whiteningMatrix p₀).toEuclideanLin B‖ ^ 2 := by
  intro w δ B
  have hC_W0 : 0 ≤ C_W := (norm_nonneg _).trans hC_W
  have hC_tot0 : 0 ≤ C_tot := by
    rw [hC_tot]
    exact add_nonneg (mul_nonneg hC_W0 hC_pinv_pos.le) (mul_nonneg two_pos.le hC_pinv_pos.le)
  have hpearson : pearsonGoFStat (n : ℝ) (fun j ↦ (n : ℝ) * pHat j) (fun j ↦ p θ j) =
      ∑ j : ι, B j ^ 2 / p θ j := by
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [pearsonGoFStat_eq_mul_sum hn_ne, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    change (n : ℝ) * (((n : ℝ) * pHat j / (n : ℝ) - p θ j) ^ 2 / p θ j) =
      (√(n : ℝ) * (pHat j - p θ j)) ^ 2 / p θ j
    rw [mul_div_cancel_left₀ _ hn_ne, mul_pow, Real.sq_sqrt hn_nonneg]
    ring
  have hpearson_diff :
      |pearsonGoFStat (n : ℝ) (fun j ↦ (n : ℝ) * pHat j) (fun j ↦ p θ j) -
        ‖(Ch19.whiteningMatrix p₀).toEuclideanLin B‖ ^ 2| ≤
        κ * ‖(Ch19.whiteningMatrix p₀).toEuclideanLin B‖ ^ 2 := by
    rw [hpearson, compositeGoF_whitening_norm_sq, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    have hpj_pos : (0 : ℝ) < (p₀.weights j : ℝ) := hp₀ j
    have hpθ_pos : (0 : ℝ) < p θ j := lt_of_lt_of_le (half_pos hpj_pos) (hp_coord j).1
    have hdiff_eq : B j ^ 2 / p θ j - B j ^ 2 / (p₀.weights j : ℝ) =
        B j ^ 2 * ((p₀.weights j : ℝ) - p θ j) / (p θ j * (p₀.weights j : ℝ)) := by
      field_simp [hpθ_pos.ne', hpj_pos.ne']
    rw [hdiff_eq, abs_div, abs_mul, abs_of_nonneg (sq_nonneg _),
      abs_of_pos (mul_pos hpθ_pos hpj_pos), abs_sub_comm]
    have hnum_le : B j ^ 2 * |p θ j - (p₀.weights j : ℝ)| ≤
        B j ^ 2 * (κ * (p₀.weights j : ℝ) / 2) :=
      mul_le_mul_of_nonneg_left (hp_coord j).2 (sq_nonneg _)
    have hden_lb : (p₀.weights j : ℝ) / 2 * (p₀.weights j : ℝ) ≤ p θ j * (p₀.weights j : ℝ) :=
      mul_le_mul_of_nonneg_right (hp_coord j).1 hpj_pos.le
    have hnum_nn : 0 ≤ B j ^ 2 * (κ * (p₀.weights j : ℝ) / 2) :=
      mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg hκ.1.le hpj_pos.le) (by norm_num))
    have hden_pos : 0 < (p₀.weights j : ℝ) / 2 * (p₀.weights j : ℝ) :=
      mul_pos (half_pos hpj_pos) hpj_pos
    calc B j ^ 2 * |p θ j - (p₀.weights j : ℝ)| / (p θ j * (p₀.weights j : ℝ))
        ≤ (B j ^ 2 * (κ * (p₀.weights j : ℝ) / 2)) / (p θ j * (p₀.weights j : ℝ)) :=
          div_le_div_of_nonneg_right hnum_le (mul_pos hpθ_pos hpj_pos).le
      _ ≤ (B j ^ 2 * (κ * (p₀.weights j : ℝ) / 2)) /
            ((p₀.weights j : ℝ) / 2 * (p₀.weights j : ℝ)) :=
          div_le_div_of_nonneg_left hnum_nn hden_pos hden_lb
      _ = κ * (B j ^ 2 / (p₀.weights j : ℝ)) := by field_simp [hpj_pos.ne']
  let u : EuclideanSpace ℝ (Fin s) := A_pinv w
  let e : EuclideanSpace ℝ (Fin s) := δ - u
  let r_rem : EuclideanSpace ℝ ι := √(n : ℝ) • (p θ - p θ₀ - J_fn θ₀ (θ - θ₀))
  have hB_decomp : (Ch19.whiteningMatrix p₀).toEuclideanLin B =
      (w - W.starProjection w) - A e - (Ch19.whiteningMatrix p₀).toEuclideanLin r_rem := by
    have hAu : A u = W.starProjection w := hA_A_pinv w
    have hsub_θ : B = √(n : ℝ) • (pHat - p θ₀) - (J_fn θ₀ δ + r_rem) := by
      dsimp only [B, δ, r_rem]
      rw [(J_fn θ₀).map_smul, ← smul_add, ← smul_sub]
      congr 1
      abel
    have hW_eq' : (Ch19.whiteningMatrix p₀).toEuclideanLin (J_fn θ₀ δ) = A δ := by
      rw [hA_eq]
      rfl
    rw [hsub_θ, map_sub, map_add, hW_eq']
    have hAe : A e = A δ - W.starProjection w := by
      dsimp only [e]
      rw [map_sub, hAu]
    rw [hAe]
    dsimp only [w]
    abel
  have hscore_inner : ∀ v : EuclideanSpace ℝ (Fin s),
      ⟪A v, (Ch19.whiteningMatrix p₀).toEuclideanLin B⟫ =
        ∑ j : ι, B j * ((J_fn θ₀ v) j / (p₀.weights j : ℝ) - (J_fn θ v) j / p θ j) := fun v ↦ by
    have hscore_B : ∑ j : ι, (B j / p θ j) * (J_fn θ v) j = 0 := by
      have h0 : ∑ j : ι, ((pHat j - p θ j) / p θ j) * (J_fn θ v) j = 0 := by
        have hsplit : ∀ j : ι, ((pHat j - p θ j) / p θ j) * (J_fn θ v) j =
            (pHat j / p θ j) * (J_fn θ v) j - (J_fn θ v) j := fun j ↦ by
          have hpj_pos : (0 : ℝ) < (p₀.weights j : ℝ) := hp₀ j
          have hpθ_ne : p θ j ≠ 0 := (lt_of_lt_of_le (half_pos hpj_pos) (hp_coord j).1).ne'
          field_simp [hpθ_ne]
        simp_rw [hsplit, Finset.sum_sub_distrib, hscore v, hsum_θ v, sub_zero]
      have hmul0 := congr_arg (√(n : ℝ) * ·) h0
      rw [mul_zero, Finset.mul_sum] at hmul0
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hmul0
      dsimp only [B]
      rw [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      ring
    have hinner1 : ⟪A v, (Ch19.whiteningMatrix p₀).toEuclideanLin B⟫ =
        ∑ j : ι, B j * ((J_fn θ₀ v) j / (p₀.weights j : ℝ)) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change (Ch19.whiteningMatrix p₀).toEuclideanLin B j * A v j = _
      have hAv : A v j = (√(p₀.weights j : ℝ))⁻¹ * (J_fn θ₀ v) j := by
        rw [hA_eq]
        exact compositeGoF_whitening_apply p₀ (J_fn θ₀ v) j
      rw [compositeGoF_whitening_apply, hAv]
      calc (√(p₀.weights j : ℝ))⁻¹ * B j * ((√(p₀.weights j : ℝ))⁻¹ * (J_fn θ₀ v) j)
          = B j * ((J_fn θ₀ v) j * ((√(p₀.weights j : ℝ))⁻¹ * (√(p₀.weights j : ℝ))⁻¹)) := by
              ring
        _ = B j * ((J_fn θ₀ v) j / (p₀.weights j : ℝ)) := by
              have hinv_sq : (√(p₀.weights j : ℝ))⁻¹ * (√(p₀.weights j : ℝ))⁻¹ =
                  (p₀.weights j : ℝ)⁻¹ := by
                rw [← mul_inv, Real.mul_self_sqrt (NNReal.coe_nonneg _)]
              rw [hinv_sq, div_eq_mul_inv]
    rw [hinner1, ← sub_zero (∑ j : ι, B j * ((J_fn θ₀ v) j / (p₀.weights j : ℝ))), ← hscore_B,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hscore_bd : ∀ v : EuclideanSpace ℝ (Fin s),
      |⟪A v, (Ch19.whiteningMatrix p₀).toEuclideanLin B⟫| ≤
        κ * ‖(Ch19.whiteningMatrix p₀).toEuclideanLin B‖ * ‖v‖ := fun v ↦ by
    rw [hscore_inner v]
    have hB_le : ‖B‖ ≤ ‖(Ch19.whiteningMatrix p₀).toEuclideanLin B‖ :=
      compositeGoF_norm_le_whitening p₀ hp₀ B
    have hκ0 : 0 ≤ κ := hκ.1.le
    have hterm_nn : 0 ≤ κ * ‖(Ch19.whiteningMatrix p₀).toEuclideanLin B‖ * ‖v‖ :=
      mul_nonneg (mul_nonneg hκ0 (norm_nonneg _)) (norm_nonneg _)
    calc |∑ j : ι, B j * ((J_fn θ₀ v) j / (p₀.weights j : ℝ) - (J_fn θ v) j / p θ j)|
        ≤ ∑ j : ι, |B j * ((J_fn θ₀ v) j / (p₀.weights j : ℝ) - (J_fn θ v) j / p θ j)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : ι, ‖(Ch19.whiteningMatrix p₀).toEuclideanLin B‖ *
            ((κ / ((Fintype.card ι : ℝ) + 1)) * ‖v‖) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul]
          have hBj1 : |B j| ≤ ‖B‖ := by
            simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le B j
          exact mul_le_mul (hBj1.trans hB_le) (hcoeff v j) (abs_nonneg _) (norm_nonneg _)
      _ = ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) + 1)) *
            (κ * ‖(Ch19.whiteningMatrix p₀).toEuclideanLin B‖ * ‖v‖) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
      _ ≤ 1 * (κ * ‖(Ch19.whiteningMatrix p₀).toEuclideanLin B‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_right (div_le_one_of_le₀ (by linarith) (by positivity)) hterm_nn
      _ = κ * ‖(Ch19.whiteningMatrix p₀).toEuclideanLin B‖ * ‖v‖ := one_mul _
  have he_le : ‖e‖ ≤ C_pinv * ‖A e‖ := by
    calc ‖e‖ = ‖A_pinv (A e)‖ := by rw [hA_pinv_cancel e]
      _ ≤ ‖A_pinv‖ * ‖A e‖ := A_pinv.le_opNorm (A e)
      _ ≤ C_pinv * ‖A e‖ := mul_le_mul_of_nonneg_right hC_pinv (norm_nonneg _)
  have hu_le : ‖u‖ ≤ C_pinv * ‖w‖ := by
    calc ‖u‖ = ‖A_pinv w‖ := rfl
      _ ≤ ‖A_pinv‖ * ‖w‖ := A_pinv.le_opNorm w
      _ ≤ C_pinv * ‖w‖ := mul_le_mul_of_nonneg_right hC_pinv (norm_nonneg _)
  have hr_rem_le : ‖(Ch19.whiteningMatrix p₀).toEuclideanLin r_rem‖ ≤
      C_W * κ * C_pinv * (‖A e‖ + ‖w‖) := by
    have hr_norm : ‖r_rem‖ ≤ κ * ‖δ‖ := by
      dsimp only [r_rem, δ]
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_left_comm]
      exact mul_le_mul_of_nonneg_left hmvt (Real.sqrt_nonneg _)
    have hδ_le : ‖δ‖ ≤ C_pinv * (‖A e‖ + ‖w‖) := by
      calc ‖δ‖ = ‖e + u‖ := by simp [e]
        _ ≤ ‖e‖ + ‖u‖ := norm_add_le _ _
        _ ≤ C_pinv * ‖A e‖ + C_pinv * ‖w‖ := add_le_add he_le hu_le
        _ = C_pinv * (‖A e‖ + ‖w‖) := by ring
    calc ‖(Ch19.whiteningMatrix p₀).toEuclideanLin r_rem‖
        = ‖(Ch19.whiteningMatrix p₀).toEuclideanLin.toContinuousLinearMap r_rem‖ := rfl
      _ ≤ ‖(Ch19.whiteningMatrix p₀).toEuclideanLin.toContinuousLinearMap‖ * ‖r_rem‖ :=
          (Ch19.whiteningMatrix p₀).toEuclideanLin.toContinuousLinearMap.le_opNorm r_rem
      _ ≤ C_W * ‖r_rem‖ := mul_le_mul_of_nonneg_right hC_W (norm_nonneg _)
      _ ≤ C_W * (κ * ‖δ‖) := mul_le_mul_of_nonneg_left hr_norm hC_W0
      _ ≤ C_W * (κ * (C_pinv * (‖A e‖ + ‖w‖))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδ_le hκ.1.le) hC_W0
      _ = C_W * κ * C_pinv * (‖A e‖ + ‖w‖) := by ring
  have hw_orth_le : ‖w - W.starProjection w‖ ≤ ‖w‖ := by
    have hpy := Submodule.norm_sq_eq_add_norm_sq_starProjection w W
    have hsub_orth : w - W.starProjection w = Wᗮ.starProjection w :=
      sub_eq_of_eq_add' (W.starProjection_add_starProjection_orthogonal w).symm
    rw [hsub_orth]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
      linarith [sq_nonneg ‖W.starProjection w‖])
  have hCW_Cpinv_small : C_W * κ * C_pinv ≤ 1 := by
    have h1 : C_W * C_pinv ≤ C_tot := by
      rw [hC_tot]
      linarith [hC_pinv_pos]
    calc C_W * κ * C_pinv = (C_W * C_pinv) * κ := by ring
      _ ≤ C_tot * κ := mul_le_mul_of_nonneg_right h1 hκ.1.le
      _ ≤ 1 / 2 := hκ_small
      _ ≤ 1 := by norm_num
  have hB_norm_le : ‖(Ch19.whiteningMatrix p₀).toEuclideanLin B‖ ≤ 2 * (‖A e‖ + ‖w‖) := by
    calc ‖(Ch19.whiteningMatrix p₀).toEuclideanLin B‖
        = ‖(w - W.starProjection w) - A e - (Ch19.whiteningMatrix p₀).toEuclideanLin r_rem‖ := by
          rw [hB_decomp]
      _ ≤ ‖(w - W.starProjection w) - A e‖ +
            ‖(Ch19.whiteningMatrix p₀).toEuclideanLin r_rem‖ := norm_sub_le _ _
      _ ≤ (‖w - W.starProjection w‖ + ‖A e‖) +
            ‖(Ch19.whiteningMatrix p₀).toEuclideanLin r_rem‖ :=
          add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ (‖w‖ + ‖A e‖) + C_W * κ * C_pinv * (‖A e‖ + ‖w‖) :=
          add_le_add (add_le_add hw_orth_le le_rfl) hr_rem_le
      _ = (1 + C_W * κ * C_pinv) * (‖A e‖ + ‖w‖) := by ring
      _ ≤ (1 + 1) * (‖A e‖ + ‖w‖) :=
          mul_le_mul_of_nonneg_right (add_le_add le_rfl hCW_Cpinv_small)
            (add_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = 2 * (‖A e‖ + ‖w‖) := by ring
  have hAe_sq : ‖A e‖ ^ 2 ≤ ‖A e‖ * (C_tot * κ * (‖A e‖ + ‖w‖)) := by
    have horth : ⟪A e, w - W.starProjection w⟫ = 0 :=
      (Submodule.mem_orthogonal W (w - W.starProjection w)).mp
        (W.sub_starProjection_mem_orthogonal w) (A e) (hW_eq ▸ ⟨e, rfl⟩)
    have hid : ‖A e‖ ^ 2 = -⟪A e, (Ch19.whiteningMatrix p₀).toEuclideanLin B⟫ -
        ⟪A e, (Ch19.whiteningMatrix p₀).toEuclideanLin r_rem⟫ := by
      have h1 : ⟪A e, (Ch19.whiteningMatrix p₀).toEuclideanLin B⟫ =
          -⟪A e, A e⟫ - ⟪A e, (Ch19.whiteningMatrix p₀).toEuclideanLin r_rem⟫ := by
        rw [hB_decomp, inner_sub_right, inner_sub_right, horth, zero_sub]
      rw [← real_inner_self_eq_norm_sq]
      linarith
    have h_abs1 : |-⟪A e, (Ch19.whiteningMatrix p₀).toEuclideanLin B⟫| ≤
        ‖A e‖ * (2 * C_pinv * κ * (‖A e‖ + ‖w‖)) := by
      rw [abs_neg]
      have h1 : κ * ‖(Ch19.whiteningMatrix p₀).toEuclideanLin B‖ ≤ κ * (2 * (‖A e‖ + ‖w‖)) :=
        mul_le_mul_of_nonneg_left hB_norm_le hκ.1.le
      calc |⟪A e, (Ch19.whiteningMatrix p₀).toEuclideanLin B⟫|
          ≤ κ * ‖(Ch19.whiteningMatrix p₀).toEuclideanLin B‖ * ‖e‖ := hscore_bd e
        _ ≤ (κ * (2 * (‖A e‖ + ‖w‖))) * (C_pinv * ‖A e‖) :=
            mul_le_mul h1 he_le (norm_nonneg _)
              (mul_nonneg hκ.1.le
                (mul_nonneg two_pos.le (add_nonneg (norm_nonneg _) (norm_nonneg _))))
        _ = ‖A e‖ * (2 * C_pinv * κ * (‖A e‖ + ‖w‖)) := by ring
    have h_abs2 : |⟪A e, (Ch19.whiteningMatrix p₀).toEuclideanLin r_rem⟫| ≤
        ‖A e‖ * (C_W * C_pinv * κ * (‖A e‖ + ‖w‖)) := by
      calc |⟪A e, (Ch19.whiteningMatrix p₀).toEuclideanLin r_rem⟫|
          ≤ ‖A e‖ * ‖(Ch19.whiteningMatrix p₀).toEuclideanLin r_rem‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ ‖A e‖ * (C_W * κ * C_pinv * (‖A e‖ + ‖w‖)) :=
            mul_le_mul_of_nonneg_left hr_rem_le (norm_nonneg _)
        _ = ‖A e‖ * (C_W * C_pinv * κ * (‖A e‖ + ‖w‖)) := by ring
    calc ‖A e‖ ^ 2
        = -⟪A e, (Ch19.whiteningMatrix p₀).toEuclideanLin B⟫ -
            ⟪A e, (Ch19.whiteningMatrix p₀).toEuclideanLin r_rem⟫ := hid
      _ ≤ |-⟪A e, (Ch19.whiteningMatrix p₀).toEuclideanLin B⟫| +
            |⟪A e, (Ch19.whiteningMatrix p₀).toEuclideanLin r_rem⟫| := by
          linarith [le_abs_self (-⟪A e, (Ch19.whiteningMatrix p₀).toEuclideanLin B⟫),
            neg_le_abs (⟪A e, (Ch19.whiteningMatrix p₀).toEuclideanLin r_rem⟫)]
      _ ≤ ‖A e‖ * (2 * C_pinv * κ * (‖A e‖ + ‖w‖)) +
            ‖A e‖ * (C_W * C_pinv * κ * (‖A e‖ + ‖w‖)) := add_le_add h_abs1 h_abs2
      _ = ‖A e‖ * (C_tot * κ * (‖A e‖ + ‖w‖)) := by
          rw [hC_tot]
          ring
  have hAe_le : ‖A e‖ ≤ 2 * C_tot * κ * ‖w‖ := by
    by_cases hAe0 : A e = 0
    · rw [hAe0, norm_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg two_pos.le hC_tot0) hκ.1.le) (norm_nonneg _)
    · have hAe_pos : 0 < ‖A e‖ := norm_pos_iff.mpr hAe0
      have hlin : ‖A e‖ ≤ C_tot * κ * (‖A e‖ + ‖w‖) :=
        le_of_mul_le_mul_left (by simpa only [sq] using hAe_sq) hAe_pos
      have hhalf : C_tot * κ * ‖A e‖ ≤ (1 / 2) * ‖A e‖ :=
        mul_le_mul_of_nonneg_right hκ_small (norm_nonneg _)
      linarith
  have he_bd : ‖e‖ ≤ (2 * C_pinv * C_tot) * κ * ‖w‖ := by
    calc ‖e‖ ≤ C_pinv * ‖A e‖ := he_le
      _ ≤ C_pinv * (2 * C_tot * κ * ‖w‖) := mul_le_mul_of_nonneg_left hAe_le hC_pinv_pos.le
      _ = (2 * C_pinv * C_tot) * κ * ‖w‖ := by ring
  have hres_bd : ‖(Ch19.whiteningMatrix p₀).toEuclideanLin B - (w - W.starProjection w)‖ ≤
      (4 * C_tot + C_W * C_pinv) * κ * ‖w‖ := by
    have hdiff : (Ch19.whiteningMatrix p₀).toEuclideanLin B - (w - W.starProjection w) =
        -(A e + (Ch19.whiteningMatrix p₀).toEuclideanLin r_rem) := by
      rw [hB_decomp]
      abel
    rw [hdiff, norm_neg]
    have hmul_Ae : (1 + C_W * κ * C_pinv) * ‖A e‖ ≤ (1 + 1) * (2 * C_tot * κ * ‖w‖) :=
      mul_le_mul (add_le_add le_rfl hCW_Cpinv_small) hAe_le (norm_nonneg _) (by norm_num)
    calc ‖A e + (Ch19.whiteningMatrix p₀).toEuclideanLin r_rem‖
        ≤ ‖A e‖ + ‖(Ch19.whiteningMatrix p₀).toEuclideanLin r_rem‖ := norm_add_le _ _
      _ ≤ ‖A e‖ + C_W * κ * C_pinv * (‖A e‖ + ‖w‖) := add_le_add le_rfl hr_rem_le
      _ = (1 + C_W * κ * C_pinv) * ‖A e‖ + C_W * C_pinv * κ * ‖w‖ := by ring
      _ ≤ (1 + 1) * (2 * C_tot * κ * ‖w‖) + C_W * C_pinv * κ * ‖w‖ :=
          add_le_add hmul_Ae le_rfl
      _ = (4 * C_tot + C_W * C_pinv) * κ * ‖w‖ := by ring
  exact ⟨he_bd, hres_bd, hpearson_diff⟩

private lemma compositeGoF_o1_of_bound {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {μ : Measure Ω} {X : ℕ → Ω → E} {W : ℕ → Ω → ℝ}
    {C : ℝ} (hC : 0 < C) (hW_BigO : IsBigOP μ W atTop (fun _ ↦ 1))
    {G : ℝ → ℕ → Ω → Prop}
    (hG_prob : ∀ η > 0, Tendsto (fun n : ℕ ↦ μ {ω | ¬ G η n ω}) atTop (𝓝 0))
    (hbound : ∀ κ ∈ Set.Ioo (0 : ℝ) 1, ∃ η > 0, ∀ᵐ ω ∂μ, ∀ n ≥ 1,
      G η n ω → ‖X n ω‖ ≤ C * κ * ‖W n ω‖) :
    IsLittleOP μ X atTop (fun _ ↦ 1) := by
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro γ hγ
  by_cases hγ_top : γ = ⊤
  · exact Eventually.of_forall fun _ ↦ hγ_top ▸ le_top
  have hγ_pos : 0 < γ.toReal := ENNReal.toReal_pos hγ.ne' hγ_top
  obtain ⟨M, hM, hFM⟩ := hW_BigO (γ.toReal / 2) (half_pos hγ_pos)
  let κ : ℝ := min (1 / 2) (ε / (2 * C * M))
  have hκ_mem : κ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_min (by norm_num) (by positivity), (min_le_left _ _).trans_lt (by norm_num)⟩
  obtain ⟨η, hη_pos, hgood⟩ := hbound κ hκ_mem
  have hG_ev : ∀ᶠ n : ℕ in atTop, μ {ω | ¬ G η n ω} < ENNReal.ofReal (γ.toReal / 2) :=
    (hG_prob η hη_pos).eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hγ_pos)))
  filter_upwards [hFM, hG_ev, Filter.eventually_ge_atTop 1] with n hnM hnG hn1
  have hsub : {ω | ε * |(1 : ℝ)| < ‖X n ω‖} ≤ᵐ[μ]
      {ω | M * |(1 : ℝ)| < ‖W n ω‖} ∪ {ω | ¬ G η n ω} := by
    filter_upwards [hgood] with ω hωgood hω
    simp only [Set.mem_union, Set.mem_ofPred_eq, abs_one, mul_one] at hω ⊢
    by_contra! hnot
    obtain ⟨hW_le, hG_in⟩ := hnot
    have hX_le := hωgood n hn1 hG_in
    have hκM : C * κ * M ≤ ε := by
      have hle : κ ≤ ε / (2 * C * M) := min_le_right _ _
      calc C * κ * M ≤ C * (ε / (2 * C * M)) * M := by gcongr
        _ = ε / 2 := by field_simp [hC.ne', hM.ne']
        _ ≤ ε := half_le_self hε.le
    have hle_ε : ‖X n ω‖ ≤ ε := by
      calc ‖X n ω‖ ≤ C * κ * ‖W n ω‖ := hX_le
        _ ≤ C * κ * M := mul_le_mul_of_nonneg_left hW_le (mul_nonneg hC.le hκ_mem.1.le)
        _ ≤ ε := hκM
    exact hω.not_ge hle_ε
  calc μ {ω | ε * |(1 : ℝ)| < ‖X n ω‖}
      ≤ μ ({ω | M * |(1 : ℝ)| < ‖W n ω‖} ∪ {ω | ¬ G η n ω}) := measure_mono_ae hsub
    _ ≤ μ {ω | M * |(1 : ℝ)| < ‖W n ω‖} + μ {ω | ¬ G η n ω} := measure_union_le _ _
    _ ≤ ENNReal.ofReal (γ.toReal / 2) + ENNReal.ofReal (γ.toReal / 2) := add_le_add hnM hnG.le
    _ = γ := by
        rw [← ENNReal.ofReal_add (half_pos hγ_pos).le (half_pos hγ_pos).le, add_halves,
          ENNReal.ofReal_toReal hγ_top]

/-- **Composite Pearson's Chi-Squared Goodness-of-Fit Rejection Region**
(Wasserman, Theorem 10.29): `{x | χ²_{k - 1 - s, 1 - α} < pearsonGoFStat n (counts x) (pHat x)}`.
-/
def pearsonGoFCompositeRejectionRegion {ι X : Type*} [Fintype ι] (s : ℕ) (n : ℝ)
    (counts : X → ι → ℝ) (pHat : X → ι → ℝ) (α : ℝ) : Set X :=
  {x | chiSquaredQuantile ((Fintype.card ι - 1 - s : ℕ) : ℝ) (1 - α) <
    pearsonGoFStat n (counts x) (pHat x)}

/-- **Composite Pearson's Chi-Squared Goodness-of-Fit Test Indicator** (Wasserman, Theorem 10.29):
`1` on `pearsonGoFCompositeRejectionRegion`, else `0`. -/
noncomputable def pearsonGoFCompositeTest {ι X : Type*} [Fintype ι] (s : ℕ) (n : ℝ)
    (counts : X → ι → ℝ) (pHat : X → ι → ℝ) (α : ℝ) : X → ℝ :=
  (pearsonGoFCompositeRejectionRegion s n counts pHat α).indicator 1

private lemma compositeGoF_prob_limits {Ω ι : Type*} {s : ℕ} [MeasurableSpace Ω] [Fintype ι]
    [DecidableEq ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (p₀ : StdSimplex NNReal ι) (hp₀ : ∀ j, 0 < p₀.weights j)
    (p : EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ ι)
    {θ₀ : EuclideanSpace ℝ (Fin s)}
    (hp₀_eq : ∀ j, p θ₀ j = (p₀.weights j : ℝ))
    (hp_sum : ∀ θ, ∑ j : ι, p θ j = 1)
    {J_fn : EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin s) →L[ℝ] EuclideanSpace ℝ ι}
    (hp_deriv : ∃ r₀ > 0, ∀ θ ∈ Metric.ball θ₀ r₀, HasFDerivAt p (J_fn θ) θ)
    (hJ_cont : ContinuousAt J_fn θ₀) (hJ_inj : Function.Injective (J_fn θ₀))
    {Y : ℕ → Ω → EuclideanSpace ℝ ι} (hindep : iIndepFun Y μ)
    (hY : ∀ i, HasLaw (Y i)
      ((TauCeti.Probability.multinomialMeasure 1 p₀).map
        TauCeti.Probability.multinomialToEuclidean) μ)
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin s)}
    (hcons : Ch06.IsWeaklyConsistent μ θ_hat θ₀)
    (hscore_eq : Tendsto (fun (n : ℕ) ↦ μ {ω | ∃ v : EuclideanSpace ℝ (Fin s),
      ∑ j : ι, (((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Y i ω) j / p (θ_hat n ω) j) *
        (J_fn (θ_hat n ω) v) j ≠ 0}) atTop (𝓝 0)) :
    let W_mat := Ch19.whiteningMatrix p₀
    let A : EuclideanSpace ℝ (Fin s) →L[ℝ] EuclideanSpace ℝ ι :=
      W_mat.toEuclideanLin.toContinuousLinearMap.comp (J_fn θ₀)
    let hA_inj : Function.Injective (A : EuclideanSpace ℝ (Fin s) →ₗ[ℝ] EuclideanSpace ℝ ι) :=
      (compositeGoF_whitening_inj p₀ hp₀).comp hJ_inj
    let W : Submodule ℝ (EuclideanSpace ℝ ι) :=
      LinearMap.range (A : EuclideanSpace ℝ (Fin s) →ₗ[ℝ] EuclideanSpace ℝ ι)
    let K : Submodule ℝ (EuclideanSpace ℝ ι) :=
      (Submodule.span ℝ {Ch19.sqrtProbVec p₀} ⊔ W)ᗮ
    let A_pinv : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ (Fin s) :=
      ((LinearEquiv.ofInjective (A : EuclideanSpace ℝ (Fin s) →ₗ[ℝ] EuclideanSpace ℝ ι)
        hA_inj).symm.toLinearMap.comp W.orthogonalProjectionOnto.toLinearMap).toContinuousLinearMap
    let pVec : EuclideanSpace ℝ ι := (EuclideanSpace.equiv ι ℝ).symm fun j ↦ (p₀.weights j : ℝ)
    let w_n : ℕ → Ω → EuclideanSpace ℝ ι := fun (n : ℕ) ω ↦
      W_mat.toEuclideanLin (√(n : ℝ) • ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Y i ω - pVec))
    IsLittleOP μ (fun (n : ℕ) ω ↦ √(n : ℝ) • (θ_hat n ω - θ₀) - A_pinv (w_n n ω))
      atTop (fun _ ↦ 1) ∧
    IsLittleOP μ
      (fun (n : ℕ) ω ↦ pearsonGoFStat (n : ℝ) (fun j ↦ (∑ k ∈ Finset.range n, Y k ω) j)
          (fun j ↦ p (θ_hat n ω) j) -
        ‖K.orthogonalProjectionOnto (w_n n ω)‖ ^ 2)
      atTop (fun _ ↦ 1) := by
  intro W_mat A hA_inj W K A_pinv pVec w_n
  obtain ⟨r₀, hr₀, hderiv_ball⟩ := hp_deriv
  have hJ₀_sum : ∀ v, ∑ j : ι, (J_fn θ₀ v) j = 0 :=
    compositeGoF_deriv_sum_zero hp_sum (hderiv_ball θ₀ (Metric.mem_ball_self hr₀))
  have hW_le_K₀ : W ≤ (Submodule.span ℝ {Ch19.sqrtProbVec p₀})ᗮ :=
    compositeGoF_whitened_range_le p₀ hp₀ (J_fn θ₀) hJ₀_sum
  obtain ⟨hae_mem, hw_BigO⟩ := compositeGoF_w_n_mem_and_BigO p₀ hp₀ hindep hY
  let C_W : ℝ := ‖W_mat.toEuclideanLin.toContinuousLinearMap‖
  let C_pinv : ℝ := ‖A_pinv‖ + 1
  let C_tot : ℝ := C_W * C_pinv + 2 * C_pinv
  have hC_pinv : 0 < C_pinv := by positivity
  have hC_tot : 0 < C_tot := by positivity
  let C_theta : ℝ := 2 * C_pinv * C_tot
  let C_res : ℝ := 4 * C_tot + C_W * C_pinv
  have hC_theta : 0 < C_theta := by positivity
  have hC_res : 0 < C_res := by positivity
  have hpVec_eq : p θ₀ = pVec := by
    ext j
    exact hp₀_eq j
  let B_n : ℕ → Ω → EuclideanSpace ℝ ι := fun (n : ℕ) ω ↦
    √(n : ℝ) • ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Y i ω - p (θ_hat n ω))
  have hae_sum_Y : ∀ᵐ ω ∂μ, ∀ k : ℕ, ∑ j : ι, Y k ω j = 1 := compositeGoF_ae_sum_eq_one p₀ hY
  let G : ℝ → ℕ → Ω → Prop := fun η n ω ↦
    θ_hat n ω ∈ Metric.ball θ₀ η ∧
      ¬ ∃ v : EuclideanSpace ℝ (Fin s),
        ∑ j : ι, (((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Y i ω) j / p (θ_hat n ω) j) *
          (J_fn (θ_hat n ω) v) j ≠ 0
  have hG_prob : ∀ η > 0, Tendsto (fun n : ℕ ↦ μ {ω | ¬ G η n ω}) atTop (𝓝 0) := by
    intro η hη
    have ht1 : Tendsto (fun n ↦ μ {ω | θ_hat n ω ∉ Metric.ball θ₀ η}) atTop (𝓝 0) := by
      have hc := tendstoInMeasure_iff_dist.mp hcons η hη
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc
        (fun _ ↦ bot_le) fun n ↦ measure_mono fun ω hω ↦ ?_
      simp only [Set.mem_ofPred_eq, Metric.mem_ball, not_lt] at hω ⊢
      exact hω
    have hsum := ht1.add hscore_eq
    rw [zero_add] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ ↦ bot_le) fun n ↦ ?_
    refine (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)
    simp only [Set.mem_union, Set.mem_ofPred_eq, G, not_and_or, not_not] at hω ⊢
    exact hω
  have hA_pinv_cancel : ∀ v : EuclideanSpace ℝ (Fin s), A_pinv (A v) = v := fun v ↦ by
    let equiv := LinearEquiv.ofInjective (A : EuclideanSpace ℝ (Fin s) →ₗ[ℝ] EuclideanSpace ℝ ι)
      hA_inj
    have hproj : W.orthogonalProjectionOnto (A v) = equiv v := by
      apply Subtype.ext
      change (W.starProjection (A v)) = A v
      exact Submodule.starProjection_eq_self_iff.mpr ⟨v, rfl⟩
    change equiv.symm (W.orthogonalProjectionOnto (A v)) = v
    rw [hproj, LinearEquiv.symm_apply_apply]
  have hA_A_pinv : ∀ z : EuclideanSpace ℝ ι, A (A_pinv z) = W.starProjection z := fun z ↦ by
    let equiv := LinearEquiv.ofInjective (A : EuclideanSpace ℝ (Fin s) →ₗ[ℝ] EuclideanSpace ℝ ι)
      hA_inj
    change (A : EuclideanSpace ℝ (Fin s) →ₗ[ℝ] EuclideanSpace ℝ ι)
        (equiv.symm (W.orthogonalProjectionOnto z)) = W.starProjection z
    rw [LinearEquiv.ofInjective_symm_apply, W.starProjection_apply]
  have hC_pinv_le : ‖A_pinv‖ ≤ C_pinv := by
    dsimp only [C_pinv]
    linarith
  have hgood_bound : ∀ κ ∈ Set.Ioo (0 : ℝ) 1, ∃ η > 0, ∀ᵐ ω ∂μ, ∀ n ≥ 1, G η n ω →
      ‖√(n : ℝ) • (θ_hat n ω - θ₀) - A_pinv (w_n n ω)‖ ≤ C_theta * κ * ‖w_n n ω‖ ∧
      ‖W_mat.toEuclideanLin (B_n n ω) - K.starProjection (w_n n ω)‖ ≤ C_res * κ * ‖w_n n ω‖ ∧
      |pearsonGoFStat (n : ℝ) (fun j ↦ (∑ i ∈ Finset.range n, Y i ω) j)
          (fun j ↦ p (θ_hat n ω) j) - ‖W_mat.toEuclideanLin (B_n n ω)‖ ^ 2| ≤
        κ * ‖W_mat.toEuclideanLin (B_n n ω)‖ ^ 2 := by
    intro κ hκ
    let κ' : ℝ := min κ (2 * C_tot)⁻¹
    have hκ'_pos : 0 < κ' := lt_min hκ.1 (by positivity)
    have hκ'_mem : κ' ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨hκ'_pos, lt_of_le_of_lt (min_le_left _ _) hκ.2⟩
    have hκ'_small : C_tot * κ' ≤ 1 / 2 := by
      have hle : κ' ≤ (2 * C_tot)⁻¹ := min_le_right _ _
      calc C_tot * κ' ≤ C_tot * (2 * C_tot)⁻¹ := mul_le_mul_of_nonneg_left hle hC_tot.le
        _ = 1 / 2 := by field_simp [hC_tot.ne']
    obtain ⟨η, hη_pos, hball⟩ := compositeGoF_local_ball p₀ hp₀ hp₀_eq hp_sum
      ⟨r₀, hr₀, hderiv_ball⟩ hJ_cont hκ'_mem
    refine ⟨η, hη_pos, ?_⟩
    filter_upwards [hae_sum_Y, hae_mem] with ω hω_sum hω_K₀ n hn ⟨hθ_in, hsc⟩
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    let pHat : EuclideanSpace ℝ ι := (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Y i ω
    have hpHat_sum : ∑ j : ι, pHat j = 1 := by
      dsimp only [pHat]
      simp only [PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      have hsum_swap : ∑ j : ι, (∑ i ∈ Finset.range n, Y i ω) j =
          ∑ i ∈ Finset.range n, ∑ j : ι, Y i ω j := by
        simp only [WithLp.ofLp_sum, Finset.sum_apply]
        exact Finset.sum_comm
      rw [hsum_swap]
      simp_rw [hω_sum]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      exact inv_mul_cancel₀ hn_ne
    have hscore_all : ∀ v, ∑ j : ι, (pHat j / p (θ_hat n ω) j) *
        (J_fn (θ_hat n ω) v) j = 0 := fun v ↦ by
      by_contra hne0
      exact hsc ⟨v, hne0⟩
    obtain ⟨hsum_θ, hp_coord, hmvt, hcoeff⟩ := hball (θ_hat n ω) hθ_in
    obtain ⟨h1, h2, h3⟩ := compositeGoF_det_estimate p₀ hp₀ A rfl W rfl A_pinv hA_pinv_cancel
      hA_A_pinv le_rfl hC_pinv_le hC_pinv rfl pHat hn hκ'_mem hsum_θ hp_coord hmvt hcoeff
      hscore_all hκ'_small
    have hw_eq : W_mat.toEuclideanLin (√(n : ℝ) • (pHat - p θ₀)) = w_n n ω := by
      dsimp only [w_n, pHat]
      rw [hpVec_eq]
    have hK_eq : w_n n ω - W.starProjection (w_n n ω) = K.starProjection (w_n n ω) :=
      (compositeGoF_residual_proj_eq (Submodule.span ℝ {Ch19.sqrtProbVec p₀}) W hW_le_K₀
        (hω_K₀ n hn)).symm
    have hcounts_eq : (fun j : ι ↦ (n : ℝ) * pHat j) =
        (fun j : ι ↦ (∑ i ∈ Finset.range n, Y i ω) j) := by
      ext j
      dsimp only [pHat]
      rw [PiLp.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hn_ne]
    rw [hw_eq] at h1 h2
    rw [hK_eq] at h2
    rw [hcounts_eq] at h3
    have hκ'_le : κ' ≤ κ := min_le_left _ _
    refine ⟨h1.trans ?_, h2.trans ?_, h3.trans ?_⟩
    · exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hκ'_le hC_theta.le) (norm_nonneg _)
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hκ'_le hC_res.le) (norm_nonneg _)
    · exact mul_le_mul_of_nonneg_right hκ'_le (sq_nonneg _)
  have hw_norm_BigO : IsBigOP μ (fun (n : ℕ) ω ↦ ‖w_n n ω‖) atTop (fun _ ↦ 1) :=
    isBigOP_norm hw_BigO
  have htheta_o1 : IsLittleOP μ
      (fun (n : ℕ) ω ↦ √(n : ℝ) • (θ_hat n ω - θ₀) - A_pinv (w_n n ω)) atTop (fun _ ↦ 1) :=
    compositeGoF_o1_of_bound hC_theta hw_norm_BigO hG_prob fun κ hκ ↦ by
      obtain ⟨η, hη, hb⟩ := hgood_bound κ hκ
      refine ⟨η, hη, ?_⟩
      filter_upwards [hb] with ω hω n hn hG
      have h1 := (hω n hn hG).1
      rwa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  have hres_o1 : IsLittleOP μ
      (fun (n : ℕ) ω ↦ W_mat.toEuclideanLin (B_n n ω) - K.starProjection (w_n n ω))
      atTop (fun _ ↦ 1) :=
    compositeGoF_o1_of_bound hC_res hw_norm_BigO hG_prob fun κ hκ ↦ by
      obtain ⟨η, hη, hb⟩ := hgood_bound κ hκ
      refine ⟨η, hη, ?_⟩
      filter_upwards [hb] with ω hω n hn hG
      have h2 := (hω n hn hG).2.1
      rwa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  have hK_proj_BigO : IsBigOP μ (fun (n : ℕ) ω ↦ K.starProjection (w_n n ω)) atTop (fun _ ↦ 1) :=
    isBigOP_clm_comp K.starProjection hw_BigO
  have hWB_BigO : IsBigOP μ (fun (n : ℕ) ω ↦ W_mat.toEuclideanLin (B_n n ω))
      atTop (fun _ ↦ 1) :=
    isBigOP_of_sub_isLittleOP hres_o1 hK_proj_BigO
  have hWB_sq_BigO : IsBigOP μ (fun (n : ℕ) ω ↦ ‖W_mat.toEuclideanLin (B_n n ω)‖ ^ 2)
      atTop (fun _ ↦ 1) :=
    compositeGoF_sq_isBigOP hWB_BigO
  have hsq_diff_o1 : IsLittleOP μ
      (fun (n : ℕ) ω ↦ ‖W_mat.toEuclideanLin (B_n n ω)‖ ^ 2 - ‖K.starProjection (w_n n ω)‖ ^ 2)
      atTop (fun _ ↦ 1) :=
    isLittleOP_norm_sq_sub hres_o1 hWB_BigO hK_proj_BigO
  have hpearson_o1 : IsLittleOP μ
      (fun (n : ℕ) ω ↦ pearsonGoFStat (n : ℝ) (fun j ↦ (∑ i ∈ Finset.range n, Y i ω) j)
          (fun j ↦ p (θ_hat n ω) j) - ‖W_mat.toEuclideanLin (B_n n ω)‖ ^ 2)
      atTop (fun _ ↦ 1) :=
    compositeGoF_o1_of_bound one_pos hWB_sq_BigO hG_prob fun κ hκ ↦ by
      obtain ⟨η, hη, hb⟩ := hgood_bound κ hκ
      refine ⟨η, hη, ?_⟩
      filter_upwards [hb] with ω hω n hn hG
      have h3 := (hω n hn hG).2.2
      rw [Real.norm_eq_abs, one_mul, Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg ‖W_mat.toEuclideanLin (B_n n ω)‖)]
      exact h3
  refine ⟨htheta_o1, ?_⟩
  have htot := hpearson_o1.add hsq_diff_o1
  refine isLittleOP_congr_fun (fun n ω ↦ ?_) htot
  have hnormK : ‖K.starProjection (w_n n ω)‖ = ‖K.orthogonalProjectionOnto (w_n n ω)‖ := by
    rw [← Submodule.norm_coe, ← Submodule.starProjection_apply]
  rw [← hnormK]
  ring

/-- **Asymptotic `χ²_{k - 1 - s}` Distribution of Composite Pearson's Goodness-of-Fit
Statistic** (Wasserman, Theorem 10.29): given a smooth parametric simplex model `p(θ)` of
dimension `s` with full-rank Jacobian `J_fn θ₀` and consistent MLE `θ_hat` solving the
multinomial score equations with probability approaching `1`, the composite Pearson statistic
`pearsonGoFStat n (∑ k < n, Y k) (p (θ_hat n))` converges in distribution to `χ²_{k - 1 - s}`. -/
theorem pearsonGoF_composite_tendstoInDistribution {Ω Ω' ι : Type*} {s : ℕ}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [Fintype ι]
    {μ : Measure Ω} {μ' : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (p₀ : StdSimplex NNReal ι) (hp₀ : ∀ j, 0 < p₀.weights j)
    (p : EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ ι)
    {θ₀ : EuclideanSpace ℝ (Fin s)}
    (hp₀_eq : ∀ j, p θ₀ j = (p₀.weights j : ℝ))
    (hp_sum : ∀ θ, ∑ j : ι, p θ j = 1)
    {J_fn : EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin s) →L[ℝ] EuclideanSpace ℝ ι}
    (hp_deriv : ∃ r₀ > 0, ∀ θ ∈ Metric.ball θ₀ r₀, HasFDerivAt p (J_fn θ) θ)
    (hJ_cont : ContinuousAt J_fn θ₀) (hJ_inj : Function.Injective (J_fn θ₀))
    {Y : ℕ → Ω → EuclideanSpace ℝ ι} (hindep : iIndepFun Y μ)
    (hY : ∀ i, HasLaw (Y i)
      ((TauCeti.Probability.multinomialMeasure 1 p₀).map
        TauCeti.Probability.multinomialToEuclidean) μ)
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin s)}
    (hp_meas : ∀ n, AEMeasurable (fun ω ↦ p (θ_hat n ω)) μ)
    (hcons : Ch06.IsWeaklyConsistent μ θ_hat θ₀)
    (hscore_eq : Tendsto (fun (n : ℕ) ↦ μ {ω | ∃ v : EuclideanSpace ℝ (Fin s),
      ∑ j : ι, (((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Y i ω) j / p (θ_hat n ω) j) *
        (J_fn (θ_hat n ω) v) j ≠ 0}) atTop (𝓝 0))
    {W : Ω' → ℝ}
    (hW : HasLaw W
      (TauCeti.Probability.chiSquaredMeasure ((Fintype.card ι - 1 - s : ℕ) : ℝ)) μ') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ pearsonGoFStat (n : ℝ) (fun j ↦ (∑ k ∈ Finset.range n, Y k ω) j)
        (fun j ↦ p (θ_hat n ω) j))
      atTop W (fun _ ↦ μ) μ' := by
  classical
  obtain ⟨r₀, hr₀, hderiv_ball⟩ := hp_deriv
  have hJ₀_sum : ∀ v, ∑ j : ι, (J_fn θ₀ v) j = 0 :=
    compositeGoF_deriv_sum_zero hp_sum (hderiv_ball θ₀ (Metric.mem_ball_self hr₀))
  let W_mat := Ch19.whiteningMatrix p₀
  let A : EuclideanSpace ℝ (Fin s) →L[ℝ] EuclideanSpace ℝ ι :=
    W_mat.toEuclideanLin.toContinuousLinearMap.comp (J_fn θ₀)
  let W_sub : Submodule ℝ (EuclideanSpace ℝ ι) :=
    LinearMap.range (A : EuclideanSpace ℝ (Fin s) →ₗ[ℝ] EuclideanSpace ℝ ι)
  let K : Submodule ℝ (EuclideanSpace ℝ ι) :=
    (Submodule.span ℝ {Ch19.sqrtProbVec p₀} ⊔ W_sub)ᗮ
  have hK_le : K ≤ (Submodule.span ℝ {Ch19.sqrtProbVec p₀})ᗮ := Submodule.orthogonal_le le_sup_left
  have hfin_K : Module.finrank ℝ K = Fintype.card ι - 1 - s :=
    compositeGoF_finrank_residual p₀ hp₀ (J_fn θ₀) hJ_inj hJ₀_sum
  have hW_K : HasLaw W (TauCeti.Probability.chiSquaredMeasure (Module.finrank ℝ K)) μ' := by
    rw [hfin_K]
    exact hW
  have hD_meas : ∀ n : ℕ, AEMeasurable (fun ω ↦ pearsonGoFStat (n : ℝ)
      (fun j ↦ (∑ k ∈ Finset.range n, Y k ω) j) (fun j ↦ p (θ_hat n ω) j)) μ := by
    intro n
    refine Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦ ?_
    have hcoord : Continuous (fun x : EuclideanSpace ℝ ι ↦ x j) := by fun_prop
    have hsum_j : AEMeasurable (fun ω ↦ (∑ k ∈ Finset.range n, Y k ω) j) μ :=
      hcoord.aemeasurable.comp_aemeasurable
        (Finset.aemeasurable_fun_sum (Finset.range n) fun k _ ↦ (hY k).aemeasurable)
    have hp_j : AEMeasurable (fun ω ↦ p (θ_hat n ω) j) μ :=
      hcoord.aemeasurable.comp_aemeasurable (hp_meas n)
    exact ((hsum_j.sub (hp_j.const_mul (n : ℝ))).pow_const 2).div (hp_j.const_mul (n : ℝ))
  have ⟨_, hquad_o1⟩ := compositeGoF_prob_limits p₀ hp₀ p hp₀_eq hp_sum
    ⟨r₀, hr₀, hderiv_ball⟩ hJ_cont hJ_inj hindep hY hcons hscore_eq
  exact Ch19.wilks_deviance_of_quad_approx p₀ hp₀ hindep hY K hK_le hW_K hD_meas
    (isLittleOP_one_iff_tendstoInMeasure.mp hquad_o1)

/-- **Asymptotic Size `α` of the Composite Pearson Goodness-of-Fit Test**
(Wasserman, Theorem 10.29): when `s + 1 < Fintype.card ι` and `α ∈ (0, 1)`, rejecting when
`pearsonGoFStat n (∑ k < n, Y k) (p (θ_hat n)) > χ²_{k - 1 - s, 1 - α}` has asymptotic
rejection probability `α`. -/
theorem pearsonGoF_composite_test_asymptotic_size {Ω ι : Type*} {s : ℕ}
    [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hrank : s + 1 < Fintype.card ι) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (p₀ : StdSimplex NNReal ι) (hp₀ : ∀ j, 0 < p₀.weights j)
    (p : EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ ι)
    {θ₀ : EuclideanSpace ℝ (Fin s)}
    (hp₀_eq : ∀ j, p θ₀ j = (p₀.weights j : ℝ))
    (hp_sum : ∀ θ, ∑ j : ι, p θ j = 1)
    {J_fn : EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin s) →L[ℝ] EuclideanSpace ℝ ι}
    (hp_deriv : ∃ r₀ > 0, ∀ θ ∈ Metric.ball θ₀ r₀, HasFDerivAt p (J_fn θ) θ)
    (hJ_cont : ContinuousAt J_fn θ₀) (hJ_inj : Function.Injective (J_fn θ₀))
    {Y : ℕ → Ω → EuclideanSpace ℝ ι} (hindep : iIndepFun Y μ)
    (hY : ∀ i, HasLaw (Y i)
      ((TauCeti.Probability.multinomialMeasure 1 p₀).map
        TauCeti.Probability.multinomialToEuclidean) μ)
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin s)}
    (hp_meas : ∀ n, AEMeasurable (fun ω ↦ p (θ_hat n ω)) μ)
    (hcons : Ch06.IsWeaklyConsistent μ θ_hat θ₀)
    (hscore_eq : Tendsto (fun (n : ℕ) ↦ μ {ω | ∃ v : EuclideanSpace ℝ (Fin s),
      ∑ j : ι, (((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Y i ω) j / p (θ_hat n ω) j) *
        (J_fn (θ_hat n ω) v) j ≠ 0}) atTop (𝓝 0)) :
    Tendsto (fun (n : ℕ) ↦ μ.real (pearsonGoFCompositeRejectionRegion s (n : ℝ)
      (fun ω j ↦ (∑ k ∈ Finset.range n, Y k ω) j) (fun ω j ↦ p (θ_hat n ω) j) α))
      atTop (𝓝 α) := by
  have hdf_nat : 0 < Fintype.card ι - 1 - s := by omega
  have hdf : (0 : ℝ) < ((Fintype.card ι - 1 - s : ℕ) : ℝ) := by exact_mod_cast hdf_nat
  have : IsProbabilityMeasure
      (TauCeti.Probability.chiSquaredMeasure ((Fintype.card ι - 1 - s : ℕ) : ℝ)) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hdf.le
  have hlaw : HasLaw (id : ℝ → ℝ)
      (TauCeti.Probability.chiSquaredMeasure ((Fintype.card ι - 1 - s : ℕ) : ℝ))
      (TauCeti.Probability.chiSquaredMeasure ((Fintype.card ι - 1 - s : ℕ) : ℝ)) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hdist := pearsonGoF_composite_tendstoInDistribution p₀ hp₀ p hp₀_eq hp_sum hp_deriv
    hJ_cont hJ_inj hindep hY hp_meas hcons hscore_eq hlaw
  exact tendsto_prob_gt_chiSquaredQuantile hdf hα hdist hlaw

end CompositePearsonGoodnessOfFit

end AllOfStatistics.Ch10
