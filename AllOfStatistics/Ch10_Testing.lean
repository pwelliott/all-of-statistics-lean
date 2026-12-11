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
import Mathlib.Probability.ProductMeasure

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

/-- **Subset-Null Bonferroni FWER Control** (Wasserman, Theorem 10.24):
given any subset of true null hypotheses `H₀ : Finset (Fin m)` and valid p-values `pᵢ` for
`i ∈ H₀`, rejecting any hypothesis with `pᵢ ≤ α / m` controls the family-wise error rate at
`|H₀| * α / m ≤ α`. -/
theorem bonferroni_fwer_control_subset {X : Type*} [MeasurableSpace X]
    {m : ℕ} (hm : 0 < m) {P : Measure X} [IsProbabilityMeasure P]
    (H₀ : Finset (Fin m)) {p : Fin m → X → ℝ}
    (hp : ∀ i ∈ H₀, IsValidPValue (fun _ : Unit ↦ P) Set.univ (p i))
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    P.real {x | ∃ i ∈ H₀, p i x ≤ α / (m : ℝ)} ≤ (H₀.card : ℝ) * α / (m : ℝ) ∧
      P.real {x | ∃ i ∈ H₀, p i x ≤ α / (m : ℝ)} ≤ α := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm_ge_one : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hαm : α / (m : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hα.1 hm_pos.le, (div_le_self hα.1 hm_ge_one).trans hα.2⟩
  have hset : {x | ∃ i ∈ H₀, p i x ≤ α / (m : ℝ)} =
      ⋃ i ∈ H₀, {x | p i x ≤ α / (m : ℝ)} := by
    ext x
    simp
  have hbd : P.real {x | ∃ i ∈ H₀, p i x ≤ α / (m : ℝ)} ≤ (H₀.card : ℝ) * α / (m : ℝ) := by
    rw [hset]
    calc P.real (⋃ i ∈ H₀, {x | p i x ≤ α / (m : ℝ)})
        ≤ ∑ i ∈ H₀, P.real {x | p i x ≤ α / (m : ℝ)} := measureReal_biUnion_finset_le H₀ _
      _ ≤ ∑ _i ∈ H₀, α / (m : ℝ) :=
          Finset.sum_le_sum fun i hi ↦ (hp i hi).2 () (Set.mem_univ ()) (α / (m : ℝ)) hαm
      _ = (H₀.card : ℝ) * α / (m : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_div_assoc']
  have hcard : (H₀.card : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast (Finset.card_le_univ H₀).trans_eq (Fintype.card_fin m)
  refine ⟨hbd, hbd.trans ?_⟩
  calc (H₀.card : ℝ) * α / (m : ℝ)
      ≤ (m : ℝ) * α / (m : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcard hα.1) hm_pos.le
    _ = α := mul_div_cancel_left₀ α hm_pos.ne'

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

/-- Summing `n` independent one-trial multinomial count vectors on an arbitrary `[Fintype ι]`
has law `multinomialMeasure n p`. -/
theorem hasLaw_sum_multinomialMeasure_one_fintype {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {μ : Measure Ω} (p : Convexity.StdSimplex NNReal ι) {Y : ℕ → Ω → ι → ℕ}
    (hindep : iIndepFun Y μ)
    (hY : ∀ i, HasLaw (Y i) (TauCeti.Probability.multinomialMeasure 1 p) μ) (n : ℕ) :
    HasLaw (fun ω ↦ ∑ i ∈ Finset.range n, Y i ω)
      (TauCeti.Probability.multinomialMeasure n p) μ := by
  have hind_fin : iIndepFun (fun i : Fin n ↦ Y i.val) μ := hindep.precomp Fin.val_injective
  have hsum := hind_fin.hasLaw_sum_convolutionPower fun i ↦ hY i.val
  rw [Fintype.card_fin, TauCeti.Probability.convolutionPower_multinomialMeasure_one] at hsum
  have hsum_eq : (∑ i : Fin n, fun ω ↦ Y i.val ω) = fun ω ↦ ∑ i ∈ Finset.range n, Y i ω := by
    ext ω j
    simpa using Fin.sum_univ_eq_sum_range (fun k ↦ Y k ω j) n
  rwa [← hsum_eq]

/-- **`HasLaw (multinomialMeasure n p)` Bridge for Simple Pearson's Goodness-of-Fit**
(Wasserman, Theorem 10.17): given indexed count vectors `N n : Ωn n → ι → ℕ` each having law
`multinomialMeasure n p` (with `∀ j, 0 < p j`), Pearson's `X²` statistic converges in
distribution to `χ²_{k - 1}`. -/
theorem pearsonGoF_tendstoInDistribution_of_hasLaw {ι : Type*} [Fintype ι]
    {Ωn : ℕ → Type*} [∀ n, MeasurableSpace (Ωn n)]
    {P : ∀ n, Measure (Ωn n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    (p : Convexity.StdSimplex NNReal ι) (hp : ∀ j, 0 < p.weights j)
    {N : ∀ n, Ωn n → ι → ℕ}
    (hN : ∀ n, HasLaw (N n) (TauCeti.Probability.multinomialMeasure n p) (P n))
    {W : Ω' → ℝ}
    (hW : HasLaw W (TauCeti.Probability.chiSquaredMeasure ((Fintype.card ι : ℝ) - 1)) μ') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ pearsonGoFStat (n : ℝ) (fun j ↦ ((N n ω j : ℕ) : ℝ))
        (fun j ↦ (p.weights j : ℝ))) Filter.atTop W P μ' := by
  have : IsProbabilityMeasure (TauCeti.Probability.multinomialMeasure 1 p) :=
    TauCeti.Probability.isProbabilityMeasure_multinomialMeasure 1 p
  let Q := Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.multinomialMeasure 1 p)
  have hQ_prob : IsProbabilityMeasure Q := inferInstance
  let Y : ℕ → (ℕ → ι → ℕ) → EuclideanSpace ℝ ι :=
    fun i ω ↦ TauCeti.Probability.multinomialToEuclidean (ω i)
  have hind : iIndepFun Y Q :=
    iIndepFun_infinitePi fun _ ↦ TauCeti.Probability.measurable_multinomialToEuclidean
  have h_eval :
      ∀ i, HasLaw (fun ω : ℕ → ι → ℕ ↦ ω i) (TauCeti.Probability.multinomialMeasure 1 p) Q :=
    fun i ↦ ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval _ i⟩
  have hY : ∀ i, HasLaw (Y i)
      (Measure.map TauCeti.Probability.multinomialToEuclidean
        (TauCeti.Probability.multinomialMeasure 1 p)) Q :=
    fun i ↦ (HasLaw.mk TauCeti.Probability.measurable_multinomialToEuclidean.aemeasurable
      rfl).comp (h_eval i)
  have hQ_dist := pearsonGoF_tendstoInDistribution p hp hind hY hW
  let S_Q : ℕ → (ℕ → ι → ℕ) → ι → ℕ := fun n ω ↦ ∑ k ∈ Finset.range n, ω k
  have hS_law : ∀ n, HasLaw (S_Q n) (TauCeti.Probability.multinomialMeasure n p) Q :=
    hasLaw_sum_multinomialMeasure_one_fintype p (iIndepFun_infinitePi fun _ ↦ measurable_id) h_eval
  let g : ℕ → (ι → ℕ) → ℝ := fun n c ↦
    pearsonGoFStat (n : ℝ) (fun j ↦ ((c j : ℕ) : ℝ)) (fun j ↦ (p.weights j : ℝ))
  have hg_m : ∀ n, Measurable (g n) := fun n s _ ↦ (Set.to_countable _).measurableSet
  have hS_eq : ∀ (n : ℕ) ω,
      pearsonGoFStat (n : ℝ) (fun j ↦ (∑ k ∈ Finset.range n, Y k ω).ofLp j)
        (fun j ↦ (p.weights j : ℝ)) = g n (S_Q n ω) := by
    intro n ω
    have hcounts : (fun j ↦ (∑ k ∈ Finset.range n, Y k ω).ofLp j) =
        fun j ↦ ((S_Q n ω j : ℕ) : ℝ) := by
      funext j
      simp [S_Q, Y, TauCeti.Probability.multinomialToEuclidean_apply]
    dsimp only [g]
    rw [hcounts]
  refine ⟨fun n ↦ (hg_m n).comp_aemeasurable (hN n).aemeasurable, hQ_dist.aemeasurable_limit, ?_⟩
  refine hQ_dist.tendsto.congr fun n ↦ ?_
  have hmS : AEMeasurable (S_Q n) Q :=
    (Finset.measurable_sum _ fun k _ ↦ measurable_pi_apply k).aemeasurable
  have hmap_eq : Measure.map (fun ω ↦ pearsonGoFStat (n : ℝ)
      (fun j ↦ (∑ k ∈ Finset.range n, Y k ω).ofLp j) (fun j ↦ (p.weights j : ℝ))) Q =
      Measure.map (fun ω ↦ pearsonGoFStat (n : ℝ) (fun j ↦ ((N n ω j : ℕ) : ℝ))
        (fun j ↦ (p.weights j : ℝ))) (P n) := by
    have hcong : Measure.map (fun ω ↦ pearsonGoFStat (n : ℝ)
        (fun j ↦ (∑ k ∈ Finset.range n, Y k ω).ofLp j) (fun j ↦ (p.weights j : ℝ))) Q =
        Measure.map (fun ω ↦ g n (S_Q n ω)) Q := by
      congr 1
      exact funext (hS_eq n)
    rw [hcong]
    change Measure.map (g n ∘ S_Q n) Q = Measure.map (g n ∘ N n) (P n)
    rw [← AEMeasurable.map_map_of_aemeasurable (hg_m n).aemeasurable hmS,
      ← AEMeasurable.map_map_of_aemeasurable (hg_m n).aemeasurable (hN n).aemeasurable,
      (hS_law n).map_eq, (hN n).map_eq]
  exact Subtype.ext hmap_eq

/-- **`HasLaw (multinomialMeasure n p)` Asymptotic Size for Simple Pearson's Goodness-of-Fit**
(Wasserman, Theorem 10.17): given indexed count vectors `N n` with `HasLaw (N n)
(multinomialMeasure n p) (P n)`, Pearson's goodness-of-fit test has asymptotic size `α`. -/
theorem pearsonGoFTest_asymptotic_size_of_hasLaw {ι : Type*} [Fintype ι]
    {Ωn : ℕ → Type*} [∀ n, MeasurableSpace (Ωn n)]
    {P : ∀ n, Measure (Ωn n)} [∀ n, IsProbabilityMeasure (P n)]
    (hcard : 2 ≤ Fintype.card ι) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (p : Convexity.StdSimplex NNReal ι) (hp : ∀ j, 0 < p.weights j)
    {N : ∀ n, Ωn n → ι → ℕ}
    (hN : ∀ n, HasLaw (N n) (TauCeti.Probability.multinomialMeasure n p) (P n)) :
    Tendsto (fun (n : ℕ) ↦ (P n).real (pearsonGoFRejectionRegion (n : ℝ)
      (fun ω j ↦ ((N n ω j : ℕ) : ℝ)) (fun j ↦ (p.weights j : ℝ)) α))
      Filter.atTop (𝓝 α) := by
  have : IsProbabilityMeasure (TauCeti.Probability.multinomialMeasure 1 p) :=
    TauCeti.Probability.isProbabilityMeasure_multinomialMeasure 1 p
  let Q := Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.multinomialMeasure 1 p)
  have hQ_prob : IsProbabilityMeasure Q := inferInstance
  let Y : ℕ → (ℕ → ι → ℕ) → EuclideanSpace ℝ ι :=
    fun i ω ↦ TauCeti.Probability.multinomialToEuclidean (ω i)
  have hind : iIndepFun Y Q :=
    iIndepFun_infinitePi fun _ ↦ TauCeti.Probability.measurable_multinomialToEuclidean
  have h_eval :
      ∀ i, HasLaw (fun ω : ℕ → ι → ℕ ↦ ω i) (TauCeti.Probability.multinomialMeasure 1 p) Q :=
    fun i ↦ ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval _ i⟩
  have hY : ∀ i, HasLaw (Y i)
      (Measure.map TauCeti.Probability.multinomialToEuclidean
        (TauCeti.Probability.multinomialMeasure 1 p)) Q :=
    fun i ↦ (HasLaw.mk TauCeti.Probability.measurable_multinomialToEuclidean.aemeasurable
      rfl).comp (h_eval i)
  have hQ_lim := pearsonGoFTest_asymptotic_size hcard hα p hp hind hY
  let S_Q : ℕ → (ℕ → ι → ℕ) → ι → ℕ := fun n ω ↦ ∑ k ∈ Finset.range n, ω k
  have hS_law : ∀ n, HasLaw (S_Q n) (TauCeti.Probability.multinomialMeasure n p) Q :=
    hasLaw_sum_multinomialMeasure_one_fintype p (iIndepFun_infinitePi fun _ ↦ measurable_id) h_eval
  refine hQ_lim.congr fun n ↦ ?_
  let R : Set (ι → ℕ) := {c |
    chiSquaredQuantile ((Fintype.card ι : ℝ) - 1) (1 - α) <
      pearsonGoFStat (n : ℝ) (fun j ↦ ((c j : ℕ) : ℝ)) (fun j ↦ (p.weights j : ℝ))}
  have hR_m : MeasurableSet R := (Set.to_countable R).measurableSet
  have hmS : AEMeasurable (S_Q n) Q :=
    (Finset.measurable_sum _ fun k _ ↦ measurable_pi_apply k).aemeasurable
  have hleft : pearsonGoFRejectionRegion (n : ℝ)
      (fun ω j ↦ (∑ k ∈ Finset.range n, Y k ω).ofLp j) (fun j ↦ (p.weights j : ℝ)) α =
      S_Q n ⁻¹' R := by
    ext ω
    simp [pearsonGoFRejectionRegion, R, S_Q, Y, TauCeti.Probability.multinomialToEuclidean_apply]
  have hright : pearsonGoFRejectionRegion (n : ℝ)
      (fun ω j ↦ ((N n ω j : ℕ) : ℝ)) (fun j ↦ (p.weights j : ℝ)) α = N n ⁻¹' R := rfl
  rw [hleft, hright, measureReal_def, measureReal_def,
    ← Measure.map_apply_of_aemeasurable hmS hR_m,
    ← Measure.map_apply_of_aemeasurable (hN n).aemeasurable hR_m,
    (hS_law n).map_eq, (hN n).map_eq]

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

/-- **Constrained Score Vector First-Order Condition** (Wasserman, Theorem 10.22 ingredient):
if `θ_hat₀ x ∈ θ₀ + V₀` maximizes the strictly positive differentiable likelihood
`likelihoodProd f · x` over the affine subspace `θ₀ + V₀`, then the orthogonal projection of the
score vector onto `V₀` vanishes: `V₀.starProjection (∑ i, Ch09.vecScore f (θ_hat₀ x) (x i)) = 0`.
-/
theorem vecScore_starProjection_eq_zero_of_isConstrainedMLE {p : ℕ} {α κ : Type*} [Fintype κ]
    {f : EuclideanSpace ℝ (Fin p) → α → ℝ} {θ₀ : EuclideanSpace ℝ (Fin p)}
    (V₀ : Submodule ℝ (EuclideanSpace ℝ (Fin p)))
    {θ_hat₀ : (κ → α) → EuclideanSpace ℝ (Fin p)}
    (hsub₀ : ∀ x, θ_hat₀ x - θ₀ ∈ V₀)
    (hmax : ∀ x u, u - θ₀ ∈ V₀ →
      Ch09.likelihoodProd f u x ≤ Ch09.likelihoodProd f (θ_hat₀ x) x)
    (hpos : ∀ θ a, 0 < f θ a)
    (hdiff : ∀ x i, DifferentiableAt ℝ (fun u ↦ f u (x i)) (θ_hat₀ x)) (x : κ → α) :
    V₀.starProjection (∑ i : κ, Ch09.vecScore f (θ_hat₀ x) (x i)) = 0 := by
  let s : EuclideanSpace ℝ (Fin p) := ∑ i : κ, Ch09.vecScore f (θ_hat₀ x) (x i)
  rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal]
  intro v hv
  let φ : ℝ → ℝ := fun t ↦ Ch09.logLikelihoodSum f (θ_hat₀ x + t • v) x
  have hmax_φ : IsLocalMax φ 0 := by
    refine Eventually.of_forall fun t ↦ ?_
    change Ch09.logLikelihoodSum f (θ_hat₀ x + t • v) x ≤
      Ch09.logLikelihoodSum f (θ_hat₀ x + (0 : ℝ) • v) x
    rw [zero_smul, add_zero]
    have hmem : (θ_hat₀ x + t • v) - θ₀ ∈ V₀ := by
      have heq : (θ_hat₀ x + t • v) - θ₀ = (θ_hat₀ x - θ₀) + t • v := by abel
      rw [heq]
      exact V₀.add_mem (hsub₀ x) (V₀.smul_mem t hv)
    rw [← Ch09.log_likelihoodProd_eq_logLikelihoodSum (fun i ↦ (hpos _ (x i)).ne'),
      ← Ch09.log_likelihoodProd_eq_logLikelihoodSum (fun i ↦ (hpos _ (x i)).ne')]
    exact Real.log_le_log (Finset.prod_pos fun i _ ↦ hpos _ (x i)) (hmax x _ hmem)
  have hγ : HasDerivAt (fun t : ℝ ↦ θ_hat₀ x + t • v) v 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (θ_hat₀ x)
  have hv_exp : v = ∑ k : Fin p, v k • EuclideanSpace.single k (1 : ℝ) := by
    ext m
    simp [EuclideanSpace.single, Pi.single_apply]
  have hterm : ∀ i ∈ Finset.univ,
      HasDerivAt (fun t : ℝ ↦ Real.log (f (θ_hat₀ x + t • v) (x i)))
        (∑ k : Fin p, (Ch09.vecScore f (θ_hat₀ x) (x i)) k * v k) 0 := by
    intro i _
    have hf : HasFDerivAt (fun u ↦ Real.log (f u (x i)))
        (fderiv ℝ (fun u ↦ Real.log (f u (x i))) (θ_hat₀ x)) (θ_hat₀ x + (0 : ℝ) • v) := by
      simpa only [zero_smul, add_zero] using
        ((hdiff x i).log (hpos (θ_hat₀ x) (x i)).ne').hasFDerivAt
    have hc := hf.comp_hasDerivAt 0 hγ
    have hlin : fderiv ℝ (fun u ↦ Real.log (f u (x i))) (θ_hat₀ x) v =
        ∑ k : Fin p, (Ch09.vecScore f (θ_hat₀ x) (x i)) k * v k := by
      conv_lhs => arg 2; rw [hv_exp]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, smul_eq_mul, mul_comm]
      rfl
    rwa [← hlin]
  have hφ_deriv : HasDerivAt φ ⟪s, v⟫ 0 := by
    have hsum := HasDerivAt.fun_sum hterm
    have hinner : ⟪s, v⟫ = ∑ i : κ, ∑ k : Fin p, (Ch09.vecScore f (θ_hat₀ x) (x i)) k * v k := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
      simp only [s, WithLp.ofLp_sum, Finset.sum_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    rw [hinner]
    exact hsum
  have hzero_deriv : ⟪s, v⟫ = 0 := hφ_deriv.deriv.symm.trans hmax_φ.deriv_eq_zero
  rwa [real_inner_comm]

private lemma euclideanSpace_norm_le_sum_abs {r : ℕ} (v : EuclideanSpace ℝ (Fin r)) :
    ‖v‖ ≤ ∑ k : Fin r, |v k| := by
  have hv : v = ∑ k : Fin r, v k • EuclideanSpace.single k (1 : ℝ) := by
    ext m
    simp [EuclideanSpace.single, Pi.single_apply]
  calc ‖v‖ = ‖∑ k : Fin r, v k • EuclideanSpace.single k (1 : ℝ)‖ := congrArg norm hv
    _ ≤ ∑ k : Fin r, ‖v k • EuclideanSpace.single k (1 : ℝ)‖ := norm_sum_le _ _
    _ = ∑ k : Fin r, |v k| := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one]

private lemma isLittleOP_of_norm_le_on_ball {Ω E Θ : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] [PseudoMetricSpace Θ]
    {μ : Measure Ω} {θ : ℕ → Ω → Θ} {θ₀ : Θ} {r_ball : ℝ} (hr : 0 < r_ball)
    (hcons : Ch06.IsWeaklyConsistent μ θ θ₀)
    {X : ℕ → Ω → E} {Y : ℕ → Ω → ℝ}
    (hle : ∀ᶠ n in atTop, ∀ ω, dist (θ n ω) θ₀ < r_ball → ‖X n ω‖ ≤ Y n ω)
    (hY : IsLittleOP μ Y atTop (fun _ ↦ 1)) :
    IsLittleOP μ X atTop (fun _ ↦ 1) := by
  intro δ hδ
  rw [ENNReal.tendsto_nhds_zero]
  intro γ hγ
  by_cases hγ_top : γ = ⊤
  · exact Eventually.of_forall fun _ ↦ hγ_top ▸ le_top
  have hγ_pos : 0 < γ.toReal := ENNReal.toReal_pos hγ.ne' hγ_top
  have hF_cons := ((tendstoInMeasure_iff_dist.mp hcons) r_ball hr).eventually
    (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hγ_pos)))
  have hF_Y := (hY δ hδ).eventually
    (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hγ_pos)))
  filter_upwards [hle, hF_cons, hF_Y] with n hle_n hcons_n hY_n
  have hsub : {ω | δ * |(1 : ℝ)| < ‖X n ω‖} ⊆
      {ω | r_ball ≤ dist (θ n ω) θ₀} ∪ {ω | δ * |(1 : ℝ)| < ‖Y n ω‖} := by
    intro ω hω
    simp only [Set.mem_union, Set.mem_ofPred_eq, abs_one, mul_one] at hω ⊢
    by_contra! hnot
    have h1 := hle_n ω hnot.1
    have h2 : Y n ω ≤ ‖Y n ω‖ := Real.le_norm_self _
    linarith
  calc μ {ω | δ * |(1 : ℝ)| < ‖X n ω‖}
      ≤ μ ({ω | r_ball ≤ dist (θ n ω) θ₀} ∪ {ω | δ * |(1 : ℝ)| < ‖Y n ω‖}) :=
        measure_mono hsub
    _ ≤ μ {ω | r_ball ≤ dist (θ n ω) θ₀} + μ {ω | δ * |(1 : ℝ)| < ‖Y n ω‖} :=
        measure_union_le _ _
    _ ≤ ENNReal.ofReal (γ.toReal / 2) + ENNReal.ofReal (γ.toReal / 2) :=
        add_le_add hcons_n.le hY_n.le
    _ = γ := by
        rw [← ENNReal.ofReal_add (half_pos hγ_pos).le (half_pos hγ_pos).le, add_halves,
          ENNReal.ofReal_toReal hγ_top]

private lemma wlln_average_tendstoInMeasure {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {P₀ : Measure α}
    {X : ℕ → Ω → α} (hindep : iIndepFun X μ) (hX : ∀ i, HasLaw (X i) P₀ μ)
    {ψ : α → ℝ} (hψ_int : Integrable ψ P₀) :
    TendstoInMeasure μ (fun (n : ℕ) ω ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ψ (X i ω))
      atTop (fun _ ↦ ∫ a, ψ a ∂P₀) := by
  have hXψ_int : Integrable (fun ω ↦ ψ (X 0 ω)) μ := (hX 0).integrable_comp hψ_int
  have hmean : μ[fun ω ↦ ψ (X 0 ω)] = ∫ a, ψ a ∂P₀ := by
    have hm : AEStronglyMeasurable ψ (μ.map (X 0)) := by
      rw [(hX 0).map_eq]
      exact hψ_int.aestronglyMeasurable
    rw [← integral_map (hX 0).aemeasurable hm, (hX 0).map_eq]
  let ψm : α → ℝ := hψ_int.aemeasurable.mk ψ
  have hψm_meas : Measurable ψm := hψ_int.aemeasurable.measurable_mk
  have hψ_ae : ψ =ᵐ[P₀] ψm := hψ_int.aemeasurable.ae_eq_mk
  have hqmp : ∀ i, QuasiMeasurePreserving (X i) μ P₀ := fun i ↦
    ⟨(hX i).aemeasurable, (hX i).map_eq ▸ Measure.AbsolutelyContinuous.rfl⟩
  have hXψ_ae : ∀ i, (fun ω ↦ ψ (X i ω)) =ᵐ[μ] fun ω ↦ ψm (X i ω) := fun i ↦
    (hqmp i).ae hψ_ae
  have hXψ_indep : Pairwise fun i₁ i₂ ↦
      IndepFun (fun ω ↦ ψ (X i₁ ω)) (fun ω ↦ ψ (X i₂ ω)) μ := fun i₁ i₂ hij ↦
    ((hindep.indepFun hij).comp hψm_meas hψm_meas).congr (hXψ_ae i₁).symm (hXψ_ae i₂).symm
  have hψm_map : ∀ i, AEMeasurable ψm (μ.map (X i)) := fun i ↦ by
    rw [(hX i).map_eq]
    exact hψm_meas.aemeasurable
  have hXψ_ident : ∀ i, IdentDistrib (fun ω ↦ ψ (X i ω)) (fun ω ↦ ψ (X 0 ω)) μ μ := fun i ↦ by
    have hae_i : AEMeasurable (fun ω ↦ ψ (X i ω)) μ :=
      (hψm_meas.comp_aemeasurable (hX i).aemeasurable).congr (hXψ_ae i).symm
    have hae_0 : AEMeasurable (fun ω ↦ ψ (X 0 ω)) μ :=
      (hψm_meas.comp_aemeasurable (hX 0).aemeasurable).congr (hXψ_ae 0).symm
    refine ⟨hae_i, hae_0, ?_⟩
    rw [Measure.map_congr (hXψ_ae i), Measure.map_congr (hXψ_ae 0)]
    change Measure.map (ψm ∘ X i) μ = Measure.map (ψm ∘ X 0) μ
    rw [← AEMeasurable.map_map_of_aemeasurable (hψm_map i) (hX i).aemeasurable,
      ← AEMeasurable.map_map_of_aemeasurable (hψm_map 0) (hX 0).aemeasurable,
      (hX i).map_eq, (hX 0).map_eq]
  have hwlln := Ch05.weak_law_of_large_numbers hXψ_int hXψ_indep hXψ_ident
  rw [tendstoInMeasure_iff_dist] at hwlln ⊢
  intro ε hε
  refine (hwlln ε hε).congr fun n ↦ ?_
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, Real.dist_eq, div_eq_mul_inv, mul_comm _ (n : ℝ)⁻¹]
  rw [hmean]

private lemma pointwise_score_and_ll_taylor_of_hessian_lipschitz {α : Type*} {r : ℕ}
    {f : EuclideanSpace ℝ (Fin r) → α → ℝ} {θ₀ : EuclideanSpace ℝ (Fin r)}
    {r_ball : ℝ}
    (hdiff_log : ∀ u ∈ Metric.ball θ₀ r_ball, ∀ a, DifferentiableAt ℝ (fun w ↦ Real.log (f w a)) u)
    (hdiff_score : ∀ u ∈ Metric.ball θ₀ r_ball, ∀ a (k : Fin r),
      DifferentiableAt ℝ (fun w ↦ (Ch09.vecScore f w a) k) u)
    {M : α → ℝ}
    (hM_lip : ∀ u ∈ Metric.ball θ₀ r_ball, ∀ a (k j : Fin r),
      |Ch09.vecHessianEntry f u a k j - Ch09.vecHessianEntry f θ₀ a k j| ≤ M a * dist u θ₀)
    {n : ℕ} (hn : 1 ≤ n) (x : ℕ → α) (θ_hat : EuclideanSpace ℝ (Fin r))
    (hd_ball : dist θ_hat θ₀ < r_ball) :
    let d : EuclideanSpace ℝ (Fin r) := θ_hat - θ₀
    let δ : EuclideanSpace ℝ (Fin r) := √(n : ℝ) • d
    let S_n : EuclideanSpace ℝ (Fin r) :=
      √(n : ℝ) • ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ch09.vecScore f θ₀ (x i))
    let H_emp : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun k j ↦
      -(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Ch09.vecHessianEntry f θ₀ (x i) k j
    let absM : ℝ := (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, |M (x i)|
    ‖H_emp.toEuclideanLin δ +
        √(n : ℝ) • ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ch09.vecScore f θ_hat (x i)) - S_n‖ ≤
      (r : ℝ) ^ 2 * absM * ‖d‖ * ‖δ‖ ∧
    |2 * (Ch09.logLikelihoodSum f θ_hat (fun i : Fin n ↦ x i.val) -
        Ch09.logLikelihoodSum f θ₀ (fun i : Fin n ↦ x i.val)) -
      (2 * ⟪S_n, δ⟫ - ⟪H_emp.toEuclideanLin δ, δ⟫)| ≤
      (r : ℝ) ^ 2 * absM * ‖d‖ * ‖δ‖ ^ 2 := by
  intro d δ S_n H_emp absM
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsqn : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
  have hpt_ball : ∀ t ∈ Set.Icc (0 : ℝ) 1, θ₀ + t • d ∈ Metric.ball θ₀ r_ball := fun t ht ↦ by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
    calc t * ‖d‖ ≤ 1 * ‖d‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg d)
      _ = ‖d‖ := one_mul _
      _ < r_ball := by simpa only [d, ← dist_eq_norm] using hd_ball
  have hγ : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ θ₀ + s • d) d t := fun t ↦ by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const d).const_add θ₀
  have hd_exp : d = ∑ l : Fin r, d l • EuclideanSpace.single l (1 : ℝ) := by
    ext m
    simp [EuclideanSpace.single, Pi.single_apply]
  have h_sc_deriv : ∀ a (k : Fin r) t, t ∈ Set.Icc (0 : ℝ) 1 →
      HasDerivAt (fun s : ℝ ↦ (Ch09.vecScore f (θ₀ + s • d) a) k)
        (∑ l : Fin r, Ch09.vecHessianEntry f (θ₀ + t • d) a k l * d l) t := fun a k t ht ↦ by
    have hfd := (hdiff_score (θ₀ + t • d) (hpt_ball t ht) a k).hasFDerivAt
    have hc := hfd.comp_hasDerivAt t (hγ t)
    have hlin : fderiv ℝ (fun w ↦ (Ch09.vecScore f w a) k) (θ₀ + t • d) d =
        ∑ l : Fin r, Ch09.vecHessianEntry f (θ₀ + t • d) a k l * d l := by
      conv_lhs => arg 2; rw [hd_exp]
      rw [map_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [map_smul, smul_eq_mul, mul_comm]
      rfl
    rwa [← hlin]
  have hscore_bd :
      ‖H_emp.toEuclideanLin δ +
          √(n : ℝ) • ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ch09.vecScore f θ_hat (x i)) - S_n‖ ≤
        (r : ℝ) ^ 2 * absM * ‖d‖ * ‖δ‖ := by
    let u₀ : EuclideanSpace ℝ (Fin r) := (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ch09.vecScore f θ₀ (x i)
    let u₁ : EuclideanSpace ℝ (Fin r) :=
      (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ch09.vecScore f θ_hat (x i)
    have hcoord : ∀ k : Fin r, |H_emp.toEuclideanLin d k + u₁ k - u₀ k| ≤
        (r : ℝ) * absM * ‖d‖ ^ 2 := fun k ↦ by
      let Φ : ℝ → ℝ := fun t ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        (Ch09.vecScore f (θ₀ + t • d) (x i)) k
      have hΦ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt Φ ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
          ∑ l : Fin r, Ch09.vecHessianEntry f (θ₀ + t • d) (x i) k l * d l) t :=
        fun t ht ↦ (HasDerivAt.fun_sum fun i _ ↦ h_sc_deriv (x i) k t ht).const_mul (n : ℝ)⁻¹
      have hΦ_cont : ContinuousOn Φ (Set.Icc 0 1) := fun t ht ↦
        (hΦ_deriv t ht).continuousAt.continuousWithinAt
      obtain ⟨t, ht_mem, ht_eq⟩ := exists_hasDerivAt_eq_slope Φ _ zero_lt_one hΦ_cont
        fun t ht ↦ hΦ_deriv t (Set.Ioo_subset_Icc_self ht)
      have hΦ1 : Φ 1 = u₁ k := by
        simp only [Φ, one_smul, u₁, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum,
          Finset.sum_apply, show θ₀ + d = θ_hat by dsimp only [d]; abel]
      have hΦ0 : Φ 0 = u₀ k := by
        simp only [Φ, zero_smul, add_zero, u₀, PiLp.smul_apply, smul_eq_mul,
          WithLp.ofLp_sum, Finset.sum_apply]
      have hu_diff : u₁ k - u₀ k = ∑ l : Fin r, ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
          Ch09.vecHessianEntry f (θ₀ + t • d) (x i) k l) * d l := by
        rw [← hΦ1, ← hΦ0]
        rw [sub_zero, div_one, Finset.sum_comm, Finset.mul_sum] at ht_eq
        rw [← ht_eq]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [← Finset.sum_mul, mul_assoc]
      have hH_coord : H_emp.toEuclideanLin d k = ∑ l : Fin r,
          (-(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Ch09.vecHessianEntry f θ₀ (x i) k l) * d l := by
        rfl
      have hsum_eq : H_emp.toEuclideanLin d k + (u₁ k - u₀ k) = ∑ l : Fin r,
          ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
            (Ch09.vecHessianEntry f (θ₀ + t • d) (x i) k l -
              Ch09.vecHessianEntry f θ₀ (x i) k l)) * d l := by
        rw [hH_coord, hu_diff, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Finset.sum_sub_distrib]
        ring
      have h_t_dist : dist (θ₀ + t • d) θ₀ ≤ ‖d‖ := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_mem.1.le]
        calc t * ‖d‖ ≤ 1 * ‖d‖ := mul_le_mul_of_nonneg_right ht_mem.2.le (norm_nonneg d)
          _ = ‖d‖ := one_mul _
      rw [show H_emp.toEuclideanLin d k + u₁ k - u₀ k = H_emp.toEuclideanLin d k + (u₁ k - u₀ k)
        by ring, hsum_eq]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ l : Fin r, |((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
            (Ch09.vecHessianEntry f (θ₀ + t • d) (x i) k l -
              Ch09.vecHessianEntry f θ₀ (x i) k l)) * d l|
          ≤ ∑ l : Fin r, (absM * ‖d‖) * ‖d‖ := by
            refine Finset.sum_le_sum fun l _ ↦ ?_
            rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
            refine mul_le_mul ?_ (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le d l)
              (abs_nonneg _) (mul_nonneg (mul_nonneg (inv_nonneg.mpr hn_pos.le)
                (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)) (norm_nonneg d))
            calc (n : ℝ)⁻¹ * |∑ i ∈ Finset.range n,
                  (Ch09.vecHessianEntry f (θ₀ + t • d) (x i) k l -
                    Ch09.vecHessianEntry f θ₀ (x i) k l)|
                ≤ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, |M (x i)| * ‖d‖ := by
                  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hn_pos.le)
                  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
                  have hbd := hM_lip (θ₀ + t • d) (hpt_ball t (Set.Ioo_subset_Icc_self ht_mem))
                    (x i) k l
                  exact hbd.trans (mul_le_mul (le_abs_self _) h_t_dist dist_nonneg (abs_nonneg _))
              _ = absM * ‖d‖ := by rw [← Finset.sum_mul, mul_assoc]
        _ = (r : ℝ) * absM * ‖d‖ ^ 2 := by
            simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
            ring
    have hnorm_d : ‖H_emp.toEuclideanLin d + u₁ - u₀‖ ≤ (r : ℝ) ^ 2 * absM * ‖d‖ ^ 2 := by
      calc ‖H_emp.toEuclideanLin d + u₁ - u₀‖
          ≤ ∑ k : Fin r, |(H_emp.toEuclideanLin d + u₁ - u₀) k| :=
            euclideanSpace_norm_le_sum_abs _
        _ ≤ ∑ _k : Fin r, (r : ℝ) * absM * ‖d‖ ^ 2 := Finset.sum_le_sum fun k _ ↦ hcoord k
        _ = (r : ℝ) ^ 2 * absM * ‖d‖ ^ 2 := by
            simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
            ring
    have hsm : H_emp.toEuclideanLin δ +
          √(n : ℝ) • ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ch09.vecScore f θ_hat (x i)) - S_n =
        √(n : ℝ) • (H_emp.toEuclideanLin d + u₁ - u₀) := by
      dsimp only [δ, S_n, u₀, u₁]
      rw [map_smul, smul_sub, smul_add]
    rw [hsm, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg n)]
    calc √(n : ℝ) * ‖H_emp.toEuclideanLin d + u₁ - u₀‖
        ≤ √(n : ℝ) * ((r : ℝ) ^ 2 * absM * ‖d‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hnorm_d (Real.sqrt_nonneg n)
      _ = (r : ℝ) ^ 2 * absM * ‖d‖ * (√(n : ℝ) * ‖d‖) := by ring
      _ = (r : ℝ) ^ 2 * absM * ‖d‖ * ‖δ‖ := by
          rw [show ‖δ‖ = √(n : ℝ) * ‖d‖ by rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg n)]]
  refine ⟨hscore_bd, ?_⟩
  by_cases hd0 : d = 0
  · have hθ_eq : θ_hat = θ₀ := sub_eq_zero.mp hd0
    simp only [δ, hd0, hθ_eq, smul_zero, sub_self, mul_zero, map_zero, inner_zero_right,
      abs_zero]
    positivity
  · let Ψ : ℝ → ℝ := fun t ↦ ∑ i ∈ Finset.range n, Real.log (f (θ₀ + t • d) (x i))
    let Ψ' : ℝ → ℝ := fun t ↦ ∑ i ∈ Finset.range n, ∑ k : Fin r,
      (Ch09.vecScore f (θ₀ + t • d) (x i)) k * d k
    let Ψ'' : ℝ → ℝ := fun t ↦ ∑ i ∈ Finset.range n, ∑ k : Fin r, ∑ l : Fin r,
      Ch09.vecHessianEntry f (θ₀ + t • d) (x i) k l * d l * d k
    have hΨ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt Ψ (Ψ' t) t := fun t ht ↦ by
      refine HasDerivAt.fun_sum fun i _ ↦ ?_
      have hfd := (hdiff_log (θ₀ + t • d) (hpt_ball t ht) (x i)).hasFDerivAt
      have hc := hfd.comp_hasDerivAt t (hγ t)
      have hlin : fderiv ℝ (fun w ↦ Real.log (f w (x i))) (θ₀ + t • d) d =
          ∑ k : Fin r, (Ch09.vecScore f (θ₀ + t • d) (x i)) k * d k := by
        conv_lhs => arg 2; rw [hd_exp]
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [map_smul, smul_eq_mul, mul_comm]
        rfl
      rwa [← hlin]
    have hΨ'_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt Ψ' (Ψ'' t) t := fun t ht ↦ by
      refine HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun k _ ↦ ?_
      have hhd := (h_sc_deriv (x i) k t ht).mul_const (d k)
      simpa only [Finset.sum_mul] using hhd
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := taylor_second_order_lagrange zero_ne_one
      (fun t ht ↦ hΨ_deriv t (Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1) ▸ ht))
      (fun t ht ↦ hΨ'_deriv t (Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1) ▸ ht))
    have hξ_Ioo : ξ ∈ Set.Ioo (0 : ℝ) 1 := by
      rwa [Set.uIoo_of_lt (by norm_num : (0 : ℝ) < 1)] at hξ_mem
    have hΨ_ll : ∀ u : EuclideanSpace ℝ (Fin r),
        Ch09.logLikelihoodSum f u (fun i : Fin n ↦ x i.val) =
          ∑ i ∈ Finset.range n, Real.log (f u (x i)) := fun u ↦ by
      simp only [Ch09.logLikelihoodSum]
      exact Fin.sum_univ_eq_sum_range (fun i ↦ Real.log (f u (x i))) n
    have hΨ1 : Ψ 1 = Ch09.logLikelihoodSum f θ_hat (fun i : Fin n ↦ x i.val) := by
      simp only [Ψ, one_smul, d, add_sub_cancel, hΨ_ll θ_hat]
    have hΨ0 : Ψ 0 = Ch09.logLikelihoodSum f θ₀ (fun i : Fin n ↦ x i.val) := by
      simp only [Ψ, zero_smul, add_zero, hΨ_ll θ₀]
    have hΨ'0 : Ψ' 0 = ⟪S_n, δ⟫ := by
      simp only [Ψ', zero_smul, add_zero]
      have hdot : ⟪∑ i ∈ Finset.range n, Ch09.vecScore f θ₀ (x i), d⟫ =
          ∑ i ∈ Finset.range n, ∑ k : Fin r, (Ch09.vecScore f θ₀ (x i)) k * d k := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
        simp only [WithLp.ofLp_sum, Finset.sum_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
      have hsc : √(n : ℝ) * (√(n : ℝ) * (n : ℝ)⁻¹) = 1 := by
        calc √(n : ℝ) * (√(n : ℝ) * (n : ℝ)⁻¹) = (√(n : ℝ) * √(n : ℝ)) * (n : ℝ)⁻¹ := by ring
          _ = (n : ℝ) * (n : ℝ)⁻¹ := by rw [hsqn]
          _ = 1 := mul_inv_cancel₀ hn_pos.ne'
      simp only [S_n, δ, real_inner_smul_left, real_inner_smul_right, hdot]
      calc ∑ i ∈ Finset.range n, ∑ k : Fin r, (Ch09.vecScore f θ₀ (x i)) k * d k
          = 1 * ∑ i ∈ Finset.range n, ∑ k : Fin r, (Ch09.vecScore f θ₀ (x i)) k * d k := by ring
        _ = √(n : ℝ) * (√(n : ℝ) * (n : ℝ)⁻¹) *
              ∑ i ∈ Finset.range n, ∑ k : Fin r, (Ch09.vecScore f θ₀ (x i)) k * d k := by rw [hsc]
        _ = √(n : ℝ) * (√(n : ℝ) * ((n : ℝ)⁻¹ *
              ∑ i ∈ Finset.range n, ∑ k : Fin r, (Ch09.vecScore f θ₀ (x i)) k * d k)) := by ring
    have hH_δ : ⟪H_emp.toEuclideanLin δ, δ⟫ = -Ψ'' 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
      have hterm_k : ∀ k : Fin r, δ k * H_emp.toEuclideanLin δ k =
          -∑ l : Fin r, ∑ i ∈ Finset.range n,
            Ch09.vecHessianEntry f θ₀ (x i) k l * d l * d k := fun k ↦ by
        change (√(n : ℝ) * d k) * (∑ l : Fin r, H_emp k l * (√(n : ℝ) * d l)) = _
        rw [Finset.mul_sum]
        have h_add : ∑ l : Fin r, (√(n : ℝ) * d k) * (H_emp k l * (√(n : ℝ) * d l)) =
            ∑ l : Fin r, -∑ i ∈ Finset.range n,
              Ch09.vecHessianEntry f θ₀ (x i) k l * d l * d k := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          dsimp only [H_emp]
          rw [Matrix.of_apply]
          have hmul : (√(n : ℝ) * d k) *
              ((-(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Ch09.vecHessianEntry f θ₀ (x i) k l) *
                (√(n : ℝ) * d l)) =
              -((n : ℝ)⁻¹ * (√(n : ℝ) * √(n : ℝ))) *
                ((∑ i ∈ Finset.range n, Ch09.vecHessianEntry f θ₀ (x i) k l) * d l * d k) := by
            ring
          rw [hmul, hsqn, inv_mul_cancel₀ hn_pos.ne', neg_one_mul, ← Finset.sum_mul,
            ← Finset.sum_mul]
        rw [h_add, Finset.sum_neg_distrib]
      have hsum_neg : ∑ k : Fin r, δ k * H_emp.toEuclideanLin δ k =
          -∑ i ∈ Finset.range n, ∑ k : Fin r, ∑ l : Fin r,
            Ch09.vecHessianEntry f θ₀ (x i) k l * d l * d k := by
        calc ∑ k : Fin r, δ k * H_emp.toEuclideanLin δ k
            = ∑ k : Fin r, -∑ l : Fin r, ∑ i ∈ Finset.range n,
                Ch09.vecHessianEntry f θ₀ (x i) k l * d l * d k :=
              Finset.sum_congr rfl fun k _ ↦ hterm_k k
          _ = -∑ k : Fin r, ∑ l : Fin r, ∑ i ∈ Finset.range n,
                Ch09.vecHessianEntry f θ₀ (x i) k l * d l * d k := by rw [Finset.sum_neg_distrib]
          _ = -∑ i ∈ Finset.range n, ∑ k : Fin r, ∑ l : Fin r,
                Ch09.vecHessianEntry f θ₀ (x i) k l * d l * d k := by
              congr 1
              calc ∑ k : Fin r, ∑ l : Fin r, ∑ i ∈ Finset.range n,
                    Ch09.vecHessianEntry f θ₀ (x i) k l * d l * d k
                  = ∑ k : Fin r, ∑ i ∈ Finset.range n, ∑ l : Fin r,
                      Ch09.vecHessianEntry f θ₀ (x i) k l * d l * d k :=
                    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
                _ = ∑ i ∈ Finset.range n, ∑ k : Fin r, ∑ l : Fin r,
                      Ch09.vecHessianEntry f θ₀ (x i) k l * d l * d k := Finset.sum_comm
      simpa only [Ψ'', zero_smul, add_zero] using hsum_neg
    have hrem_eq : 2 * (Ch09.logLikelihoodSum f θ_hat (fun i : Fin n ↦ x i.val) -
          Ch09.logLikelihoodSum f θ₀ (fun i : Fin n ↦ x i.val)) -
        (2 * ⟪S_n, δ⟫ - ⟪H_emp.toEuclideanLin δ, δ⟫) = Ψ'' ξ - Ψ'' 0 := by
      rw [← hΨ1, ← hΨ0, ← hΨ'0, hH_δ]
      linarith [hξ_eq]
    have h_ξ_dist : dist (θ₀ + ξ • d) θ₀ ≤ ‖d‖ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hξ_Ioo.1.le]
      calc ξ * ‖d‖ ≤ 1 * ‖d‖ := mul_le_mul_of_nonneg_right hξ_Ioo.2.le (norm_nonneg d)
        _ = ‖d‖ := one_mul _
    rw [hrem_eq]
    have hΨ_sub : Ψ'' ξ - Ψ'' 0 = ∑ i ∈ Finset.range n, ∑ k : Fin r, ∑ l : Fin r,
        (Ch09.vecHessianEntry f (θ₀ + ξ • d) (x i) k l -
          Ch09.vecHessianEntry f θ₀ (x i) k l) * d l * d k := by
      dsimp only [Ψ'']
      simp only [zero_smul, add_zero, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦
        Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hΨ_sub]
    calc |∑ i ∈ Finset.range n, ∑ k : Fin r, ∑ l : Fin r,
          (Ch09.vecHessianEntry f (θ₀ + ξ • d) (x i) k l -
            Ch09.vecHessianEntry f θ₀ (x i) k l) * d l * d k|
        ≤ ∑ i ∈ Finset.range n, ∑ k : Fin r, ∑ l : Fin r,
          |(Ch09.vecHessianEntry f (θ₀ + ξ • d) (x i) k l -
            Ch09.vecHessianEntry f θ₀ (x i) k l) * d l * d k| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
          exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range n, ∑ _k : Fin r, ∑ _l : Fin r,
          |M (x i)| * ‖d‖ ^ 3 := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦
            Finset.sum_le_sum fun l _ ↦ ?_
          rw [abs_mul, abs_mul]
          have hξ_mem' := hpt_ball ξ (Set.Ioo_subset_Icc_self hξ_Ioo)
          have hM_i := (hM_lip (θ₀ + ξ • d) hξ_mem' (x i) k l).trans
            (mul_le_mul (le_abs_self _) h_ξ_dist dist_nonneg (abs_nonneg _))
          have hdl : |d l| ≤ ‖d‖ := by
            simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le d l
          have hdk : |d k| ≤ ‖d‖ := by
            simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le d k
          calc |Ch09.vecHessianEntry f (θ₀ + ξ • d) (x i) k l -
                  Ch09.vecHessianEntry f θ₀ (x i) k l| * |d l| * |d k|
              ≤ (|M (x i)| * ‖d‖) * ‖d‖ * ‖d‖ := by gcongr
            _ = |M (x i)| * ‖d‖ ^ 3 := by ring
      _ = (r : ℝ) ^ 2 * absM * ‖d‖ * ‖δ‖ ^ 2 := by
          have hsum_M : ∑ i ∈ Finset.range n, |M (x i)| = (n : ℝ) * absM := by
            dsimp only [absM]
            rw [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]
          have hδ_sq : ‖δ‖ ^ 2 = (n : ℝ) * ‖d‖ ^ 2 := by
            rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg n), mul_pow,
              Real.sq_sqrt hn_pos.le]
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
            ← Finset.sum_mul, hsum_M, hδ_sq]
          ring

private lemma multiparameter_score_and_ll_taylor_of_hessian_lipschitz {Ω Ω' α : Type*} {r : ℕ}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace α]
    {μ : Measure Ω} {μ' : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    {P : EuclideanSpace ℝ (Fin r) → Measure α}
    {f : EuclideanSpace ℝ (Fin r) → α → ℝ} {θ₀ : EuclideanSpace ℝ (Fin r)}
    (hI₀ : (Ch09.fisherInfoMatrix P f θ₀).PosDef)
    {X : ℕ → Ω → α} (hindep : iIndepFun X μ) (hX : ∀ i, HasLaw (X i) (P θ₀) μ)
    {S_ref : Ω' → EuclideanSpace ℝ (Fin r)}
    (hS_clt : TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) • ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ch09.vecScore f θ₀ (X i ω)))
      atTop S_ref (fun _ ↦ μ) μ')
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin r)))
    {θ_n : ℕ → Ω → EuclideanSpace ℝ (Fin r)}
    (hsub : ∀ n ω, θ_n n ω - θ₀ ∈ V)
    (hcons : Ch06.IsWeaklyConsistent μ θ_n θ₀)
    (hfoc : Tendsto (fun n ↦
      μ {ω | V.starProjection
        (∑ i ∈ Finset.range n, Ch09.vecScore f (θ_n n ω) (X i ω)) ≠ 0})
      atTop (𝓝 0))
    {r_ball : ℝ} (hr_ball : 0 < r_ball)
    (hdiff_log : ∀ u ∈ Metric.ball θ₀ r_ball, ∀ a,
      DifferentiableAt ℝ (fun w ↦ Real.log (f w a)) u)
    (hdiff_score : ∀ u ∈ Metric.ball θ₀ r_ball, ∀ a (k : Fin r),
      DifferentiableAt ℝ (fun w ↦ (Ch09.vecScore f w a) k) u)
    (hhess_int : ∀ k j : Fin r, Integrable (fun a ↦ Ch09.vecHessianEntry f θ₀ a k j) (P θ₀))
    (hhess_mean : ∀ k j : Fin r,
      ∫ a, Ch09.vecHessianEntry f θ₀ a k j ∂P θ₀ = -Ch09.fisherInfoMatrix P f θ₀ k j)
    {M : α → ℝ} (hM_int : Integrable M (P θ₀))
    (hM_lip : ∀ u ∈ Metric.ball θ₀ r_ball, ∀ a (k j : Fin r),
      |Ch09.vecHessianEntry f u a k j - Ch09.vecHessianEntry f θ₀ a k j| ≤ M a * dist u θ₀) :
    let H_emp : ℕ → Ω → Matrix (Fin r) (Fin r) ℝ := fun n ω ↦ Matrix.of fun k j ↦
      -(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Ch09.vecHessianEntry f θ₀ (X i ω) k j
    let S_n : ℕ → Ω → EuclideanSpace ℝ (Fin r) := fun n ω ↦
      √(n : ℝ) • ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ch09.vecScore f θ₀ (X i ω))
    let δ_n : ℕ → Ω → EuclideanSpace ℝ (Fin r) := fun n ω ↦ √(n : ℝ) • (θ_n n ω - θ₀)
    (∀ i j, TendstoInMeasure μ (fun n ω ↦ H_emp n ω i j) atTop
      (fun _ ↦ Ch09.fisherInfoMatrix P f θ₀ i j)) ∧
    IsLittleOP μ (fun n ω ↦
      (H_emp n ω).toEuclideanLin (δ_n n ω) +
        √(n : ℝ) • ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ch09.vecScore f (θ_n n ω) (X i ω)) -
        S_n n ω) atTop (fun _ ↦ 1) ∧
    IsLittleOP μ (fun n ω ↦
      2 * (Ch09.logLikelihoodSum f (θ_n n ω) (fun i : Fin n ↦ X i.val ω) -
        Ch09.logLikelihoodSum f θ₀ (fun i : Fin n ↦ X i.val ω)) -
      (2 * ⟪S_n n ω, δ_n n ω⟫ - ⟪(H_emp n ω).toEuclideanLin (δ_n n ω), δ_n n ω⟫))
      atTop (fun _ ↦ 1) := by
  intro H_emp S_n δ_n
  let I₀ : Matrix (Fin r) (Fin r) ℝ := Ch09.fisherInfoMatrix P f θ₀
  have hH_prob : ∀ k j, TendstoInMeasure μ (fun n ω ↦ H_emp n ω k j) atTop (fun _ ↦ I₀ k j) := by
    intro k j
    have hw := wlln_average_tendstoInMeasure hindep hX (hhess_int k j)
    rw [tendstoInMeasure_iff_dist] at hw ⊢
    intro ε hε
    refine (hw ε hε).congr fun n ↦ ?_
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq, H_emp, Matrix.of_apply, Real.dist_eq, hhess_mean k j]
    rw [show -(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Ch09.vecHessianEntry f θ₀ (X i ω) k j - I₀ k j =
      -((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Ch09.vecHessianEntry f θ₀ (X i ω) k j - (-I₀ k j))
      by ring, abs_neg]
  let absM : ℕ → Ω → ℝ := fun n ω ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, |M (X i ω)|
  let C_M : ℝ := (∫ a, |M a| ∂P θ₀) + 1
  have hC_M_pos : 0 < C_M := by
    have : 0 ≤ ∫ a, |M a| ∂P θ₀ := integral_nonneg fun _ ↦ abs_nonneg _
    linarith
  have hM_lim := wlln_average_tendstoInMeasure hindep hX hM_int.abs
  have hM_prob_1 : Tendsto (fun n ↦ μ {ω | C_M ≤ absM n ω}) atTop (𝓝 0) := by
    have h1 := (tendstoInMeasure_iff_dist.mp hM_lim) 1 zero_lt_one
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
      (fun _ ↦ bot_le) fun n ↦ measure_mono fun ω hω ↦ ?_
    simp only [Set.mem_ofPred_eq, Real.dist_eq] at hω ⊢
    have : (1 : ℝ) ≤ absM n ω - ∫ a, |M a| ∂P θ₀ := by
      dsimp only [C_M] at hω
      linarith
    exact this.trans (le_abs_self _)
  have hM_BigO : IsBigOP μ absM atTop (fun _ ↦ 1) := by
    intro ε hε
    refine ⟨C_M, hC_M_pos, ?_⟩
    have hF := hM_prob_1.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hε))
    filter_upwards [hF] with n hn
    refine le_trans (measure_mono fun ω hω ↦ ?_) hn.le
    simp only [Set.mem_ofPred_eq, abs_one, mul_one, Real.norm_eq_abs] at hω ⊢
    rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))] at hω
    exact hω.le
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := posDef_coercivity hI₀
  have hS_BigO : IsBigOP μ S_n atTop (fun _ ↦ 1) := IsBigOP.of_tendstoInDistribution hS_clt
  let η_H : ℝ := c₀ / (4 * ((r : ℝ) ^ 2 + 1))
  have hη_H_pos : 0 < η_H := by positivity
  let δ_cut : ℝ := min r_ball (c₀ / (4 * ((r : ℝ) ^ 2 * C_M + 1)))
  have hδ_cut_pos : 0 < δ_cut := lt_min hr_ball (by positivity)
  have hDH_o1 : IsLittleOP μ
      (fun n ω ↦ (H_emp n ω - I₀).toEuclideanLin.toContinuousLinearMap) atTop (fun _ ↦ 1) :=
    isLittleOP_matrix_sub_of_tendstoInMeasure hH_prob
  have hδ_BigO : IsBigOP μ δ_n atTop (fun _ ↦ 1) := by
    intro ε hε
    obtain ⟨M_S, hM_S_pos, hFS⟩ := hS_BigO (ε / 5) (by positivity)
    refine ⟨2 * M_S / c₀, by positivity, ?_⟩
    have hF_S' := hFS
    have hF_cons := ((tendstoInMeasure_iff_dist.mp hcons) δ_cut hδ_cut_pos).eventually
      (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity : 0 < ε / 5)))
    have hF_foc := hfoc.eventually
      (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity : 0 < ε / 5)))
    have hF_DH := (hDH_o1 (c₀ / 4) (by positivity)).eventually
      (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity : 0 < ε / 5)))
    have hF_M := hM_prob_1.eventually
      (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity : 0 < ε / 5)))
    filter_upwards [eventually_ge_atTop 1, hF_S', hF_cons, hF_foc, hF_DH, hF_M] with
      n hn1 hS_n hcons_n hfoc_n hDH_n hM_n
    have hsub_ev : {ω | (2 * M_S / c₀) * |(1 : ℝ)| < ‖δ_n n ω‖} ⊆
        {ω | M_S * |(1 : ℝ)| < ‖S_n n ω‖} ∪
        {ω | δ_cut ≤ dist (θ_n n ω) θ₀} ∪
        {ω | V.starProjection (∑ i ∈ Finset.range n, Ch09.vecScore f (θ_n n ω) (X i ω)) ≠ 0} ∪
        {ω | (c₀ / 4) * |(1 : ℝ)| < ‖(H_emp n ω - I₀).toEuclideanLin.toContinuousLinearMap‖} ∪
        {ω | C_M ≤ absM n ω} := by
      intro ω hω
      simp only [Set.mem_union, Set.mem_ofPred_eq, abs_one, mul_one] at hω ⊢
      by_contra! hnot
      obtain ⟨⟨⟨⟨hS_le, hdist_lt⟩, hfoc0⟩, hDH_le⟩, hM_lt⟩ := hnot
      have hproj_u : V.starProjection (√(n : ℝ) • ((n : ℝ)⁻¹ •
          ∑ i ∈ Finset.range n, Ch09.vecScore f (θ_n n ω) (X i ω))) = 0 := by
        rw [map_smul, map_smul, hfoc0, smul_zero, smul_zero]
      have hproj_δ : V.starProjection (δ_n n ω) = δ_n n ω :=
        Submodule.starProjection_eq_self_iff.mpr (V.smul_mem _ (hsub n ω))
      have hproj_norm : ∀ x : EuclideanSpace ℝ (Fin r), ‖V.starProjection x‖ ≤ ‖x‖ := fun x ↦ by
        have hp := Submodule.norm_sq_eq_add_norm_sq_starProjection x V
        have hle : ‖V.starProjection x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
          linarith [sq_nonneg ‖Vᗮ.starProjection x‖]
        exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hle
      have hpt := pointwise_score_and_ll_taylor_of_hessian_lipschitz hdiff_log hdiff_score
        hM_lip hn1 (fun i ↦ X i ω) (θ_n n ω) (hdist_lt.trans_le (min_le_left _ _))
      have hsc_bd : ‖(H_emp n ω).toEuclideanLin (δ_n n ω) +
          √(n : ℝ) • ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ch09.vecScore f (θ_n n ω) (X i ω)) -
          S_n n ω‖ ≤ (c₀ / 4) * ‖δ_n n ω‖ := by
        refine hpt.1.trans ?_
        have habsM_nn : 0 ≤ absM n ω := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
          (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        have h1 : (r : ℝ) ^ 2 * absM n ω * ‖θ_n n ω - θ₀‖ ≤ (r : ℝ) ^ 2 * C_M * δ_cut :=
          mul_le_mul (mul_le_mul_of_nonneg_left hM_lt.le (sq_nonneg _))
            (by simpa only [← dist_eq_norm] using hdist_lt.le) (norm_nonneg _) (by positivity)
        have h2 : (r : ℝ) ^ 2 * C_M * δ_cut ≤ c₀ / 4 := by
          calc (r : ℝ) ^ 2 * C_M * δ_cut
              ≤ (r : ℝ) ^ 2 * C_M * (c₀ / (4 * ((r : ℝ) ^ 2 * C_M + 1))) :=
                mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
            _ ≤ ((r : ℝ) ^ 2 * C_M + 1) * (c₀ / (4 * ((r : ℝ) ^ 2 * C_M + 1))) := by
                gcongr
                linarith
            _ = c₀ / 4 := by field_simp
        exact mul_le_mul_of_nonneg_right (h1.trans h2) (norm_nonneg _)
      have hsplit : I₀.toEuclideanLin (δ_n n ω) =
          -((H_emp n ω - I₀).toEuclideanLin.toContinuousLinearMap (δ_n n ω)) +
          ((H_emp n ω).toEuclideanLin (δ_n n ω) +
            √(n : ℝ) • ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ch09.vecScore f (θ_n n ω) (X i ω)) -
            S_n n ω) -
          √(n : ℝ) • ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ch09.vecScore f (θ_n n ω) (X i ω)) +
          S_n n ω := by
        have hsub_lin : (H_emp n ω - I₀).toEuclideanLin.toContinuousLinearMap (δ_n n ω) =
            (H_emp n ω).toEuclideanLin (δ_n n ω) - I₀.toEuclideanLin (δ_n n ω) := by
          ext k
          change (∑ j, (H_emp n ω k j - I₀ k j) * δ_n n ω j) =
            (∑ j, H_emp n ω k j * δ_n n ω j) - (∑ j, I₀ k j * δ_n n ω j)
          simp only [sub_mul, Finset.sum_sub_distrib]
        rw [hsub_lin]
        abel
      have hcoer : c₀ * ‖δ_n n ω‖ ^ 2 ≤ ⟪δ_n n ω, I₀.toEuclideanLin (δ_n n ω)⟫ := hc₀ _
      have hproj_in : ⟪δ_n n ω, I₀.toEuclideanLin (δ_n n ω)⟫ =
          ⟪δ_n n ω, V.starProjection (I₀.toEuclideanLin (δ_n n ω))⟫ := by
        calc ⟪δ_n n ω, I₀.toEuclideanLin (δ_n n ω)⟫
            = ⟪V.starProjection (δ_n n ω), I₀.toEuclideanLin (δ_n n ω)⟫ := by rw [hproj_δ]
          _ = ⟪δ_n n ω, V.starProjection (I₀.toEuclideanLin (δ_n n ω))⟫ := by
              rw [Submodule.inner_starProjection_left_eq_right]
      have hbd_proj : ‖V.starProjection (I₀.toEuclideanLin (δ_n n ω))‖ ≤
          (c₀ / 2) * ‖δ_n n ω‖ + M_S := by
        have hproj_eq : V.starProjection (I₀.toEuclideanLin (δ_n n ω)) =
            V.starProjection (
              -((H_emp n ω - I₀).toEuclideanLin.toContinuousLinearMap (δ_n n ω)) +
              ((H_emp n ω).toEuclideanLin (δ_n n ω) +
                √(n : ℝ) • ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ch09.vecScore f (θ_n n ω) (X i ω)) -
                S_n n ω) + S_n n ω) := by
          rw [hsplit, map_add, map_sub, hproj_u, sub_zero, ← map_add]
        have hDH_bd : ‖(H_emp n ω - I₀).toEuclideanLin.toContinuousLinearMap (δ_n n ω)‖ ≤
            (c₀ / 4) * ‖δ_n n ω‖ :=
          ((H_emp n ω - I₀).toEuclideanLin.toContinuousLinearMap.le_opNorm _).trans
            (mul_le_mul_of_nonneg_right hDH_le (norm_nonneg _))
        calc ‖V.starProjection (I₀.toEuclideanLin (δ_n n ω))‖
            ≤ ‖-((H_emp n ω - I₀).toEuclideanLin.toContinuousLinearMap (δ_n n ω)) +
                ((H_emp n ω).toEuclideanLin (δ_n n ω) +
                  √(n : ℝ) • ((n : ℝ)⁻¹ •
                    ∑ i ∈ Finset.range n, Ch09.vecScore f (θ_n n ω) (X i ω)) -
                  S_n n ω) + S_n n ω‖ := by
              rw [hproj_eq]
              exact hproj_norm _
          _ ≤ ‖-((H_emp n ω - I₀).toEuclideanLin.toContinuousLinearMap (δ_n n ω))‖ +
                ‖(H_emp n ω).toEuclideanLin (δ_n n ω) +
                  √(n : ℝ) • ((n : ℝ)⁻¹ •
                    ∑ i ∈ Finset.range n, Ch09.vecScore f (θ_n n ω) (X i ω)) -
                  S_n n ω‖ + ‖S_n n ω‖ := by
              calc _ ≤ ‖-((H_emp n ω - I₀).toEuclideanLin.toContinuousLinearMap (δ_n n ω)) +
                      ((H_emp n ω).toEuclideanLin (δ_n n ω) +
                        √(n : ℝ) • ((n : ℝ)⁻¹ •
                          ∑ i ∈ Finset.range n, Ch09.vecScore f (θ_n n ω) (X i ω)) -
                        S_n n ω)‖ + ‖S_n n ω‖ := norm_add_le _ _
                _ ≤ _ := add_le_add (norm_add_le _ _) le_rfl
          _ ≤ (c₀ / 4) * ‖δ_n n ω‖ + (c₀ / 4) * ‖δ_n n ω‖ + M_S := by
              rw [norm_neg]
              exact add_le_add (add_le_add hDH_bd hsc_bd) hS_le
          _ = (c₀ / 2) * ‖δ_n n ω‖ + M_S := by ring
      have hquad : c₀ * ‖δ_n n ω‖ ^ 2 ≤ ‖δ_n n ω‖ * ((c₀ / 2) * ‖δ_n n ω‖ + M_S) := by
        calc c₀ * ‖δ_n n ω‖ ^ 2 ≤ ⟪δ_n n ω, V.starProjection (I₀.toEuclideanLin (δ_n n ω))⟫ :=
              hproj_in ▸ hcoer
          _ ≤ ‖δ_n n ω‖ * ‖V.starProjection (I₀.toEuclideanLin (δ_n n ω))‖ :=
              (le_abs_self _).trans (abs_real_inner_le_norm _ _)
          _ ≤ ‖δ_n n ω‖ * ((c₀ / 2) * ‖δ_n n ω‖ + M_S) :=
              mul_le_mul_of_nonneg_left hbd_proj (norm_nonneg _)
      have hδ_pos : 0 < ‖δ_n n ω‖ := lt_of_le_of_lt (by positivity) hω
      have hlin : c₀ * ‖δ_n n ω‖ ≤ (c₀ / 2) * ‖δ_n n ω‖ + M_S := by
        have hquad' : ‖δ_n n ω‖ * (c₀ * ‖δ_n n ω‖) ≤ ‖δ_n n ω‖ * ((c₀ / 2) * ‖δ_n n ω‖ + M_S) := by
          linarith [show ‖δ_n n ω‖ * (c₀ * ‖δ_n n ω‖) = c₀ * ‖δ_n n ω‖ ^ 2 by ring]
        exact le_of_mul_le_mul_left hquad' hδ_pos
      have hδ_le : ‖δ_n n ω‖ ≤ 2 * M_S / c₀ := by
        have : (c₀ / 2) * ‖δ_n n ω‖ ≤ M_S := by linarith
        calc ‖δ_n n ω‖ = (2 / c₀) * ((c₀ / 2) * ‖δ_n n ω‖) := by field_simp [hc₀_pos.ne']
          _ ≤ (2 / c₀) * M_S := mul_le_mul_of_nonneg_left this (by positivity)
          _ = 2 * M_S / c₀ := by ring
      linarith
    have h5_le : ∀ A B C D E : Set Ω, μ (A ∪ B ∪ C ∪ D ∪ E) ≤
        μ A + μ B + μ C + μ D + μ E := fun A B C D E ↦ by
      calc μ (A ∪ B ∪ C ∪ D ∪ E) ≤ μ (A ∪ B ∪ C ∪ D) + μ E := measure_union_le _ _
        _ ≤ μ (A ∪ B ∪ C) + μ D + μ E := by gcongr; exact measure_union_le _ _
        _ ≤ μ (A ∪ B) + μ C + μ D + μ E := by gcongr; exact measure_union_le _ _
        _ ≤ μ A + μ B + μ C + μ D + μ E := by gcongr; exact measure_union_le _ _
    calc μ {ω | (2 * M_S / c₀) * |(1 : ℝ)| < ‖δ_n n ω‖}
        ≤ _ := (measure_mono hsub_ev).trans (h5_le _ _ _ _ _)
      _ ≤ ENNReal.ofReal (ε / 5) + ENNReal.ofReal (ε / 5) + ENNReal.ofReal (ε / 5) +
            ENNReal.ofReal (ε / 5) + ENNReal.ofReal (ε / 5) :=
          add_le_add (add_le_add (add_le_add (add_le_add hS_n hcons_n.le) hfoc_n.le) hDH_n.le)
            hM_n.le
      _ = ENNReal.ofReal ε := by
          have hq : 0 ≤ ε / 5 := by positivity
          rw [← ENNReal.ofReal_add hq hq, ← ENNReal.ofReal_add (by positivity) hq,
            ← ENNReal.ofReal_add (by positivity) hq, ← ENNReal.ofReal_add (by positivity) hq]
          ring_nf
  have hd_o1 : IsLittleOP μ (fun n ω ↦ ‖θ_n n ω - θ₀‖) atTop (fun _ ↦ 1) := by
    rw [isLittleOP_one_iff_tendstoInMeasure, tendstoInMeasure_iff_norm]
    intro ε hε
    have hc := (tendstoInMeasure_iff_dist.mp hcons) ε hε
    refine hc.congr fun n ↦ ?_
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq, Pi.zero_apply, sub_zero, Real.norm_eq_abs, abs_norm, dist_eq_norm]
  have hδ_norm_BigO : IsBigOP μ (fun n ω ↦ ‖δ_n n ω‖) atTop (fun _ ↦ 1) := isBigOP_norm hδ_BigO
  have hconst_r2 : IsBigOP μ (fun (_ : ℕ) _ ↦ (r : ℝ) ^ 2) atTop (fun (_ : ℕ) ↦ (1 : ℝ)) := by
    intro ε _
    refine ⟨(r : ℝ) ^ 2 + 1, by positivity, .of_forall fun _ ↦ ?_⟩
    have hempty : {ω : Ω | ((r : ℝ) ^ 2 + 1) * |(1 : ℝ)| < ‖(r : ℝ) ^ 2‖} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, abs_one,
        mul_one, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (r : ℝ))]
      linarith
    rw [hempty, measure_empty]
    exact bot_le
  have hC_M_BigO : IsBigOP μ (fun n ω ↦ (r : ℝ) ^ 2 * absM n ω) atTop (fun _ ↦ 1) := by
    simpa only [one_mul] using hconst_r2.mul_isBigOP hM_BigO
  have hMδ_BigO : IsBigOP μ (fun n ω ↦ ((r : ℝ) ^ 2 * absM n ω) * ‖δ_n n ω‖)
      atTop (fun _ ↦ 1) := by
    simpa only [one_mul] using hC_M_BigO.mul_isBigOP hδ_norm_BigO
  have hY1_o1 : IsLittleOP μ (fun n ω ↦ (r : ℝ) ^ 2 * absM n ω * ‖θ_n n ω - θ₀‖ * ‖δ_n n ω‖)
      atTop (fun _ ↦ 1) := by
    have hm := hMδ_BigO.mul_isLittleOP hd_o1
    refine isLittleOP_congr_fun (fun n ω ↦ ?_) (by simpa only [one_mul] using hm)
    ring
  have hY2_o1 :
      IsLittleOP μ (fun n ω ↦ (r : ℝ) ^ 2 * absM n ω * ‖θ_n n ω - θ₀‖ * ‖δ_n n ω‖ ^ 2)
        atTop (fun _ ↦ 1) := by
    have hMδ2_BigO : IsBigOP μ (fun n ω ↦ ((r : ℝ) ^ 2 * absM n ω) * (‖δ_n n ω‖ * ‖δ_n n ω‖))
        atTop (fun _ ↦ 1) := by
      have hδ2 : IsBigOP μ (fun n ω ↦ ‖δ_n n ω‖ * ‖δ_n n ω‖) atTop (fun _ ↦ 1) := by
        simpa only [one_mul] using hδ_norm_BigO.mul_isBigOP hδ_norm_BigO
      simpa only [one_mul] using hC_M_BigO.mul_isBigOP hδ2
    have hm := hMδ2_BigO.mul_isLittleOP hd_o1
    refine isLittleOP_congr_fun (fun n ω ↦ ?_) (by simpa only [one_mul] using hm)
    ring
  have hscore_o1 : IsLittleOP μ (fun n ω ↦
      (H_emp n ω).toEuclideanLin (δ_n n ω) +
        √(n : ℝ) • ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ch09.vecScore f (θ_n n ω) (X i ω)) -
        S_n n ω) atTop (fun _ ↦ 1) := by
    refine isLittleOP_of_norm_le_on_ball hr_ball hcons ?_ hY1_o1
    filter_upwards [eventually_ge_atTop 1] with n hn1 ω hdist
    exact (pointwise_score_and_ll_taylor_of_hessian_lipschitz hdiff_log hdiff_score
      hM_lip hn1 (fun i ↦ X i ω) (θ_n n ω) hdist).1
  have hll_o1 : IsLittleOP μ (fun n ω ↦
      2 * (Ch09.logLikelihoodSum f (θ_n n ω) (fun i : Fin n ↦ X i.val ω) -
        Ch09.logLikelihoodSum f θ₀ (fun i : Fin n ↦ X i.val ω)) -
      (2 * ⟪S_n n ω, δ_n n ω⟫ - ⟪(H_emp n ω).toEuclideanLin (δ_n n ω), δ_n n ω⟫))
      atTop (fun _ ↦ 1) := by
    refine isLittleOP_of_norm_le_on_ball hr_ball hcons ?_ hY2_o1
    filter_upwards [eventually_ge_atTop 1] with n hn1 ω hdist
    exact (pointwise_score_and_ll_taylor_of_hessian_lipschitz hdiff_log hdiff_score
      hM_lip hn1 (fun i ↦ X i ω) (θ_n n ω) hdist).2
  exact ⟨hH_prob, hscore_o1, hll_o1⟩

/-- **Wilks' Theorem (Multiparameter Affine-Null LRT from Differentiability & Hessian-Lipschitz)**
(Wasserman, Theorem 10.22): derives both unrestricted and constrained `o_p(1)` score and
second-order log-likelihood Taylor remainders directly from local differentiability, Hessian
integrability/mean `-I(θ₀)`, and integrable Hessian-Lipschitz dominance around `θ₀`. -/
theorem wilks_theorem_multiparameter_of_hessian_lipschitz {Ω Ω' α : Type*} {r : ℕ}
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
    (hsub₀ : ∀ n ω, θ_hat₀ n ω - θ₀ ∈ V₀)
    (hlog_meas : ∀ n, AEMeasurable (fun ω ↦
      Ch09.logLikelihoodSum f (θ_hat n ω) (fun i : Fin n ↦ X i.val ω) -
      Ch09.logLikelihoodSum f (θ_hat₀ n ω) (fun i : Fin n ↦ X i.val ω)) μ)
    (hcons : Ch06.IsWeaklyConsistent μ θ_hat θ₀)
    (hcons₀ : Ch06.IsWeaklyConsistent μ θ_hat₀ θ₀)
    (hfoc : Tendsto (fun n ↦
      μ {ω | ∑ i ∈ Finset.range n, Ch09.vecScore f (θ_hat n ω) (X i ω) ≠ 0}) atTop (𝓝 0))
    (hfoc₀ : Tendsto (fun n ↦
      μ {ω | V₀.starProjection
        (∑ i ∈ Finset.range n, Ch09.vecScore f (θ_hat₀ n ω) (X i ω)) ≠ 0})
      atTop (𝓝 0))
    {r_ball : ℝ} (hr_ball : 0 < r_ball)
    (hdiff_log : ∀ u ∈ Metric.ball θ₀ r_ball, ∀ a,
      DifferentiableAt ℝ (fun w ↦ Real.log (f w a)) u)
    (hdiff_score : ∀ u ∈ Metric.ball θ₀ r_ball, ∀ a (k : Fin r),
      DifferentiableAt ℝ (fun w ↦ (Ch09.vecScore f w a) k) u)
    (hhess_int : ∀ k j : Fin r, Integrable (fun a ↦ Ch09.vecHessianEntry f θ₀ a k j) (P θ₀))
    (hhess_mean : ∀ k j : Fin r,
      ∫ a, Ch09.vecHessianEntry f θ₀ a k j ∂P θ₀ = -Ch09.fisherInfoMatrix P f θ₀ k j)
    {M : α → ℝ} (hM_int : Integrable M (P θ₀))
    (hM_lip : ∀ u ∈ Metric.ball θ₀ r_ball, ∀ a (k j : Fin r),
      |Ch09.vecHessianEntry f u a k j - Ch09.vecHessianEntry f θ₀ a k j| ≤ M a * dist u θ₀)
    {W : Ω' → ℝ}
    (hW : HasLaw W
      (TauCeti.Probability.chiSquaredMeasure ((r - Module.finrank ℝ V₀ : ℕ) : ℝ)) μ') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ 2 * (Ch09.logLikelihoodSum f (θ_hat n ω) (fun i : Fin n ↦ X i.val ω) -
        Ch09.logLikelihoodSum f (θ_hat₀ n ω) (fun i : Fin n ↦ X i.val ω)))
      atTop W (fun _ ↦ μ) μ' := by
  let μZ : Measure (EuclideanSpace ℝ (Fin r)) :=
    multivariateGaussian 0 (Ch09.fisherInfoMatrix P f θ₀)
  have hZ_law : HasLaw (id : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r)) μZ μZ :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hS_clt := Ch09.score_vec_central_limit_theorem hmem hzero hindep hX hZ_law
  have hfoc_top : Tendsto (fun n ↦
      μ {ω | (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin r))).starProjection
        (∑ i ∈ Finset.range n, Ch09.vecScore f (θ_hat n ω) (X i ω)) ≠ 0}) atTop (𝓝 0) := by
    simpa only [Submodule.starProjection_top, ContinuousLinearMap.id_apply] using hfoc
  obtain ⟨hH_prob, h_score_taylor, h_ll_taylor⟩ :=
    multiparameter_score_and_ll_taylor_of_hessian_lipschitz hI₀ hindep hX hS_clt ⊤
      (fun _ _ ↦ trivial) hcons hfoc_top hr_ball hdiff_log hdiff_score hhess_int hhess_mean
      hM_int hM_lip
  obtain ⟨_, h_score_taylor₀_unproj, h_ll_taylor₀⟩ :=
    multiparameter_score_and_ll_taylor_of_hessian_lipschitz hI₀ hindep hX hS_clt V₀
      hsub₀ hcons₀ hfoc₀ hr_ball hdiff_log hdiff_score hhess_int hhess_mean hM_int hM_lip
  have h_score_taylor₀ : IsLittleOP μ (fun (n : ℕ) ω ↦ V₀.starProjection (
      (Matrix.of fun k j ↦ -(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        Ch09.vecHessianEntry f θ₀ (X i ω) k j).toEuclideanLin (√(n : ℝ) • (θ_hat₀ n ω - θ₀)) +
        √(n : ℝ) • ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ch09.vecScore f (θ_hat₀ n ω) (X i ω)) -
        √(n : ℝ) • ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ch09.vecScore f θ₀ (X i ω))))
      atTop (fun _ ↦ 1) := by
    refine isLittleOP_of_norm_le (.of_forall fun (n : ℕ) ω ↦ ?_)
      (isLittleOP_norm h_score_taylor₀_unproj)
    let v : EuclideanSpace ℝ (Fin r) :=
      (Matrix.of fun k j ↦ -(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        Ch09.vecHessianEntry f θ₀ (X i ω) k j).toEuclideanLin (√(n : ℝ) • (θ_hat₀ n ω - θ₀)) +
        √(n : ℝ) • ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ch09.vecScore f (θ_hat₀ n ω) (X i ω)) -
        √(n : ℝ) • ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Ch09.vecScore f θ₀ (X i ω))
    have hp := Submodule.norm_sq_eq_add_norm_sq_starProjection v V₀
    have hle : ‖V₀.starProjection v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      linarith [sq_nonneg ‖V₀ᗮ.starProjection v‖]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hle
  exact wilks_theorem_multiparameter hI₀ hmem hzero hindep hX V₀ hsub₀ hlog_meas hH_prob hH_prob
    h_score_taylor hfoc h_score_taylor₀ hfoc₀ h_ll_taylor h_ll_taylor₀ hW

/-- **Wilks' Theorem (Multiparameter Affine-Null LRT from `IsMLE` & Third-Derivative Bounds)**
(Wasserman, Theorem 10.22): derives the first-order conditions, Hessian-Lipschitz dominance,
and `χ²_{r - dim V₀}` deviance convergence from unrestricted/constrained MLE optimality and uniform
third-derivative bounds on a ball around `θ₀`. -/
theorem wilks_theorem_multiparameter_of_isMLE_and_third_deriv {Ω Ω' α : Type*} {r : ℕ}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace α]
    {μ : Measure Ω} {μ' : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    {P : EuclideanSpace ℝ (Fin r) → Measure α}
    {f : EuclideanSpace ℝ (Fin r) → α → ℝ} {θ₀ : EuclideanSpace ℝ (Fin r)}
    (hI₀ : (Ch09.fisherInfoMatrix P f θ₀).PosDef)
    (hmem : MemLp (Ch09.vecScore f θ₀) 2 (P θ₀))
    (hzero : ∫ x, Ch09.vecScore f θ₀ x ∂P θ₀ = 0)
    {X : ℕ → Ω → α} (hindep : iIndepFun X μ) (hX : ∀ i, HasLaw (X i) (P θ₀) μ)
    (hpos : ∀ θ a, 0 < f θ a)
    (V₀ : Submodule ℝ (EuclideanSpace ℝ (Fin r)))
    {θ_hat θ_hat₀ : ∀ n, (Fin n → α) → EuclideanSpace ℝ (Fin r)}
    (hmle : ∀ᶠ n in atTop, Ch09.IsMLE (Ch09.likelihoodProd f) (θ_hat n))
    (hsub₀ : ∀ n x, θ_hat₀ n x - θ₀ ∈ V₀)
    (hmax₀ : ∀ᶠ n in atTop, ∀ (x : Fin n → α) u,
      u - θ₀ ∈ V₀ → Ch09.likelihoodProd f u x ≤ Ch09.likelihoodProd f (θ_hat₀ n x) x)
    (hlog_meas : ∀ n, AEMeasurable (fun ω ↦
      Ch09.logLikelihoodSum f (θ_hat n (fun i : Fin n ↦ X i.val ω)) (fun i : Fin n ↦ X i.val ω) -
      Ch09.logLikelihoodSum f (θ_hat₀ n (fun i : Fin n ↦ X i.val ω)) (fun i : Fin n ↦ X i.val ω)) μ)
    (hcons : Ch06.IsWeaklyConsistent μ (fun n ω ↦ θ_hat n (fun i : Fin n ↦ X i.val ω)) θ₀)
    (hcons₀ : Ch06.IsWeaklyConsistent μ (fun n ω ↦ θ_hat₀ n (fun i : Fin n ↦ X i.val ω)) θ₀)
    (hdiff_f : ∀ n (x : Fin n → α) i, DifferentiableAt ℝ (fun u ↦ f u (x i)) (θ_hat n x))
    (hdiff_f₀ : ∀ n (x : Fin n → α) i, DifferentiableAt ℝ (fun u ↦ f u (x i)) (θ_hat₀ n x))
    {r_ball : ℝ} (hr_ball : 0 < r_ball)
    (hdiff_log : ∀ u ∈ Metric.ball θ₀ r_ball, ∀ a,
      DifferentiableAt ℝ (fun w ↦ Real.log (f w a)) u)
    (hdiff_score : ∀ u ∈ Metric.ball θ₀ r_ball, ∀ a (k : Fin r),
      DifferentiableAt ℝ (fun w ↦ (Ch09.vecScore f w a) k) u)
    (hhess_int : ∀ k j : Fin r, Integrable (fun a ↦ Ch09.vecHessianEntry f θ₀ a k j) (P θ₀))
    (hhess_mean : ∀ k j : Fin r,
      ∫ a, Ch09.vecHessianEntry f θ₀ a k j ∂P θ₀ = -Ch09.fisherInfoMatrix P f θ₀ k j)
    {M : α → ℝ} (hM_int : Integrable M (P θ₀))
    (hd3 : ∀ u ∈ Metric.ball θ₀ r_ball, ∀ a (k j : Fin r),
      ‖fderiv ℝ (fun w ↦ Ch09.vecHessianEntry f w a k j) u‖ ≤ M a)
    (hdiff2 : ∀ u ∈ Metric.ball θ₀ r_ball, ∀ a (k j : Fin r),
      DifferentiableAt ℝ (fun w ↦ Ch09.vecHessianEntry f w a k j) u)
    {W : Ω' → ℝ}
    (hW : HasLaw W
      (TauCeti.Probability.chiSquaredMeasure ((r - Module.finrank ℝ V₀ : ℕ) : ℝ)) μ') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ 2 * (Ch09.logLikelihoodSum f
          (θ_hat n (fun i : Fin n ↦ X i.val ω)) (fun i : Fin n ↦ X i.val ω) -
        Ch09.logLikelihoodSum f
          (θ_hat₀ n (fun i : Fin n ↦ X i.val ω)) (fun i : Fin n ↦ X i.val ω)))
      atTop W (fun _ ↦ μ) μ' := by
  have hfoc : Tendsto (fun n ↦ μ {ω | ∑ i ∈ Finset.range n,
      Ch09.vecScore f (θ_hat n (fun i : Fin n ↦ X i.val ω)) (X i ω) ≠ 0}) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hmle] with n hn_mle
    have hempty : {ω | ∑ i ∈ Finset.range n,
        Ch09.vecScore f (θ_hat n (fun i : Fin n ↦ X i.val ω)) (X i ω) ≠ 0} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
      let x : Fin n → α := fun i ↦ X i.val ω
      rw [← Fin.sum_univ_eq_sum_range fun i ↦ Ch09.vecScore f (θ_hat n x) (X i ω)]
      exact Ch09.vecScore_eq_zero_of_isMLE hn_mle hpos (hdiff_f n) x
    rw [hempty, measure_empty]
  have hfoc₀ : Tendsto (fun n ↦ μ {ω | V₀.starProjection (∑ i ∈ Finset.range n,
      Ch09.vecScore f (θ_hat₀ n (fun i : Fin n ↦ X i.val ω)) (X i ω)) ≠ 0}) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hmax₀] with n hn_max
    have hempty : {ω | V₀.starProjection (∑ i ∈ Finset.range n,
        Ch09.vecScore f (θ_hat₀ n (fun i : Fin n ↦ X i.val ω)) (X i ω)) ≠ 0} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
      let x : Fin n → α := fun i ↦ X i.val ω
      rw [← Fin.sum_univ_eq_sum_range fun i ↦ Ch09.vecScore f (θ_hat₀ n x) (X i ω)]
      exact vecScore_starProjection_eq_zero_of_isConstrainedMLE V₀ (hsub₀ n) hn_max hpos
        (hdiff_f₀ n) x
    rw [hempty, measure_empty]
  have hM_lip : ∀ u ∈ Metric.ball θ₀ r_ball, ∀ a (k j : Fin r),
      |Ch09.vecHessianEntry f u a k j - Ch09.vecHessianEntry f θ₀ a k j| ≤ M a * dist u θ₀ := by
    intro u hu a k j
    have hmvt := (convex_ball θ₀ r_ball).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun w ↦ Ch09.vecHessianEntry f w a k j)
      (fun w hw ↦ (hdiff2 w hw a k j).hasFDerivAt.hasFDerivWithinAt)
      (fun w hw ↦ hd3 w hw a k j) (Metric.mem_ball_self hr_ball) hu
    rwa [Real.norm_eq_abs, ← dist_eq_norm] at hmvt
  exact wilks_theorem_multiparameter_of_hessian_lipschitz hI₀ hmem hzero hindep hX V₀
    (fun n ω ↦ hsub₀ n (fun i : Fin n ↦ X i.val ω)) hlog_meas hcons hcons₀ hfoc hfoc₀
    hr_ball hdiff_log hdiff_score hhess_int hhess_mean hM_int hM_lip hW

/-- **Asymptotic Size `α` of the Multiparameter LRT under Hessian-Lipschitz**
(Wasserman, Theorem 10.22): under the hypotheses of
`wilks_theorem_multiparameter_of_hessian_lipschitz` with `Module.finrank ℝ V₀ < r` and
`α ∈ (0, 1)`, rejecting when `2 (ℓ_n(θ_hat) - ℓ_n(θ_hat₀)) > χ²_{r - dim V₀, 1 - α}` has
asymptotic rejection probability `α`. -/
theorem wilks_lrt_test_asymptotic_size_of_hessian_lipschitz {Ω α_obs : Type*} {r : ℕ}
    [MeasurableSpace Ω] [MeasurableSpace α_obs] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : EuclideanSpace ℝ (Fin r) → Measure α_obs}
    {f : EuclideanSpace ℝ (Fin r) → α_obs → ℝ} {θ₀ : EuclideanSpace ℝ (Fin r)}
    (hI₀ : (Ch09.fisherInfoMatrix P f θ₀).PosDef)
    (hmem : MemLp (Ch09.vecScore f θ₀) 2 (P θ₀))
    (hzero : ∫ x, Ch09.vecScore f θ₀ x ∂P θ₀ = 0)
    {X : ℕ → Ω → α_obs} (hindep : iIndepFun X μ) (hX : ∀ i, HasLaw (X i) (P θ₀) μ)
    (V₀ : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (hdim : Module.finrank ℝ V₀ < r)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {θ_hat θ_hat₀ : ℕ → Ω → EuclideanSpace ℝ (Fin r)}
    (hsub₀ : ∀ n ω, θ_hat₀ n ω - θ₀ ∈ V₀)
    (hlog_meas : ∀ n, AEMeasurable (fun ω ↦
      Ch09.logLikelihoodSum f (θ_hat n ω) (fun i : Fin n ↦ X i.val ω) -
      Ch09.logLikelihoodSum f (θ_hat₀ n ω) (fun i : Fin n ↦ X i.val ω)) μ)
    (hcons : Ch06.IsWeaklyConsistent μ θ_hat θ₀)
    (hcons₀ : Ch06.IsWeaklyConsistent μ θ_hat₀ θ₀)
    (hfoc : Tendsto (fun n ↦
      μ {ω | ∑ i ∈ Finset.range n, Ch09.vecScore f (θ_hat n ω) (X i ω) ≠ 0}) atTop (𝓝 0))
    (hfoc₀ : Tendsto (fun n ↦
      μ {ω | V₀.starProjection
        (∑ i ∈ Finset.range n, Ch09.vecScore f (θ_hat₀ n ω) (X i ω)) ≠ 0})
      atTop (𝓝 0))
    {r_ball : ℝ} (hr_ball : 0 < r_ball)
    (hdiff_log : ∀ u ∈ Metric.ball θ₀ r_ball, ∀ a,
      DifferentiableAt ℝ (fun w ↦ Real.log (f w a)) u)
    (hdiff_score : ∀ u ∈ Metric.ball θ₀ r_ball, ∀ a (k : Fin r),
      DifferentiableAt ℝ (fun w ↦ (Ch09.vecScore f w a) k) u)
    (hhess_int : ∀ k j : Fin r, Integrable (fun a ↦ Ch09.vecHessianEntry f θ₀ a k j) (P θ₀))
    (hhess_mean : ∀ k j : Fin r,
      ∫ a, Ch09.vecHessianEntry f θ₀ a k j ∂P θ₀ = -Ch09.fisherInfoMatrix P f θ₀ k j)
    {M : α_obs → ℝ} (hM_int : Integrable M (P θ₀))
    (hM_lip : ∀ u ∈ Metric.ball θ₀ r_ball, ∀ a (k j : Fin r),
      |Ch09.vecHessianEntry f u a k j - Ch09.vecHessianEntry f θ₀ a k j| ≤ M a * dist u θ₀) :
    Tendsto (fun n ↦ μ.real (wilksRejectionRegion
      (fun ω ↦ 2 * (Ch09.logLikelihoodSum f (θ_hat n ω) (fun i : Fin n ↦ X i.val ω) -
        Ch09.logLikelihoodSum f (θ_hat₀ n ω) (fun i : Fin n ↦ X i.val ω)))
      ((r - Module.finrank ℝ V₀ : ℕ) : ℝ) α)) atTop (𝓝 α) := by
  have hdf : (0 : ℝ) < ((r - Module.finrank ℝ V₀ : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.sub_pos_of_lt hdim)
  have : IsProbabilityMeasure
      (TauCeti.Probability.chiSquaredMeasure ((r - Module.finrank ℝ V₀ : ℕ) : ℝ)) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hdf.le
  have hlaw : HasLaw (id : ℝ → ℝ)
      (TauCeti.Probability.chiSquaredMeasure ((r - Module.finrank ℝ V₀ : ℕ) : ℝ))
      (TauCeti.Probability.chiSquaredMeasure ((r - Module.finrank ℝ V₀ : ℕ) : ℝ)) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hwilks := wilks_theorem_multiparameter_of_hessian_lipschitz hI₀ hmem hzero hindep hX V₀
    hsub₀ hlog_meas hcons hcons₀ hfoc hfoc₀ hr_ball hdiff_log hdiff_score hhess_int hhess_mean
    hM_int hM_lip hlaw
  exact tendsto_prob_gt_chiSquaredQuantile hdf hα hwilks hlaw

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

private theorem pearsonGoF_composite_coupling_aux
    {Ωn : ℕ → Type*} [∀ n, MeasurableSpace (Ωn n)]
    {P : ∀ n, Measure (Ωn n)} [∀ n, IsProbabilityMeasure (P n)]
    {ι : Type*} [Fintype ι] {s : ℕ}
    (p₀ : Convexity.StdSimplex NNReal ι)
    (p : EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ ι)
    {θ₀ : EuclideanSpace ℝ (Fin s)}
    {J_fn : EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin s) →L[ℝ] EuclideanSpace ℝ ι}
    {N : ∀ n, Ωn n → ι → ℕ}
    (hN : ∀ n, HasLaw (N n) (TauCeti.Probability.multinomialMeasure n p₀) (P n))
    (θ_hat_fn : ℕ → (ι → ℕ) → EuclideanSpace ℝ (Fin s))
    (hcons : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun (n : ℕ) ↦ (P n).real {ω | ε ≤ dist (θ_hat_fn n (N n ω)) θ₀})
        Filter.atTop (𝓝 0))
    (hscore_eq : Tendsto (fun (n : ℕ) ↦ (P n) {ω | ∃ v : EuclideanSpace ℝ (Fin s),
      ∑ j : ι, (((N n ω j : ℕ) : ℝ) / (n : ℝ)) / (p (θ_hat_fn n (N n ω))).ofLp j *
        (J_fn (θ_hat_fn n (N n ω)) v).ofLp j ≠ 0}) Filter.atTop (𝓝 0)) :
    let _inst := TauCeti.Probability.isProbabilityMeasure_multinomialMeasure 1 p₀
    let Q := Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.multinomialMeasure 1 p₀)
    let Y : ℕ → (ℕ → ι → ℕ) → EuclideanSpace ℝ ι :=
      fun i ω ↦ TauCeti.Probability.multinomialToEuclidean (ω i)
    let S_Q : ℕ → (ℕ → ι → ℕ) → ι → ℕ := fun n ω ↦ ∑ k ∈ Finset.range n, ω k
    let θ_hat : ℕ → (ℕ → ι → ℕ) → EuclideanSpace ℝ (Fin s) := fun n ω ↦ θ_hat_fn n (S_Q n ω)
    iIndepFun Y Q ∧
      (∀ i, HasLaw (Y i)
        (Measure.map TauCeti.Probability.multinomialToEuclidean
          (TauCeti.Probability.multinomialMeasure 1 p₀)) Q) ∧
      (∀ n, HasLaw (S_Q n) (TauCeti.Probability.multinomialMeasure n p₀) Q) ∧
      (∀ n, AEMeasurable (S_Q n) Q) ∧
      (∀ n, AEMeasurable (fun ω ↦ p (θ_hat n ω)) Q) ∧
      AllOfStatistics.Ch06.IsWeaklyConsistent Q θ_hat θ₀ ∧
      Tendsto (fun (n : ℕ) ↦ Q {ω | ∃ v : EuclideanSpace ℝ (Fin s),
        ∑ j : ι, ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Y i ω).ofLp j / (p (θ_hat n ω)).ofLp j *
          (J_fn (θ_hat n ω) v).ofLp j ≠ 0}) Filter.atTop (𝓝 0) := by
  have : IsProbabilityMeasure (TauCeti.Probability.multinomialMeasure 1 p₀) :=
    TauCeti.Probability.isProbabilityMeasure_multinomialMeasure 1 p₀
  let Q := Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.multinomialMeasure 1 p₀)
  have hQ_prob : IsProbabilityMeasure Q := inferInstance
  let Y : ℕ → (ℕ → ι → ℕ) → EuclideanSpace ℝ ι :=
    fun i ω ↦ TauCeti.Probability.multinomialToEuclidean (ω i)
  let S_Q : ℕ → (ℕ → ι → ℕ) → ι → ℕ := fun n ω ↦ ∑ k ∈ Finset.range n, ω k
  let θ_hat : ℕ → (ℕ → ι → ℕ) → EuclideanSpace ℝ (Fin s) := fun n ω ↦ θ_hat_fn n (S_Q n ω)
  have hind : iIndepFun Y Q :=
    iIndepFun_infinitePi fun _ ↦ TauCeti.Probability.measurable_multinomialToEuclidean
  have h_eval :
      ∀ i, HasLaw (fun ω : ℕ → ι → ℕ ↦ ω i) (TauCeti.Probability.multinomialMeasure 1 p₀) Q :=
    fun i ↦ ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval _ i⟩
  have hY : ∀ i, HasLaw (Y i)
      (Measure.map TauCeti.Probability.multinomialToEuclidean
        (TauCeti.Probability.multinomialMeasure 1 p₀)) Q :=
    fun i ↦ (HasLaw.mk TauCeti.Probability.measurable_multinomialToEuclidean.aemeasurable
      rfl).comp (h_eval i)
  have hS_law : ∀ n, HasLaw (S_Q n) (TauCeti.Probability.multinomialMeasure n p₀) Q :=
    hasLaw_sum_multinomialMeasure_one_fintype p₀ (iIndepFun_infinitePi fun _ ↦ measurable_id)
      h_eval
  have hmS : ∀ n, AEMeasurable (S_Q n) Q := fun n ↦
    (Finset.measurable_sum _ fun k _ ↦ measurable_pi_apply k).aemeasurable
  have hp_meas : ∀ n, AEMeasurable (fun ω ↦ p (θ_hat n ω)) Q := by
    intro n
    have hpf : Measurable (fun c : ι → ℕ ↦ p (θ_hat_fn n c)) :=
      fun t _ ↦ (Set.to_countable _).measurableSet
    exact hpf.comp_aemeasurable (hmS n)
  have hcons_Q : AllOfStatistics.Ch06.IsWeaklyConsistent Q θ_hat θ₀ := by
    rw [AllOfStatistics.Ch06.IsWeaklyConsistent, tendstoInMeasure_iff_dist]
    intro ε hε
    have hcons_enn : Tendsto (fun (n : ℕ) ↦ (P n) {ω | ε ≤ dist (θ_hat_fn n (N n ω)) θ₀})
        Filter.atTop (𝓝 (0 : ENNReal)) := by
      have hof := (ENNReal.continuous_ofReal.tendsto 0).comp (hcons ε hε)
      rw [ENNReal.ofReal_zero] at hof
      refine hof.congr fun n ↦ ?_
      dsimp only [Function.comp_apply]
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    refine hcons_enn.congr fun n ↦ ?_
    have hBm : MeasurableSet {c : ι → ℕ | ε ≤ dist (θ_hat_fn n c) θ₀} :=
      (Set.to_countable _).measurableSet
    have hpre1 : {ω | ε ≤ dist (θ_hat_fn n (N n ω)) θ₀} =
        N n ⁻¹' {c | ε ≤ dist (θ_hat_fn n c) θ₀} := rfl
    have hpre2 : {ω | ε ≤ dist (θ_hat n ω) θ₀} =
        S_Q n ⁻¹' {c | ε ≤ dist (θ_hat_fn n c) θ₀} := rfl
    rw [hpre1, hpre2, ← Measure.map_apply_of_aemeasurable (hN n).aemeasurable hBm,
      ← Measure.map_apply_of_aemeasurable (hmS n) hBm, (hN n).map_eq, (hS_law n).map_eq]
  have hscore_Q : Tendsto (fun (n : ℕ) ↦ Q {ω | ∃ v : EuclideanSpace ℝ (Fin s),
      ∑ j : ι, ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Y i ω).ofLp j / (p (θ_hat n ω)).ofLp j *
        (J_fn (θ_hat n ω) v).ofLp j ≠ 0}) Filter.atTop (𝓝 0) := by
    refine hscore_eq.congr fun n ↦ ?_
    let R : Set (ι → ℕ) := {c | ∃ v : EuclideanSpace ℝ (Fin s),
      ∑ j : ι, (((c j : ℕ) : ℝ) / (n : ℝ)) / (p (θ_hat_fn n c)).ofLp j *
        (J_fn (θ_hat_fn n c) v).ofLp j ≠ 0}
    have hRm : MeasurableSet R := (Set.to_countable R).measurableSet
    have hpre1 : {ω | ∃ v : EuclideanSpace ℝ (Fin s),
        ∑ j : ι, (((N n ω j : ℕ) : ℝ) / (n : ℝ)) / (p (θ_hat_fn n (N n ω))).ofLp j *
          (J_fn (θ_hat_fn n (N n ω)) v).ofLp j ≠ 0} = N n ⁻¹' R := rfl
    have hpre2 : {ω | ∃ v : EuclideanSpace ℝ (Fin s),
        ∑ j : ι, ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Y i ω).ofLp j / (p (θ_hat n ω)).ofLp j *
          (J_fn (θ_hat n ω) v).ofLp j ≠ 0} = S_Q n ⁻¹' R := by
      ext ω
      simp [R, S_Q, Y, θ_hat, TauCeti.Probability.multinomialToEuclidean_apply, div_eq_inv_mul]
    rw [hpre1, hpre2, ← Measure.map_apply_of_aemeasurable (hN n).aemeasurable hRm,
      ← Measure.map_apply_of_aemeasurable (hmS n) hRm, (hN n).map_eq, (hS_law n).map_eq]
  exact ⟨hind, hY, hS_law, hmS, hp_meas, hcons_Q, hscore_Q⟩

/-- **`HasLaw (multinomialMeasure n p₀)` Bridge for Composite Pearson's Goodness-of-Fit**
(Wasserman, Theorem 10.29): given indexed count vectors `N n : Ωn n → ι → ℕ` each having law
`multinomialMeasure n p₀` and estimator maps `θ_hat_fn n : (ι → ℕ) → EuclideanSpace ℝ (Fin s)`,
the composite Pearson statistic converges in distribution to `χ²_{k - 1 - s}`. -/
theorem pearsonGoF_composite_tendstoInDistribution_of_hasLaw
    {Ωn : ℕ → Type*} [∀ n, MeasurableSpace (Ωn n)]
    {P : ∀ n, Measure (Ωn n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {ι : Type*} [Fintype ι] {s : ℕ}
    (p₀ : Convexity.StdSimplex NNReal ι) (hp₀ : ∀ j, 0 < p₀.weights j)
    (p : EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ ι)
    {θ₀ : EuclideanSpace ℝ (Fin s)} (hp₀_eq : ∀ j, (p θ₀).ofLp j = (p₀.weights j : ℝ))
    (hp_sum : ∀ θ, ∑ j : ι, (p θ).ofLp j = 1)
    {J_fn : EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin s) →L[ℝ] EuclideanSpace ℝ ι}
    (hp_deriv : ∃ r₀ > 0, ∀ θ ∈ Metric.ball θ₀ r₀, HasFDerivAt p (J_fn θ) θ)
    (hJ_cont : ContinuousAt J_fn θ₀) (hJ_inj : Function.Injective (J_fn θ₀))
    {N : ∀ n, Ωn n → ι → ℕ}
    (hN : ∀ n, HasLaw (N n) (TauCeti.Probability.multinomialMeasure n p₀) (P n))
    (θ_hat_fn : ℕ → (ι → ℕ) → EuclideanSpace ℝ (Fin s))
    (hcons : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun (n : ℕ) ↦ (P n).real {ω | ε ≤ dist (θ_hat_fn n (N n ω)) θ₀})
        Filter.atTop (𝓝 0))
    (hscore_eq : Tendsto (fun (n : ℕ) ↦ (P n) {ω | ∃ v : EuclideanSpace ℝ (Fin s),
      ∑ j : ι, (((N n ω j : ℕ) : ℝ) / (n : ℝ)) / (p (θ_hat_fn n (N n ω))).ofLp j *
        (J_fn (θ_hat_fn n (N n ω)) v).ofLp j ≠ 0}) Filter.atTop (𝓝 0))
    {W : Ω' → ℝ}
    (hW : HasLaw W (TauCeti.Probability.chiSquaredMeasure (Fintype.card ι - 1 - s : ℕ)) μ') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ pearsonGoFStat (n : ℝ) (fun j ↦ ((N n ω j : ℕ) : ℝ))
        (fun j ↦ (p (θ_hat_fn n (N n ω))).ofLp j)) Filter.atTop W P μ' := by
  have : IsProbabilityMeasure (TauCeti.Probability.multinomialMeasure 1 p₀) :=
    TauCeti.Probability.isProbabilityMeasure_multinomialMeasure 1 p₀
  let Q := Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.multinomialMeasure 1 p₀)
  have hQ_prob : IsProbabilityMeasure Q := inferInstance
  let Y : ℕ → (ℕ → ι → ℕ) → EuclideanSpace ℝ ι :=
    fun i ω ↦ TauCeti.Probability.multinomialToEuclidean (ω i)
  let S_Q : ℕ → (ℕ → ι → ℕ) → ι → ℕ := fun n ω ↦ ∑ k ∈ Finset.range n, ω k
  let θ_hat : ℕ → (ℕ → ι → ℕ) → EuclideanSpace ℝ (Fin s) := fun n ω ↦ θ_hat_fn n (S_Q n ω)
  obtain ⟨hind, hY, hS_law, hmS, hp_meas, hcons_Q, hscore_Q⟩ :=
    pearsonGoF_composite_coupling_aux p₀ p hN θ_hat_fn hcons hscore_eq
  have hQ_dist := pearsonGoF_composite_tendstoInDistribution p₀ hp₀ p hp₀_eq hp_sum hp_deriv
    hJ_cont hJ_inj hind hY hp_meas hcons_Q hscore_Q hW
  let g : ℕ → (ι → ℕ) → ℝ := fun n c ↦
    pearsonGoFStat (n : ℝ) (fun j ↦ ((c j : ℕ) : ℝ)) (fun j ↦ (p (θ_hat_fn n c)).ofLp j)
  have hg_m : ∀ n, Measurable (g n) := fun n t _ ↦ (Set.to_countable _).measurableSet
  have hS_eq : ∀ (n : ℕ) ω,
      pearsonGoFStat (n : ℝ) (fun j ↦ (∑ k ∈ Finset.range n, Y k ω).ofLp j)
        (fun j ↦ (p (θ_hat n ω)).ofLp j) = g n (S_Q n ω) := by
    intro n ω
    have hcounts : (fun j ↦ (∑ k ∈ Finset.range n, Y k ω).ofLp j) =
        fun j ↦ ((S_Q n ω j : ℕ) : ℝ) := by
      funext j
      simp [S_Q, Y, TauCeti.Probability.multinomialToEuclidean_apply]
    dsimp only [g, θ_hat]
    rw [hcounts]
  refine ⟨fun n ↦ (hg_m n).comp_aemeasurable (hN n).aemeasurable, hQ_dist.aemeasurable_limit, ?_⟩
  refine hQ_dist.tendsto.congr fun n ↦ ?_
  have hmap_eq : Measure.map (fun ω ↦ pearsonGoFStat (n : ℝ)
      (fun j ↦ (∑ k ∈ Finset.range n, Y k ω).ofLp j) (fun j ↦ (p (θ_hat n ω)).ofLp j)) Q =
      Measure.map (fun ω ↦ pearsonGoFStat (n : ℝ) (fun j ↦ ((N n ω j : ℕ) : ℝ))
        (fun j ↦ (p (θ_hat_fn n (N n ω))).ofLp j)) (P n) := by
    have hcong : Measure.map (fun ω ↦ pearsonGoFStat (n : ℝ)
        (fun j ↦ (∑ k ∈ Finset.range n, Y k ω).ofLp j) (fun j ↦ (p (θ_hat n ω)).ofLp j)) Q =
        Measure.map (fun ω ↦ g n (S_Q n ω)) Q := by
      congr 1
      exact funext (hS_eq n)
    rw [hcong]
    change Measure.map (g n ∘ S_Q n) Q = Measure.map (g n ∘ N n) (P n)
    rw [← AEMeasurable.map_map_of_aemeasurable (hg_m n).aemeasurable (hmS n),
      ← AEMeasurable.map_map_of_aemeasurable (hg_m n).aemeasurable (hN n).aemeasurable,
      (hS_law n).map_eq, (hN n).map_eq]
  exact Subtype.ext hmap_eq

/-- **`HasLaw (multinomialMeasure n p₀)` Asymptotic Size for Composite Pearson's Goodness-of-Fit**
(Wasserman, Theorem 10.29): given indexed count vectors `N n` with `HasLaw (N n)
(multinomialMeasure n p₀) (P n)`, the composite Pearson test has asymptotic size `α`. -/
theorem pearsonGoF_composite_test_asymptotic_size_of_hasLaw
    {Ωn : ℕ → Type*} [∀ n, MeasurableSpace (Ωn n)]
    {P : ∀ n, Measure (Ωn n)} [∀ n, IsProbabilityMeasure (P n)]
    {ι : Type*} [Fintype ι] {s : ℕ} (hrank : s + 1 < Fintype.card ι)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (p₀ : Convexity.StdSimplex NNReal ι) (hp₀ : ∀ j, 0 < p₀.weights j)
    (p : EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ ι)
    {θ₀ : EuclideanSpace ℝ (Fin s)} (hp₀_eq : ∀ j, (p θ₀).ofLp j = (p₀.weights j : ℝ))
    (hp_sum : ∀ θ, ∑ j : ι, (p θ).ofLp j = 1)
    {J_fn : EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin s) →L[ℝ] EuclideanSpace ℝ ι}
    (hp_deriv : ∃ r₀ > 0, ∀ θ ∈ Metric.ball θ₀ r₀, HasFDerivAt p (J_fn θ) θ)
    (hJ_cont : ContinuousAt J_fn θ₀) (hJ_inj : Function.Injective (J_fn θ₀))
    {N : ∀ n, Ωn n → ι → ℕ}
    (hN : ∀ n, HasLaw (N n) (TauCeti.Probability.multinomialMeasure n p₀) (P n))
    (θ_hat_fn : ℕ → (ι → ℕ) → EuclideanSpace ℝ (Fin s))
    (hcons : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun (n : ℕ) ↦ (P n).real {ω | ε ≤ dist (θ_hat_fn n (N n ω)) θ₀})
        Filter.atTop (𝓝 0))
    (hscore_eq : Tendsto (fun (n : ℕ) ↦ (P n) {ω | ∃ v : EuclideanSpace ℝ (Fin s),
      ∑ j : ι, (((N n ω j : ℕ) : ℝ) / (n : ℝ)) / (p (θ_hat_fn n (N n ω))).ofLp j *
        (J_fn (θ_hat_fn n (N n ω)) v).ofLp j ≠ 0}) Filter.atTop (𝓝 0)) :
    Tendsto (fun (n : ℕ) ↦ (P n).real (pearsonGoFCompositeRejectionRegion s (n : ℝ)
      (fun ω j ↦ ((N n ω j : ℕ) : ℝ)) (fun ω j ↦ (p (θ_hat_fn n (N n ω))).ofLp j) α))
      Filter.atTop (𝓝 α) := by
  have : IsProbabilityMeasure (TauCeti.Probability.multinomialMeasure 1 p₀) :=
    TauCeti.Probability.isProbabilityMeasure_multinomialMeasure 1 p₀
  let Q := Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.multinomialMeasure 1 p₀)
  have hQ_prob : IsProbabilityMeasure Q := inferInstance
  let Y : ℕ → (ℕ → ι → ℕ) → EuclideanSpace ℝ ι :=
    fun i ω ↦ TauCeti.Probability.multinomialToEuclidean (ω i)
  let S_Q : ℕ → (ℕ → ι → ℕ) → ι → ℕ := fun n ω ↦ ∑ k ∈ Finset.range n, ω k
  let θ_hat : ℕ → (ℕ → ι → ℕ) → EuclideanSpace ℝ (Fin s) := fun n ω ↦ θ_hat_fn n (S_Q n ω)
  obtain ⟨hind, hY, hS_law, hmS, hp_meas, hcons_Q, hscore_Q⟩ :=
    pearsonGoF_composite_coupling_aux p₀ p hN θ_hat_fn hcons hscore_eq
  have hQ_lim := pearsonGoF_composite_test_asymptotic_size hrank hα p₀ hp₀ p hp₀_eq hp_sum
    hp_deriv hJ_cont hJ_inj hind hY hp_meas hcons_Q hscore_Q
  refine hQ_lim.congr fun n ↦ ?_
  let R : Set (ι → ℕ) := {c |
    chiSquaredQuantile (Fintype.card ι - 1 - s : ℕ) (1 - α) <
      pearsonGoFStat (n : ℝ) (fun j ↦ ((c j : ℕ) : ℝ)) (fun j ↦ (p (θ_hat_fn n c)).ofLp j)}
  have hRm : MeasurableSet R := (Set.to_countable R).measurableSet
  have hleft : pearsonGoFCompositeRejectionRegion s (n : ℝ)
      (fun ω j ↦ (∑ k ∈ Finset.range n, Y k ω).ofLp j) (fun ω j ↦ (p (θ_hat n ω)).ofLp j) α =
      S_Q n ⁻¹' R := by
    ext ω
    simp [pearsonGoFCompositeRejectionRegion, R, S_Q, Y, θ_hat,
      TauCeti.Probability.multinomialToEuclidean_apply]
  have hright : pearsonGoFCompositeRejectionRegion s (n : ℝ)
      (fun ω j ↦ ((N n ω j : ℕ) : ℝ)) (fun ω j ↦ (p (θ_hat_fn n (N n ω))).ofLp j) α =
      N n ⁻¹' R := rfl
  rw [hleft, hright, measureReal_def, measureReal_def,
    ← Measure.map_apply_of_aemeasurable (hmS n) hRm,
    ← Measure.map_apply_of_aemeasurable (hN n).aemeasurable hRm,
    (hS_law n).map_eq, (hN n).map_eq]

end CompositePearsonGoodnessOfFit

section TestingAndBYExtensions

/-! ### Statistical Tests, Asymptotic Wald Size/Power, p-Values, and Benjamini–Yekutieli
(Refs 10.1, 10.4, 10.6, 10.11–10.13, 10.26) -/

/-- **Statistical Test Predicate** (Wasserman, Definition 10.1):
re-export of `TauCeti.IsStatisticalTest`. -/
abbrev IsStatisticalTest {X : Type*} [MeasurableSpace X] (φ : X → ℝ) : Prop :=
  TauCeti.IsStatisticalTest φ

/-- **Power Function of a Test** (Wasserman, Definition 10.1):
`β(θ) = ∫ φ dP_θ`, re-export of `TauCeti.testPower`. -/
noncomputable abbrev testPower {Θ X : Type*} [MeasurableSpace X] (P : Θ → Measure X) (φ : X → ℝ)
    (θ : Θ) : ℝ :=
  TauCeti.testPower P φ θ

/-- **Level-`α` Test Predicate** (Wasserman, Definition 10.1):
re-export of `TauCeti.HasTestLevel`. -/
abbrev HasTestLevel {Θ X : Type*} [MeasurableSpace X] (P : Θ → Measure X)
    (H₀ : Set Θ) (α : ℝ) (φ : X → ℝ) : Prop :=
  TauCeti.HasTestLevel P H₀ α φ

/-- **Characterization of Level-`α` Tests via Test Size** (Wasserman, Definition 10.1):
when the null hypothesis `H₀` is nonempty and every `P θ` is a probability measure, `φ` has level
`α` for `H₀` if and only if `φ` is a valid randomized test with `testSize P H₀ φ ≤ α`. -/
theorem hasTestLevel_iff_testSize_le {Θ X : Type*} [MeasurableSpace X]
    {P : Θ → Measure X} [∀ θ, IsProbabilityMeasure (P θ)]
    {H₀ : Set Θ} (hH₀ : H₀.Nonempty) {α : ℝ} {φ : X → ℝ} :
    HasTestLevel P H₀ α φ ↔ IsStatisticalTest φ ∧ testSize P H₀ φ ≤ α := by
  rw [HasTestLevel, TauCeti.hasTestLevel_iff, testSize]
  constructor
  · rintro ⟨hφ, hle⟩
    refine ⟨hφ, ?_⟩
    have : Nonempty H₀ := hH₀.to_subtype
    exact ciSup_le fun θ ↦ hle θ.val θ.property
  · rintro ⟨hφ, hsup⟩
    refine ⟨hφ, fun θ hθ ↦ ?_⟩
    have hbdd : BddAbove (Set.range fun t : H₀ ↦ TauCeti.testPower P φ t.val) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨t, rfl⟩
      dsimp only
      rw [TauCeti.testPower_def]
      exact (hφ.integral_mem_Icc (P t.val)).2
    exact (le_ciSup hbdd ⟨θ, hθ⟩).trans hsup

/-- **Indexed-Space Asymptotic Size of the Wald Test** (Wasserman, Theorem 10.4):
on sample-size-indexed probability spaces `(X n, P n)`, if `θ_hat` is asymptotically Normal
around `θ₀` with standard error `se` and `α ∈ (0, 1)`, the rejection probability converges
to `α`. -/
theorem waldTest_asymptotic_size_indexed {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    {P : ∀ n, Measure (X n)} [∀ n, IsProbabilityMeasure (P n)]
    {θ_hat se : ∀ n, X n → ℝ} {θ₀ α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hnorm : AllOfStatistics.Ch06.IsAsymptoticallyNormalIndexed P θ_hat se θ₀) :
    Tendsto (fun n ↦ (P n).real (waldRejectionRegion (θ_hat n) (se n) θ₀ α))
      Filter.atTop (𝓝 α) := by
  let z := AllOfStatistics.Ch06.normalQuantile (1 - α / 2)
  have hz_pos : 0 < z :=
    AllOfStatistics.Ch06.normalQuantile_pos (by linarith [hα.2]) (by linarith [hα.1])
  have hfront : gaussianReal 0 1 (frontier (Set.Icc (-z) z)ᶜ) = 0 :=
    gaussianReal_frontier_compl_Icc_eq_zero (by linarith)
  have hlim := AllOfStatistics.Ch06.tendsto_measureReal_of_null_frontier_gaussianReal
    (X := X) (μ := P) hnorm measurableSet_Icc.compl hfront
  rw [measureReal_gaussianReal_compl_Icc_quantile hα] at hlim
  refine hlim.congr fun n ↦ ?_
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq, ← setOf_lt_abs_eq_compl_Icc, waldRejectionRegion, waldStat, z]

/-- **Indexed-Space Slutsky Asymptotic Size of the Wald Test** (Wasserman, Theorem 10.4):
given asymptotic normality with standard error `se > 0` and consistent estimated standard error
ratio `se_hat n / se n →^P 1`, the plug-in Wald test has asymptotic size `α`. -/
theorem waldTest_asymptotic_size_indexed_of_slutsky {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    {P : ∀ n, Measure (X n)} [∀ n, IsProbabilityMeasure (P n)]
    {θ_hat se se_hat : ∀ n, X n → ℝ} {θ₀ α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hnorm : AllOfStatistics.Ch06.IsAsymptoticallyNormalIndexed P θ_hat se θ₀)
    (hse_pos : ∀ n x, 0 < se n x) (hse_meas : ∀ n, AEMeasurable (se n) (P n))
    (hse_hat_meas : ∀ n, AEMeasurable (se_hat n) (P n))
    (hratio : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {x | ε ≤ dist (se_hat n x / se n x) 1})
        Filter.atTop (𝓝 0)) :
    Tendsto (fun n ↦ (P n).real (waldRejectionRegion (θ_hat n) (se_hat n) θ₀ α))
      Filter.atTop (𝓝 α) :=
  waldTest_asymptotic_size_indexed hα
    (AllOfStatistics.Ch06.isAsymptoticallyNormalIndexed_of_slutsky hnorm hse_pos hse_meas
      hse_hat_meas hratio)

/-- **Fixed-Space Slutsky Asymptotic Size of the Wald Test** (Wasserman, Theorem 10.4):
given `(θ_hat n - θ₀) / se n →ᵈ N(0, 1)` and `se_hat n / se n →^P 1`, the plug-in Wald test
has asymptotic size `α`. -/
theorem waldTest_asymptotic_size_of_slutsky {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {θ_hat se se_hat : ℕ → Ω → ℝ} {θ₀ α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hnorm : AllOfStatistics.Ch06.IsAsymptoticallyNormal μ θ_hat se θ₀)
    (hse_pos : ∀ n ω, 0 < se n ω) (hse_meas : ∀ n, AEMeasurable (se n) μ)
    (hse_hat_meas : ∀ n, AEMeasurable (se_hat n) μ)
    (hratio : TendstoInMeasure μ (fun n ω ↦ se_hat n ω / se n ω) Filter.atTop (fun _ ↦ (1 : ℝ))) :
    Tendsto (fun n ↦ μ.real (waldRejectionRegion (θ_hat n) (se_hat n) θ₀ α))
      Filter.atTop (𝓝 α) :=
  waldTest_asymptotic_size hα
    (AllOfStatistics.Ch06.isAsymptoticallyNormal_of_slutsky hnorm hse_pos hse_meas
      hse_hat_meas hratio)

/-- **Asymptotic Local Power of the Wald Test** (Wasserman, Theorem 10.6):
when `(θ_hat n - θ_star n) / se n →ᵈ N(0, 1)` and the standardized drift
`(θ_star n - θ₀) / se n →^P δ`, the Wald rejection probability converges to
`1 - Φ(-δ + z_{α/2}) + Φ(-δ - z_{α/2})`. -/
theorem waldTest_asymptotic_power_local {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {θ_hat se : ℕ → Ω → ℝ} {θ_star : ℕ → ℝ} {θ₀ δ α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (_hse_pos : ∀ n ω, 0 < se n ω)
    (hse_meas : ∀ n, AEMeasurable (se n) μ)
    (hnorm : TendstoInDistribution (fun n ω ↦ (θ_hat n ω - θ_star n) / se n ω)
      Filter.atTop (id : ℝ → ℝ) (fun _ ↦ μ) (gaussianReal 0 1))
    (hdrift : TendstoInMeasure μ (fun n ω ↦ (θ_star n - θ₀) / se n ω) Filter.atTop
      (fun _ ↦ δ)) :
    Tendsto (fun n ↦ μ.real (waldRejectionRegion (θ_hat n) (se n) θ₀ α)) Filter.atTop
      (𝓝 (1 - cdf (gaussianReal 0 1) (-δ + AllOfStatistics.Ch06.normalQuantile (1 - α / 2)) +
        cdf (gaussianReal 0 1) (-δ - AllOfStatistics.Ch06.normalQuantile (1 - α / 2)))) := by
  let z := AllOfStatistics.Ch06.normalQuantile (1 - α / 2)
  have hz_pos : 0 < z :=
    AllOfStatistics.Ch06.normalQuantile_pos (by linarith [hα.2]) (by linarith [hα.1])
  have hdrift0 : TendstoInMeasure μ (fun n ω ↦ (θ_star n - θ₀) / se n ω - δ)
      Filter.atTop (fun _ ↦ (0 : ℝ)) := by
    rw [tendstoInMeasure_iff_dist] at hdrift ⊢
    intro ε hε
    simpa [Real.dist_eq] using hdrift ε hε
  have hdrift_meas : ∀ n, AEMeasurable (fun ω ↦ (θ_star n - θ₀) / se n ω - δ) μ := fun n ↦
    (aemeasurable_const.div (hse_meas n)).sub aemeasurable_const
  have hadd := AllOfStatistics.Ch05.slutsky_add hnorm hdrift0 hdrift_meas
  have hshift : TendstoInDistribution (fun n ω ↦ (θ_hat n ω - θ₀) / se n ω - δ)
      Filter.atTop (id : ℝ → ℝ) (fun _ ↦ μ) (gaussianReal 0 1) := by
    refine hadd.congr (fun n ↦ ae_of_all _ fun ω ↦ ?_)
      (EventuallyEq.of_eq (funext fun x ↦ add_zero x))
    rw [← add_sub_assoc, ← add_div, sub_add_sub_cancel]
  have hfront : gaussianReal 0 1 (frontier (Set.Icc (-δ - z) (-δ + z))ᶜ) = 0 :=
    gaussianReal_frontier_compl_Icc_eq_zero (by linarith)
  have hlim := AllOfStatistics.Ch06.tendsto_measureReal_of_null_frontier_gaussianReal
    (X := fun _ ↦ Ω) (μ := fun _ ↦ μ) hshift measurableSet_Icc.compl hfront
  have hmass :
      (gaussianReal 0 1).real (Set.Icc (-δ - z) (-δ + z))ᶜ =
        1 - cdf (gaussianReal 0 1) (-δ + z) + cdf (gaussianReal 0 1) (-δ - z) := by
    rw [probReal_compl_eq measurableSet_Icc,
      TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one 0 one_ne_zero
        (by linarith : -δ - z ≤ -δ + z) Ioo_subset_Icc_self Subset.rfl]
    simp only [sub_zero, NNReal.coe_one, Real.sqrt_one, div_one]
    ring
  rw [hmass] at hlim
  refine hlim.congr fun n ↦ ?_
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_Icc, waldRejectionRegion, waldStat, z]
  rw [← not_le (a := |((θ_hat n ω - θ₀) / se n ω)|), not_iff_not, abs_le]
  constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- **Consistency of the Wald Test** (Wasserman, Theorem 10.6):
under any alternative `θ_star ≠ θ₀`, if `θ_hat` is asymptotically Normal around `θ_star` with
standard error `se > 0` converging to `0` in probability, then the rejection probability under
`θ_star` converges to `1`. -/
theorem waldTest_consistent {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {θ_hat se : ℕ → Ω → ℝ} {θ_star θ₀ α : ℝ}
    (hne : θ_star ≠ θ₀) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hse_pos : ∀ n ω, 0 < se n ω)
    (hse_zero : TendstoInMeasure μ se Filter.atTop (fun _ ↦ (0 : ℝ)))
    (hnorm : AllOfStatistics.Ch06.IsAsymptoticallyNormal μ θ_hat se θ_star) :
    Tendsto (fun n ↦ μ.real (waldRejectionRegion (θ_hat n) (se n) θ₀ α))
      Filter.atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let z := AllOfStatistics.Ch06.normalQuantile (1 - α / 2)
  have hz_pos : 0 < z :=
    AllOfStatistics.Ch06.normalQuantile_pos (by linarith [hα.2]) (by linarith [hα.1])
  let β : ℝ := min (ε / 3) (1 / 2)
  have hβ_pos : 0 < β := lt_min (by positivity) (by norm_num)
  have hβ_lt_half : β < ε / 2 := (min_le_left _ _).trans_lt (by linarith)
  have hβ_mem : β ∈ Set.Ioo (0 : ℝ) 1 := ⟨hβ_pos, (min_le_right _ _).trans_lt (by norm_num)⟩
  let M : ℝ := AllOfStatistics.Ch06.normalQuantile (1 - β / 2)
  have hM_pos : 0 < M :=
    AllOfStatistics.Ch06.normalQuantile_pos (by linarith [hβ_mem.2]) (by linarith [hβ_mem.1])
  have hfront : gaussianReal 0 1 (frontier (Set.Icc (-M) M)ᶜ) = 0 :=
    gaussianReal_frontier_compl_Icc_eq_zero (by linarith)
  have hlimM := AllOfStatistics.Ch06.tendsto_measureReal_of_null_frontier_gaussianReal
    (X := fun _ ↦ Ω) (μ := fun _ ↦ μ) hnorm measurableSet_Icc.compl hfront
  rw [measureReal_gaussianReal_compl_Icc_quantile hβ_mem] at hlimM
  have hev1 : ∀ᶠ n in Filter.atTop,
      μ.real {ω | M < |(θ_hat n ω - θ_star) / se n ω|} < ε / 2 := by
    have hlim' : Tendsto (fun n ↦ μ.real {ω | M < |(θ_hat n ω - θ_star) / se n ω|})
        Filter.atTop (𝓝 β) := by
      refine hlimM.congr fun n ↦ ?_
      congr 1
      ext ω
      simp only [Set.mem_ofPred_eq, ← setOf_lt_abs_eq_compl_Icc]
    exact hlim'.eventually_lt_const hβ_lt_half
  let d : ℝ := |θ_star - θ₀|
  have hd_pos : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hne)
  let η : ℝ := d / (M + z + 1)
  have hη_pos : 0 < η := by positivity
  have hse_tend :=
    (MeasureTheory.tendstoInMeasure_iff_measureReal_dist.mp hse_zero) η hη_pos
  have hev2 : ∀ᶠ n in Filter.atTop, μ.real {ω | η ≤ se n ω} < ε / 2 := by
    have hlt := hse_tend.eventually_lt_const (by positivity : (0 : ℝ) < ε / 2)
    filter_upwards [hlt] with n hn
    refine (measureReal_mono fun ω hω ↦ ?_).trans_lt hn
    simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero] at hω ⊢
    rwa [abs_of_pos (hse_pos n ω)]
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hev1.and hev2)
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hn1, hn2⟩ := hN n hn
  let R := waldRejectionRegion (θ_hat n) (se n) θ₀ α
  let B₁ : Set Ω := {ω | M < |(θ_hat n ω - θ_star) / se n ω|}
  let B₂ : Set Ω := {ω | η ≤ se n ω}
  have hsub : Rᶜ ⊆ B₁ ∪ B₂ := by
    intro ω hω
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    have hbdM : |(θ_hat n ω - θ_star) / se n ω| ≤ M := not_lt.mp hnot.1
    have hse_lt : se n ω < η := not_le.mp hnot.2
    have hse_ω : 0 < se n ω := hse_pos n ω
    have hratio : M + z + 1 < d / se n ω := by
      rw [lt_div_iff₀ hse_ω]
      have h' : se n ω * (M + z + 1) < η * (M + z + 1) :=
        mul_lt_mul_of_pos_right hse_lt (by positivity)
      have hη_eq : η * (M + z + 1) = d := div_mul_cancel₀ d (by positivity)
      linarith
    have htri : d / se n ω ≤ |waldStat (θ_hat n ω) (se n ω) θ₀| + M := by
      have hd_eq : d / se n ω = |(θ_star - θ₀) / se n ω| := by
        rw [abs_div, abs_of_pos hse_ω]
      have hdiff : (θ_star - θ₀) / se n ω =
          waldStat (θ_hat n ω) (se n ω) θ₀ - (θ_hat n ω - θ_star) / se n ω := by
        simp only [waldStat]
        rw [← sub_div]
        ring
      calc d / se n ω
          = |waldStat (θ_hat n ω) (se n ω) θ₀ - (θ_hat n ω - θ_star) / se n ω| := by
              rw [hd_eq, hdiff]
        _ ≤ |waldStat (θ_hat n ω) (se n ω) θ₀| + |(θ_hat n ω - θ_star) / se n ω| :=
              abs_sub _ _
        _ ≤ |waldStat (θ_hat n ω) (se n ω) θ₀| + M := add_le_add le_rfl hbdM
    have hmem : ω ∈ R := by
      change z < |waldStat (θ_hat n ω) (se n ω) θ₀|
      linarith
    exact hω hmem
  have hrc : μ.real Rᶜ < ε := calc
    μ.real Rᶜ ≤ μ.real (B₁ ∪ B₂) := measureReal_mono hsub
    _ ≤ μ.real B₁ + μ.real B₂ := measureReal_union_le B₁ B₂
    _ < ε / 2 + ε / 2 := add_lt_add hn1 hn2
    _ = ε := add_halves ε
  have huniv : 1 ≤ μ.real R + μ.real Rᶜ := by
    calc (1 : ℝ) = μ.real (Set.univ : Set Ω) := probReal_univ.symm
      _ = μ.real (R ∪ Rᶜ) := by rw [Set.union_compl_self]
      _ ≤ μ.real R + μ.real Rᶜ := measureReal_union_le R Rᶜ
  have hle1 : μ.real R ≤ 1 := measureReal_le_one
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle1)]
  linarith

/-- **Indexed-Space Asymptotic Local Power of the Wald Test** (Wasserman, Theorem 10.6):
across varying sample spaces `(X n, P n)`, when `(θ_hat n - θ_star n) / se n →ᵈ N(0, 1)` and
`(θ_star n - θ₀) / se n →^P δ`, the Wald rejection probability converges to
`1 - Φ(-δ + z_{α/2}) + Φ(-δ - z_{α/2})`. -/
theorem waldTest_asymptotic_power_local_indexed {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    {P : ∀ n, Measure (X n)} [∀ n, IsProbabilityMeasure (P n)]
    {θ_hat se : ∀ n, X n → ℝ} {θ_star : ℕ → ℝ} {θ₀ δ α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hse_meas : ∀ n, AEMeasurable (se n) (P n))
    (hnorm : TendstoInDistribution (fun n x ↦ (θ_hat n x - θ_star n) / se n x)
      Filter.atTop (id : ℝ → ℝ) P (gaussianReal 0 1))
    (hdrift : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {x | ε ≤ dist ((θ_star n - θ₀) / se n x) δ})
        Filter.atTop (𝓝 0)) :
    Tendsto (fun n ↦ (P n).real (waldRejectionRegion (θ_hat n) (se n) θ₀ α)) Filter.atTop
      (𝓝 (1 - cdf (gaussianReal 0 1) (-δ + AllOfStatistics.Ch06.normalQuantile (1 - α / 2)) +
        cdf (gaussianReal 0 1) (-δ - AllOfStatistics.Ch06.normalQuantile (1 - α / 2)))) := by
  let z := AllOfStatistics.Ch06.normalQuantile (1 - α / 2)
  have hz_pos : 0 < z :=
    AllOfStatistics.Ch06.normalQuantile_pos (by linarith [hα.2]) (by linarith [hα.1])
  let B : ∀ n, X n → ℝ := fun n x ↦ (θ_hat n x - θ₀) / se n x - δ
  have hB_meas : ∀ n, AEMeasurable (B n) (P n) := by
    intro n
    have h_eq : B n = fun x ↦ (θ_hat n x - θ_star n) / se n x +
        ((θ_star n - θ₀) / se n x - δ) := by
      ext x
      simp only [B]
      ring
    rw [h_eq]
    exact (hnorm.forall_aemeasurable n).add
      ((aemeasurable_const.div (hse_meas n)).sub aemeasurable_const)
  have hsub : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {x | ε ≤ ‖B n x - (θ_hat n x - θ_star n) / se n x‖})
        Filter.atTop (𝓝 0) := by
    intro ε hε
    refine (hdrift ε hε).congr fun n ↦ ?_
    congr 1
    ext x
    simp only [Set.mem_ofPred_eq, B, Real.norm_eq_abs, Real.dist_eq]
    rw [show ((θ_hat n x - θ₀) / se n x - δ) - (θ_hat n x - θ_star n) / se n x =
      (θ_star n - θ₀) / se n x - δ by ring]
  have hshift := AllOfStatistics.Ch06.tendstoInDistribution_of_sub_tendsto_zero_indexed
    hnorm hsub hB_meas
  have hfront : gaussianReal 0 1 (frontier (Set.Icc (-δ - z) (-δ + z))ᶜ) = 0 :=
    gaussianReal_frontier_compl_Icc_eq_zero (by linarith)
  have hlim := AllOfStatistics.Ch06.tendsto_measureReal_of_null_frontier_gaussianReal
    (X := X) (μ := P) hshift measurableSet_Icc.compl hfront
  have hmass :
      (gaussianReal 0 1).real (Set.Icc (-δ - z) (-δ + z))ᶜ =
        1 - cdf (gaussianReal 0 1) (-δ + z) + cdf (gaussianReal 0 1) (-δ - z) := by
    rw [probReal_compl_eq measurableSet_Icc,
      TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one 0 one_ne_zero
        (by linarith : -δ - z ≤ -δ + z) Ioo_subset_Icc_self Subset.rfl]
    simp only [sub_zero, NNReal.coe_one, Real.sqrt_one, div_one]
    ring
  rw [hmass] at hlim
  refine hlim.congr fun n ↦ ?_
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_Icc, waldRejectionRegion,
    waldStat, B, z]
  rw [← not_le (a := |((θ_hat n x - θ₀) / se n x)|), not_iff_not, abs_le]
  constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- **Indexed-Space Slutsky Asymptotic Local Power of the Wald Test** (Wasserman, Theorem 10.6):
given true standard error `se > 0` satisfying `(θ_hat n - θ_star n) / se n →ᵈ N(0, 1)`,
`(θ_star n - θ₀) / se n →^P δ`, and consistent estimated standard error ratio
`se_hat n / se n →^P 1`, the plug-in Wald test has local power
`1 - Φ(-δ + z_{α/2}) + Φ(-δ - z_{α/2})`. -/
theorem waldTest_asymptotic_power_local_indexed_of_slutsky {X : ℕ → Type*}
    [∀ n, MeasurableSpace (X n)] {P : ∀ n, Measure (X n)} [∀ n, IsProbabilityMeasure (P n)]
    {θ_hat se se_hat : ∀ n, X n → ℝ} {θ_star : ℕ → ℝ} {θ₀ δ α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hse_pos : ∀ n x, 0 < se n x) (hse_meas : ∀ n, AEMeasurable (se n) (P n))
    (hse_hat_meas : ∀ n, AEMeasurable (se_hat n) (P n))
    (hnorm : TendstoInDistribution (fun n x ↦ (θ_hat n x - θ_star n) / se n x)
      Filter.atTop (id : ℝ → ℝ) P (gaussianReal 0 1))
    (hdrift : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {x | ε ≤ dist ((θ_star n - θ₀) / se n x) δ})
        Filter.atTop (𝓝 0))
    (hratio : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {x | ε ≤ dist (se_hat n x / se n x) 1}) Filter.atTop (𝓝 0)) :
    Tendsto (fun n ↦ (P n).real (waldRejectionRegion (θ_hat n) (se_hat n) θ₀ α)) Filter.atTop
      (𝓝 (1 - cdf (gaussianReal 0 1) (-δ + AllOfStatistics.Ch06.normalQuantile (1 - α / 2)) +
        cdf (gaussianReal 0 1) (-δ - AllOfStatistics.Ch06.normalQuantile (1 - α / 2)))) := by
  have hnorm_an : AllOfStatistics.Ch06.IsAsymptoticallyNormalIndexed P
      (fun n x ↦ θ_hat n x - θ_star n) se 0 := by
    refine hnorm.congr (fun n ↦ ae_of_all _ fun x ↦ ?_) (EventuallyEq.of_eq rfl)
    dsimp only
    rw [sub_zero]
  have hnorm_hat0 := AllOfStatistics.Ch06.isAsymptoticallyNormalIndexed_of_slutsky
    hnorm_an hse_pos hse_meas hse_hat_meas hratio
  have hnorm_hat : TendstoInDistribution (fun n x ↦ (θ_hat n x - θ_star n) / se_hat n x)
      Filter.atTop (id : ℝ → ℝ) P (gaussianReal 0 1) := by
    refine hnorm_hat0.congr (fun n ↦ ae_of_all _ fun x ↦ ?_) (EventuallyEq.of_eq rfl)
    dsimp only
    rw [sub_zero]
  have hdrift_hat : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {x | ε ≤ dist ((θ_star n - θ₀) / se_hat n x) δ})
        Filter.atTop (𝓝 0) := by
    intro ε hε
    let η₁ : ℝ := min (1 / 2) (ε / (4 * (|δ| + 1)))
    have hη₁ : 0 < η₁ := lt_min (by positivity) (by positivity)
    have hη₂ : 0 < ε / 4 := by positivity
    have h_incl : ∀ n, {x | ε ≤ dist ((θ_star n - θ₀) / se_hat n x) δ} ⊆
        {x | η₁ ≤ dist (se_hat n x / se n x) 1} ∪
          {x | ε / 4 ≤ dist ((θ_star n - θ₀) / se n x) δ} := by
      intro n x hx
      change ε ≤ dist ((θ_star n - θ₀) / se_hat n x) δ at hx
      by_contra hnot
      rw [Set.mem_union, not_or] at hnot
      have hb : dist (se_hat n x / se n x) 1 < η₁ := lt_of_not_ge hnot.1
      have ha : dist ((θ_star n - θ₀) / se n x) δ < ε / 4 := lt_of_not_ge hnot.2
      have hb_half : dist (se_hat n x / se n x) 1 < 1 / 2 := hb.trans_le (min_le_left _ _)
      have hb_bd : dist (se_hat n x / se n x) 1 < ε / (4 * (|δ| + 1)) :=
        hb.trans_le (min_le_right _ _)
      rw [Real.dist_eq] at hb_half hb_bd ha hx
      have hse_ne : se n x ≠ 0 := (hse_pos n x).ne'
      have hb_pos : 1 / 2 < se_hat n x / se n x := by linarith [(abs_lt.1 hb_half).1]
      have hb_pos0 : 0 < se_hat n x / se n x := by linarith
      have hhat_ne : se_hat n x ≠ 0 := by
        intro h0
        rw [h0, zero_div] at hb_pos
        linarith
      have h_id : (θ_star n - θ₀) / se_hat n x - δ =
          (((θ_star n - θ₀) / se n x - δ) + δ * (1 - se_hat n x / se n x)) /
            (se_hat n x / se n x) := by
        field_simp [hhat_ne, hse_ne]
        ring
      have h_num : |((θ_star n - θ₀) / se n x - δ) + δ * (1 - se_hat n x / se n x)| <
          ε / 2 := by
        have h1 : |δ * (1 - se_hat n x / se n x)| ≤
            (|δ| + 1) * |se_hat n x / se n x - 1| := by
          rw [abs_mul, abs_sub_comm 1]
          exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        have h2 : (|δ| + 1) * |se_hat n x / se n x - 1| < ε / 4 := by
          calc (|δ| + 1) * |se_hat n x / se n x - 1|
              < (|δ| + 1) * (ε / (4 * (|δ| + 1))) :=
                mul_lt_mul_of_pos_left hb_bd (by positivity)
            _ = ε / 4 := by field_simp [show (|δ| + 1) ≠ 0 by positivity]
        calc |((θ_star n - θ₀) / se n x - δ) + δ * (1 - se_hat n x / se n x)|
            ≤ |(θ_star n - θ₀) / se n x - δ| + |δ * (1 - se_hat n x / se n x)| :=
              abs_add_le _ _
          _ < ε / 4 + ε / 4 := add_lt_add ha (h1.trans_lt h2)
          _ = ε / 2 := by ring
      have h_lt : |(θ_star n - θ₀) / se_hat n x - δ| < ε := by
        have hb_abs : |se_hat n x / se n x| = se_hat n x / se n x := abs_of_pos hb_pos0
        rw [h_id, abs_div, hb_abs]
        calc |((θ_star n - θ₀) / se n x - δ) + δ * (1 - se_hat n x / se n x)| /
                (se_hat n x / se n x)
            < (ε / 2) / (1 / 2) := by
              calc _ < (ε / 2) / (se_hat n x / se n x) :=
                      div_lt_div_of_pos_right h_num hb_pos0
                _ ≤ (ε / 2) / (1 / 2) :=
                      div_le_div_of_nonneg_left (by positivity) (by positivity) hb_pos.le
          _ = ε := by ring
      exact h_lt.not_ge hx
    have h_le : ∀ n, (P n).real {x | ε ≤ dist ((θ_star n - θ₀) / se_hat n x) δ} ≤
        (P n).real {x | η₁ ≤ dist (se_hat n x / se n x) 1} +
          (P n).real {x | ε / 4 ≤ dist ((θ_star n - θ₀) / se n x) δ} :=
      fun n ↦ (measureReal_mono (h_incl n)).trans (measureReal_union_le _ _)
    have h_sum := (hratio η₁ hη₁).add (hdrift (ε / 4) hη₂)
    rw [add_zero] at h_sum
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_sum
      (fun _ ↦ measureReal_nonneg) h_le
  exact waldTest_asymptotic_power_local_indexed hα hse_hat_meas hnorm_hat hdrift_hat

/-- **Indexed-Space Consistency of the Wald Test** (Wasserman, Theorem 10.6):
across varying sample spaces `(X n, P n)`, if `se n →^P 0`, `(P n).real {x | se n x ≤ 0} → 0`
(no global `0 < se n x` required), and `(θ_hat n - θ_star) / se n →ᵈ N(0, 1)` for `θ_star ≠ θ₀`,
then the Wald rejection probability converges to `1`. -/
theorem waldTest_consistent_indexed {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    {P : ∀ n, Measure (X n)} [∀ n, IsProbabilityMeasure (P n)]
    {θ_hat se : ∀ n, X n → ℝ} {θ_star θ₀ α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hne : θ_star ≠ θ₀)
    (hnorm : AllOfStatistics.Ch06.IsAsymptoticallyNormalIndexed P θ_hat se θ_star)
    (hse_to0 : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {x | ε ≤ |se n x|}) Filter.atTop (𝓝 0))
    (hse_nonpos : Tendsto (fun n ↦ (P n).real {x | se n x ≤ 0}) Filter.atTop (𝓝 0)) :
    Tendsto (fun n ↦ (P n).real (waldRejectionRegion (θ_hat n) (se n) θ₀ α))
      Filter.atTop (𝓝 1) := by
  let z := AllOfStatistics.Ch06.normalQuantile (1 - α / 2)
  have hz_pos : 0 < z :=
    AllOfStatistics.Ch06.normalQuantile_pos (by linarith [hα.2]) (by linarith [hα.1])
  have hΔ_pos : 0 < |θ_star - θ₀| := abs_pos.mpr (sub_ne_zero.mpr hne)
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ := min (ε / 4) (1 / 2 : ℝ)
  have hδ : δ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_min (by positivity) (by positivity), (min_le_right _ _).trans_lt (by norm_num)⟩
  let K := AllOfStatistics.Ch06.normalQuantile (1 - δ / 2)
  have hK_pos : 0 < K :=
    AllOfStatistics.Ch06.normalQuantile_pos (by linarith [hδ.2]) (by linarith [hδ.1])
  let η : ℝ := |θ_star - θ₀| / (K + z + 1)
  have hη : 0 < η := div_pos hΔ_pos (by positivity)
  have hfront : gaussianReal 0 1 (frontier (Set.Icc (-K) K)ᶜ) = 0 :=
    gaussianReal_frontier_compl_Icc_eq_zero (by linarith)
  have hlim_tail := AllOfStatistics.Ch06.tendsto_measureReal_of_null_frontier_gaussianReal
    (X := X) (μ := P) hnorm measurableSet_Icc.compl hfront
  rw [measureReal_gaussianReal_compl_Icc_quantile hδ] at hlim_tail
  have hlim_pos := (Metric.tendsto_atTop.1 hse_nonpos) (ε / 4) (by positivity)
  have hlim_to0 := (Metric.tendsto_atTop.1 (hse_to0 η hη)) (ε / 4) (by positivity)
  have hlim_K := (Metric.tendsto_atTop.1 hlim_tail) (ε / 4) (by positivity)
  obtain ⟨N1, hN1⟩ := hlim_pos
  obtain ⟨N2, hN2⟩ := hlim_to0
  obtain ⟨N3, hN3⟩ := hlim_K
  refine ⟨max N1 (max N2 N3), fun n hn ↦ ?_⟩
  have hn1 : (P n).real {x | se n x ≤ 0} < ε / 4 := by
    have h := hN1 n (le_trans (le_max_left _ _) hn)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at h
    exact h
  have hn2 : (P n).real {x | η ≤ |se n x|} < ε / 4 := by
    have h := hN2 n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at h
    exact h
  have hn3 : (P n).real {x | (θ_hat n x - θ_star) / se n x ∈ (Set.Icc (-K) K)ᶜ} < ε / 2 := by
    have h := hN3 n (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn)
    rw [Real.dist_eq] at h
    have hδ_le : δ ≤ ε / 4 := min_le_left _ _
    linarith [(abs_lt.1 h).2]
  let R := waldRejectionRegion (θ_hat n) (se n) θ₀ α
  let B₁ : Set (X n) := {x | se n x ≤ 0}
  let B₂ : Set (X n) := {x | η ≤ |se n x|}
  let B₃ : Set (X n) := {x | (θ_hat n x - θ_star) / se n x ∈ (Set.Icc (-K) K)ᶜ}
  have hsub : Rᶜ ⊆ B₁ ∪ (B₂ ∪ B₃) := by
    intro x hx
    by_contra hnot
    simp only [Set.mem_union, not_or, B₁, B₂, B₃, Set.mem_ofPred_eq, not_le,
      Set.mem_compl_iff, not_not, Set.mem_Icc] at hnot
    obtain ⟨hse_pos, hse_lt, hIcc⟩ := hnot
    have hse_lt' : se n x < η := by
      rwa [abs_of_pos hse_pos] at hse_lt
    have h_ratio : K + z + 1 < |θ_star - θ₀| / se n x := by
      rw [lt_div_iff₀ hse_pos]
      have hmul := mul_lt_mul_of_pos_left hse_lt' (by positivity : 0 < K + z + 1)
      calc (K + z + 1) * se n x < (K + z + 1) * η := hmul
        _ = |θ_star - θ₀| := mul_div_cancel₀ _ (by positivity)
    have h_diff_bd : |((θ_hat n x - θ_star) / se n x)| ≤ K := abs_le.2 hIcc
    have h_big : z < |(θ_hat n x - θ₀) / se n x| := by
      have htri : |θ_star - θ₀| / se n x ≤
          |(θ_hat n x - θ₀) / se n x| + |(θ_hat n x - θ_star) / se n x| := by
        rw [← abs_of_pos hse_pos, ← abs_div,
          show (θ_star - θ₀) / se n x =
            (θ_hat n x - θ₀) / se n x + -((θ_hat n x - θ_star) / se n x) by ring]
        exact (abs_add_le _ _).trans_eq (by rw [abs_neg, abs_of_pos hse_pos])
      linarith
    exact hx (by simpa [R, waldRejectionRegion, waldStat, z] using h_big)
  have hrc : (P n).real Rᶜ < ε := calc
    (P n).real Rᶜ ≤ (P n).real (B₁ ∪ (B₂ ∪ B₃)) := measureReal_mono hsub
    _ ≤ (P n).real B₁ + (P n).real (B₂ ∪ B₃) := measureReal_union_le B₁ _
    _ ≤ (P n).real B₁ + ((P n).real B₂ + (P n).real B₃) :=
        add_le_add (le_refl ((P n).real B₁)) (measureReal_union_le B₂ B₃)
    _ < ε / 4 + (ε / 4 + ε / 2) := add_lt_add hn1 (add_lt_add hn2 hn3)
    _ = ε := by ring
  have huniv : 1 ≤ (P n).real R + (P n).real Rᶜ := by
    calc (1 : ℝ) = (P n).real (Set.univ : Set (X n)) := probReal_univ.symm
      _ = (P n).real (R ∪ Rᶜ) := by rw [Set.union_compl_self]
      _ ≤ (P n).real R + (P n).real Rᶜ := measureReal_union_le R Rᶜ
  have hle1 : (P n).real R ≤ 1 := measureReal_le_one
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle1)]
  linarith

/-- **Indexed-Space Slutsky Consistency of the Wald Test** (Wasserman, Theorem 10.6):
given true standard error `se > 0` with `se n →^P 0` and `(θ_hat n - θ_star) / se n →ᵈ N(0, 1)`,
together with estimated standard error ratio `se_hat n / se n →^P 1`, the plug-in Wald test is
consistent (without requiring pointwise `0 < se_hat n x`). -/
theorem waldTest_consistent_indexed_of_slutsky {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    {P : ∀ n, Measure (X n)} [∀ n, IsProbabilityMeasure (P n)]
    {θ_hat se se_hat : ∀ n, X n → ℝ} {θ_star θ₀ α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hne : θ_star ≠ θ₀)
    (hnorm : AllOfStatistics.Ch06.IsAsymptoticallyNormalIndexed P θ_hat se θ_star)
    (hse_pos : ∀ n x, 0 < se n x) (hse_meas : ∀ n, AEMeasurable (se n) (P n))
    (hse_hat_meas : ∀ n, AEMeasurable (se_hat n) (P n))
    (hse_to0 : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {x | ε ≤ |se n x|}) Filter.atTop (𝓝 0))
    (hratio : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {x | ε ≤ dist (se_hat n x / se n x) 1}) Filter.atTop (𝓝 0)) :
    Tendsto (fun n ↦ (P n).real (waldRejectionRegion (θ_hat n) (se_hat n) θ₀ α))
      Filter.atTop (𝓝 1) := by
  have hnorm_hat := AllOfStatistics.Ch06.isAsymptoticallyNormalIndexed_of_slutsky
    hnorm hse_pos hse_meas hse_hat_meas hratio
  have hse_hat_nonpos :
      Tendsto (fun n ↦ (P n).real {x | se_hat n x ≤ 0}) Filter.atTop (𝓝 0) := by
    have h_incl : ∀ n, {x | se_hat n x ≤ 0} ⊆ {x | (1 : ℝ) ≤ dist (se_hat n x / se n x) 1} := by
      intro n x hx
      change se_hat n x ≤ 0 at hx
      change (1 : ℝ) ≤ dist (se_hat n x / se n x) 1
      have hdiv : se_hat n x / se n x ≤ 0 := div_nonpos_of_nonpos_of_nonneg hx (hse_pos n x).le
      rw [Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith)]
      linarith
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hratio 1 zero_lt_one)
      (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono (h_incl n))
  have hse_hat_to0 : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {x | ε ≤ |se_hat n x|}) Filter.atTop (𝓝 0) := by
    intro ε hε
    have h_incl : ∀ n, {x | ε ≤ |se_hat n x|} ⊆
        {x | (1 : ℝ) ≤ dist (se_hat n x / se n x) 1} ∪ {x | ε / 2 ≤ |se n x|} := by
      intro n x hx
      by_contra hnot
      rw [Set.mem_union, not_or] at hnot
      have hb : dist (se_hat n x / se n x) 1 < 1 := lt_of_not_ge hnot.1
      have hs : |se n x| < ε / 2 := lt_of_not_ge hnot.2
      rw [Real.dist_eq] at hb
      have hratio_lt : |se_hat n x / se n x| < 2 := by
        linarith [abs_sub_abs_le_abs_sub (se_hat n x / se n x) 1,
          show |(1 : ℝ)| = 1 by norm_num]
      have hmul : |se_hat n x| < ε := by
        calc |se_hat n x| = |se_hat n x / se n x| * |se n x| := by
                rw [← abs_mul, div_mul_cancel₀ _ (hse_pos n x).ne']
          _ < 2 * (ε / 2) := mul_lt_mul'' hratio_lt hs (abs_nonneg _) (abs_nonneg _)
          _ = ε := by ring
      exact hmul.not_ge hx
    have hsum := (hratio 1 zero_lt_one).add (hse_to0 (ε / 2) (by positivity))
    rw [add_zero] at hsum
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ ↦ measureReal_nonneg)
      (fun n ↦ (measureReal_mono (h_incl n)).trans (measureReal_union_le _ _))
  exact waldTest_consistent_indexed hα hne hnorm_hat hse_hat_to0 hse_hat_nonpos

/-- **Nested Family of Rejection Regions** (Wasserman, Definition 10.11):
`R : ℝ → Set X` is monotone increasing in significance level `α ∈ (0, 1)`. -/
def IsNestedRejectionRegions {X : Type*} (R : ℝ → Set X) : Prop :=
  ∀ ⦃α₁ α₂ : ℝ⦄, α₁ ∈ Set.Ioo (0 : ℝ) 1 → α₂ ∈ Set.Ioo (0 : ℝ) 1 → α₁ ≤ α₂ → R α₁ ⊆ R α₂

/-- **p-Value Defined via Infimum Rejection Level** (Wasserman, Definition 10.11):
`p(x) = inf {α ∈ (0, 1) | x ∈ R α}`, capped at `1` if `x` is not rejected at any `α < 1`. -/
noncomputable def pValueFromNested {X : Type*} (R : ℝ → Set X) (x : X) : ℝ :=
  sInf ({α ∈ Set.Ioo (0 : ℝ) 1 | x ∈ R α} ∪ {1})

/-- `pValueFromNested R x` always lies in `[0, 1]` (Wasserman, Definition 10.11). -/
theorem pValueFromNested_mem_Icc {X : Type*} (R : ℝ → Set X) (x : X) :
    pValueFromNested R x ∈ Set.Icc (0 : ℝ) 1 := by
  let S : Set ℝ := {α ∈ Set.Ioo (0 : ℝ) 1 | x ∈ R α} ∪ {1}
  have hne : S.Nonempty := ⟨1, Set.mem_union_right _ rfl⟩
  have h0 : ∀ α ∈ S, (0 : ℝ) ≤ α := by
    rintro α (⟨hα, _⟩ | rfl)
    · exact hα.1.le
    · exact zero_le_one
  exact ⟨le_csInf hne h0, csInf_le ⟨0, h0⟩ (Set.mem_union_right _ rfl)⟩

/-- Whenever `x ∈ R α` for some `α ∈ (0, 1)`, `pValueFromNested R x = sInf {α ∈ (0, 1) | x ∈ R α}`
(Wasserman, Definition 10.11). -/
theorem pValueFromNested_eq_sInf_of_exists {X : Type*} (R : ℝ → Set X) {x : X}
    (hex : ∃ α ∈ Set.Ioo (0 : ℝ) 1, x ∈ R α) :
    pValueFromNested R x = sInf {α ∈ Set.Ioo (0 : ℝ) 1 | x ∈ R α} := by
  let A : Set ℝ := {α ∈ Set.Ioo (0 : ℝ) 1 | x ∈ R α}
  obtain ⟨α₀, hα₀, hx₀⟩ := hex
  have hAne : A.Nonempty := ⟨α₀, hα₀, hx₀⟩
  have hAbdd : BddBelow A := ⟨0, fun α hα ↦ hα.1.1.le⟩
  have hSne : (A ∪ {1}).Nonempty := ⟨1, Set.mem_union_right _ rfl⟩
  have hSbdd : BddBelow (A ∪ {1}) := by
    refine ⟨0, ?_⟩
    rintro α (hα | rfl)
    · exact hα.1.1.le
    · exact zero_le_one
  refine le_antisymm ?_ ?_
  · exact csInf_le_csInf hSbdd hAne Set.subset_union_left
  · refine le_csInf hSne ?_
    rintro α (hα | rfl)
    · exact csInf_le hAbdd hα
    · exact (csInf_le hAbdd ⟨hα₀, hx₀⟩).trans hα₀.2.le

/-- If `x ∈ R α` with `α ∈ (0, 1)`, then `pValueFromNested R x ≤ α` (Wasserman, Def. 10.11). -/
theorem pValueFromNested_le_of_mem {X : Type*} {R : ℝ → Set X} {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) {x : X} (hx : x ∈ R α) :
    pValueFromNested R x ≤ α := by
  refine csInf_le ⟨0, ?_⟩ (Set.mem_union_left _ ⟨hα, hx⟩)
  rintro β (hβ | rfl)
  · exact hβ.1.1.le
  · exact zero_le_one

/-- For nested rejection regions `R`, if `pValueFromNested R x < α` with `α ∈ (0, 1)`, then
`x ∈ R α` (Wasserman, Definition 10.11). -/
theorem mem_of_pValueFromNested_lt {X : Type*} {R : ℝ → Set X}
    (hR : IsNestedRejectionRegions R) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {x : X}
    (hlt : pValueFromNested R x < α) : x ∈ R α := by
  let S : Set ℝ := {β ∈ Set.Ioo (0 : ℝ) 1 | x ∈ R β} ∪ {1}
  have hSne : S.Nonempty := ⟨1, Set.mem_union_right _ rfl⟩
  obtain ⟨β, hβS, hβα⟩ := (csInf_lt_iff ⟨0, by
    rintro γ (hγ | rfl)
    · exact hγ.1.1.le
    · exact zero_le_one⟩ hSne).mp hlt
  rcases hβS with ⟨hβ, hxβ⟩ | rfl
  · exact hR hβ hα hβα.le hxβ
  · exact absurd hβα (not_lt.mpr hα.2.le)

/-- `pValueFromNested R` is measurable whenever `R` is nested and each `R α` (`α ∈ (0, 1)`)
is measurable (Wasserman, Definition 10.11). -/
theorem measurable_pValueFromNested {X : Type*} [MeasurableSpace X] {R : ℝ → Set X}
    (hR : IsNestedRejectionRegions R)
    (hmeas : ∀ α ∈ Set.Ioo (0 : ℝ) 1, MeasurableSet (R α)) :
    Measurable (pValueFromNested R) := by
  refine measurable_of_Iio fun t ↦ ?_
  change MeasurableSet {x | pValueFromNested R x < t}
  by_cases ht0 : t ≤ 0
  · have heq : {x | pValueFromNested R x < t} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      exact ht0.trans (pValueFromNested_mem_Icc R x).1
    rw [heq]
    exact MeasurableSet.empty
  by_cases ht1 : 1 < t
  · have heq : {x | pValueFromNested R x < t} = Set.univ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact (pValueFromNested_mem_Icc R x).2.trans_lt ht1
    rw [heq]
    exact MeasurableSet.univ
  have ht_le : t ≤ 1 := le_of_not_gt ht1
  have heq : {x | pValueFromNested R x < t} =
      ⋃ q : {q : ℚ // (q : ℝ) ∈ Set.Ioo (0 : ℝ) t}, R (q.val : ℝ) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Subtype.exists, Set.mem_Ioo]
    constructor
    · intro hlt
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
      have hq_mem : (q : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨(pValueFromNested_mem_Icc R x).1.trans_lt hq1, hq2.trans_le ht_le⟩
      exact ⟨q, ⟨hq_mem.1, hq2⟩, mem_of_pValueFromNested_lt hR hq_mem hq1⟩
    · rintro ⟨q, ⟨hq0, hqt⟩, hxq⟩
      have hq_mem : (q : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨hq0, hqt.trans_le ht_le⟩
      exact (pValueFromNested_le_of_mem hq_mem hxq).trans_lt hqt
  rw [heq]
  exact MeasurableSet.iUnion fun q ↦ hmeas (q.val : ℝ) ⟨q.property.1, q.property.2.trans_le ht_le⟩

/-- **Validity of `pValueFromNested`** (Wasserman, Definition 10.11):
any nested measurable family of level-`α` rejection regions (`α ∈ (0, 1)`) induces a valid
p-value via `pValueFromNested R`. -/
theorem isValidPValue_pValueFromNested {Θ X : Type*} [MeasurableSpace X]
    {P : Θ → Measure X} [∀ θ, IsProbabilityMeasure (P θ)] {H₀ : Set Θ} {R : ℝ → Set X}
    (hR : IsNestedRejectionRegions R)
    (hmeas : ∀ α ∈ Set.Ioo (0 : ℝ) 1, MeasurableSet (R α))
    (hlevel : ∀ α ∈ Set.Ioo (0 : ℝ) 1, HasTestLevel P H₀ α ((R α).indicator 1)) :
    IsValidPValue P H₀ (pValueFromNested R) := by
  refine ⟨measurable_pValueFromNested hR hmeas, fun θ hθ α hα ↦ ?_⟩
  rcases eq_or_lt_of_le hα.2 with rfl | hα_lt
  · exact measureReal_le_one
  have hseq_mem : ∀ n : ℕ, α + (1 - α) / ((n : ℝ) + 2) ∈ Set.Ioo (0 : ℝ) 1 := fun n ↦ by
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have h1 : (1 - α) / ((n : ℝ) + 2) < 1 - α :=
      div_lt_self (sub_pos.mpr hα_lt) (by linarith : (1 : ℝ) < (n : ℝ) + 2)
    have h0 : 0 < (1 - α) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr hα_lt) hpos
    exact ⟨by linarith [hα.1], by linarith⟩
  have hbound : ∀ n : ℕ,
      (P θ).real {x | pValueFromNested R x ≤ α} ≤ α + (1 - α) / ((n : ℝ) + 2) := fun n ↦ by
    let αₙ := α + (1 - α) / ((n : ℝ) + 2)
    have hαₙ := hseq_mem n
    have hsub : {x | pValueFromNested R x ≤ α} ⊆ R αₙ := fun x hx ↦ by
      have hlt : pValueFromNested R x < αₙ := by
        have hpos : 0 < (1 - α) / ((n : ℝ) + 2) :=
          div_pos (sub_pos.mpr hα_lt) (by positivity)
        linarith [show pValueFromNested R x ≤ α from hx]
      exact mem_of_pValueFromNested_lt hR hαₙ hlt
    have hlev : (P θ).real (R αₙ) ≤ αₙ := by
      rw [← TauCeti.testPower_indicator_one (hmeas αₙ hαₙ)]
      exact (hlevel αₙ hαₙ).testPower_le hθ
    exact (measureReal_mono hsub).trans hlev
  have htend : Tendsto (fun n : ℕ ↦ α + (1 - α) / ((n : ℝ) + 2)) Filter.atTop (𝓝 α) := by
    have hlim : Tendsto (fun n : ℕ ↦ (1 - α) / ((n : ℝ) + 2)) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [add_zero] using tendsto_const_nhds.add hlim
  exact ge_of_tendsto htend (Eventually.of_forall hbound)

/-- **Equivalence Between Valid p-Values and Nested Level-`α` Rejection Families**
(Wasserman, Definition 10.11): a `[0, 1]`-valued statistic `p` is a valid p-value iff it equals
`pValueFromNested R` for some nested measurable family `R` of level-`α` rejection regions. -/
theorem isValidPValue_iff_exists_nested {Θ X : Type*} [MeasurableSpace X]
    {P : Θ → Measure X} [∀ θ, IsProbabilityMeasure (P θ)] {H₀ : Set Θ} {p : X → ℝ}
    (hp01 : ∀ x, p x ∈ Set.Icc (0 : ℝ) 1) :
    IsValidPValue P H₀ p ↔
      ∃ R : ℝ → Set X, IsNestedRejectionRegions R ∧
        (∀ α ∈ Set.Ioo (0 : ℝ) 1, MeasurableSet (R α)) ∧
        (∀ α ∈ Set.Ioo (0 : ℝ) 1, HasTestLevel P H₀ α ((R α).indicator 1)) ∧
        p = pValueFromNested R := by
  constructor
  · intro hp
    let R : ℝ → Set X := fun α ↦ {x | p x ≤ α}
    refine ⟨R, ?_, fun α _ ↦ hp.1 measurableSet_Iic, fun α hα ↦
      hasTestLevel_of_isValidPValue hp ⟨hα.1.le, hα.2.le⟩, ?_⟩
    · intro α₁ α₂ _ _ h12 x hx
      exact hx.trans h12
    · ext x
      refine le_antisymm ?_ ?_
      · refine le_csInf ⟨1, Set.mem_union_right _ rfl⟩ ?_
        rintro α (⟨_, hxα⟩ | rfl)
        · exact hxα
        · exact (hp01 x).2
      · rcases eq_or_lt_of_le (hp01 x).2 with h1 | hlt1
        · rw [h1]
          exact (pValueFromNested_mem_Icc R x).2
        have hseq_mem : ∀ n : ℕ, p x + (1 - p x) / ((n : ℝ) + 2) ∈ Set.Ioo (0 : ℝ) 1 :=
          fun n ↦ by
            have h0 : 0 < (1 - p x) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr hlt1) (by positivity)
            have h1 : (1 - p x) / ((n : ℝ) + 2) < 1 - p x :=
              div_lt_self (sub_pos.mpr hlt1) (by linarith : (1 : ℝ) < (n : ℝ) + 2)
            exact ⟨by linarith [(hp01 x).1], by linarith⟩
        have hle : ∀ n : ℕ, pValueFromNested R x ≤ p x + (1 - p x) / ((n : ℝ) + 2) := fun n ↦
          pValueFromNested_le_of_mem (hseq_mem n) (by
            have h0 : 0 < (1 - p x) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr hlt1) (by positivity)
            change p x ≤ p x + (1 - p x) / ((n : ℝ) + 2)
            linarith)
        have htend :
            Tendsto (fun n : ℕ ↦ p x + (1 - p x) / ((n : ℝ) + 2)) Filter.atTop (𝓝 (p x)) := by
          have hlim : Tendsto (fun n : ℕ ↦ (1 - p x) / ((n : ℝ) + 2)) Filter.atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa only [add_zero] using tendsto_const_nhds.add hlim
        exact ge_of_tendsto htend (Eventually.of_forall hle)
  · rintro ⟨R, hR, hm, hl, rfl⟩
    exact isValidPValue_pValueFromNested hR hm hl

/-- **Supremum Tail-Probability p-Value** (Wasserman, Theorem 10.12):
for a test statistic `T : X → ℝ`, `p(x) = sup_{θ ∈ H₀} P_θ(T(Y) ≥ T(x))`. -/
noncomputable def tailSupPValue {Θ X : Type*} [MeasurableSpace X]
    (P : Θ → Measure X) (H₀ : Set Θ) (T : X → ℝ) (x : X) : ℝ :=
  ⨆ θ : H₀, (P θ.val).real {y | T x ≤ T y}

private noncomputable def tailSupProb {Θ X : Type*} [MeasurableSpace X]
    (P : Θ → Measure X) (H₀ : Set Θ) (T : X → ℝ) (t : ℝ) : ℝ :=
  ⨆ θ : H₀, (P θ.val).real {y | t ≤ T y}

private lemma tailSupProb_antitone {Θ X : Type*} [MeasurableSpace X]
    {P : Θ → Measure X} [∀ θ, IsProbabilityMeasure (P θ)]
    {H₀ : Set Θ} (hH₀ : H₀.Nonempty) (T : X → ℝ) :
    Antitone (tailSupProb P H₀ T) := by
  intro t₁ t₂ h12
  have : Nonempty H₀ := hH₀.to_subtype
  refine ciSup_mono ⟨1, ?_⟩ fun θ ↦ measureReal_mono fun y hy ↦ h12.trans hy
  rintro _ ⟨θ, rfl⟩
  exact measureReal_le_one

private lemma le_tailSupProb {Θ X : Type*} [MeasurableSpace X]
    {P : Θ → Measure X} [∀ θ, IsProbabilityMeasure (P θ)]
    {H₀ : Set Θ} {θ : Θ} (hθ : θ ∈ H₀) (T : X → ℝ) (t : ℝ) :
    (P θ).real {y | t ≤ T y} ≤ tailSupProb P H₀ T t := by
  have hbdd : BddAbove (Set.range fun θ' : H₀ ↦ (P θ'.val).real {y | t ≤ T y}) :=
    ⟨1, Set.forall_mem_range.mpr fun _ ↦ measureReal_le_one⟩
  exact le_ciSup hbdd ⟨θ, hθ⟩

/-- **Tail-Supremum p-Value Is Always Valid** (Wasserman, Theorem 10.12):
for any nonempty null `H₀` and any measurable real statistic `T` (without continuity
assumptions), `tailSupPValue P H₀ T` is a valid p-value for `H₀`. -/
theorem isValidPValue_tailSupPValue {Θ X : Type*} [MeasurableSpace X]
    {P : Θ → Measure X} [∀ θ, IsProbabilityMeasure (P θ)]
    {H₀ : Set Θ} (hH₀ : H₀.Nonempty) {T : X → ℝ} (hT : Measurable T) :
    IsValidPValue P H₀ (tailSupPValue P H₀ T) := by
  let S := tailSupProb P H₀ T
  have hS_anti : Antitone S := tailSupProb_antitone hH₀ T
  refine ⟨hS_anti.measurable.comp hT, fun θ hθ α hα ↦ ?_⟩
  let A : Set ℝ := {t : ℝ | S t ≤ α}
  change (P θ).real (T ⁻¹' A) ≤ α
  by_cases hAne : A.Nonempty
  · by_cases hbdd : BddBelow A
    · let t₀ : ℝ := sInf A
      by_cases ht₀ : t₀ ∈ A
      · have hsub : T ⁻¹' A ⊆ {y | t₀ ≤ T y} := fun y hy ↦ csInf_le hbdd hy
        exact (measureReal_mono hsub).trans ((le_tailSupProb hθ T t₀).trans ht₀)
      · have hex : ∀ b : ℝ, t₀ < b → ∃ a ∈ A, t₀ < a ∧ a < b := by
          intro b hb
          obtain ⟨a, haA, hab⟩ := (csInf_lt_iff hbdd hAne).mp hb
          have hlt : t₀ < a := lt_of_le_of_ne (csInf_le hbdd haA) fun heq ↦ ht₀ (heq ▸ haA)
          exact ⟨a, haA, hlt, hab⟩
        let step : ℕ → {a : ℝ // a ∈ A ∧ t₀ < a} → {a : ℝ // a ∈ A ∧ t₀ < a} :=
          fun n x ↦
            have hb : t₀ < min x.val (t₀ + 1 / ((n : ℝ) + 2)) :=
              lt_min x.property.2 (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity])
            let w := Classical.choose (hex (min x.val (t₀ + 1 / ((n : ℝ) + 2))) hb)
            have hw := Classical.choose_spec (hex (min x.val (t₀ + 1 / ((n : ℝ) + 2))) hb)
            ⟨w, hw.1, hw.2.1⟩
        let v0 : {a : ℝ // a ∈ A ∧ t₀ < a} :=
          have h0 : t₀ < t₀ + 1 := by linarith
          ⟨Classical.choose (hex (t₀ + 1) h0),
            (Classical.choose_spec (hex (t₀ + 1) h0)).1,
            (Classical.choose_spec (hex (t₀ + 1) h0)).2.1⟩
        let v : ℕ → {a : ℝ // a ∈ A ∧ t₀ < a} := Nat.rec v0 step
        have hv_lt : ∀ n : ℕ, (v n).val < t₀ + 1 / ((n : ℝ) + 1) := by
          intro n
          cases n with
          | zero =>
              simpa [v, v0] using (Classical.choose_spec (hex (t₀ + 1) (by linarith))).2.2
          | succ n =>
              have hb : t₀ < min (v n).val (t₀ + 1 / ((n : ℝ) + 2)) :=
                lt_min (v n).property.2
                  (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity])
              have hsp := (Classical.choose_spec
                (hex (min (v n).val (t₀ + 1 / ((n : ℝ) + 2))) hb)).2.2
              have hv_eq : (v (n + 1)).val < min (v n).val (t₀ + 1 / ((n : ℝ) + 2)) := hsp
              have hmin_r : min (v n).val (t₀ + 1 / ((n : ℝ) + 2)) ≤ t₀ + 1 / ((n : ℝ) + 2) :=
                min_le_right _ _
              have heq_cast : t₀ + 1 / ((n : ℝ) + 2) = t₀ + 1 / (((n + 1 : ℕ) : ℝ) + 1) := by
                push_cast; ring
              exact hv_eq.trans_le (hmin_r.trans_eq heq_cast)
        have hv_anti : Antitone fun n ↦ (v n).val := antitone_nat_of_succ_le fun n ↦ by
          have hb : t₀ < min (v n).val (t₀ + 1 / ((n : ℝ) + 2)) :=
            lt_min (v n).property.2
              (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity])
          have hsp := (Classical.choose_spec
            (hex (min (v n).val (t₀ + 1 / ((n : ℝ) + 2))) hb)).2.2
          have hv_eq : (v (n + 1)).val < min (v n).val (t₀ + 1 / ((n : ℝ) + 2)) := hsp
          exact hv_eq.le.trans (min_le_left _ _)
        have hsub : T ⁻¹' A ⊆ ⋃ n : ℕ, {y | (v n).val ≤ T y} := fun y hy ↦ by
          have hty : t₀ < T y := lt_of_le_of_ne (csInf_le hbdd hy) fun heq ↦ ht₀ (heq ▸ hy)
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hty)
          refine Set.mem_iUnion.mpr ⟨n, ?_⟩
          change (v n).val ≤ T y
          linarith [hv_lt n]
        have hmono_sets : Monotone fun n : ℕ ↦ {y | (v n).val ≤ T y} := fun i j hij y hy ↦
          (hv_anti hij).trans hy
        have htend : Tendsto (fun n : ℕ ↦ (P θ) {y | (v n).val ≤ T y}) Filter.atTop
            (𝓝 ((P θ) (⋃ n : ℕ, {y | (v n).val ≤ T y}))) := by
          simpa only [Function.comp_def] using
            MeasureTheory.tendsto_measure_iUnion_atTop hmono_sets
        have hreal : Tendsto (fun n : ℕ ↦ (P θ).real {y | (v n).val ≤ T y}) Filter.atTop
            (𝓝 ((P θ).real (⋃ n : ℕ, {y | (v n).val ≤ T y}))) := by
          simpa only [Function.comp_def, measureReal_def] using
            (ENNReal.tendsto_toReal (measure_ne_top (P θ) _)).comp htend
        have hle_α : ∀ n : ℕ, (P θ).real {y | (v n).val ≤ T y} ≤ α := fun n ↦
          (le_tailSupProb hθ T (v n).val).trans (v n).property.1
        exact (measureReal_mono hsub).trans (le_of_tendsto hreal (Eventually.of_forall hle_α))
    · have hex : ∀ b : ℝ, ∃ a ∈ A, a < b := not_bddBelow_iff.mp hbdd
      let step : ℕ → A → A := fun n x ↦
        ⟨Classical.choose (hex (min x.val (-((n : ℝ) + 1)))),
          (Classical.choose_spec (hex (min x.val (-((n : ℝ) + 1))))).1⟩
      let v0 : A := ⟨Classical.choose (hex 0), (Classical.choose_spec (hex 0)).1⟩
      let v : ℕ → A := Nat.rec v0 step
      have hv_lt : ∀ n : ℕ, (v n).val < -(n : ℝ) := by
        intro n
        cases n with
        | zero =>
            simpa [v, v0] using (Classical.choose_spec (hex 0)).2
        | succ n =>
            have hsp := (Classical.choose_spec (hex (min (v n).val (-((n : ℝ) + 1))))).2
            have hv_eq : (v (n + 1)).val < min (v n).val (-((n : ℝ) + 1)) := hsp
            have hmin_r : min (v n).val (-((n : ℝ) + 1)) ≤ -((n + 1 : ℕ) : ℝ) := by
              calc min (v n).val (-((n : ℝ) + 1))
                  ≤ -((n : ℝ) + 1) := min_le_right _ _
                _ = -((n + 1 : ℕ) : ℝ) := by push_cast; ring
            exact hv_eq.trans_le hmin_r
      have hv_anti : Antitone fun n ↦ (v n).val := antitone_nat_of_succ_le fun n ↦ by
        have hsp := (Classical.choose_spec (hex (min (v n).val (-((n : ℝ) + 1))))).2
        have hv_eq : (v (n + 1)).val < min (v n).val (-((n : ℝ) + 1)) := hsp
        exact hv_eq.le.trans (min_le_left _ _)
      have huniv : (⋃ n : ℕ, {y | (v n).val ≤ T y}) = Set.univ := by
        ext y
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        obtain ⟨n, hn⟩ := exists_nat_ge (-T y)
        exact ⟨n, (hv_lt n).le.trans (by linarith)⟩
      have hmono_sets : Monotone fun n : ℕ ↦ {y | (v n).val ≤ T y} := fun i j hij y hy ↦
        (hv_anti hij).trans hy
      have htend : Tendsto (fun n : ℕ ↦ (P θ) {y | (v n).val ≤ T y}) Filter.atTop
          (𝓝 ((P θ) Set.univ)) := by
        simpa only [Function.comp_def, huniv] using
          MeasureTheory.tendsto_measure_iUnion_atTop hmono_sets
      have hreal : Tendsto (fun n : ℕ ↦ (P θ).real {y | (v n).val ≤ T y}) Filter.atTop (𝓝 1) := by
        simpa only [Function.comp_def, measureReal_def, measure_univ, ENNReal.toReal_one] using
          (ENNReal.tendsto_toReal (measure_ne_top (P θ) Set.univ)).comp htend
      have h1_le_α : 1 ≤ α := le_of_tendsto hreal
        (Eventually.of_forall fun n ↦ (le_tailSupProb hθ T (v n).val).trans (v n).property)
      exact measureReal_le_one.trans h1_le_α
  · have hemp : T ⁻¹' A = ∅ := by
      ext y
      simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
      exact fun hy ↦ hAne ⟨T y, hy⟩
    rw [hemp, measureReal_empty]
    exact hα.1

/-- **Wasserman Theorem 10.12 Formula** (`p(x) = sup_{θ ∈ H₀} P_θ(T ≥ T(x))`):
if a measurable statistic `T` has thresholds `c α` (`α ∈ (0, 1)`) giving exact size
`testSize P H₀ ({y | c α ≤ T y}.indicator 1) = α`, then `{y | c α ≤ T y}` is nested and its
infimum p-value `pValueFromNested` equals `tailSupPValue P H₀ T`. -/
theorem pValueFromNested_ge_threshold_eq_tailSup {Θ X : Type*} [MeasurableSpace X]
    {P : Θ → Measure X} [∀ θ, IsProbabilityMeasure (P θ)]
    {H₀ : Set Θ} (hH₀ : H₀.Nonempty) {T : X → ℝ} (hT : Measurable T)
    (c : ℝ → ℝ)
    (hsize : ∀ α ∈ Set.Ioo (0 : ℝ) 1,
      testSize P H₀ ({y | c α ≤ T y}.indicator 1) = α) :
    IsNestedRejectionRegions (fun α ↦ {y | c α ≤ T y}) ∧
      ∀ x : X, pValueFromNested (fun α ↦ {y | c α ≤ T y}) x = tailSupPValue P H₀ T x := by
  let S := tailSupProb P H₀ T
  have hS_anti : Antitone S := tailSupProb_antitone hH₀ T
  have hSc : ∀ α ∈ Set.Ioo (0 : ℝ) 1, S (c α) = α := fun α hα ↦ by
    have hs := hsize α hα
    rw [testSize] at hs
    have htp (θ : Θ) :
        TauCeti.testPower P ({y | c α ≤ T y}.indicator 1) θ = (P θ).real {y | c α ≤ T y} :=
      TauCeti.testPower_indicator_one (hT measurableSet_Ici)
    simp_rw [htp] at hs
    exact hs
  have hnested : IsNestedRejectionRegions (fun α ↦ {y | c α ≤ T y}) := by
    intro α₁ α₂ hα₁ hα₂ h12 y hy
    rcases eq_or_lt_of_le h12 with rfl | hlt
    · exact hy
    have hc : c α₂ ≤ c α₁ := by
      by_contra hnot
      have h1_lt : c α₁ < c α₂ := lt_of_not_ge hnot
      have hS_le := hS_anti h1_lt.le
      rw [hSc α₁ hα₁, hSc α₂ hα₂] at hS_le
      exact hlt.not_ge hS_le
    exact hc.trans hy
  refine ⟨hnested, fun x ↦ ?_⟩
  let R : ℝ → Set X := fun α ↦ {y | c α ≤ T y}
  let p_tail := tailSupPValue P H₀ T x
  have : Nonempty H₀ := hH₀.to_subtype
  have hp_mem : p_tail ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨Real.iSup_nonneg fun _ ↦ measureReal_nonneg, ciSup_le fun _ ↦ measureReal_le_one⟩
  refine le_antisymm ?_ ?_
  · rcases eq_or_lt_of_le hp_mem.2 with h1 | hlt1
    · change pValueFromNested R x ≤ p_tail
      rw [h1]
      exact (pValueFromNested_mem_Icc R x).2
    have hseq_mem : ∀ n : ℕ, p_tail + (1 - p_tail) / ((n : ℝ) + 2) ∈ Set.Ioo (0 : ℝ) 1 :=
      fun n ↦ by
        have h0 : 0 < (1 - p_tail) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr hlt1) (by positivity)
        have h1 : (1 - p_tail) / ((n : ℝ) + 2) < 1 - p_tail :=
          div_lt_self (sub_pos.mpr hlt1) (by linarith : (1 : ℝ) < (n : ℝ) + 2)
        exact ⟨by linarith [hp_mem.1], by linarith⟩
    have hle : ∀ n : ℕ,
        pValueFromNested R x ≤ p_tail + (1 - p_tail) / ((n : ℝ) + 2) := fun n ↦ by
      let αₙ := p_tail + (1 - p_tail) / ((n : ℝ) + 2)
      have hαₙ := hseq_mem n
      have h0 : 0 < (1 - p_tail) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr hlt1) (by positivity)
      have hpt_lt : p_tail < αₙ := by linarith
      have hxR : x ∈ R αₙ := by
        change c αₙ ≤ T x
        by_contra hnot
        have hS_le := hS_anti (lt_of_not_ge hnot).le
        rw [hSc αₙ hαₙ] at hS_le
        exact hpt_lt.not_ge hS_le
      exact pValueFromNested_le_of_mem hαₙ hxR
    have htend :
        Tendsto (fun n : ℕ ↦ p_tail + (1 - p_tail) / ((n : ℝ) + 2)) Filter.atTop (𝓝 p_tail) := by
      have hlim : Tendsto (fun n : ℕ ↦ (1 - p_tail) / ((n : ℝ) + 2)) Filter.atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa only [add_zero] using tendsto_const_nhds.add hlim
    exact ge_of_tendsto htend (Eventually.of_forall hle)
  · refine le_csInf ⟨1, Set.mem_union_right _ rfl⟩ ?_
    rintro α (⟨hα, hxα⟩ | rfl)
    · have hS_le := hS_anti hxα
      rwa [hSc α hα] at hS_le
    · exact hp_mem.2

/-- **Simple-Null Tail p-Value Equals `1 - F(T x)` Under a Continuous CDF**
(Wasserman, Theorem 10.14 bridge): for a point null `H₀ = {θ₀}` where `cdf ((P θ₀).map T)` is
continuous, `tailSupPValue P {θ₀} T x = 1 - cdf ((P θ₀).map T) (T x)` pointwise. -/
theorem tailSupPValue_singleton_eq_one_sub_cdf {Θ X : Type*} [MeasurableSpace X]
    {P : Θ → Measure X} (θ₀ : Θ) [IsProbabilityMeasure (P θ₀)]
    {T : X → ℝ} (hT : Measurable T) (hcont : Continuous (cdf ((P θ₀).map T))) (x : X) :
    tailSupPValue P {θ₀} T x = 1 - cdf ((P θ₀).map T) (T x) := by
  let _ : Unique ({θ₀} : Set Θ) := Set.uniqueSingleton θ₀
  have hsup : tailSupPValue P {θ₀} T x = (P θ₀).real {y | T x ≤ T y} := by
    rw [tailSupPValue, ciSup_unique]
    rfl
  have hprobT : IsProbabilityMeasure ((P θ₀).map T) := ⟨by
    rw [Measure.map_apply hT .univ]; simp⟩
  have h0 : ((P θ₀).map T).real {T x} = 0 := by
    rw [AllOfStatistics.Ch02.prob_singleton_eq_cdf_sub_leftLim,
      hcont.continuousAt.continuousWithinAt.leftLim_eq, sub_self]
  have heq_mass : (P θ₀).real {y | T x = T y} = 0 := by
    rw [← h0]
    have hpre : T ⁻¹' {T x} = {y | T x = T y} := by
      ext y
      exact eq_comm
    rw [← hpre, measureReal_def, measureReal_def,
      Measure.map_apply hT (measurableSet_singleton (T x))]
  have hlt_eq_le : {y | T x < T y} ∪ {y | T x = T y} = {y | T x ≤ T y} := by
    ext y
    change T x < T y ∨ T x = T y ↔ T x ≤ T y
    exact le_iff_lt_or_eq.symm
  have hdisj : Disjoint {y | T x < T y} {y | T x = T y} := by
    rw [Set.disjoint_left]
    intro y hy1 hy2
    change T x < T y at hy1
    change T x = T y at hy2
    exact hy1.ne hy2
  have hm_eq : MeasurableSet {y | T x = T y} := by
    have hpre : {y | T x = T y} = T ⁻¹' {T x} := by
      ext y
      exact eq_comm
    rw [hpre]
    exact hT (measurableSet_singleton (T x))
  have hunion : (P θ₀).real {y | T x ≤ T y} = (P θ₀).real {y | T x < T y} := by
    rw [← hlt_eq_le, measureReal_union hdisj hm_eq, heq_mass, add_zero]
  have hcompl : {y | T x < T y} = (T ⁻¹' Set.Iic (T x))ᶜ := by
    ext y
    simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_Iic, not_le]
    rfl
  have hmap_ic : (P θ₀).real (T ⁻¹' Set.Iic (T x)) = cdf ((P θ₀).map T) (T x) := by
    rw [measureReal_def, ← Measure.map_apply hT measurableSet_Iic, ← measureReal_def,
      ← ProbabilityTheory.cdf_eq_real]
  rw [hsup, hunion, hcompl, probReal_compl_eq (hT measurableSet_Iic), hmap_ic]

/-- **Uniform(0, 1) Null Distribution of `tailSupPValue P {θ₀} T`**
(Wasserman, Theorems 10.12 & 10.14): under a continuous test-statistic CDF at `θ₀`,
`tailSupPValue P {θ₀} T` is distributed as `Uniform(0, 1)`. -/
theorem tailSupPValue_singleton_uniform_of_continuous_cdf {Θ X : Type*} [MeasurableSpace X]
    {P : Θ → Measure X} (θ₀ : Θ) [IsProbabilityMeasure (P θ₀)]
    {T : X → ℝ} (hT : Measurable T) (hcont : Continuous (cdf ((P θ₀).map T))) :
    HasLaw (tailSupPValue P {θ₀} T) (volume.restrict (Set.Icc (0 : ℝ) 1)) (P θ₀) := by
  have hlaw := pvalue_uniform_of_continuous_cdf hT.aemeasurable hcont
  have hfun : (fun ω ↦ 1 - cdf ((P θ₀).map T) (T ω)) = tailSupPValue P {θ₀} T :=
    funext fun x ↦ (tailSupPValue_singleton_eq_one_sub_cdf θ₀ hT hcont x).symm
  rwa [hfun] at hlaw

/-- **Exact Uniform Type-I Error Rate for `tailSupPValue P {θ₀} T`**
(Wasserman, Theorems 10.12 & 10.14): for any `α ∈ [0, 1]`,
`(P θ₀).real {x | tailSupPValue P {θ₀} T x ≤ α} = α`. -/
theorem tailSupPValue_singleton_cdf_eq_self {Θ X : Type*} [MeasurableSpace X]
    {P : Θ → Measure X} (θ₀ : Θ) [IsProbabilityMeasure (P θ₀)]
    {T : X → ℝ} (hT : Measurable T) (hcont : Continuous (cdf ((P θ₀).map T)))
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (P θ₀).real {x | tailSupPValue P {θ₀} T x ≤ α} = α := by
  have heq : {x | tailSupPValue P {θ₀} T x ≤ α} =
      {x | 1 - cdf ((P θ₀).map T) (T x) ≤ α} := by
    ext x
    change tailSupPValue P {θ₀} T x ≤ α ↔ 1 - cdf ((P θ₀).map T) (T x) ≤ α
    rw [tailSupPValue_singleton_eq_one_sub_cdf θ₀ hT hcont x]
  rw [heq]
  exact pvalue_cdf_eq_self hT.aemeasurable hcont hα

/-- The two-sided Wald rejection regions are nested in significance level `α ∈ (0, 1)`
(Wasserman, Theorem 10.13). -/
theorem isNestedRejectionRegions_waldRejectionRegion {X : Type*}
    (θ_hat se : X → ℝ) (θ₀ : ℝ) :
    IsNestedRejectionRegions (waldRejectionRegion θ_hat se θ₀) := by
  intro α₁ α₂ hα₁ hα₂ h12 x hx
  have hu₁ : 1 - α₁ / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hα₁.2], by linarith [hα₁.1]⟩
  have hu₂ : 1 - α₂ / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hα₂.2], by linarith [hα₂.1]⟩
  have hle_cdf :
      cdf (gaussianReal 0 1) (AllOfStatistics.Ch06.normalQuantile (1 - α₂ / 2)) ≤
        cdf (gaussianReal 0 1) (AllOfStatistics.Ch06.normalQuantile (1 - α₁ / 2)) := by
    rw [AllOfStatistics.Ch06.normalQuantile, AllOfStatistics.Ch06.normalQuantile,
      TauCeti.Probability.cdf_quantile_gaussianReal 0 one_ne_zero hu₂,
      TauCeti.Probability.cdf_quantile_gaussianReal 0 one_ne_zero hu₁]
    linarith
  have hz :
      AllOfStatistics.Ch06.normalQuantile (1 - α₂ / 2) ≤
        AllOfStatistics.Ch06.normalQuantile (1 - α₁ / 2) :=
    (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).le_iff_le.mp hle_cdf
  exact hz.trans_lt hx

/-- **Wald p-Value Equals Infimum Rejection Level of Nested Wald Regions**
(Wasserman, Theorem 10.13): `2 Φ(-|W(x)|) = pValueFromNested (waldRejectionRegion ...) x`. -/
theorem waldPValue_eq_pValueFromNested {X : Type*}
    (θ_hat se : X → ℝ) (θ₀ : ℝ) (x : X) :
    waldPValue (waldStat (θ_hat x) (se x) θ₀) =
      pValueFromNested (waldRejectionRegion θ_hat se θ₀) x := by
  let w := waldStat (θ_hat x) (se x) θ₀
  let p := waldPValue w
  have hp_pos : 0 < p := by
    dsimp only [p, waldPValue]
    linarith [TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero (-|w|)]
  by_cases hw : w = 0
  · have hp_one : p = 1 := by
      simp [p, waldPValue, hw, TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
    have hemp : {α ∈ Set.Ioo (0 : ℝ) 1 | x ∈ waldRejectionRegion θ_hat se θ₀ α} = ∅ := by
      ext α
      simp only [Set.mem_ofPred_eq, waldRejectionRegion, waldStat]
      change (α ∈ Set.Ioo (0 : ℝ) 1 ∧ AllOfStatistics.Ch06.normalQuantile (1 - α / 2) < |w|) ↔
        False
      simp only [hw, abs_zero, iff_false, not_and, not_lt]
      intro hα
      exact (AllOfStatistics.Ch06.normalQuantile_pos
        (by linarith [hα.2]) (by linarith [hα.1])).le
    change p = pValueFromNested (waldRejectionRegion θ_hat se θ₀) x
    rw [hp_one, pValueFromNested]
    have hset : {α ∈ Set.Ioo (0 : ℝ) 1 | x ∈ waldRejectionRegion θ_hat se θ₀ α} ∪ {1} = {1} := by
      rw [Set.union_eq_right]
      intro α hα
      exfalso
      have hemp' : α ∈ (∅ : Set ℝ) := hemp ▸ hα
      exact hemp'
    rw [hset, csInf_singleton]
  · have habs_pos : 0 < |w| := abs_pos.mpr hw
    have hp_lt_one : p < 1 := by
      dsimp only [p, waldPValue]
      have hcdf := (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero)
        (by linarith : -|w| < 0)
      rw [TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero] at hcdf
      linarith
    have hlt_iff : ∀ α ∈ Set.Ioo (0 : ℝ) 1,
        p < α ↔ x ∈ waldRejectionRegion θ_hat se θ₀ α := fun α hα ↦ by
      have hu : 1 - α / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
      have hcdf_eq : cdf (gaussianReal 0 1) (AllOfStatistics.Ch06.normalQuantile (1 - α / 2)) =
          1 - α / 2 :=
        TauCeti.Probability.cdf_quantile_gaussianReal 0 one_ne_zero hu
      have hstrict :
          1 - α / 2 < cdf (gaussianReal 0 1) |w| ↔
            AllOfStatistics.Ch06.normalQuantile (1 - α / 2) < |w| := by
        conv_lhs => rw [← hcdf_eq]
        exact (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).lt_iff_lt
      change p < α ↔ AllOfStatistics.Ch06.normalQuantile (1 - α / 2) < |w|
      rw [← hstrict]
      dsimp only [p, waldPValue]
      rw [TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
      constructor <;> intro h <;> linarith
    have hset :
        {α ∈ Set.Ioo (0 : ℝ) 1 | x ∈ waldRejectionRegion θ_hat se θ₀ α} ∪ {1} =
          Set.Ioc p 1 := by
      ext α
      simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_Ioc]
      constructor
      · rintro (⟨hα, hx⟩ | rfl)
        · exact ⟨(hlt_iff α hα).mpr hx, hα.2.le⟩
        · exact ⟨hp_lt_one, le_rfl⟩
      · rintro ⟨hpα, hα1⟩
        rcases eq_or_lt_of_le hα1 with rfl | hα_lt1
        · exact Or.inr rfl
        · have hα : α ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp_pos.trans hpα, hα_lt1⟩
          exact Or.inl ⟨hα, (hlt_iff α hα).mp hpα⟩
    rw [pValueFromNested, hset, csInf_Ioc hp_lt_one]

/-- **Harmonic Normalizing Constant** `C_m = ∑_{j=1}^m 1 / j` for the Benjamini–Yekutieli
procedure (Wasserman, Theorem 10.26). -/
noncomputable def harmonicSum (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 m, ((j : ℝ)⁻¹)

/-- For `m > 0`, `1 ≤ harmonicSum m` (Wasserman, Theorem 10.26). -/
theorem one_le_harmonicSum {m : ℕ} (hm : 0 < m) : 1 ≤ harmonicSum m := by
  dsimp only [harmonicSum]
  simpa using Finset.single_le_sum (fun j _ ↦ by positivity : ∀ j ∈ Finset.Icc 1 m,
    (0 : ℝ) ≤ ((j : ℝ)⁻¹)) (Finset.mem_Icc.mpr ⟨le_rfl, hm⟩)

/-- For `m > 0`, `0 < harmonicSum m` (Wasserman, Theorem 10.26). -/
theorem harmonicSum_pos {m : ℕ} (hm : 0 < m) : 0 < harmonicSum m :=
  lt_of_lt_of_le zero_lt_one (one_le_harmonicSum hm)

private lemma sum_inv_mul_sub_eq (n : ℕ) (F : ℕ → ℝ) (hF0 : F 0 = 0) :
    ∑ l ∈ Finset.Icc 1 (n + 1), ((l : ℝ)⁻¹) * (F l - F (l - 1)) =
      (((n + 1 : ℕ) : ℝ)⁻¹) * F (n + 1) +
        ∑ l ∈ Finset.Icc 1 n, (((l : ℝ)⁻¹) - (((l + 1 : ℕ) : ℝ)⁻¹)) * F l := by
  induction n with
  | zero =>
      simp [hF0]
  | succ k ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 2), ih,
        Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
      simp only [Nat.add_sub_cancel]
      ring

/-- **Benjamini–Yekutieli False Discovery Rate Control Under Arbitrary Dependence**
(Wasserman, Theorem 10.26): for `m > 0` and ANY joint distribution of valid null p-values
`p₁, …, pₘ` (with NO independence assumption), running the Benjamini–Hochberg procedure at level
`α / C_m`, where `C_m = ∑_{j=1}^m 1 / j`, controls the FDR at `≤ (|H₀| / m) α ≤ α`. -/
theorem benjamini_yekutieli_fdr_control {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (hm : 0 < m)
    {P : Measure Ω} [IsProbabilityMeasure P] (H₀ : Finset (Fin m))
    {p : Fin m → Ω → ℝ} (hp_meas : ∀ i, Measurable (p i))
    (hvalid : ∀ i ∈ H₀, IsValidPValue (fun _ : Unit ↦ P) Set.univ (p i))
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    bhFDR P H₀ p (α / harmonicSum m) ≤ (H₀.card : ℝ) * α / (m : ℝ) ∧
      bhFDR P H₀ p (α / harmonicSum m) ≤ α := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hCm_ge : 1 ≤ harmonicSum m := one_le_harmonicSum hm
  have hCm_pos : 0 < harmonicSum m := harmonicSum_pos hm
  let q : ℝ := α / harmonicSum m
  have hq_nonneg : 0 ≤ q := div_nonneg hα.1 hCm_pos.le
  have hq_le_one : q ≤ 1 := (div_le_self hα.1 hCm_ge).trans hα.2
  let R : Ω → ℕ := fun ω ↦ TauCeti.benjaminiHochbergCount (fun j ↦ p j ω) q
  have hR_meas : Measurable R := (measurable_bhCount q).comp (Measurable.of_eval hp_meas)
  have hfdp_eq (ω : Ω) :
      bhFDP H₀ (fun i ↦ p i ω) q =
        ∑ i ∈ H₀, ∑ k ∈ Finset.Icc 1 m,
          {ω' | R ω' = k ∧ p i ω' ≤ (k : ℝ) * q / m}.indicator (fun _ ↦ (k : ℝ)⁻¹) ω := by
    dsimp only [bhFDP]
    change (if R ω = 0 then 0 else ((bhRejected (fun i ↦ p i ω) q ∩ H₀).card : ℝ) / (R ω : ℝ)) =
      _
    by_cases hR0 : R ω = 0
    · simp only [hR0, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Set.indicator_of_notMem]
      rintro ⟨hRk, _⟩
      have hk_pos : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      omega
    · have hR_mem : R ω ∈ Finset.Icc 1 m :=
        Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hR0, TauCeti.benjaminiHochbergCount_le _ _⟩
      have hfilt : bhRejected (fun i ↦ p i ω) q ∩ H₀ =
          H₀.filter fun i ↦ p i ω ≤ (R ω : ℝ) * q / m := by
        ext i; simp [bhRejected, R, and_comm]
      simp only [hR0, ↓reduceIte, hfilt, Finset.card_filter, Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      symm
      rw [Finset.sum_eq_single (R ω) (fun k _ hk ↦ Set.indicator_of_notMem
        (fun (h' : R ω = k ∧ p i ω ≤ (k : ℝ) * q / m) ↦ hk h'.1.symm) _)
        (fun hnm ↦ absurd hR_mem hnm)]
      by_cases hp_le : p i ω ≤ (R ω : ℝ) * q / m
      · rw [Set.indicator_of_mem (show ω ∈ {ω' | R ω' = R ω ∧ p i ω' ≤ (R ω : ℝ) * q / m}
          from ⟨rfl, hp_le⟩)]
        simp only [hp_le, ↓reduceIte, Nat.cast_one, one_div]
      · rw [Set.indicator_of_notMem (fun (h' : R ω = R ω ∧ p i ω ≤ (R ω : ℝ) * q / m) ↦
          hp_le h'.2)]
        simp only [hp_le, ↓reduceIte, Nat.cast_zero, zero_div]
  have hset_meas (i : Fin m) (k : ℕ) :
      MeasurableSet {ω | R ω = k ∧ p i ω ≤ (k : ℝ) * q / m} :=
    (hR_meas (measurableSet_singleton k)).inter
      (measurableSet_le (hp_meas i) measurable_const)
  have hint_ind (i : Fin m) (k : ℕ) :
      Integrable ({ω' | R ω' = k ∧ p i ω' ≤ (k : ℝ) * q / m}.indicator
        (fun _ ↦ (k : ℝ)⁻¹)) P :=
    (integrable_const _).indicator (hset_meas i k)
  have hfdr_eq :
      bhFDR P H₀ p q = ∑ i ∈ H₀, ∑ k ∈ Finset.Icc 1 m,
        (k : ℝ)⁻¹ * P.real {ω | R ω = k ∧ p i ω ≤ (k : ℝ) * q / m} := by
    rw [bhFDR]
    simp_rw [hfdp_eq]
    rw [integral_finsetSum H₀ fun i _ ↦ integrable_finsetSum (Finset.Icc 1 m) fun k _ ↦
      hint_ind i k]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum (Finset.Icc 1 m) fun k _ ↦ hint_ind i k]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_indicator (hset_meas i k), setIntegral_const, smul_eq_mul, mul_comm]
  have hterm (i : Fin m) (hi : i ∈ H₀) :
      ∑ k ∈ Finset.Icc 1 m, (k : ℝ)⁻¹ * P.real {ω | R ω = k ∧ p i ω ≤ (k : ℝ) * q / m} ≤
        α / (m : ℝ) := by
    let t : ℕ → ℝ := fun l ↦ (l : ℝ) * q / (m : ℝ)
    let S : ℕ → Set Ω := fun l ↦
      if l ≤ 1 then {ω | p i ω ≤ t 1} else {ω | t (l - 1) < p i ω ∧ p i ω ≤ t l}
    have hS_meas (l : ℕ) : MeasurableSet (S l) := by
      dsimp only [S]
      split_ifs
      · exact measurableSet_le (hp_meas i) measurable_const
      · exact (measurableSet_lt measurable_const (hp_meas i)).inter
          (measurableSet_le (hp_meas i) measurable_const)
    have ht_mono : Monotone t := fun a b hab ↦
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hab) hq_nonneg)
        hm_pos.le
    have hpart (k : ℕ) (hk : k ∈ Finset.Icc 1 m) :
        {ω | R ω = k ∧ p i ω ≤ t k} = ⋃ l ∈ Finset.Icc 1 k, ({ω | R ω = k} ∩ S l) := by
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, exists_prop, Finset.mem_Icc]
      constructor
      · rintro ⟨hRk, hpk⟩
        let fset := (Finset.Icc 1 k).filter fun l ↦ p i ω ≤ t l
        have hfne : fset.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, le_rfl⟩,
          hpk⟩⟩
        let l₀ := fset.min' hfne
        have hl₀_mem := Finset.mem_filter.mp (fset.min'_mem hfne)
        have hl₀_icc := Finset.mem_Icc.mp hl₀_mem.1
        refine ⟨l₀, hl₀_icc, hRk, ?_⟩
        dsimp only [S]
        split_ifs with hl1
        · have hl_eq : l₀ = 1 := by omega
          rw [← hl_eq]
          exact hl₀_mem.2
        · have hprev_gt : t (l₀ - 1) < p i ω := by
            by_contra hnot
            have hle' : p i ω ≤ t (l₀ - 1) := not_lt.mp hnot
            have hprev_mem : l₀ - 1 ∈ fset :=
              Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hle'⟩
            have hmin := fset.min'_le (l₀ - 1) hprev_mem
            change l₀ ≤ l₀ - 1 at hmin
            omega
          exact ⟨hprev_gt, hl₀_mem.2⟩
      · rintro ⟨l, ⟨hl1, hlk⟩, hRk, hSl⟩
        refine ⟨hRk, ?_⟩
        dsimp only [S] at hSl
        split_ifs at hSl with hll
        · exact hSl.trans (ht_mono (hl1.trans hlk))
        · exact hSl.2.trans (ht_mono hlk)
    have hdisj (k : ℕ) :
        (Finset.Icc 1 k : Set ℕ).PairwiseDisjoint fun l ↦ {ω | R ω = k} ∩ S l := by
      have hdisj_lt : ∀ ⦃a b : ℕ⦄, 1 ≤ a → a < b → Disjoint ({ω | R ω = k} ∩ S a)
          ({ω | R ω = k} ∩ S b) := by
        intro a b ha1 hab
        rw [Set.disjoint_left]
        rintro ω ⟨_, h1⟩ ⟨_, h2⟩
        have hb_gt : ¬ (b ≤ 1) := by omega
        have hSb : S b = {ω | t (b - 1) < p i ω ∧ p i ω ≤ t b} := by
          dsimp only [S]
          simp only [hb_gt, ↓reduceIte]
        rw [hSb] at h2
        have hup : p i ω ≤ t a := by
          dsimp only [S] at h1
          split_ifs at h1 with ha_le
          · have ha_eq : a = 1 := by omega
            rw [← ha_eq] at h1
            exact h1
          · exact h1.2
        exact absurd (h2.1.trans_le hup) (not_lt.mpr (ht_mono (by omega : a ≤ b - 1)))
      intro l₁ hl₁ l₂ hl₂ hne
      rw [Finset.mem_coe, Finset.mem_Icc] at hl₁ hl₂
      rw [Function.onFun]
      rcases lt_trichotomy l₁ l₂ with hlt | rfl | hgt
      · exact hdisj_lt hl₁.1 hlt
      · exact absurd rfl hne
      · exact (hdisj_lt hl₂.1 hgt).symm
    have hsum_part (k : ℕ) (hk : k ∈ Finset.Icc 1 m) :
        P.real {ω | R ω = k ∧ p i ω ≤ (k : ℝ) * q / m} =
          ∑ l ∈ Finset.Icc 1 k, P.real ({ω | R ω = k} ∩ S l) := by
      rw [show {ω | R ω = k ∧ p i ω ≤ (k : ℝ) * q / m} = {ω | R ω = k ∧ p i ω ≤ t k} from rfl,
        hpart k hk, measureReal_biUnion_finset (hdisj k) fun l _ ↦
          (hR_meas (measurableSet_singleton k)).inter (hS_meas l)]
    have hstep2 :
        ∑ k ∈ Finset.Icc 1 m, (k : ℝ)⁻¹ * P.real {ω | R ω = k ∧ p i ω ≤ (k : ℝ) * q / m} ≤
          ∑ k ∈ Finset.Icc 1 m, ∑ l ∈ Finset.Icc 1 k,
            (l : ℝ)⁻¹ * P.real ({ω | R ω = k} ∩ S l) := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      rw [hsum_part k hk, Finset.mul_sum]
      refine Finset.sum_le_sum fun l hl ↦ ?_
      have hlk : (l : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast (Finset.mem_Icc.mp hl).2
      have hl_pos : (0 : ℝ) < (l : ℝ) := by
        exact_mod_cast (Finset.mem_Icc.mp hl).1
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hl_pos hlk) measureReal_nonneg
    have hswap :
        ∑ k ∈ Finset.Icc 1 m, ∑ l ∈ Finset.Icc 1 k, (l : ℝ)⁻¹ * P.real ({ω | R ω = k} ∩ S l) =
          ∑ l ∈ Finset.Icc 1 m, (l : ℝ)⁻¹ *
            ∑ k ∈ Finset.Icc l m, P.real ({ω | R ω = k} ∩ S l) := by
      have h1 : ∀ k ∈ Finset.Icc 1 m,
          (∑ l ∈ Finset.Icc 1 k, (l : ℝ)⁻¹ * P.real ({ω | R ω = k} ∩ S l)) =
            ∑ l ∈ Finset.Icc 1 m,
              if l ≤ k then (l : ℝ)⁻¹ * P.real ({ω | R ω = k} ∩ S l) else 0 := fun k hk ↦ by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun l _ ↦ rfl
        ext l
        simp only [Finset.mem_filter, Finset.mem_Icc]
        have hk_m := (Finset.mem_Icc.mp hk).2
        omega
      calc ∑ k ∈ Finset.Icc 1 m, ∑ l ∈ Finset.Icc 1 k,
              (l : ℝ)⁻¹ * P.real ({ω | R ω = k} ∩ S l)
          = ∑ k ∈ Finset.Icc 1 m, ∑ l ∈ Finset.Icc 1 m,
              if l ≤ k then (l : ℝ)⁻¹ * P.real ({ω | R ω = k} ∩ S l) else 0 :=
            Finset.sum_congr rfl h1
        _ = ∑ l ∈ Finset.Icc 1 m, ∑ k ∈ Finset.Icc 1 m,
              if l ≤ k then (l : ℝ)⁻¹ * P.real ({ω | R ω = k} ∩ S l) else 0 :=
            Finset.sum_comm
        _ = ∑ l ∈ Finset.Icc 1 m, (l : ℝ)⁻¹ *
              ∑ k ∈ Finset.Icc l m, P.real ({ω | R ω = k} ∩ S l) := by
            refine Finset.sum_congr rfl fun l hl ↦ ?_
            rw [← Finset.sum_filter, Finset.mul_sum]
            refine Finset.sum_congr ?_ fun k _ ↦ rfl
            ext k
            simp only [Finset.mem_filter, Finset.mem_Icc]
            have hl1 := (Finset.mem_Icc.mp hl).1
            omega
    let F : ℕ → ℝ := fun l ↦ if l = 0 then 0 else P.real {ω | p i ω ≤ t l}
    have hP_S (l : ℕ) (hl : l ∈ Finset.Icc 1 m) :
        P.real (S l) = F l - F (l - 1) := by
      have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
      rcases eq_or_lt_of_le hl1 with rfl | hl2
      · simp [S, F]
      · have hl_gt1 : ¬ (l ≤ 1) := by omega
        have hl_ne : l ≠ 0 := by omega
        have hlm1_ne : l - 1 ≠ 0 := by omega
        have hSl_eq : S l = {ω | t (l - 1) < p i ω ∧ p i ω ≤ t l} := by
          dsimp only [S]
          simp only [hl_gt1, ↓reduceIte]
        have hunion : {ω | p i ω ≤ t l} = {ω | p i ω ≤ t (l - 1)} ∪ S l := by
          ext ω
          simp only [hSl_eq, Set.mem_union, Set.mem_ofPred_eq]
          constructor
          · intro hle
            by_cases hprev : p i ω ≤ t (l - 1)
            · exact Or.inl hprev
            · exact Or.inr ⟨not_le.mp hprev, hle⟩
          · rintro (hprev | ⟨_, hle⟩)
            · exact hprev.trans (ht_mono (by omega))
            · exact hle
        have hdisj_S : Disjoint {ω | p i ω ≤ t (l - 1)} (S l) := by
          rw [Set.disjoint_left]
          intro ω h1 h2
          rw [hSl_eq] at h2
          simp only [Set.mem_ofPred_eq] at h1 h2
          exact h2.1.not_ge h1
        have hmeas_union : P.real {ω | p i ω ≤ t l} =
            P.real {ω | p i ω ≤ t (l - 1)} + P.real (S l) := by
          rw [hunion]
          exact measureReal_union hdisj_S (hS_meas l)
        have hFl_eq : F l = P.real {ω | p i ω ≤ t l} := by
          dsimp only [F]
          simp only [hl_ne, ↓reduceIte]
        have hFlm1_eq : F (l - 1) = P.real {ω | p i ω ≤ t (l - 1)} := by
          dsimp only [F]
          simp only [hlm1_ne, ↓reduceIte]
        rw [hFl_eq, hFlm1_eq]
        linarith
    have hsum_S (l : ℕ) (hl : l ∈ Finset.Icc 1 m) :
        ∑ k ∈ Finset.Icc l m, P.real ({ω | R ω = k} ∩ S l) ≤ F l - F (l - 1) := by
      have hdisj_k : (Finset.Icc l m : Set ℕ).PairwiseDisjoint fun k ↦ {ω | R ω = k} ∩ S l := by
        intro k₁ _ k₂ _ hne
        rw [Function.onFun, Set.disjoint_left]
        rintro ω ⟨hk₁, _⟩ ⟨hk₂, _⟩
        exact hne (hk₁.symm.trans hk₂)
      have hsub_S : (⋃ k ∈ Finset.Icc l m, ({ω | R ω = k} ∩ S l)) ⊆ S l := by
        intro ω hω
        simp only [Set.mem_iUnion, Set.mem_inter_iff] at hω
        rcases hω with ⟨_, _, _, hSl⟩
        exact hSl
      calc ∑ k ∈ Finset.Icc l m, P.real ({ω | R ω = k} ∩ S l)
          = P.real (⋃ k ∈ Finset.Icc l m, ({ω | R ω = k} ∩ S l)) :=
            (measureReal_biUnion_finset hdisj_k fun k _ ↦
              (hR_meas (measurableSet_singleton k)).inter (hS_meas l)).symm
        _ ≤ P.real (S l) := measureReal_mono hsub_S
        _ = F l - F (l - 1) := hP_S l hl
    have hstep3 :
        ∑ l ∈ Finset.Icc 1 m, (l : ℝ)⁻¹ * ∑ k ∈ Finset.Icc l m, P.real ({ω | R ω = k} ∩ S l) ≤
          ∑ l ∈ Finset.Icc 1 m, (l : ℝ)⁻¹ * (F l - F (l - 1)) := by
      refine Finset.sum_le_sum fun l hl ↦
        mul_le_mul_of_nonneg_left (hsum_S l hl) (by positivity)
    have hFl_le (l : ℕ) (hl : l ∈ Finset.Icc 1 m) : F l ≤ t l := by
      have hl_icc := Finset.mem_Icc.mp hl
      have hl_ne : l ≠ 0 := by omega
      have htl_mem : t l ∈ Set.Icc (0 : ℝ) 1 := by
        refine ⟨div_nonneg (mul_nonneg (Nat.cast_nonneg _) hq_nonneg) hm_pos.le, ?_⟩
        have hlm : (l : ℝ) ≤ (m : ℝ) := by exact_mod_cast hl_icc.2
        calc (l : ℝ) * q / (m : ℝ)
            ≤ (m : ℝ) * q / (m : ℝ) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hlm hq_nonneg) hm_pos.le
          _ = q := mul_div_cancel_left₀ q hm_pos.ne'
          _ ≤ 1 := hq_le_one
      have hFl_eq : F l = P.real {ω | p i ω ≤ t l} := by
        dsimp only [F]
        simp only [hl_ne, ↓reduceIte]
      rw [hFl_eq]
      exact (hvalid i hi).2 () (Set.mem_univ ()) (t l) htl_mem
    obtain ⟨m', hm_eq⟩ : ∃ m' : ℕ, m = m' + 1 := ⟨m - 1, by omega⟩
    have hstep4 :
        ∑ l ∈ Finset.Icc 1 m, (l : ℝ)⁻¹ * (F l - F (l - 1)) =
          ((m : ℝ)⁻¹) * F m +
            ∑ l ∈ Finset.Icc 1 (m - 1), (((l : ℝ)⁻¹) - (((l + 1 : ℕ) : ℝ)⁻¹)) * F l := by
      subst hm_eq
      simpa only [Nat.add_sub_cancel] using sum_inv_mul_sub_eq m' F rfl
    have hstep5 :
        ((m : ℝ)⁻¹) * F m +
            ∑ l ∈ Finset.Icc 1 (m - 1), (((l : ℝ)⁻¹) - (((l + 1 : ℕ) : ℝ)⁻¹)) * F l ≤
          ((m : ℝ)⁻¹) * t m +
            ∑ l ∈ Finset.Icc 1 (m - 1), (((l : ℝ)⁻¹) - (((l + 1 : ℕ) : ℝ)⁻¹)) * t l := by
      refine add_le_add (mul_le_mul_of_nonneg_left
        (hFl_le m (Finset.mem_Icc.mpr ⟨hm, le_rfl⟩)) (by positivity)) ?_
      refine Finset.sum_le_sum fun l hl ↦ ?_
      have hl_icc := Finset.mem_Icc.mp hl
      have hl_m : l ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨hl_icc.1, by omega⟩
      have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl_icc.1
      have hcoeff : 0 ≤ ((l : ℝ)⁻¹) - (((l + 1 : ℕ) : ℝ)⁻¹) :=
        sub_nonneg.mpr (inv_anti₀ hl_pos (by exact_mod_cast Nat.le_succ l))
      exact mul_le_mul_of_nonneg_left (hFl_le l hl_m) hcoeff
    have hstep6 :
        ((m : ℝ)⁻¹) * t m +
            ∑ l ∈ Finset.Icc 1 (m - 1), (((l : ℝ)⁻¹) - (((l + 1 : ℕ) : ℝ)⁻¹)) * t l =
          harmonicSum m * (q / (m : ℝ)) := by
      have ht0 : t 0 = 0 := by simp [t]
      have hsbp :
          ∑ l ∈ Finset.Icc 1 m, ((l : ℝ)⁻¹) * (t l - t (l - 1)) =
            ((m : ℝ)⁻¹) * t m +
              ∑ l ∈ Finset.Icc 1 (m - 1), (((l : ℝ)⁻¹) - (((l + 1 : ℕ) : ℝ)⁻¹)) * t l := by
        subst hm_eq
        simpa only [Nat.add_sub_cancel] using sum_inv_mul_sub_eq m' t ht0
      rw [← hsbp]
      have hdiff : ∀ l ∈ Finset.Icc 1 m, t l - t (l - 1) = q / (m : ℝ) := fun l hl ↦ by
        have hl1 : (1 : ℕ) ≤ l := (Finset.mem_Icc.mp hl).1
        dsimp only [t]
        rw [Nat.cast_sub hl1]
        push_cast
        ring
      calc ∑ l ∈ Finset.Icc 1 m, ((l : ℝ)⁻¹) * (t l - t (l - 1))
          = ∑ l ∈ Finset.Icc 1 m, ((l : ℝ)⁻¹) * (q / (m : ℝ)) :=
            Finset.sum_congr rfl fun l hl ↦ by rw [hdiff l hl]
        _ = (∑ l ∈ Finset.Icc 1 m, ((l : ℝ)⁻¹)) * (q / (m : ℝ)) := (Finset.sum_mul _ _ _).symm
        _ = harmonicSum m * (q / (m : ℝ)) := rfl
    have hprod_eq : harmonicSum m * (q / (m : ℝ)) = α / (m : ℝ) := by
      dsimp only [q]
      rw [mul_div_assoc', mul_div_cancel₀ _ hCm_pos.ne']
    exact hstep2.trans (le_trans (hswap ▸ hstep3)
      (hstep4 ▸ hstep5.trans (hstep6.trans hprod_eq).le))
  have hfdr1 : bhFDR P H₀ p q ≤ (H₀.card : ℝ) * α / (m : ℝ) := by
    calc bhFDR P H₀ p q
        = ∑ i ∈ H₀, ∑ k ∈ Finset.Icc 1 m,
            (k : ℝ)⁻¹ * P.real {ω | R ω = k ∧ p i ω ≤ (k : ℝ) * q / m} := hfdr_eq
      _ ≤ ∑ _i ∈ H₀, α / (m : ℝ) := Finset.sum_le_sum hterm
      _ = (H₀.card : ℝ) * α / (m : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_div_assoc']
  have hcard : (H₀.card : ℝ) ≤ m := by
    exact_mod_cast (Finset.card_le_univ H₀).trans_eq (Fintype.card_fin m)
  have hfdr2 : bhFDR P H₀ p q ≤ α := calc
    bhFDR P H₀ p q ≤ (H₀.card : ℝ) * α / (m : ℝ) := hfdr1
    _ ≤ (m : ℝ) * α / (m : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcard hα.1) hm_pos.le
    _ = α := mul_div_cancel_left₀ α hm_pos.ne'
  exact ⟨hfdr1, hfdr2⟩

end TestingAndBYExtensions

end AllOfStatistics.Ch10
