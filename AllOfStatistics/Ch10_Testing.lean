/-
Copyright (c) 2026 All of Statistics Formalization Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: All of Statistics Formalization Contributors
-/
module

public import TauCeti.Statistics.Experiments.ConfidenceSets
public import TauCeti.Statistics.Experiments.Tests
public import TauCeti.Statistics.HighDimensional.BenjaminiHochberg
public import TauCeti.Statistics.Testing.NeymanPearson

/-!
# Chapter 10: Hypothesis Testing

Core definitions and theorems for hypothesis testing and multiple testing from Chapter 10 of
Larry Wasserman's *All of Statistics*:

* `AllOfStatistics.Ch10.IsValidPValue` and `AllOfStatistics.Ch10.hasTestLevel_of_isValidPValue`:
  valid p-values and level-`α` thresholding tests (Wasserman, Definition 10.11 & Theorem 10.12).
* `AllOfStatistics.Ch10.bonferroni_fwer_control`: Bonferroni FWER control (Wasserman,
  Theorem 10.17).
* `AllOfStatistics.Ch10.confidence_test_duality`: test–confidence set duality bridged to
  `TauCeti.hasConfidenceCoverage_iff_forall_hasTestLevel` (Wasserman, Theorem 10.10).
* `AllOfStatistics.Ch10.benjamini_hochberg_card_eq`: Benjamini–Hochberg rejection-count
  fixed-point identity bridged to `TauCeti.card_filter_eq_benjaminiHochbergCount` (Dickhaus,
  Def. 5.6; preparatory step toward Wasserman, Theorem 10.22 FDR control in Wave 2).
* `AllOfStatistics.Ch10.neyman_pearson_lemma`: Neyman–Pearson lemma bridged to
  `TauCeti.exists_neyman_pearson_test` (Wasserman, Theorem 10.27).
-/

@[expose] public section

open Finset MeasureTheory Set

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

/-- **Bonferroni Family-Wise Error Rate (FWER) Control** (Wasserman, Theorem 10.17):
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
preparatory step toward Wasserman, Theorem 10.22): for a nonnegative level `α`, the
Benjamini–Hochberg procedure rejects exactly `TauCeti.benjaminiHochbergCount p α` hypotheses. -/
theorem benjamini_hochberg_card_eq {m : ℕ} (p : Fin m → ℝ) {α : ℝ} (hα : 0 ≤ α) :
    #{i | p i ≤ TauCeti.benjaminiHochbergCount p α * α / m} =
      TauCeti.benjaminiHochbergCount p α :=
  TauCeti.card_filter_eq_benjaminiHochbergCount p hα

/-- **Neyman–Pearson Lemma** (Wasserman, Theorem 10.27):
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

end AllOfStatistics.Ch10
