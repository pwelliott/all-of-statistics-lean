/-
Copyright (c) 2026 All of Statistics Formalization Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: All of Statistics Formalization Contributors
-/
module

public import AllOfStatistics.Ch05_Convergence
public import AllOfStatistics.Ch14_Multivariate
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import TauCeti.Probability.GraphicalModel.CondIndep
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Probability.Distributions.Gaussian.Projection

/-!
# Chapter 19: Log-Linear Models

Formalization of log-linear expansions, conditional independence via cross-interaction
vanishing, hierarchical and graphical log-linear models, table deviance, and Wilks `χ²_ν`
calibration from Chapter 19 of Larry Wasserman's *All of Statistics*.

## Main definitions

* `AllOfStatistics.Ch19.mobiusLogLinearCoeff`: alternating-sign Möbius log-linear interaction
  coefficients `ψ_A(x)` relative to a baseline configuration `x₀`.
* `AllOfStatistics.Ch19.InLogLinearModel`, `AllOfStatistics.Ch19.downwardClosure`,
  `AllOfStatistics.Ch19.IsHierarchicalModel`, `AllOfStatistics.Ch19.interactionGraph`,
  `AllOfStatistics.Ch19.IsGraphicalModel`: hierarchical and graphical log-linear models
  (Wasserman, Definitions 19.6 & 19.8).
* `AllOfStatistics.Ch19.tableLogLik`, `AllOfStatistics.Ch19.saturatedLogLik`,
  `AllOfStatistics.Ch19.submodelLogLik`, `AllOfStatistics.Ch19.deviance`: multinomial log-likelihood
  and deviance of a log-linear submodel (Wasserman, Definition 19.13).

## Main results

* `AllOfStatistics.Ch19.log_linear_expansion` and `AllOfStatistics.Ch19.log_linear_unique`
  (Wasserman, Theorem 19.1): exact log-linear expansion and uniqueness under the baseline
  vanishing convention.
* `AllOfStatistics.Ch19.condIndep_iff_factorization` (Wasserman, Lemma 19.5): product
  factorization characterization of `B ⊥ C | A` for positive laws.
* `AllOfStatistics.Ch19.condIndep_iff_cross_psi_zero` (Wasserman, Theorem 19.4): conditional
  independence `B ⊥ C | A` holds iff all cross-terms `ψ_t` meeting both `B` and `C` vanish.
* `AllOfStatistics.Ch19.graphical_is_hierarchical` (Wasserman, Lemma 19.9) and
  `AllOfStatistics.Ch19.hierarchical_not_graphical_counterexample`: every graphical model is
  hierarchical, while the pairwise 3-cycle model `{{0,1}, {1,2}, {0,2}}` is hierarchical but not
  graphical.
* `AllOfStatistics.Ch19.deviance_nonneg`, `AllOfStatistics.Ch19.deviance_antitone_in_model`,
  `AllOfStatistics.Ch19.deviance_eq_two_sum_log_ratio`,
  `AllOfStatistics.Ch19.wilks_subspace_chiSquared`,
  `AllOfStatistics.Ch19.pearson_chiSquared_tendstoInDistribution`, and
  `AllOfStatistics.Ch19.deviance_point_null_tendstoInDistribution` (Wasserman, Definition 19.13 &
  Theorem 19.14): nonnegativity, nesting monotonicity, exact `2 ∑ n(x) log(n(x)/μ̂(x))` form,
  and asymptotic `χ²_ν` Wilks calibration.
-/

@[expose] public section

open Convexity Filter Finset Function MeasureTheory ProbabilityTheory TauCeti.GraphicalModel
open scoped NNReal RealInnerProductSpace Topology

namespace AllOfStatistics.Ch19

section LogLinearExpansion

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}

/-- Override `x₀` with `x` on the subset `B`: equals `x v` for `v ∈ B` and `x₀ v` outside
`B`. -/
def override (x₀ : ∀ v, X v) (B : Finset V) (x : ∀ v, X v) : ∀ v, X v :=
  fun v ↦ if v ∈ B then x v else x₀ v

/-- Alternating-sign Möbius log-linear interaction coefficient `ψ_A(x)` for a law `p` relative
to baseline state `x₀` (Wasserman, Theorem 19.1):
`ψ_A(x) = ∑_{B ⊆ A} (-1)^{|A \ B|} log p(override x₀ B x)`. -/
noncomputable def mobiusLogLinearCoeff
    (p : (∀ v, X v) → ℝ≥0) (x₀ : ∀ v, X v) (A : Finset V) (x : ∀ v, X v) : ℝ :=
  ∑ B ∈ A.powerset, (-1 : ℝ) ^ (A \ B).card * Real.log (p (override x₀ B x))

omit [Fintype V] in
/-- Each `ψ_A` depends only on the coordinates of `x` in `A`. -/
theorem dependsOn_mobiusLogLinearCoeff
    (p : (∀ v, X v) → ℝ≥0) (x₀ : ∀ v, X v) (A : Finset V) :
    DependsOn (mobiusLogLinearCoeff p x₀ A) (A : Set V) := by
  intro x x' h
  refine Finset.sum_congr rfl fun B hB ↦ ?_
  have hBA : B ⊆ A := mem_powerset.1 hB
  have hov : override x₀ B x = override x₀ B x' := by
    ext v
    by_cases hv : v ∈ B
    · simp [override, hv, h v (hBA hv)]
    · simp [override, hv]
  rw [hov]

omit [Fintype V] in
/-- The empty-set interaction coefficient is constant and equal to `log (p x₀)`. -/
@[simp]
theorem mobiusLogLinearCoeff_empty (p : (∀ v, X v) → ℝ≥0) (x₀ x : ∀ v, X v) :
    mobiusLogLinearCoeff p x₀ ∅ x = Real.log (p x₀) := by
  have hov : override x₀ ∅ x = x₀ := funext fun v ↦ by simp [override]
  simp [mobiusLogLinearCoeff, hov]

omit [Fintype V] in
private lemma mobiusLogLinearCoeff_eq_zero_of_flip
    {p : (∀ v, X v) → ℝ≥0} {x₀ x : ∀ v, X v}
    {A : Finset V} {c : V} (hc : c ∈ A)
    (hlog : ∀ B ∈ A.powerset,
      override x₀ (if c ∈ B then B.erase c else insert c B) x = override x₀ B x ∨
        p (override x₀ (if c ∈ B then B.erase c else insert c B) x) = p (override x₀ B x)) :
    mobiusLogLinearCoeff p x₀ A x = 0 := by
  let g : Finset V → Finset V := fun B ↦ if c ∈ B then B.erase c else insert c B
  refine Finset.sum_involution (fun B _ ↦ g B) ?_ ?_ ?_ ?_
  · intro B hB
    have hcard : (-1 : ℝ) ^ (A \ g B).card = - ((-1 : ℝ) ^ (A \ B).card) := by
      dsimp only [g]
      split_ifs with hcB
      · have heq : A \ B.erase c = insert c (A \ B) := by
          ext w
          simp only [Finset.mem_sdiff, mem_insert, mem_erase]
          constructor
          · intro hw
            by_cases hweq : w = c
            · exact Or.inl hweq
            · exact Or.inr ⟨hw.1, fun hwB ↦ hw.2 ⟨hweq, hwB⟩⟩
          · intro hw
            rcases hw with rfl | ⟨hwA, hwB⟩
            · exact ⟨hc, fun h ↦ h.1 rfl⟩
            · exact ⟨hwA, fun h ↦ hwB h.2⟩
        have hcnot : c ∉ A \ B := fun h ↦ (Finset.mem_sdiff.1 h).2 hcB
        rw [heq, card_insert_of_notMem hcnot, pow_succ, mul_neg_one]
      · have heq : A \ B = insert c (A \ insert c B) := by
          ext w
          simp only [Finset.mem_sdiff, mem_insert]
          constructor
          · intro hw
            by_cases hweq : w = c
            · exact Or.inl hweq
            · exact Or.inr ⟨hw.1, fun hmem ↦ by
                rcases hmem with rfl | hmemB
                · exact hweq rfl
                · exact hw.2 hmemB⟩
          · intro hw
            rcases hw with rfl | ⟨hwA, hwB⟩
            · exact ⟨hc, hcB⟩
            · exact ⟨hwA, fun hmem ↦ hwB (Or.inr hmem)⟩
        have hcnot : c ∉ A \ insert c B :=
          fun h ↦ (Finset.mem_sdiff.1 h).2 (mem_insert_self c B)
        rw [heq, card_insert_of_notMem hcnot, pow_succ, mul_neg_one, neg_neg]
    have hp_eq : p (override x₀ (g B) x) = p (override x₀ B x) := by
      rcases hlog B hB with heq | heq
      · exact congrArg p heq
      · exact heq
    rw [hcard, hp_eq]
    ring
  · intro B _ _
    dsimp only [g]
    split_ifs with hcB
    · intro h
      have : c ∈ B.erase c := h.symm ▸ hcB
      exact notMem_erase c B this
    · intro h
      have : c ∈ B := h ▸ mem_insert_self c B
      exact hcB this
  · intro B hB
    have hBA : B ⊆ A := mem_powerset.1 hB
    rw [mem_powerset]
    dsimp only [g]
    split_ifs
    · exact (Finset.erase_subset c B).trans hBA
    · exact insert_subset_iff.2 ⟨hc, hBA⟩
  · intro B _
    by_cases hcB : c ∈ B
    · simp only [g, hcB, ↓reduceIte, notMem_erase]
      exact insert_erase hcB
    · simp only [g, hcB, ↓reduceIte, mem_insert_self]
      exact erase_insert hcB

omit [Fintype V] in
/-- **Baseline Vanishing Condition** (Wasserman, Theorem 19.1):
if `x i = x₀ i` for some `i ∈ A`, then `mobiusLogLinearCoeff p x₀ A x = 0`. -/
theorem mobiusLogLinearCoeff_eq_zero_of_mem_eq (p : (∀ v, X v) → ℝ≥0) (x₀ : ∀ v, X v)
    {A : Finset V} {x : ∀ v, X v} (h : ∃ i ∈ A, x i = x₀ i) :
    mobiusLogLinearCoeff p x₀ A x = 0 := by
  obtain ⟨i, hiA, hxi⟩ := h
  refine mobiusLogLinearCoeff_eq_zero_of_flip hiA fun B _ ↦ Or.inl ?_
  ext w
  by_cases hwi : w = i
  · subst hwi
    split_ifs <;> simp [override, hxi]
  · split_ifs
    · simp [override, mem_erase, hwi]
    · simp [override, mem_insert, hwi]

omit [Fintype V] in
/-- If `f` depends only on `S` and `t` contains a coordinate outside `S`, then `ψ_t(f) = 0`. -/
theorem mobiusLogLinearCoeff_eq_zero_of_dependsOn {f : (∀ v, X v) → ℝ≥0}
    {S t : Finset V} (hf : DependsOn f (S : Set V)) (hnot : ∃ c ∈ t, c ∉ S)
    (x₀ x : ∀ v, X v) : mobiusLogLinearCoeff f x₀ t x = 0 := by
  obtain ⟨c, hct, hcS⟩ := hnot
  refine mobiusLogLinearCoeff_eq_zero_of_flip hct fun B _ ↦ Or.inr (hf fun w hwS ↦ ?_)
  have hwc : w ≠ c := fun h ↦ hcS (h ▸ hwS)
  split_ifs
  · simp [override, mem_erase, hwc]
  · simp [override, mem_insert, hwc]

omit [Fintype V] in
private lemma sum_powerset_neg_one_pow (S : Finset V) :
    ∑ D ∈ S.powerset, (-1 : ℝ) ^ D.card = if S = ∅ then 1 else 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha _ =>
    rw [powerset_insert, sum_union]
    · rw [sum_image]
      · have hne : insert a S ≠ ∅ := (insert_nonempty a S).ne_empty
        rw [ite_eq_right_iff.2 fun h ↦ absurd h hne]
        have hsum : ∑ D ∈ S.powerset, (-1 : ℝ) ^ (insert a D).card =
            - ∑ D ∈ S.powerset, (-1 : ℝ) ^ D.card := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun D hD ↦ ?_
          have haD : a ∉ D := fun h ↦ ha (mem_powerset.1 hD h)
          rw [card_insert_of_notMem haD, pow_succ, mul_neg_one]
        rw [hsum, add_neg_cancel]
      · intro D₁ hD₁ D₂ hD₂ heq
        have ha₁ : a ∉ D₁ := fun h ↦ ha (mem_powerset.1 hD₁ h)
        have ha₂ : a ∉ D₂ := fun h ↦ ha (mem_powerset.1 hD₂ h)
        have h := congrArg (·.erase a) heq
        rwa [erase_insert ha₁, erase_insert ha₂] at h
    · rw [disjoint_left]
      intro T hT1 hT2
      obtain ⟨D, -, rfl⟩ := mem_image.1 hT2
      exact ha (mem_powerset.1 hT1 (mem_insert_self a D))

/-- **Hierarchical Log-Linear Expansion** (Wasserman, Theorem 19.1):
every finite law `p` satisfies `log (p x) = ∑ A, mobiusLogLinearCoeff p x₀ A x`. -/
theorem log_linear_expansion (p : (∀ v, X v) → ℝ≥0) (x₀ x : ∀ v, X v) :
    Real.log (p x) = ∑ A : Finset V, mobiusLogLinearCoeff p x₀ A x := by
  symm
  simp only [mobiusLogLinearCoeff]
  have h1 : ∀ A : Finset V,
      ∑ B ∈ A.powerset, (-1 : ℝ) ^ (A \ B).card * Real.log (p (override x₀ B x)) =
        ∑ B : Finset V,
          if B ⊆ A then (-1 : ℝ) ^ (A \ B).card * Real.log (p (override x₀ B x)) else 0 := by
    intro A
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext B
    simp [mem_powerset]
  have hsum :
      ∑ A : Finset V, ∑ B ∈ A.powerset,
          (-1 : ℝ) ^ (A \ B).card * Real.log (p (override x₀ B x)) =
        ∑ A : Finset V, ∑ B : Finset V,
          if B ⊆ A then (-1 : ℝ) ^ (A \ B).card * Real.log (p (override x₀ B x)) else 0 :=
    Finset.sum_congr rfl fun A _ ↦ h1 A
  rw [hsum, Finset.sum_comm]
  have hinner (B : Finset V) :
      ∑ A : Finset V,
          (if B ⊆ A then (-1 : ℝ) ^ (A \ B).card * Real.log (p (override x₀ B x)) else 0) =
        (if B = univ then 1 else 0) * Real.log (p (override x₀ B x)) := by
    rw [← Finset.sum_filter, ← Finset.sum_mul]
    congr 1
    have hbij : ∑ A ∈ univ.filter (fun A : Finset V ↦ B ⊆ A), (-1 : ℝ) ^ (A \ B).card =
        ∑ D ∈ (univ \ B).powerset, (-1 : ℝ) ^ D.card := by
      refine Finset.sum_bij (fun A _ ↦ A \ B) ?_ ?_ ?_ ?_
      · intro A _
        rw [mem_powerset]
        exact sdiff_subset_sdiff (subset_univ A) Subset.rfl
      · intro A₁ hA₁ A₂ hA₂ heq
        have hBA₁ : B ⊆ A₁ := (mem_filter.1 hA₁).2
        have hBA₂ : B ⊆ A₂ := (mem_filter.1 hA₂).2
        rw [← union_sdiff_of_subset hBA₁, ← union_sdiff_of_subset hBA₂, heq]
      · intro D hD
        have hDB : D ⊆ univ \ B := mem_powerset.1 hD
        refine ⟨B ∪ D, mem_filter.2 ⟨mem_univ _, subset_union_left⟩, ?_⟩
        ext v
        simp only [Finset.mem_sdiff, mem_union]
        constructor
        · rintro ⟨hvB | hvD, hv⟩
          · exact absurd hvB hv
          · exact hvD
        · intro hvD
          exact ⟨Or.inr hvD, (Finset.mem_sdiff.1 (hDB hvD)).2⟩
      · intro _ _
        rfl
    rw [hbij, sum_powerset_neg_one_pow]
    have heq : (univ \ B = ∅) ↔ B = univ := by
      rw [sdiff_eq_empty_iff_subset]
      exact ⟨Subset.antisymm (subset_univ B), fun h ↦ h ▸ Subset.rfl⟩
    simp [heq]
  simp_rw [hinner]
  have hov : override x₀ univ x = x := funext fun v ↦ by simp [override]
  simp [hov]

/-- **Uniqueness of the Log-Linear Expansion** (Wasserman, Theorem 19.1):
any family `φ : Finset V → (∀ v, X v) → ℝ` satisfying coordinate dependence on `A`, the
baseline vanishing condition relative to `x₀`, and `log (p x) = ∑ A, φ A x` agrees identically
with `mobiusLogLinearCoeff p x₀`. -/
theorem log_linear_unique {p : (∀ v, X v) → ℝ≥0} {x₀ : ∀ v, X v}
    {φ : Finset V → (∀ v, X v) → ℝ}
    (hdep : ∀ A : Finset V, DependsOn (φ A) (A : Set V))
    (hbase : ∀ A : Finset V, ∀ x, (∃ i ∈ A, x i = x₀ i) → φ A x = 0)
    (hexp : ∀ x, Real.log (p x) = ∑ A : Finset V, φ A x) :
    ∀ A x, φ A x = mobiusLogLinearCoeff p x₀ A x := by
  intro C x
  have hB (B : Finset V) : Real.log (p (override x₀ B x)) = ∑ A ∈ B.powerset, φ A x := by
    rw [hexp (override x₀ B x)]
    have hsplit : ∑ A : Finset V, φ A (override x₀ B x) =
        ∑ A ∈ B.powerset, φ A (override x₀ B x) := by
      symm
      refine Finset.sum_subset (subset_univ _) fun A _ hA ↦ ?_
      rw [mem_powerset] at hA
      obtain ⟨i, hiA, hiB⟩ := not_subset.1 hA
      refine hbase A (override x₀ B x) ⟨i, hiA, ?_⟩
      simp [override, hiB]
    rw [hsplit]
    refine Finset.sum_congr rfl fun A hA ↦ hdep A fun v hvA ↦ ?_
    simp [override, mem_powerset.1 hA hvA]
  symm
  simp only [mobiusLogLinearCoeff]
  simp_rw [hB, Finset.mul_sum]
  have h1 : ∀ B ∈ C.powerset,
      ∑ A ∈ B.powerset, (-1 : ℝ) ^ (C \ B).card * φ A x =
        ∑ A ∈ C.powerset, if A ⊆ B then (-1 : ℝ) ^ (C \ B).card * φ A x else 0 := by
    intro B hB
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext A
    simp only [mem_filter, mem_powerset]
    exact ⟨fun hAB ↦ ⟨hAB.trans (mem_powerset.1 hB), hAB⟩, And.right⟩
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have hinner : ∀ A ∈ C.powerset,
      ∑ B ∈ C.powerset, (if A ⊆ B then (-1 : ℝ) ^ (C \ B).card * φ A x else 0) =
        if A = C then φ A x else 0 := by
    intro A hA
    have hAC : A ⊆ C := mem_powerset.1 hA
    rw [← Finset.sum_filter, ← Finset.sum_mul]
    have hbij : ∑ B ∈ C.powerset.filter (fun B ↦ A ⊆ B), (-1 : ℝ) ^ (C \ B).card =
        ∑ D ∈ (C \ A).powerset, (-1 : ℝ) ^ D.card := by
      refine Finset.sum_bij (fun B _ ↦ C \ B) ?_ ?_ ?_ ?_
      · intro B hB
        rw [mem_filter, mem_powerset] at hB
        rw [mem_powerset]
        exact sdiff_subset_sdiff Subset.rfl hB.2
      · intro B₁ hB₁ B₂ hB₂ heq
        rw [mem_filter, mem_powerset] at hB₁ hB₂
        rw [← Finset.sdiff_sdiff_eq_self hB₁.1, ← Finset.sdiff_sdiff_eq_self hB₂.1, heq]
      · intro D hD
        have hDCA : D ⊆ C \ A := mem_powerset.1 hD
        refine ⟨C \ D, mem_filter.2 ⟨mem_powerset.2 sdiff_subset, fun v hvA ↦ ?_⟩, ?_⟩
        · exact Finset.mem_sdiff.2 ⟨hAC hvA, fun hvD ↦ (Finset.mem_sdiff.1 (hDCA hvD)).2 hvA⟩
        · exact Finset.sdiff_sdiff_eq_self (hDCA.trans sdiff_subset)
      · intro _ _
        rfl
    rw [hbij, sum_powerset_neg_one_pow]
    have heq : (C \ A = ∅) ↔ A = C := by
      rw [sdiff_eq_empty_iff_subset]
      exact ⟨fun h ↦ Subset.antisymm hAC h, fun h ↦ h ▸ Subset.rfl⟩
    by_cases hCA : C \ A = ∅
    · rw [heq.1 hCA]
      simp
    · have hAC' : A ≠ C := fun h ↦ hCA (heq.2 h)
      simp [hCA, hAC']
  rw [Finset.sum_congr rfl hinner]
  simp

end LogLinearExpansion

section CondIndepCriteria

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]

private def combineAssign (B C : Finset V) (y₁ y₂ x : ∀ v, X v) : ∀ v, X v :=
  fun v ↦ if v ∈ B then y₁ v else if v ∈ C then y₂ v else x v

private lemma condIndep_of_partition_factorization {p g h : (∀ v, X v) → ℝ≥0}
    {A B C : Finset V} (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hU : A ∪ B ∪ C = univ)
    (hg : DependsOn g ((A ∪ B : Finset V) : Set V))
    (hh : DependsOn h ((A ∪ C : Finset V) : Set V))
    (hp : ∀ x, p x = g x * h x) :
    CondIndep p B C A := by
  rw [condIndep_iff]
  intro x'
  let F₁ : Finset (∀ v, X v) := univ.filter fun y ↦ ∀ v ∈ C ∪ A, y v = x' v
  let F₂ : Finset (∀ v, X v) := univ.filter fun y ↦ ∀ v ∈ B ∪ A, y v = x' v
  let F : Finset (∀ v, X v) := univ.filter fun y ↦ ∀ v ∈ A, y v = x' v
  have hC_m : margin p (C ∪ A) x' = (∑ y₁ ∈ F₁, g y₁) * h x' := by
    rw [margin_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y₁ hy₁ ↦ ?_
    rw [hp y₁, hh fun v hv ↦ (mem_filter.1 hy₁).2 v (by
      rcases mem_union.1 (Finset.mem_coe.1 hv) with hvA | hvC
      · exact mem_union_right C hvA
      · exact mem_union_left A hvC)]
  have hB_m : margin p (B ∪ A) x' = g x' * ∑ y₂ ∈ F₂, h y₂ := by
    rw [margin_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y₂ hy₂ ↦ ?_
    rw [hp y₂, hg fun v hv ↦ (mem_filter.1 hy₂).2 v (by
      rcases mem_union.1 (Finset.mem_coe.1 hv) with hvA | hvB
      · exact mem_union_right B hvA
      · exact mem_union_left A hvB)]
  have hBCA : B ∪ C ∪ A = univ := by
    rw [← hU]
    ext v
    simp only [mem_union]
    tauto
  have hABC_m : margin p (B ∪ C ∪ A) x' = g x' * h x' := by
    rw [hBCA, margin_univ, hp x']
  have hA_m : margin p A x' = (∑ y₁ ∈ F₁, g y₁) * ∑ y₂ ∈ F₂, h y₂ := by
    rw [margin_def, Finset.sum_mul_sum]
    change ∑ y ∈ F, p y = ∑ y₁ ∈ F₁, ∑ y₂ ∈ F₂, g y₁ * h y₂
    rw [← Finset.sum_product']
    refine Finset.sum_bij
      (fun y _ ↦ (fun v ↦ if v ∈ B then y v else x' v,
        fun v ↦ if v ∈ C then y v else x' v))
      ?_ ?_ ?_ ?_
    · intro y _
      rw [mem_product]
      refine ⟨mem_filter.2 ⟨mem_univ _, fun v hv ↦ ?_⟩,
        mem_filter.2 ⟨mem_univ _, fun v hv ↦ ?_⟩⟩
      · have hvB : v ∉ B := by
          rcases mem_union.1 hv with hvC | hvA
          · exact disjoint_right.1 hBC hvC
          · exact disjoint_left.1 hAB hvA
        simp [hvB]
      · have hvC : v ∉ C := by
          rcases mem_union.1 hv with hvB | hvA
          · exact disjoint_left.1 hBC hvB
          · exact disjoint_left.1 hAC hvA
        simp [hvC]
    · intro y hy y' hy' heq
      have hyA : ∀ v ∈ A, y v = x' v := (mem_filter.1 hy).2
      have hy'A : ∀ v ∈ A, y' v = x' v := (mem_filter.1 hy').2
      ext v
      have hvU : v ∈ A ∪ B ∪ C := hU ▸ mem_univ v
      rcases mem_union.1 hvU with hvAB | hvC
      · rcases mem_union.1 hvAB with hvA | hvB
        · exact (hyA v hvA).trans (hy'A v hvA).symm
        · have := congrArg (fun p : (∀ w, X w) × (∀ w, X w) ↦ p.1 v) heq
          simpa [hvB] using this
      · have := congrArg (fun p : (∀ w, X w) × (∀ w, X w) ↦ p.2 v) heq
        simpa [hvC] using this
    · rintro ⟨y₁, y₂⟩ hp12
      rw [mem_product] at hp12
      rcases hp12 with ⟨hy₁, hy₂⟩
      have hy₁CA := (mem_filter.1 hy₁).2
      have hy₂BA := (mem_filter.1 hy₂).2
      refine ⟨combineAssign B C y₁ y₂ x', ?_, ?_⟩
      · refine mem_filter.2 ⟨mem_univ _, fun v hvA ↦ ?_⟩
        have hvB : v ∉ B := disjoint_left.1 hAB hvA
        have hvC : v ∉ C := disjoint_left.1 hAC hvA
        simp [combineAssign, hvB, hvC]
      · refine Prod.ext (funext fun v ↦ ?_) (funext fun v ↦ ?_)
        · by_cases hvB : v ∈ B
          · simp [combineAssign, hvB]
          · simp only [hvB, ↓reduceIte]
            have hvU : v ∈ A ∪ B ∪ C := hU ▸ mem_univ v
            have hvCA : v ∈ C ∪ A := by
              rcases mem_union.1 hvU with hvAB | hvC
              · rcases mem_union.1 hvAB with hvA | h
                · exact mem_union_right C hvA
                · exact absurd h hvB
              · exact mem_union_left A hvC
            exact (hy₁CA v hvCA).symm
        · by_cases hvC : v ∈ C
          · have hvB : v ∉ B := disjoint_right.1 hBC hvC
            simp [combineAssign, hvB, hvC]
          · simp only [hvC, ↓reduceIte]
            have hvU : v ∈ A ∪ B ∪ C := hU ▸ mem_univ v
            have hvBA : v ∈ B ∪ A := by
              rcases mem_union.1 hvU with hvAB | h
              · rcases mem_union.1 hvAB with hvA | hvB
                · exact mem_union_right B hvA
                · exact mem_union_left A hvB
              · exact absurd h hvC
            exact (hy₂BA v hvBA).symm
    · intro y hy
      have hyA : ∀ v ∈ A, y v = x' v := (mem_filter.1 hy).2
      rw [hp y]
      have hg_eq : g y = g (fun v ↦ if v ∈ B then y v else x' v) := by
        refine hg fun v hv ↦ ?_
        rcases mem_union.1 (Finset.mem_coe.1 hv) with hvA | hvB
        · have hvB : v ∉ B := disjoint_left.1 hAB hvA
          simp [hvB, hyA v hvA]
        · simp [hvB]
      have hh_eq : h y = h (fun v ↦ if v ∈ C then y v else x' v) := by
        refine hh fun v hv ↦ ?_
        rcases mem_union.1 (Finset.mem_coe.1 hv) with hvA | hvC
        · have hvC : v ∉ C := disjoint_left.1 hAC hvA
          simp [hvC, hyA v hvA]
        · simp [hvC]
      rw [hg_eq, hh_eq]
  rw [hA_m, hABC_m, hB_m, hC_m]
  ring

/-- **Factorization Characterization of Conditional Independence** (Wasserman, Lemma 19.5):
for a partition `(A, B, C)` of `V` and a strictly positive law `p`, `B ⊥ C | A` holds if and
only if `p x = g x * h x` for positive functions `g` depending only on `A ∪ B` and `h` depending
only on `A ∪ C`. -/
theorem condIndep_iff_factorization {p : (∀ v, X v) → ℝ≥0} (hp : ∀ x, 0 < p x)
    {A B C : Finset V} (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hU : A ∪ B ∪ C = univ) :
    CondIndep p B C A ↔
      ∃ g h : (∀ v, X v) → ℝ≥0,
        DependsOn g ((A ∪ B : Finset V) : Set V) ∧
        DependsOn h ((A ∪ C : Finset V) : Set V) ∧
        ∀ x, 0 < g x ∧ 0 < h x ∧ p x = g x * h x := by
  constructor
  · intro hcond
    let g : (∀ v, X v) → ℝ≥0 := fun x ↦ margin p (A ∪ B) x
    let h : (∀ v, X v) → ℝ≥0 := fun x ↦ margin p (A ∪ C) x / margin p A x
    refine ⟨g, h, ?_, ?_, fun x ↦ ⟨?_, ?_, ?_⟩⟩
    · intro x x' hxx'
      exact dependsOn_margin fun v hv ↦ hxx' v (Finset.mem_coe.2 hv)
    · intro x x' hxx'
      dsimp only [h]
      have hAC_eq : margin p (A ∪ C) x = margin p (A ∪ C) x' :=
        dependsOn_margin fun v hv ↦ hxx' v (Finset.mem_coe.2 hv)
      have hA_eq : margin p A x = margin p A x' :=
        dependsOn_margin fun v hv ↦ hxx' v (Finset.mem_coe.2 (mem_union_left C hv))
      rw [hAC_eq, hA_eq]
    · exact (hp x).trans_le le_margin
    · exact div_pos ((hp x).trans_le le_margin) ((hp x).trans_le le_margin)
    · have hci := condIndep_iff.1 hcond x
      have hBCA : B ∪ C ∪ A = univ := by
        rw [← hU]
        ext v
        simp only [mem_union]
        tauto
      rw [hBCA, margin_univ, union_comm B A, union_comm C A] at hci
      have hmA_pos : margin p A x ≠ 0 := ((hp x).trans_le le_margin).ne'
      dsimp only [g, h]
      rw [mul_div_assoc', ← hci, mul_div_cancel_left₀ _ hmA_pos]
  · rintro ⟨g, h, hg, hh, hprod⟩
    exact condIndep_of_partition_factorization hAB hAC hBC hU hg hh fun x ↦ (hprod x).2.2

/-- **Conditional Independence via Vanishing Cross-Terms** (Wasserman, Theorem 19.4):
for a partition `(A, B, C)` of `V`, a strictly positive law `p`, and baseline `x₀`,
`B ⊥ C | A` holds if and only if every interaction term `ψ_t(x)` whose index set `t` intersects
both `B` and `C` vanishes identically. -/
theorem condIndep_iff_cross_psi_zero {p : (∀ v, X v) → ℝ≥0} (hp : ∀ x, 0 < p x)
    (x₀ : ∀ v, X v) {A B C : Finset V} (hAB : Disjoint A B) (hAC : Disjoint A C)
    (hBC : Disjoint B C) (hU : A ∪ B ∪ C = univ) :
    CondIndep p B C A ↔
      ∀ t : Finset V, (∃ b ∈ B, b ∈ t) → (∃ c ∈ C, c ∈ t) →
        ∀ x, mobiusLogLinearCoeff p x₀ t x = 0 := by
  rw [condIndep_iff_factorization hp hAB hAC hBC hU]
  constructor
  · rintro ⟨g, h, hg, hh, hprod⟩ t ⟨b, hbB, hbt⟩ ⟨c, hcC, hct⟩ x
    let φ : Finset V → (∀ v, X v) → ℝ :=
      fun s y ↦ mobiusLogLinearCoeff g x₀ s y + mobiusLogLinearCoeff h x₀ s y
    have hφ_eq : ∀ s y, φ s y = mobiusLogLinearCoeff p x₀ s y := by
      refine log_linear_unique (fun s ↦ ?_) (fun s y hy ↦ ?_) (fun y ↦ ?_)
      · intro y y' hyy'
        dsimp only [φ]
        rw [dependsOn_mobiusLogLinearCoeff g x₀ s hyy',
          dependsOn_mobiusLogLinearCoeff h x₀ s hyy']
      · dsimp only [φ]
        rw [mobiusLogLinearCoeff_eq_zero_of_mem_eq g x₀ hy,
          mobiusLogLinearCoeff_eq_zero_of_mem_eq h x₀ hy, add_zero]
      · dsimp only [φ]
        rw [Finset.sum_add_distrib, ← log_linear_expansion g x₀ y,
          ← log_linear_expansion h x₀ y]
        obtain ⟨hgpos, hhpos, hp_eq⟩ := hprod y
        rw [hp_eq, NNReal.coe_mul,
          Real.log_mul (by exact_mod_cast hgpos.ne') (by exact_mod_cast hhpos.ne')]
    have hc_not : c ∉ A ∪ B := by
      intro hmem
      rcases mem_union.1 hmem with hcA | hcB
      · exact disjoint_right.1 hAC hcC hcA
      · exact disjoint_right.1 hBC hcC hcB
    have hb_not : b ∉ A ∪ C := by
      intro hmem
      rcases mem_union.1 hmem with hbA | hbC
      · exact disjoint_right.1 hAB hbB hbA
      · exact disjoint_left.1 hBC hbB hbC
    have hg0 := mobiusLogLinearCoeff_eq_zero_of_dependsOn hg ⟨c, hct, hc_not⟩ x₀ x
    have hh0 := mobiusLogLinearCoeff_eq_zero_of_dependsOn hh ⟨b, hbt, hb_not⟩ x₀ x
    rw [← hφ_eq t x]
    simp [φ, hg0, hh0]
  · intro hzero
    let S₁ : Finset (Finset V) := univ.filter fun t ↦ t ⊆ A ∪ B
    let S₂ : Finset (Finset V) := univ.filter fun t ↦ ¬ (t ⊆ A ∪ B) ∧ t ⊆ A ∪ C
    let g : (∀ v, X v) → ℝ≥0 := fun x ↦
      Real.toNNReal (Real.exp (∑ t ∈ S₁, mobiusLogLinearCoeff p x₀ t x))
    let h : (∀ v, X v) → ℝ≥0 := fun x ↦
      Real.toNNReal (Real.exp (∑ t ∈ S₂, mobiusLogLinearCoeff p x₀ t x))
    refine ⟨g, h, ?_, ?_, fun x ↦ ⟨?_, ?_, ?_⟩⟩
    · intro x x' hxx'
      apply NNReal.coe_injective
      dsimp only [g]
      rw [Real.coe_toNNReal _ (Real.exp_pos _).le, Real.coe_toNNReal _ (Real.exp_pos _).le]
      congr 1
      refine Finset.sum_congr rfl fun t ht ↦
        dependsOn_mobiusLogLinearCoeff p x₀ t fun v hv ↦ ?_
      exact hxx' v (Finset.mem_coe.2 ((mem_filter.1 ht).2 hv))
    · intro x x' hxx'
      apply NNReal.coe_injective
      dsimp only [h]
      rw [Real.coe_toNNReal _ (Real.exp_pos _).le, Real.coe_toNNReal _ (Real.exp_pos _).le]
      congr 1
      refine Finset.sum_congr rfl fun t ht ↦
        dependsOn_mobiusLogLinearCoeff p x₀ t fun v hv ↦ ?_
      exact hxx' v (Finset.mem_coe.2 ((mem_filter.1 ht).2.2 hv))
    · exact Real.toNNReal_pos.2 (Real.exp_pos _)
    · exact Real.toNNReal_pos.2 (Real.exp_pos _)
    · apply NNReal.coe_injective
      rw [NNReal.coe_mul]
      dsimp only [g, h]
      rw [Real.coe_toNNReal _ (Real.exp_pos _).le, Real.coe_toNNReal _ (Real.exp_pos _).le,
        ← Real.exp_add]
      have hdisjS : Disjoint S₁ S₂ := by
        rw [Finset.disjoint_left]
        intro t ht1 ht2
        exact (mem_filter.1 ht2).2.1 (mem_filter.1 ht1).2
      have hsum_split :
          (∑ t ∈ S₁, mobiusLogLinearCoeff p x₀ t x) +
            (∑ t ∈ S₂, mobiusLogLinearCoeff p x₀ t x) =
            ∑ t : Finset V, mobiusLogLinearCoeff p x₀ t x := by
        rw [← Finset.sum_union hdisjS]
        refine Finset.sum_subset (subset_univ _) fun t _ ht ↦ ?_
        simp only [S₁, S₂, mem_union, mem_filter, mem_univ, true_and, not_or, not_and] at ht
        obtain ⟨c, hct, hcAB⟩ := not_subset.1 ht.1
        obtain ⟨b, hbt, hbAC⟩ := not_subset.1 (ht.2 ht.1)
        have hcC : c ∈ C := by
          have hcU : c ∈ A ∪ B ∪ C := hU ▸ mem_univ c
          rcases mem_union.1 hcU with h | hcC
          · exact absurd h hcAB
          · exact hcC
        have hbB : b ∈ B := by
          have hbU : b ∈ A ∪ B ∪ C := hU ▸ mem_univ b
          rcases mem_union.1 hbU with hbAB | hbC
          · rcases mem_union.1 hbAB with hbA | hbB
            · exact absurd (mem_union_left C hbA) hbAC
            · exact hbB
          · exact absurd (mem_union_right A hbC) hbAC
        exact hzero t ⟨b, hbB, hbt⟩ ⟨c, hcC, hct⟩ x
      rw [hsum_split, ← log_linear_expansion p x₀ x,
        Real.exp_log (NNReal.coe_pos.2 (hp x))]

end CondIndepCriteria

section HierarchicalAndGraphical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A strictly positive probability mass function `p` belongs to the **log-linear model**
specified by interaction class `M : Finset (Finset V)` relative to baseline `x₀` if all
interaction coefficients `ψ_t` with `t ∉ M` and `t ≠ ∅` vanish identically. The intercept
`ψ_∅` (the log normalizing constant) is always left unconstrained so the model is nonempty for
every `M : Finset (Finset V)`, including when `∅ ∉ M`. -/
def InLogLinearModel {X : V → Type*} [∀ v, Fintype (X v)] (x₀ : ∀ v, X v)
    (M : Finset (Finset V)) (p : (∀ v, X v) → ℝ≥0) : Prop :=
  (∀ x, 0 < p x) ∧ (∑ x, p x = 1) ∧
    ∀ t ∉ M, t ≠ ∅ → ∀ x, mobiusLogLinearCoeff p x₀ t x = 0

/-- Exempting `∅` makes `InLogLinearModel x₀ M` equivalent to
`InLogLinearModel x₀ (insert ∅ M)`. -/
theorem inLogLinearModel_iff_insert_empty {X : V → Type*} [∀ v, Fintype (X v)]
    (x₀ : ∀ v, X v) (M : Finset (Finset V)) (p : (∀ v, X v) → ℝ≥0) :
    InLogLinearModel x₀ M p ↔ InLogLinearModel x₀ (insert ∅ M) p := by
  constructor
  · rintro ⟨hp_pos, hp_sum, hp_m⟩
    refine ⟨hp_pos, hp_sum, fun t ht ht_ne x ↦ ?_⟩
    rw [mem_insert, not_or] at ht
    exact hp_m t ht.2 ht_ne x
  · rintro ⟨hp_pos, hp_sum, hp_m⟩
    refine ⟨hp_pos, hp_sum, fun t ht ht_ne x ↦ ?_⟩
    exact hp_m t (by simp [ht, ht_ne]) ht_ne x

/-- The **downward closure** of a generating class `gen : Finset (Finset V)`: all subsets of
elements of `gen`. -/
def downwardClosure (gen : Finset (Finset V)) : Finset (Finset V) :=
  univ.filter fun s ↦ ∃ g ∈ gen, s ⊆ g

/-- **Hierarchical Log-Linear Model** (Wasserman, Definition 19.8):
an interaction class `M : Finset (Finset V)` is hierarchical if it is downward closed under set
inclusion (`∀ t ∈ M, ∀ s ⊆ t, s ∈ M`). -/
def IsHierarchicalModel (M : Finset (Finset V)) : Prop :=
  ∀ t ∈ M, ∀ s ⊆ t, s ∈ M

/-- Every model generated from a generating class by `downwardClosure` is hierarchical. -/
theorem isHierarchicalModel_downwardClosure (gen : Finset (Finset V)) :
    IsHierarchicalModel (downwardClosure gen) := by
  intro t ht s hst
  obtain ⟨g, hg, htg⟩ := (mem_filter.1 ht).2
  exact mem_filter.2 ⟨mem_univ _, g, hg, hst.trans htg⟩

omit [Fintype V] [DecidableEq V] in
/-- The **interaction graph** of an interaction class `M` (Wasserman, Section 19.2):
distinct vertices `u ≠ v` are adjacent iff they co-occur in some active interaction term
`t ∈ M`. -/
def interactionGraph (M : Finset (Finset V)) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ t ∈ M, u ∈ t ∧ v ∈ t
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, let ⟨t, htM, hu, hv⟩ := h.2; ⟨t, htM, hv, hu⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

omit [Fintype V] [DecidableEq V] in
/-- **Graphical Log-Linear Model** (Wasserman, Definition 19.6):
an interaction class `M` is graphical if its active interaction terms are precisely the cliques
of its interaction graph `interactionGraph M`. -/
def IsGraphicalModel (M : Finset (Finset V)) : Prop :=
  ∀ t : Finset V, t ∈ M ↔ (interactionGraph M).IsClique (t : Set V)

omit [Fintype V] [DecidableEq V] in
/-- Characterization of graphical models as clique sets of simple graphs. -/
theorem isGraphicalModel_iff_exists_simpleGraph (M : Finset (Finset V)) :
    IsGraphicalModel M ↔
      ∃ G : SimpleGraph V, ∀ t : Finset V, t ∈ M ↔ G.IsClique (t : Set V) := by
  classical
  constructor
  · intro hM
    exact ⟨interactionGraph M, hM⟩
  · rintro ⟨G, hG⟩
    have hgraph : interactionGraph M = G := by
      ext u v
      simp only [interactionGraph]
      constructor
      · rintro ⟨huv, t, htM, hu, hv⟩
        exact (hG t).1 htM hu hv huv
      · intro hadj
        refine ⟨G.ne_of_adj hadj, {u, v}, (hG {u, v}).2 ?_, by simp, by simp⟩
        rw [Finset.coe_pair]
        exact SimpleGraph.isClique_pair.2 fun _ ↦ hadj
    dsimp only [IsGraphicalModel]
    rw [hgraph]
    exact hG

/-- The graphical interaction class induced by an undirected graph `G`: all cliques of `G`. -/
noncomputable def graphicalModelOfSimpleGraph (G : SimpleGraph V) : Finset (Finset V) := by
  classical
  exact univ.filter fun C ↦ G.IsClique (C : Set V)

/-- For every undirected graph `G`, `graphicalModelOfSimpleGraph G` is a graphical model. -/
theorem isGraphicalModel_of_simpleGraph (G : SimpleGraph V) :
    IsGraphicalModel (graphicalModelOfSimpleGraph G) := by
  classical
  refine (isGraphicalModel_iff_exists_simpleGraph _).2 ⟨G, fun t ↦ ?_⟩
  simp [graphicalModelOfSimpleGraph]

omit [Fintype V] [DecidableEq V] in
/-- **Graphical Implies Hierarchical** (Wasserman, Lemma 19.9):
every graphical log-linear model is hierarchical. -/
theorem graphical_is_hierarchical {M : Finset (Finset V)} (hM : IsGraphicalModel M) :
    IsHierarchicalModel M := by
  intro t ht s hst
  exact (hM s).2 (((hM t).1 ht).subset (Finset.coe_subset.2 hst))

/-- The 3-vertex pairwise-interaction model `{{0, 1}, {1, 2}, {0, 2}}` without the 3-way
interaction `{0, 1, 2}` (Wasserman, Example 19.10). -/
def pairwiseTriangleModel : Finset (Finset (Fin 3)) :=
  downwardClosure {{0, 1}, {1, 2}, {0, 2}}

/-- **Hierarchical Does Not Imply Graphical** (Wasserman, Lemma 19.9 / Section 19.2):
the 3-vertex pairwise model `pairwiseTriangleModel` is hierarchical, has complete interaction
graph `⊤` (`K₃`), and is not graphical because `{0, 1, 2}` is a clique of `K₃` omitted from
`pairwiseTriangleModel`. -/
theorem hierarchical_not_graphical_counterexample :
    IsHierarchicalModel pairwiseTriangleModel ∧
      interactionGraph pairwiseTriangleModel = ⊤ ∧
      ¬ IsGraphicalModel pairwiseTriangleModel := by
  have hadj_univ : ∀ u v : Fin 3, u ≠ v →
      (interactionGraph pairwiseTriangleModel).Adj u v := by
    intro u v huv
    refine ⟨huv, {u, v}, mem_filter.2 ⟨mem_univ _, ?_⟩, by simp, by simp⟩
    fin_cases u <;> fin_cases v
    · exact absurd rfl huv
    · exact ⟨{0, 1}, by simp, Subset.rfl⟩
    · exact ⟨{0, 2}, by simp, Subset.rfl⟩
    · exact ⟨{0, 1}, by simp, by
        intro w hw; simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl <;> simp⟩
    · exact absurd rfl huv
    · exact ⟨{1, 2}, by simp, Subset.rfl⟩
    · exact ⟨{0, 2}, by simp, by
        intro w hw; simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl <;> simp⟩
    · exact ⟨{1, 2}, by simp, by
        intro w hw; simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl <;> simp⟩
    · exact absurd rfl huv
  refine ⟨isHierarchicalModel_downwardClosure _, ?_, ?_⟩
  · ext u v
    simp only [SimpleGraph.top_adj]
    exact ⟨fun h ↦ h.1, fun huv ↦ hadj_univ u v huv⟩
  · intro hg
    have hclique : (interactionGraph pairwiseTriangleModel).IsClique
        ((univ : Finset (Fin 3)) : Set _) := fun u _ v _ huv ↦ hadj_univ u v huv
    have huniv_mem : (univ : Finset (Fin 3)) ∈ pairwiseTriangleModel := (hg univ).2 hclique
    obtain ⟨g, hg_mem, hsub⟩ := (mem_filter.1 huniv_mem).2
    simp only [mem_insert, mem_singleton] at hg_mem
    rcases hg_mem with rfl | rfl | rfl
    · have : (2 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) := hsub (mem_univ 2)
      simp at this
    · have : (0 : Fin 3) ∈ ({1, 2} : Finset (Fin 3)) := hsub (mem_univ 0)
      simp at this
    · have : (1 : Fin 3) ∈ ({0, 2} : Finset (Fin 3)) := hsub (mem_univ 1)
      simp at this

end HierarchicalAndGraphical

section DevianceAndWilks

section Deviance

variable {ι : Type*} [Fintype ι]

/-- **Multinomial / Contingency Table Log-Likelihood** (up to the multinomial normalizing
constant `log(N! / ∏ n(x)!)`): `ℓ(q) = ∑_{n(x) ≠ 0} n(x) log q(x)`. -/
noncomputable def tableLogLik (n : ι → ℕ) (q : ι → ℝ) : ℝ :=
  ∑ x ∈ univ.filter (fun x ↦ n x ≠ 0), (n x : ℝ) * Real.log (q x)

/-- **Saturated Cell Probability Estimate** `p̂_sat(x) = n(x) / ∑ y, n(y)`. -/
noncomputable def saturatedProb (n : ι → ℕ) (x : ι) : ℝ :=
  (n x : ℝ) / ((∑ y : ι, n y : ℕ) : ℝ)

/-- **Saturated MLE Log-Likelihood** `ℓ̂_sat = tableLogLik n (saturatedProb n)` (Wasserman,
Section 19.3). -/
noncomputable def saturatedLogLik (n : ι → ℕ) : ℝ :=
  tableLogLik n (saturatedProb n)

/-- **Gibbs / Saturated MLE Optimality**: for any probability distribution `q` strictly positive
on observed cells, `tableLogLik n q ≤ saturatedLogLik n`. -/
theorem tableLogLik_le_saturatedLogLik (n : ι → ℕ) {q : ι → ℝ} (hq_nn : ∀ x, 0 ≤ q x)
    (hq_sum : ∑ x : ι, q x = 1) (hq_supp : ∀ x, n x ≠ 0 → 0 < q x) :
    tableLogLik n q ≤ saturatedLogLik n := by
  by_cases hN : ∑ y : ι, n y = 0
  · have hzero : ∀ x, n x = 0 := fun x ↦
      Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ x)).trans
        hN.le)
    simp [tableLogLik, saturatedLogLik, hzero]
  have hN_pos : 0 < ∑ y : ι, n y := Nat.pos_of_ne_zero hN
  set N : ℕ := ∑ y : ι, n y
  set S : Finset ι := univ.filter fun x ↦ n x ≠ 0
  have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hterm : ∀ x ∈ S,
      (n x : ℝ) * Real.log (q x) - (n x : ℝ) * Real.log (saturatedProb n x) ≤
        (N : ℝ) * q x - (n x : ℝ) := by
    intro x hx
    have hx_ne : n x ≠ 0 := (mem_filter.1 hx).2
    have hnx_pos : (0 : ℝ) < n x := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hx_ne)
    have hp_pos : 0 < saturatedProb n x := div_pos hnx_pos hN_real
    have hq_pos : 0 < q x := hq_supp x hx_ne
    have hlog := Real.log_le_sub_one_of_pos (div_pos hq_pos hp_pos)
    rw [Real.log_div hq_pos.ne' hp_pos.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hnx_pos.le
    have hx_eq : (n x : ℝ) * (q x / saturatedProb n x - 1) = (N : ℝ) * q x - (n x : ℝ) := by
      simp only [saturatedProb]
      change (n x : ℝ) * (q x / ((n x : ℝ) / (N : ℝ)) - 1) = (N : ℝ) * q x - (n x : ℝ)
      field_simp [hnx_pos.ne', hN_real.ne']
    linarith
  have hsum_le : ∑ x ∈ S, ((n x : ℝ) * Real.log (q x) -
      (n x : ℝ) * Real.log (saturatedProb n x)) ≤
      ∑ x ∈ S, ((N : ℝ) * q x - (n x : ℝ)) :=
    Finset.sum_le_sum hterm
  have hqS : ∑ x ∈ S, q x ≤ ∑ x : ι, q x := Finset.sum_le_univ_sum_of_nonneg hq_nn
  have hxS : ∑ x ∈ S, (n x : ℝ) = ∑ x : ι, (n x : ℝ) := by
    refine Finset.sum_subset (filter_subset _ _) fun x _ hx ↦ ?_
    simp only [S, mem_filter, mem_univ, true_and, not_not] at hx
    simp [hx]
  have hbound : ∑ x ∈ S, ((N : ℝ) * q x - (n x : ℝ)) ≤ 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hxS]
    have hqn : (N : ℝ) * ∑ x ∈ S, q x ≤ (N : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left (hq_sum ▸ hqS) hN_real.le
    have hxn : ∑ x : ι, (n x : ℝ) = (N : ℝ) := by simp [N]
    linarith
  rw [Finset.sum_sub_distrib] at hsum_le
  have hdiff : tableLogLik n q - saturatedLogLik n ≤ 0 := hsum_le.trans hbound
  linarith

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]

private lemma uniform_inLogLinearModel [∀ v, Nonempty (X v)] (x₀ : ∀ v, X v)
    (M : Finset (Finset V)) :
    InLogLinearModel x₀ M
      (fun _ : ∀ v, X v ↦ ((Fintype.card (∀ v, X v) : ℝ≥0)⁻¹)) := by
  have hcard_pos : 0 < Fintype.card (∀ v, X v) := Fintype.card_pos
  have hcard_ne : (Fintype.card (∀ v, X v) : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hcard_pos.ne'
  refine ⟨fun _ ↦ inv_pos.2 (Nat.cast_pos.2 hcard_pos), ?_, ?_⟩
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hcard_ne]
  · intro t _ ht_ne x
    obtain ⟨c, hct⟩ := Finset.ne_empty_iff_nonempty.1 ht_ne
    refine mobiusLogLinearCoeff_eq_zero_of_dependsOn (S := ∅) (fun _ _ _ ↦ rfl)
      ⟨c, hct, notMem_empty c⟩ x₀ x

/-- **Submodel MLE Log-Likelihood** `ℓ̂(M)`: the supremum of `tableLogLik n q` over all strictly
positive PMFs `q` in the log-linear model `M` relative to `x₀`. -/
noncomputable def submodelLogLik (x₀ : ∀ v, X v) (M : Finset (Finset V))
    (n : (∀ v, X v) → ℕ) : ℝ :=
  sSup {ℓ : ℝ | ∃ q : (∀ v, X v) → ℝ≥0,
    InLogLinearModel x₀ M q ∧ ℓ = tableLogLik n (fun x ↦ (q x : ℝ))}

/-- **Deviance of a Log-Linear Submodel** (Wasserman, Definition 19.13):
`D(M) = 2 (ℓ̂_sat - ℓ̂(M))`. -/
noncomputable def deviance (x₀ : ∀ v, X v) (M : Finset (Finset V))
    (n : (∀ v, X v) → ℕ) : ℝ :=
  2 * (saturatedLogLik n - submodelLogLik x₀ M n)

private lemma submodelLogLik_bddAbove (x₀ : ∀ v, X v) (M : Finset (Finset V))
    (n : (∀ v, X v) → ℕ) :
    BddAbove {ℓ : ℝ | ∃ q : (∀ v, X v) → ℝ≥0,
      InLogLinearModel x₀ M q ∧ ℓ = tableLogLik n (fun x ↦ (q x : ℝ))} := by
  refine ⟨saturatedLogLik n, ?_⟩
  rintro ℓ ⟨q, ⟨hq_pos, hq_sum, _⟩, rfl⟩
  exact tableLogLik_le_saturatedLogLik n (fun x ↦ (q x).coe_nonneg)
    (by exact_mod_cast hq_sum) (fun x _ ↦ NNReal.coe_pos.2 (hq_pos x))

/-- **Nonnegativity of the Deviance** (Wasserman, Definition 19.13 / Theorem 19.14):
for every interaction class `M` (including `∅ ∉ M`, since `ψ_∅` is unconstrained),
`0 ≤ deviance x₀ M n`. -/
theorem deviance_nonneg [∀ v, Nonempty (X v)] (x₀ : ∀ v, X v) (M : Finset (Finset V))
    (n : (∀ v, X v) → ℕ) : 0 ≤ deviance x₀ M n := by
  have hne : {ℓ : ℝ | ∃ q : (∀ v, X v) → ℝ≥0,
      InLogLinearModel x₀ M q ∧ ℓ = tableLogLik n (fun x ↦ (q x : ℝ))}.Nonempty :=
    ⟨_, _, uniform_inLogLinearModel x₀ M, rfl⟩
  have hle : submodelLogLik x₀ M n ≤ saturatedLogLik n :=
    csSup_le hne fun _ ⟨q, ⟨hq_pos, hq_sum, _⟩, hℓ⟩ ↦ hℓ ▸
      tableLogLik_le_saturatedLogLik n (fun x ↦ (q x).coe_nonneg)
        (by exact_mod_cast hq_sum) (fun x _ ↦ NNReal.coe_pos.2 (hq_pos x))
  rw [deviance]
  linarith

/-- **Nesting Monotonicity of the Deviance**:
if `M₀ ⊆ M₁`, then `deviance x₀ M₁ n ≤ deviance x₀ M₀ n`. -/
theorem deviance_antitone_in_model [∀ v, Nonempty (X v)] (x₀ : ∀ v, X v)
    {M₀ M₁ : Finset (Finset V)} (hsub : M₀ ⊆ M₁)
    (n : (∀ v, X v) → ℕ) :
    deviance x₀ M₁ n ≤ deviance x₀ M₀ n := by
  have hne₀ : {ℓ : ℝ | ∃ q : (∀ v, X v) → ℝ≥0,
      InLogLinearModel x₀ M₀ q ∧ ℓ = tableLogLik n (fun x ↦ (q x : ℝ))}.Nonempty :=
    ⟨_, _, uniform_inLogLinearModel x₀ M₀, rfl⟩
  have hset : {ℓ : ℝ | ∃ q : (∀ v, X v) → ℝ≥0,
        InLogLinearModel x₀ M₀ q ∧ ℓ = tableLogLik n (fun x ↦ (q x : ℝ))} ⊆
      {ℓ : ℝ | ∃ q : (∀ v, X v) → ℝ≥0,
        InLogLinearModel x₀ M₁ q ∧ ℓ = tableLogLik n (fun x ↦ (q x : ℝ))} := by
    rintro ℓ ⟨q, ⟨hq_pos, hq_sum, hq_m⟩, rfl⟩
    exact ⟨q, ⟨hq_pos, hq_sum, fun t ht ht_ne x ↦
      hq_m t (fun h ↦ ht (hsub h)) ht_ne x⟩, rfl⟩
  have hle : submodelLogLik x₀ M₀ n ≤ submodelLogLik x₀ M₁ n :=
    csSup_le_csSup (submodelLogLik_bddAbove x₀ M₁ n) hne₀ hset
  simp only [deviance]
  linarith

omit [Fintype ι] in
private lemma tendsto_finset_sum' {α κ : Type*} [AddCommMonoid α] [TopologicalSpace α]
    [ContinuousAdd α] {l : Filter κ} (s : Finset ι) {f : ι → κ → α} {a : ι → α}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun k ↦ ∑ i ∈ s, f i k) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (mem_insert_of_mem hj))

/-- For the saturated log-linear model (`M = univ`), the deviance vanishes identically when
`∑ x, n x > 0`. -/
theorem deviance_univ_eq_zero [∀ v, Nonempty (X v)] (x₀ : ∀ v, X v) (n : (∀ v, X v) → ℕ)
    (hN : 0 < ∑ x, n x) : deviance x₀ Finset.univ n = 0 := by
  set N : ℕ := ∑ x, n x
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hcard_pos : 0 < Fintype.card (∀ v, X v) := Fintype.card_pos
  have hcard_ne : (Fintype.card (∀ v, X v) : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hcard_pos.ne'
  have hle_sat : submodelLogLik x₀ Finset.univ n ≤ saturatedLogLik n := by
    refine csSup_le ⟨_, _, uniform_inLogLinearModel x₀ Finset.univ, rfl⟩ ?_
    rintro ℓ ⟨q, ⟨hq_pos, hq_sum, _⟩, rfl⟩
    exact tableLogLik_le_saturatedLogLik n (fun x ↦ (q x).coe_nonneg) (by exact_mod_cast hq_sum)
      (fun x _ ↦ NNReal.coe_pos.2 (hq_pos x))
  have hge_sat : saturatedLogLik n ≤ submodelLogLik x₀ Finset.univ n := by
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    let qε : ℝ → (∀ v, X v) → ℝ≥0 := fun δ x ↦
      Real.toNNReal ((1 - δ) * saturatedProb n x + δ / (Fintype.card (∀ v, X v) : ℝ))
    have hq_mem : ∀ δ ∈ Set.Ioo (0 : ℝ) 1,
        InLogLinearModel x₀ Finset.univ (qε δ) := by
      intro δ hδ
      refine ⟨fun x ↦ Real.toNNReal_pos.2 ?_, ?_, fun t ht _ ↦ absurd (mem_univ t) ht⟩
      · have h1 : 0 ≤ (1 - δ) * saturatedProb n x :=
          mul_nonneg (sub_nonneg.2 hδ.2.le) (div_nonneg (Nat.cast_nonneg _) hN_pos.le)
        have h2 : 0 < δ / (Fintype.card (∀ v, X v) : ℝ) :=
          div_pos hδ.1 (Nat.cast_pos.2 hcard_pos)
        linarith
      · apply NNReal.coe_injective
        rw [NNReal.coe_sum, NNReal.coe_one]
        have hsum_sat : ∑ x : ∀ v, X v, saturatedProb n x = 1 := by
          simp only [saturatedProb, ← Finset.sum_div]
          have : ∑ x : ∀ v, X v, (n x : ℝ) = (N : ℝ) := by simp [N]
          rw [this, div_self hN_pos.ne']
        have hnonneg :
            ∀ x, 0 ≤ (1 - δ) * saturatedProb n x + δ / Fintype.card (∀ v, X v) := by
          intro x
          exact add_nonneg (mul_nonneg (sub_nonneg.2 hδ.2.le)
            (div_nonneg (Nat.cast_nonneg _) hN_pos.le))
            (div_nonneg hδ.1.le (Nat.cast_nonneg _))
        simp_rw [qε, Real.coe_toNNReal _ (hnonneg _), Finset.sum_add_distrib, ← Finset.mul_sum,
          hsum_sat, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hcr : (Fintype.card (∀ v, X v) : ℝ) ≠ 0 := by exact_mod_cast hcard_ne
        field_simp [hcr]
        ring
    have hlim : Tendsto (fun δ : ℝ ↦ tableLogLik n fun x ↦ (qε δ x : ℝ)) (𝓝[>] 0)
        (𝓝 (saturatedLogLik n)) := by
      simp only [tableLogLik, saturatedLogLik]
      refine tendsto_finset_sum' _ fun x hx ↦ ?_
      have hnx_ne : n x ≠ 0 := (mem_filter.1 hx).2
      have hsat_pos : 0 < saturatedProb n x :=
        div_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hnx_ne)) hN_pos
      refine Tendsto.const_mul (n x : ℝ) ?_
      have ht_inner : Tendsto
          (fun δ : ℝ ↦ (1 - δ) * saturatedProb n x + δ / (Fintype.card (∀ v, X v) : ℝ))
          (𝓝[>] 0) (𝓝 (saturatedProb n x)) := by
        have hc : Continuous fun δ : ℝ ↦
            (1 - δ) * saturatedProb n x + δ / (Fintype.card (∀ v, X v) : ℝ) := by fun_prop
        have h0 : Tendsto (fun δ : ℝ ↦
            (1 - δ) * saturatedProb n x + δ / (Fintype.card (∀ v, X v) : ℝ))
            (𝓝 0) (𝓝 ((1 - 0) * saturatedProb n x + 0 / (Fintype.card (∀ v, X v) : ℝ))) :=
          hc.continuousAt.tendsto
        simp only [sub_zero, one_mul, zero_div, add_zero] at h0
        exact h0.mono_left nhdsWithin_le_nhds
      have ht_coe :
          Tendsto (fun δ : ℝ ↦ (qε δ x : ℝ)) (𝓝[>] 0) (𝓝 (saturatedProb n x)) := by
        have h1 : Tendsto (fun δ : ℝ ↦ ((Real.toNNReal
              ((1 - δ) * saturatedProb n x + δ / (Fintype.card (∀ v, X v) : ℝ)) : ℝ≥0) :
              ℝ))
            (𝓝[>] 0) (𝓝 ((Real.toNNReal (saturatedProb n x) : ℝ≥0) : ℝ)) :=
          (NNReal.continuous_coe.tendsto _).comp
            ((continuous_real_toNNReal.tendsto _).comp ht_inner)
        rwa [Real.coe_toNNReal (saturatedProb n x) hsat_pos.le] at h1
      exact (Real.continuousAt_log hsat_pos.ne').tendsto.comp ht_coe
    have hev := hlim.eventually (Metric.ball_mem_nhds (saturatedLogLik n) hε)
    obtain ⟨δ, hδ_lim, hδ_int⟩ := (hev.and (Ioo_mem_nhdsGT zero_lt_one)).exists
    have hle' : tableLogLik n (fun x ↦ (qε δ x : ℝ)) ≤ submodelLogLik x₀ Finset.univ n :=
      le_csSup (submodelLogLik_bddAbove x₀ Finset.univ n) ⟨qε δ, hq_mem δ hδ_int, rfl⟩
    rw [Real.dist_eq] at hδ_lim
    linarith [(abs_lt.1 hδ_lim).1]
  rw [deviance, le_antisymm hle_sat hge_sat, sub_self, mul_zero]

/-- A strictly positive PMF `qHat` is a **submodel MLE** for `M` given cell counts `n` if
`qHat` belongs to `M` and maximizes `tableLogLik n` over all PMFs in `M`. -/
def IsSubmodelMLE (x₀ : ∀ v, X v) (M : Finset (Finset V)) (n : (∀ v, X v) → ℕ)
    (qHat : (∀ v, X v) → ℝ≥0) : Prop :=
  InLogLinearModel x₀ M qHat ∧
    ∀ q : (∀ v, X v) → ℝ≥0, InLogLinearModel x₀ M q →
      tableLogLik n (fun x ↦ (q x : ℝ)) ≤ tableLogLik n (fun x ↦ (qHat x : ℝ))

/-- **Exact Algebraic Formula for the Deviance** (Wasserman, Definition 19.13):
for any submodel MLE `qHat` with fitted expected cell counts `μ̂(x) = N q̂(x)`
(`N = ∑ y, n y > 0`), `deviance x₀ M n = 2 * ∑_{n(x) ≠ 0} n(x) * log (n(x) / μ̂(x))`. -/
theorem deviance_eq_two_sum_log_ratio (x₀ : ∀ v, X v) (M : Finset (Finset V))
    (n : (∀ v, X v) → ℕ) (hN : 0 < ∑ y, n y) {qHat : (∀ v, X v) → ℝ≥0}
    (hmle : IsSubmodelMLE x₀ M n qHat) :
    deviance x₀ M n =
      2 * ∑ x ∈ univ.filter (fun x ↦ n x ≠ 0),
        (n x : ℝ) * Real.log ((n x : ℝ) / ((∑ y, n y : ℕ) * (qHat x : ℝ))) := by
  have hsub_eq : submodelLogLik x₀ M n = tableLogLik n (fun x ↦ (qHat x : ℝ)) := by
    apply le_antisymm
    · refine csSup_le ⟨_, qHat, hmle.1, rfl⟩ ?_
      rintro ℓ ⟨q, hqM, rfl⟩
      exact hmle.2 q hqM
    · exact le_csSup (submodelLogLik_bddAbove x₀ M n) ⟨qHat, hmle.1, rfl⟩
  rw [deviance, hsub_eq, saturatedLogLik, tableLogLik, tableLogLik, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hnx_pos : (0 : ℝ) < n x := Nat.cast_pos.2 (Nat.pos_of_ne_zero (mem_filter.1 hx).2)
  have hN_pos : (0 : ℝ) < ∑ y, n y := Nat.cast_pos.2 hN
  have hq_pos : (0 : ℝ) < qHat x := NNReal.coe_pos.2 (hmle.1.1 x)
  have hsat_pos : 0 < saturatedProb n x := div_pos hnx_pos hN_pos
  rw [← mul_sub, ← Real.log_div hsat_pos.ne' hq_pos.ne']
  congr 2
  simp only [saturatedProb]
  field_simp [hN_pos.ne', hq_pos.ne']

/-- Topological closure of `InLogLinearModel x₀ M` in `(∀ v, X v) → ℝ≥0`, allowing
boundary PMFs with zero cell probabilities (e.g., when some contingency cells have count `0`). -/
def InLogLinearModelClosure {X : V → Type*} [∀ v, Fintype (X v)] (x₀ : ∀ v, X v)
    (M : Finset (Finset V)) (q : (∀ v, X v) → ℝ≥0) : Prop :=
  q ∈ closure {p : (∀ v, X v) → ℝ≥0 | InLogLinearModel x₀ M p}

theorem InLogLinearModel.mem_closure {x₀ : ∀ v, X v} {M : Finset (Finset V)}
    {q : (∀ v, X v) → ℝ≥0} (hq : InLogLinearModel x₀ M q) :
    InLogLinearModelClosure x₀ M q :=
  subset_closure hq

theorem inLogLinearModelClosure_sum_eq_one {x₀ : ∀ v, X v} {M : Finset (Finset V)}
    {q : (∀ v, X v) → ℝ≥0} (hq : InLogLinearModelClosure x₀ M q) :
    ∑ x, q x = 1 := by
  have hclosed : IsClosed {p : (∀ v, X v) → ℝ≥0 | ∑ x, p x = 1} :=
    isClosed_eq (by fun_prop) continuous_const
  exact closure_minimal (s := {p | InLogLinearModel x₀ M p}) (fun _ hp ↦ hp.2.1) hclosed hq

/-- Extended (possibly boundary) **submodel MLE** for `M` given cell counts `n`:
`qHat` lies in `InLogLinearModelClosure x₀ M`, is positive on observed cells
(`∀ x, n x ≠ 0 → 0 < qHat x`), and maximizes `tableLogLik n` over `M`. -/
def IsExtendedSubmodelMLE (x₀ : ∀ v, X v) (M : Finset (Finset V)) (n : (∀ v, X v) → ℕ)
    (qHat : (∀ v, X v) → ℝ≥0) : Prop :=
  InLogLinearModelClosure x₀ M qHat ∧
    (∀ x, n x ≠ 0 → 0 < qHat x) ∧
    ∀ q : (∀ v, X v) → ℝ≥0, InLogLinearModel x₀ M q →
      tableLogLik n (fun x ↦ (q x : ℝ)) ≤ tableLogLik n (fun x ↦ (qHat x : ℝ))

theorem IsSubmodelMLE.isExtendedSubmodelMLE {x₀ : ∀ v, X v} {M : Finset (Finset V)}
    {n : (∀ v, X v) → ℕ} {qHat : (∀ v, X v) → ℝ≥0}
    (hmle : IsSubmodelMLE x₀ M n qHat) :
    IsExtendedSubmodelMLE x₀ M n qHat :=
  ⟨hmle.1.mem_closure, fun x _ ↦ hmle.1.1 x, hmle.2⟩

private lemma continuousAt_tableLogLik_nnreal (n : (∀ v, X v) → ℕ)
    {q : (∀ v, X v) → ℝ≥0} (hq : ∀ x, n x ≠ 0 → 0 < q x) :
    ContinuousAt
      (fun p : (∀ v, X v) → ℝ≥0 ↦ tableLogLik n (fun x ↦ (p x : ℝ))) q := by
  classical
  unfold tableLogLik
  refine tendsto_finset_sum' _ fun x hx ↦ ?_
  have hqx_pos : (0 : ℝ) < (q x : ℝ) := NNReal.coe_pos.2 (hq x (mem_filter.1 hx).2)
  have hcoe : Continuous (fun p : (∀ v, X v) → ℝ≥0 ↦ (p x : ℝ)) := by fun_prop
  exact (continuousAt_const.mul (hcoe.continuousAt.log hqx_pos.ne')).tendsto

theorem tableLogLik_le_submodelLogLik_of_closure (x₀ : ∀ v, X v) (M : Finset (Finset V))
    (n : (∀ v, X v) → ℕ) {q : (∀ v, X v) → ℝ≥0}
    (hq_clos : InLogLinearModelClosure x₀ M q) (hq_pos : ∀ x, n x ≠ 0 → 0 < q x) :
    tableLogLik n (fun x ↦ (q x : ℝ)) ≤ submodelLogLik x₀ M n := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  set L : ℝ := tableLogLik n (fun x ↦ (q x : ℝ))
  have hcont : ContinuousAt
      (fun p : (∀ v, X v) → ℝ≥0 ↦ tableLogLik n (fun x ↦ (p x : ℝ))) q :=
    continuousAt_tableLogLik_nnreal n hq_pos
  have hpre : {p : (∀ v, X v) → ℝ≥0 | L < tableLogLik n (fun x ↦ (p x : ℝ)) + ε} ∈
      𝓝 q := by
    have hlt : L - ε < L := sub_lt_self L hε
    have hpre0 := hcont.preimage_mem_nhds (Ioi_mem_nhds hlt)
    refine Filter.mem_of_superset hpre0 fun p hp ↦ ?_
    have hp' : L - ε < tableLogLik n (fun x ↦ (p x : ℝ)) := hp
    change L < tableLogLik n (fun x ↦ (p x : ℝ)) + ε
    linarith
  rw [InLogLinearModelClosure, mem_closure_iff_nhds] at hq_clos
  obtain ⟨p, hp_nhds, hp_M⟩ := hq_clos _ hpre
  have hp_le : tableLogLik n (fun x ↦ (p x : ℝ)) ≤ submodelLogLik x₀ M n :=
    le_csSup (submodelLogLik_bddAbove x₀ M n) ⟨p, hp_M, rfl⟩
  have hp_lt : L < tableLogLik n (fun x ↦ (p x : ℝ)) + ε := hp_nhds
  linarith

/-- Any `IsExtendedSubmodelMLE` maximizes `tableLogLik n` over all distributions in
`InLogLinearModelClosure x₀ M` that are strictly positive on observed cells (`n x ≠ 0`). -/
theorem isExtendedSubmodelMLE_maximizes_closure (x₀ : ∀ v, X v) (M : Finset (Finset V))
    (n : (∀ v, X v) → ℕ) {qHat : (∀ v, X v) → ℝ≥0}
    (hmle : IsExtendedSubmodelMLE x₀ M n qHat)
    {q : (∀ v, X v) → ℝ≥0} (hq_clos : InLogLinearModelClosure x₀ M q)
    (hq_pos : ∀ x, n x ≠ 0 → 0 < q x) :
    tableLogLik n (fun x ↦ (q x : ℝ)) ≤ tableLogLik n (fun x ↦ (qHat x : ℝ)) := by
  have h1 : tableLogLik n (fun x ↦ (q x : ℝ)) ≤ submodelLogLik x₀ M n :=
    tableLogLik_le_submodelLogLik_of_closure x₀ M n hq_clos hq_pos
  obtain ⟨p₀, hp₀⟩ := closure_nonempty_iff.mp ⟨qHat, hmle.1⟩
  have h2 : submodelLogLik x₀ M n ≤ tableLogLik n (fun x ↦ (qHat x : ℝ)) :=
    csSup_le ⟨_, p₀, hp₀, rfl⟩ fun _ ⟨p, hp_M, hℓ⟩ ↦ hℓ ▸ hmle.2.2 p hp_M
  exact h1.trans h2

/-- **Exact Algebraic Formula for the Deviance at Boundary MLEs** (Wasserman, Definition 19.13):
for any extended (possibly boundary) submodel MLE `qHat` with fitted expected cell counts
`μ̂(x) = N q̂(x)` (`N = ∑ y, n y > 0`),
`deviance x₀ M n = 2 * ∑_{n(x) ≠ 0} n(x) * log (n(x) / μ̂(x))`. -/
theorem deviance_eq_two_sum_log_ratio_of_isExtendedSubmodelMLE (x₀ : ∀ v, X v)
    (M : Finset (Finset V)) (n : (∀ v, X v) → ℕ) (hN : 0 < ∑ y, n y)
    {qHat : (∀ v, X v) → ℝ≥0} (hmle : IsExtendedSubmodelMLE x₀ M n qHat) :
    deviance x₀ M n =
      2 * ∑ x ∈ univ.filter (fun x ↦ n x ≠ 0),
        (n x : ℝ) * Real.log ((n x : ℝ) / ((∑ y, n y : ℕ) * (qHat x : ℝ))) := by
  have hsub_ge : tableLogLik n (fun x ↦ (qHat x : ℝ)) ≤ submodelLogLik x₀ M n :=
    tableLogLik_le_submodelLogLik_of_closure x₀ M n hmle.1 hmle.2.1
  obtain ⟨p₀, hp₀⟩ := closure_nonempty_iff.mp ⟨qHat, hmle.1⟩
  have hsub_le : submodelLogLik x₀ M n ≤ tableLogLik n (fun x ↦ (qHat x : ℝ)) := by
    refine csSup_le ⟨_, p₀, hp₀, rfl⟩ ?_
    rintro _ ⟨q, hqM, rfl⟩
    exact hmle.2.2 q hqM
  rw [deviance, le_antisymm hsub_le hsub_ge, saturatedLogLik, tableLogLik, tableLogLik,
    ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hnx_ne : n x ≠ 0 := (mem_filter.1 hx).2
  have hnx_pos : (0 : ℝ) < n x := Nat.cast_pos.2 (Nat.pos_of_ne_zero hnx_ne)
  have hN_pos : (0 : ℝ) < ∑ y, n y := Nat.cast_pos.2 hN
  have hq_pos : (0 : ℝ) < qHat x := NNReal.coe_pos.2 (hmle.2.1 x hnx_ne)
  have hsat_pos : 0 < saturatedProb n x := div_pos hnx_pos hN_pos
  rw [← mul_sub, ← Real.log_div hsat_pos.ne' hq_pos.ne']
  congr 2
  simp only [saturatedProb]
  field_simp [hN_pos.ne', hq_pos.ne']

/-- The saturated empirical probability vector `Real.toNNReal (saturatedProb n x)` is always an
extended (possibly boundary) MLE for `M = Finset.univ` whenever `∑ y, n y > 0`, even when some
cells have count `n x = 0`. -/
theorem saturatedProb_isExtendedSubmodelMLE [∀ v, Nonempty (X v)] (x₀ : ∀ v, X v)
    (n : (∀ v, X v) → ℕ) (hN : 0 < ∑ y, n y) :
    IsExtendedSubmodelMLE x₀ Finset.univ n (fun x ↦ Real.toNNReal (saturatedProb n x)) := by
  have hN_pos : (0 : ℝ) < ∑ y, n y := Nat.cast_pos.2 hN
  have hcard_pos : 0 < Fintype.card (∀ v, X v) := Fintype.card_pos
  have hcard_ne : (Fintype.card (∀ v, X v) : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hcard_pos.ne'
  let qHat : (∀ v, X v) → ℝ≥0 := fun x ↦ Real.toNNReal (saturatedProb n x)
  have hsat_nn (x : ∀ v, X v) : 0 ≤ saturatedProb n x :=
    div_nonneg (Nat.cast_nonneg _) hN_pos.le
  let qε : ℝ → (∀ v, X v) → ℝ≥0 := fun δ x ↦
    Real.toNNReal ((1 - δ) * saturatedProb n x + δ / (Fintype.card (∀ v, X v) : ℝ))
  have hqε_mem : ∀ δ ∈ Set.Ioo (0 : ℝ) 1, InLogLinearModel x₀ Finset.univ (qε δ) := by
    intro δ hδ
    refine ⟨fun x ↦ Real.toNNReal_pos.2 ?_, ?_, fun t ht _ ↦ absurd (mem_univ t) ht⟩
    · have h1 : 0 ≤ (1 - δ) * saturatedProb n x :=
        mul_nonneg (sub_nonneg.2 hδ.2.le) (hsat_nn x)
      have h2 : 0 < δ / (Fintype.card (∀ v, X v) : ℝ) :=
        div_pos hδ.1 (Nat.cast_pos.2 hcard_pos)
      linarith
    · apply NNReal.coe_injective
      rw [NNReal.coe_sum, NNReal.coe_one]
      have hsum_sat : ∑ x : ∀ v, X v, saturatedProb n x = 1 := by
        simp only [saturatedProb, ← Finset.sum_div, ← Nat.cast_sum]
        exact div_self hN_pos.ne'
      have hnonneg :
          ∀ x, 0 ≤ (1 - δ) * saturatedProb n x + δ / Fintype.card (∀ v, X v) := fun x ↦
        add_nonneg (mul_nonneg (sub_nonneg.2 hδ.2.le) (hsat_nn x))
          (div_nonneg hδ.1.le (Nat.cast_nonneg _))
      simp_rw [qε, Real.coe_toNNReal _ (hnonneg _), Finset.sum_add_distrib, ← Finset.mul_sum,
        hsum_sat, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hcr : (Fintype.card (∀ v, X v) : ℝ) ≠ 0 := by exact_mod_cast hcard_ne
      field_simp [hcr]
      ring
  have hqε_tend : Tendsto qε (𝓝[>] 0) (𝓝 qHat) := by
    rw [tendsto_pi_nhds]
    intro x
    have hcont : Continuous fun δ : ℝ ↦
        (1 - δ) * saturatedProb n x + δ / (Fintype.card (∀ v, X v) : ℝ) := by fun_prop
    have h0 : Tendsto
        (fun δ : ℝ ↦ (1 - δ) * saturatedProb n x + δ / (Fintype.card (∀ v, X v) : ℝ))
        (𝓝[>] 0) (𝓝 (saturatedProb n x)) := by
      have h0' : Tendsto
          (fun δ : ℝ ↦ (1 - δ) * saturatedProb n x + δ / (Fintype.card (∀ v, X v) : ℝ))
          (𝓝 0) (𝓝 ((1 - 0) * saturatedProb n x + 0 / (Fintype.card (∀ v, X v) : ℝ))) :=
        hcont.continuousAt.tendsto
      simp only [sub_zero, one_mul, zero_div, add_zero] at h0'
      exact h0'.mono_left nhdsWithin_le_nhds
    exact tendsto_real_toNNReal h0
  refine ⟨mem_closure_of_tendsto hqε_tend
      (Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) fun _ h ↦ hqε_mem _ h), ?_, ?_⟩
  · intro x hnx
    exact Real.toNNReal_pos.2 (div_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hnx)) hN_pos)
  · intro q hq
    have h_eq : (fun x ↦ (qHat x : ℝ)) = saturatedProb n := by
      ext x
      exact Real.coe_toNNReal (saturatedProb n x) (hsat_nn x)
    rw [h_eq]
    exact tableLogLik_le_saturatedLogLik n (fun x ↦ (q x).coe_nonneg)
      (by exact_mod_cast hq.2.1) fun x _ ↦ NNReal.coe_pos.2 (hq.1 x)

/-- **Existence of an Extended (Possibly Boundary) Submodel MLE**:
for every interaction class `M : Finset (Finset V)` (even when `∅ ∉ M`) and any cell counts
`n`, there exists `qHat` in `InLogLinearModelClosure x₀ M` achieving the submodel MLE. -/
theorem exists_isExtendedSubmodelMLE [∀ v, Nonempty (X v)] (x₀ : ∀ v, X v)
    (M : Finset (Finset V)) (n : (∀ v, X v) → ℕ) :
    ∃ qHat : (∀ v, X v) → ℝ≥0, IsExtendedSubmodelMLE x₀ M n qHat := by
  classical
  let u₀ : (∀ v, X v) → ℝ≥0 := fun _ ↦ (Fintype.card (∀ v, X v) : ℝ≥0)⁻¹
  have hu₀_M : InLogLinearModel x₀ M u₀ := uniform_inLogLinearModel x₀ M
  set L₀ : ℝ := tableLogLik n (fun x ↦ (u₀ x : ℝ))
  set δ : ℝ≥0 := Real.toNNReal (Real.exp L₀)
  have hδ_pos : 0 < δ := Real.toNNReal_pos.2 (Real.exp_pos L₀)
  have hδ_le (q : (∀ v, X v) → ℝ≥0) (hq_sum : ∑ x, q x = 1)
      (hq_pos : ∀ x, n x ≠ 0 → 0 < q x)
      (hq_ge : L₀ ≤ tableLogLik n (fun x ↦ (q x : ℝ))) :
      ∀ x, n x ≠ 0 → δ ≤ q x := by
    intro x hnx
    set S := univ.filter (fun y : ∀ v, X v ↦ n y ≠ 0)
    have hxS : x ∈ S := mem_filter.2 ⟨mem_univ x, hnx⟩
    have hq_le1 (y : ∀ v, X v) : (q y : ℝ) ≤ 1 := by
      have h1 : q y ≤ ∑ z, q z := Finset.single_le_sum (fun z _ ↦ bot_le) (mem_univ y)
      exact_mod_cast h1.trans_eq hq_sum
    have hlog_nonpos (y : ∀ v, X v) (hy : n y ≠ 0) : Real.log (q y : ℝ) ≤ 0 :=
      Real.log_nonpos (q y).coe_nonneg (hq_le1 y)
    have hterm_le (y : ∀ v, X v) (hy : n y ≠ 0) : (n y : ℝ) * Real.log (q y : ℝ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (hlog_nonpos y hy)
    have hsum_split :
        tableLogLik n (fun y ↦ (q y : ℝ)) =
          (n x : ℝ) * Real.log (q x : ℝ) +
            ∑ y ∈ S.erase x, (n y : ℝ) * Real.log (q y : ℝ) := by
      unfold tableLogLik
      exact (Finset.add_sum_erase S (fun y ↦ (n y : ℝ) * Real.log (q y : ℝ)) hxS).symm
    have hrest_nonpos : ∑ y ∈ S.erase x, (n y : ℝ) * Real.log (q y : ℝ) ≤ 0 :=
      Finset.sum_nonpos fun y hy ↦ hterm_le y (mem_filter.1 (Finset.erase_subset _ _ hy)).2
    have hnx_ge1 : (1 : ℝ) ≤ (n x : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hnx
    have hx_mul_le : (n x : ℝ) * Real.log (q x : ℝ) ≤ Real.log (q x : ℝ) := by
      nlinarith [hlog_nonpos x hnx, hnx_ge1]
    have hL_le_log : L₀ ≤ Real.log (q x : ℝ) := by linarith
    have hexp_le : Real.exp L₀ ≤ (q x : ℝ) := by
      calc Real.exp L₀ ≤ Real.exp (Real.log (q x : ℝ)) := Real.exp_le_exp.mpr hL_le_log
        _ = (q x : ℝ) := Real.exp_log (NNReal.coe_pos.2 (hq_pos x hnx))
    exact Real.toNNReal_le_iff_le_coe.2 hexp_le
  let K : Set ((∀ v, X v) → ℝ≥0) := closure {p | InLogLinearModel x₀ M p}
  let K' : Set ((∀ v, X v) → ℝ≥0) := K ∩ {q | ∀ x, n x ≠ 0 → δ ≤ q x}
  have hu₀_mem : u₀ ∈ K' :=
    ⟨hu₀_M.mem_closure, hδ_le u₀ hu₀_M.2.1 (fun x _ ↦ hu₀_M.1 x) le_rfl⟩
  have hK'_compact : IsCompact K' := by
    have hK_sub_Icc : K ⊆ Set.Icc (0 : (∀ v, X v) → ℝ≥0) 1 := by
      refine closure_minimal (fun p hp ↦ ⟨fun _ ↦ bot_le, fun x ↦ ?_⟩) isClosed_Icc
      exact (Finset.single_le_sum (fun z _ ↦ bot_le) (mem_univ x)).trans_eq hp.2.1
    have hclosed_box :
        IsClosed {q : (∀ v, X v) → ℝ≥0 | ∀ x, n x ≠ 0 → δ ≤ q x} := by
      rw [show {q : (∀ v, X v) → ℝ≥0 | ∀ x, n x ≠ 0 → δ ≤ q x} =
          ⋂ x : ∀ v, X v, {q | n x ≠ 0 → δ ≤ q x} by ext q; simp]
      refine isClosed_iInter fun x ↦ ?_
      by_cases hnx : n x = 0
      · simp [hnx]
      · have hset : {q : (∀ v, X v) → ℝ≥0 | n x ≠ 0 → δ ≤ q x} =
            (fun q ↦ q x) ⁻¹' Set.Ici δ := by
          ext q
          simp [hnx]
        rw [hset]
        exact isClosed_Ici.preimage (continuous_apply x)
    exact isCompact_Icc.of_isClosed_subset (isClosed_closure.inter hclosed_box)
      (Set.inter_subset_left.trans hK_sub_Icc)
  have hK'_cont :
      ContinuousOn
        (fun q : (∀ v, X v) → ℝ≥0 ↦ tableLogLik n (fun x ↦ (q x : ℝ))) K' :=
    fun q hq ↦ (continuousAt_tableLogLik_nnreal n fun x hx ↦
      lt_of_lt_of_le hδ_pos (hq.2 x hx)).continuousWithinAt
  obtain ⟨qHat, hqHat_K', hqHat_max⟩ :=
    hK'_compact.exists_isMaxOn ⟨u₀, hu₀_mem⟩ hK'_cont
  refine ⟨qHat, hqHat_K'.1, fun x hnx ↦ lt_of_lt_of_le hδ_pos (hqHat_K'.2 x hnx),
    fun q hqM ↦ ?_⟩
  by_cases hq_ge : L₀ ≤ tableLogLik n (fun x ↦ (q x : ℝ))
  · exact hqHat_max ⟨hqM.mem_closure, hδ_le q hqM.2.1 (fun x _ ↦ hqM.1 x) hq_ge⟩
  · exact (le_of_lt (not_le.1 hq_ge)).trans (hqHat_max hu₀_mem)

end Deviance

section WilksChiSquared

variable {ι Ω Ω' Ω'' : Type*} [Fintype ι] [DecidableEq ι]
  [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace Ω'']
  {μ : Measure Ω} {μ' : Measure Ω'} {μ'' : Measure Ω''}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] [IsProbabilityMeasure μ'']

/-- The Fisher-information whitening matrix `W = diag(p⁻¹/²)` for strictly positive cell
probabilities `p : StdSimplex NNReal ι`. -/
noncomputable def whiteningMatrix (p : StdSimplex NNReal ι) : Matrix ι ι ℝ :=
  Matrix.diagonal fun i ↦ (√(p.weights i : ℝ))⁻¹

/-- Unit vector `u = (√p_i)_{i ∈ ι}` whose orthogonal complement is the multinomial score
tangent space. -/
noncomputable def sqrtProbVec (p : StdSimplex NNReal ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦ √(p.weights i : ℝ)

omit [DecidableEq ι] in
private lemma norm_sq_sqrtProbVec (p : StdSimplex NNReal ι) : ‖sqrtProbVec p‖ ^ 2 = 1 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  have hsum : ∑ i : ι, (sqrtProbVec p i) ^ 2 = ∑ i : ι, (p.weights i : ℝ) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [sqrtProbVec, Real.sq_sqrt (p.weights i).coe_nonneg]
  rw [hsum]
  exact_mod_cast p.total_of_fintype

omit [Fintype ι] [DecidableEq ι] in
private lemma sqrtProbVec_ne_zero [Finite ι] (p : StdSimplex NNReal ι) :
    sqrtProbVec p ≠ 0 := by
  let _ : Fintype ι := Fintype.ofFinite ι
  intro h
  have := norm_sq_sqrtProbVec p
  rw [h, norm_zero, zero_pow two_ne_zero] at this
  exact zero_ne_one this

omit [DecidableEq ι] in
private lemma finrank_orth_sqrtProbVec (p : StdSimplex NNReal ι) :
    Module.finrank ℝ (Submodule.span ℝ {sqrtProbVec p})ᗮ = Fintype.card ι - 1 := by
  have hsum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {sqrtProbVec p})
  have hspan : Module.finrank ℝ (Submodule.span ℝ {sqrtProbVec p}) = 1 :=
    finrank_span_singleton (sqrtProbVec_ne_zero p)
  have hE : Module.finrank ℝ (EuclideanSpace ℝ ι) = Fintype.card ι :=
    finrank_euclideanSpace
  omega

omit [Fintype ι] in
private lemma multinomialCov_posSemidef [Finite ι] (p : StdSimplex NNReal ι) :
    (Matrix.diagonal (fun i ↦ (p.weights i : ℝ)) -
      Matrix.vecMulVec (fun i ↦ (p.weights i : ℝ))
        fun i ↦ (p.weights i : ℝ)).PosSemidef := by
  let _ : Fintype ι := Fintype.ofFinite ι
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub,
      Matrix.diagonal_transpose, Matrix.transpose_vecMulVec]
  · rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub]
    set m : ℝ := ∑ i : ι, (p.weights i : ℝ) * v i
    have hnonneg : 0 ≤ ∑ i : ι, (p.weights i : ℝ) * (v i - m) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (p.weights i).coe_nonneg (sq_nonneg _)
    have hexpand : ∑ i : ι, (p.weights i : ℝ) * (v i - m) ^ 2 =
        (∑ i : ι, v i * ((p.weights i : ℝ) * v i)) - m * m := by
      have hsum_p : ∑ i : ι, (p.weights i : ℝ) = 1 := by exact_mod_cast p.total_of_fintype
      calc ∑ i : ι, (p.weights i : ℝ) * (v i - m) ^ 2
          = ∑ i : ι, (v i * ((p.weights i : ℝ) * v i) - 2 * m * ((p.weights i : ℝ) * v i) +
              m ^ 2 * (p.weights i : ℝ)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            ring
        _ = (∑ i : ι, v i * ((p.weights i : ℝ) * v i)) - 2 * m * m + m ^ 2 * 1 := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
              hsum_p, m]
        _ = (∑ i : ι, v i * ((p.weights i : ℝ) * v i)) - m * m := by ring
    have hdot1 : v ⬝ᵥ (Matrix.diagonal fun i ↦ (p.weights i : ℝ)).mulVec v =
        ∑ i : ι, v i * ((p.weights i : ℝ) * v i) := by
      simp [dotProduct, Matrix.mulVec_diagonal]
    have hdot2 : v ⬝ᵥ (Matrix.vecMulVec (fun i ↦ (p.weights i : ℝ))
        (fun i ↦ (p.weights i : ℝ))).mulVec v = m * m := by
      simp only [Matrix.vecMulVec_mulVec, dotProduct, Pi.smul_apply, MulOpposite.smul_eq_mul_unop,
        MulOpposite.unop_op]
      calc ∑ i : ι, v i * ((p.weights i : ℝ) * ∑ j : ι, (p.weights j : ℝ) * v j)
          = ∑ i : ι, ((p.weights i : ℝ) * v i) * m := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              dsimp only [m]
              ring
        _ = (∑ i : ι, (p.weights i : ℝ) * v i) * m := (Finset.sum_mul _ _ _).symm
        _ = m * m := rfl
    rw [hdot1, hdot2, ← hexpand]
    exact hnonneg

omit [IsProbabilityMeasure μ'] in
private lemma hasLaw_whitened_proj_chiSquared (p : StdSimplex NNReal ι)
    (hp : ∀ i, 0 < p.weights i) {Z : Ω' → EuclideanSpace ℝ ι}
    (hZ : HasLaw Z
      (multivariateGaussian 0
        (Matrix.diagonal (fun i ↦ (p.weights i : ℝ)) -
          Matrix.vecMulVec (fun i ↦ (p.weights i : ℝ)) fun i ↦ (p.weights i : ℝ))) μ')
    (K : Submodule ℝ (EuclideanSpace ℝ ι))
    (hK : K ≤ (Submodule.span ℝ {sqrtProbVec p})ᗮ) :
    HasLaw
      (fun ω ↦ ‖K.orthogonalProjectionOnto ((whiteningMatrix p).toEuclideanLin (Z ω))‖ ^ 2)
      (TauCeti.Probability.chiSquaredMeasure (Module.finrank ℝ K)) μ' := by
  let S : Matrix ι ι ℝ :=
    Matrix.diagonal (fun i ↦ (p.weights i : ℝ)) -
      Matrix.vecMulVec (fun i ↦ (p.weights i : ℝ)) fun i ↦ (p.weights i : ℝ)
  have hS : S.PosSemidef := multinomialCov_posSemidef p
  let P_K : Matrix ι ι ℝ :=
    Matrix.toEuclideanLin.symm
      (K.starProjection : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι)
  have hPK_lin : P_K.toEuclideanLin = (K.starProjection : EuclideanSpace ℝ ι →ₗ[ℝ] _) :=
    Matrix.toEuclideanLin.apply_symm_apply _
  have hPK_u : P_K.mulVec (sqrtProbVec p).ofLp = 0 := by
    have hmem : sqrtProbVec p ∈ Kᗮ := by
      rw [Submodule.mem_orthogonal]
      intro y hy
      have hy_orth := hK hy
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hy_orth
      exact hy_orth
    have hproj : K.starProjection (sqrtProbVec p) = 0 :=
      (Submodule.starProjection_apply_eq_zero_iff K).2 hmem
    have hlin : P_K.toEuclideanLin (sqrtProbVec p) = 0 := by
      rw [hPK_lin]
      exact hproj
    have := congrArg WithLp.ofLp hlin
    simpa [Matrix.toLpLin_apply] using this
  let W : Matrix ι ι ℝ := whiteningMatrix p
  have hW_symm : W.transpose = W := Matrix.diagonal_transpose _
  have hWSW : W * S * W.transpose =
      1 - Matrix.vecMulVec (sqrtProbVec p).ofLp (sqrtProbVec p).ofLp := by
    rw [hW_symm]
    ext i j
    simp only [W, S, whiteningMatrix, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.sub_apply,
      Matrix.vecMulVec_apply, Matrix.one_apply, sqrtProbVec, WithLp.ofLp_toLp]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ite_mul, mul_ite, zero_mul,
      mul_zero, Finset.sum_ite_eq']
    have hi : 0 < (p.weights i : ℝ) := NNReal.coe_pos.2 (hp i)
    have hj : 0 < (p.weights j : ℝ) := NNReal.coe_pos.2 (hp j)
    have hsi : √(p.weights i : ℝ) ≠ 0 := (Real.sqrt_pos.2 hi).ne'
    have hsj : √(p.weights j : ℝ) ≠ 0 := (Real.sqrt_pos.2 hj).ne'
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      have hsq : √(p.weights i : ℝ) * √(p.weights i : ℝ) = (p.weights i : ℝ) :=
        Real.mul_self_sqrt hi.le
      calc (√(p.weights i : ℝ))⁻¹ *
            ((p.weights i : ℝ) - (p.weights i : ℝ) * (p.weights i : ℝ)) *
            (√(p.weights i : ℝ))⁻¹
          = (√(p.weights i : ℝ) * √(p.weights i : ℝ))⁻¹ *
              ((p.weights i : ℝ) * (1 - (p.weights i : ℝ))) := by ring
        _ = 1 - (p.weights i : ℝ) := by rw [hsq]; field_simp [hi.ne']
        _ = 1 - √(p.weights i : ℝ) * √(p.weights i : ℝ) := by rw [hsq]
    · simp only [hij, ↓reduceIte]
      have hi_eq :
          (√(p.weights i : ℝ))⁻¹ * (p.weights i : ℝ) = √(p.weights i : ℝ) := by
        calc (√(p.weights i : ℝ))⁻¹ * (p.weights i : ℝ)
            = (√(p.weights i : ℝ))⁻¹ *
                (√(p.weights i : ℝ) * √(p.weights i : ℝ)) := by
              congr 1
              exact (Real.mul_self_sqrt hi.le).symm
          _ = √(p.weights i : ℝ) := by field_simp [hsi]
      have hj_eq :
          (p.weights j : ℝ) * (√(p.weights j : ℝ))⁻¹ = √(p.weights j : ℝ) := by
        calc (p.weights j : ℝ) * (√(p.weights j : ℝ))⁻¹
            = (√(p.weights j : ℝ) * √(p.weights j : ℝ)) *
                (√(p.weights j : ℝ))⁻¹ := by
              congr 1
              exact (Real.mul_self_sqrt hj.le).symm
          _ = √(p.weights j : ℝ) := by field_simp [hsj]
      calc (√(p.weights i : ℝ))⁻¹ * (0 - (p.weights i : ℝ) * (p.weights j : ℝ)) *
            (√(p.weights j : ℝ))⁻¹
          = -(((√(p.weights i : ℝ))⁻¹ * (p.weights i : ℝ)) *
              ((p.weights j : ℝ) * (√(p.weights j : ℝ))⁻¹)) := by ring
        _ = 0 - √(p.weights i : ℝ) * √(p.weights j : ℝ) := by
            rw [hi_eq, hj_eq]
            ring
  have hcov_eq : (P_K * W) * S * (P_K * W).transpose = P_K * 1 * P_K.transpose := by
    calc (P_K * W) * S * (P_K * W).transpose
        = P_K * (W * S * W.transpose) * P_K.transpose := by
          rw [Matrix.transpose_mul]
          simp only [Matrix.mul_assoc]
      _ = P_K * (1 - Matrix.vecMulVec (sqrtProbVec p).ofLp (sqrtProbVec p).ofLp) *
            P_K.transpose := by
          rw [hWSW]
      _ = P_K * 1 * P_K.transpose -
            P_K * Matrix.vecMulVec (sqrtProbVec p).ofLp (sqrtProbVec p).ofLp * P_K.transpose := by
          rw [Matrix.mul_sub, Matrix.sub_mul]
      _ = P_K * 1 * P_K.transpose := by
          rw [Matrix.mul_vecMulVec, hPK_u, Matrix.zero_vecMulVec, Matrix.zero_mul, sub_zero]
  have h1 : HasLaw (fun ω ↦ (P_K * W).toEuclideanLin (Z ω))
      (multivariateGaussian 0 (P_K * 1 * P_K.transpose)) μ' := by
    have haff := hZ.affine_multivariateGaussian hS (P_K * W) 0
    simp only [add_zero, map_zero] at haff
    rwa [← hcov_eq]
  have h2 : HasLaw (fun x : EuclideanSpace ℝ ι ↦ P_K.toEuclideanLin x)
      (multivariateGaussian 0 (P_K * 1 * P_K.transpose)) (stdGaussian (EuclideanSpace ℝ ι)) := by
    have hid : HasLaw (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
        (multivariateGaussian 0 (1 : Matrix ι ι ℝ)) (stdGaussian (EuclideanSpace ℝ ι)) :=
      ⟨aemeasurable_id, by simp [multivariateGaussian_zero_one]⟩
    have haff := hid.affine_multivariateGaussian Matrix.PosSemidef.one P_K 0
    simp only [add_zero, map_zero] at haff
    exact haff
  have hmap_eq : μ'.map (fun ω ↦ K.starProjection ((whiteningMatrix p).toEuclideanLin (Z ω))) =
      (stdGaussian (EuclideanSpace ℝ ι)).map (fun x ↦ K.starProjection x) := by
    have hfun1 : (fun ω ↦ K.starProjection ((whiteningMatrix p).toEuclideanLin (Z ω))) =
        fun ω ↦ (P_K * whiteningMatrix p).toEuclideanLin (Z ω) := by
      ext ω i
      rw [← ContinuousLinearMap.coe_coe, ← hPK_lin]
      simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    have hfun2 : (fun x : EuclideanSpace ℝ ι ↦ K.starProjection x) =
        fun x ↦ P_K.toEuclideanLin x := by
      ext x i
      rw [← ContinuousLinearMap.coe_coe, ← hPK_lin]
    rw [hfun1, hfun2, h1.map_eq, h2.map_eq]
  have hlaw_sq : HasLaw (fun x : EuclideanSpace ℝ ι ↦ ‖K.starProjection x‖ ^ 2)
      (TauCeti.Probability.chiSquaredMeasure (Module.finrank ℝ K))
      (stdGaussian (EuclideanSpace ℝ ι)) :=
    ⟨by fun_prop, Submodule.map_norm_sq_starProjection_stdGaussian K⟩
  have hW_cont : Continuous (whiteningMatrix p).toEuclideanLin :=
    LinearMap.continuous_of_finiteDimensional _
  have hWZ_meas : AEMeasurable (fun ω ↦ (whiteningMatrix p).toEuclideanLin (Z ω)) μ' :=
    hW_cont.measurable.comp_aemeasurable hZ.aemeasurable
  have hproj_meas :
      AEMeasurable (fun ω ↦ K.starProjection ((whiteningMatrix p).toEuclideanLin (Z ω))) μ' :=
    K.starProjection.continuous.measurable.comp_aemeasurable hWZ_meas
  refine ⟨((continuous_pow 2).comp
    (continuous_norm.comp K.orthogonalProjectionOnto.continuous)).measurable.comp_aemeasurable
    hWZ_meas, ?_⟩
  have hnorm_eq :
      (fun ω ↦
        ‖K.orthogonalProjectionOnto ((whiteningMatrix p).toEuclideanLin (Z ω))‖ ^ 2) =
      (fun x ↦ ‖x‖ ^ 2) ∘
        fun ω ↦ K.starProjection ((whiteningMatrix p).toEuclideanLin (Z ω)) := by
    ext ω
    change ‖((K.orthogonalProjectionOnto ((whiteningMatrix p).toEuclideanLin (Z ω)) : K) :
      EuclideanSpace ℝ ι)‖ ^ 2 =
      ‖K.starProjection ((whiteningMatrix p).toEuclideanLin (Z ω))‖ ^ 2
    rw [← Submodule.starProjection_apply]
  have hsq_meas : Measurable (fun x : EuclideanSpace ℝ ι ↦ ‖x‖ ^ 2) := by fun_prop
  have hmap1 : μ'.map ((fun x : EuclideanSpace ℝ ι ↦ ‖x‖ ^ 2) ∘
      fun ω ↦ K.starProjection ((whiteningMatrix p).toEuclideanLin (Z ω))) =
      (μ'.map fun ω ↦ K.starProjection ((whiteningMatrix p).toEuclideanLin (Z ω))).map
        (fun x ↦ ‖x‖ ^ 2) :=
    (hsq_meas.aemeasurable.map_map_of_aemeasurable hproj_meas).symm
  rw [hnorm_eq, hmap1, hmap_eq, Measure.map_map hsq_meas K.starProjection.continuous.measurable]
  exact hlaw_sq.map_eq

private theorem multinomial_mle_asymptotically_normal_general
    (p : StdSimplex NNReal ι)
    {Y : ℕ → Ω → EuclideanSpace ℝ ι} {Z : Ω' → EuclideanSpace ℝ ι}
    (hindep : iIndepFun Y μ)
    (hY : ∀ i, HasLaw (Y i)
      ((TauCeti.Probability.multinomialMeasure 1 p).map
        TauCeti.Probability.multinomialToEuclidean) μ)
    (hZ : HasLaw Z
      (multivariateGaussian 0
        (Matrix.diagonal (fun i ↦ (p.weights i : ℝ)) -
          Matrix.vecMulVec (fun i ↦ (p.weights i : ℝ)) fun i ↦ (p.weights i : ℝ))) μ') :
    let pVec : EuclideanSpace ℝ ι :=
      (EuclideanSpace.equiv ι ℝ).symm fun i ↦ (p.weights i : ℝ)
    TendstoInDistribution
      (fun (n : ℕ) ω ↦
        √(n : ℝ) • ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Y i ω - pVec))
      atTop Z (fun _ ↦ μ) μ' := by
  intro pVec
  have hmem0 : MemLp (Y 0) 2 μ := by
    have hm := TauCeti.Probability.memLp_id_map_multinomialToEuclidean_multinomialMeasure 1 p
    rw [← (hY 0).map_eq] at hm
    exact (memLp_map_measure_iff hm.aestronglyMeasurable (hY 0).aemeasurable).mp hm
  have hident : ∀ i, IdentDistrib (Y i) (Y 0) μ μ := fun i ↦
    ⟨(hY i).aemeasurable, (hY 0).aemeasurable, by rw [(hY i).map_eq, (hY 0).map_eq]⟩
  have hmean0 : μ[Y 0] = pVec := by
    rw [(hY 0).integral_eq,
      TauCeti.Probability.integral_id_map_multinomialToEuclidean_multinomialMeasure 1 p]
    simp [pVec]
  have hcov0 : TauCeti.covMatrix (μ.map (Y 0)) =
      Matrix.diagonal (fun i ↦ (p.weights i : ℝ)) -
        Matrix.vecMulVec (fun i ↦ (p.weights i : ℝ)) fun i ↦ (p.weights i : ℝ) := by
    rw [(hY 0).map_eq,
      TauCeti.Probability.covMatrix_map_multinomialToEuclidean_multinomialMeasure 1 p]
    ext i j
    simp [Matrix.diagonal_apply]
  have hZ' : HasLaw Z (multivariateGaussian 0 (TauCeti.covMatrix (μ.map (Y 0)))) μ' := by
    rwa [hcov0]
  have hclt := Ch05.multivariate_central_limit_theorem hmem0 hindep hident hZ'
  simpa only [hmean0] using hclt

private lemma tendstoInDistribution_transfer_hasLaw
    {X : ℕ → Ω → ℝ} {Z₁ : Ω' → ℝ} {Z₂ : Ω'' → ℝ} {m : Measure ℝ}
    (hX : TendstoInDistribution X atTop Z₁ (fun _ ↦ μ) μ')
    (hZ₁ : HasLaw Z₁ m μ') (hZ₂ : HasLaw Z₂ m μ'') :
    TendstoInDistribution X atTop Z₂ (fun _ ↦ μ) μ'' := by
  refine ⟨hX.forall_aemeasurable, hZ₂.aemeasurable, ?_⟩
  have h_eq : (⟨μ'.map Z₁, inferInstance⟩ : ProbabilityMeasure ℝ) =
      ⟨μ''.map Z₂, inferInstance⟩ := Subtype.ext (hZ₁.map_eq.trans hZ₂.map_eq.symm)
  exact h_eq ▸ hX.tendsto

/-- **Wilks Subspace `χ²_ν` Calibration** (Wasserman, Theorem 19.14):
for i.i.d. one-hot draws `Yᵢ ~ Multinomial(1, p)` with strictly positive cell probabilities `p`
and any whitened residual score subspace `K ≤ (span {√p})ᗮ` of dimension `ν = finrank ℝ K`,
the projected Fisher-whitened quadratic form converges in distribution to `χ²_ν`. -/
theorem wilks_subspace_chiSquared (p : StdSimplex NNReal ι) (hp : ∀ i, 0 < p.weights i)
    {Y : ℕ → Ω → EuclideanSpace ℝ ι} {W' : Ω'' → ℝ}
    (hindep : iIndepFun Y μ)
    (hY : ∀ i, HasLaw (Y i)
      ((TauCeti.Probability.multinomialMeasure 1 p).map
        TauCeti.Probability.multinomialToEuclidean) μ)
    (K : Submodule ℝ (EuclideanSpace ℝ ι)) (hK : K ≤ (Submodule.span ℝ {sqrtProbVec p})ᗮ)
    (hW' : HasLaw W' (TauCeti.Probability.chiSquaredMeasure (Module.finrank ℝ K)) μ'') :
    let pVec : EuclideanSpace ℝ ι :=
      (EuclideanSpace.equiv ι ℝ).symm fun i ↦ (p.weights i : ℝ)
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ ‖K.orthogonalProjectionOnto
        ((whiteningMatrix p).toEuclideanLin
          (√(n : ℝ) • ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Y i ω - pVec)))‖ ^ 2)
      atTop W' (fun _ ↦ μ) μ'' := by
  intro pVec
  let S : Matrix ι ι ℝ :=
    Matrix.diagonal (fun i ↦ (p.weights i : ℝ)) -
      Matrix.vecMulVec (fun i ↦ (p.weights i : ℝ)) fun i ↦ (p.weights i : ℝ)
  have hS : S.PosSemidef := multinomialCov_posSemidef p
  let _ : IsProbabilityMeasure (multivariateGaussian (0 : EuclideanSpace ℝ ι) S) :=
    inferInstance
  have hclt := multinomial_mle_asymptotically_normal_general p hindep hY
    ⟨aemeasurable_id, Measure.map_id⟩
  let g : EuclideanSpace ℝ ι → ℝ := fun z ↦
    ‖K.orthogonalProjectionOnto ((whiteningMatrix p).toEuclideanLin z)‖ ^ 2
  have hg_cont : Continuous g := by
    have hlin : Continuous (whiteningMatrix p).toEuclideanLin :=
      LinearMap.continuous_of_finiteDimensional _
    fun_prop
  have hdist := Ch05.continuous_mapping_dist hclt hg_cont
  have hlim_law : HasLaw (fun z : EuclideanSpace ℝ ι ↦ g z)
      (TauCeti.Probability.chiSquaredMeasure (Module.finrank ℝ K))
      (multivariateGaussian 0 S) :=
    hasLaw_whitened_proj_chiSquared p hp ⟨aemeasurable_id, Measure.map_id⟩ K hK
  exact tendstoInDistribution_transfer_hasLaw hdist hlim_law hW'

/-- **Wilks `χ²_ν` Convergence under Quadratic Approximation** (Wasserman, Theorem 19.14):
any measurable deviance sequence `Dₙ` within `o_p(1)` of the whitened projection quadratic form
onto `K ≤ (span {√p})ᗮ` converges in distribution to `χ²_ν` with `ν = finrank ℝ K`. -/
theorem wilks_deviance_of_quad_approx (p : StdSimplex NNReal ι) (hp : ∀ i, 0 < p.weights i)
    {Y : ℕ → Ω → EuclideanSpace ℝ ι} {D : ℕ → Ω → ℝ} {W' : Ω'' → ℝ}
    (hindep : iIndepFun Y μ)
    (hY : ∀ i, HasLaw (Y i)
      ((TauCeti.Probability.multinomialMeasure 1 p).map
        TauCeti.Probability.multinomialToEuclidean) μ)
    (K : Submodule ℝ (EuclideanSpace ℝ ι)) (hK : K ≤ (Submodule.span ℝ {sqrtProbVec p})ᗮ)
    (hW' : HasLaw W' (TauCeti.Probability.chiSquaredMeasure (Module.finrank ℝ K)) μ'')
    (hD_meas : ∀ n, AEMeasurable (D n) μ)
    (happrox :
      let pVec : EuclideanSpace ℝ ι :=
        (EuclideanSpace.equiv ι ℝ).symm fun i ↦ (p.weights i : ℝ)
      TendstoInMeasure μ
        (fun (n : ℕ) ω ↦ D n ω - ‖K.orthogonalProjectionOnto
          ((whiteningMatrix p).toEuclideanLin
            (√(n : ℝ) • ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Y i ω - pVec)))‖ ^ 2)
        atTop 0) :
    TendstoInDistribution D atTop W' (fun _ ↦ μ) μ'' :=
  tendstoInDistribution_of_tendstoInMeasure_sub _ _
    (wilks_subspace_chiSquared p hp hindep hY K hK hW') happrox hD_meas

omit [DecidableEq ι] [IsProbabilityMeasure μ] in
private lemma ae_multinomial_simplex_coords (p : StdSimplex NNReal ι)
    {Y : ℕ → Ω → EuclideanSpace ℝ ι}
    (hY : ∀ i, HasLaw (Y i)
      ((TauCeti.Probability.multinomialMeasure 1 p).map
        TauCeti.Probability.multinomialToEuclidean) μ) :
    ∀ᵐ ω ∂μ, ∀ i : ℕ, (∀ j : ι, 0 ≤ Y i ω j) ∧ ∑ j : ι, Y i ω j = 1 := by
  rw [ae_all_iff]
  intro i
  let T : Set (EuclideanSpace ℝ ι) :=
    (⋂ j : ι, {z : EuclideanSpace ℝ ι | 0 ≤ z j}) ∩
      {z : EuclideanSpace ℝ ι | ∑ j : ι, z j = 1}
  have hT_meas : MeasurableSet T := by
    refine (MeasurableSet.iInter fun j ↦ ?_).inter ?_
    · exact measurableSet_le measurable_const
        (by fun_prop : Measurable fun z : EuclideanSpace ℝ ι ↦ z j)
    · exact (Finset.measurable_sum Finset.univ fun j _ ↦
          (by fun_prop : Measurable fun z : EuclideanSpace ℝ ι ↦ z j))
        (measurableSet_singleton 1)
  have hsupp : ∀ᵐ z ∂((TauCeti.Probability.multinomialMeasure 1 p).map
      TauCeti.Probability.multinomialToEuclidean), z ∈ T := by
    rw [ae_iff]
    change ((TauCeti.Probability.multinomialMeasure 1 p).map
      TauCeti.Probability.multinomialToEuclidean) Tᶜ = 0
    rw [Measure.map_apply TauCeti.Probability.measurable_multinomialToEuclidean hT_meas.compl]
    have hsub : TauCeti.Probability.multinomialToEuclidean ⁻¹' Tᶜ ⊆
        {k : ι → ℕ | ∑ j : ι, k j = 1}ᶜ := by
      intro k hk
      dsimp only [T] at hk
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_ofPred_eq] at hk ⊢
      intro hsum
      apply hk
      refine ⟨fun j ↦ ?_, ?_⟩
      · rw [TauCeti.Probability.multinomialToEuclidean_apply]
        exact Nat.cast_nonneg _
      · simpa only [TauCeti.Probability.multinomialToEuclidean_apply] using
          (by exact_mod_cast hsum : ∑ j : ι, (k j : ℝ) = 1)
    have hcompl :
        TauCeti.Probability.multinomialMeasure 1 p
          {k : ι → ℕ | ∑ j : ι, k j = 1}ᶜ = 0 := by
      have hm : MeasurableSet {k : ι → ℕ | ∑ j : ι, k j = 1} :=
        (Finset.measurable_sum Finset.univ fun j _ ↦ measurable_pi_apply j)
          (measurableSet_singleton 1)
      let _ := TauCeti.Probability.isProbabilityMeasure_multinomialMeasure 1 p
      rw [measure_compl hm (measure_ne_top _ _), TauCeti.Probability.multinomialMeasure_sum_eq]
      simp
    exact measure_mono_null hsub hcompl
  rw [ae_iff]
  have hset :
      {ω | ¬ ((∀ j : ι, 0 ≤ Y i ω j) ∧ ∑ j : ι, Y i ω j = 1)} = Y i ⁻¹' Tᶜ := by
    ext ω
    dsimp only [T]
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred_eq]
  rw [hset]
  rw [← Measure.map_apply_of_aemeasurable (hY i).aemeasurable hT_meas.compl, (hY i).map_eq]
  exact ae_iff.1 hsupp

omit [DecidableEq ι] in
/-- **Pearson `χ²_{k-1}` Convergence for Multinomial Cell Counts** (Wasserman, Theorem 19.14):
for i.i.d. one-hot draws `Yᵢ ~ Multinomial(1, p)` with strictly positive `p` on `k = card ι`
cells, Pearson's chi-squared statistic `X²_n = n ∑_i (p̂_n(i) - p_i)² / p_i` converges in
distribution to `χ²_{k - 1}`. -/
theorem pearson_chiSquared_tendstoInDistribution (p : StdSimplex NNReal ι)
    (hp : ∀ i, 0 < p.weights i) {Y : ℕ → Ω → EuclideanSpace ℝ ι} {W' : Ω'' → ℝ}
    (hindep : iIndepFun Y μ)
    (hY : ∀ i, HasLaw (Y i)
      ((TauCeti.Probability.multinomialMeasure 1 p).map
        TauCeti.Probability.multinomialToEuclidean) μ)
    (hW' : HasLaw W' (TauCeti.Probability.chiSquaredMeasure ((Fintype.card ι : ℝ) - 1)) μ'') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ (n : ℝ) * ∑ i : ι,
        (((n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, Y k ω) i - (p.weights i : ℝ)) ^ 2 /
          (p.weights i : ℝ))
      atTop W' (fun _ ↦ μ) μ'' := by
  classical
  let K : Submodule ℝ (EuclideanSpace ℝ ι) := (Submodule.span ℝ {sqrtProbVec p})ᗮ
  have hcard_pos : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.2 p.nonempty
  have hrank : ((Module.finrank ℝ K : ℕ) : ℝ) = (Fintype.card ι : ℝ) - 1 := by
    rw [finrank_orth_sqrtProbVec p, Nat.cast_sub hcard_pos, Nat.cast_one]
  have hW'_K : HasLaw W' (TauCeti.Probability.chiSquaredMeasure (Module.finrank ℝ K)) μ'' := by
    rwa [hrank]
  have hwilks := wilks_subspace_chiSquared p hp hindep hY K le_rfl hW'_K
  let pVec : EuclideanSpace ℝ ι :=
    (EuclideanSpace.equiv ι ℝ).symm fun i ↦ (p.weights i : ℝ)
  have hae := ae_multinomial_simplex_coords p hY
  refine hwilks.congr (fun n ↦ ?_) EventuallyEq.rfl
  filter_upwards [hae] with ω hω
  by_cases hn : n = 0
  · subst hn
    simp
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  have hsum_pHat : ∑ j : ι, ((n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, Y k ω) j = 1 := by
    simp only [PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hinner : ∑ k ∈ Finset.range n, ∑ j : ι, Y k ω j = (n : ℝ) := by
      have : ∑ k ∈ Finset.range n, ∑ j : ι, Y k ω j = ∑ k ∈ Finset.range n, (1 : ℝ) :=
        Finset.sum_congr rfl fun k _ ↦ (hω k).2
      rw [this, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [hinner, inv_mul_cancel₀ hn_pos.ne']
  have hsum_p : ∑ j : ι, (p.weights j : ℝ) = 1 := by exact_mod_cast p.total_of_fintype
  let v := (whiteningMatrix p).toEuclideanLin
    (√(n : ℝ) • ((n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, Y k ω - pVec))
  have hvK : v ∈ K := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    have hterm : ∀ i : ι,
        v.ofLp i * (sqrtProbVec p).ofLp i =
          √(n : ℝ) *
            (((n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, Y k ω) i - (p.weights i : ℝ)) := by
      intro i
      dsimp only [v]
      rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, whiteningMatrix, Matrix.mulVec_diagonal]
      simp only [sqrtProbVec, WithLp.ofLp_toLp]
      change (√(p.weights i : ℝ))⁻¹ *
            (√(n : ℝ) * (((n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, Y k ω) i - pVec i)) *
          √(p.weights i : ℝ) = _
      have hi : 0 < √(p.weights i : ℝ) := Real.sqrt_pos.2 (NNReal.coe_pos.2 (hp i))
      have hpVec : pVec i = (p.weights i : ℝ) := rfl
      rw [hpVec]
      field_simp [hi.ne']
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.mul_sum, Finset.sum_sub_distrib,
      hsum_pHat, hsum_p, sub_self, mul_zero]
  have hproj : K.orthogonalProjectionOnto v = ⟨v, hvK⟩ :=
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨v, hvK⟩
  change ‖K.orthogonalProjectionOnto v‖ ^ 2 =
    (n : ℝ) * ∑ i : ι,
      (((n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, Y k ω) i - (p.weights i : ℝ)) ^ 2 /
        (p.weights i : ℝ)
  rw [hproj, show ‖(⟨v, hvK⟩ : K)‖ = ‖v‖ from rfl,
    EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [v]
  rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, whiteningMatrix, Matrix.mulVec_diagonal]
  change ((√(p.weights i : ℝ))⁻¹ *
      (√(n : ℝ) * (((n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, Y k ω) i - pVec i))) ^ 2 =
    (n : ℝ) *
      ((((n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, Y k ω) i - (p.weights i : ℝ)) ^ 2 /
        (p.weights i : ℝ))
  have hi : 0 < (p.weights i : ℝ) := NNReal.coe_pos.2 (hp i)
  have hpVec : pVec i = (p.weights i : ℝ) := rfl
  rw [hpVec, mul_pow, mul_pow, inv_pow, Real.sq_sqrt hi.le, Real.sq_sqrt hn_pos.le]
  ring

private lemma abs_two_mul_one_add_log_sub_le (δ : ℝ) (hδ : |δ| ≤ 1 / 2) :
    |2 * (1 + δ) * Real.log (1 + δ) - 2 * δ - δ ^ 2| ≤ 4 * |δ| ^ 3 := by
  let r : ℝ := |δ|
  have hr : r ≤ 1 / 2 := hδ
  let s : Set ℝ := Set.Icc (-r) r
  have hs : Convex ℝ s := convex_Icc (-r) r
  have h0s : (0 : ℝ) ∈ s := ⟨neg_nonpos.2 (abs_nonneg δ), abs_nonneg δ⟩
  have hδs : δ ∈ s := ⟨neg_abs_le δ, le_abs_self δ⟩
  let g : ℝ → ℝ := fun t ↦ 2 * (Real.log (1 + t) - t)
  let φ : ℝ → ℝ := fun t ↦ 2 * (1 + t) * Real.log (1 + t) - 2 * t - t ^ 2
  have hpos_on : ∀ t ∈ s, 0 < 1 + t := fun t ht ↦ by
    have : -r ≤ t := ht.1
    linarith
  have hg_bound : ∀ t ∈ s, ‖g t‖ ≤ 4 * r ^ 2 := by
    intro t ht
    have hderiv_g : ∀ u ∈ s, HasDerivWithinAt g (-2 * u / (1 + u)) s u := by
      intro u hu
      have hu1 : 1 + u ≠ 0 := (hpos_on u hu).ne'
      have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 u := (hasDerivAt_id u).const_add 1
      have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) ((1 + u)⁻¹ * 1) u :=
        (Real.hasDerivAt_log hu1).comp u h1
      have hg_at : HasDerivAt g (-2 * u / (1 + u)) u := by
        refine ((hlog.sub (hasDerivAt_id u)).const_mul 2).congr_deriv ?_
        field_simp [hu1]
        ring
      exact hg_at.hasDerivWithinAt
    have hbd_g : ∀ u ∈ s, ‖(-2 * u / (1 + u) : ℝ)‖ ≤ 4 * r := by
      intro u hu
      have hu_abs : |u| ≤ r := abs_le.2 hu
      have h1u : (1 / 2 : ℝ) ≤ 1 + u := by linarith [hu.1]
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_neg, abs_of_pos two_pos,
        abs_of_pos (hpos_on u hu)]
      calc 2 * |u| / (1 + u) ≤ 2 * r / (1 / 2) := by gcongr
        _ = 4 * r := by ring
    have hmvt := hs.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv_g hbd_g h0s ht
    have hg0 : g 0 = 0 := by simp [g]
    rw [hg0, sub_zero, Real.norm_eq_abs, sub_zero] at hmvt
    have ht_abs : |t| ≤ r := abs_le.2 ht
    calc ‖g t‖ = |g t| := rfl
      _ ≤ 4 * r * |t| := hmvt
      _ ≤ 4 * r * r := mul_le_mul_of_nonneg_left ht_abs (by positivity)
      _ = 4 * r ^ 2 := by ring
  have hderiv_φ : ∀ u ∈ s, HasDerivWithinAt φ (g u) s u := by
    intro u hu
    have hu1 : 1 + u ≠ 0 := (hpos_on u hu).ne'
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 u := (hasDerivAt_id u).const_add 1
    have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) ((1 + u)⁻¹ * 1) u :=
      (Real.hasDerivAt_log hu1).comp u h1
    have hprod := (h1.const_mul 2).mul hlog
    have hφ_at : HasDerivAt φ (g u) u := by
      refine ((hprod.sub ((hasDerivAt_id u).const_mul 2)).sub (hasDerivAt_pow 2 u)).congr_deriv ?_
      dsimp only [g]
      push_cast
      field_simp [hu1]
      ring
    exact hφ_at.hasDerivWithinAt
  have hmvt_φ := hs.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv_φ hg_bound h0s hδs
  have hφ0 : φ 0 = 0 := by simp [φ]
  rw [hφ0, sub_zero, Real.norm_eq_abs, sub_zero] at hmvt_φ
  have hpow3 : 4 * r ^ 2 * |δ| = 4 * |δ| ^ 3 := by
    dsimp only [r]
    ring
  exact hmvt_φ.trans_eq hpow3

omit [DecidableEq ι] in
/-- **Wilks `χ²_{k-1}` Convergence of the Exact Point-Null Table Deviance**
(Wasserman, Theorem 19.14):
for i.i.d. one-hot draws `Yᵢ ~ Multinomial(1, p)` with strictly positive `p` on `k = card ι`
cells, the point-null table deviance
`G²_n = 2 n ∑_{p̂_n(i) > 0} p̂_n(i) log (p̂_n(i) / p_i)` converges in distribution to
`χ²_{k - 1}`.
-/
theorem deviance_point_null_tendstoInDistribution (p : StdSimplex NNReal ι)
    (hp : ∀ i, 0 < p.weights i) {Y : ℕ → Ω → EuclideanSpace ℝ ι} {W' : Ω'' → ℝ}
    (hindep : iIndepFun Y μ)
    (hY : ∀ i, HasLaw (Y i)
      ((TauCeti.Probability.multinomialMeasure 1 p).map
        TauCeti.Probability.multinomialToEuclidean) μ)
    (hW' : HasLaw W' (TauCeti.Probability.chiSquaredMeasure ((Fintype.card ι : ℝ) - 1)) μ'') :
    let pHat : ℕ → Ω → EuclideanSpace ℝ ι :=
      fun n ω ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, Y k ω
    let G2 : ℕ → Ω → ℝ := fun n ω ↦
      2 * (n : ℝ) * ∑ i ∈ Finset.univ.filter (fun i ↦ 0 < pHat n ω i),
        pHat n ω i * Real.log (pHat n ω i / (p.weights i : ℝ))
    TendstoInDistribution G2 atTop W' (fun _ ↦ μ) μ'' := by
  classical
  intro pHat G2
  let pVec : EuclideanSpace ℝ ι :=
    (EuclideanSpace.equiv ι ℝ).symm fun i ↦ (p.weights i : ℝ)
  let X2 : ℕ → Ω → ℝ := fun n ω ↦
    (n : ℝ) * ∑ i : ι, (pHat n ω i - (p.weights i : ℝ)) ^ 2 / (p.weights i : ℝ)
  have hX2_dist := pearson_chiSquared_tendstoInDistribution p hp hindep hY hW'
  have hpHat_aemeas : ∀ n, AEMeasurable (pHat n) μ := fun n ↦
    ((Finset.range n).aemeasurable_fun_sum fun k _ ↦
      (hY k).aemeasurable).const_smul (n : ℝ)⁻¹
  have hG2_meas : ∀ n, AEMeasurable (G2 n) μ := by
    intro n
    let f : EuclideanSpace ℝ ι → ℝ := fun z ↦
      2 * (n : ℝ) * ∑ i : ι,
        if 0 < z i then z i * Real.log (z i / (p.weights i : ℝ)) else 0
    have hf_meas : Measurable f := by
      refine Measurable.const_mul (Finset.measurable_sum Finset.univ fun i _ ↦ ?_) _
      refine Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) ?_ measurable_const
      fun_prop
    have heq : G2 n = f ∘ pHat n := by
      ext ω
      simp only [G2, f, Function.comp_apply, Finset.sum_filter]
    rw [heq]
    exact hf_meas.comp_aemeasurable (hpHat_aemeas n)
  let D : ℕ → Ω → EuclideanSpace ℝ ι := fun n ω ↦ pHat n ω - pVec
  have hclt := multinomial_mle_asymptotically_normal_general p hindep hY
    ⟨aemeasurable_id, Measure.map_id⟩
  have hBigO_vec : IsBigOP μ (fun (n : ℕ) ω ↦ √(n : ℝ) • D n ω) atTop (fun _ ↦ 1) :=
    IsBigOP.of_tendstoInDistribution hclt
  have hBigO_norm :
      IsBigOP μ (fun (n : ℕ) ω ↦ ‖√(n : ℝ) • D n ω‖) atTop (fun _ ↦ 1) := by
    intro ε hε
    obtain ⟨M, hM, hFM⟩ := hBigO_vec ε hε
    refine ⟨M, hM, ?_⟩
    filter_upwards [hFM] with n hn
    simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hn
  have ha_inv : Tendsto (fun n : ℕ ↦ (√(n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hLittleO_D : IsLittleOP μ D atTop (fun _ ↦ 1) := by
    have hsmul := hBigO_vec.smul_tendsto_zero ha_inv
    intro δ hδ
    refine (hsmul δ hδ).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    congr 1; ext ω
    have hsn : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.2 (Nat.cast_pos.2 hn)).ne'
    simp [inv_smul_smul₀ hsn]
  have hLittleO_normD : IsLittleOP μ (fun n ω ↦ ‖D n ω‖) atTop (fun _ ↦ 1) := by
    intro δ hδ
    simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hLittleO_D δ hδ
  have hnonempty : (Finset.univ : Finset ι).Nonempty := Finset.univ_nonempty_iff.2 p.nonempty
  let m : ℝ := Finset.univ.inf' hnonempty fun i ↦ (p.weights i : ℝ)
  have hm_pos : 0 < m := by
    rw [Finset.lt_inf'_iff]
    exact fun i _ ↦ NNReal.coe_pos.2 (hp i)
  have hm_le : ∀ i : ι, m ≤ (p.weights i : ℝ) := fun i ↦ Finset.inf'_le _ (mem_univ i)
  let C : ℝ := 4 * (Fintype.card ι : ℝ) / m ^ 2
  have hC_nn : 0 ≤ C := by positivity
  have hLittleO_cub :
      IsLittleOP μ
        (fun (n : ℕ) ω ↦
          C * (‖√(n : ℝ) • D n ω‖ * ‖√(n : ℝ) • D n ω‖ * ‖D n ω‖))
        atTop (fun _ ↦ 1) := by
    have hsq :
        IsBigOP μ
          (fun (n : ℕ) ω ↦ ‖√(n : ℝ) • D n ω‖ * ‖√(n : ℝ) • D n ω‖) atTop
          (fun _ ↦ 1) := by
      simpa only [one_mul] using hBigO_norm.mul_isBigOP hBigO_norm
    have hcub : IsLittleOP μ
        (fun (n : ℕ) ω ↦
          ‖√(n : ℝ) • D n ω‖ * ‖√(n : ℝ) • D n ω‖ * ‖D n ω‖)
        atTop (fun _ ↦ 1) := by
      simpa only [one_mul] using hsq.mul_isLittleOP hLittleO_normD
    intro δ hδ
    have hC_pos : 0 < C := by
      have hcard_pos : 0 < Fintype.card ι := Fintype.card_pos_iff.2 p.nonempty
      positivity
    have h1 := hcub (δ / C) (div_pos hδ hC_pos)
    refine h1.congr' (Eventually.of_forall fun n ↦ ?_)
    congr 1; ext ω
    change δ / C * |(1 : ℝ)| <
        |‖√(n : ℝ) • D n ω‖ * ‖√(n : ℝ) • D n ω‖ * ‖D n ω‖| ↔
      δ * |(1 : ℝ)| <
        |C * (‖√(n : ℝ) • D n ω‖ * ‖√(n : ℝ) • D n ω‖ * ‖D n ω‖)|
    rw [abs_one, mul_one, mul_one, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
      div_lt_iff₀' hC_pos]
  have hae := ae_multinomial_simplex_coords p hY
  have happrox : TendstoInMeasure μ (fun n ω ↦ G2 n ω - X2 n ω) atTop 0 := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    rw [ENNReal.tendsto_nhds_zero]
    intro γ hγ
    by_cases hγ_top : γ = ⊤
    · exact Eventually.of_forall fun _ ↦ hγ_top ▸ le_top
    have hγ_pos : 0 < γ.toReal := ENNReal.toReal_pos hγ.ne' hγ_top
    have hF1 := (hLittleO_normD (m / 2) (half_pos hm_pos)).eventually
      (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hγ_pos)))
    have hF2 := (hLittleO_cub (ε / 2) (half_pos hε)).eventually
      (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hγ_pos)))
    filter_upwards [eventually_ge_atTop 1, hF1, hF2] with n hn h1 h2
    let B : Set Ω :=
      {ω | ¬ ∀ i : ℕ, (∀ j : ι, 0 ≤ Y i ω j) ∧ ∑ j : ι, Y i ω j = 1}
    have hB_null : μ B = 0 := ae_iff.1 hae
    have hsub : {ω | ε ≤ ‖G2 n ω - X2 n ω - (0 : Ω → ℝ) ω‖} ⊆
        B ∪ {ω | (m / 2) * |(1 : ℝ)| < ‖(fun (m : ℕ) ω ↦ ‖D m ω‖) n ω‖} ∪
          {ω | (ε / 2) * |(1 : ℝ)| <
            ‖C * (‖√(n : ℝ) • D n ω‖ * ‖√(n : ℝ) • D n ω‖ *
              ‖D n ω‖)‖} := by
      intro ω hω
      simp only [Set.mem_union, Set.mem_ofPred_eq, Pi.zero_apply, sub_zero, Real.norm_eq_abs,
        abs_one, mul_one, abs_of_nonneg (norm_nonneg _), B] at hω ⊢
      by_contra hnot
      push Not at hnot
      obtain ⟨⟨hω_ae, hD_bd⟩, hcub_bd⟩ := hnot
      have hcoord :
          ∀ i : ι, |pHat n ω i - (p.weights i : ℝ)| ≤ (p.weights i : ℝ) / 2 := by
        intro i
        have h1' : |D n ω i| ≤ ‖D n ω‖ := PiLp.norm_apply_le (D n ω) i
        have hpVec_i : pVec i = (p.weights i : ℝ) := rfl
        have hD_i : D n ω i = pHat n ω i - (p.weights i : ℝ) := by simp [D, hpVec_i]
        rw [← hD_i]
        exact h1'.trans (hD_bd.trans (div_le_div_of_nonneg_right (hm_le i) (by norm_num)))
      have hpHat_pos : ∀ i : ι, 0 < pHat n ω i := by
        intro i
        have hi := hcoord i
        rw [abs_le] at hi
        have hpi : 0 < (p.weights i : ℝ) := NNReal.coe_pos.2 (hp i)
        linarith
      have hfilt : Finset.univ.filter (fun i ↦ 0 < pHat n ω i) = Finset.univ := by
        ext i
        simp [hpHat_pos i]
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
      have hsum_pHat : ∑ j : ι, pHat n ω j = 1 := by
        simp only [pHat, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply]
        rw [← Finset.mul_sum, Finset.sum_comm]
        have hinner : ∑ k ∈ Finset.range n, ∑ j : ι, Y k ω j = (n : ℝ) := by
          have : ∑ k ∈ Finset.range n, ∑ j : ι, Y k ω j =
              ∑ k ∈ Finset.range n, (1 : ℝ) :=
            Finset.sum_congr rfl fun k _ ↦ (hω_ae k).2
          rw [this, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        rw [hinner, inv_mul_cancel₀ hn_pos.ne']
      have hsum_p : ∑ j : ι, (p.weights j : ℝ) = 1 := by exact_mod_cast p.total_of_fintype
      have hsum_diff_zero :
          ∑ i : ι, (2 * (n : ℝ) * (pHat n ω i - (p.weights i : ℝ))) = 0 := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, hsum_pHat, hsum_p, sub_self, mul_zero]
      have hdiff_eq : G2 n ω - X2 n ω = ∑ i : ι,
          (n : ℝ) * (p.weights i : ℝ) *
            (2 * (1 + (pHat n ω i - (p.weights i : ℝ)) / (p.weights i : ℝ)) *
              Real.log (1 + (pHat n ω i - (p.weights i : ℝ)) / (p.weights i : ℝ)) -
              2 * ((pHat n ω i - (p.weights i : ℝ)) / (p.weights i : ℝ)) -
              ((pHat n ω i - (p.weights i : ℝ)) / (p.weights i : ℝ)) ^ 2) := by
        simp only [G2, X2, hfilt]
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        rw [← sub_zero (∑ i : ι, _), ← hsum_diff_zero, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hpi : (p.weights i : ℝ) ≠ 0 := (NNReal.coe_pos.2 (hp i)).ne'
        have h1d : 1 + (pHat n ω i - (p.weights i : ℝ)) / (p.weights i : ℝ) =
            pHat n ω i / (p.weights i : ℝ) := by
          field_simp [hpi]
          ring
        rw [h1d]
        field_simp [hpi]
        ring
      have hterm_le : ∀ i : ι,
          |(n : ℝ) * (p.weights i : ℝ) *
            (2 * (1 + (pHat n ω i - (p.weights i : ℝ)) / (p.weights i : ℝ)) *
              Real.log (1 + (pHat n ω i - (p.weights i : ℝ)) / (p.weights i : ℝ)) -
              2 * ((pHat n ω i - (p.weights i : ℝ)) / (p.weights i : ℝ)) -
              ((pHat n ω i - (p.weights i : ℝ)) / (p.weights i : ℝ)) ^ 2)| ≤
            4 / m ^ 2 *
              (‖√(n : ℝ) • D n ω‖ * ‖√(n : ℝ) • D n ω‖ * ‖D n ω‖) := by
        intro i
        have hpi : 0 < (p.weights i : ℝ) := NNReal.coe_pos.2 (hp i)
        have hδ_le : |(pHat n ω i - (p.weights i : ℝ)) / (p.weights i : ℝ)| ≤ 1 / 2 := by
          rw [abs_div, abs_of_pos hpi, div_le_iff₀ hpi]
          simpa [div_eq_mul_inv, mul_comm] using hcoord i
        have hcub_i := abs_two_mul_one_add_log_sub_le _ hδ_le
        rw [abs_mul, abs_mul, abs_of_nonneg hn_pos.le, abs_of_pos hpi]
        have h1 : (n : ℝ) * (p.weights i : ℝ) *
            |2 * (1 + (pHat n ω i - (p.weights i : ℝ)) / (p.weights i : ℝ)) *
              Real.log (1 + (pHat n ω i - (p.weights i : ℝ)) / (p.weights i : ℝ)) -
              2 * ((pHat n ω i - (p.weights i : ℝ)) / (p.weights i : ℝ)) -
              ((pHat n ω i - (p.weights i : ℝ)) / (p.weights i : ℝ)) ^ 2| ≤
            (n : ℝ) * (p.weights i : ℝ) *
              (4 * |(pHat n ω i - (p.weights i : ℝ)) / (p.weights i : ℝ)| ^ 3) :=
          mul_le_mul_of_nonneg_left hcub_i (mul_nonneg hn_pos.le hpi.le)
        have hpVec_i : pVec i = (p.weights i : ℝ) := rfl
        have hD_i : |pHat n ω i - (p.weights i : ℝ)| ≤ ‖D n ω‖ := by
          have := PiLp.norm_apply_le (D n ω) i
          simpa [D, hpVec_i] using this
        have hsn_i :
            √(n : ℝ) * |pHat n ω i - (p.weights i : ℝ)| ≤
              ‖√(n : ℝ) • D n ω‖ := by
          have := PiLp.norm_apply_le (√(n : ℝ) • D n ω) i
          simpa [D, hpVec_i, PiLp.smul_apply, smul_eq_mul, abs_mul,
            abs_of_nonneg (Real.sqrt_nonneg n)] using this
        have h2 : (n : ℝ) * (p.weights i : ℝ) *
              (4 * |(pHat n ω i - (p.weights i : ℝ)) / (p.weights i : ℝ)| ^ 3) =
            4 / (p.weights i : ℝ) ^ 2 *
              ((√(n : ℝ) * |pHat n ω i - (p.weights i : ℝ)|) *
                (√(n : ℝ) * |pHat n ω i - (p.weights i : ℝ)|) *
                |pHat n ω i - (p.weights i : ℝ)|) := by
          rw [abs_div, abs_of_pos hpi, div_pow]
          conv_lhs => rw [← Real.mul_self_sqrt hn_pos.le]
          field_simp [hpi.ne']
        have hm2 : 4 / (p.weights i : ℝ) ^ 2 ≤ 4 / m ^ 2 := by
          gcongr
          exact hm_le i
        have hprod_le :
            (√(n : ℝ) * |pHat n ω i - (p.weights i : ℝ)|) *
                (√(n : ℝ) * |pHat n ω i - (p.weights i : ℝ)|) *
                |pHat n ω i - (p.weights i : ℝ)| ≤
              ‖√(n : ℝ) • D n ω‖ * ‖√(n : ℝ) • D n ω‖ * ‖D n ω‖ := by
          gcongr
        exact h1.trans (h2 ▸ mul_le_mul hm2 hprod_le (by positivity) (by positivity))
      have htotal : |G2 n ω - X2 n ω| ≤
          C * (‖√(n : ℝ) • D n ω‖ * ‖√(n : ℝ) • D n ω‖ * ‖D n ω‖) := by
        rw [hdiff_eq]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ i : ι,
              |(n : ℝ) * (p.weights i : ℝ) *
                (2 * (1 + (pHat n ω i - (p.weights i : ℝ)) / (p.weights i : ℝ)) *
                  Real.log (1 + (pHat n ω i - (p.weights i : ℝ)) / (p.weights i : ℝ)) -
                  2 * ((pHat n ω i - (p.weights i : ℝ)) / (p.weights i : ℝ)) -
                  ((pHat n ω i - (p.weights i : ℝ)) / (p.weights i : ℝ)) ^ 2)|
            ≤ ∑ _i : ι,
                (4 / m ^ 2 *
                  (‖√(n : ℝ) • D n ω‖ * ‖√(n : ℝ) • D n ω‖ * ‖D n ω‖)) :=
              Finset.sum_le_sum fun i _ ↦ hterm_le i
          _ = C *
                (‖√(n : ℝ) • D n ω‖ * ‖√(n : ℝ) • D n ω‖ * ‖D n ω‖) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              simp only [C]
              ring
      have hnonneg_cub :
          0 ≤ C * (‖√(n : ℝ) • D n ω‖ * ‖√(n : ℝ) • D n ω‖ *
            ‖D n ω‖) := by
        positivity
      rw [abs_of_nonneg hnonneg_cub] at hcub_bd
      linarith
    calc μ {ω | ε ≤ ‖G2 n ω - X2 n ω - (0 : Ω → ℝ) ω‖}
        ≤ μ (B ∪
            {ω | (m / 2) * |(1 : ℝ)| < ‖(fun (m : ℕ) ω ↦ ‖D m ω‖) n ω‖} ∪
            {ω | (ε / 2) * |(1 : ℝ)| <
              ‖C * (‖√(n : ℝ) • D n ω‖ * ‖√(n : ℝ) • D n ω‖ *
                ‖D n ω‖)‖}) := measure_mono hsub
      _ ≤ μ (B ∪
              {ω | (m / 2) * |(1 : ℝ)| < ‖(fun (m : ℕ) ω ↦ ‖D m ω‖) n ω‖}) +
            μ {ω | (ε / 2) * |(1 : ℝ)| <
              ‖C * (‖√(n : ℝ) • D n ω‖ * ‖√(n : ℝ) • D n ω‖ *
                ‖D n ω‖)‖} :=
            measure_union_le _ _
      _ ≤ μ B +
            μ {ω | (m / 2) * |(1 : ℝ)| < ‖(fun (m : ℕ) ω ↦ ‖D m ω‖) n ω‖} +
            μ {ω | (ε / 2) * |(1 : ℝ)| <
              ‖C * (‖√(n : ℝ) • D n ω‖ * ‖√(n : ℝ) • D n ω‖ *
                ‖D n ω‖)‖} :=
            add_le_add (measure_union_le _ _) le_rfl
      _ ≤ 0 + ENNReal.ofReal (γ.toReal / 2) + ENNReal.ofReal (γ.toReal / 2) :=
            add_le_add (add_le_add hB_null.le h1.le) h2.le
      _ = γ := by
            rw [zero_add, ← ENNReal.ofReal_add (half_pos hγ_pos).le (half_pos hγ_pos).le,
              add_halves, ENNReal.ofReal_toReal hγ_top]
  exact tendstoInDistribution_of_tendstoInMeasure_sub _ _ hX2_dist happrox hG2_meas

end WilksChiSquared

end DevianceAndWilks

section CompositeLogLinearWilks

section SubmodelBirchAndRank

/-- The all-ones intercept vector `(1)_{i ∈ ι}` in `EuclideanSpace ℝ ι`. -/
noncomputable def allOnesVec (ι : Type*) [Fintype ι] : EuclideanSpace ℝ ι :=
  (EuclideanSpace.equiv ι ℝ).symm fun _ ↦ 1

@[simp]
theorem allOnesVec_apply (ι : Type*) [Fintype ι] (i : ι) : allOnesVec ι i = 1 :=
  rfl

/-- A vector `q : EuclideanSpace ℝ ι` is a **strictly positive log-linear probability
distribution** in subspace `V_M` if `q i > 0` for all `i`, `∑ i, q i = 1`, and the
log-probability vector `(log (q i))_{i ∈ ι}` belongs to `V_M`. -/
def IsLogLinearProb {ι : Type*} [Fintype ι]
    (V_M : Submodule ℝ (EuclideanSpace ℝ ι)) (q : EuclideanSpace ℝ ι) : Prop :=
  (∀ i, 0 < q i) ∧ ∑ i, q i = 1 ∧
    ((EuclideanSpace.equiv ι ℝ).symm fun i ↦ Real.log (q i)) ∈ V_M

private lemma univ_nonempty_of_sum_eq_one {ι : Type*} [Fintype ι] {q : ι → ℝ}
    (hq : ∑ i : ι, q i = 1) : (Finset.univ : Finset ι).Nonempty := by
  rcases (Finset.univ : Finset ι).eq_empty_or_nonempty with h | h
  · have hsum : ∑ i : ι, q i = 0 := by simp [Finset.univ_eq_empty_iff.1 h]
    exact absurd (hsum.symm.trans hq) zero_ne_one
  · exact h

private lemma coord_le_one_of_pos_sum_eq_one {ι : Type*} [Fintype ι] {q : ι → ℝ}
    (hq_pos : ∀ i, 0 < q i) (hq_sum : ∑ i : ι, q i = 1) (i : ι) : q i ≤ 1 := by
  have hle : q i ≤ ∑ j : ι, q j :=
    Finset.single_le_sum (fun j _ ↦ (hq_pos j).le) (Finset.mem_univ i)
  linarith

private lemma sum_le_single_of_nonpos {ι : Type*} [Fintype ι] {f : ι → ℝ}
    (hf : ∀ i, f i ≤ 0) (i : ι) : ∑ j : ι, f j ≤ f i := by
  have h := Finset.single_le_sum (fun j _ ↦ neg_nonneg.2 (hf j)) (Finset.mem_univ i)
  simp only [Finset.sum_neg_distrib] at h
  linarith

/-- **Birch First-Order Optimality Equations** (Wasserman, §19.3):
if `V_M` contains the intercept `allOnesVec ι`, `∑ i, pHat i = 1`, and `q` maximizes
`r ↦ ∑ i, pHat i * log (r i)` among all `r` satisfying `IsLogLinearProb V_M r`, then
`pHat - q` is orthogonal to `V_M`: `∀ v ∈ V_M, ∑ i, (pHat i - q i) * v i = 0`. -/
theorem birch_orthogonality_of_submodel_mle {ι : Type*} [Fintype ι]
    {V_M : Submodule ℝ (EuclideanSpace ℝ ι)} (hone : allOnesVec ι ∈ V_M)
    {pHat q : EuclideanSpace ℝ ι} (hpHat_sum : ∑ i, pHat i = 1)
    (hq : IsLogLinearProb V_M q)
    (hmax : ∀ r : EuclideanSpace ℝ ι, IsLogLinearProb V_M r →
      ∑ i, pHat i * Real.log (r i) ≤ ∑ i, pHat i * Real.log (q i)) :
    ∀ v ∈ V_M, ∑ i, (pHat i - q i) * v i = 0 := by
  intro v hv
  have hne : (Finset.univ : Finset ι).Nonempty := univ_nonempty_of_sum_eq_one hq.2.1
  let Z : ℝ → ℝ := fun t ↦ ∑ j : ι, q j * Real.exp (t * v j)
  let r : ℝ → EuclideanSpace ℝ ι := fun t ↦
    (EuclideanSpace.equiv ι ℝ).symm fun i ↦ q i * Real.exp (t * v i) / Z t
  have hZ_pos (t : ℝ) : 0 < Z t :=
    Finset.sum_pos (fun j _ ↦ mul_pos (hq.1 j) (Real.exp_pos _)) hne
  have hZ0 : Z 0 = 1 := by simp [Z, hq.2.1]
  have hr0 : r 0 = q := by
    ext i
    simp [r, hZ0]
  have hr_mem (t : ℝ) : IsLogLinearProb V_M (r t) := by
    refine ⟨fun i ↦ div_pos (mul_pos (hq.1 i) (Real.exp_pos _)) (hZ_pos t), ?_, ?_⟩
    · change ∑ i : ι, q i * Real.exp (t * v i) / Z t = 1
      rw [← Finset.sum_div]
      exact div_self (hZ_pos t).ne'
    · have hlog_vec : ((EuclideanSpace.equiv ι ℝ).symm fun i ↦ Real.log (r t i)) =
          ((EuclideanSpace.equiv ι ℝ).symm fun i ↦ Real.log (q i)) + t • v -
            Real.log (Z t) • allOnesVec ι := by
        ext i
        change Real.log (q i * Real.exp (t * v i) / Z t) =
          Real.log (q i) + t * v i - Real.log (Z t) * 1
        rw [Real.log_div (mul_pos (hq.1 i) (Real.exp_pos _)).ne' (hZ_pos t).ne',
          Real.log_mul (hq.1 i).ne' (Real.exp_pos _).ne', Real.log_exp, mul_one]
      rw [hlog_vec]
      exact V_M.sub_mem (V_M.add_mem hq.2.2 (V_M.smul_mem t hv)) (V_M.smul_mem _ hone)
  let f : ℝ → ℝ := fun t ↦ ∑ i : ι, pHat i * Real.log (r t i)
  have hf_eq (t : ℝ) : f t = (∑ i : ι, pHat i * Real.log (q i)) +
      t * (∑ i : ι, pHat i * v i) - (∑ i : ι, pHat i) * Real.log (Z t) := by
    dsimp only [f]
    have hterm (i : ι) : pHat i * Real.log (r t i) =
        pHat i * Real.log (q i) + t * (pHat i * v i) - pHat i * Real.log (Z t) := by
      change pHat i * Real.log (q i * Real.exp (t * v i) / Z t) = _
      rw [Real.log_div (mul_pos (hq.1 i) (Real.exp_pos _)).ne' (hZ_pos t).ne',
        Real.log_mul (hq.1 i).ne' (Real.exp_pos _).ne', Real.log_exp]
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul]
  have hZ_deriv : HasDerivAt Z (∑ j : ι, q j * v j) 0 := by
    have hterm (j : ι) : HasDerivAt (fun t ↦ q j * Real.exp (t * v j)) (q j * v j) 0 := by
      have hlin : HasDerivAt (fun t : ℝ ↦ t * v j) (1 * v j) 0 :=
        (hasDerivAt_id (0 : ℝ)).mul_const (v j)
      have hexp := hlin.exp
      simpa using hexp.const_mul (q j)
    simpa [Z] using HasDerivAt.fun_sum fun j _ ↦ hterm j
  have hlogZ_deriv : HasDerivAt (fun t ↦ Real.log (Z t)) (∑ j : ι, q j * v j) 0 := by
    have hcomp := hZ_deriv.log (by rw [hZ0]; exact one_ne_zero)
    simpa [hZ0] using hcomp
  have hf_deriv : HasDerivAt f (∑ i : ι, (pHat i - q i) * v i) 0 := by
    have hlin0 : HasDerivAt (fun t : ℝ ↦ t * (∑ i : ι, pHat i * v i))
        (1 * (∑ i : ι, pHat i * v i)) 0 :=
      (hasDerivAt_id (0 : ℝ)).mul_const (∑ i : ι, pHat i * v i)
    have hlin := hlin0.const_add (∑ i : ι, pHat i * Real.log (q i))
    have hsub := hlin.fun_sub (hlogZ_deriv.const_mul (∑ i : ι, pHat i))
    have hfun : (fun t : ℝ ↦ (∑ i : ι, pHat i * Real.log (q i)) +
        t * (∑ i : ι, pHat i * v i) - (∑ i : ι, pHat i) * Real.log (Z t)) = f := by
      ext t
      exact (hf_eq t).symm
    rw [hfun] at hsub
    refine hsub.congr_deriv ?_
    rw [hpHat_sum, one_mul, one_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hlocal : IsLocalMax f 0 :=
    Filter.Eventually.of_forall fun t ↦ by
      have hm := hmax (r t) (hr_mem t)
      simpa [f, hr0] using hm
  exact hlocal.hasDerivAt_eq_zero hf_deriv

/-- **Birch Optimality Characterization of the Submodel MLE** (Wasserman, §19.3):
assuming `allOnesVec ι ∈ V_M` and `∑ i, pHat i = 1`, a strictly positive log-linear PMF `q` in
`V_M` maximizes `r ↦ ∑ i, pHat i * log (r i)` over `IsLogLinearProb V_M` if and only if
`∀ v ∈ V_M, ∑ i, (pHat i - q i) * v i = 0`. -/
theorem submodel_mle_logLik_maximizer_iff {ι : Type*} [Fintype ι]
    {V_M : Submodule ℝ (EuclideanSpace ℝ ι)} (hone : allOnesVec ι ∈ V_M)
    {pHat q : EuclideanSpace ℝ ι} (hpHat_sum : ∑ i, pHat i = 1)
    (hq : IsLogLinearProb V_M q) :
    (∀ r : EuclideanSpace ℝ ι, IsLogLinearProb V_M r →
      ∑ i, pHat i * Real.log (r i) ≤ ∑ i, pHat i * Real.log (q i)) ↔
      ∀ v ∈ V_M, ∑ i, (pHat i - q i) * v i = 0 := by
  refine ⟨fun hmax ↦ birch_orthogonality_of_submodel_mle hone hpHat_sum hq hmax, ?_⟩
  intro hbirch r hr
  let v : EuclideanSpace ℝ ι :=
    ((EuclideanSpace.equiv ι ℝ).symm fun i ↦ Real.log (r i)) -
      ((EuclideanSpace.equiv ι ℝ).symm fun i ↦ Real.log (q i))
  have hv : v ∈ V_M := V_M.sub_mem hr.2.2 hq.2.2
  have hzero := hbirch v hv
  have hv_apply (i : ι) : v i = Real.log (r i) - Real.log (q i) := rfl
  simp_rw [hv_apply, sub_mul, Finset.sum_sub_distrib, sub_eq_zero] at hzero
  have hkl : ∑ i : ι, q i * (Real.log (r i) - Real.log (q i)) ≤ 0 := by
    have hterm (i : ι) : q i * (Real.log (r i) - Real.log (q i)) ≤ r i - q i := by
      rw [← Real.log_div (hr.1 i).ne' (hq.1 i).ne']
      have hlog := Real.log_le_sub_one_of_pos (div_pos (hr.1 i) (hq.1 i))
      have hmul := mul_le_mul_of_nonneg_left hlog (hq.1 i).le
      have heq : q i * (r i / q i - 1) = r i - q i := by
        field_simp [(hq.1 i).ne']
      linarith
    calc ∑ i : ι, q i * (Real.log (r i) - Real.log (q i))
        ≤ ∑ i : ι, (r i - q i) := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = 0 := by rw [Finset.sum_sub_distrib, hr.2.1, hq.2.1, sub_self]
  have hdiff : ∑ i : ι, pHat i * (Real.log (r i) - Real.log (q i)) =
      ∑ i : ι, pHat i * Real.log (r i) - ∑ i : ι, pHat i * Real.log (q i) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  linarith

/-- **Uniqueness of the Submodel MLE**: at most one strictly positive PMF in `V_M` satisfies
Birch's orthogonality equations. -/
theorem submodel_mle_unique {ι : Type*} [Fintype ι]
    {V_M : Submodule ℝ (EuclideanSpace ℝ ι)} {pHat q₁ q₂ : EuclideanSpace ℝ ι}
    (hq₁ : IsLogLinearProb V_M q₁) (hq₂ : IsLogLinearProb V_M q₂)
    (hbirch₁ : ∀ v ∈ V_M, ∑ i, (pHat i - q₁ i) * v i = 0)
    (hbirch₂ : ∀ v ∈ V_M, ∑ i, (pHat i - q₂ i) * v i = 0) :
    q₁ = q₂ := by
  let v : EuclideanSpace ℝ ι :=
    ((EuclideanSpace.equiv ι ℝ).symm fun i ↦ Real.log (q₂ i)) -
      ((EuclideanSpace.equiv ι ℝ).symm fun i ↦ Real.log (q₁ i))
  have hv : v ∈ V_M := V_M.sub_mem hq₂.2.2 hq₁.2.2
  have h1 := hbirch₁ v hv
  have h2 := hbirch₂ v hv
  have hdiff : ∑ i : ι, (q₂ i - q₁ i) * (Real.log (q₂ i) - Real.log (q₁ i)) = 0 := by
    have hsub : ∑ i : ι, (pHat i - q₁ i) * v i - ∑ i : ι, (pHat i - q₂ i) * v i = 0 := by
      linarith
    rw [← Finset.sum_sub_distrib] at hsub
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hsub
    have hvi : v i = Real.log (q₂ i) - Real.log (q₁ i) := rfl
    rw [hvi]
    ring
  have hnn : ∀ i ∈ (Finset.univ : Finset ι),
      0 ≤ (q₂ i - q₁ i) * (Real.log (q₂ i) - Real.log (q₁ i)) := by
    intro i _
    rcases le_total (q₁ i) (q₂ i) with hle | hle
    · exact mul_nonneg (sub_nonneg.2 hle) (sub_nonneg.2 (Real.log_le_log (hq₁.1 i) hle))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 hle)
        (sub_nonpos.2 (Real.log_le_log (hq₂.1 i) hle))
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hdiff
  ext i
  have hi := hzero i (Finset.mem_univ i)
  rcases lt_trichotomy (q₁ i) (q₂ i) with hlt | heq | hgt
  · have hpos : 0 < (q₂ i - q₁ i) * (Real.log (q₂ i) - Real.log (q₁ i)) :=
      mul_pos (sub_pos.2 hlt) (sub_pos.2 (Real.log_lt_log (hq₁.1 i) hlt))
    linarith
  · exact heq
  · have hpos : 0 < (q₂ i - q₁ i) * (Real.log (q₂ i) - Real.log (q₁ i)) :=
      mul_pos_of_neg_of_neg (sub_neg.2 hgt) (sub_neg.2 (Real.log_lt_log (hq₂.1 i) hgt))
    linarith

/-- **Existence and Uniqueness of the Submodel MLE for Positive Cell Proportions**:
if `allOnesVec ι ∈ V_M`, `∀ i, 0 < pHat i`, and `∑ i, pHat i = 1`, there exists a unique
`q` satisfying `IsLogLinearProb V_M q` that maximizes `r ↦ ∑ i, pHat i * log (r i)` over
`IsLogLinearProb V_M`. -/
theorem submodel_mle_exists_of_pos {ι : Type*} [Fintype ι]
    {V_M : Submodule ℝ (EuclideanSpace ℝ ι)} (hone : allOnesVec ι ∈ V_M)
    {pHat : EuclideanSpace ℝ ι} (hpHat_pos : ∀ i, 0 < pHat i)
    (hpHat_sum : ∑ i, pHat i = 1) :
    ∃! q : EuclideanSpace ℝ ι, IsLogLinearProb V_M q ∧
      ∀ r : EuclideanSpace ℝ ι, IsLogLinearProb V_M r →
        ∑ i, pHat i * Real.log (r i) ≤ ∑ i, pHat i * Real.log (q i) := by
  have hne : (Finset.univ : Finset ι).Nonempty := univ_nonempty_of_sum_eq_one hpHat_sum
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 (Finset.card_pos.2 hne)
  have hcard_ge : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.2 (Finset.card_pos.2 hne)
  let u : EuclideanSpace ℝ ι := (Fintype.card ι : ℝ)⁻¹ • allOnesVec ι
  have hu_prob : IsLogLinearProb V_M u := by
    refine ⟨fun i ↦ ?_, ?_, ?_⟩
    · change 0 < (Fintype.card ι : ℝ)⁻¹ * 1
      positivity
    · change ∑ _i : ι, (Fintype.card ι : ℝ)⁻¹ * 1 = 1
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        mul_inv_cancel₀ hcard_pos.ne']
    · have hlog_u : ((EuclideanSpace.equiv ι ℝ).symm fun i ↦ Real.log (u i)) =
          (-Real.log (Fintype.card ι)) • allOnesVec ι := by
        ext i
        change Real.log ((Fintype.card ι : ℝ)⁻¹ * 1) = (-Real.log (Fintype.card ι)) * 1
        rw [mul_one, Real.log_inv, mul_one]
      rw [hlog_u]
      exact V_M.smul_mem _ hone
  have hfu : ∑ i : ι, pHat i * Real.log (u i) = -Real.log (Fintype.card ι) := by
    have hterm (i : ι) : pHat i * Real.log (u i) = pHat i * (-Real.log (Fintype.card ι)) := by
      change pHat i * Real.log ((Fintype.card ι : ℝ)⁻¹ * 1) = _
      rw [mul_one, Real.log_inv]
    simp_rw [hterm, ← Finset.sum_mul, hpHat_sum, one_mul]
  let ε : ι → ℝ := fun i ↦ Real.exp (-Real.log (Fintype.card ι) / pHat i)
  have hε_pos (i : ι) : 0 < ε i := Real.exp_pos _
  let B : Set (EuclideanSpace ℝ ι) :=
    (EuclideanSpace.equiv ι ℝ) ⁻¹' Set.pi Set.univ fun i ↦ Set.Icc (ε i) 1
  have hB_compact : IsCompact B := by
    have heq : B = (EuclideanSpace.equiv ι ℝ).symm ''
        (Set.pi Set.univ fun i ↦ Set.Icc (ε i) 1) := by
      ext q
      constructor
      · intro hq
        exact ⟨EuclideanSpace.equiv ι ℝ q, hq, (EuclideanSpace.equiv ι ℝ).symm_apply_apply q⟩
      · rintro ⟨x, hx, rfl⟩
        simpa only [B, Set.mem_preimage, ContinuousLinearEquiv.apply_symm_apply] using hx
    rw [heq]
    exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
      (EuclideanSpace.equiv ι ℝ).symm.continuous
  have hB_closed : IsClosed B := hB_compact.isClosed
  let logVec : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun q ↦
    (EuclideanSpace.equiv ι ℝ).symm fun i ↦ Real.log (q i)
  have hlog_cont : ContinuousOn logVec B := by
    refine (EuclideanSpace.equiv ι ℝ).symm.continuous.continuousOn.comp ?_
      (Set.mapsTo_univ _ _)
    rw [continuousOn_pi]
    intro i
    refine Real.continuousOn_log.comp (EuclideanSpace.proj i).continuous.continuousOn ?_
    intro q hq
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies,
      Set.mem_compl_iff, Set.mem_singleton_iff, B] at hq ⊢
    exact ((hε_pos i).trans_le (hq i).1).ne'
  let S₁ : Set (EuclideanSpace ℝ ι) := {q | ∑ i : ι, q i = 1}
  have hS₁_closed : IsClosed S₁ := by
    have hc : Continuous fun q : EuclideanSpace ℝ ι ↦ ∑ i : ι, q i := by fun_prop
    exact isClosed_eq hc continuous_const
  let K : Set (EuclideanSpace ℝ ι) := (B ∩ logVec ⁻¹' (V_M : Set (EuclideanSpace ℝ ι))) ∩ S₁
  have hK_closed : IsClosed K :=
    (hlog_cont.preimage_isClosed_of_isClosed hB_closed V_M.isClosed_of_finiteDimensional).inter
      hS₁_closed
  have hK_compact : IsCompact K :=
    hB_compact.of_isClosed_subset hK_closed (Set.inter_subset_left.trans Set.inter_subset_left)
  have hu_mem : u ∈ K := by
    refine ⟨⟨?_, hu_prob.2.2⟩, hu_prob.2.1⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies, B]
    intro i
    have hp_le : pHat i ≤ 1 := coord_le_one_of_pos_sum_eq_one hpHat_pos hpHat_sum i
    have hlog_nn : 0 ≤ Real.log (Fintype.card ι) := Real.log_nonneg hcard_ge
    have hdiv_le : -Real.log (Fintype.card ι) / pHat i ≤ -Real.log (Fintype.card ι) := by
      rw [neg_div, neg_le_neg_iff]
      exact le_div_self hlog_nn (hpHat_pos i) hp_le
    have hu_eq : (EuclideanSpace.equiv ι ℝ u) i = Real.exp (-Real.log (Fintype.card ι)) := by
      change (Fintype.card ι : ℝ)⁻¹ * 1 = _
      rw [mul_one, Real.exp_neg, Real.exp_log hcard_pos]
    rw [hu_eq]
    exact ⟨Real.exp_le_exp.2 hdiv_le, Real.exp_le_one_iff.2 (neg_nonpos.2 hlog_nn)⟩
  let f : EuclideanSpace ℝ ι → ℝ := fun q ↦ ∑ i : ι, pHat i * Real.log (q i)
  have hf_cont : ContinuousOn f K := by
    have hterm_cont (i : ι) :
        ContinuousOn (fun q : EuclideanSpace ℝ ι ↦ pHat i * Real.log (q i)) K :=
      continuousOn_const.mul
        (Real.continuousOn_log.comp (EuclideanSpace.proj i).continuous.continuousOn
          fun q hq ↦ by
            have hqB : q ∈ B := hq.1.1
            simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies,
              Set.mem_compl_iff, Set.mem_singleton_iff, B] at hqB ⊢
            exact ((hε_pos i).trans_le (hqB i).1).ne')
    classical
    change ContinuousOn (fun q ↦ ∑ i ∈ (Finset.univ : Finset ι), pHat i * Real.log (q i)) K
    induction (Finset.univ : Finset ι) using Finset.induction_on with
    | empty =>
      simpa using (continuousOn_const : ContinuousOn (fun _ : EuclideanSpace ℝ ι ↦ (0 : ℝ)) K)
    | @insert a s ha ih =>
      simpa [Finset.sum_insert ha] using (hterm_cont a).fun_add ih
  obtain ⟨qStar, hqStar_mem, hqStar_max⟩ := hK_compact.exists_isMaxOn ⟨u, hu_mem⟩ hf_cont
  have hqStar_prob : IsLogLinearProb V_M qStar :=
    ⟨fun i ↦ (hε_pos i).trans_le (hqStar_mem.1.1 i (Set.mem_univ i)).1,
      hqStar_mem.2, hqStar_mem.1.2⟩
  have hqStar_all : ∀ r : EuclideanSpace ℝ ι, IsLogLinearProb V_M r → f r ≤ f qStar := by
    intro r hr
    by_cases hru : f r < f u
    · exact hru.le.trans (hqStar_max hu_mem)
    · have hr_ge : f u ≤ f r := not_lt.1 hru
      have hr_mem : r ∈ K := by
        refine ⟨⟨?_, hr.2.2⟩, hr.2.1⟩
        simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies, B]
        intro i
        have hr_le : r i ≤ 1 := coord_le_one_of_pos_sum_eq_one hr.1 hr.2.1 i
        refine ⟨?_, hr_le⟩
        have hterm_nonpos (j : ι) : pHat j * Real.log (r j) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (hpHat_pos j).le
            (Real.log_nonpos (hr.1 j).le (coord_le_one_of_pos_sum_eq_one hr.1 hr.2.1 j))
        have hsingle : f r ≤ pHat i * Real.log (r i) := sum_le_single_of_nonpos hterm_nonpos i
        have hle_log : -Real.log (Fintype.card ι) / pHat i ≤ Real.log (r i) :=
          (div_le_iff₀' (hpHat_pos i)).2 (by linarith [hfu, hr_ge, hsingle])
        change ε i ≤ r i
        rw [← Real.exp_log (hr.1 i)]
        exact Real.exp_le_exp.2 hle_log
      exact hqStar_max hr_mem
  refine ⟨qStar, ⟨hqStar_prob, hqStar_all⟩, fun q hq ↦ ?_⟩
  exact submodel_mle_unique hq.1 hqStar_prob
    (birch_orthogonality_of_submodel_mle hone hpHat_sum hq.1 hq.2)
    (birch_orthogonality_of_submodel_mle hone hpHat_sum hqStar_prob hqStar_all)

/-- **Deterministic Consistency / Continuity of Submodel MLEs**:
if `pVec` lies in `IsLogLinearProb V_M`, then any sequence of submodel MLEs corresponding to cell
proportions `pHat → pVec` converges uniformly to `pVec`. -/
theorem submodel_mle_consistent_of_pos {ι : Type*} [Fintype ι]
    {V_M : Submodule ℝ (EuclideanSpace ℝ ι)}
    {pVec : EuclideanSpace ℝ ι} (hp_model : IsLogLinearProb V_M pVec) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ pHat q : EuclideanSpace ℝ ι,
        ‖pHat - pVec‖ < δ → ∑ i, pHat i = 1 → IsLogLinearProb V_M q →
        (∀ r : EuclideanSpace ℝ ι, IsLogLinearProb V_M r →
          ∑ i, pHat i * Real.log (r i) ≤ ∑ i, pHat i * Real.log (q i)) →
        ‖q - pVec‖ < ε := by
  intro ε hε
  by_contra hbad
  push Not at hbad
  have hseq (k : ℕ) : ∃ pHat q : EuclideanSpace ℝ ι,
      ‖pHat - pVec‖ < ((k : ℝ) + 1)⁻¹ ∧ ∑ i, pHat i = 1 ∧ IsLogLinearProb V_M q ∧
      (∀ r : EuclideanSpace ℝ ι, IsLogLinearProb V_M r →
        ∑ i, pHat i * Real.log (r i) ≤ ∑ i, pHat i * Real.log (q i)) ∧
      ε ≤ ‖q - pVec‖ :=
    hbad ((k : ℝ) + 1)⁻¹ (by positivity)
  choose pHat q hpHat_dist hpHat_sum hq_prob hq_max hq_far using hseq
  let S_box : Set (EuclideanSpace ℝ ι) :=
    (EuclideanSpace.equiv ι ℝ) ⁻¹' Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1
  have hS_compact : IsCompact S_box := by
    have heq : S_box = (EuclideanSpace.equiv ι ℝ).symm ''
        (Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1) := by
      ext r
      constructor
      · intro hr
        exact ⟨EuclideanSpace.equiv ι ℝ r, hr, (EuclideanSpace.equiv ι ℝ).symm_apply_apply r⟩
      · rintro ⟨x, hx, rfl⟩
        simpa only [S_box, Set.mem_preimage, ContinuousLinearEquiv.apply_symm_apply] using hx
    rw [heq]
    exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
      (EuclideanSpace.equiv ι ℝ).symm.continuous
  have hq_box (k : ℕ) : q k ∈ S_box := by
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies, S_box]
    intro i
    exact ⟨(hq_prob k).1 i |>.le, coord_le_one_of_pos_sum_eq_one (hq_prob k).1 (hq_prob k).2.1 i⟩
  obtain ⟨qStar, _, φ, hφ_mono, hφ_lim⟩ := hS_compact.tendsto_subseq hq_box
  have hpHat_lim : Filter.Tendsto (pHat ∘ φ) Filter.atTop (𝓝 pVec) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ (hpHat_dist (φ k)).le) ?_
    have hinv : Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) Filter.atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact hinv.comp hφ_mono.tendsto_atTop
  have hne : (Finset.univ : Finset ι).Nonempty := univ_nonempty_of_sum_eq_one hp_model.2.1
  let m : ℝ := Finset.univ.inf' hne fun i ↦ pVec i
  have hm_pos : 0 < m := (Finset.lt_inf'_iff _).2 fun i _ ↦ hp_model.1 i
  have hm_le (i : ι) : m ≤ pVec i := Finset.inf'_le _ (Finset.mem_univ i)
  let L₀ : ℝ := ∑ i : ι, pVec i * Real.log (pVec i)
  have hpHat_ev : ∀ᶠ k in Filter.atTop, ∀ i : ι, m / 2 ≤ pHat (φ k) i := by
    have hev := (tendsto_iff_norm_sub_tendsto_zero.1 hpHat_lim).eventually
      (gt_mem_nhds (half_pos hm_pos))
    filter_upwards [hev] with k hk i
    have h1 : |pHat (φ k) i - pVec i| ≤ ‖pHat (φ k) - pVec‖ :=
      PiLp.norm_apply_le (pHat (φ k) - pVec) i
    have h2 : |pHat (φ k) i - pVec i| < m / 2 := h1.trans_lt (by simpa using hk)
    linarith [(abs_lt.1 h2).1, hm_le i]
  have hL_lim : Filter.Tendsto
      (fun k ↦ ∑ i : ι, pHat (φ k) i * Real.log (pVec i)) Filter.atTop (𝓝 L₀) := by
    refine tendsto_finset_sum' Finset.univ fun i _ ↦ ?_
    exact ((EuclideanSpace.proj i).continuous.tendsto pVec |>.comp hpHat_lim).mul_const _
  have hL_ev : ∀ᶠ k in Filter.atTop, L₀ - 1 ≤ ∑ i : ι, pHat (φ k) i * Real.log (pVec i) :=
    hL_lim.eventually (le_mem_nhds (by linarith))
  let c : ℝ := Real.exp ((L₀ - 1) / (m / 2))
  have hc_pos : 0 < c := Real.exp_pos _
  have hq_lb : ∀ᶠ k in Filter.atTop, ∀ i : ι, c ≤ q (φ k) i := by
    filter_upwards [hpHat_ev, hL_ev] with k hpk hLk i
    have hterm_nonpos (j : ι) : pHat (φ k) j * Real.log (q (φ k) j) ≤ 0 := by
      have hpj : 0 ≤ pHat (φ k) j := (half_pos hm_pos).le.trans (hpk j)
      have hlj : Real.log (q (φ k) j) ≤ 0 := Real.log_nonpos ((hq_prob (φ k)).1 j).le
        (coord_le_one_of_pos_sum_eq_one (hq_prob (φ k)).1 (hq_prob (φ k)).2.1 j)
      exact mul_nonpos_of_nonneg_of_nonpos hpj hlj
    have hsingle : ∑ j : ι, pHat (φ k) j * Real.log (q (φ k) j) ≤
        pHat (φ k) i * Real.log (q (φ k) i) :=
      sum_le_single_of_nonpos hterm_nonpos i
    have hopt := hq_max (φ k) pVec hp_model
    have hlog_le0 : Real.log (q (φ k) i) ≤ 0 := Real.log_nonpos ((hq_prob (φ k)).1 i).le
      (coord_le_one_of_pos_sum_eq_one (hq_prob (φ k)).1 (hq_prob (φ k)).2.1 i)
    have hmul_le : pHat (φ k) i * Real.log (q (φ k) i) ≤ (m / 2) * Real.log (q (φ k) i) :=
      mul_le_mul_of_nonpos_right (hpk i) hlog_le0
    have hdiv_le : (L₀ - 1) / (m / 2) ≤ Real.log (q (φ k) i) :=
      (div_le_iff₀' (half_pos hm_pos)).2 (by linarith)
    rw [← Real.exp_log ((hq_prob (φ k)).1 i)]
    exact Real.exp_le_exp.2 hdiv_le
  have hqStar_pos (i : ι) : 0 < qStar i := by
    have hlim_i : Filter.Tendsto (fun k ↦ q (φ k) i) Filter.atTop (𝓝 (qStar i)) :=
      (EuclideanSpace.proj i).continuous.tendsto qStar |>.comp hφ_lim
    have hc_le : c ≤ qStar i := ge_of_tendsto hlim_i (hq_lb.mono fun k hk ↦ hk i)
    exact hc_pos.trans_le hc_le
  have hqStar_sum : ∑ i : ι, qStar i = 1 := by
    have hlim_sum : Filter.Tendsto (fun k ↦ ∑ i : ι, q (φ k) i) Filter.atTop
        (𝓝 (∑ i : ι, qStar i)) :=
      tendsto_finset_sum' Finset.univ fun i _ ↦
        (EuclideanSpace.proj i).continuous.tendsto qStar |>.comp hφ_lim
    have hconst : (fun k ↦ ∑ i : ι, q (φ k) i) = fun _ ↦ (1 : ℝ) := by
      ext k
      exact (hq_prob (φ k)).2.1
    rw [hconst] at hlim_sum
    exact tendsto_nhds_unique hlim_sum tendsto_const_nhds
  have hqStar_sub : ((EuclideanSpace.equiv ι ℝ).symm fun i ↦ Real.log (qStar i)) ∈ V_M := by
    let logVec : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun r ↦
      (EuclideanSpace.equiv ι ℝ).symm fun i ↦ Real.log (r i)
    have hlog_lim : Filter.Tendsto (fun k ↦ logVec (q (φ k))) Filter.atTop
        (𝓝 (logVec qStar)) := by
      refine (EuclideanSpace.equiv ι ℝ).symm.continuous.tendsto _ |>.comp ?_
      rw [tendsto_pi_nhds]
      intro i
      exact (Real.continuousAt_log (hqStar_pos i).ne').tendsto.comp
        ((EuclideanSpace.proj i).continuous.tendsto qStar |>.comp hφ_lim)
    exact V_M.isClosed_of_finiteDimensional.mem_of_tendsto hlog_lim
      (Filter.Eventually.of_forall fun k ↦ (hq_prob (φ k)).2.2)
  have hqStar_le : L₀ ≤ ∑ i : ι, pVec i * Real.log (qStar i) := by
    have hlim_rhs : Filter.Tendsto
        (fun k ↦ ∑ i : ι, pHat (φ k) i * Real.log (q (φ k) i)) Filter.atTop
        (𝓝 (∑ i : ι, pVec i * Real.log (qStar i))) := by
      refine tendsto_finset_sum' Finset.univ fun i _ ↦ ?_
      exact ((EuclideanSpace.proj i).continuous.tendsto pVec |>.comp hpHat_lim).mul
        ((Real.continuousAt_log (hqStar_pos i).ne').tendsto.comp
          ((EuclideanSpace.proj i).continuous.tendsto qStar |>.comp hφ_lim))
    exact le_of_tendsto_of_tendsto hL_lim hlim_rhs
      (Filter.Eventually.of_forall fun k ↦ hq_max (φ k) pVec hp_model)
  have hkl_sum : ∑ i : ι, (qStar i - pVec i - pVec i * Real.log (qStar i / pVec i)) ≤ 0 := by
    have hdiff : ∑ i : ι, pVec i * Real.log (qStar i / pVec i) =
        (∑ i : ι, pVec i * Real.log (qStar i)) - L₀ := by
      have hterm (i : ι) : pVec i * Real.log (qStar i / pVec i) =
          pVec i * Real.log (qStar i) - pVec i * Real.log (pVec i) := by
        rw [Real.log_div (hqStar_pos i).ne' (hp_model.1 i).ne']
        ring
      simp_rw [hterm, Finset.sum_sub_distrib]
      rfl
    simp_rw [Finset.sum_sub_distrib, hqStar_sum, hp_model.2.1, sub_self, zero_sub, hdiff]
    linarith
  have hkl_nn : ∀ i ∈ (Finset.univ : Finset ι),
      0 ≤ qStar i - pVec i - pVec i * Real.log (qStar i / pVec i) := by
    intro i _
    have hlog := Real.log_le_sub_one_of_pos (div_pos (hqStar_pos i) (hp_model.1 i))
    have hmul := mul_le_mul_of_nonneg_left hlog (hp_model.1 i).le
    have heq : pVec i * (qStar i / pVec i - 1) = qStar i - pVec i := by
      field_simp [(hp_model.1 i).ne']
    linarith
  have hkl_zero := (Finset.sum_eq_zero_iff_of_nonneg hkl_nn).1
    (le_antisymm hkl_sum (Finset.sum_nonneg hkl_nn))
  have hqStar_eq : qStar = pVec := by
    ext i
    have hi := hkl_zero i (Finset.mem_univ i)
    by_contra hne_i
    have hdiv_ne : qStar i / pVec i ≠ 1 := by
      intro h1
      exact hne_i ((div_eq_one_iff_eq (hp_model.1 i).ne').1 h1)
    have hlt := Real.log_lt_sub_one_of_pos (div_pos (hqStar_pos i) (hp_model.1 i)) hdiv_ne
    have hmul := mul_lt_mul_of_pos_left hlt (hp_model.1 i)
    have heq : pVec i * (qStar i / pVec i - 1) = qStar i - pVec i := by
      field_simp [(hp_model.1 i).ne']
    linarith
  have hnorm_lim : Filter.Tendsto (fun k ↦ ‖q (φ k) - pVec‖) Filter.atTop (𝓝 0) := by
    rw [hqStar_eq] at hφ_lim
    simpa using (hφ_lim.sub (tendsto_const_nhds (x := pVec))).norm
  have hcontra : ε ≤ 0 := ge_of_tendsto hnorm_lim (Filter.Eventually.of_forall fun k ↦ hq_far (φ k))
  linarith

/-- The Fisher-information square-root scaling map `D_{√p} = diag(√p_i)` on
`EuclideanSpace ℝ ι`. -/
noncomputable def sqrtProbLin {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : StdSimplex NNReal ι) :
    EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι :=
  (Matrix.diagonal fun i ↦ √(p.weights i : ℝ)).toEuclideanLin

@[simp]
theorem sqrtProbLin_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : StdSimplex NNReal ι) (v : EuclideanSpace ℝ ι) (i : ι) :
    sqrtProbLin p v i = √(p.weights i : ℝ) * v i := by
  simp [sqrtProbLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]

@[simp]
theorem sqrtProbLin_allOnesVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : StdSimplex NNReal ι) :
    sqrtProbLin p (allOnesVec ι) = sqrtProbVec p := by
  ext i
  simp [sqrtProbVec]

theorem whiteningMatrix_sqrtProbLin {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : StdSimplex NNReal ι) (hp : ∀ i, 0 < p.weights i) (v : EuclideanSpace ℝ ι) :
    (whiteningMatrix p).toEuclideanLin (sqrtProbLin p v) = v := by
  ext i
  have hsqrt : √(p.weights i : ℝ) ≠ 0 := (Real.sqrt_pos.2 (NNReal.coe_pos.2 (hp i))).ne'
  simp [whiteningMatrix, Matrix.toLpLin_apply, Matrix.mulVec_diagonal, hsqrt]

theorem sqrtProbLin_whiteningMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : StdSimplex NNReal ι) (hp : ∀ i, 0 < p.weights i) (v : EuclideanSpace ℝ ι) :
    sqrtProbLin p ((whiteningMatrix p).toEuclideanLin v) = v := by
  ext i
  have hsqrt : √(p.weights i : ℝ) ≠ 0 := (Real.sqrt_pos.2 (NNReal.coe_pos.2 (hp i))).ne'
  simp [whiteningMatrix, Matrix.toLpLin_apply, Matrix.mulVec_diagonal, hsqrt]

theorem sqrtProbLin_injective {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : StdSimplex NNReal ι) (hp : ∀ i, 0 < p.weights i) :
    Function.Injective (sqrtProbLin p) := by
  intro v₁ v₂ h
  have := congrArg (whiteningMatrix p).toEuclideanLin h
  simpa [whiteningMatrix_sqrtProbLin p hp] using this

/-- If `allOnesVec ι ∈ V_M`, then `sqrtProbVec p ∈ V_M.map (sqrtProbLin p)`, so the whitened
residual subspace `(V_M.map (sqrtProbLin p))ᗮ` is contained in `(span {sqrtProbVec p})ᗮ`. -/
theorem orth_whitenedModelSpace_le_orth_sqrtProbVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : StdSimplex NNReal ι) {V_M : Submodule ℝ (EuclideanSpace ℝ ι)}
    (hone : allOnesVec ι ∈ V_M) :
    (V_M.map (sqrtProbLin p))ᗮ ≤ (Submodule.span ℝ {sqrtProbVec p})ᗮ := by
  refine Submodule.orthogonal_le ?_
  rw [Submodule.span_singleton_le_iff_mem]
  exact ⟨allOnesVec ι, hone, sqrtProbLin_allOnesVec p⟩

theorem finrank_whitenedModelSpace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : StdSimplex NNReal ι) (hp : ∀ i, 0 < p.weights i)
    (V_M : Submodule ℝ (EuclideanSpace ℝ ι)) :
    Module.finrank ℝ (V_M.map (sqrtProbLin p)) = Module.finrank ℝ V_M :=
  (Submodule.equivMapOfInjective (sqrtProbLin p) (sqrtProbLin_injective p hp) V_M).finrank_eq.symm

theorem finrank_orth_whitenedModelSpace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : StdSimplex NNReal ι) (hp : ∀ i, 0 < p.weights i)
    (V_M : Submodule ℝ (EuclideanSpace ℝ ι)) :
    Module.finrank ℝ (V_M.map (sqrtProbLin p))ᗮ = Fintype.card ι - Module.finrank ℝ V_M := by
  have hsum := Submodule.finrank_add_finrank_orthogonal (V_M.map (sqrtProbLin p))
  have hmap := finrank_whitenedModelSpace p hp V_M
  have hE : Module.finrank ℝ (EuclideanSpace ℝ ι) = Fintype.card ι := finrank_euclideanSpace
  omega

theorem finrank_orth_whitenedModelSpace_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : StdSimplex NNReal ι) (hp : ∀ i, 0 < p.weights i)
    (V_M : Submodule ℝ (EuclideanSpace ℝ ι)) :
    ((Module.finrank ℝ (V_M.map (sqrtProbLin p))ᗮ : ℕ) : ℝ) =
      (Fintype.card ι : ℝ) - (Module.finrank ℝ V_M : ℝ) := by
  have hle : Module.finrank ℝ V_M ≤ Fintype.card ι := by
    calc Module.finrank ℝ V_M ≤ Module.finrank ℝ (EuclideanSpace ℝ ι) := Submodule.finrank_le V_M
      _ = Fintype.card ι := finrank_euclideanSpace
  rw [finrank_orth_whitenedModelSpace p hp V_M, Nat.cast_sub hle]

end SubmodelBirchAndRank

section CompositeSubmodelWilks

private lemma abs_sub_log_one_add_le {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |t - Real.log (1 + t)| ≤ 2 * t ^ 2 := by
  have h1t_half : (1 / 2 : ℝ) ≤ 1 + t := by linarith [(abs_le.1 ht).1]
  have h1t_pos : 0 < 1 + t := by linarith
  have h1 : Real.log (1 + t) ≤ t := by simpa using Real.log_le_sub_one_of_pos h1t_pos
  have h2 : Real.log ((1 + t)⁻¹) ≤ (1 + t)⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos (inv_pos.2 h1t_pos)
  rw [Real.log_inv] at h2
  have hfrac : t + ((1 + t)⁻¹ - 1) = t ^ 2 / (1 + t) := by
    field_simp [h1t_pos.ne']
    ring
  have hdiv : t ^ 2 / (1 + t) ≤ 2 * t ^ 2 := by
    calc t ^ 2 / (1 + t) ≤ t ^ 2 / (1 / 2) :=
          div_le_div_of_nonneg_left (sq_nonneg t) (by norm_num) h1t_half
      _ = 2 * t ^ 2 := by ring
  rw [abs_of_nonneg (sub_nonneg.2 h1)]
  linarith

private lemma norm_whitening_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : StdSimplex NNReal ι) {m : ℝ} (hm_pos : 0 < m)
    (hm_le : ∀ i, m ≤ (p.weights i : ℝ)) (z : EuclideanSpace ℝ ι) :
    ‖(whiteningMatrix p).toEuclideanLin z‖ ≤ (√m)⁻¹ * ‖z‖ := by
  have hsq : ‖(whiteningMatrix p).toEuclideanLin z‖ ^ 2 ≤ ((√m)⁻¹ * ‖z‖) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, inv_pow, Real.sq_sqrt hm_pos.le,
      EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, whiteningMatrix, Matrix.mulVec_diagonal]
    have hi : 0 < (p.weights i : ℝ) := hm_pos.trans_le (hm_le i)
    rw [mul_pow, inv_pow, Real.sq_sqrt hi.le]
    have hdiv : (z i) ^ 2 * (p.weights i : ℝ)⁻¹ ≤ (z i) ^ 2 * m⁻¹ :=
      mul_le_mul_of_nonneg_left (inv_anti₀ hm_pos (hm_le i)) (sq_nonneg _)
    linarith [show m⁻¹ * z i ^ 2 = z i ^ 2 * m⁻¹ from mul_comm _ _]
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hsqrt

private lemma composite_wilks_quad_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : StdSimplex NNReal ι) (hp : ∀ i, 0 < p.weights i)
    (V_M : Submodule ℝ (EuclideanSpace ℝ ι))
    (hp_model : IsLogLinearProb V_M ((EuclideanSpace.equiv ι ℝ).symm fun i ↦ (p.weights i : ℝ)))
    {n : ℕ} (hn : 1 ≤ n) {pHat pTilde : EuclideanSpace ℝ ι}
    (hpTilde_prob : IsLogLinearProb V_M pTilde)
    (hbirch : ∀ v ∈ V_M, ∑ i, (pHat i - pTilde i) * v i = 0)
    {m : ℝ} (hm_pos : 0 < m) (hm_le : ∀ i, m ≤ (p.weights i : ℝ))
    (hdist : ‖pTilde - ((EuclideanSpace.equiv ι ℝ).symm fun i ↦ (p.weights i : ℝ))‖ ≤ m / 8) :
    let pVec : EuclideanSpace ℝ ι := (EuclideanSpace.equiv ι ℝ).symm fun i ↦ (p.weights i : ℝ)
    let w : EuclideanSpace ℝ ι :=
      (whiteningMatrix p).toEuclideanLin (√(n : ℝ) • (pHat - pVec))
    let K_M : Submodule ℝ (EuclideanSpace ℝ ι) := (V_M.map (sqrtProbLin p))ᗮ
    let X2 : ℝ := (n : ℝ) * ∑ i : ι, (pHat i - pTilde i) ^ 2 / pTilde i
    |X2 - ‖K_M.orthogonalProjectionOnto w‖ ^ 2| ≤
      (29 / (2 * m)) * ‖w‖ ^ 2 * ‖pTilde - pVec‖ := by
  intro pVec w K_M X2
  let L_M : Submodule ℝ (EuclideanSpace ℝ ι) := V_M.map (sqrtProbLin p)
  let uTilde : EuclideanSpace ℝ ι := (whiteningMatrix p).toEuclideanLin (pTilde - pVec)
  let logDiff : EuclideanSpace ℝ ι :=
    ((EuclideanSpace.equiv ι ℝ).symm fun i ↦ Real.log (pTilde i)) -
      ((EuclideanSpace.equiv ι ℝ).symm fun i ↦ Real.log (p.weights i : ℝ))
  have hlogDiff_mem : logDiff ∈ V_M := V_M.sub_mem hpTilde_prob.2.2 hp_model.2.2
  let u : EuclideanSpace ℝ ι := sqrtProbLin p logDiff
  have hu_mem : u ∈ L_M := ⟨logDiff, hlogDiff_mem, rfl⟩
  let r : EuclideanSpace ℝ ι := w - √(n : ℝ) • uTilde
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hsn_nn : 0 ≤ √(n : ℝ) := Real.sqrt_nonneg n
  have hsm_pos : 0 < √m := Real.sqrt_pos.2 hm_pos
  have huTilde_norm : ‖uTilde‖ ≤ (√m)⁻¹ * ‖pTilde - pVec‖ :=
    norm_whitening_le p hm_pos hm_le (pTilde - pVec)
  let C₁ : ℝ := 2 / √m
  have hC₁_pos : 0 < C₁ := div_pos two_pos hsm_pos
  have hsmall : 2 * C₁ * ‖uTilde‖ ≤ 1 / 2 := by
    calc 2 * C₁ * ‖uTilde‖
        ≤ 2 * (2 / √m) * ((√m)⁻¹ * ‖pTilde - pVec‖) :=
          mul_le_mul_of_nonneg_left huTilde_norm (by positivity)
      _ = (4 / (√m * √m)) * ‖pTilde - pVec‖ := by ring
      _ = (4 / m) * ‖pTilde - pVec‖ := by rw [Real.mul_self_sqrt hm_pos.le]
      _ ≤ (4 / m) * (m / 8) := mul_le_mul_of_nonneg_left hdist (by positivity)
      _ = 1 / 2 := by field_simp [hm_pos.ne']; norm_num
  have hcoord_diff (i : ι) : |pTilde i - (p.weights i : ℝ)| ≤ (p.weights i : ℝ) / 2 := by
    have h1 : |pTilde i - pVec i| ≤ ‖pTilde - pVec‖ := PiLp.norm_apply_le (pTilde - pVec) i
    have hpVec_i : pVec i = (p.weights i : ℝ) := rfl
    rw [← hpVec_i]
    calc |pTilde i - pVec i| ≤ m / 8 := h1.trans hdist
      _ ≤ m / 2 := by linarith
      _ ≤ pVec i / 2 := div_le_div_of_nonneg_right (hpVec_i.symm ▸ hm_le i) (by norm_num)
  have hu_err : ‖uTilde - u‖ ≤ C₁ * ‖uTilde‖ ^ 2 := by
    have hsq : ‖uTilde - u‖ ^ 2 ≤ (C₁ * ‖uTilde‖ ^ 2) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      have hterm (i : ι) : ((uTilde - u) i) ^ 2 ≤ (4 / m) * ((uTilde i) ^ 2) ^ 2 := by
        have hpi : 0 < (p.weights i : ℝ) := NNReal.coe_pos.2 (hp i)
        have hspi : 0 < √(p.weights i : ℝ) := Real.sqrt_pos.2 hpi
        let δ : ℝ := (pTilde i - (p.weights i : ℝ)) / (p.weights i : ℝ)
        have hδ_abs : |δ| ≤ 1 / 2 := by
          rw [abs_div, abs_of_pos hpi, div_le_iff₀ hpi]
          simpa [div_eq_mul_inv, mul_comm] using hcoord_diff i
        have huT_i : uTilde i = √(p.weights i : ℝ) * δ := by
          dsimp only [uTilde, δ]
          rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, whiteningMatrix, Matrix.mulVec_diagonal]
          have h1 : (pTilde - pVec) i = pTilde i - (p.weights i : ℝ) := rfl
          rw [h1]
          field_simp [hspi.ne', hpi.ne']
          rw [Real.sq_sqrt hpi.le]
        have hu_i : u i = √(p.weights i : ℝ) * Real.log (1 + δ) := by
          dsimp only [u]
          rw [sqrtProbLin_apply]
          congr 1
          have h1d : 1 + δ = pTilde i / (p.weights i : ℝ) := by
            dsimp only [δ]
            field_simp [hpi.ne']
            ring
          have hlog_eq : logDiff i = Real.log (pTilde i) - Real.log (p.weights i : ℝ) := rfl
          rw [hlog_eq, h1d, Real.log_div (hpTilde_prob.1 i).ne' hpi.ne']
        have hdiff_i : |(uTilde - u) i| ≤ (2 / √(p.weights i : ℝ)) * (uTilde i) ^ 2 := by
          have hsub : (uTilde - u) i = √(p.weights i : ℝ) * (δ - Real.log (1 + δ)) := by
            change uTilde i - u i = _
            rw [huT_i, hu_i]
            ring
          rw [hsub, abs_mul, abs_of_pos hspi]
          have hbd := abs_sub_log_one_add_le hδ_abs
          calc √(p.weights i : ℝ) * |δ - Real.log (1 + δ)|
              ≤ √(p.weights i : ℝ) * (2 * δ ^ 2) := mul_le_mul_of_nonneg_left hbd hspi.le
            _ = (2 / √(p.weights i : ℝ)) * (uTilde i) ^ 2 := by
                rw [huT_i, mul_pow, Real.sq_sqrt hpi.le]
                field_simp [hspi.ne']
                rw [Real.sq_sqrt hpi.le]
                ring
        have hsq_i : ((uTilde - u) i) ^ 2 ≤ ((2 / √(p.weights i : ℝ)) * (uTilde i) ^ 2) ^ 2 := by
          rw [← sq_abs ((uTilde - u) i)]
          exact pow_le_pow_left₀ (abs_nonneg _) hdiff_i 2
        calc ((uTilde - u) i) ^ 2
            ≤ (4 / (p.weights i : ℝ)) * ((uTilde i) ^ 2) ^ 2 := by
              refine hsq_i.trans_eq ?_
              rw [mul_pow, div_pow, Real.sq_sqrt hpi.le]
              ring
          _ ≤ (4 / m) * ((uTilde i) ^ 2) ^ 2 := by
              gcongr
              exact hm_le i
      calc ∑ i : ι, ((uTilde - u) i) ^ 2
          ≤ ∑ i : ι, (4 / m) * ((uTilde i) ^ 2) ^ 2 := Finset.sum_le_sum fun i _ ↦ hterm i
        _ = (4 / m) * ∑ i : ι, ((uTilde i) ^ 2) ^ 2 := (Finset.mul_sum _ _ _).symm
        _ ≤ (4 / m) * (∑ i : ι, (uTilde i) ^ 2) ^ 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ sq_nonneg _
        _ = (C₁ * ‖uTilde‖ ^ 2) ^ 2 := by
            rw [EuclideanSpace.real_norm_sq_eq, mul_pow, div_pow, Real.sq_sqrt hm_pos.le]
            ring
    have hsqrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hsqrt
  have hr_apply (i : ι) : r i = √(n : ℝ) * (pHat i - pTilde i) / √(p.weights i : ℝ) := by
    have h1 : r = √(n : ℝ) • (whiteningMatrix p).toEuclideanLin (pHat - pTilde) := by
      dsimp only [r, w, uTilde]
      rw [map_smul, ← smul_sub, ← map_sub, sub_sub_sub_cancel_right]
    rw [h1]
    change √(n : ℝ) * ((whiteningMatrix p).toEuclideanLin (pHat - pTilde) i) = _
    rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, whiteningMatrix, Matrix.mulVec_diagonal]
    have hsub : (pHat - pTilde) i = pHat i - pTilde i := rfl
    rw [hsub, div_eq_inv_mul]
    ring
  have hr_mem : r ∈ K_M := by
    rw [Submodule.mem_orthogonal]
    rintro z ⟨v, hv, rfl⟩
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    have hterm (i : ι) : r.ofLp i * (sqrtProbLin p v).ofLp i =
        √(n : ℝ) * ((pHat i - pTilde i) * v i) := by
      have h1 : (sqrtProbLin p v).ofLp i = √(p.weights i : ℝ) * v i := sqrtProbLin_apply p v i
      have h2 : r.ofLp i = √(n : ℝ) * (pHat i - pTilde i) / √(p.weights i : ℝ) := hr_apply i
      have hspi : √(p.weights i : ℝ) ≠ 0 := (Real.sqrt_pos.2 (NNReal.coe_pos.2 (hp i))).ne'
      rw [h1, h2]
      field_simp [hspi]
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.mul_sum, hbirch v hv, mul_zero]
  have hw_split : w = r + √(n : ℝ) • u + √(n : ℝ) • (uTilde - u) := by
    dsimp only [r]
    rw [smul_sub]
    abel
  have hL_r : L_M.starProjection r = 0 := (Submodule.starProjection_apply_eq_zero_iff L_M).2 hr_mem
  have hL_u : L_M.starProjection u = u := Submodule.starProjection_eq_self_iff.2 hu_mem
  have hL_w : L_M.starProjection w =
      √(n : ℝ) • u + √(n : ℝ) • L_M.starProjection (uTilde - u) := by
    conv_lhs => rw [hw_split]
    rw [map_add, map_add, hL_r, zero_add, map_smul, hL_u, map_smul]
  have hsn_uTilde_norm : √(n : ℝ) * ‖uTilde‖ ≤ 2 * ‖w‖ := by
    have heq : √(n : ℝ) • uTilde =
        L_M.starProjection w + √(n : ℝ) • ((uTilde - u) - L_M.starProjection (uTilde - u)) := by
      rw [hL_w, smul_sub, smul_sub]
      abel
    have hnorm : ‖√(n : ℝ) • uTilde‖ ≤ ‖L_M.starProjection w‖ +
        ‖√(n : ℝ) • ((uTilde - u) - L_M.starProjection (uTilde - u))‖ :=
      heq ▸ norm_add_le _ _
    have h1 : ‖L_M.starProjection w‖ ≤ ‖w‖ := Submodule.norm_starProjection_apply_le L_M w
    have h2 : ‖√(n : ℝ) • ((uTilde - u) - L_M.starProjection (uTilde - u))‖ ≤
        2 * √(n : ℝ) * ‖uTilde - u‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hsn_nn]
      have htri : ‖(uTilde - u) - L_M.starProjection (uTilde - u)‖ ≤ 2 * ‖uTilde - u‖ := by
        calc ‖(uTilde - u) - L_M.starProjection (uTilde - u)‖
            ≤ ‖uTilde - u‖ + ‖L_M.starProjection (uTilde - u)‖ := norm_sub_le _ _
          _ ≤ ‖uTilde - u‖ + ‖uTilde - u‖ :=
              add_le_add le_rfl (Submodule.norm_starProjection_apply_le L_M (uTilde - u))
          _ = 2 * ‖uTilde - u‖ := by ring
      calc √(n : ℝ) * ‖(uTilde - u) - L_M.starProjection (uTilde - u)‖
          ≤ √(n : ℝ) * (2 * ‖uTilde - u‖) := mul_le_mul_of_nonneg_left htri hsn_nn
        _ = 2 * √(n : ℝ) * ‖uTilde - u‖ := by ring
    have h3 : 2 * √(n : ℝ) * ‖uTilde - u‖ ≤ (1 / 2) * (√(n : ℝ) * ‖uTilde‖) := by
      calc 2 * √(n : ℝ) * ‖uTilde - u‖
          ≤ 2 * √(n : ℝ) * (C₁ * ‖uTilde‖ ^ 2) := mul_le_mul_of_nonneg_left hu_err (by positivity)
        _ = (2 * C₁ * ‖uTilde‖) * (√(n : ℝ) * ‖uTilde‖) := by ring
        _ ≤ (1 / 2) * (√(n : ℝ) * ‖uTilde‖) :=
            mul_le_mul_of_nonneg_right hsmall (by positivity)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hsn_nn] at hnorm
    linarith
  have hK_r : K_M.starProjection r = r := Submodule.starProjection_eq_self_iff.2 hr_mem
  have hu_orth : u ∈ K_Mᗮ := by
    rw [Submodule.mem_orthogonal]
    intro k hk
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal L_M k).1 hk u hu_mem
  have hK_u : K_M.starProjection u = 0 := (Submodule.starProjection_apply_eq_zero_iff K_M).2 hu_orth
  have hK_w : K_M.starProjection w = r + √(n : ℝ) • K_M.starProjection (uTilde - u) := by
    conv_lhs => rw [hw_split]
    rw [map_add, map_add, hK_r, map_smul, hK_u, smul_zero, add_zero, map_smul]
  have hr_proj_diff : ‖r - K_M.starProjection w‖ ≤ (4 / m) * ‖w‖ * ‖pTilde - pVec‖ := by
    have heq : r - K_M.starProjection w = -(√(n : ℝ) • K_M.starProjection (uTilde - u)) := by
      rw [hK_w]
      abel
    rw [heq, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hsn_nn]
    calc √(n : ℝ) * ‖K_M.starProjection (uTilde - u)‖
        ≤ √(n : ℝ) * ‖uTilde - u‖ :=
          mul_le_mul_of_nonneg_left (Submodule.norm_starProjection_apply_le K_M _) hsn_nn
      _ ≤ √(n : ℝ) * (C₁ * ‖uTilde‖ ^ 2) := mul_le_mul_of_nonneg_left hu_err hsn_nn
      _ = C₁ * (√(n : ℝ) * ‖uTilde‖) * ‖uTilde‖ := by ring
      _ ≤ C₁ * (2 * ‖w‖) * ((√m)⁻¹ * ‖pTilde - pVec‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsn_uTilde_norm hC₁_pos.le) huTilde_norm
            (norm_nonneg _) (by positivity)
      _ = (4 / (√m * √m)) * ‖w‖ * ‖pTilde - pVec‖ := by
          dsimp only [C₁]
          ring
      _ = (4 / m) * ‖w‖ * ‖pTilde - pVec‖ := by rw [Real.mul_self_sqrt hm_pos.le]
  have hr_proj_half : ‖r - K_M.starProjection w‖ ≤ (1 / 2) * ‖w‖ := by
    calc ‖r - K_M.starProjection w‖ ≤ (4 / m) * ‖w‖ * ‖pTilde - pVec‖ := hr_proj_diff
      _ ≤ (4 / m) * ‖w‖ * (m / 8) := mul_le_mul_of_nonneg_left hdist (by positivity)
      _ = (1 / 2) * ‖w‖ := by field_simp [hm_pos.ne']; ring
  have hKw_le : ‖K_M.starProjection w‖ ≤ ‖w‖ := Submodule.norm_starProjection_apply_le K_M w
  have hr_le : ‖r‖ ≤ (3 / 2) * ‖w‖ := by
    calc ‖r‖ = ‖K_M.starProjection w + (r - K_M.starProjection w)‖ := by abel_nf
      _ ≤ ‖K_M.starProjection w‖ + ‖r - K_M.starProjection w‖ := norm_add_le _ _
      _ ≤ ‖w‖ + (1 / 2) * ‖w‖ := add_le_add hKw_le hr_proj_half
      _ = (3 / 2) * ‖w‖ := by ring
  have hsq_diff1 : |‖r‖ ^ 2 - ‖K_M.starProjection w‖ ^ 2| ≤
      (10 / m) * ‖w‖ ^ 2 * ‖pTilde - pVec‖ := by
    have hfac : ‖r‖ ^ 2 - ‖K_M.starProjection w‖ ^ 2 =
        (‖r‖ - ‖K_M.starProjection w‖) * (‖r‖ + ‖K_M.starProjection w‖) := by ring
    rw [hfac, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    have h1 : |‖r‖ - ‖K_M.starProjection w‖| ≤ ‖r - K_M.starProjection w‖ :=
      abs_norm_sub_norm_le _ _
    have h2 : ‖r‖ + ‖K_M.starProjection w‖ ≤ (5 / 2) * ‖w‖ := by linarith
    calc |‖r‖ - ‖K_M.starProjection w‖| * (‖r‖ + ‖K_M.starProjection w‖)
        ≤ ((4 / m) * ‖w‖ * ‖pTilde - pVec‖) * ((5 / 2) * ‖w‖) :=
          mul_le_mul (h1.trans hr_proj_diff) h2 (add_nonneg (norm_nonneg _) (norm_nonneg _))
            (by positivity)
      _ = (10 / m) * ‖w‖ ^ 2 * ‖pTilde - pVec‖ := by ring
  have hr_sq_le : ‖r‖ ^ 2 ≤ (9 / 4) * ‖w‖ ^ 2 := by
    calc ‖r‖ ^ 2 ≤ ((3 / 2) * ‖w‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hr_le 2
      _ = (9 / 4) * ‖w‖ ^ 2 := by ring
  have hsq_diff2 : |X2 - ‖r‖ ^ 2| ≤ (9 / (2 * m)) * ‖w‖ ^ 2 * ‖pTilde - pVec‖ := by
    have hX2_eq : X2 = ∑ i : ι, (r i) ^ 2 * ((p.weights i : ℝ) / pTilde i) := by
      dsimp only [X2]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hr_apply i, div_pow, mul_pow, Real.sq_sqrt hn_pos.le,
        Real.sq_sqrt (p.weights i).coe_nonneg]
      have hpi : (p.weights i : ℝ) ≠ 0 := (NNReal.coe_pos.2 (hp i)).ne'
      have hqi : pTilde i ≠ 0 := (hpTilde_prob.1 i).ne'
      field_simp [hpi, hqi]
    rw [hX2_eq, EuclideanSpace.real_norm_sq_eq, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm (i : ι) :
        |(r i) ^ 2 * ((p.weights i : ℝ) / pTilde i) - (r i) ^ 2| ≤
          (r i) ^ 2 * ((2 / m) * ‖pTilde - pVec‖) := by
      have hfac : (r i) ^ 2 * ((p.weights i : ℝ) / pTilde i) - (r i) ^ 2 =
          (r i) ^ 2 * ((p.weights i : ℝ) / pTilde i - 1) := by ring
      rw [hfac, abs_mul, abs_of_nonneg (sq_nonneg _)]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have hqi_lb : m / 2 ≤ pTilde i := by
        have hc := abs_le.1 (hcoord_diff i)
        linarith [hm_le i]
      have hqi_pos : 0 < pTilde i := hpTilde_prob.1 i
      have heq : (p.weights i : ℝ) / pTilde i - 1 = ((p.weights i : ℝ) - pTilde i) / pTilde i := by
        field_simp [hqi_pos.ne']
      rw [heq, abs_div, abs_of_pos hqi_pos, abs_sub_comm]
      have hnorm_i : |pTilde i - (p.weights i : ℝ)| ≤ ‖pTilde - pVec‖ :=
        PiLp.norm_apply_le (pTilde - pVec) i
      calc |pTilde i - (p.weights i : ℝ)| / pTilde i
          ≤ ‖pTilde - pVec‖ / (m / 2) :=
            div_le_div₀ (norm_nonneg _) hnorm_i (half_pos hm_pos) hqi_lb
        _ = (2 / m) * ‖pTilde - pVec‖ := by ring
    calc ∑ i : ι, |(r i) ^ 2 * ((p.weights i : ℝ) / pTilde i) - (r i) ^ 2|
        ≤ ∑ i : ι, (r i) ^ 2 * ((2 / m) * ‖pTilde - pVec‖) := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = ‖r‖ ^ 2 * ((2 / m) * ‖pTilde - pVec‖) := by
          rw [← Finset.sum_mul, EuclideanSpace.real_norm_sq_eq]
      _ ≤ (9 / 4 * ‖w‖ ^ 2) * ((2 / m) * ‖pTilde - pVec‖) :=
          mul_le_mul_of_nonneg_right hr_sq_le (by positivity)
      _ = (9 / (2 * m)) * ‖w‖ ^ 2 * ‖pTilde - pVec‖ := by ring
  have hproj_norm : ‖K_M.orthogonalProjectionOnto w‖ ^ 2 = ‖K_M.starProjection w‖ ^ 2 := by
    rw [Submodule.starProjection_apply]
    rfl
  rw [hproj_norm]
  calc |X2 - ‖K_M.starProjection w‖ ^ 2|
      = |(X2 - ‖r‖ ^ 2) + (‖r‖ ^ 2 - ‖K_M.starProjection w‖ ^ 2)| := by ring_nf
    _ ≤ |X2 - ‖r‖ ^ 2| + |‖r‖ ^ 2 - ‖K_M.starProjection w‖ ^ 2| := abs_add_le _ _
    _ ≤ (9 / (2 * m)) * ‖w‖ ^ 2 * ‖pTilde - pVec‖ +
          (10 / m) * ‖w‖ ^ 2 * ‖pTilde - pVec‖ := add_le_add hsq_diff2 hsq_diff1
    _ = (29 / (2 * m)) * ‖w‖ ^ 2 * ‖pTilde - pVec‖ := by ring

/-- **Composite Log-Linear Submodel Pearson `χ²_ν` Convergence** (Wasserman, Theorem 19.14):
for i.i.d. one-hot draws `Yᵢ ~ Multinomial(1, p)` with true positive law `p` in log-linear
subspace `V_M` (`allOnesVec ι ∈ V_M`) and any measurable consistent sequence of submodel MLEs
`pTilde` satisfying `IsLogLinearProb V_M` and Birch orthogonality with probability tending to `1`,
the composite Pearson statistic `n ∑_i (p̂_n(i) - p̃_n(i))² / p̃_n(i)` converges in distribution
to `χ²_ν` with `ν = |ι| - dim V_M`. -/
theorem pearson_submodel_tendstoInDistribution
    {ι Ω Ω'' : Type*} [Fintype ι]
    [MeasurableSpace Ω] [MeasurableSpace Ω'']
    {μ : Measure Ω} {μ'' : Measure Ω''}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'']
    (p : StdSimplex NNReal ι) (hp : ∀ i, 0 < p.weights i)
    {V_M : Submodule ℝ (EuclideanSpace ℝ ι)} (hone : allOnesVec ι ∈ V_M)
    (hp_model : IsLogLinearProb V_M ((EuclideanSpace.equiv ι ℝ).symm fun i ↦ (p.weights i : ℝ)))
    {Y : ℕ → Ω → EuclideanSpace ℝ ι} {pTilde : ℕ → Ω → EuclideanSpace ℝ ι} {W' : Ω'' → ℝ}
    (hindep : iIndepFun Y μ)
    (hY : ∀ i, HasLaw (Y i)
      ((TauCeti.Probability.multinomialMeasure 1 p).map
        TauCeti.Probability.multinomialToEuclidean) μ)
    (hpTilde_meas : ∀ n, AEMeasurable (pTilde n) μ)
    (hpTilde_cons : TendstoInMeasure μ
      (fun n ω ↦ ‖pTilde n ω - (EuclideanSpace.equiv ι ℝ).symm fun i ↦ (p.weights i : ℝ)‖)
      atTop 0)
    (hpTilde_inModel : Tendsto (fun n ↦ μ {ω | ¬ IsLogLinearProb V_M (pTilde n ω)}) atTop (𝓝 0))
    (hpTilde_birch : Tendsto
      (fun (n : ℕ) ↦ μ {ω | ¬ ∀ v ∈ V_M,
        ∑ i, (((n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, Y k ω) i - pTilde n ω i) * v i = 0})
      atTop (𝓝 0))
    (hW' : HasLaw W'
      (TauCeti.Probability.chiSquaredMeasure
        ((Fintype.card ι - Module.finrank ℝ V_M : ℕ) : ℝ)) μ'') :
    let pHat : ℕ → Ω → EuclideanSpace ℝ ι :=
      fun n ω ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, Y k ω
    let X2 : ℕ → Ω → ℝ :=
      fun n ω ↦ (n : ℝ) * ∑ i : ι, (pHat n ω i - pTilde n ω i) ^ 2 / pTilde n ω i
    TendstoInDistribution X2 atTop W' (fun _ ↦ μ) μ'' := by
  classical
  intro pHat X2
  let pVec : EuclideanSpace ℝ ι := (EuclideanSpace.equiv ι ℝ).symm fun i ↦ (p.weights i : ℝ)
  let K_M : Submodule ℝ (EuclideanSpace ℝ ι) := (V_M.map (sqrtProbLin p))ᗮ
  have hK : K_M ≤ (Submodule.span ℝ {sqrtProbVec p})ᗮ :=
    orth_whitenedModelSpace_le_orth_sqrtProbVec p hone
  have hrank : ((Module.finrank ℝ K_M : ℕ) : ℝ) =
      ((Fintype.card ι - Module.finrank ℝ V_M : ℕ) : ℝ) := by
    rw [finrank_orth_whitenedModelSpace p hp V_M]
  have hW'_K : HasLaw W' (TauCeti.Probability.chiSquaredMeasure (Module.finrank ℝ K_M)) μ'' := by
    rwa [hrank]
  have hpHat_aemeas : ∀ n, AEMeasurable (pHat n) μ := fun n ↦
    ((Finset.range n).aemeasurable_fun_sum fun k _ ↦ (hY k).aemeasurable).const_smul (n : ℝ)⁻¹
  have hX2_meas : ∀ n, AEMeasurable (X2 n) μ := by
    intro n
    let f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ := fun z ↦
      (n : ℝ) * ∑ i : ι, (z.fst i - z.snd i) ^ 2 / z.snd i
    have hf_meas : Measurable f := by
      refine Measurable.const_mul (Finset.measurable_sum Finset.univ fun i _ ↦ ?_) _
      have hf1 : Measurable fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ z.fst i :=
        (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).measurable.comp measurable_fst
      have hf2 : Measurable fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ z.snd i :=
        (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).measurable.comp measurable_snd
      exact ((hf1.sub hf2).pow_const 2).div hf2
    have heq : X2 n = f ∘ (fun ω ↦ (pHat n ω, pTilde n ω)) := rfl
    rw [heq]
    exact hf_meas.comp_aemeasurable ((hpHat_aemeas n).prodMk (hpTilde_meas n))
  let w : ℕ → Ω → EuclideanSpace ℝ ι := fun n ω ↦
    (whiteningMatrix p).toEuclideanLin (√(n : ℝ) • (pHat n ω - pVec))
  have hclt := multinomial_mle_asymptotically_normal_general p hindep hY
    ⟨aemeasurable_id, Measure.map_id⟩
  have hw_dist := Ch05.continuous_mapping_dist hclt
    (LinearMap.continuous_of_finiteDimensional (whiteningMatrix p).toEuclideanLin)
  have hw_BigO : IsBigOP μ w atTop (fun _ ↦ 1) := IsBigOP.of_tendstoInDistribution hw_dist
  have hw_norm_BigO : IsBigOP μ (fun n ω ↦ ‖w n ω‖) atTop (fun _ ↦ 1) := by
    intro ε hε
    obtain ⟨M, hM, hFM⟩ := hw_BigO ε hε
    refine ⟨M, hM, ?_⟩
    filter_upwards [hFM] with n hn
    simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hn
  have hne : (Finset.univ : Finset ι).Nonempty := Finset.univ_nonempty_iff.2 p.nonempty
  let m : ℝ := Finset.univ.inf' hne fun i ↦ (p.weights i : ℝ)
  have hm_pos : 0 < m := (Finset.lt_inf'_iff _).2 fun i _ ↦ NNReal.coe_pos.2 (hp i)
  have hm_le (i : ι) : m ≤ (p.weights i : ℝ) := Finset.inf'_le _ (Finset.mem_univ i)
  let C₂ : ℝ := 29 / (2 * m)
  have hC₂_pos : 0 < C₂ := by positivity
  have hd_o1 : IsLittleOP μ (fun n ω ↦ ‖pTilde n ω - pVec‖) atTop (fun _ ↦ 1) :=
    isLittleOP_one_iff_tendstoInMeasure.mpr hpTilde_cons
  have hrem_o1 : IsLittleOP μ
      (fun n ω ↦ C₂ * (‖w n ω‖ * ‖w n ω‖ * ‖pTilde n ω - pVec‖)) atTop (fun _ ↦ 1) := by
    have hsq : IsBigOP μ (fun n ω ↦ ‖w n ω‖ * ‖w n ω‖) atTop (fun _ ↦ 1) := by
      simpa only [one_mul] using hw_norm_BigO.mul_isBigOP hw_norm_BigO
    have hcub : IsLittleOP μ
        (fun n ω ↦ ‖w n ω‖ * ‖w n ω‖ * ‖pTilde n ω - pVec‖) atTop (fun _ ↦ 1) := by
      simpa only [one_mul] using hsq.mul_isLittleOP hd_o1
    intro δ hδ
    have h1 := hcub (δ / C₂) (div_pos hδ hC₂_pos)
    refine h1.congr' (Eventually.of_forall fun n ↦ ?_)
    congr 1; ext ω
    change δ / C₂ * |(1 : ℝ)| < |‖w n ω‖ * ‖w n ω‖ * ‖pTilde n ω - pVec‖| ↔
      δ * |(1 : ℝ)| < |C₂ * (‖w n ω‖ * ‖w n ω‖ * ‖pTilde n ω - pVec‖)|
    rw [abs_one, mul_one, mul_one, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
      div_lt_iff₀' hC₂_pos]
  have happrox : TendstoInMeasure μ
      (fun n ω ↦ X2 n ω - ‖K_M.orthogonalProjectionOnto (w n ω)‖ ^ 2) atTop 0 := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    rw [ENNReal.tendsto_nhds_zero]
    intro γ hγ
    by_cases hγ_top : γ = ⊤
    · exact Eventually.of_forall fun _ ↦ hγ_top ▸ le_top
    have hγ_pos : 0 < γ.toReal := ENNReal.toReal_pos hγ.ne' hγ_top
    have hF1 := hpTilde_inModel.eventually
      (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity : 0 < γ.toReal / 4)))
    have hF2 := hpTilde_birch.eventually
      (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity : 0 < γ.toReal / 4)))
    have hF3 := (hd_o1 (m / 8) (by positivity)).eventually
      (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity : 0 < γ.toReal / 4)))
    have hF4 := (hrem_o1 (ε / 2) (half_pos hε)).eventually
      (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity : 0 < γ.toReal / 4)))
    filter_upwards [eventually_ge_atTop 1, hF1, hF2, hF3, hF4] with n hn h1 h2 h3 h4
    have hsub :
        {ω | ε ≤ ‖X2 n ω - ‖K_M.orthogonalProjectionOnto (w n ω)‖ ^ 2 - (0 : Ω → ℝ) ω‖} ⊆
          {ω | ¬ IsLogLinearProb V_M (pTilde n ω)} ∪
            {ω | ¬ ∀ v ∈ V_M, ∑ i, (pHat n ω i - pTilde n ω i) * v i = 0} ∪
            {ω | (m / 8) * |(1 : ℝ)| < ‖(fun (k : ℕ) ω ↦ ‖pTilde k ω - pVec‖) n ω‖} ∪
            {ω | (ε / 2) * |(1 : ℝ)| <
              ‖C₂ * (‖w n ω‖ * ‖w n ω‖ * ‖pTilde n ω - pVec‖)‖} := by
      intro ω hω
      simp only [Set.mem_union, Set.mem_ofPred_eq, Pi.zero_apply, sub_zero, Real.norm_eq_abs,
        abs_one, mul_one, abs_of_nonneg (norm_nonneg _)] at hω ⊢
      by_contra hnot
      push Not at hnot
      obtain ⟨⟨⟨h_inM, h_birch⟩, h_d⟩, h_rem⟩ := hnot
      have hbd := composite_wilks_quad_bound p hp V_M hp_model hn h_inM h_birch hm_pos hm_le h_d
      have hrem_nn : 0 ≤ C₂ * (‖w n ω‖ * ‖w n ω‖ * ‖pTilde n ω - pVec‖) := by positivity
      rw [abs_of_nonneg hrem_nn] at h_rem
      have hbd' : |X2 n ω - ‖K_M.orthogonalProjectionOnto (w n ω)‖ ^ 2| ≤
          C₂ * (‖w n ω‖ * ‖w n ω‖ * ‖pTilde n ω - pVec‖) := by
        refine hbd.trans_eq ?_
        dsimp only [C₂]
        ring
      linarith
    calc μ {ω | ε ≤ ‖X2 n ω - ‖K_M.orthogonalProjectionOnto (w n ω)‖ ^ 2 - (0 : Ω → ℝ) ω‖}
        ≤ μ ({ω | ¬ IsLogLinearProb V_M (pTilde n ω)} ∪
            {ω | ¬ ∀ v ∈ V_M, ∑ i, (pHat n ω i - pTilde n ω i) * v i = 0} ∪
            {ω | (m / 8) * |(1 : ℝ)| < ‖(fun (k : ℕ) ω ↦ ‖pTilde k ω - pVec‖) n ω‖} ∪
            {ω | (ε / 2) * |(1 : ℝ)| <
              ‖C₂ * (‖w n ω‖ * ‖w n ω‖ * ‖pTilde n ω - pVec‖)‖}) := measure_mono hsub
      _ ≤ μ {ω | ¬ IsLogLinearProb V_M (pTilde n ω)} +
            μ {ω | ¬ ∀ v ∈ V_M, ∑ i, (pHat n ω i - pTilde n ω i) * v i = 0} +
            μ {ω | (m / 8) * |(1 : ℝ)| < ‖(fun (k : ℕ) ω ↦ ‖pTilde k ω - pVec‖) n ω‖} +
            μ {ω | (ε / 2) * |(1 : ℝ)| <
              ‖C₂ * (‖w n ω‖ * ‖w n ω‖ * ‖pTilde n ω - pVec‖)‖} := by
          refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
          refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
          exact measure_union_le _ _
      _ ≤ ENNReal.ofReal (γ.toReal / 4) + ENNReal.ofReal (γ.toReal / 4) +
            ENNReal.ofReal (γ.toReal / 4) + ENNReal.ofReal (γ.toReal / 4) :=
          add_le_add (add_le_add (add_le_add h1.le h2.le) h3.le) h4.le
      _ = γ := by
          have hq : (0 : ℝ) ≤ γ.toReal / 4 := by positivity
          rw [← ENNReal.ofReal_add hq hq, ← ENNReal.ofReal_add (by positivity) hq,
            ← ENNReal.ofReal_add (by positivity) hq]
          have hsum4 : γ.toReal / 4 + γ.toReal / 4 + γ.toReal / 4 + γ.toReal / 4 = γ.toReal := by
            ring
          rw [hsum4, ENNReal.ofReal_toReal hγ_top]
  exact wilks_deviance_of_quad_approx p hp hindep hY K_M hK hW'_K hX2_meas happrox

/-- **Composite Log-Linear Submodel Deviance `G²_ν` Convergence** (Wasserman, Theorem 19.14):
under the hypotheses of `pearson_submodel_tendstoInDistribution`, the composite deviance
`G²_n = 2 n ∑_{p̂_n(i) > 0} p̂_n(i) log (p̂_n(i) / p̃_n(i))` converges in distribution to `χ²_ν`
with `ν = |ι| - dim V_M`. -/
theorem deviance_submodel_tendstoInDistribution
    {ι Ω Ω'' : Type*} [Fintype ι]
    [MeasurableSpace Ω] [MeasurableSpace Ω'']
    {μ : Measure Ω} {μ'' : Measure Ω''}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'']
    (p : StdSimplex NNReal ι) (hp : ∀ i, 0 < p.weights i)
    {V_M : Submodule ℝ (EuclideanSpace ℝ ι)} (hone : allOnesVec ι ∈ V_M)
    (hp_model : IsLogLinearProb V_M ((EuclideanSpace.equiv ι ℝ).symm fun i ↦ (p.weights i : ℝ)))
    {Y : ℕ → Ω → EuclideanSpace ℝ ι} {pTilde : ℕ → Ω → EuclideanSpace ℝ ι} {W' : Ω'' → ℝ}
    (hindep : iIndepFun Y μ)
    (hY : ∀ i, HasLaw (Y i)
      ((TauCeti.Probability.multinomialMeasure 1 p).map
        TauCeti.Probability.multinomialToEuclidean) μ)
    (hpTilde_meas : ∀ n, AEMeasurable (pTilde n) μ)
    (hpTilde_cons : TendstoInMeasure μ
      (fun n ω ↦ ‖pTilde n ω - (EuclideanSpace.equiv ι ℝ).symm fun i ↦ (p.weights i : ℝ)‖)
      atTop 0)
    (hpTilde_inModel : Tendsto (fun n ↦ μ {ω | ¬ IsLogLinearProb V_M (pTilde n ω)}) atTop (𝓝 0))
    (hpTilde_birch : Tendsto
      (fun (n : ℕ) ↦ μ {ω | ¬ ∀ v ∈ V_M,
        ∑ i, (((n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, Y k ω) i - pTilde n ω i) * v i = 0})
      atTop (𝓝 0))
    (hW' : HasLaw W'
      (TauCeti.Probability.chiSquaredMeasure
        ((Fintype.card ι - Module.finrank ℝ V_M : ℕ) : ℝ)) μ'') :
    let pHat : ℕ → Ω → EuclideanSpace ℝ ι :=
      fun n ω ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, Y k ω
    let G2 : ℕ → Ω → ℝ := fun n ω ↦
      2 * (n : ℝ) * ∑ i ∈ Finset.univ.filter (fun i ↦ 0 < pHat n ω i),
        pHat n ω i * Real.log (pHat n ω i / pTilde n ω i)
    TendstoInDistribution G2 atTop W' (fun _ ↦ μ) μ'' := by
  classical
  intro pHat G2
  let pVec : EuclideanSpace ℝ ι := (EuclideanSpace.equiv ι ℝ).symm fun i ↦ (p.weights i : ℝ)
  let X2 : ℕ → Ω → ℝ := fun n ω ↦
    (n : ℝ) * ∑ i : ι, (pHat n ω i - pTilde n ω i) ^ 2 / pTilde n ω i
  have hX2_dist := pearson_submodel_tendstoInDistribution p hp hone hp_model hindep hY
    hpTilde_meas hpTilde_cons hpTilde_inModel hpTilde_birch hW'
  have hpHat_aemeas : ∀ n, AEMeasurable (pHat n) μ := fun n ↦
    ((Finset.range n).aemeasurable_fun_sum fun k _ ↦ (hY k).aemeasurable).const_smul (n : ℝ)⁻¹
  have hG2_meas : ∀ n, AEMeasurable (G2 n) μ := by
    intro n
    let f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ := fun z ↦
      2 * (n : ℝ) * ∑ i : ι,
        if 0 < z.fst i then z.fst i * Real.log (z.fst i / z.snd i) else 0
    have hf_meas : Measurable f := by
      refine Measurable.const_mul (Finset.measurable_sum Finset.univ fun i _ ↦ ?_) _
      have hf1 : Measurable fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ z.fst i :=
        (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).measurable.comp measurable_fst
      have hf2 : Measurable fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ z.snd i :=
        (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).measurable.comp measurable_snd
      refine Measurable.ite (measurableSet_lt measurable_const hf1) ?_ measurable_const
      exact hf1.mul (Real.measurable_log.comp (hf1.div hf2))
    have heq : G2 n = f ∘ (fun ω ↦ (pHat n ω, pTilde n ω)) := by
      ext ω
      simp only [G2, f, Function.comp_apply, Finset.sum_filter]
    rw [heq]
    exact hf_meas.comp_aemeasurable ((hpHat_aemeas n).prodMk (hpTilde_meas n))
  have hclt := multinomial_mle_asymptotically_normal_general p hindep hY
    ⟨aemeasurable_id, Measure.map_id⟩
  have hBigO_vec : IsBigOP μ (fun (n : ℕ) ω ↦ √(n : ℝ) • (pHat n ω - pVec)) atTop (fun _ ↦ 1) :=
    IsBigOP.of_tendstoInDistribution hclt
  have ha_inv : Tendsto (fun n : ℕ ↦ (√(n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hpHat_o1 : IsLittleOP μ (fun n ω ↦ pHat n ω - pVec) atTop (fun _ ↦ 1) := by
    have hsmul := hBigO_vec.smul_tendsto_zero ha_inv
    intro δ hδ
    refine (hsmul δ hδ).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    congr 1; ext ω
    have hsn : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.2 (Nat.cast_pos.2 hn)).ne'
    simp [inv_smul_smul₀ hsn]
  have hpHat_norm_o1 : IsLittleOP μ (fun n ω ↦ ‖pHat n ω - pVec‖) atTop (fun _ ↦ 1) := by
    intro δ hδ
    simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hpHat_o1 δ hδ
  have hpTilde_norm_o1 : IsLittleOP μ (fun n ω ↦ ‖pTilde n ω - pVec‖) atTop (fun _ ↦ 1) :=
    isLittleOP_one_iff_tendstoInMeasure.mpr hpTilde_cons
  have hdiff_norm_o1 : IsLittleOP μ (fun n ω ↦ ‖pHat n ω - pTilde n ω‖) atTop (fun _ ↦ 1) := by
    intro δ hδ
    have hsum := hpHat_norm_o1.add hpTilde_norm_o1 δ hδ
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ ↦ bot_le) (fun n ↦ measure_mono fun ω hω ↦ ?_)
    simp only [Set.mem_ofPred_eq, abs_one, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _)] at hω ⊢
    have htri : ‖pHat n ω - pTilde n ω‖ ≤ ‖pHat n ω - pVec‖ + ‖pTilde n ω - pVec‖ := by
      have heq : pHat n ω - pTilde n ω = (pHat n ω - pVec) - (pTilde n ω - pVec) := by abel
      rw [heq]
      exact norm_sub_le _ _
    have hnn : 0 ≤ ‖pHat n ω - pVec‖ + ‖pTilde n ω - pVec‖ := by positivity
    rw [abs_of_nonneg hnn]
    exact hω.trans_le htri
  have hX2_BigO : IsBigOP μ X2 atTop (fun _ ↦ 1) := IsBigOP.of_tendstoInDistribution hX2_dist
  have hne : (Finset.univ : Finset ι).Nonempty := Finset.univ_nonempty_iff.2 p.nonempty
  let m : ℝ := Finset.univ.inf' hne fun i ↦ (p.weights i : ℝ)
  have hm_pos : 0 < m := (Finset.lt_inf'_iff _).2 fun i _ ↦ NNReal.coe_pos.2 (hp i)
  have hm_le (i : ι) : m ≤ (p.weights i : ℝ) := Finset.inf'_le _ (Finset.mem_univ i)
  let C : ℝ := 8 / m
  have hC_pos : 0 < C := by positivity
  have hrem_o1 : IsLittleOP μ (fun n ω ↦ C * (X2 n ω * ‖pHat n ω - pTilde n ω‖))
      atTop (fun _ ↦ 1) := by
    have hprod : IsLittleOP μ (fun n ω ↦ X2 n ω * ‖pHat n ω - pTilde n ω‖)
        atTop (fun _ ↦ 1) := by
      simpa only [one_mul] using hX2_BigO.mul_isLittleOP hdiff_norm_o1
    intro δ hδ
    have h1 := hprod (δ / C) (div_pos hδ hC_pos)
    refine h1.congr' (Eventually.of_forall fun n ↦ ?_)
    congr 1; ext ω
    change δ / C * |(1 : ℝ)| < |X2 n ω * ‖pHat n ω - pTilde n ω‖| ↔
      δ * |(1 : ℝ)| < |C * (X2 n ω * ‖pHat n ω - pTilde n ω‖)|
    rw [abs_one, mul_one, mul_one, abs_mul C _, abs_of_pos hC_pos, div_lt_iff₀' hC_pos]
  have hae := ae_multinomial_simplex_coords p hY
  have happrox : TendstoInMeasure μ (fun n ω ↦ G2 n ω - X2 n ω) atTop 0 := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    rw [ENNReal.tendsto_nhds_zero]
    intro γ hγ
    by_cases hγ_top : γ = ⊤
    · exact Eventually.of_forall fun _ ↦ hγ_top ▸ le_top
    have hγ_pos : 0 < γ.toReal := ENNReal.toReal_pos hγ.ne' hγ_top
    have hF1 := hpTilde_inModel.eventually
      (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity : 0 < γ.toReal / 4)))
    have hF2 := (hpTilde_norm_o1 (m / 8) (by positivity)).eventually
      (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity : 0 < γ.toReal / 4)))
    have hF3 := (hpHat_norm_o1 (m / 8) (by positivity)).eventually
      (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity : 0 < γ.toReal / 4)))
    have hF4 := (hrem_o1 (ε / 2) (half_pos hε)).eventually
      (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity : 0 < γ.toReal / 4)))
    filter_upwards [eventually_ge_atTop 1, hF1, hF2, hF3, hF4] with n hn h1 h2 h3 h4
    let B : Set Ω := {ω | ¬ ∀ i : ℕ, (∀ j : ι, 0 ≤ Y i ω j) ∧ ∑ j : ι, Y i ω j = 1}
    have hB_null : μ B = 0 := ae_iff.1 hae
    have hsub : {ω | ε ≤ ‖G2 n ω - X2 n ω - (0 : Ω → ℝ) ω‖} ⊆
        B ∪ {ω | ¬ IsLogLinearProb V_M (pTilde n ω)} ∪
          {ω | (m / 8) * |(1 : ℝ)| < ‖(fun (k : ℕ) ω ↦ ‖pTilde k ω - pVec‖) n ω‖} ∪
          {ω | (m / 8) * |(1 : ℝ)| < ‖(fun (k : ℕ) ω ↦ ‖pHat k ω - pVec‖) n ω‖} ∪
          {ω | (ε / 2) * |(1 : ℝ)| < ‖C * (X2 n ω * ‖pHat n ω - pTilde n ω‖)‖} := by
      intro ω hω
      simp only [Set.mem_union, Set.mem_ofPred_eq, Pi.zero_apply, sub_zero, Real.norm_eq_abs,
        abs_one, mul_one, abs_of_nonneg (norm_nonneg _), B] at hω ⊢
      by_contra hnot
      push Not at hnot
      obtain ⟨⟨⟨⟨hω_ae, h_inM⟩, h_dT⟩, h_dH⟩, h_rem⟩ := hnot
      have hpTilde_lb (i : ι) : m / 2 ≤ pTilde n ω i := by
        have h1' : |pTilde n ω i - pVec i| ≤ ‖pTilde n ω - pVec‖ :=
          PiLp.norm_apply_le (pTilde n ω - pVec) i
        have hpVec_i : pVec i = (p.weights i : ℝ) := rfl
        rw [hpVec_i] at h1'
        linarith [(abs_le.1 (h1'.trans h_dT)).1, hm_le i]
      have hpHat_pos (i : ι) : 0 < pHat n ω i := by
        have h1' : |pHat n ω i - pVec i| ≤ ‖pHat n ω - pVec‖ :=
          PiLp.norm_apply_le (pHat n ω - pVec) i
        have hpVec_i : pVec i = (p.weights i : ℝ) := rfl
        rw [hpVec_i] at h1'
        linarith [(abs_le.1 (h1'.trans h_dH)).1, hm_le i]
      have hfilt : Finset.univ.filter (fun i ↦ 0 < pHat n ω i) = Finset.univ := by
        ext i
        simp [hpHat_pos i]
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
      have hsum_pHat : ∑ j : ι, pHat n ω j = 1 := by
        simp only [pHat, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply]
        rw [← Finset.mul_sum, Finset.sum_comm]
        have hinner : ∑ k ∈ Finset.range n, ∑ j : ι, Y k ω j = (n : ℝ) := by
          have : ∑ k ∈ Finset.range n, ∑ j : ι, Y k ω j =
              ∑ k ∈ Finset.range n, (1 : ℝ) := Finset.sum_congr rfl fun k _ ↦ (hω_ae k).2
          rw [this, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        rw [hinner, inv_mul_cancel₀ hn_pos.ne']
      have hsum_diff_zero : ∑ i : ι, (2 * (n : ℝ) * (pHat n ω i - pTilde n ω i)) = 0 := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, hsum_pHat, h_inM.2.1, sub_self, mul_zero]
      have hdiff_eq : G2 n ω - X2 n ω = ∑ i : ι,
          (n : ℝ) * pTilde n ω i *
            (2 * (1 + (pHat n ω i - pTilde n ω i) / pTilde n ω i) *
              Real.log (1 + (pHat n ω i - pTilde n ω i) / pTilde n ω i) -
              2 * ((pHat n ω i - pTilde n ω i) / pTilde n ω i) -
              ((pHat n ω i - pTilde n ω i) / pTilde n ω i) ^ 2) := by
        simp only [G2, X2, hfilt]
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
          ← sub_zero (∑ i : ι, _), ← hsum_diff_zero, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hqi : pTilde n ω i ≠ 0 := (h_inM.1 i).ne'
        have h1d : 1 + (pHat n ω i - pTilde n ω i) / pTilde n ω i = pHat n ω i / pTilde n ω i := by
          field_simp [hqi]
          ring
        rw [h1d]
        field_simp [hqi]
        ring
      have hdiff_vec_le : ‖pHat n ω - pTilde n ω‖ ≤ m / 4 := by
        have heq : pHat n ω - pTilde n ω = (pHat n ω - pVec) - (pTilde n ω - pVec) := by abel
        rw [heq]
        exact (norm_sub_le _ _).trans (by linarith)
      have hterm_le (i : ι) :
          |(n : ℝ) * pTilde n ω i *
            (2 * (1 + (pHat n ω i - pTilde n ω i) / pTilde n ω i) *
              Real.log (1 + (pHat n ω i - pTilde n ω i) / pTilde n ω i) -
              2 * ((pHat n ω i - pTilde n ω i) / pTilde n ω i) -
              ((pHat n ω i - pTilde n ω i) / pTilde n ω i) ^ 2)| ≤
            C * (((n : ℝ) * (pHat n ω i - pTilde n ω i) ^ 2 / pTilde n ω i) *
              ‖pHat n ω - pTilde n ω‖) := by
        have hqi_pos : 0 < pTilde n ω i := h_inM.1 i
        have hnum_le : |pHat n ω i - pTilde n ω i| ≤ ‖pHat n ω - pTilde n ω‖ :=
          PiLp.norm_apply_le (pHat n ω - pTilde n ω) i
        have hδ_le : |(pHat n ω i - pTilde n ω i) / pTilde n ω i| ≤ 1 / 2 := by
          rw [abs_div, abs_of_pos hqi_pos]
          calc |pHat n ω i - pTilde n ω i| / pTilde n ω i
              ≤ (m / 4) / (m / 2) :=
                div_le_div₀ (by positivity) (hnum_le.trans hdiff_vec_le) (half_pos hm_pos)
                  (hpTilde_lb i)
            _ = 1 / 2 := by field_simp [hm_pos.ne']; norm_num
        have hcub := abs_two_mul_one_add_log_sub_le _ hδ_le
        rw [abs_mul, abs_mul, abs_of_nonneg hn_pos.le, abs_of_pos hqi_pos]
        have h1 : (n : ℝ) * pTilde n ω i *
            |2 * (1 + (pHat n ω i - pTilde n ω i) / pTilde n ω i) *
              Real.log (1 + (pHat n ω i - pTilde n ω i) / pTilde n ω i) -
              2 * ((pHat n ω i - pTilde n ω i) / pTilde n ω i) -
              ((pHat n ω i - pTilde n ω i) / pTilde n ω i) ^ 2| ≤
            (n : ℝ) * pTilde n ω i *
              (4 * |(pHat n ω i - pTilde n ω i) / pTilde n ω i| ^ 3) :=
          mul_le_mul_of_nonneg_left hcub (mul_nonneg hn_pos.le hqi_pos.le)
        have h2 : (n : ℝ) * pTilde n ω i *
              (4 * |(pHat n ω i - pTilde n ω i) / pTilde n ω i| ^ 3) =
            (4 / pTilde n ω i) * ((n : ℝ) * (pHat n ω i - pTilde n ω i) ^ 2 / pTilde n ω i) *
              |pHat n ω i - pTilde n ω i| := by
          rw [abs_div, abs_of_pos hqi_pos, div_pow,
            show |pHat n ω i - pTilde n ω i| ^ 3 =
              (pHat n ω i - pTilde n ω i) ^ 2 * |pHat n ω i - pTilde n ω i| by
              rw [pow_succ, sq_abs]]
          field_simp [hqi_pos.ne']
        have hm_div : 4 / pTilde n ω i ≤ C := by
          calc 4 / pTilde n ω i ≤ 4 / (m / 2) :=
                div_le_div_of_nonneg_left (by norm_num) (half_pos hm_pos) (hpTilde_lb i)
            _ = C := by dsimp only [C]; ring
        have hterm_nn :
            0 ≤ (n : ℝ) * (pHat n ω i - pTilde n ω i) ^ 2 / pTilde n ω i := by
          positivity
        calc (n : ℝ) * pTilde n ω i *
              |2 * (1 + (pHat n ω i - pTilde n ω i) / pTilde n ω i) *
                Real.log (1 + (pHat n ω i - pTilde n ω i) / pTilde n ω i) -
                2 * ((pHat n ω i - pTilde n ω i) / pTilde n ω i) -
                ((pHat n ω i - pTilde n ω i) / pTilde n ω i) ^ 2|
            ≤ (4 / pTilde n ω i) * ((n : ℝ) * (pHat n ω i - pTilde n ω i) ^ 2 / pTilde n ω i) *
                |pHat n ω i - pTilde n ω i| := h2 ▸ h1
          _ ≤ C * ((n : ℝ) * (pHat n ω i - pTilde n ω i) ^ 2 / pTilde n ω i) *
                ‖pHat n ω - pTilde n ω‖ :=
              mul_le_mul (mul_le_mul_of_nonneg_right hm_div hterm_nn) hnum_le (abs_nonneg _)
                (by positivity)
          _ = C * (((n : ℝ) * (pHat n ω i - pTilde n ω i) ^ 2 / pTilde n ω i) *
                ‖pHat n ω - pTilde n ω‖) := by ring
      have htotal : |G2 n ω - X2 n ω| ≤ C * (X2 n ω * ‖pHat n ω - pTilde n ω‖) := by
        rw [hdiff_eq]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ i : ι, |(n : ℝ) * pTilde n ω i *
                (2 * (1 + (pHat n ω i - pTilde n ω i) / pTilde n ω i) *
                  Real.log (1 + (pHat n ω i - pTilde n ω i) / pTilde n ω i) -
                  2 * ((pHat n ω i - pTilde n ω i) / pTilde n ω i) -
                  ((pHat n ω i - pTilde n ω i) / pTilde n ω i) ^ 2)|
            ≤ ∑ i : ι, C * (((n : ℝ) * (pHat n ω i - pTilde n ω i) ^ 2 / pTilde n ω i) *
                ‖pHat n ω - pTilde n ω‖) := Finset.sum_le_sum fun i _ ↦ hterm_le i
          _ = C * (X2 n ω * ‖pHat n ω - pTilde n ω‖) := by
              rw [← Finset.mul_sum, ← Finset.sum_mul]
              congr 1
              congr 1
              dsimp only [X2]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              ring
      have hX2_nn : 0 ≤ X2 n ω := by
        refine mul_nonneg hn_pos.le (Finset.sum_nonneg fun i _ ↦ ?_)
        exact div_nonneg (sq_nonneg _) (h_inM.1 i).le
      have hrem_nn : 0 ≤ C * (X2 n ω * ‖pHat n ω - pTilde n ω‖) := by positivity
      rw [abs_of_nonneg hrem_nn] at h_rem
      linarith
    calc μ {ω | ε ≤ ‖G2 n ω - X2 n ω - (0 : Ω → ℝ) ω‖}
        ≤ μ (B ∪ {ω | ¬ IsLogLinearProb V_M (pTilde n ω)} ∪
            {ω | (m / 8) * |(1 : ℝ)| < ‖(fun (k : ℕ) ω ↦ ‖pTilde k ω - pVec‖) n ω‖} ∪
            {ω | (m / 8) * |(1 : ℝ)| < ‖(fun (k : ℕ) ω ↦ ‖pHat k ω - pVec‖) n ω‖} ∪
            {ω | (ε / 2) * |(1 : ℝ)| <
              ‖C * (X2 n ω * ‖pHat n ω - pTilde n ω‖)‖}) := measure_mono hsub
      _ ≤ μ B + μ {ω | ¬ IsLogLinearProb V_M (pTilde n ω)} +
            μ {ω | (m / 8) * |(1 : ℝ)| < ‖(fun (k : ℕ) ω ↦ ‖pTilde k ω - pVec‖) n ω‖} +
            μ {ω | (m / 8) * |(1 : ℝ)| < ‖(fun (k : ℕ) ω ↦ ‖pHat k ω - pVec‖) n ω‖} +
            μ {ω | (ε / 2) * |(1 : ℝ)| <
              ‖C * (X2 n ω * ‖pHat n ω - pTilde n ω‖)‖} := by
          refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
          refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
          refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
          exact measure_union_le _ _
      _ ≤ 0 + ENNReal.ofReal (γ.toReal / 4) + ENNReal.ofReal (γ.toReal / 4) +
            ENNReal.ofReal (γ.toReal / 4) + ENNReal.ofReal (γ.toReal / 4) :=
          add_le_add (add_le_add (add_le_add (add_le_add hB_null.le h1.le) h2.le) h3.le) h4.le
      _ = γ := by
          have hq : (0 : ℝ) ≤ γ.toReal / 4 := by positivity
          rw [zero_add, ← ENNReal.ofReal_add hq hq, ← ENNReal.ofReal_add (by positivity) hq,
            ← ENNReal.ofReal_add (by positivity) hq]
          have hsum4 : γ.toReal / 4 + γ.toReal / 4 + γ.toReal / 4 + γ.toReal / 4 = γ.toReal := by
            ring
          rw [hsum4, ENNReal.ofReal_toReal hγ_top]
  exact tendstoInDistribution_of_tendstoInMeasure_sub _ _ hX2_dist happrox hG2_meas

end CompositeSubmodelWilks

section HierarchicalSpecialization

/-- Real-valued alternating-sign Möbius interaction operator `ψ_A(f, x)` for any table
`f : (∀ v, X v) → ℝ` relative to baseline configuration `x₀` (Wasserman, Theorem 19.1). -/
noncomputable def mobiusCoeff {V : Type*} [DecidableEq V] {X : V → Type*}
    (x₀ : ∀ v, X v) (A : Finset V) (f : (∀ v, X v) → ℝ) (x : ∀ v, X v) : ℝ :=
  ∑ B ∈ A.powerset, (-1 : ℝ) ^ (A \ B).card * f (override x₀ B x)

theorem mobiusCoeff_add {V : Type*} [DecidableEq V] {X : V → Type*}
    (x₀ : ∀ v, X v) (A : Finset V) (f g : (∀ v, X v) → ℝ) (x : ∀ v, X v) :
    mobiusCoeff x₀ A (fun y ↦ f y + g y) x =
      mobiusCoeff x₀ A f x + mobiusCoeff x₀ A g x := by
  simp only [mobiusCoeff, mul_add, Finset.sum_add_distrib]

theorem mobiusCoeff_smul {V : Type*} [DecidableEq V] {X : V → Type*}
    (x₀ : ∀ v, X v) (A : Finset V) (c : ℝ) (f : (∀ v, X v) → ℝ) (x : ∀ v, X v) :
    mobiusCoeff x₀ A (fun y ↦ c * f y) x = c * mobiusCoeff x₀ A f x := by
  simp only [mobiusCoeff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun B _ ↦ ?_
  ring

theorem mobiusCoeff_const_one {V : Type*} [DecidableEq V] {X : V → Type*}
    (x₀ : ∀ v, X v) (A : Finset V) (x : ∀ v, X v) :
    mobiusCoeff x₀ A (fun _ ↦ 1) x = if A = ∅ then 1 else 0 := by
  simp only [mobiusCoeff, mul_one]
  have hbij : ∑ B ∈ A.powerset, (-1 : ℝ) ^ (A \ B).card =
      ∑ D ∈ A.powerset, (-1 : ℝ) ^ D.card := by
    refine Finset.sum_bij (fun B _ ↦ A \ B) ?_ ?_ ?_ ?_
    · intro B _
      exact Finset.mem_powerset.2 Finset.sdiff_subset
    · intro B₁ hB₁ B₂ hB₂ heq
      rw [← Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.1 hB₁),
        ← Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.1 hB₂), heq]
    · intro D hD
      have hDA : D ⊆ A := Finset.mem_powerset.1 hD
      exact ⟨A \ D, Finset.mem_powerset.2 Finset.sdiff_subset,
        Finset.sdiff_sdiff_eq_self hDA⟩
    · intro _ _
      rfl
  rw [hbij, sum_powerset_neg_one_pow]

theorem dependsOn_mobiusCoeff {V : Type*} [DecidableEq V] {X : V → Type*}
    (x₀ : ∀ v, X v) (A : Finset V) (f : (∀ v, X v) → ℝ) :
    DependsOn (mobiusCoeff x₀ A f) (A : Set V) := by
  intro x x' h
  refine Finset.sum_congr rfl fun B hB ↦ ?_
  have hBA : B ⊆ A := Finset.mem_powerset.1 hB
  have hov : override x₀ B x = override x₀ B x' := by
    ext v
    by_cases hv : v ∈ B
    · simp [override, hv, h v (hBA hv)]
    · simp [override, hv]
  rw [hov]

theorem mobiusCoeff_eq_zero_of_mem_eq {V : Type*} [DecidableEq V] {X : V → Type*}
    (x₀ : ∀ v, X v) {A : Finset V} (f : (∀ v, X v) → ℝ) {x : ∀ v, X v}
    (h : ∃ i ∈ A, x i = x₀ i) : mobiusCoeff x₀ A f x = 0 := by
  obtain ⟨i, hiA, hxi⟩ := h
  let g : Finset V → Finset V := fun B ↦ if i ∈ B then B.erase i else insert i B
  refine Finset.sum_involution (fun B _ ↦ g B) ?_ ?_ ?_ ?_
  · intro B _
    have hcard : (-1 : ℝ) ^ (A \ g B).card = - ((-1 : ℝ) ^ (A \ B).card) := by
      dsimp only [g]
      split_ifs with hiB
      · have heq : A \ B.erase i = insert i (A \ B) := by
          ext w
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
          constructor
          · intro hw
            by_cases hwi : w = i
            · exact Or.inl hwi
            · exact Or.inr ⟨hw.1, fun hwB ↦ hw.2 ⟨hwi, hwB⟩⟩
          · intro hw
            rcases hw with rfl | ⟨hwA, hwB⟩
            · exact ⟨hiA, fun h' ↦ h'.1 rfl⟩
            · exact ⟨hwA, fun h' ↦ hwB h'.2⟩
        have hinot : i ∉ A \ B := fun h' ↦ (Finset.mem_sdiff.1 h').2 hiB
        rw [heq, Finset.card_insert_of_notMem hinot, pow_succ, mul_neg_one]
      · have heq : A \ B = insert i (A \ insert i B) := by
          ext w
          simp only [Finset.mem_sdiff, Finset.mem_insert]
          constructor
          · intro hw
            by_cases hwi : w = i
            · exact Or.inl hwi
            · exact Or.inr ⟨hw.1, fun hmem ↦ by
                rcases hmem with rfl | hmemB
                · exact hwi rfl
                · exact hw.2 hmemB⟩
          · intro hw
            rcases hw with rfl | ⟨hwA, hwB⟩
            · exact ⟨hiA, hiB⟩
            · exact ⟨hwA, fun hmem ↦ hwB (Or.inr hmem)⟩
        have hinot : i ∉ A \ insert i B :=
          fun h' ↦ (Finset.mem_sdiff.1 h').2 (Finset.mem_insert_self i B)
        rw [heq, Finset.card_insert_of_notMem hinot, pow_succ, mul_neg_one, neg_neg]
    have hov : override x₀ (g B) x = override x₀ B x := by
      ext w
      by_cases hwi : w = i
      · subst hwi
        dsimp only [g]
        split_ifs <;> simp [override, hxi]
      · dsimp only [g]
        split_ifs
        · simp [override, Finset.mem_erase, hwi]
        · simp [override, Finset.mem_insert, hwi]
    rw [hcard, hov]
    ring
  · intro B _ _
    dsimp only [g]
    split_ifs with hiB
    · intro heq
      exact Finset.notMem_erase i B (heq.symm ▸ hiB)
    · intro heq
      exact hiB (heq ▸ Finset.mem_insert_self i B)
  · intro B hB
    have hBA : B ⊆ A := Finset.mem_powerset.1 hB
    rw [Finset.mem_powerset]
    dsimp only [g]
    split_ifs
    · exact (Finset.erase_subset i B).trans hBA
    · exact Finset.insert_subset_iff.2 ⟨hiA, hBA⟩
  · intro B _
    by_cases hiB : i ∈ B
    · simp only [g, hiB, ↓reduceIte, Finset.notMem_erase]
      exact Finset.insert_erase hiB
    · simp only [g, hiB, ↓reduceIte, Finset.mem_insert_self]
      exact Finset.erase_insert hiB

theorem mobiusCoeff_expansion {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
    (x₀ : ∀ v, X v) (f : (∀ v, X v) → ℝ) (x : ∀ v, X v) :
    f x = ∑ A : Finset V, mobiusCoeff x₀ A f x := by
  symm
  simp only [mobiusCoeff]
  have h1 : ∀ A : Finset V,
      ∑ B ∈ A.powerset, (-1 : ℝ) ^ (A \ B).card * f (override x₀ B x) =
        ∑ B : Finset V,
          if B ⊆ A then (-1 : ℝ) ^ (A \ B).card * f (override x₀ B x) else 0 := by
    intro A
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext B
    simp [Finset.mem_powerset]
  have hsum :
      ∑ A : Finset V, ∑ B ∈ A.powerset,
          (-1 : ℝ) ^ (A \ B).card * f (override x₀ B x) =
        ∑ A : Finset V, ∑ B : Finset V,
          if B ⊆ A then (-1 : ℝ) ^ (A \ B).card * f (override x₀ B x) else 0 :=
    Finset.sum_congr rfl fun A _ ↦ h1 A
  rw [hsum, Finset.sum_comm]
  have hinner (B : Finset V) :
      ∑ A : Finset V,
          (if B ⊆ A then (-1 : ℝ) ^ (A \ B).card * f (override x₀ B x) else 0) =
        (if B = Finset.univ then 1 else 0) * f (override x₀ B x) := by
    rw [← Finset.sum_filter, ← Finset.sum_mul]
    congr 1
    have hbij : ∑ A ∈ Finset.univ.filter (fun A : Finset V ↦ B ⊆ A),
          (-1 : ℝ) ^ (A \ B).card =
        ∑ D ∈ (Finset.univ \ B).powerset, (-1 : ℝ) ^ D.card := by
      refine Finset.sum_bij (fun A _ ↦ A \ B) ?_ ?_ ?_ ?_
      · intro A _
        rw [Finset.mem_powerset]
        exact Finset.sdiff_subset_sdiff (Finset.subset_univ A) Finset.Subset.rfl
      · intro A₁ hA₁ A₂ hA₂ heq
        have hBA₁ : B ⊆ A₁ := (Finset.mem_filter.1 hA₁).2
        have hBA₂ : B ⊆ A₂ := (Finset.mem_filter.1 hA₂).2
        rw [← Finset.union_sdiff_of_subset hBA₁, ← Finset.union_sdiff_of_subset hBA₂, heq]
      · intro D hD
        have hDB : D ⊆ Finset.univ \ B := Finset.mem_powerset.1 hD
        refine ⟨B ∪ D, Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.subset_union_left⟩, ?_⟩
        ext v
        simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨hvB | hvD, hv⟩
          · exact absurd hvB hv
          · exact hvD
        · intro hvD
          exact ⟨Or.inr hvD, (Finset.mem_sdiff.1 (hDB hvD)).2⟩
      · intro _ _
        rfl
    rw [hbij, sum_powerset_neg_one_pow]
    have heq : (Finset.univ \ B = ∅) ↔ B = Finset.univ := by
      rw [Finset.sdiff_eq_empty_iff_subset]
      exact ⟨Finset.Subset.antisymm (Finset.subset_univ B), fun h ↦ h ▸ Finset.Subset.rfl⟩
    simp [heq]
  simp_rw [hinner]
  have hov : override x₀ Finset.univ x = x := funext fun v ↦ by simp [override]
  simp [hov]

theorem mobiusCoeff_unique {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
    {x₀ : ∀ v, X v} {f : (∀ v, X v) → ℝ} {φ : Finset V → (∀ v, X v) → ℝ}
    (hdep : ∀ A : Finset V, DependsOn (φ A) (A : Set V))
    (hbase : ∀ A : Finset V, ∀ x, (∃ i ∈ A, x i = x₀ i) → φ A x = 0)
    (hexp : ∀ x, f x = ∑ A : Finset V, φ A x) :
    ∀ A x, φ A x = mobiusCoeff x₀ A f x := by
  intro C x
  have hB (B : Finset V) : f (override x₀ B x) = ∑ A ∈ B.powerset, φ A x := by
    rw [hexp (override x₀ B x)]
    have hsplit : ∑ A : Finset V, φ A (override x₀ B x) =
        ∑ A ∈ B.powerset, φ A (override x₀ B x) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun A _ hA ↦ ?_
      rw [Finset.mem_powerset] at hA
      obtain ⟨i, hiA, hiB⟩ := Finset.not_subset.1 hA
      refine hbase A (override x₀ B x) ⟨i, hiA, ?_⟩
      simp [override, hiB]
    rw [hsplit]
    refine Finset.sum_congr rfl fun A hA ↦ hdep A fun v hvA ↦ ?_
    simp [override, Finset.mem_powerset.1 hA hvA]
  symm
  simp only [mobiusCoeff]
  simp_rw [hB, Finset.mul_sum]
  have h1 : ∀ B ∈ C.powerset,
      ∑ A ∈ B.powerset, (-1 : ℝ) ^ (C \ B).card * φ A x =
        ∑ A ∈ C.powerset, if A ⊆ B then (-1 : ℝ) ^ (C \ B).card * φ A x else 0 := by
    intro B hB
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext A
    simp only [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun hAB ↦ ⟨hAB.trans (Finset.mem_powerset.1 hB), hAB⟩, And.right⟩
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have hinner : ∀ A ∈ C.powerset,
      ∑ B ∈ C.powerset, (if A ⊆ B then (-1 : ℝ) ^ (C \ B).card * φ A x else 0) =
        if A = C then φ A x else 0 := by
    intro A hA
    have hAC : A ⊆ C := Finset.mem_powerset.1 hA
    rw [← Finset.sum_filter, ← Finset.sum_mul]
    have hbij : ∑ B ∈ C.powerset.filter (fun B ↦ A ⊆ B), (-1 : ℝ) ^ (C \ B).card =
        ∑ D ∈ (C \ A).powerset, (-1 : ℝ) ^ D.card := by
      refine Finset.sum_bij (fun B _ ↦ C \ B) ?_ ?_ ?_ ?_
      · intro B hB
        rw [Finset.mem_filter, Finset.mem_powerset] at hB
        rw [Finset.mem_powerset]
        exact Finset.sdiff_subset_sdiff Finset.Subset.rfl hB.2
      · intro B₁ hB₁ B₂ hB₂ heq
        rw [Finset.mem_filter, Finset.mem_powerset] at hB₁ hB₂
        rw [← Finset.sdiff_sdiff_eq_self hB₁.1, ← Finset.sdiff_sdiff_eq_self hB₂.1, heq]
      · intro D hD
        have hDCA : D ⊆ C \ A := Finset.mem_powerset.1 hD
        refine ⟨C \ D, Finset.mem_filter.2
          ⟨Finset.mem_powerset.2 Finset.sdiff_subset, fun v hvA ↦ ?_⟩, ?_⟩
        · exact Finset.mem_sdiff.2
            ⟨hAC hvA, fun hvD ↦ (Finset.mem_sdiff.1 (hDCA hvD)).2 hvA⟩
        · exact Finset.sdiff_sdiff_eq_self (hDCA.trans Finset.sdiff_subset)
      · intro _ _
        rfl
    rw [hbij, sum_powerset_neg_one_pow]
    have heq : (C \ A = ∅) ↔ A = C := by
      rw [Finset.sdiff_eq_empty_iff_subset]
      exact ⟨fun h ↦ Finset.Subset.antisymm hAC h, fun h ↦ h ▸ Finset.Subset.rfl⟩
    by_cases hCA : C \ A = ∅
    · rw [heq.1 hCA]
      simp
    · have hAC' : A ≠ C := fun h ↦ hCA (heq.2 h)
      simp [hCA, hAC']
  rw [Finset.sum_congr rfl hinner]
  simp

/-- The linear subspace `V_M ⊆ EuclideanSpace ℝ (∀ v, X v)` of log-linear tables whose
Möbius interaction coefficients vanish outside `M : Finset (Finset V)` relative to baseline
`x₀` (Wasserman, §19.2–19.3). -/
noncomputable def logLinearSubspace {V : Type*} [Fintype V] [DecidableEq V]
    {X : V → Type*} [∀ v, Fintype (X v)]
    (x₀ : ∀ v, X v) (M : Finset (Finset V)) :
    Submodule ℝ (EuclideanSpace ℝ (∀ v, X v)) where
  carrier := {f | ∀ A ∉ M, ∀ x, mobiusCoeff x₀ A f x = 0}
  add_mem' {f g} hf hg A hA x := by
    change mobiusCoeff x₀ A (fun y ↦ f y + g y) x = 0
    rw [mobiusCoeff_add, hf A hA x, hg A hA x, add_zero]
  zero_mem' A _ x := by
    simp [mobiusCoeff]
  smul_mem' c {f} hf A hA x := by
    change mobiusCoeff x₀ A (fun y ↦ c * f y) x = 0
    rw [mobiusCoeff_smul, hf A hA x, mul_zero]

theorem allOnesVec_mem_logLinearSubspace {V : Type*} [Fintype V] [DecidableEq V]
    {X : V → Type*} [∀ v, Fintype (X v)]
    (x₀ : ∀ v, X v) {M : Finset (Finset V)} (h0 : ∅ ∈ M) :
    allOnesVec (∀ v, X v) ∈ logLinearSubspace x₀ M := by
  intro A hA x
  have hAne : A ≠ ∅ := fun h ↦ hA (h ▸ h0)
  change mobiusCoeff x₀ A (fun _ ↦ 1) x = 0
  rw [mobiusCoeff_const_one, ite_eq_right_iff.2 fun h ↦ absurd h hAne]

theorem isHierarchicalModel_empty_mem {V : Type*} {M : Finset (Finset V)}
    (hM_ne : M.Nonempty) (hM : IsHierarchicalModel M) : ∅ ∈ M := by
  obtain ⟨t, ht⟩ := hM_ne
  exact hM t ht ∅ (Finset.empty_subset t)

theorem inLogLinearModel_iff_isLogLinearProb_insert_empty {V : Type*} [Fintype V] [DecidableEq V]
    {X : V → Type*} [∀ v, Fintype (X v)]
    (x₀ : ∀ v, X v) (M : Finset (Finset V)) (p : (∀ v, X v) → ℝ≥0) :
    InLogLinearModel x₀ M p ↔
      IsLogLinearProb (logLinearSubspace x₀ (insert ∅ M))
        ((EuclideanSpace.equiv (∀ v, X v) ℝ).symm fun x ↦ (p x : ℝ)) := by
  constructor
  · rintro ⟨hp_pos, hp_sum, hp_m⟩
    refine ⟨fun x ↦ NNReal.coe_pos.2 (hp_pos x), ?_, ?_⟩
    · change ∑ x : ∀ v, X v, (p x : ℝ) = 1
      exact_mod_cast hp_sum
    · intro A hA x
      rw [mem_insert, not_or] at hA
      exact hp_m A hA.2 hA.1 x
  · rintro ⟨hp_pos, hp_sum, hp_m⟩
    refine ⟨fun x ↦ NNReal.coe_pos.1 (hp_pos x), ?_, ?_⟩
    · apply NNReal.coe_injective
      change ∑ x : ∀ v, X v, (p x : ℝ) = 1 at hp_sum
      simpa [NNReal.coe_sum] using hp_sum
    · intro A hA hAne x
      exact hp_m A (by simp [hA, hAne]) x

theorem inLogLinearModel_iff_isLogLinearProb {V : Type*} [Fintype V] [DecidableEq V]
    {X : V → Type*} [∀ v, Fintype (X v)]
    (x₀ : ∀ v, X v) {M : Finset (Finset V)} (h0 : ∅ ∈ M) (p : (∀ v, X v) → ℝ≥0) :
    InLogLinearModel x₀ M p ↔
      IsLogLinearProb (logLinearSubspace x₀ M)
        ((EuclideanSpace.equiv (∀ v, X v) ℝ).symm fun x ↦ (p x : ℝ)) := by
  simpa [Finset.insert_eq_of_mem h0] using
    inLogLinearModel_iff_isLogLinearProb_insert_empty x₀ M p

private abbrev NonBaseTuple {V : Type*} {X : V → Type*}
    (x₀ : ∀ v, X v) (A : Finset V) : Type _ :=
  ∀ v : A, {a : X v.val // a ≠ x₀ v.val}

private def extendNonBase {V : Type*} [DecidableEq V] {X : V → Type*}
    (x₀ : ∀ v, X v) (A : Finset V) (y : NonBaseTuple x₀ A) : ∀ v, X v :=
  fun v ↦ if hv : v ∈ A then (y ⟨v, hv⟩).val else x₀ v

private lemma card_ne_sub_one {α : Type*} [Fintype α] [DecidableEq α] (a₀ : α) :
    Fintype.card {a : α // a ≠ a₀} = Fintype.card α - 1 := by
  let e : Option {a : α // a ≠ a₀} ≃ α :=
    { toFun := fun x ↦ Option.elim x a₀ Subtype.val
      invFun := fun a ↦ if h : a = a₀ then none else some ⟨a, h⟩
      left_inv := fun x ↦ by
        cases x with
        | none => simp
        | some y =>
          simp [y.property]
      right_inv := fun a ↦ by
        by_cases h : a = a₀
        · subst h
          simp
        · simp [h] }
  have hcard := Fintype.card_congr e
  rw [Fintype.card_option] at hcard
  omega

/-- **Dimension Formula for Log-Linear Subspaces** (Wasserman, §19.2–19.3):
for any interaction class `M : Finset (Finset V)` and baseline `x₀ : ∀ v, X v`, the dimension
of `logLinearSubspace x₀ M` equals `∑ S ∈ M, ∏ v ∈ S, (Fintype.card (X v) - 1)`. -/
theorem finrank_logLinearSubspace {V : Type*} [Fintype V] [DecidableEq V]
    {X : V → Type*} [∀ v, Fintype (X v)]
    (x₀ : ∀ v, X v) (M : Finset (Finset V)) :
    Module.finrank ℝ (logLinearSubspace x₀ M) =
      ∑ S ∈ M, ∏ v ∈ S, (Fintype.card (X v) - 1) := by
  classical
  let T := (A : M) → NonBaseTuple x₀ A.val → ℝ
  let toCoords : logLinearSubspace x₀ M →ₗ[ℝ] T :=
    { toFun := fun f A y ↦ mobiusCoeff x₀ A.val f.val (extendNonBase x₀ A.val y)
      map_add' := fun f g ↦ by
        ext A y
        change mobiusCoeff x₀ A.val (fun z ↦ f.val z + g.val z) (extendNonBase x₀ A.val y) =
          mobiusCoeff x₀ A.val f.val (extendNonBase x₀ A.val y) +
            mobiusCoeff x₀ A.val g.val (extendNonBase x₀ A.val y)
        exact mobiusCoeff_add x₀ A.val f.val g.val _
      map_smul' := fun c f ↦ by
        ext A y
        change mobiusCoeff x₀ A.val (fun z ↦ c * f.val z) (extendNonBase x₀ A.val y) =
          c * mobiusCoeff x₀ A.val f.val (extendNonBase x₀ A.val y)
        exact mobiusCoeff_smul x₀ A.val c f.val _ }
  let buildFn : T → (∀ v, X v) → ℝ := fun ψ x ↦
    ∑ A : M, if h : ∀ v : A.val, x v.val ≠ x₀ v.val then
      ψ A (fun v ↦ ⟨x v.val, h v⟩) else 0
  let φ : T → Finset V → (∀ v, X v) → ℝ := fun ψ B x ↦
    if hBM : B ∈ M then
      if h : ∀ v : B, x v.val ≠ x₀ v.val then ψ ⟨B, hBM⟩ (fun v ↦ ⟨x v.val, h v⟩) else 0
    else 0
  have hφ_coeff (ψ : T) (B : Finset V) (x : ∀ v, X v) :
      φ ψ B x = mobiusCoeff x₀ B (buildFn ψ) x := by
    refine mobiusCoeff_unique (fun A y y' hyy' ↦ ?_) (fun A y hy ↦ ?_) (fun y ↦ ?_) B x
    · dsimp only [φ]
      by_cases hAM : A ∈ M
      · simp only [hAM, ↓reduceDIte]
        by_cases h1 : ∀ v : A, y v.val ≠ x₀ v.val
        · have h2 : ∀ v : A, y' v.val ≠ x₀ v.val := fun v ↦ by
            rw [← hyy' v.val (Finset.mem_coe.2 v.property)]
            exact h1 v
          split_ifs
          congr 1
          funext v
          apply Subtype.ext
          exact hyy' v.val (Finset.mem_coe.2 v.property)
        · have h2 : ¬ ∀ v : A, y' v.val ≠ x₀ v.val := fun h2' ↦ h1 fun v ↦ by
            rw [hyy' v.val (Finset.mem_coe.2 v.property)]
            exact h2' v
          split_ifs
          rfl
      · simp [hAM]
    · obtain ⟨i, hiA, hyi⟩ := hy
      dsimp only [φ]
      split_ifs with hAM h
      · exact False.elim (h ⟨i, hiA⟩ hyi)
      · rfl
      · rfl
    · symm
      have hsum_filt : ∑ A : Finset V, φ ψ A y = ∑ A ∈ M, φ ψ A y :=
        (Finset.sum_subset (Finset.subset_univ M) fun A _ hAM ↦ by simp [φ, hAM]).symm
      rw [hsum_filt, ← Finset.sum_coe_sort M (fun A ↦ φ ψ A y)]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      simp [φ, A.property]
  let ofCoords : T → logLinearSubspace x₀ M := fun ψ ↦
    ⟨(EuclideanSpace.equiv (∀ v, X v) ℝ).symm (buildFn ψ), fun A hA x ↦ by
      change mobiusCoeff x₀ A (buildFn ψ) x = 0
      rw [← hφ_coeff ψ A x]
      simp [φ, hA]⟩
  let equiv : logLinearSubspace x₀ M ≃ₗ[ℝ] T :=
    { toLinearMap := toCoords
      invFun := ofCoords
      left_inv := fun f ↦ by
        apply Subtype.ext
        ext x
        change ∑ A : M, (if h : ∀ v : A.val, x v.val ≠ x₀ v.val then
          mobiusCoeff x₀ A.val f.val (extendNonBase x₀ A.val (fun v ↦ ⟨x v.val, h v⟩))
          else 0) = f.val x
        rw [Finset.sum_coe_sort M fun A ↦
          if h : ∀ v : A, x v.val ≠ x₀ v.val then
            mobiusCoeff x₀ A f.val (extendNonBase x₀ A (fun v ↦ ⟨x v.val, h v⟩))
          else 0]
        have hterm (A : Finset V) :
            (if h : ∀ v : A, x v.val ≠ x₀ v.val then
              mobiusCoeff x₀ A f.val (extendNonBase x₀ A (fun v ↦ ⟨x v.val, h v⟩))
            else 0) = mobiusCoeff x₀ A f.val x := by
          by_cases h : ∀ v : A, x v.val ≠ x₀ v.val
          · split_ifs
            refine dependsOn_mobiusCoeff x₀ A f.val fun v hv ↦ ?_
            simp [extendNonBase, Finset.mem_coe.1 hv]
          · split_ifs
            push Not at h
            obtain ⟨v, hv⟩ := h
            exact (mobiusCoeff_eq_zero_of_mem_eq x₀ f.val ⟨v.val, v.property, hv⟩).symm
        simp_rw [hterm]
        have hsum_all : ∑ A ∈ M, mobiusCoeff x₀ A f.val x =
            ∑ A : Finset V, mobiusCoeff x₀ A f.val x := by
          refine Finset.sum_subset (Finset.subset_univ _) fun A _ hA ↦ ?_
          exact f.property A hA x
        rw [hsum_all, ← mobiusCoeff_expansion x₀ f.val x]
      right_inv := fun ψ ↦ by
        ext A y
        change mobiusCoeff x₀ A.val (buildFn ψ) (extendNonBase x₀ A.val y) = ψ A y
        rw [← hφ_coeff ψ A.val (extendNonBase x₀ A.val y)]
        have hy : ∀ v : A.val, extendNonBase x₀ A.val y v.val ≠ x₀ v.val := by
          intro v
          simp only [extendNonBase, v.property, ↓reduceDIte]
          exact (y v).property
        have hAM : A.val ∈ M := A.property
        dsimp only [φ]
        split_ifs
        congr 1
        funext v
        apply Subtype.ext
        simp [extendNonBase, v.property] }
  rw [equiv.finrank_eq]
  have hfin_pi : Module.finrank ℝ T = ∑ A : M, Module.finrank ℝ (NonBaseTuple x₀ A.val → ℝ) :=
    Module.finrank_pi_fintype ℝ
  have hfin_fun (A : Finset V) :
      Module.finrank ℝ (NonBaseTuple x₀ A → ℝ) = Fintype.card (NonBaseTuple x₀ A) := by
    rw [Module.finrank_pi_fintype ℝ, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Module.finrank_self, mul_one]
  rw [hfin_pi]
  simp_rw [hfin_fun]
  rw [Finset.sum_coe_sort M fun A ↦ Fintype.card (NonBaseTuple x₀ A)]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  dsimp only [NonBaseTuple]
  rw [Fintype.card_pi]
  simp_rw [card_ne_sub_one]
  exact Finset.prod_coe_sort A fun v ↦ Fintype.card (X v) - 1

/-- For binary variables (`∀ v, Fintype.card (X v) = 2`), the dimension of
`logLinearSubspace x₀ M` equals `M.card`. -/
theorem finrank_logLinearSubspace_binary {V : Type*} [Fintype V] [DecidableEq V]
    {X : V → Type*} [∀ v, Fintype (X v)] (hbin : ∀ v, Fintype.card (X v) = 2)
    (x₀ : ∀ v, X v) (M : Finset (Finset V)) :
    Module.finrank ℝ (logLinearSubspace x₀ M) = M.card := by
  rw [finrank_logLinearSubspace]
  have hterm (S : Finset V) : ∏ v ∈ S, (Fintype.card (X v) - 1) = 1 := by
    refine Finset.prod_eq_one fun v _ ↦ ?_
    rw [hbin v]
    norm_num
  simp [hterm]

/-- Empirical cell-count vector `N_n(x) = ∑_{k < n} Y_k(x)` extracted as natural numbers from
one-hot multinomial draws `Y : ℕ → Ω → EuclideanSpace ℝ ι`. -/
noncomputable def multinomialCounts {ι Ω : Type*} (Y : ℕ → Ω → EuclideanSpace ℝ ι)
    (n : ℕ) (ω : Ω) (i : ι) : ℕ :=
  Nat.floor (∑ k ∈ Finset.range n, Y k ω i)

private lemma aemeasurable_multinomialCounts {ι Ω : Type*} [Finite ι] [MeasurableSpace Ω]
    {μ : Measure Ω} {Y : ℕ → Ω → EuclideanSpace ℝ ι}
    (hY : ∀ i, AEMeasurable (Y i) μ) (n : ℕ) :
    AEMeasurable (multinomialCounts Y n) μ := by
  let _ := Fintype.ofFinite ι
  rw [aemeasurable_pi_iff]
  intro i
  have hsum : AEMeasurable (fun ω ↦ ∑ k ∈ Finset.range n, Y k ω i) μ :=
    (Finset.range n).aemeasurable_fun_sum fun k _ ↦
      (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).measurable.comp_aemeasurable (hY k)
  have hmono : Monotone (Nat.floor : ℝ → ℕ) := fun _ _ h ↦ Nat.floor_mono h
  exact hmono.measurable.comp_aemeasurable hsum

private lemma ae_multinomialCounts_spec {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (p : StdSimplex NNReal ι)
    {Y : ℕ → Ω → EuclideanSpace ℝ ι}
    (hY : ∀ i, HasLaw (Y i)
      ((TauCeti.Probability.multinomialMeasure 1 p).map
        TauCeti.Probability.multinomialToEuclidean) μ) :
    ∀ᵐ ω ∂μ, ∀ n : ℕ,
      (∀ i : ι, (multinomialCounts Y n ω i : ℝ) = ∑ k ∈ Finset.range n, Y k ω i) ∧
        ∑ i : ι, multinomialCounts Y n ω i = n := by
  classical
  let S_one : Set (ι → ℕ) := {c : ι → ℕ | ∑ j : ι, c j = 1}
  have hS_fin : S_one.Finite := by
    refine (Finset.piAntidiag Finset.univ 1).finite_toSet.subset fun c hc ↦ ?_
    simp only [Finset.mem_coe, Finset.mem_piAntidiag]
    exact ⟨hc, by simp⟩
  let T : Set (EuclideanSpace ℝ ι) := TauCeti.Probability.multinomialToEuclidean '' S_one
  have hT_meas : MeasurableSet T := (hS_fin.image _).measurableSet
  have h_one (k : ℕ) : ∀ᵐ ω ∂μ, Y k ω ∈ T := by
    have hmult : ∀ᵐ c ∂TauCeti.Probability.multinomialMeasure 1 p, c ∈ S_one := by
      rw [ae_iff]
      have hcompl : {c : ι → ℕ | c ∉ S_one} = S_oneᶜ := rfl
      let _ := TauCeti.Probability.isProbabilityMeasure_multinomialMeasure 1 p
      have hm : MeasurableSet S_one := hS_fin.measurableSet
      rw [hcompl, measure_compl hm (measure_ne_top _ _),
        TauCeti.Probability.multinomialMeasure_sum_eq]
      simp
    have hmap : ∀ᵐ z ∂((TauCeti.Probability.multinomialMeasure 1 p).map
        TauCeti.Probability.multinomialToEuclidean), z ∈ T :=
      (ae_map_iff TauCeti.Probability.measurable_multinomialToEuclidean.aemeasurable
        hT_meas).2 (hmult.mono fun c hc ↦ ⟨c, hc, rfl⟩)
    rw [← (hY k).map_eq] at hmap
    exact (ae_map_iff (hY k).aemeasurable hT_meas).1 hmap
  filter_upwards [ae_all_iff.2 h_one] with ω hω n
  have hc_exists : ∀ k : ℕ, ∃ c : ι → ℕ, (∑ j : ι, c j = 1) ∧
      TauCeti.Probability.multinomialToEuclidean c = Y k ω := fun k ↦ hω k
  choose c hc_sum hc_eq using hc_exists
  have hcoord (i : ι) : ∑ k ∈ Finset.range n, Y k ω i =
      ((∑ k ∈ Finset.range n, c k i : ℕ) : ℝ) := by
    push_cast
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← hc_eq k, TauCeti.Probability.multinomialToEuclidean_apply]
  refine ⟨fun i ↦ ?_, ?_⟩
  · simp only [multinomialCounts, hcoord i, Nat.floor_natCast]
  · have hnat (i : ι) : multinomialCounts Y n ω i = ∑ k ∈ Finset.range n, c k i := by
      simp only [multinomialCounts, hcoord i, Nat.floor_natCast]
    simp_rw [hnat]
    rw [Finset.sum_comm]
    simp_rw [hc_sum, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]

/-- **Wilks `χ²_ν` Convergence for General Hierarchical Log-Linear Model Deviance**
(Wasserman, Theorem 19.14):
for a hierarchical (or intercept-containing) log-linear model `M` (`∅ ∈ M`) on contingency
table cells `∀ v, X v`, i.i.d. one-hot multinomial draws `Yᵢ ~ Multinomial(1, p)` from a
strictly positive true distribution `p` in `M`, the exact table deviance
`deviance x₀ M (multinomialCounts Y n)` converges in distribution to `χ²_ν` where
`ν = |∀ v, X v| - ∑_{S ∈ M} ∏_{v ∈ S} (|X v| - 1)`. -/
theorem hierarchical_deviance_tendstoInDistribution
    {V : Type*} [Fintype V] [DecidableEq V]
    {X : V → Type*} [∀ v, Fintype (X v)]
    {Ω Ω'' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'']
    {μ : Measure Ω} {μ'' : Measure Ω''}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'']
    (x₀ : ∀ v, X v) {M : Finset (Finset V)} (h0 : ∅ ∈ M)
    (p : StdSimplex NNReal (∀ v, X v)) (hp : ∀ x, 0 < p.weights x)
    (hp_model : InLogLinearModel x₀ M p.weights)
    {Y : ℕ → Ω → EuclideanSpace ℝ (∀ v, X v)} {W' : Ω'' → ℝ}
    (hindep : iIndepFun Y μ)
    (hY : ∀ i, HasLaw (Y i)
      ((TauCeti.Probability.multinomialMeasure 1 p).map
        TauCeti.Probability.multinomialToEuclidean) μ)
    (hW' : HasLaw W'
      (TauCeti.Probability.chiSquaredMeasure
        ((Fintype.card (∀ v, X v) -
          ∑ S ∈ M, ∏ v ∈ S, (Fintype.card (X v) - 1) : ℕ) : ℝ))
      μ'') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ deviance x₀ M (multinomialCounts Y n ω))
      atTop W' (fun _ ↦ μ) μ'' := by
  classical
  let ι := ∀ v, X v
  let V_M : Submodule ℝ (EuclideanSpace ℝ ι) := logLinearSubspace x₀ M
  have hone : allOnesVec ι ∈ V_M := allOnesVec_mem_logLinearSubspace x₀ h0
  let pVec : EuclideanSpace ℝ ι := (EuclideanSpace.equiv ι ℝ).symm fun x ↦ (p.weights x : ℝ)
  have hp_prob : IsLogLinearProb V_M pVec :=
    (inLogLinearModel_iff_isLogLinearProb x₀ h0 p.weights).1 hp_model
  have hfin : Module.finrank ℝ V_M = ∑ S ∈ M, ∏ v ∈ S, (Fintype.card (X v) - 1) :=
    finrank_logLinearSubspace x₀ M
  have hW'_V : HasLaw W'
      (TauCeti.Probability.chiSquaredMeasure
        ((Fintype.card ι - Module.finrank ℝ V_M : ℕ) : ℝ)) μ'' := by
    rwa [hfin]
  let canonMLE : (ι → ℕ) → EuclideanSpace ℝ ι := fun counts ↦
    if h : (∀ x, 0 < counts x) ∧ 0 < ∑ x : ι, counts x then
      let pHat_c : EuclideanSpace ℝ ι :=
        (EuclideanSpace.equiv ι ℝ).symm fun x ↦ (counts x : ℝ) / ((∑ y : ι, counts y : ℕ) : ℝ)
      have hpHat_pos : ∀ x, 0 < pHat_c x := fun x ↦
        div_pos (Nat.cast_pos.2 (h.1 x)) (Nat.cast_pos.2 h.2)
      have hpHat_sum : ∑ x : ι, pHat_c x = 1 := by
        change ∑ x : ι, (counts x : ℝ) / ((∑ y : ι, counts y : ℕ) : ℝ) = 1
        rw [← Finset.sum_div]
        have hN_pos : (0 : ℝ) < (∑ y : ι, counts y : ℕ) := Nat.cast_pos.2 h.2
        have hnum : ∑ x : ι, (counts x : ℝ) = ((∑ y : ι, counts y : ℕ) : ℝ) := by
          norm_cast
        rw [hnum, div_self hN_pos.ne']
      Classical.choose (submodel_mle_exists_of_pos hone hpHat_pos hpHat_sum)
    else pVec
  have hcanon_spec (counts : ι → ℕ) (hpos : ∀ x, 0 < counts x) (hN : 0 < ∑ x : ι, counts x) :
      let pHat_c : EuclideanSpace ℝ ι :=
        (EuclideanSpace.equiv ι ℝ).symm fun x ↦ (counts x : ℝ) / ((∑ y : ι, counts y : ℕ) : ℝ)
      IsLogLinearProb V_M (canonMLE counts) ∧
        ∀ r : EuclideanSpace ℝ ι, IsLogLinearProb V_M r →
          ∑ x, pHat_c x * Real.log (r x) ≤ ∑ x, pHat_c x * Real.log (canonMLE counts x) := by
    intro pHat_c
    dsimp only [canonMLE]
    split_ifs with hcond
    · have hpHat_pos : ∀ x, 0 < pHat_c x := fun x ↦
        div_pos (Nat.cast_pos.2 (hpos x)) (Nat.cast_pos.2 hN)
      have hpHat_sum : ∑ x : ι, pHat_c x = 1 := by
        change ∑ x : ι, (counts x : ℝ) / ((∑ y : ι, counts y : ℕ) : ℝ) = 1
        rw [← Finset.sum_div]
        have hN_pos : (0 : ℝ) < (∑ y : ι, counts y : ℕ) := Nat.cast_pos.2 hN
        have hnum : ∑ x : ι, (counts x : ℝ) = ((∑ y : ι, counts y : ℕ) : ℝ) := by norm_cast
        rw [hnum, div_self hN_pos.ne']
      exact (Classical.choose_spec (submodel_mle_exists_of_pos hone hpHat_pos hpHat_sum)).1
    · exact absurd ⟨hpos, hN⟩ hcond
  let pHat : ℕ → Ω → EuclideanSpace ℝ ι := fun n ω ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, Y k ω
  let pTilde : ℕ → Ω → EuclideanSpace ℝ ι := fun n ω ↦ canonMLE (multinomialCounts Y n ω)
  have hpTilde_meas : ∀ n, AEMeasurable (pTilde n) μ := fun n ↦
    (Measurable.of_discrete (f := canonMLE)).comp_aemeasurable
      (aemeasurable_multinomialCounts (fun k ↦ (hY k).aemeasurable) n)
  have hclt := multinomial_mle_asymptotically_normal_general p hindep hY
    ⟨aemeasurable_id, Measure.map_id⟩
  have hBigO_vec : IsBigOP μ (fun (n : ℕ) ω ↦ √(n : ℝ) • (pHat n ω - pVec)) atTop (fun _ ↦ 1) :=
    IsBigOP.of_tendstoInDistribution hclt
  have ha_inv : Tendsto (fun n : ℕ ↦ (√(n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hpHat_o1 : IsLittleOP μ (fun n ω ↦ pHat n ω - pVec) atTop (fun _ ↦ 1) := by
    have hsmul := hBigO_vec.smul_tendsto_zero ha_inv
    intro δ hδ
    refine (hsmul δ hδ).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    congr 1; ext ω
    have hsn : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.2 (Nat.cast_pos.2 hn)).ne'
    simp [inv_smul_smul₀ hsn]
  have hpHat_norm_o1 : IsLittleOP μ (fun n ω ↦ ‖pHat n ω - pVec‖) atTop (fun _ ↦ 1) := by
    intro δ hδ
    simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hpHat_o1 δ hδ
  have hne : (Finset.univ : Finset ι).Nonempty := Finset.univ_nonempty_iff.2 p.nonempty
  let m : ℝ := Finset.univ.inf' hne fun x ↦ (p.weights x : ℝ)
  have hm_pos : 0 < m := (Finset.lt_inf'_iff _).2 fun x _ ↦ NNReal.coe_pos.2 (hp x)
  have hm_le (x : ι) : m ≤ (p.weights x : ℝ) := Finset.inf'_le _ (Finset.mem_univ x)
  have hae_counts := ae_multinomialCounts_spec p hY
  let B_ae : Set Ω := {ω | ¬ ∀ n : ℕ,
    (∀ i : ι, (multinomialCounts Y n ω i : ℝ) = ∑ k ∈ Finset.range n, Y k ω i) ∧
      ∑ i : ι, multinomialCounts Y n ω i = n}
  have hB_ae_null : μ B_ae = 0 := ae_iff.1 hae_counts
  have hgood_pHat_eq (n : ℕ) (hn : 1 ≤ n) (ω : Ω) (hω_ae : ω ∉ B_ae) :
      (EuclideanSpace.equiv ι ℝ).symm (fun x ↦ (multinomialCounts Y n ω x : ℝ) /
        ((∑ y : ι, multinomialCounts Y n ω y : ℕ) : ℝ)) = pHat n ω := by
    simp only [Set.mem_ofPred_eq, not_not, B_ae] at hω_ae
    have h1 := (hω_ae n).1
    have h2 := (hω_ae n).2
    ext x
    change (multinomialCounts Y n ω x : ℝ) / ((∑ y : ι, multinomialCounts Y n ω y : ℕ) : ℝ) =
      (n : ℝ)⁻¹ * (∑ k ∈ Finset.range n, Y k ω).ofLp x
    rw [h1 x, h2]
    have hsum_apply : (∑ k ∈ Finset.range n, Y k ω).ofLp x = ∑ k ∈ Finset.range n, Y k ω x := by
      simp [WithLp.ofLp_sum]
    rw [hsum_apply, div_eq_inv_mul]
  have hgood_pos (n : ℕ) (hn : 1 ≤ n) (ω : Ω) (hω_ae : ω ∉ B_ae)
      (hd : ‖pHat n ω - pVec‖ < m / 2) :
      (∀ x, 0 < multinomialCounts Y n ω x) ∧ 0 < ∑ x : ι, multinomialCounts Y n ω x := by
    simp only [Set.mem_ofPred_eq, not_not, B_ae] at hω_ae
    have hN : ∑ x : ι, multinomialCounts Y n ω x = n := (hω_ae n).2
    refine ⟨fun x ↦ ?_, hN.symm ▸ hn⟩
    have hpHat_pos_x : 0 < pHat n ω x := by
      have h1 : |pHat n ω x - pVec x| ≤ ‖pHat n ω - pVec‖ :=
        PiLp.norm_apply_le (pHat n ω - pVec) x
      have hpVec_x : pVec x = (p.weights x : ℝ) := rfl
      rw [hpVec_x] at h1
      linarith [(abs_lt.1 (h1.trans_lt hd)).1, hm_le x]
    have hreal : (0 : ℝ) < (multinomialCounts Y n ω x : ℝ) := by
      rw [(hω_ae n).1 x]
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
      have hsum_apply : (∑ k ∈ Finset.range n, Y k ω).ofLp x =
          ∑ k ∈ Finset.range n, Y k ω x := by
        simp [WithLp.ofLp_sum]
      have hmul : pHat n ω x = (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, Y k ω x := by
        simp [pHat, hsum_apply]
      nlinarith [inv_pos.2 hn_pos]
    exact Nat.cast_pos.1 hreal
  have hgood_sum_one (n : ℕ) (hn : 1 ≤ n) (ω : Ω) (hω_ae : ω ∉ B_ae) :
      ∑ i : ι, pHat n ω i = 1 := by
    simp only [Set.mem_ofPred_eq, not_not, B_ae] at hω_ae
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have hsum_apply (x : ι) : (∑ k ∈ Finset.range n, Y k ω).ofLp x =
        ∑ k ∈ Finset.range n, Y k ω x := by
      simp [WithLp.ofLp_sum]
    have hsum_num : ∑ x : ι, ∑ k ∈ Finset.range n, Y k ω x = (n : ℝ) := by
      have heq (x : ι) : ∑ k ∈ Finset.range n, Y k ω x =
          (multinomialCounts Y n ω x : ℝ) := ((hω_ae n).1 x).symm
      simp_rw [heq]
      exact_mod_cast (hω_ae n).2
    change ∑ x : ι, (n : ℝ)⁻¹ * (∑ k ∈ Finset.range n, Y k ω).ofLp x = 1
    simp_rw [hsum_apply]
    rw [← Finset.mul_sum, hsum_num, inv_mul_cancel₀ hn_pos.ne']
  have hpTilde_cons : TendstoInMeasure μ (fun n ω ↦ ‖pTilde n ω - pVec‖) atTop 0 := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ_cont⟩ := submodel_mle_consistent_of_pos hp_prob ε hε
    let η : ℝ := min (δ / 2) (m / 4)
    have hη_pos : 0 < η := lt_min (half_pos hδ_pos) (by positivity)
    rw [ENNReal.tendsto_nhds_zero]
    intro γ hγ
    have hF := (hpHat_norm_o1 η hη_pos).eventually (gt_mem_nhds hγ)
    filter_upwards [eventually_ge_atTop 1, hF] with n hn hFn
    have hsub : {ω | ε ≤ ‖‖pTilde n ω - pVec‖ - (0 : Ω → ℝ) ω‖} ⊆
        B_ae ∪ {ω | η * |(1 : ℝ)| < ‖(fun (k : ℕ) ω ↦ ‖pHat k ω - pVec‖) n ω‖} := by
      intro ω hω
      simp only [Set.mem_union, Set.mem_ofPred_eq, Pi.zero_apply, sub_zero, Real.norm_eq_abs,
        abs_one, mul_one, abs_of_nonneg (norm_nonneg _)] at hω ⊢
      by_contra hnot
      push Not at hnot
      have hω_ae : ω ∉ B_ae := hnot.1
      have h_d : ‖pHat n ω - pVec‖ ≤ η := hnot.2
      have h_d_lt : ‖pHat n ω - pVec‖ < δ :=
        h_d.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ_pos))
      have h_m_lt : ‖pHat n ω - pVec‖ < m / 2 :=
        h_d.trans_lt ((min_le_right _ _).trans_lt (by linarith))
      obtain ⟨hcnt_pos, hcnt_N⟩ := hgood_pos n hn ω hω_ae h_m_lt
      have hspec := hcanon_spec (multinomialCounts Y n ω) hcnt_pos hcnt_N
      rw [hgood_pHat_eq n hn ω hω_ae] at hspec
      have hlt := hδ_cont (pHat n ω) (pTilde n ω) h_d_lt (hgood_sum_one n hn ω hω_ae)
        hspec.1 hspec.2
      linarith
    calc μ {ω | ε ≤ ‖‖pTilde n ω - pVec‖ - (0 : Ω → ℝ) ω‖}
        ≤ μ (B_ae ∪ {ω | η * |(1 : ℝ)| < ‖(fun (k : ℕ) ω ↦ ‖pHat k ω - pVec‖) n ω‖}) :=
          measure_mono hsub
      _ ≤ μ B_ae + μ {ω | η * |(1 : ℝ)| < ‖(fun (k : ℕ) ω ↦ ‖pHat k ω - pVec‖) n ω‖} :=
          measure_union_le _ _
      _ ≤ 0 + μ {ω | η * |(1 : ℝ)| < ‖(fun (k : ℕ) ω ↦ ‖pHat k ω - pVec‖) n ω‖} := by
          rw [hB_ae_null]
      _ ≤ γ := by
          rw [zero_add]
          exact hFn.le
  have hpTilde_inModel :
      Tendsto (fun n ↦ μ {ω | ¬ IsLogLinearProb V_M (pTilde n ω)}) atTop (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro γ hγ
    have hF := (hpHat_norm_o1 (m / 4) (by positivity)).eventually (gt_mem_nhds hγ)
    filter_upwards [eventually_ge_atTop 1, hF] with n hn hFn
    have hsub : {ω | ¬ IsLogLinearProb V_M (pTilde n ω)} ⊆
        B_ae ∪ {ω | (m / 4) * |(1 : ℝ)| < ‖(fun (k : ℕ) ω ↦ ‖pHat k ω - pVec‖) n ω‖} := by
      intro ω hω
      simp only [Set.mem_union, Set.mem_ofPred_eq, abs_one, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg _)] at hω ⊢
      by_contra hnot
      push Not at hnot
      have h_m_lt : ‖pHat n ω - pVec‖ < m / 2 := hnot.2.trans_lt (by linarith)
      obtain ⟨hcnt_pos, hcnt_N⟩ := hgood_pos n hn ω hnot.1 h_m_lt
      exact hω (hcanon_spec (multinomialCounts Y n ω) hcnt_pos hcnt_N).1
    calc μ {ω | ¬ IsLogLinearProb V_M (pTilde n ω)}
        ≤ μ (B_ae ∪ {ω | (m / 4) * |(1 : ℝ)| < ‖(fun (k : ℕ) ω ↦ ‖pHat k ω - pVec‖) n ω‖}) :=
          measure_mono hsub
      _ ≤ μ B_ae + μ {ω | (m / 4) * |(1 : ℝ)| < ‖(fun (k : ℕ) ω ↦ ‖pHat k ω - pVec‖) n ω‖} :=
          measure_union_le _ _
      _ ≤ γ := by
          rw [hB_ae_null, zero_add]
          simpa using hFn.le
  have hpTilde_birch : Tendsto
      (fun (n : ℕ) ↦ μ {ω | ¬ ∀ v ∈ V_M,
        ∑ i, (((n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, Y k ω) i - pTilde n ω i) * v i = 0})
      atTop (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro γ hγ
    have hF := (hpHat_norm_o1 (m / 4) (by positivity)).eventually (gt_mem_nhds hγ)
    filter_upwards [eventually_ge_atTop 1, hF] with n hn hFn
    have hsub : {ω | ¬ ∀ v ∈ V_M,
          ∑ i, (((n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, Y k ω) i - pTilde n ω i) * v i = 0} ⊆
        B_ae ∪ {ω | (m / 4) * |(1 : ℝ)| < ‖(fun (k : ℕ) ω ↦ ‖pHat k ω - pVec‖) n ω‖} := by
      intro ω hω
      simp only [Set.mem_union, Set.mem_ofPred_eq, abs_one, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg _)] at hω ⊢
      by_contra hnot
      push Not at hnot
      have h_m_lt : ‖pHat n ω - pVec‖ < m / 2 := hnot.2.trans_lt (by linarith)
      obtain ⟨hcnt_pos, hcnt_N⟩ := hgood_pos n hn ω hnot.1 h_m_lt
      have hspec := hcanon_spec (multinomialCounts Y n ω) hcnt_pos hcnt_N
      rw [hgood_pHat_eq n hn ω hnot.1] at hspec
      exact hω (birch_orthogonality_of_submodel_mle hone (hgood_sum_one n hn ω hnot.1)
        hspec.1 hspec.2)
    calc μ {ω | ¬ ∀ v ∈ V_M,
          ∑ i, (((n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, Y k ω) i - pTilde n ω i) * v i = 0}
        ≤ μ (B_ae ∪ {ω | (m / 4) * |(1 : ℝ)| < ‖(fun (k : ℕ) ω ↦ ‖pHat k ω - pVec‖) n ω‖}) :=
          measure_mono hsub
      _ ≤ μ B_ae + μ {ω | (m / 4) * |(1 : ℝ)| < ‖(fun (k : ℕ) ω ↦ ‖pHat k ω - pVec‖) n ω‖} :=
          measure_union_le _ _
      _ ≤ γ := by
          rw [hB_ae_null, zero_add]
          simpa using hFn.le
  let G2 : ℕ → Ω → ℝ := fun n ω ↦
    2 * (n : ℝ) * ∑ i ∈ Finset.univ.filter (fun i ↦ 0 < pHat n ω i),
      pHat n ω i * Real.log (pHat n ω i / pTilde n ω i)
  have hG2_dist : TendstoInDistribution G2 atTop W' (fun _ ↦ μ) μ'' :=
    deviance_submodel_tendstoInDistribution p hp hone hp_prob hindep hY hpTilde_meas
      hpTilde_cons hpTilde_inModel hpTilde_birch hW'_V
  have hdev_meas : ∀ n, AEMeasurable (fun ω ↦ deviance x₀ M (multinomialCounts Y n ω)) μ :=
    fun n ↦ (Measurable.of_discrete (f := fun c ↦ deviance x₀ M c)).comp_aemeasurable
      (aemeasurable_multinomialCounts (fun k ↦ (hY k).aemeasurable) n)
  have hdev_diff : TendstoInMeasure μ
      (fun n ω ↦ deviance x₀ M (multinomialCounts Y n ω) - G2 n ω) atTop 0 := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    rw [ENNReal.tendsto_nhds_zero]
    intro γ hγ
    have hF := (hpHat_norm_o1 (m / 4) (by positivity)).eventually (gt_mem_nhds hγ)
    filter_upwards [eventually_ge_atTop 1, hF] with n hn hFn
    have hsub :
        {ω | ε ≤ ‖deviance x₀ M (multinomialCounts Y n ω) - G2 n ω - (0 : Ω → ℝ) ω‖} ⊆
          B_ae ∪ {ω | (m / 4) * |(1 : ℝ)| < ‖(fun (k : ℕ) ω ↦ ‖pHat k ω - pVec‖) n ω‖} := by
      intro ω hω
      simp only [Set.mem_union, Set.mem_ofPred_eq, Pi.zero_apply, sub_zero, Real.norm_eq_abs,
        abs_one, mul_one, abs_of_nonneg (norm_nonneg _)] at hω ⊢
      by_contra hnot
      push Not at hnot
      have hω_ae : ω ∉ B_ae := hnot.1
      have h_m_lt : ‖pHat n ω - pVec‖ < m / 2 := hnot.2.trans_lt (by linarith)
      obtain ⟨hcnt_pos, hcnt_N⟩ := hgood_pos n hn ω hω_ae h_m_lt
      have hspec := hcanon_spec (multinomialCounts Y n ω) hcnt_pos hcnt_N
      rw [hgood_pHat_eq n hn ω hω_ae] at hspec
      let qHat : (∀ v, X v) → ℝ≥0 := fun x ↦ ⟨pTilde n ω x, (hspec.1.1 x).le⟩
      have hqHat_inM : InLogLinearModel x₀ M qHat := by
        rw [inLogLinearModel_iff_isLogLinearProb x₀ h0]
        have heq_vec : ((EuclideanSpace.equiv ι ℝ).symm fun x ↦ (qHat x : ℝ)) = pTilde n ω := by
          ext x
          rfl
        rw [heq_vec]
        exact hspec.1
      have htable_eq (q : (∀ v, X v) → ℝ≥0) :
          tableLogLik (multinomialCounts Y n ω) (fun x ↦ (q x : ℝ)) =
            (n : ℝ) * ∑ x : ι, pHat n ω x * Real.log (q x : ℝ) := by
        have hω_ae' := hω_ae
        simp only [Set.mem_ofPred_eq, not_not, B_ae] at hω_ae'
        have hN_eq : ∑ y : ι, multinomialCounts Y n ω y = n := (hω_ae' n).2
        have hfilt : Finset.univ.filter (fun x ↦ multinomialCounts Y n ω x ≠ 0) =
            Finset.univ := by
          ext x
          simp [(hcnt_pos x).ne']
        simp only [tableLogLik, hfilt, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hx_eq : (multinomialCounts Y n ω x : ℝ) = (n : ℝ) * pHat n ω x := by
          rw [(hω_ae' n).1 x]
          have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
          have hsum_apply : (∑ k ∈ Finset.range n, Y k ω).ofLp x =
              ∑ k ∈ Finset.range n, Y k ω x := by
            simp [WithLp.ofLp_sum]
          have hmul : pHat n ω x = (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, Y k ω x := by
            simp [pHat, hsum_apply]
          rw [hmul]
          field_simp [hn_pos.ne']
        rw [hx_eq, mul_assoc]
      have hmle : IsSubmodelMLE x₀ M (multinomialCounts Y n ω) qHat := by
        refine ⟨hqHat_inM, fun q hq ↦ ?_⟩
        rw [htable_eq q, htable_eq qHat]
        have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        refine mul_le_mul_of_nonneg_left ?_ hn_nn
        have hq_prob := (inLogLinearModel_iff_isLogLinearProb x₀ h0 q).1 hq
        exact hspec.2 _ hq_prob
      have hdev := deviance_eq_two_sum_log_ratio x₀ M (multinomialCounts Y n ω) hcnt_N hmle
      have hω_ae' := hω_ae
      simp only [Set.mem_ofPred_eq, not_not, B_ae] at hω_ae'
      have hN_eq : ∑ y : ι, multinomialCounts Y n ω y = n := (hω_ae' n).2
      have hfilt_cnt : Finset.univ.filter (fun x ↦ multinomialCounts Y n ω x ≠ 0) =
          Finset.univ := by
        ext x
        simp [(hcnt_pos x).ne']
      have hfilt_pHat : Finset.univ.filter (fun x ↦ 0 < pHat n ω x) = Finset.univ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        have h1 : |pHat n ω x - pVec x| ≤ ‖pHat n ω - pVec‖ :=
          PiLp.norm_apply_le (pHat n ω - pVec) x
        have hpVec_x : pVec x = (p.weights x : ℝ) := rfl
        rw [hpVec_x] at h1
        linarith [(abs_lt.1 (h1.trans_lt h_m_lt)).1, hm_le x]
      have hdev_eq_G2 : deviance x₀ M (multinomialCounts Y n ω) = G2 n ω := by
        rw [hdev]
        dsimp only [G2]
        rw [hfilt_cnt, hfilt_pHat, mul_assoc]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
        have hx_eq : (multinomialCounts Y n ω x : ℝ) = (n : ℝ) * pHat n ω x := by
          rw [(hω_ae' n).1 x]
          have hsum_apply : (∑ k ∈ Finset.range n, Y k ω).ofLp x =
              ∑ k ∈ Finset.range n, Y k ω x := by
            simp [WithLp.ofLp_sum]
          have hmul : pHat n ω x = (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, Y k ω x := by
            simp [pHat, hsum_apply]
          rw [hmul]
          field_simp [hn_pos.ne']
        have hq_eq : (qHat x : ℝ) = pTilde n ω x := rfl
        rw [hx_eq, hN_eq, hq_eq]
        have hdiv_eq : (n : ℝ) * pHat n ω x / ((n : ℝ) * pTilde n ω x) =
            pHat n ω x / pTilde n ω x := by
          field_simp [hn_pos.ne', (hspec.1.1 x).ne']
        rw [hdiv_eq, mul_assoc]
      rw [hdev_eq_G2, sub_self, abs_zero] at hω
      exact absurd hω hε.not_ge
    calc μ {ω | ε ≤ ‖deviance x₀ M (multinomialCounts Y n ω) - G2 n ω - (0 : Ω → ℝ) ω‖}
        ≤ μ (B_ae ∪ {ω | (m / 4) * |(1 : ℝ)| < ‖(fun (k : ℕ) ω ↦ ‖pHat k ω - pVec‖) n ω‖}) :=
          measure_mono hsub
      _ ≤ μ B_ae + μ {ω | (m / 4) * |(1 : ℝ)| < ‖(fun (k : ℕ) ω ↦ ‖pHat k ω - pVec‖) n ω‖} :=
          measure_union_le _ _
      _ ≤ γ := by
          rw [hB_ae_null, zero_add]
          simpa using hFn.le
  exact tendstoInDistribution_of_tendstoInMeasure_sub _ _ hG2_dist hdev_diff hdev_meas

/-- Wrapper of `hierarchical_deviance_tendstoInDistribution` taking `M.Nonempty` and
`IsHierarchicalModel M` directly (which imply `∅ ∈ M`). -/
theorem hierarchical_deviance_tendstoInDistribution_of_isHierarchical
    {V : Type*} [Fintype V] [DecidableEq V]
    {X : V → Type*} [∀ v, Fintype (X v)]
    {Ω Ω'' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'']
    {μ : Measure Ω} {μ'' : Measure Ω''}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'']
    (x₀ : ∀ v, X v) {M : Finset (Finset V)} (hM_ne : M.Nonempty)
    (hM : IsHierarchicalModel M)
    (p : StdSimplex NNReal (∀ v, X v)) (hp : ∀ x, 0 < p.weights x)
    (hp_model : InLogLinearModel x₀ M p.weights)
    {Y : ℕ → Ω → EuclideanSpace ℝ (∀ v, X v)} {W' : Ω'' → ℝ}
    (hindep : iIndepFun Y μ)
    (hY : ∀ i, HasLaw (Y i)
      ((TauCeti.Probability.multinomialMeasure 1 p).map
        TauCeti.Probability.multinomialToEuclidean) μ)
    (hW' : HasLaw W'
      (TauCeti.Probability.chiSquaredMeasure
        ((Fintype.card (∀ v, X v) -
          ∑ S ∈ M, ∏ v ∈ S, (Fintype.card (X v) - 1) : ℕ) : ℝ))
      μ'') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ deviance x₀ M (multinomialCounts Y n ω))
      atTop W' (fun _ ↦ μ) μ'' :=
  hierarchical_deviance_tendstoInDistribution x₀ (isHierarchicalModel_empty_mem hM_ne hM)
    p hp hp_model hindep hY hW'

end HierarchicalSpecialization

end CompositeLogLinearWilks

end AllOfStatistics.Ch19
