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
interaction coefficients `ψ_t` with `t ∉ M` vanish identically. -/
def InLogLinearModel {X : V → Type*} [∀ v, Fintype (X v)] (x₀ : ∀ v, X v)
    (M : Finset (Finset V)) (p : (∀ v, X v) → ℝ≥0) : Prop :=
  (∀ x, 0 < p x) ∧ (∑ x, p x = 1) ∧ ∀ t ∉ M, ∀ x, mobiusLogLinearCoeff p x₀ t x = 0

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
    {M : Finset (Finset V)} (h0 : ∅ ∈ M) :
    InLogLinearModel x₀ M
      (fun _ : ∀ v, X v ↦ ((Fintype.card (∀ v, X v) : ℝ≥0)⁻¹)) := by
  have hcard_pos : 0 < Fintype.card (∀ v, X v) := Fintype.card_pos
  have hcard_ne : (Fintype.card (∀ v, X v) : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hcard_pos.ne'
  refine ⟨fun _ ↦ inv_pos.2 (Nat.cast_pos.2 hcard_pos), ?_, ?_⟩
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hcard_ne]
  · intro t ht x
    have ht_ne : t ≠ ∅ := fun h ↦ ht (h ▸ h0)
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
whenever the intercept `∅` is included in `M`, `0 ≤ deviance x₀ M n`. -/
theorem deviance_nonneg [∀ v, Nonempty (X v)] (x₀ : ∀ v, X v) {M : Finset (Finset V)}
    (h0 : ∅ ∈ M) (n : (∀ v, X v) → ℕ) : 0 ≤ deviance x₀ M n := by
  have hne : {ℓ : ℝ | ∃ q : (∀ v, X v) → ℝ≥0,
      InLogLinearModel x₀ M q ∧ ℓ = tableLogLik n (fun x ↦ (q x : ℝ))}.Nonempty :=
    ⟨_, _, uniform_inLogLinearModel x₀ h0, rfl⟩
  have hle : submodelLogLik x₀ M n ≤ saturatedLogLik n :=
    csSup_le hne fun _ ⟨q, ⟨hq_pos, hq_sum, _⟩, hℓ⟩ ↦ hℓ ▸
      tableLogLik_le_saturatedLogLik n (fun x ↦ (q x).coe_nonneg)
        (by exact_mod_cast hq_sum) (fun x _ ↦ NNReal.coe_pos.2 (hq_pos x))
  rw [deviance]
  linarith

/-- **Nesting Monotonicity of the Deviance**:
if `M₀ ⊆ M₁` and `∅ ∈ M₀`, then `deviance x₀ M₁ n ≤ deviance x₀ M₀ n`. -/
theorem deviance_antitone_in_model [∀ v, Nonempty (X v)] (x₀ : ∀ v, X v)
    {M₀ M₁ : Finset (Finset V)} (h0 : ∅ ∈ M₀) (hsub : M₀ ⊆ M₁)
    (n : (∀ v, X v) → ℕ) :
    deviance x₀ M₁ n ≤ deviance x₀ M₀ n := by
  have hne₀ : {ℓ : ℝ | ∃ q : (∀ v, X v) → ℝ≥0,
      InLogLinearModel x₀ M₀ q ∧ ℓ = tableLogLik n (fun x ↦ (q x : ℝ))}.Nonempty :=
    ⟨_, _, uniform_inLogLinearModel x₀ h0, rfl⟩
  have hset : {ℓ : ℝ | ∃ q : (∀ v, X v) → ℝ≥0,
        InLogLinearModel x₀ M₀ q ∧ ℓ = tableLogLik n (fun x ↦ (q x : ℝ))} ⊆
      {ℓ : ℝ | ∃ q : (∀ v, X v) → ℝ≥0,
        InLogLinearModel x₀ M₁ q ∧ ℓ = tableLogLik n (fun x ↦ (q x : ℝ))} := by
    rintro ℓ ⟨q, ⟨hq_pos, hq_sum, hq_m⟩, rfl⟩
    exact ⟨q, ⟨hq_pos, hq_sum, fun t ht x ↦ hq_m t (fun h ↦ ht (hsub h)) x⟩, rfl⟩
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
    refine csSup_le ⟨_, _, uniform_inLogLinearModel x₀ (mem_univ ∅), rfl⟩ ?_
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
      refine ⟨fun x ↦ Real.toNNReal_pos.2 ?_, ?_, fun t ht ↦ absurd (mem_univ t) ht⟩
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

end AllOfStatistics.Ch19
