/-
Copyright (c) 2026 All of Statistics Formalization Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: All of Statistics Formalization Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
public import TauCeti.Probability.GraphicalModel.CondIndep
public import TauCeti.Probability.GraphicalModel.Intersection
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Data.Finset.Card

/-!
# Chapter 18: Undirected Graphs

Formalization of undirected graphical models (Markov random fields), graph separation, the
pairwise/local/global Markov properties, their equivalence for strictly positive laws, and the
Hammersley–Clifford theorem from Chapter 18 of Larry Wasserman's *All of Statistics*.

## Main definitions

* `AllOfStatistics.Ch18.IsSeparated`: graph separation `S` separating `A` and `B` in `G` (every
  walk from `A` to `B` visits `S`).
* `AllOfStatistics.Ch18.IsPairwiseMarkov`: non-adjacent vertices `u ≠ v` are conditionally
  independent given `V \ {u, v}`.
* `AllOfStatistics.Ch18.IsLocalMarkov`: each vertex `v` is conditionally independent of all
  non-neighbors given its neighborhood `G.neighborFinset v`.
* `AllOfStatistics.Ch18.IsGlobalMarkov`: every separated triple `(A, B, S)` satisfies
  `CondIndep p A B S`.
* `AllOfStatistics.Ch18.IsClique`: pairwise-adjacent vertex subsets.
* `AllOfStatistics.Ch18.GibbsFactorizes`: positive clique potential factorization
  `p x = ∏ C, ψ C x` with `ψ C = 1` on non-cliques.

## Main results

* `AllOfStatistics.Ch18.IsGlobalMarkov.isLocalMarkov`,
  `AllOfStatistics.Ch18.IsLocalMarkov.isPairwiseMarkov`,
  `AllOfStatistics.Ch18.IsGlobalMarkov.isPairwiseMarkov`: global ⇒ local ⇒ pairwise Markov for
  all finite laws.
* `AllOfStatistics.Ch18.IsPairwiseMarkov.isGlobalMarkov_of_pos` and
  `AllOfStatistics.Ch18.pairwiseMarkov_iff_globalMarkov_of_pos` (Wasserman, Theorems 18.1 & 18.3):
  equivalence of pairwise, local, and global Markov properties for strictly positive laws via
  backward induction and `TauCeti.GraphicalModel.condIndep_union_of_pos`.
* `AllOfStatistics.Ch18.hammersley_clifford` and
  `AllOfStatistics.Ch18.gibbsFactorizes_iff_globalMarkov_of_pos` (**Hammersley–Clifford
  Theorem**): for strictly positive finite laws, Gibbs clique factorization is equivalent to the
  pairwise (and global/local) Markov property.
-/

@[expose] public section

open Finset Function TauCeti.GraphicalModel
open scoped NNReal

namespace AllOfStatistics.Ch18

section SeparationAndMarkov

variable {V : Type*}

/-- `S` separates `A` and `B` in an undirected graph `G` (Wasserman, Section 18.2):
every walk in `G` from a vertex `a ∈ A` to a vertex `b ∈ B` visits at least one vertex in `S`.
-/
def IsSeparated (G : SimpleGraph V) (A B S : Finset V) : Prop :=
  ∀ ⦃a b : V⦄, a ∈ A → b ∈ B → ∀ w : G.Walk a b, ∃ s ∈ S, s ∈ w.support

namespace IsSeparated

theorem symm {G : SimpleGraph V} {A B S : Finset V} (h : IsSeparated G A B S) :
    IsSeparated G B A S := by
  intro b a hb ha w
  obtain ⟨s, hsS, hsw⟩ := h ha hb w.reverse
  refine ⟨s, hsS, ?_⟩
  simpa [SimpleGraph.Walk.support_reverse] using hsw

theorem mono_left {G : SimpleGraph V} {A A' B S : Finset V} (hAA' : A' ⊆ A)
    (h : IsSeparated G A B S) : IsSeparated G A' B S :=
  fun _ _ ha hb w ↦ h (hAA' ha) hb w

theorem mono_right {G : SimpleGraph V} {A B B' S : Finset V} (hBB' : B' ⊆ B)
    (h : IsSeparated G A B S) : IsSeparated G A B' S :=
  fun _ _ ha hb w ↦ h ha (hBB' hb) w

theorem mono_sep {G : SimpleGraph V} {A B S S' : Finset V} (hSS' : S ⊆ S')
    (h : IsSeparated G A B S) : IsSeparated G A B S' := by
  intro a b ha hb w
  obtain ⟨s, hsS, hsw⟩ := h ha hb w
  exact ⟨s, hSS' hsS, hsw⟩

theorem not_adj {G : SimpleGraph V} {A B S : Finset V}
    (hAS : Disjoint A S) (hBS : Disjoint B S) (h : IsSeparated G A B S)
    {a b : V} (ha : a ∈ A) (hb : b ∈ B) : ¬ G.Adj a b := by
  intro hadj
  obtain ⟨s, hsS, hsw⟩ := h ha hb hadj.toWalk
  simp only [SimpleGraph.Adj.support_toWalk, List.mem_cons, List.not_mem_nil, or_false] at hsw
  rcases hsw with rfl | rfl
  · exact disjoint_left.1 hAS ha hsS
  · exact disjoint_left.1 hBS hb hsS

end IsSeparated

variable [Fintype V] [DecidableEq V]

/-- **Pairwise Markov Property** (Wasserman, Section 18.2):
every pair of distinct non-adjacent vertices `u ≠ v` is conditionally independent given all
other vertices `V \ {u, v}`. -/
def IsPairwiseMarkov {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    (G : SimpleGraph V) (p : (∀ v, X v) → ℝ≥0) : Prop :=
  ∀ u v : V, u ≠ v → ¬ G.Adj u v → CondIndep p {u} {v} (univ \ {u, v})

/-- **Local Markov Property** (Wasserman, Section 18.2):
every vertex `v` is conditionally independent of its non-neighbors `V \ ({v} ∪ N(v))` given its
neighborhood `N(v) = G.neighborFinset v`. -/
def IsLocalMarkov {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)] (p : (∀ v, X v) → ℝ≥0) : Prop :=
  ∀ v : V, CondIndep p {v} (univ \ insert v (G.neighborFinset v)) (G.neighborFinset v)

/-- **Global Markov Property** (Wasserman, Section 18.2):
for all pairwise disjoint vertex sets `A, B, S`, if `S` separates `A` and `B` in `G`, then
`A ⊥ B | S` under `p`. -/
def IsGlobalMarkov {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    (G : SimpleGraph V) (p : (∀ v, X v) → ℝ≥0) : Prop :=
  ∀ A B S : Finset V, Disjoint A B → Disjoint A S → Disjoint B S →
    IsSeparated G A B S → CondIndep p A B S

private theorem isSeparated_neighborFinset (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)]
    (v : V) : IsSeparated G {v} (univ \ insert v (G.neighborFinset v)) (G.neighborFinset v) := by
  intro a b ha hb w
  rw [mem_singleton] at ha
  subst ha
  have hne : a ≠ b := by
    intro heq
    subst heq
    simp at hb
  obtain ⟨z, hadj, w', rfl⟩ := SimpleGraph.Walk.exists_eq_cons_of_ne hne w
  refine ⟨z, (G.mem_neighborFinset a z).2 hadj, ?_⟩
  simp [SimpleGraph.Walk.start_mem_support]

/-- Every globally Markov law satisfies the local Markov property (no positivity required). -/
theorem IsGlobalMarkov.isLocalMarkov {X : V → Type*} [∀ v, Fintype (X v)]
    [∀ v, DecidableEq (X v)] {G : SimpleGraph V} [∀ v, Fintype (G.neighborSet v)]
    {p : (∀ v, X v) → ℝ≥0} (hG : IsGlobalMarkov G p) : IsLocalMarkov G p := by
  intro v
  refine hG {v} (univ \ insert v (G.neighborFinset v)) (G.neighborFinset v) ?_ ?_ ?_
    (isSeparated_neighborFinset G v)
  · rw [disjoint_singleton_left]
    simp
  · rw [disjoint_singleton_left]
    exact G.notMem_neighborFinset_self v
  · rw [disjoint_left]
    intro w hw hwn
    exact (mem_sdiff.1 hw).2 (mem_insert_of_mem hwn)

/-- Every locally Markov law satisfies the pairwise Markov property (no positivity required). -/
theorem IsLocalMarkov.isPairwiseMarkov {X : V → Type*} [∀ v, Fintype (X v)]
    [∀ v, DecidableEq (X v)] {G : SimpleGraph V} [∀ v, Fintype (G.neighborSet v)]
    {p : (∀ v, X v) → ℝ≥0} (hL : IsLocalMarkov G p) : IsPairwiseMarkov G p := by
  intro u v huv hnadj
  let D : Finset V := (univ \ {u, v}) \ G.neighborFinset u
  have hsub : D ∪ {v} ⊆ univ \ insert u (G.neighborFinset u) := by
    intro w hw
    simp only [D, mem_union, mem_singleton, mem_sdiff, mem_univ, true_and,
      mem_insert, not_or] at hw ⊢
    rcases hw with ⟨⟨hwuv, hwn⟩, hwn'⟩ | rfl
    · refine ⟨?_, hwn'⟩
      intro heq
      exact hwuv (by simp [heq])
    · refine ⟨huv.symm, ?_⟩
      simpa [G.mem_neighborFinset] using hnadj
  have hmono : CondIndep p {u} (D ∪ {v}) (G.neighborFinset u) :=
    (hL u).mono_right hsub
  have hwu : CondIndep p {u} {v} (G.neighborFinset u ∪ D) :=
    (condIndep_union_iff.1 hmono).2
  have hS : G.neighborFinset u ∪ D = univ \ {u, v} := by
    ext w
    simp only [D, mem_union, mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton,
      G.mem_neighborFinset, not_or]
    constructor
    · rintro (hadj | ⟨hw, _⟩)
      · exact ⟨fun h ↦ G.ne_of_adj hadj h.symm, fun h ↦ hnadj (h ▸ hadj)⟩
      · exact hw
    · intro ⟨hwu, hwv⟩
      by_cases hadj : G.Adj u w
      · exact Or.inl hadj
      · exact Or.inr ⟨⟨hwu, hwv⟩, hadj⟩
  rwa [hS] at hwu

/-- Every globally Markov law satisfies the pairwise Markov property (no positivity required). -/
theorem IsGlobalMarkov.isPairwiseMarkov {X : V → Type*} [∀ v, Fintype (X v)]
    [∀ v, DecidableEq (X v)] {G : SimpleGraph V} {p : (∀ v, X v) → ℝ≥0}
    (hG : IsGlobalMarkov G p) : IsPairwiseMarkov G p := by
  classical
  exact hG.isLocalMarkov.isPairwiseMarkov

section PositiveEquivalence

variable {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]

private theorem condIndep_of_univ_of_pairwiseMarkov {G : SimpleGraph V}
    {p : (∀ v, X v) → ℝ≥0} (hp : ∀ x, 0 < p x) (hpw : IsPairwiseMarkov G p) :
    ∀ n : ℕ, ∀ A B S : Finset V, Disjoint A B → Disjoint A S → Disjoint B S →
      A ∪ B ∪ S = univ → A.card + B.card = n → IsSeparated G A B S →
      CondIndep p A B S := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A B S hAB hAS hBS hU hcard hsep
    by_cases hAe : A = ∅
    · subst hAe
      exact condIndep_empty_left
    by_cases hBe : B = ∅
    · subst hBe
      exact condIndep_empty_right
    have hApos : 0 < A.card := card_pos.2 (ne_empty_iff_nonempty.1 hAe)
    have hBpos : 0 < B.card := card_pos.2 (ne_empty_iff_nonempty.1 hBe)
    by_cases hB1 : 1 < B.card
    · obtain ⟨b, hbB⟩ := ne_empty_iff_nonempty.1 hBe
      let B' := B.erase b
      have hBun : insert b B' = B := insert_erase hbB
      have hbB' : b ∉ B' := notMem_erase b B
      have hdisj_bB' : Disjoint {b} B' := disjoint_singleton_left.2 hbB'
      have hU1 : A ∪ {b} ∪ (S ∪ B') = univ := by
        rw [← hU, ← hBun]
        ext w
        simp only [mem_union, mem_insert, mem_singleton]
        tauto
      have hsep1 : IsSeparated G A {b} (S ∪ B') :=
        (hsep.mono_right (singleton_subset_iff.2 hbB)).mono_sep subset_union_left
      have hcard1 : A.card + ({b} : Finset V).card < n := by
        rw [← hcard, card_singleton]
        omega
      have h1 : CondIndep p A {b} (S ∪ B') :=
        ih (A.card + ({b} : Finset V).card) hcard1 A {b} (S ∪ B')
          (disjoint_of_subset_right (singleton_subset_iff.2 hbB) hAB)
          (disjoint_union_right.2 ⟨hAS, disjoint_of_subset_right (Finset.erase_subset b B) hAB⟩)
          (disjoint_union_right.2 ⟨disjoint_of_subset_left (singleton_subset_iff.2 hbB) hBS,
            hdisj_bB'⟩)
          hU1 rfl hsep1
      have hU2 : A ∪ B' ∪ (S ∪ {b}) = univ := by
        rw [← hU, ← hBun]
        ext w
        simp only [mem_union, mem_insert, mem_singleton]
        tauto
      have hsep2 : IsSeparated G A B' (S ∪ {b}) :=
        (hsep.mono_right (Finset.erase_subset b B)).mono_sep subset_union_left
      have hcard2 : A.card + B'.card < n := by
        rw [← hcard, card_erase_of_mem hbB]
        omega
      have h2 : CondIndep p A B' (S ∪ {b}) :=
        ih (A.card + B'.card) hcard2 A B' (S ∪ {b})
          (disjoint_of_subset_right (Finset.erase_subset b B) hAB)
          (disjoint_union_right.2 ⟨hAS,
            disjoint_of_subset_right (singleton_subset_iff.2 hbB) hAB⟩)
          (disjoint_union_right.2 ⟨disjoint_of_subset_left (Finset.erase_subset b B) hBS,
            hdisj_bB'.symm⟩)
          hU2 rfl hsep2
      have hcomb := condIndep_union_of_pos hp hdisj_bB' h1 h2
      rwa [singleton_union, hBun] at hcomb
    · by_cases hA1 : 1 < A.card
      · obtain ⟨a, haA⟩ := ne_empty_iff_nonempty.1 hAe
        let A' := A.erase a
        have hAun : insert a A' = A := insert_erase haA
        have haA' : a ∉ A' := notMem_erase a A
        have hdisj_aA' : Disjoint {a} A' := disjoint_singleton_left.2 haA'
        have hU1 : B ∪ {a} ∪ (S ∪ A') = univ := by
          rw [← hU, ← hAun]
          ext w
          simp only [mem_union, mem_insert, mem_singleton]
          tauto
        have hsep1 : IsSeparated G B {a} (S ∪ A') :=
          (hsep.symm.mono_right (singleton_subset_iff.2 haA)).mono_sep subset_union_left
        have hcard1 : B.card + ({a} : Finset V).card < n := by
          rw [← hcard, card_singleton]
          omega
        have h1 : CondIndep p B {a} (S ∪ A') :=
          ih (B.card + ({a} : Finset V).card) hcard1 B {a} (S ∪ A')
            (disjoint_of_subset_right (singleton_subset_iff.2 haA) hAB.symm)
            (disjoint_union_right.2
              ⟨hBS, disjoint_of_subset_right (Finset.erase_subset a A) hAB.symm⟩)
            (disjoint_union_right.2 ⟨disjoint_of_subset_left (singleton_subset_iff.2 haA) hAS,
              hdisj_aA'⟩)
            hU1 rfl hsep1
        have hU2 : B ∪ A' ∪ (S ∪ {a}) = univ := by
          rw [← hU, ← hAun]
          ext w
          simp only [mem_union, mem_insert, mem_singleton]
          tauto
        have hsep2 : IsSeparated G B A' (S ∪ {a}) :=
          (hsep.symm.mono_right (Finset.erase_subset a A)).mono_sep subset_union_left
        have hcard2 : B.card + A'.card < n := by
          rw [← hcard, card_erase_of_mem haA]
          omega
        have h2 : CondIndep p B A' (S ∪ {a}) :=
          ih (B.card + A'.card) hcard2 B A' (S ∪ {a})
            (disjoint_of_subset_right (Finset.erase_subset a A) hAB.symm)
            (disjoint_union_right.2 ⟨hBS,
              disjoint_of_subset_right (singleton_subset_iff.2 haA) hAB.symm⟩)
            (disjoint_union_right.2 ⟨disjoint_of_subset_left (Finset.erase_subset a A) hAS,
              hdisj_aA'.symm⟩)
            hU2 rfl hsep2
        have hcomb := (condIndep_union_of_pos hp hdisj_aA' h1 h2).symm
        rwa [singleton_union, hAun] at hcomb
      · have hAc1 : A.card = 1 := by omega
        have hBc1 : B.card = 1 := by omega
        obtain ⟨a, rfl⟩ := card_eq_one.1 hAc1
        obtain ⟨b, rfl⟩ := card_eq_one.1 hBc1
        have hab : a ≠ b := disjoint_singleton.1 hAB
        have haS : a ∉ S := disjoint_singleton_left.1 hAS
        have hbS : b ∉ S := disjoint_singleton_left.1 hBS
        have hnadj : ¬ G.Adj a b :=
          hsep.not_adj hAS hBS (mem_singleton_self a) (mem_singleton_self b)
        have hS_eq : S = univ \ {a, b} := by
          ext w
          have hwU : w ∈ ({a} ∪ {b} ∪ S : Finset V) := hU ▸ mem_univ w
          simp only [mem_union, mem_singleton] at hwU
          simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or]
          constructor
          · intro hw
            exact ⟨fun h ↦ haS (h ▸ hw), fun h ↦ hbS (h ▸ hw)⟩
          · rintro ⟨hwa, hwb⟩
            rcases hwU with (rfl | rfl) | hwS
            · exact absurd rfl hwa
            · exact absurd rfl hwb
            · exact hwS
        rw [hS_eq]
        exact hpw a b hab hnadj

omit [Fintype V] in
private theorem isSeparated_insert_or_insert {G : SimpleGraph V} {A B S : Finset V} (v : V)
    (hsep : IsSeparated G A B S) :
    IsSeparated G (insert v A) B S ∨ IsSeparated G A (insert v B) S := by
  by_contra hnot
  rw [not_or] at hnot
  obtain ⟨h1, h2⟩ := hnot
  simp only [IsSeparated] at h1 h2
  push Not at h1 h2
  obtain ⟨a₁, b₁, ha₁, hb₁, w₁, hw₁⟩ := h1
  obtain ⟨a₂, b₂, ha₂, hb₂, w₂, hw₂⟩ := h2
  have ha₁' : a₁ = v := by
    rcases mem_insert.1 ha₁ with rfl | ha₁A
    · rfl
    · exfalso
      obtain ⟨s, hsS, hsw⟩ := hsep ha₁A hb₁ w₁
      exact hw₁ s hsS hsw
  have hb₂' : b₂ = v := by
    rcases mem_insert.1 hb₂ with rfl | hb₂B
    · rfl
    · exfalso
      obtain ⟨s, hsS, hsw⟩ := hsep ha₂ hb₂B w₂
      exact hw₂ s hsS hsw
  subst ha₁' hb₂'
  obtain ⟨s, hsS, hsw⟩ := hsep ha₂ hb₁ (w₂.append w₁)
  rw [SimpleGraph.Walk.mem_support_append_iff] at hsw
  rcases hsw with hs₂ | hs₁
  · exact hw₂ s hsS hs₂
  · exact hw₁ s hsS hs₁

private theorem condIndep_of_outside_card_of_pairwiseMarkov {G : SimpleGraph V}
    {p : (∀ v, X v) → ℝ≥0} (hp : ∀ x, 0 < p x) (hpw : IsPairwiseMarkov G p) :
    ∀ k : ℕ, ∀ A B S : Finset V, Disjoint A B → Disjoint A S → Disjoint B S →
      (univ \ (A ∪ B ∪ S)).card = k → IsSeparated G A B S → CondIndep p A B S := by
  intro k
  induction k with
  | zero =>
    intro A B S hAB hAS hBS hk hsep
    have hU : A ∪ B ∪ S = univ := by
      rw [card_eq_zero, sdiff_eq_empty_iff_subset] at hk
      exact Subset.antisymm (subset_univ _) hk
    exact condIndep_of_univ_of_pairwiseMarkov hp hpw (A.card + B.card) A B S hAB hAS hBS hU
      rfl hsep
  | succ k ih =>
    intro A B S hAB hAS hBS hk hsep
    have hne : (univ \ (A ∪ B ∪ S)).Nonempty := card_pos.1 (by omega)
    obtain ⟨v, hv⟩ := hne
    have hv_not : v ∉ A ∪ B ∪ S := (mem_sdiff.1 hv).2
    have hvA : v ∉ A := fun h ↦ hv_not (mem_union_left S (mem_union_left B h))
    have hvB : v ∉ B := fun h ↦ hv_not (mem_union_left S (mem_union_right A h))
    have hvS : v ∉ S := fun h ↦ hv_not (mem_union_right (A ∪ B) h)
    rcases isSeparated_insert_or_insert v hsep with hsepA | hsepB
    · have hkA : (univ \ (insert v A ∪ B ∪ S)).card = k := by
        have heq : univ \ (insert v A ∪ B ∪ S) = (univ \ (A ∪ B ∪ S)).erase v := by
          ext w
          simp only [mem_sdiff, mem_univ, true_and, mem_union, mem_insert, mem_erase]
          tauto
        rw [heq, card_erase_of_mem hv, hk]
        omega
      have hcond := ih (insert v A) B S (disjoint_insert_left.2 ⟨hvB, hAB⟩)
        (disjoint_insert_left.2 ⟨hvS, hAS⟩) hBS hkA hsepA
      exact hcond.mono_left (subset_insert v A)
    · have hkB : (univ \ (A ∪ insert v B ∪ S)).card = k := by
        have heq : univ \ (A ∪ insert v B ∪ S) = (univ \ (A ∪ B ∪ S)).erase v := by
          ext w
          simp only [mem_sdiff, mem_univ, true_and, mem_union, mem_insert, mem_erase]
          tauto
        rw [heq, card_erase_of_mem hv, hk]
        omega
      have hcond := ih A (insert v B) S (disjoint_insert_right.2 ⟨hvA, hAB⟩)
        hAS (disjoint_insert_left.2 ⟨hvS, hBS⟩) hkB hsepB
      exact hcond.mono_right (subset_insert v B)

/-- **Pairwise Markov Implies Global Markov for Positive Laws** (Wasserman, Theorem 18.1):
under a strictly positive law `p` (`∀ x, 0 < p x`), the pairwise Markov property implies the
global Markov property. -/
theorem IsPairwiseMarkov.isGlobalMarkov_of_pos {G : SimpleGraph V} {p : (∀ v, X v) → ℝ≥0}
    (hp : ∀ x, 0 < p x) (hpw : IsPairwiseMarkov G p) : IsGlobalMarkov G p :=
  fun A B S hAB hAS hBS hsep ↦
    condIndep_of_outside_card_of_pairwiseMarkov hp hpw _ A B S hAB hAS hBS rfl hsep

/-- **Equivalence of Pairwise and Global Markov Properties for Positive Laws**
(Wasserman, Theorem 18.3): for strictly positive `p`, `IsPairwiseMarkov G p ↔ IsGlobalMarkov G p`.
-/
theorem pairwiseMarkov_iff_globalMarkov_of_pos {G : SimpleGraph V} {p : (∀ v, X v) → ℝ≥0}
    (hp : ∀ x, 0 < p x) : IsPairwiseMarkov G p ↔ IsGlobalMarkov G p :=
  ⟨IsPairwiseMarkov.isGlobalMarkov_of_pos hp, IsGlobalMarkov.isPairwiseMarkov⟩

/-- **Equivalence of Local and Global Markov Properties for Positive Laws**
(Wasserman, Theorems 18.1 & 18.3): for strictly positive `p`,
`IsLocalMarkov G p ↔ IsGlobalMarkov G p`. -/
theorem localMarkov_iff_globalMarkov_of_pos {G : SimpleGraph V}
    [∀ v, Fintype (G.neighborSet v)] {p : (∀ v, X v) → ℝ≥0} (hp : ∀ x, 0 < p x) :
    IsLocalMarkov G p ↔ IsGlobalMarkov G p :=
  ⟨fun hL ↦ hL.isPairwiseMarkov.isGlobalMarkov_of_pos hp, IsGlobalMarkov.isLocalMarkov⟩

/-- **Equivalence of Pairwise and Local Markov Properties for Positive Laws**
(Wasserman, Theorems 18.1 & 18.3): for strictly positive `p`,
`IsPairwiseMarkov G p ↔ IsLocalMarkov G p`. -/
theorem pairwiseMarkov_iff_localMarkov_of_pos {G : SimpleGraph V}
    [∀ v, Fintype (G.neighborSet v)] {p : (∀ v, X v) → ℝ≥0} (hp : ∀ x, 0 < p x) :
    IsPairwiseMarkov G p ↔ IsLocalMarkov G p :=
  ⟨fun hpw ↦ (hpw.isGlobalMarkov_of_pos hp).isLocalMarkov, IsLocalMarkov.isPairwiseMarkov⟩

end PositiveEquivalence

end SeparationAndMarkov

section HammersleyClifford

variable {V : Type*}

/-- A finite subset `C : Finset V` is a **clique** of `G` if every pair of distinct vertices in
`C` is adjacent in `G`. -/
def IsClique (G : SimpleGraph V) (C : Finset V) : Prop :=
  ∀ u ∈ C, ∀ v ∈ C, u ≠ v → G.Adj u v

variable [Fintype V] [DecidableEq V]

/-- **Gibbs Factorization** over an undirected graph `G` (Wasserman, Section 18.3):
there exist strictly positive potentials `ψ C` depending only on `C` (and identically `1` when
`C` is not a clique of `G`) such that `p x = ∏ C, ψ C x`. -/
def GibbsFactorizes {X : V → Type*} (G : SimpleGraph V) (p : (∀ v, X v) → ℝ≥0) : Prop :=
  ∃ ψ : Finset V → (∀ v, X v) → ℝ≥0,
    (∀ C, DependsOn (ψ C) (C : Set V)) ∧
    (∀ C, ¬ IsClique G C → ∀ x, ψ C x = 1) ∧
    (∀ C x, 0 < ψ C x) ∧
    (∀ x, p x = ∏ C : Finset V, ψ C x)

omit [DecidableEq V] in
theorem GibbsFactorizes.pos {X : V → Type*} {G : SimpleGraph V} {p : (∀ v, X v) → ℝ≥0}
    (hg : GibbsFactorizes G p) : ∀ x, 0 < p x := by
  obtain ⟨ψ, -, -, hpos, hprod⟩ := hg
  intro x
  rw [hprod x]
  exact Finset.prod_pos fun C _ ↦ hpos C x

section PartitionFactorization

variable {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]

private def combineAssign (A B : Finset V) (y₁ y₂ x : ∀ v, X v) : ∀ v, X v :=
  fun v ↦ if v ∈ A then y₁ v else if v ∈ B then y₂ v else x v

private lemma margin_eq_sum_prod_of_factorization {p g h : (∀ v, X v) → ℝ≥0}
    {A B S : Finset V} (hAB : Disjoint A B) (hAS : Disjoint A S) (hBS : Disjoint B S)
    (hU : A ∪ B ∪ S = univ)
    (hg : DependsOn g ((A ∪ S : Finset V) : Set V))
    (hh : DependsOn h ((B ∪ S : Finset V) : Set V))
    (hp : ∀ x, p x = g x * h x) :
    CondIndep p A B S := by
  rw [condIndep_iff]
  intro x'
  let F₁ : Finset (∀ v, X v) := univ.filter fun y ↦ ∀ v ∈ B ∪ S, y v = x' v
  let F₂ : Finset (∀ v, X v) := univ.filter fun y ↦ ∀ v ∈ A ∪ S, y v = x' v
  let F : Finset (∀ v, X v) := univ.filter fun y ↦ ∀ v ∈ S, y v = x' v
  have hB : margin p (B ∪ S) x' = (∑ y₁ ∈ F₁, g y₁) * h x' := by
    rw [margin_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y₁ hy₁ ↦ ?_
    rw [hp y₁, hh fun v hv ↦ (mem_filter.1 hy₁).2 v (Finset.mem_coe.1 hv)]
  have hA : margin p (A ∪ S) x' = g x' * ∑ y₂ ∈ F₂, h y₂ := by
    rw [margin_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y₂ hy₂ ↦ ?_
    rw [hp y₂, hg fun v hv ↦ (mem_filter.1 hy₂).2 v (Finset.mem_coe.1 hv)]
  have hABU : margin p (A ∪ B ∪ S) x' = g x' * h x' := by
    rw [hU, margin_univ, hp x']
  have hS : margin p S x' = (∑ y₁ ∈ F₁, g y₁) * ∑ y₂ ∈ F₂, h y₂ := by
    rw [margin_def, Finset.sum_mul_sum]
    change ∑ y ∈ F, p y = ∑ y₁ ∈ F₁, ∑ y₂ ∈ F₂, g y₁ * h y₂
    rw [← Finset.sum_product']
    refine Finset.sum_bij
      (fun y _ ↦ (fun v ↦ if v ∈ A then y v else x' v,
        fun v ↦ if v ∈ B then y v else x' v))
      ?_ ?_ ?_ ?_
    · intro y hy
      have hyS : ∀ v ∈ S, y v = x' v := (mem_filter.1 hy).2
      rw [mem_product]
      refine ⟨mem_filter.2 ⟨mem_univ _, fun v hv ↦ ?_⟩,
        mem_filter.2 ⟨mem_univ _, fun v hv ↦ ?_⟩⟩
      · have hvA : v ∉ A := by
          rcases mem_union.1 hv with hvB | hvS
          · exact disjoint_right.1 hAB hvB
          · exact disjoint_right.1 hAS hvS
        simp [hvA]
      · have hvB : v ∉ B := by
          rcases mem_union.1 hv with hvA | hvS
          · exact disjoint_left.1 hAB hvA
          · exact disjoint_right.1 hBS hvS
        simp [hvB]
    · intro y hy y' hy' heq
      have hyS : ∀ v ∈ S, y v = x' v := (mem_filter.1 hy).2
      have hy'S : ∀ v ∈ S, y' v = x' v := (mem_filter.1 hy').2
      ext v
      have hvU : v ∈ A ∪ B ∪ S := hU ▸ mem_univ v
      rcases mem_union.1 hvU with hvAB | hvS
      · rcases mem_union.1 hvAB with hvA | hvB
        · have := congrArg (fun p : (∀ w, X w) × (∀ w, X w) ↦ p.1 v) heq
          simpa [hvA] using this
        · have := congrArg (fun p : (∀ w, X w) × (∀ w, X w) ↦ p.2 v) heq
          simpa [hvB] using this
      · exact (hyS v hvS).trans (hy'S v hvS).symm
    · rintro ⟨y₁, y₂⟩ hp12
      rw [mem_product] at hp12
      rcases hp12 with ⟨hy₁, hy₂⟩
      have hy₁BS := (mem_filter.1 hy₁).2
      have hy₂AS := (mem_filter.1 hy₂).2
      refine ⟨combineAssign A B y₁ y₂ x', ?_, ?_⟩
      · refine mem_filter.2 ⟨mem_univ _, fun v hvS ↦ ?_⟩
        have hvA : v ∉ A := disjoint_right.1 hAS hvS
        have hvB : v ∉ B := disjoint_right.1 hBS hvS
        simp [combineAssign, hvA, hvB]
      · refine Prod.ext (funext fun v ↦ ?_) (funext fun v ↦ ?_)
        · by_cases hvA : v ∈ A
          · simp [combineAssign, hvA]
          · simp only [hvA, ↓reduceIte]
            have hvU : v ∈ A ∪ B ∪ S := hU ▸ mem_univ v
            have hvBS : v ∈ B ∪ S := by
              rcases mem_union.1 hvU with hvAB | hvS
              · rcases mem_union.1 hvAB with h | hvB
                · exact absurd h hvA
                · exact mem_union_left S hvB
              · exact mem_union_right B hvS
            exact (hy₁BS v hvBS).symm
        · by_cases hvB : v ∈ B
          · have hvA : v ∉ A := disjoint_right.1 hAB hvB
            simp [combineAssign, hvA, hvB]
          · simp only [hvB, ↓reduceIte]
            have hvU : v ∈ A ∪ B ∪ S := hU ▸ mem_univ v
            have hvAS : v ∈ A ∪ S := by
              rcases mem_union.1 hvU with hvAB | hvS
              · rcases mem_union.1 hvAB with hvA | h
                · exact mem_union_left S hvA
                · exact absurd h hvB
              · exact mem_union_right A hvS
            exact (hy₂AS v hvAS).symm
    · intro y hy
      have hyS : ∀ v ∈ S, y v = x' v := (mem_filter.1 hy).2
      rw [hp y]
      have hg_eq : g y = g (fun v ↦ if v ∈ A then y v else x' v) := by
        refine hg fun v hv ↦ ?_
        rcases mem_union.1 (Finset.mem_coe.1 hv) with hvA | hvS
        · simp [hvA]
        · have hvA : v ∉ A := disjoint_right.1 hAS hvS
          simp [hvA, hyS v hvS]
      have hh_eq : h y = h (fun v ↦ if v ∈ B then y v else x' v) := by
        refine hh fun v hv ↦ ?_
        rcases mem_union.1 (Finset.mem_coe.1 hv) with hvB | hvS
        · simp [hvB]
        · have hvB : v ∉ B := disjoint_right.1 hBS hvS
          simp [hvB, hyS v hvS]
      rw [hg_eq, hh_eq]
  rw [hS, hABU, hA, hB]
  ring

/-- Every law that Gibbs-factorizes over `G` satisfies the pairwise Markov property. -/
theorem GibbsFactorizes.isPairwiseMarkov {G : SimpleGraph V} {p : (∀ v, X v) → ℝ≥0}
    (hg : GibbsFactorizes G p) : IsPairwiseMarkov G p := by
  obtain ⟨ψ, hdep, hnonclique, -, hprod⟩ := hg
  intro u v huv hnadj
  let g : (∀ w, X w) → ℝ≥0 :=
    fun y ↦ ∏ C ∈ univ.filter (fun C : Finset V ↦ u ∈ C), ψ C y
  let h : (∀ w, X w) → ℝ≥0 :=
    fun y ↦ ∏ C ∈ univ.filter (fun C : Finset V ↦ u ∉ C), ψ C y
  have hgp : ∀ y, p y = g y * h y := fun y ↦ by
    rw [hprod y]
    exact (Finset.prod_filter_mul_prod_filter_not (univ : Finset (Finset V))
      (fun C ↦ u ∈ C) (fun C ↦ ψ C y)).symm
  have hdep_g : DependsOn g (({u} ∪ (univ \ {u, v}) : Finset V) : Set V) := by
    intro y y' hy
    refine Finset.prod_congr rfl fun C hC ↦ ?_
    have huC : u ∈ C := (mem_filter.1 hC).2
    by_cases hclique : IsClique G C
    · have hvC : v ∉ C := fun hvC ↦ hnadj (hclique u huC v hvC huv)
      refine hdep C fun w hwC ↦ hy w ?_
      have hwv : w ≠ v := fun heq ↦ hvC (heq ▸ hwC)
      by_cases hwu : w = u <;> simp [hwu, hwv]
    · rw [hnonclique C hclique y, hnonclique C hclique y']
  have hdep_h : DependsOn h (({v} ∪ (univ \ {u, v}) : Finset V) : Set V) := by
    intro y y' hy
    refine Finset.prod_congr rfl fun C hC ↦ ?_
    have huC : u ∉ C := (mem_filter.1 hC).2
    refine hdep C fun w hwC ↦ hy w ?_
    have hwu : w ≠ u := fun heq ↦ huC (heq ▸ hwC)
    by_cases hwv : w = v <;> simp [hwu, hwv]
  refine margin_eq_sum_prod_of_factorization
    (disjoint_singleton.2 huv)
    (disjoint_singleton_left.2 (by simp))
    (disjoint_singleton_left.2 (by simp))
    ?_ hdep_g hdep_h hgp
  ext w
  simp only [mem_union, mem_singleton, mem_sdiff, mem_univ, true_and, mem_insert, not_or,
    iff_true]
  tauto

/-- Every law that Gibbs-factorizes over `G` satisfies the global Markov property. -/
theorem GibbsFactorizes.isGlobalMarkov {G : SimpleGraph V} {p : (∀ v, X v) → ℝ≥0}
    (hg : GibbsFactorizes G p) : IsGlobalMarkov G p :=
  hg.isPairwiseMarkov.isGlobalMarkov_of_pos hg.pos

end PartitionFactorization

section Mobius

variable {X : V → Type*}

/-- Override `x₀` with `x` on the vertex subset `B`: equals `x v` for `v ∈ B` and `x₀ v`
outside `B`. -/
def override (x₀ : ∀ v, X v) (B : Finset V) (x : ∀ v, X v) : ∀ v, X v :=
  fun v ↦ if v ∈ B then x v else x₀ v

/-- Alternating-sign Möbius interaction potential `U_A(x)` for a law `p` relative to baseline
configuration `x₀`. -/
noncomputable def mobiusPotential (p : (∀ v, X v) → ℝ≥0) (x₀ : ∀ v, X v) (A : Finset V)
    (x : ∀ v, X v) : ℝ :=
  ∑ B ∈ A.powerset, (-1 : ℝ) ^ (A \ B).card * Real.log (p (override x₀ B x))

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

private lemma sum_mobiusPotential_eq_log (p : (∀ v, X v) → ℝ≥0) (x₀ x : ∀ v, X v) :
    ∑ A : Finset V, mobiusPotential p x₀ A x = Real.log (p x) := by
  simp only [mobiusPotential]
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
        simp only [mem_sdiff, mem_union]
        constructor
        · rintro ⟨hvB | hvD, hv⟩
          · exact absurd hvB hv
          · exact hvD
        · intro hvD
          exact ⟨Or.inr hvD, (mem_sdiff.1 (hDB hvD)).2⟩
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

omit [Fintype V] in
private lemma dependsOn_mobiusPotential
    (p : (∀ v, X v) → ℝ≥0) (x₀ : ∀ v, X v) (A : Finset V) :
    DependsOn (mobiusPotential p x₀ A) (A : Set V) := by
  intro x x' h
  refine Finset.sum_congr rfl fun B hB ↦ ?_
  have hBA : B ⊆ A := mem_powerset.1 hB
  have hov : override x₀ B x = override x₀ B x' := by
    ext v
    by_cases hv : v ∈ B
    · simp [override, hv, h v (hBA hv)]
    · simp [override, hv]
  rw [hov]

private lemma cross_ratio_log_zero_of_pairwiseMarkov
    [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    {G : SimpleGraph V} {p : (∀ v, X v) → ℝ≥0} (hp : ∀ x, 0 < p x)
    (hpw : IsPairwiseMarkov G p) {u v : V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v)
    (y x : ∀ v, X v) :
    Real.log (p (Function.update (Function.update y u (x u)) v (x v))) -
      Real.log (p (Function.update y u (x u))) -
      Real.log (p (Function.update y v (x v))) +
      Real.log (p y) = 0 := by
  let z₁₁ := Function.update (Function.update y u (x u)) v (x v)
  let z₁₀ := Function.update y u (x u)
  let z₀₁ := Function.update y v (x v)
  let z₀₀ := y
  let S : Finset V := univ \ {u, v}
  have hcond := condIndep_iff.1 (hpw u v huv hnadj)
  have hS_union_uv : {u} ∪ {v} ∪ S = univ := by
    ext w
    simp only [S, mem_union, mem_singleton, mem_sdiff, mem_univ, true_and, mem_insert, not_or,
      iff_true]
    tauto
  have hS_agree : ∀ z ∈ ({z₁₁, z₁₀, z₀₁, z₀₀} : Finset (∀ w, X w)),
      margin p S z = margin p S z₀₀ := by
    intro z hz
    refine dependsOn_margin fun w hw ↦ ?_
    have hw_not := (mem_sdiff.1 hw).2
    simp only [mem_insert, mem_singleton, not_or] at hw_not
    obtain ⟨hwu, hwv⟩ := hw_not
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> simp [z₁₁, z₁₀, z₀₁, z₀₀, hwu, hwv]
  have hmS₁₁ : margin p S z₁₁ = margin p S z₀₀ := hS_agree z₁₁ (by simp)
  have hmS₁₀ : margin p S z₁₀ = margin p S z₀₀ := hS_agree z₁₀ (by simp)
  have hmS₀₁ : margin p S z₀₁ = margin p S z₀₀ := hS_agree z₀₁ (by simp)
  have hmu_eq : margin p ({u} ∪ S) z₁₁ = margin p ({u} ∪ S) z₁₀ := by
    refine dependsOn_margin fun w hw ↦ ?_
    have hwv : w ≠ v := by
      rcases mem_union.1 hw with hwu | hwS
      · rw [mem_singleton.1 hwu]
        exact huv
      · have hw_not := (mem_sdiff.1 hwS).2
        simp only [mem_insert, mem_singleton, not_or] at hw_not
        exact hw_not.2
    simp [z₁₁, z₁₀, hwv]
  have hmu_eq' : margin p ({u} ∪ S) z₀₁ = margin p ({u} ∪ S) z₀₀ := by
    refine dependsOn_margin fun w hw ↦ ?_
    have hwv : w ≠ v := by
      rcases mem_union.1 hw with hwu | hwS
      · rw [mem_singleton.1 hwu]
        exact huv
      · have hw_not := (mem_sdiff.1 hwS).2
        simp only [mem_insert, mem_singleton, not_or] at hw_not
        exact hw_not.2
    simp [z₀₁, z₀₀, hwv]
  have hmv_eq : margin p ({v} ∪ S) z₁₁ = margin p ({v} ∪ S) z₀₁ := by
    refine dependsOn_margin fun w hw ↦ ?_
    have hwu : w ≠ u := by
      rcases mem_union.1 hw with hwv | hwS
      · rw [mem_singleton.1 hwv]
        exact huv.symm
      · have hw_not := (mem_sdiff.1 hwS).2
        simp only [mem_insert, mem_singleton, not_or] at hw_not
        exact hw_not.1
    by_cases hwv : w = v
    · subst hwv; simp [z₁₁, z₀₁]
    · simp [z₁₁, z₀₁, hwu, hwv]
  have hmv_eq' : margin p ({v} ∪ S) z₁₀ = margin p ({v} ∪ S) z₀₀ := by
    refine dependsOn_margin fun w hw ↦ ?_
    have hwu : w ≠ u := by
      rcases mem_union.1 hw with hwv | hwS
      · rw [mem_singleton.1 hwv]
        exact huv.symm
      · have hw_not := (mem_sdiff.1 hwS).2
        simp only [mem_insert, mem_singleton, not_or] at hw_not
        exact hw_not.1
    simp [z₁₀, z₀₀, hwu]
  have hc11 := hcond z₁₁
  have hc10 := hcond z₁₀
  have hc01 := hcond z₀₁
  have hc00 := hcond z₀₀
  rw [hS_union_uv, margin_univ] at hc11 hc10 hc01 hc00
  change margin p S z₁₁ * p z₁₁ =
      margin p ({u} ∪ S) z₁₁ * margin p ({v} ∪ S) z₁₁ at hc11
  change margin p S z₁₀ * p z₁₀ =
      margin p ({u} ∪ S) z₁₀ * margin p ({v} ∪ S) z₁₀ at hc10
  change margin p S z₀₁ * p z₀₁ =
      margin p ({u} ∪ S) z₀₁ * margin p ({v} ∪ S) z₀₁ at hc01
  change margin p S z₀₀ * p z₀₀ =
      margin p ({u} ∪ S) z₀₀ * margin p ({v} ∪ S) z₀₀ at hc00
  rw [hmS₁₁] at hc11
  rw [hmS₁₀] at hc10
  rw [hmS₀₁] at hc01
  have hmS_pos : 0 < margin p S z₀₀ := (hp z₀₀).trans_le le_margin
  have hmul : (margin p S z₀₀ * p z₁₁) * (margin p S z₀₀ * p z₀₀) =
      (margin p S z₀₀ * p z₁₀) * (margin p S z₀₀ * p z₀₁) := by
    rw [hc11, hc00, hc10, hc01, hmu_eq, hmu_eq', hmv_eq, hmv_eq']
    ring
  have hp_eq : p z₁₁ * p z₀₀ = p z₁₀ * p z₀₁ := by
    have h1 : (margin p S z₀₀ * margin p S z₀₀) * (p z₁₁ * p z₀₀) =
        (margin p S z₀₀ * margin p S z₀₀) * (p z₁₀ * p z₀₁) := by
      calc (margin p S z₀₀ * margin p S z₀₀) * (p z₁₁ * p z₀₀)
          = (margin p S z₀₀ * p z₁₁) * (margin p S z₀₀ * p z₀₀) := by ring
        _ = (margin p S z₀₀ * p z₁₀) * (margin p S z₀₀ * p z₀₁) := hmul
        _ = (margin p S z₀₀ * margin p S z₀₀) * (p z₁₀ * p z₀₁) := by ring
    exact mul_left_cancel₀ (mul_ne_zero hmS_pos.ne' hmS_pos.ne') h1
  have hp_eq_real :
      (p z₁₁ : ℝ) * (p z₀₀ : ℝ) = (p z₁₀ : ℝ) * (p z₀₁ : ℝ) := by
    exact_mod_cast hp_eq
  have hlog :
      Real.log ((p z₁₁ : ℝ) * (p z₀₀ : ℝ)) =
        Real.log ((p z₁₀ : ℝ) * (p z₀₁ : ℝ)) :=
    congrArg Real.log hp_eq_real
  rw [Real.log_mul (by exact_mod_cast (hp z₁₁).ne') (by exact_mod_cast (hp z₀₀).ne'),
    Real.log_mul (by exact_mod_cast (hp z₁₀).ne') (by exact_mod_cast (hp z₀₁).ne')] at hlog
  change Real.log (p z₁₁) - Real.log (p z₁₀) -
      Real.log (p z₀₁) + Real.log (p z₀₀) = 0
  linarith

private lemma mobiusPotential_eq_zero_of_not_isClique [∀ v, Fintype (X v)]
    [∀ v, DecidableEq (X v)] {G : SimpleGraph V} {p : (∀ v, X v) → ℝ≥0}
    (hp : ∀ x, 0 < p x) (hpw : IsPairwiseMarkov G p) (x₀ : ∀ v, X v)
    {A : Finset V} (hA : ¬ IsClique G A)
    (x : ∀ v, X v) : mobiusPotential p x₀ A x = 0 := by
  simp only [IsClique, not_forall] at hA
  obtain ⟨u, huA, v, hvA, huv, hnadj⟩ := hA
  let A' : Finset V := A \ {u, v}
  have huA' : u ∉ A' := by simp [A']
  have hvA' : v ∉ A' := by simp [A']
  have hpart : A.powerset =
      (A'.powerset.biUnion fun D ↦ {D, insert u D, insert v D, insert u (insert v D)}) := by
    ext B
    simp only [mem_powerset, mem_biUnion, mem_insert, mem_singleton]
    constructor
    · intro hBA
      refine ⟨B ∩ A', inter_subset_right, ?_⟩
      by_cases huB : u ∈ B <;> by_cases hvB : v ∈ B
      · right; right; right
        ext w
        simp only [mem_insert, mem_inter, A', mem_sdiff, mem_singleton]
        constructor
        · intro hw
          by_cases hwu : w = u
          · exact Or.inl hwu
          · by_cases hwv : w = v
            · exact Or.inr (Or.inl hwv)
            · exact Or.inr (Or.inr
                ⟨hw, hBA hw, fun h ↦ by rcases h with rfl | rfl <;> contradiction⟩)
        · rintro (rfl | rfl | ⟨hwB, -⟩) <;> assumption
      · right; left
        ext w
        simp only [mem_insert, mem_inter, A', mem_sdiff, mem_singleton]
        constructor
        · intro hw
          by_cases hwu : w = u
          · exact Or.inl hwu
          · have hwv : w ≠ v := fun h ↦ hvB (h ▸ hw)
            exact Or.inr ⟨hw, hBA hw, fun h ↦ by rcases h with rfl | rfl <;> contradiction⟩
        · rintro (rfl | ⟨hwB, -⟩) <;> assumption
      · right; right; left
        ext w
        simp only [mem_insert, mem_inter, A', mem_sdiff, mem_singleton]
        constructor
        · intro hw
          by_cases hwv : w = v
          · exact Or.inl hwv
          · have hwu : w ≠ u := fun h ↦ huB (h ▸ hw)
            exact Or.inr ⟨hw, hBA hw, fun h ↦ by rcases h with rfl | rfl <;> contradiction⟩
        · rintro (rfl | ⟨hwB, -⟩) <;> assumption
      · left
        ext w
        simp only [mem_inter, A', mem_sdiff]
        constructor
        · intro hw
          have hwu : w ≠ u := fun h ↦ huB (h ▸ hw)
          have hwv : w ≠ v := fun h ↦ hvB (h ▸ hw)
          exact ⟨hw, hBA hw, fun h ↦ by
            simp only [mem_insert, mem_singleton] at h
            rcases h with rfl | rfl <;> contradiction⟩
        · exact And.left
    · rintro ⟨D, hDA', h | h | h | h⟩ <;> rw [h]
      · exact hDA'.trans sdiff_subset
      · exact insert_subset_iff.2 ⟨huA, hDA'.trans sdiff_subset⟩
      · exact insert_subset_iff.2 ⟨hvA, hDA'.trans sdiff_subset⟩
      · exact insert_subset_iff.2 ⟨huA, insert_subset_iff.2 ⟨hvA, hDA'.trans sdiff_subset⟩⟩
  have hdisj_bi : (A'.powerset : Set (Finset V)).PairwiseDisjoint
      (fun D ↦ ({D, insert u D, insert v D, insert u (insert v D)} : Finset (Finset V))) := by
    intro D₁ hD₁ D₂ hD₂ hne
    change Disjoint
      ({D₁, insert u D₁, insert v D₁, insert u (insert v D₁)} : Finset (Finset V))
      {D₂, insert u D₂, insert v D₂, insert u (insert v D₂)}
    rw [Finset.disjoint_left]
    intro B hB₁ hB₂
    have hD₁' : D₁ ⊆ A' := mem_powerset.1 hD₁
    have hD₂' : D₂ ⊆ A' := mem_powerset.1 hD₂
    have h1 : B ∩ A' = D₁ := by
      simp only [mem_insert, mem_singleton] at hB₁
      rcases hB₁ with h | h | h | h
      · rw [h]; exact inter_eq_left.2 hD₁'
      · rw [h]; ext w; simp only [mem_inter, mem_insert]; constructor
        · rintro ⟨rfl | hw, hwA'⟩
          · exact absurd hwA' huA'
          · exact hw
        · intro hw; exact ⟨Or.inr hw, hD₁' hw⟩
      · rw [h]; ext w; simp only [mem_inter, mem_insert]; constructor
        · rintro ⟨rfl | hw, hwA'⟩
          · exact absurd hwA' hvA'
          · exact hw
        · intro hw; exact ⟨Or.inr hw, hD₁' hw⟩
      · rw [h]; ext w; simp only [mem_inter, mem_insert]; constructor
        · rintro ⟨rfl | rfl | hw, hwA'⟩
          · exact absurd hwA' huA'
          · exact absurd hwA' hvA'
          · exact hw
        · intro hw; exact ⟨Or.inr (Or.inr hw), hD₁' hw⟩
    have h2 : B ∩ A' = D₂ := by
      simp only [mem_insert, mem_singleton] at hB₂
      rcases hB₂ with h | h | h | h
      · rw [h]; exact inter_eq_left.2 hD₂'
      · rw [h]; ext w; simp only [mem_inter, mem_insert]; constructor
        · rintro ⟨rfl | hw, hwA'⟩
          · exact absurd hwA' huA'
          · exact hw
        · intro hw; exact ⟨Or.inr hw, hD₂' hw⟩
      · rw [h]; ext w; simp only [mem_inter, mem_insert]; constructor
        · rintro ⟨rfl | hw, hwA'⟩
          · exact absurd hwA' hvA'
          · exact hw
        · intro hw; exact ⟨Or.inr hw, hD₂' hw⟩
      · rw [h]; ext w; simp only [mem_inter, mem_insert]; constructor
        · rintro ⟨rfl | rfl | hw, hwA'⟩
          · exact absurd hwA' huA'
          · exact absurd hwA' hvA'
          · exact hw
        · intro hw; exact ⟨Or.inr (Or.inr hw), hD₂' hw⟩
    exact hne (h1.symm.trans h2)
  rw [mobiusPotential, hpart, sum_biUnion hdisj_bi]
  refine Finset.sum_eq_zero fun D hD ↦ ?_
  have hDA' : D ⊆ A' := mem_powerset.1 hD
  have huD : u ∉ D := fun h ↦ huA' (hDA' h)
  have hvD : v ∉ D := fun h ↦ hvA' (hDA' h)
  have hne1 : D ≠ insert u D := fun h ↦ huD (h ▸ mem_insert_self u D)
  have hne2 : D ≠ insert v D := fun h ↦ hvD (h ▸ mem_insert_self v D)
  have hne3 : D ≠ insert u (insert v D) := fun h ↦ huD (h ▸ mem_insert_self u _)
  have hne4 : insert u D ≠ insert v D := fun h ↦
    huD (by have := h ▸ mem_insert_self u D; simpa [huv] using this)
  have hne5 : insert u D ≠ insert u (insert v D) := fun h ↦
    hvD (by
      have hm : v ∈ insert u D := h ▸ mem_insert_of_mem (mem_insert_self v D)
      simpa [huv.symm] using hm)
  have hne6 : insert v D ≠ insert u (insert v D) := fun h ↦
    huD (by
      have hm : u ∈ insert v D := h ▸ mem_insert_self u _
      simpa [huv] using hm)
  rw [sum_insert (by simp [hne1, hne2, hne3]), sum_insert (by simp [hne4, hne5]),
    sum_insert (by simp [hne6]), sum_singleton]
  have hc11 : (A \ insert u (insert v D)).card = (A' \ D).card := by
    have heq : A \ insert u (insert v D) = A' \ D := by
      ext w
      simp only [A', mem_sdiff, mem_insert, mem_singleton]
      tauto
    rw [heq]
  have hc10 : (A \ insert u D).card = (A' \ D).card + 1 := by
    have heq : A \ insert u D = insert v (A' \ D) := by
      ext w
      simp only [A', mem_sdiff, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hwA, hwuD⟩
        by_cases hwv : w = v
        · exact Or.inl hwv
        · refine Or.inr ⟨⟨hwA, fun h ↦ ?_⟩, fun hwD ↦ hwuD (Or.inr hwD)⟩
          rcases h with rfl | rfl
          · exact hwuD (Or.inl rfl)
          · exact hwv rfl
      · rintro (rfl | ⟨⟨hwA, hwuv⟩, hwD⟩)
        · exact ⟨hvA, by simp [huv.symm, hvD]⟩
        · exact ⟨hwA, not_or.2 ⟨fun h ↦ hwuv (Or.inl h), hwD⟩⟩
    have hvnot : v ∉ A' \ D := fun h ↦ hvA' (mem_sdiff.1 h).1
    rw [heq, card_insert_of_notMem hvnot]
  have hc01 : (A \ insert v D).card = (A' \ D).card + 1 := by
    have heq : A \ insert v D = insert u (A' \ D) := by
      ext w
      simp only [A', mem_sdiff, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hwA, hwvD⟩
        by_cases hwu : w = u
        · exact Or.inl hwu
        · refine Or.inr ⟨⟨hwA, fun h ↦ ?_⟩, fun hwD ↦ hwvD (Or.inr hwD)⟩
          rcases h with rfl | rfl
          · exact hwu rfl
          · exact hwvD (Or.inl rfl)
      · rintro (rfl | ⟨⟨hwA, hwuv⟩, hwD⟩)
        · exact ⟨huA, by simp [huv, huD]⟩
        · exact ⟨hwA, not_or.2 ⟨fun h ↦ hwuv (Or.inr h), hwD⟩⟩
    have hunot : u ∉ A' \ D := fun h ↦ huA' (mem_sdiff.1 h).1
    rw [heq, card_insert_of_notMem hunot]
  have hc00 : (A \ D).card = (A' \ D).card + 2 := by
    have heq : A \ D = insert u (insert v (A' \ D)) := by
      ext w
      simp only [A', mem_sdiff, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hwA, hwD⟩
        by_cases hwu : w = u
        · exact Or.inl hwu
        · by_cases hwv : w = v
          · exact Or.inr (Or.inl hwv)
          · exact Or.inr (Or.inr
              ⟨⟨hwA, fun h ↦ by rcases h with rfl | rfl <;> contradiction⟩, hwD⟩)
      · rintro (rfl | rfl | ⟨⟨hwA, -⟩, hwD⟩)
        · exact ⟨huA, huD⟩
        · exact ⟨hvA, hvD⟩
        · exact ⟨hwA, hwD⟩
    have hunot : u ∉ insert v (A' \ D) := by simp [huv, huA']
    have hvnot : v ∉ A' \ D := fun h ↦ hvA' (mem_sdiff.1 h).1
    rw [heq, card_insert_of_notMem hunot, card_insert_of_notMem hvnot]
  have ho10 : override x₀ (insert u D) x = Function.update (override x₀ D x) u (x u) := by
    ext w
    by_cases hwu : w = u
    · subst hwu; simp [override]
    · simp [override, hwu]
  have ho01 : override x₀ (insert v D) x = Function.update (override x₀ D x) v (x v) := by
    ext w
    by_cases hwv : w = v
    · subst hwv; simp [override]
    · simp [override, hwv]
  have ho11 : override x₀ (insert u (insert v D)) x =
      Function.update (Function.update (override x₀ D x) u (x u)) v (x v) := by
    ext w
    by_cases hwv : w = v
    · subst hwv; simp [override, huv.symm]
    · by_cases hwu : w = u
      · subst hwu; simp [override, huv]
      · simp [override, hwu, hwv]
  rw [hc11, hc10, hc01, hc00, ho11, ho10, ho01]
  have hcross := cross_ratio_log_zero_of_pairwiseMarkov hp hpw huv hnadj (override x₀ D x) x
  have hpow1 : (-1 : ℝ) ^ ((A' \ D).card + 1) = - ((-1 : ℝ) ^ (A' \ D).card) := by
    rw [pow_succ, mul_neg_one]
  have hpow2 : (-1 : ℝ) ^ ((A' \ D).card + 2) = (-1 : ℝ) ^ (A' \ D).card := by
    rw [pow_succ, pow_succ, mul_neg_one, mul_neg_one, neg_neg]
  rw [hpow1, hpow2]
  linear_combination ((-1 : ℝ) ^ (A' \ D).card) * hcross

/-- **Pairwise Markov Implies Gibbs Factorization** (half of Hammersley–Clifford):
every strictly positive pairwise Markov law admits a positive clique-potential factorization. -/
theorem IsPairwiseMarkov.gibbsFactorizes_of_pos [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    [∀ v, Nonempty (X v)] {G : SimpleGraph V} {p : (∀ v, X v) → ℝ≥0}
    (hp : ∀ x, 0 < p x) (hpw : IsPairwiseMarkov G p) : GibbsFactorizes G p := by
  classical
  let x₀ : ∀ v, X v := fun v ↦ Classical.arbitrary (X v)
  let ψ : Finset V → (∀ v, X v) → ℝ≥0 := fun C x ↦
    Real.toNNReal (Real.exp (if IsClique G C then mobiusPotential p x₀ C x else 0))
  refine ⟨ψ, ?_, ?_, ?_, ?_⟩
  · intro C x x' hxx'
    apply NNReal.coe_injective
    dsimp only [ψ]
    rw [Real.coe_toNNReal _ (Real.exp_pos _).le, Real.coe_toNNReal _ (Real.exp_pos _).le]
    split_ifs
    · exact congrArg Real.exp (dependsOn_mobiusPotential p x₀ C hxx')
    · rfl
  · intro C hC x
    apply NNReal.coe_injective
    dsimp only [ψ]
    rw [Real.coe_toNNReal _ (Real.exp_pos _).le, ite_eq_right_iff.2 fun h ↦ absurd h hC,
      Real.exp_zero, NNReal.coe_one]
  · intro C x
    exact Real.toNNReal_pos.2 (Real.exp_pos _)
  · intro x
    apply NNReal.coe_injective
    rw [NNReal.coe_prod]
    have hterm : ∀ C : Finset V,
        (ψ C x : ℝ) = Real.exp (mobiusPotential p x₀ C x) := by
      intro C
      dsimp only [ψ]
      rw [Real.coe_toNNReal _ (Real.exp_pos _).le]
      split_ifs with hC
      · rfl
      · rw [mobiusPotential_eq_zero_of_not_isClique hp hpw x₀ hC x]
    simp_rw [hterm, ← Real.exp_sum, sum_mobiusPotential_eq_log]
    exact (Real.exp_log (NNReal.coe_pos.2 (hp x))).symm

/-- **Hammersley–Clifford Theorem** (Wasserman, Theorem 18.4 / Section 18.3):
for a strictly positive finite law `p` on an undirected graph `G`, `p` Gibbs-factorizes over the
cliques of `G` if and only if `p` satisfies the pairwise Markov property. -/
theorem hammersley_clifford [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    [∀ v, Nonempty (X v)] {G : SimpleGraph V} {p : (∀ v, X v) → ℝ≥0}
    (hp : ∀ x, 0 < p x) : GibbsFactorizes G p ↔ IsPairwiseMarkov G p :=
  ⟨GibbsFactorizes.isPairwiseMarkov, IsPairwiseMarkov.gibbsFactorizes_of_pos hp⟩

/-- **Hammersley–Clifford Theorem (Global Markov Form)**:
for a strictly positive finite law `p` on `G`, `GibbsFactorizes G p ↔ IsGlobalMarkov G p`. -/
theorem gibbsFactorizes_iff_globalMarkov_of_pos [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    [∀ v, Nonempty (X v)] {G : SimpleGraph V} {p : (∀ v, X v) → ℝ≥0}
    (hp : ∀ x, 0 < p x) : GibbsFactorizes G p ↔ IsGlobalMarkov G p :=
  (hammersley_clifford hp).trans (pairwiseMarkov_iff_globalMarkov_of_pos hp)

/-- **Hammersley–Clifford Theorem (Local Markov Form)**:
for a strictly positive finite law `p` on `G`, `GibbsFactorizes G p ↔ IsLocalMarkov G p`. -/
theorem gibbsFactorizes_iff_localMarkov_of_pos [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    [∀ v, Nonempty (X v)] {G : SimpleGraph V} [∀ v, Fintype (G.neighborSet v)]
    {p : (∀ v, X v) → ℝ≥0} (hp : ∀ x, 0 < p x) :
    GibbsFactorizes G p ↔ IsLocalMarkov G p :=
  (hammersley_clifford hp).trans (pairwiseMarkov_iff_localMarkov_of_pos hp)

end Mobius

end HammersleyClifford

end AllOfStatistics.Ch18
