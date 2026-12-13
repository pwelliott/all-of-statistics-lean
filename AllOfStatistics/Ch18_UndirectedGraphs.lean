/-
Copyright (c) 2026 All of Statistics Formalization Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: All of Statistics Formalization Contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Independence.Conditional
public import TauCeti.Probability.GraphicalModel.CondIndep
public import TauCeti.Probability.GraphicalModel.Intersection
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Data.Finset.Card
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Chapter 18: Undirected Graphs

Formalization of undirected graphical models (Markov random fields), graph separation, the
pairwise/local/global Markov properties, their equivalence for strictly positive laws, and the
Hammersley–Clifford theorem from Chapter 18 of Larry Wasserman's *All of Statistics* — both for
finite discrete probability tables and for strictly positive measurable densities on general
`σ`-finite product measure spaces (including `ℝ^p` Gaussian graphical models and a bridge to
`ProbabilityTheory.CondIndepFun`).

## Main definitions

* `AllOfStatistics.Ch18.IsSeparated`: graph separation `S` separating `A` and `B` in `G` (every
  walk from `A` to `B` visits `S`).
* `AllOfStatistics.Ch18.IsPairwiseMarkov`, `AllOfStatistics.Ch18.IsLocalMarkov`,
  `AllOfStatistics.Ch18.IsGlobalMarkov`: Markov properties for finite discrete laws.
* `AllOfStatistics.Ch18.GibbsFactorizes` & `AllOfStatistics.Ch18.MeasurableGibbsFactorizes`:
  positive clique potential factorization `p x = ∏ C, ψ C x`.
* `AllOfStatistics.Ch18.densityMargin` & `AllOfStatistics.Ch18.DensityCondIndep`:
  marginalization and conditional independence of densities on general product measure spaces.
* `AllOfStatistics.Ch18.DensityIsPairwiseMarkov`, `AllOfStatistics.Ch18.DensityIsLocalMarkov`,
  `AllOfStatistics.Ch18.DensityIsGlobalMarkov`: Markov properties for continuous / general
  measurable densities.

## Main results

* `AllOfStatistics.Ch18.pairwiseMarkov_iff_globalMarkov_of_pos`,
  `AllOfStatistics.Ch18.densityPairwiseMarkov_iff_globalMarkov_of_pos`,
  `AllOfStatistics.Ch18.densityLocalMarkov_iff_globalMarkov_of_pos` (Wasserman, Theorems 18.1 &
  18.3): equivalence of pairwise, local, and global Markov properties for strictly positive laws
  (finite discrete tables and general product-measure densities).
* `AllOfStatistics.Ch18.hammersley_clifford` & `AllOfStatistics.Ch18.density_hammersley_clifford`
  (**Hammersley–Clifford Theorem**): for strictly positive laws (both finite discrete and general
  measurable densities), Gibbs clique factorization is equivalent to the pairwise/local/global
  Markov properties.
* `AllOfStatistics.Ch18.densityCondIndep_count_iff_condIndep`: finite counting-measure bridge.
* `AllOfStatistics.Ch18.densityCondIndep_imp_condIndepFun`: measure-theoretic
  `ProbabilityTheory.CondIndepFun` bridge for normalized density laws `(Measure.pi μ).withDensity`.
* `AllOfStatistics.Ch18.ggm_gibbsFactorizes_and_globalMarkov`: continuous `ℝ^p` Gaussian graphical
  model (`N(m, Ω⁻¹)` with `Ω u v = 0` on non-edges) satisfies Gibbs factorization & Global Markov.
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

omit [Fintype V] in
private lemma mobiusPotential_eq_zero_of_cross_ratio {G : SimpleGraph V} {p : (∀ v, X v) → ℝ≥0}
    (hcross : ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v → ∀ y x : ∀ v, X v,
      Real.log (p (Function.update (Function.update y u (x u)) v (x v))) -
        Real.log (p (Function.update y u (x u))) -
        Real.log (p (Function.update y v (x v))) +
        Real.log (p y) = 0)
    (x₀ : ∀ v, X v) {A : Finset V} (hA : ¬ IsClique G A)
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
  have hcross' := hcross huv hnadj (override x₀ D x) x
  have hpow1 : (-1 : ℝ) ^ ((A' \ D).card + 1) = - ((-1 : ℝ) ^ (A' \ D).card) := by
    rw [pow_succ, mul_neg_one]
  have hpow2 : (-1 : ℝ) ^ ((A' \ D).card + 2) = (-1 : ℝ) ^ (A' \ D).card := by
    rw [pow_succ, pow_succ, mul_neg_one, mul_neg_one, neg_neg]
  rw [hpow1, hpow2]
  linear_combination ((-1 : ℝ) ^ (A' \ D).card) * hcross'

private lemma mobiusPotential_eq_zero_of_not_isClique [∀ v, Fintype (X v)]
    [∀ v, DecidableEq (X v)] {G : SimpleGraph V} {p : (∀ v, X v) → ℝ≥0}
    (hp : ∀ x, 0 < p x) (hpw : IsPairwiseMarkov G p) (x₀ : ∀ v, X v)
    {A : Finset V} (hA : ¬ IsClique G A)
    (x : ∀ v, X v) : mobiusPotential p x₀ A x = 0 :=
  mobiusPotential_eq_zero_of_cross_ratio
    (fun _ _ huv hnadj y x' ↦ cross_ratio_log_zero_of_pairwiseMarkov hp hpw huv hnadj y x')
    x₀ hA x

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

section ContinuousDensityGraphicalModels

open MeasureTheory ProbabilityTheory
open scoped ENNReal

section MarginalsAndGraphoid

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {X : V → Type*} [∀ v, MeasurableSpace (X v)]

/-- Replace coordinates outside `S` of `x` with `y : ∀ v : {v : V // v ∉ S}, X v`. -/
def mergeOut (S : Finset V) (x : ∀ v, X v) (y : ∀ v : {v : V // v ∉ S}, X v) : ∀ v, X v :=
  fun v ↦ if hv : v ∈ S then x v else y ⟨v, hv⟩

/-- Replace coordinates inside `E` of `x` with `y : ∀ v : {v : V // v ∈ E}, X v`. -/
def mergeIn (E : Finset V) (x : ∀ v, X v) (y : ∀ v : {v : V // v ∈ E}, X v) : ∀ v, X v :=
  fun v ↦ if hv : v ∈ E then y ⟨v, hv⟩ else x v

omit [Fintype V] in
private lemma measurable_mergeOut (S : Finset V) :
    Measurable
      (fun p : (∀ v, X v) × (∀ v : {v : V // v ∉ S}, X v.val) ↦ mergeOut S p.fst p.snd) := by
  refine Measurable.of_eval fun v ↦ ?_
  by_cases hv : v ∈ S
  · simp only [mergeOut, hv, ↓reduceDIte]
    exact (measurable_pi_apply v).comp measurable_fst
  · simp only [mergeOut, hv, ↓reduceDIte]
    exact (measurable_pi_apply (⟨v, hv⟩ : {v : V // v ∉ S})).comp measurable_snd

omit [Fintype V] in
private lemma measurable_mergeIn (E : Finset V) (x : ∀ v, X v) :
    Measurable (fun y : ∀ v : {v : V // v ∈ E}, X v.val ↦ mergeIn E x y) := by
  refine Measurable.of_eval fun v ↦ ?_
  by_cases hv : v ∈ E
  · simp only [mergeIn, hv, ↓reduceDIte]
    exact measurable_pi_apply (⟨v, hv⟩ : {v : V // v ∈ E})
  · simp only [mergeIn, hv, ↓reduceDIte]
    exact measurable_const

omit [Fintype V] in
private lemma measurable_mergeOut_left (S : Finset V) (y : ∀ v : {v : V // v ∉ S}, X v.val) :
    Measurable (fun x : ∀ v, X v ↦ mergeOut S x y) :=
  (measurable_mergeOut S).comp (measurable_id.prodMk measurable_const)

omit [Fintype V] in
private lemma measurable_mergeOut_right (S : Finset V) (x : ∀ v, X v) :
    Measurable (fun y : ∀ v : {v : V // v ∉ S}, X v.val ↦ mergeOut S x y) :=
  (measurable_mergeOut S).comp (measurable_const.prodMk measurable_id)

/-- Marginal density on coordinate set `S` obtained by integrating out `V \ S` wrt `Measure.pi μ`.
-/
noncomputable def densityMargin (μ : ∀ v, Measure (X v)) (f : (∀ v, X v) → ℝ≥0)
    (S : Finset V) (x : ∀ v, X v) : ℝ≥0∞ :=
  ∫⁻ y : (∀ v : {v : V // v ∉ S}, X v.val), (f (mergeOut S x y) : ℝ≥0∞)
    ∂Measure.pi (fun v : {v : V // v ∉ S} ↦ μ v.val)

theorem measurable_densityMargin (μ : ∀ v, Measure (X v)) [∀ v, SigmaFinite (μ v)]
    {f : (∀ v, X v) → ℝ≥0} (hf : Measurable f) (S : Finset V) :
    Measurable (densityMargin μ f S) :=
  (measurable_coe_nnreal_ennreal.comp (hf.comp (measurable_mergeOut S))).lintegral_prod_right'

theorem dependsOn_densityMargin (μ : ∀ v, Measure (X v)) (f : (∀ v, X v) → ℝ≥0) (S : Finset V) :
    DependsOn (densityMargin μ f S) (S : Set V) := by
  intro x x' hxx'
  have hmerge : ∀ y, mergeOut S x y = mergeOut S x' y := fun y ↦ by
    ext v
    by_cases hv : v ∈ S
    · simp [mergeOut, hv, hxx' v (Finset.mem_coe.mpr hv)]
    · simp [mergeOut, hv]
  simp only [densityMargin, hmerge]

theorem densityMargin_univ (μ : ∀ v, Measure (X v)) [∀ v, SigmaFinite (μ v)]
    (f : (∀ v, X v) → ℝ≥0) (x : ∀ v, X v) :
    densityMargin μ f univ x = (f x : ℝ≥0∞) := by
  have heq : ∀ y : (∀ v : {v : V // v ∉ (univ : Finset V)}, X v.val),
      mergeOut univ x y = x := by
    intro y
    ext v
    simp [mergeOut]
  have hempty : (univ : Finset {v : V // v ∉ (univ : Finset V)}) = ∅ :=
    Finset.eq_empty_of_forall_notMem fun v _ ↦ v.property (mem_univ v.val)
  simp only [densityMargin, heq, lintegral_const, Measure.pi_univ, hempty, Finset.prod_empty,
    mul_one]

theorem densityMargin_pos (μ : ∀ v, Measure (X v)) [∀ v, SigmaFinite (μ v)]
    [∀ v, NeZero (μ v)] {f : (∀ v, X v) → ℝ≥0} (hf : Measurable f)
    (hpos : ∀ x, 0 < f x) (S : Finset V) (x : ∀ v, X v) :
    0 < densityMargin μ f S x := by
  rw [pos_iff_ne_zero]
  intro h0
  have hf' : Measurable
      (fun y : ∀ v : {v : V // v ∉ S}, X v.val ↦ (f (mergeOut S x y) : ℝ≥0∞)) :=
    measurable_coe_nnreal_ennreal.comp (hf.comp (measurable_mergeOut_right S x))
  rw [densityMargin, lintegral_eq_zero_iff hf'] at h0
  have hpi_ne0 : Measure.pi (fun v : {v : V // v ∉ S} ↦ μ v.val) Set.univ ≠ 0 := by
    rw [Measure.pi_univ, Finset.prod_ne_zero_iff]
    intro v _
    exact NeZero.ne (μ v.val) ∘ Measure.measure_univ_eq_zero.mp
  have hne : ∃ y, (f (mergeOut S x y) : ℝ≥0∞) = 0 := by
    by_contra! hall
    have h0' : ∀ᵐ _ ∂Measure.pi (fun v : {v : V // v ∉ S} ↦ μ v.val), False :=
      h0.mono fun y hy ↦ (ENNReal.coe_pos.2 (hpos _)).ne' hy
    rw [ae_iff] at h0'
    simp only [not_false_eq_true, Set.ofPred_true] at h0'
    exact hpi_ne0 h0'
  obtain ⟨y, hy⟩ := hne
  exact (ENNReal.coe_pos.2 (hpos _)).ne' hy

/-- Integrating out coordinates `E ⊆ T` of `densityMargin μ f T` yields `densityMargin μ f (T \ E)`.
-/
theorem lintegral_densityMargin_eq_densityMargin_sdiff (μ : ∀ v, Measure (X v))
    [∀ v, SigmaFinite (μ v)] {f : (∀ v, X v) → ℝ≥0} (hf : Measurable f)
    {E T : Finset V} (hET : E ⊆ T) (x : ∀ v, X v) :
    ∫⁻ y : (∀ v : {v : V // v ∈ E}, X v.val), densityMargin μ f T (mergeIn E x y)
        ∂Measure.pi (fun v : {v : V // v ∈ E} ↦ μ v.val) =
      densityMargin μ f (T \ E) x := by
  let ι₀ := {v : V // v ∉ T \ E}
  let p : ι₀ → Prop := fun v ↦ v.val ∈ E
  let eE : {v : V // v ∈ E} ≃ {v : ι₀ // p v} :=
    { toFun := fun v ↦ ⟨⟨v.val, fun h ↦ (mem_sdiff.1 h).2 v.property⟩, v.property⟩
      invFun := fun u ↦ ⟨u.val.val, u.property⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  let eT : {v : V // v ∉ T} ≃ {v : ι₀ // ¬ p v} :=
    { toFun := fun v ↦ ⟨⟨v.val, fun h ↦ v.property (mem_sdiff.1 h).1⟩,
        fun hvE ↦ v.property (hET hvE)⟩
      invFun := fun u ↦ ⟨u.val.val, fun hvT ↦ u.val.property (mem_sdiff.2 ⟨hvT, u.property⟩)⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  have hp₁ : MeasurePreserving
      (MeasurableEquiv.piEquivPiSubtypeProd (fun v : ι₀ ↦ X v.val) p)
      (Measure.pi fun v : ι₀ ↦ μ v.val)
      ((Measure.pi fun u : {v : ι₀ // p v} ↦ μ u.val.val).prod
        (Measure.pi fun u : {v : ι₀ // ¬ p v} ↦ μ u.val.val)) :=
    measurePreserving_piEquivPiSubtypeProd (fun v : ι₀ ↦ μ v.val) p
  have hpE : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun u : {v : ι₀ // p v} ↦ X u.val.val) eE).symm
      (Measure.pi fun u : {v : ι₀ // p v} ↦ μ u.val.val)
      (Measure.pi fun v : {v : V // v ∈ E} ↦ μ v.val) :=
    (measurePreserving_piCongrLeft (fun u : {v : ι₀ // p v} ↦ μ u.val.val) eE).symm
  have hpT : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun u : {v : ι₀ // ¬ p v} ↦ X u.val.val) eT).symm
      (Measure.pi fun u : {v : ι₀ // ¬ p v} ↦ μ u.val.val)
      (Measure.pi fun v : {v : V // v ∉ T} ↦ μ v.val) :=
    (measurePreserving_piCongrLeft (fun u : {v : ι₀ // ¬ p v} ↦ μ u.val.val) eT).symm
  let Ψ : (∀ v : ι₀, X v.val) ≃ᵐ
      (∀ v : {v : V // v ∈ E}, X v.val) × (∀ v : {v : V // v ∉ T}, X v.val) :=
    (MeasurableEquiv.piEquivPiSubtypeProd (fun v : ι₀ ↦ X v.val) p).trans
      ((MeasurableEquiv.piCongrLeft (fun u : {v : ι₀ // p v} ↦ X u.val.val) eE).symm.prodCongr
        (MeasurableEquiv.piCongrLeft (fun u : {v : ι₀ // ¬ p v} ↦ X u.val.val) eT).symm)
  have hΨ_mp : MeasurePreserving Ψ (Measure.pi fun v : ι₀ ↦ μ v.val)
      ((Measure.pi fun v : {v : V // v ∈ E} ↦ μ v.val).prod
        (Measure.pi fun v : {v : V // v ∉ T} ↦ μ v.val)) :=
    (hpE.prod hpT).comp hp₁
  let F : (∀ v : {v : V // v ∈ E}, X v.val) × (∀ v : {v : V // v ∉ T}, X v.val) → ℝ≥0∞ :=
    fun w ↦ (f (mergeOut T (mergeIn E x w.fst) w.snd) : ℝ≥0∞)
  have hF_meas : Measurable F := by
    have hm : Measurable
        (fun w : (∀ v : {v : V // v ∈ E}, X v.val) × (∀ v : {v : V // v ∉ T}, X v.val) ↦
          mergeOut T (mergeIn E x w.fst) w.snd) := by
      refine Measurable.of_eval fun v ↦ ?_
      by_cases hvT : v ∈ T
      · by_cases hvE : v ∈ E
        · simp only [mergeOut, mergeIn, hvT, hvE, ↓reduceDIte]
          exact (measurable_pi_apply (⟨v, hvE⟩ : {v : V // v ∈ E})).comp measurable_fst
        · simp only [mergeOut, mergeIn, hvT, hvE, ↓reduceDIte]
          exact measurable_const
      · simp only [mergeOut, hvT, ↓reduceDIte]
        exact (measurable_pi_apply (⟨v, hvT⟩ : {v : V // v ∉ T})).comp measurable_snd
    exact measurable_coe_nnreal_ennreal.comp (hf.comp hm)
  have hF_comp : ∀ z : ∀ v : ι₀, X v.val, F (Ψ z) = (f (mergeOut (T \ E) x z) : ℝ≥0∞) := by
    intro z
    refine congrArg (fun u ↦ (f u : ℝ≥0∞)) ?_
    ext v
    by_cases hvT : v ∈ T
    · by_cases hvE : v ∈ E
      · have hne : v ∉ T \ E := fun h ↦ (mem_sdiff.1 h).2 hvE
        simp only [mergeOut, mergeIn, hvT, hvE, hne, ↓reduceDIte, Ψ, MeasurableEquiv.trans_apply,
          MeasurableEquiv.piCongrLeft, MeasurableEquiv.piEquivPiSubtypeProd]
        rfl
      · have hmem : v ∈ T \ E := mem_sdiff.2 ⟨hvT, hvE⟩
        simp [mergeOut, mergeIn, hvT, hvE, hmem]
    · have hne : v ∉ T \ E := fun h ↦ hvT (mem_sdiff.1 h).1
      simp only [mergeOut, hvT, hne, ↓reduceDIte, Ψ, MeasurableEquiv.trans_apply,
        MeasurableEquiv.piCongrLeft, MeasurableEquiv.piEquivPiSubtypeProd]
      rfl
  rw [densityMargin]
  have h_eq :
      (∫⁻ z : ∀ v : ι₀, X v.val, (f (mergeOut (T \ E) x z) : ℝ≥0∞)
          ∂Measure.pi (fun v : ι₀ ↦ μ v.val)) =
        ∫⁻ w, F w ∂((Measure.pi fun v : {v : V // v ∈ E} ↦ μ v.val).prod
          (Measure.pi fun v : {v : V // v ∉ T} ↦ μ v.val)) := by
    rw [← hΨ_mp.lintegral_comp_emb Ψ.measurableEmbedding F]
    refine lintegral_congr fun z ↦ (hF_comp z).symm
  rw [h_eq, lintegral_prod _ hF_meas.aemeasurable]
  rfl

private lemma ennreal_mul_left_cancel {a b c : ℝ≥0∞} (ha0 : a ≠ 0) (hatop : a ≠ ⊤)
    (h : a * b = a * c) : b = c := by
  have h' := congrArg (a⁻¹ * ·) h
  simpa only [← mul_assoc, mul_comm a⁻¹ a, ENNReal.mul_inv_cancel ha0 hatop, one_mul] using h'

/-- **Density Conditional Independence** on general product measure spaces (Wasserman, §18.1–§18.2):
`DensityCondIndep μ f A B S` holds when `m(S) * m(A ∪ B ∪ S) = m(A ∪ S) * m(B ∪ S)` everywhere.
-/
def DensityCondIndep (μ : ∀ v, Measure (X v)) (f : (∀ v, X v) → ℝ≥0)
    (A B S : Finset V) : Prop :=
  ∀ x : ∀ v, X v,
    densityMargin μ f S x * densityMargin μ f (A ∪ B ∪ S) x =
      densityMargin μ f (A ∪ S) x * densityMargin μ f (B ∪ S) x

namespace DensityCondIndep

theorem symm {μ : ∀ v, Measure (X v)} {f : (∀ v, X v) → ℝ≥0} {A B S : Finset V}
    (h : DensityCondIndep μ f A B S) : DensityCondIndep μ f B A S := by
  intro x
  rw [union_comm B A, mul_comm (densityMargin μ f (B ∪ S) x)]
  exact h x

theorem mono_right_of_disjoint (μ : ∀ v, Measure (X v)) [∀ v, SigmaFinite (μ v)]
    {f : (∀ v, X v) → ℝ≥0} (hf : Measurable f) {A B B' S : Finset V}
    (hBB' : B' ⊆ B) (hAB : Disjoint A B) (_hAS : Disjoint A S) (hBS : Disjoint B S)
    (h : DensityCondIndep μ f A B S) : DensityCondIndep μ f A B' S := by
  intro x
  let E : Finset V := B \ B'
  have hET_ABS : E ⊆ A ∪ B ∪ S :=
    sdiff_subset.trans (subset_union_right.trans subset_union_left)
  have hET_BS : E ⊆ B ∪ S := sdiff_subset.trans subset_union_left
  have hsdiff_ABS : (A ∪ B ∪ S) \ E = A ∪ B' ∪ S := by
    ext v
    simp only [E, mem_sdiff, mem_union]
    constructor
    · rintro ⟨(hvA | hvB) | hvS, hnv⟩
      · exact Or.inl (Or.inl hvA)
      · exact Or.inl (Or.inr (by by_contra hvB'; exact hnv ⟨hvB, hvB'⟩))
      · exact Or.inr hvS
    · rintro ((hvA | hvB') | hvS)
      · exact ⟨Or.inl (Or.inl hvA), fun ⟨hvB, _⟩ ↦ disjoint_left.1 hAB hvA hvB⟩
      · exact ⟨Or.inl (Or.inr (hBB' hvB')), fun ⟨_, hnb⟩ ↦ hnb hvB'⟩
      · exact ⟨Or.inr hvS, fun ⟨hvB, _⟩ ↦ disjoint_right.1 hBS hvS hvB⟩
  have hsdiff_BS : (B ∪ S) \ E = B' ∪ S := by
    ext v
    simp only [E, mem_sdiff, mem_union]
    constructor
    · rintro ⟨hvB | hvS, hnv⟩
      · exact Or.inl (by by_contra hvB'; exact hnv ⟨hvB, hvB'⟩)
      · exact Or.inr hvS
    · rintro (hvB' | hvS)
      · exact ⟨Or.inl (hBB' hvB'), fun ⟨_, hnb⟩ ↦ hnb hvB'⟩
      · exact ⟨Or.inr hvS, fun ⟨hvB, _⟩ ↦ disjoint_right.1 hBS hvS hvB⟩
  have hS_indep : ∀ y : ∀ v : {v : V // v ∈ E}, X v,
      densityMargin μ f S (mergeIn E x y) = densityMargin μ f S x := fun y ↦ by
    refine dependsOn_densityMargin μ f S fun v hvS ↦ ?_
    have hvE : v ∉ E := fun hvE ↦ disjoint_right.1 hBS (Finset.mem_coe.1 hvS) (sdiff_subset hvE)
    simp [mergeIn, hvE]
  have hAS_indep : ∀ y : ∀ v : {v : V // v ∈ E}, X v,
      densityMargin μ f (A ∪ S) (mergeIn E x y) = densityMargin μ f (A ∪ S) x := fun y ↦ by
    refine dependsOn_densityMargin μ f (A ∪ S) fun v hvAS ↦ ?_
    have hvE : v ∉ E := by
      intro hvE
      have hvB := sdiff_subset hvE
      rcases mem_union.1 (Finset.mem_coe.1 hvAS) with hvA | hvS
      · exact disjoint_left.1 hAB hvA hvB
      · exact disjoint_right.1 hBS hvS hvB
    simp [mergeIn, hvE]
  have h_int := congr_arg
    (fun g : (∀ v : {v : V // v ∈ E}, X v.val) → ℝ≥0∞ ↦
      ∫⁻ y, g y ∂Measure.pi (fun v : {v : V // v ∈ E} ↦ μ v.val))
    (funext fun y ↦ h (mergeIn E x y))
  have h1 :
      (∫⁻ y : ∀ v : {v : V // v ∈ E}, X v.val,
          densityMargin μ f S (mergeIn E x y) * densityMargin μ f (A ∪ B ∪ S) (mergeIn E x y)
          ∂Measure.pi (fun v : {v : V // v ∈ E} ↦ μ v.val)) =
        densityMargin μ f S x * densityMargin μ f (A ∪ B' ∪ S) x := by
    simp_rw [hS_indep]
    have hm_abs : Measurable
        (fun y : ∀ v : {v : V // v ∈ E}, X v.val ↦ densityMargin μ f (A ∪ B ∪ S) (mergeIn E x y)) :=
      (measurable_densityMargin μ hf _).comp (measurable_mergeIn E x)
    rw [lintegral_const_mul _ hm_abs,
      lintegral_densityMargin_eq_densityMargin_sdiff μ hf hET_ABS x, hsdiff_ABS]
  have h2 :
      (∫⁻ y : ∀ v : {v : V // v ∈ E}, X v,
          densityMargin μ f (A ∪ S) (mergeIn E x y) * densityMargin μ f (B ∪ S) (mergeIn E x y)
          ∂Measure.pi (fun v : {v : V // v ∈ E} ↦ μ v.val)) =
        densityMargin μ f (A ∪ S) x * densityMargin μ f (B' ∪ S) x := by
    simp_rw [hAS_indep]
    have hm_bs : Measurable
        (fun y : ∀ v : {v : V // v ∈ E}, X v.val ↦ densityMargin μ f (B ∪ S) (mergeIn E x y)) :=
      (measurable_densityMargin μ hf _).comp (measurable_mergeIn E x)
    rw [lintegral_const_mul _ hm_bs,
      lintegral_densityMargin_eq_densityMargin_sdiff μ hf hET_BS x, hsdiff_BS]
  exact h1.symm.trans (h_int.trans h2)

theorem mono_left_of_disjoint (μ : ∀ v, Measure (X v)) [∀ v, SigmaFinite (μ v)]
    {f : (∀ v, X v) → ℝ≥0} (hf : Measurable f) {A A' B S : Finset V}
    (hAA' : A' ⊆ A) (hAB : Disjoint A B) (hAS : Disjoint A S) (hBS : Disjoint B S)
    (h : DensityCondIndep μ f A B S) : DensityCondIndep μ f A' B S :=
  (h.symm.mono_right_of_disjoint μ hf hAA' hAB.symm hBS hAS).symm

theorem weak_union_of_pos (μ : ∀ v, Measure (X v)) [∀ v, SigmaFinite (μ v)]
    [∀ v, NeZero (μ v)] {f : (∀ v, X v) → ℝ≥0} (hf : Measurable f) (hpos : ∀ x, 0 < f x)
    (hfin : ∀ T x, densityMargin μ f T x ≠ ⊤) {A B D S : Finset V}
    (hAB : Disjoint A B) (hAD : Disjoint A D) (hAS : Disjoint A S)
    (hBS : Disjoint B S) (hDS : Disjoint D S)
    (h : DensityCondIndep μ f A (B ∪ D) S) : DensityCondIndep μ f A D (S ∪ B) := by
  have hAB_ci : DensityCondIndep μ f A B S :=
    h.mono_right_of_disjoint μ hf subset_union_left
      (disjoint_union_right.2 ⟨hAB, hAD⟩) hAS (disjoint_union_left.2 ⟨hBS, hDS⟩)
  intro x
  have hmS_pos : densityMargin μ f S x ≠ 0 := (densityMargin_pos μ hf hpos S x).ne'
  have hmS_fin : densityMargin μ f S x ≠ ⊤ := hfin S x
  have h1 := hAB_ci x
  have h2 := h x
  have hU1 : A ∪ D ∪ (S ∪ B) = A ∪ (B ∪ D) ∪ S := by ac_rfl
  have hU2 : A ∪ (S ∪ B) = A ∪ B ∪ S := by ac_rfl
  have hU3 : D ∪ (S ∪ B) = B ∪ D ∪ S := by ac_rfl
  rw [hU1, hU2, hU3]
  have hmul :
      densityMargin μ f S x *
          (densityMargin μ f (B ∪ S) x * densityMargin μ f (A ∪ (B ∪ D) ∪ S) x) =
        densityMargin μ f S x *
          (densityMargin μ f (A ∪ B ∪ S) x * densityMargin μ f (B ∪ D ∪ S) x) := by
    calc densityMargin μ f S x *
          (densityMargin μ f (B ∪ S) x * densityMargin μ f (A ∪ (B ∪ D) ∪ S) x)
        = densityMargin μ f (B ∪ S) x *
            (densityMargin μ f S x * densityMargin μ f (A ∪ (B ∪ D) ∪ S) x) := by ring
      _ = densityMargin μ f (B ∪ S) x *
            (densityMargin μ f (A ∪ S) x * densityMargin μ f (B ∪ D ∪ S) x) := by rw [h2]
      _ = (densityMargin μ f (A ∪ S) x * densityMargin μ f (B ∪ S) x) *
            densityMargin μ f (B ∪ D ∪ S) x := by ring
      _ = (densityMargin μ f S x * densityMargin μ f (A ∪ B ∪ S) x) *
            densityMargin μ f (B ∪ D ∪ S) x := by rw [h1]
      _ = densityMargin μ f S x *
            (densityMargin μ f (A ∪ B ∪ S) x * densityMargin μ f (B ∪ D ∪ S) x) := by ring
  have hmul' := ennreal_mul_left_cancel hmS_pos hmS_fin hmul
  rw [show S ∪ B = B ∪ S from union_comm S B]
  exact hmul'

theorem contraction_of_pos (μ : ∀ v, Measure (X v)) [∀ v, SigmaFinite (μ v)]
    [∀ v, NeZero (μ v)] {f : (∀ v, X v) → ℝ≥0} (hf : Measurable f) (hpos : ∀ x, 0 < f x)
    (hfin : ∀ T x, densityMargin μ f T x ≠ ⊤) {A B D S : Finset V}
    (h1 : DensityCondIndep μ f A B S) (h2 : DensityCondIndep μ f A D (S ∪ B)) :
    DensityCondIndep μ f A (B ∪ D) S := by
  intro x
  have hm_pos : densityMargin μ f (A ∪ B ∪ S) x ≠ 0 :=
    (densityMargin_pos μ hf hpos (A ∪ B ∪ S) x).ne'
  have hm_fin : densityMargin μ f (A ∪ B ∪ S) x ≠ ⊤ := hfin (A ∪ B ∪ S) x
  have h1x := h1 x
  have h2x := h2 x
  have hU1 : A ∪ D ∪ (S ∪ B) = A ∪ (B ∪ D) ∪ S := by ac_rfl
  have hU2 : A ∪ (S ∪ B) = A ∪ B ∪ S := by ac_rfl
  have hU3 : D ∪ (S ∪ B) = B ∪ D ∪ S := by ac_rfl
  have hU4 : S ∪ B = B ∪ S := union_comm S B
  rw [hU1, hU2, hU3, hU4] at h2x
  have hmul :
      densityMargin μ f (A ∪ B ∪ S) x *
          (densityMargin μ f S x * densityMargin μ f (A ∪ (B ∪ D) ∪ S) x) =
        densityMargin μ f (A ∪ B ∪ S) x *
          (densityMargin μ f (A ∪ S) x * densityMargin μ f (B ∪ D ∪ S) x) := by
    calc densityMargin μ f (A ∪ B ∪ S) x *
          (densityMargin μ f S x * densityMargin μ f (A ∪ (B ∪ D) ∪ S) x)
        = (densityMargin μ f S x * densityMargin μ f (A ∪ B ∪ S) x) *
            densityMargin μ f (A ∪ (B ∪ D) ∪ S) x := by ring
      _ = (densityMargin μ f (A ∪ S) x * densityMargin μ f (B ∪ S) x) *
            densityMargin μ f (A ∪ (B ∪ D) ∪ S) x := by rw [h1x]
      _ = densityMargin μ f (A ∪ S) x *
            (densityMargin μ f (B ∪ S) x * densityMargin μ f (A ∪ (B ∪ D) ∪ S) x) := by ring
      _ = densityMargin μ f (A ∪ S) x *
            (densityMargin μ f (A ∪ B ∪ S) x * densityMargin μ f (B ∪ D ∪ S) x) := by rw [h2x]
      _ = densityMargin μ f (A ∪ B ∪ S) x *
            (densityMargin μ f (A ∪ S) x * densityMargin μ f (B ∪ D ∪ S) x) := by ring
  exact ennreal_mul_left_cancel hm_pos hm_fin hmul

end DensityCondIndep

theorem densityCondIndep_empty_left {μ : ∀ v, Measure (X v)} {f : (∀ v, X v) → ℝ≥0}
    {B S : Finset V} : DensityCondIndep μ f ∅ B S := by
  intro x
  simp

theorem densityCondIndep_empty_right {μ : ∀ v, Measure (X v)} {f : (∀ v, X v) → ℝ≥0}
    {A S : Finset V} : DensityCondIndep μ f A ∅ S := by
  intro x
  simp [mul_comm]

/-- **Intersection Property for Continuous / General Positive Densities**:
if `A, B, D, S` are pairwise disjoint and `A ⊥ B | S ∪ D` and `A ⊥ D | S ∪ B`, then
`A ⊥ (B ∪ D) | S`. -/
theorem densityCondIndep_union_of_pos (μ : ∀ v, Measure (X v)) [∀ v, SigmaFinite (μ v)]
    [∀ v, NeZero (μ v)] {f : (∀ v, X v) → ℝ≥0} (hf : Measurable f) (hpos : ∀ x, 0 < f x)
    (hfin : ∀ T x, densityMargin μ f T x ≠ ⊤) {A B D S : Finset V}
    (_hAB : Disjoint A B) (hAD : Disjoint A D) (_hAS : Disjoint A S)
    (hBD : Disjoint B D) (_hBS : Disjoint B S) (hDS : Disjoint D S)
    (hB : DensityCondIndep μ f A B (S ∪ D)) (hD : DensityCondIndep μ f A D (S ∪ B)) :
    DensityCondIndep μ f A (B ∪ D) S := by
  have hy : ∀ y : ∀ v, X v,
      densityMargin μ f (A ∪ (S ∪ D)) y * densityMargin μ f (S ∪ B) y =
        densityMargin μ f (A ∪ (S ∪ B)) y * densityMargin μ f (S ∪ D) y := by
    intro y
    have h₁ := hB y
    have h₂ := hD y
    rw [show A ∪ D ∪ (S ∪ B) = A ∪ B ∪ (S ∪ D) by ac_rfl,
      show D ∪ (S ∪ B) = B ∪ (S ∪ D) by ac_rfl] at h₂
    have hm_pos : densityMargin μ f (B ∪ (S ∪ D)) y ≠ 0 :=
      (densityMargin_pos μ hf hpos (B ∪ (S ∪ D)) y).ne'
    have hm_fin : densityMargin μ f (B ∪ (S ∪ D)) y ≠ ⊤ := hfin (B ∪ (S ∪ D)) y
    have hmul :
        densityMargin μ f (B ∪ (S ∪ D)) y *
            (densityMargin μ f (A ∪ (S ∪ D)) y * densityMargin μ f (S ∪ B) y) =
          densityMargin μ f (B ∪ (S ∪ D)) y *
            (densityMargin μ f (A ∪ (S ∪ B)) y * densityMargin μ f (S ∪ D) y) := by
      calc densityMargin μ f (B ∪ (S ∪ D)) y *
            (densityMargin μ f (A ∪ (S ∪ D)) y * densityMargin μ f (S ∪ B) y)
          = densityMargin μ f (S ∪ B) y *
              (densityMargin μ f (A ∪ (S ∪ D)) y * densityMargin μ f (B ∪ (S ∪ D)) y) := by ring
        _ = densityMargin μ f (S ∪ B) y *
              (densityMargin μ f (S ∪ D) y * densityMargin μ f (A ∪ B ∪ (S ∪ D)) y) := by rw [← h₁]
        _ = densityMargin μ f (S ∪ D) y *
              (densityMargin μ f (S ∪ B) y * densityMargin μ f (A ∪ B ∪ (S ∪ D)) y) := by ring
        _ = densityMargin μ f (S ∪ D) y *
              (densityMargin μ f (A ∪ (S ∪ B)) y * densityMargin μ f (B ∪ (S ∪ D)) y) := by rw [h₂]
        _ = densityMargin μ f (B ∪ (S ∪ D)) y *
              (densityMargin μ f (A ∪ (S ∪ B)) y * densityMargin μ f (S ∪ D) y) := by ring
    exact ennreal_mul_left_cancel hm_pos hm_fin hmul
  have hAB_S : DensityCondIndep μ f A B S := by
    intro x
    have hD_sub1 : D ⊆ A ∪ (S ∪ D) := subset_union_right.trans subset_union_right
    have hD_sub2 : D ⊆ S ∪ D := subset_union_right
    have hs1 : (A ∪ (S ∪ D)) \ D = A ∪ S := by
      ext v
      simp only [mem_sdiff, mem_union]
      constructor
      · rintro ⟨hvA | hvS | hvD, hnvD⟩
        · exact Or.inl hvA
        · exact Or.inr hvS
        · exact absurd hvD hnvD
      · rintro (hvA | hvS)
        · exact ⟨Or.inl hvA, disjoint_left.1 hAD hvA⟩
        · exact ⟨Or.inr (Or.inl hvS), disjoint_right.1 hDS hvS⟩
    have hs2 : (S ∪ D) \ D = S := by
      ext v
      simp only [mem_sdiff, mem_union]
      constructor
      · rintro ⟨hvS | hvD, hnvD⟩
        · exact hvS
        · exact absurd hvD hnvD
      · intro hvS
        exact ⟨Or.inl hvS, disjoint_right.1 hDS hvS⟩
    have hSB_indep : ∀ z : ∀ v : {v : V // v ∈ D}, X v,
        densityMargin μ f (S ∪ B) (mergeIn D x z) = densityMargin μ f (S ∪ B) x := fun z ↦ by
      refine dependsOn_densityMargin μ f (S ∪ B) fun v hvSB ↦ ?_
      have hvD : v ∉ D := by
        rcases mem_union.1 (Finset.mem_coe.1 hvSB) with hvS | hvB
        · exact disjoint_right.1 hDS hvS
        · exact disjoint_left.1 hBD hvB
      simp [mergeIn, hvD]
    have hASB_indep : ∀ z : ∀ v : {v : V // v ∈ D}, X v,
        densityMargin μ f (A ∪ (S ∪ B)) (mergeIn D x z) =
          densityMargin μ f (A ∪ (S ∪ B)) x := fun z ↦ by
      refine dependsOn_densityMargin μ f (A ∪ (S ∪ B)) fun v hvASB ↦ ?_
      have hvD : v ∉ D := by
        rcases mem_union.1 (Finset.mem_coe.1 hvASB) with hvA | hvSB
        · exact disjoint_left.1 hAD hvA
        · rcases mem_union.1 hvSB with hvS | hvB
          · exact disjoint_right.1 hDS hvS
          · exact disjoint_left.1 hBD hvB
      simp [mergeIn, hvD]
    have h_int := congr_arg
      (fun g : (∀ v : {v : V // v ∈ D}, X v.val) → ℝ≥0∞ ↦
        ∫⁻ z, g z ∂Measure.pi (fun v : {v : V // v ∈ D} ↦ μ v.val))
      (funext fun z ↦ hy (mergeIn D x z))
    have h1 :
        (∫⁻ z : ∀ v : {v : V // v ∈ D}, X v,
            densityMargin μ f (A ∪ (S ∪ D)) (mergeIn D x z) *
              densityMargin μ f (S ∪ B) (mergeIn D x z)
            ∂Measure.pi (fun v : {v : V // v ∈ D} ↦ μ v.val)) =
          densityMargin μ f (A ∪ S) x * densityMargin μ f (S ∪ B) x := by
      simp_rw [hSB_indep, mul_comm _ (densityMargin μ f (S ∪ B) x)]
      have hm_asd : Measurable
          (fun z : ∀ v : {v : V // v ∈ D}, X v.val ↦
            densityMargin μ f (A ∪ (S ∪ D)) (mergeIn D x z)) :=
        (measurable_densityMargin μ hf _).comp (measurable_mergeIn D x)
      rw [lintegral_const_mul _ hm_asd,
        lintegral_densityMargin_eq_densityMargin_sdiff μ hf hD_sub1 x, hs1, mul_comm]
    have h2 :
        (∫⁻ z : ∀ v : {v : V // v ∈ D}, X v,
            densityMargin μ f (A ∪ (S ∪ B)) (mergeIn D x z) *
              densityMargin μ f (S ∪ D) (mergeIn D x z)
            ∂Measure.pi (fun v : {v : V // v ∈ D} ↦ μ v.val)) =
          densityMargin μ f (A ∪ (S ∪ B)) x * densityMargin μ f S x := by
      simp_rw [hASB_indep]
      have hm_sd : Measurable
          (fun z : ∀ v : {v : V // v ∈ D}, X v.val ↦
            densityMargin μ f (S ∪ D) (mergeIn D x z)) :=
        (measurable_densityMargin μ hf _).comp (measurable_mergeIn D x)
      rw [lintegral_const_mul _ hm_sd,
        lintegral_densityMargin_eq_densityMargin_sdiff μ hf hD_sub2 x, hs2]
    have hres := h1.symm.trans (h_int.trans h2)
    rw [show A ∪ B ∪ S = A ∪ (S ∪ B) by ac_rfl, show B ∪ S = S ∪ B by ac_rfl]
    calc densityMargin μ f S x * densityMargin μ f (A ∪ (S ∪ B)) x
        = densityMargin μ f (A ∪ (S ∪ B)) x * densityMargin μ f S x := mul_comm _ _
      _ = densityMargin μ f (A ∪ S) x * densityMargin μ f (S ∪ B) x := hres.symm
  exact hAB_S.contraction_of_pos μ hf hpos hfin hD

end MarginalsAndGraphoid

section DensityMarkovProperties

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {X : V → Type*} [∀ v, MeasurableSpace (X v)]

/-- **Pairwise Markov Property for Continuous / General Densities** (Wasserman, §18.2). -/
def DensityIsPairwiseMarkov (μ : ∀ v, Measure (X v)) (G : SimpleGraph V)
    (f : (∀ v, X v) → ℝ≥0) : Prop :=
  ∀ u v : V, u ≠ v → ¬ G.Adj u v → DensityCondIndep μ f {u} {v} (univ \ {u, v})

/-- **Local Markov Property for Continuous / General Densities** (Wasserman, §18.2). -/
def DensityIsLocalMarkov (μ : ∀ v, Measure (X v)) (G : SimpleGraph V)
    [∀ v, Fintype (G.neighborSet v)] (f : (∀ v, X v) → ℝ≥0) : Prop :=
  ∀ v : V, DensityCondIndep μ f {v} (univ \ insert v (G.neighborFinset v)) (G.neighborFinset v)

/-- **Global Markov Property for Continuous / General Densities** (Wasserman, §18.2). -/
def DensityIsGlobalMarkov (μ : ∀ v, Measure (X v)) (G : SimpleGraph V)
    (f : (∀ v, X v) → ℝ≥0) : Prop :=
  ∀ A B S : Finset V, Disjoint A B → Disjoint A S → Disjoint B S →
    IsSeparated G A B S → DensityCondIndep μ f A B S

theorem DensityIsGlobalMarkov.isLocalMarkov {μ : ∀ v, Measure (X v)} {G : SimpleGraph V}
    [∀ v, Fintype (G.neighborSet v)] {f : (∀ v, X v) → ℝ≥0}
    (hG : DensityIsGlobalMarkov μ G f) : DensityIsLocalMarkov μ G f := by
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

theorem DensityIsLocalMarkov.isPairwiseMarkov_of_pos (μ : ∀ v, Measure (X v))
    [∀ v, SigmaFinite (μ v)] [∀ v, NeZero (μ v)] {G : SimpleGraph V}
    [∀ v, Fintype (G.neighborSet v)] {f : (∀ v, X v) → ℝ≥0}
    (hf : Measurable f) (hpos : ∀ x, 0 < f x) (hfin : ∀ T x, densityMargin μ f T x ≠ ⊤)
    (hL : DensityIsLocalMarkov μ G f) : DensityIsPairwiseMarkov μ G f := by
  intro u v huv hnadj
  let D : Finset V := (univ \ {u, v}) \ G.neighborFinset u
  have hsub : {v} ∪ D ⊆ univ \ insert u (G.neighborFinset u) := by
    intro w hw
    simp only [D, mem_union, mem_singleton, mem_sdiff, mem_univ, true_and,
      mem_insert, not_or] at hw ⊢
    rcases hw with rfl | ⟨⟨hwuv, hwn⟩, hwn'⟩
    · refine ⟨huv.symm, ?_⟩
      simpa [G.mem_neighborFinset] using hnadj
    · refine ⟨?_, hwn'⟩
      intro heq
      exact hwuv (by simp [heq])
  have hdisj_uB : Disjoint {u} (univ \ insert u (G.neighborFinset u)) :=
    disjoint_singleton_left.2 (by simp)
  have hdisj_uN : Disjoint {u} (G.neighborFinset u) :=
    disjoint_singleton_left.2 (G.notMem_neighborFinset_self u)
  have hdisj_BN : Disjoint (univ \ insert u (G.neighborFinset u)) (G.neighborFinset u) := by
    rw [disjoint_left]
    intro w hw hwn
    exact (mem_sdiff.1 hw).2 (mem_insert_of_mem hwn)
  have hmono : DensityCondIndep μ f {u} ({v} ∪ D) (G.neighborFinset u) :=
    (hL u).mono_right_of_disjoint μ hf hsub hdisj_uB hdisj_uN hdisj_BN
  have hwu : DensityCondIndep μ f {u} {v} (G.neighborFinset u ∪ D) := by
    have hv_notin_D : v ∉ D := by simp [D]
    have hD_u : Disjoint {u} D :=
      disjoint_singleton_left.2 (by simp [D])
    have hD_v : Disjoint D {v} := disjoint_singleton_right.2 hv_notin_D
    have hD_N : Disjoint D (G.neighborFinset u) := disjoint_sdiff_self_left
    have hv_N : Disjoint {v} (G.neighborFinset u) :=
      disjoint_singleton_left.2 (by simpa [G.mem_neighborFinset] using hnadj)
    have hmono' : DensityCondIndep μ f {u} (D ∪ {v}) (G.neighborFinset u) := by
      rw [union_comm D {v}]
      exact hmono
    exact hmono'.weak_union_of_pos μ hf hpos hfin hD_u (disjoint_singleton.2 huv) hdisj_uN
      hD_N hv_N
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

private theorem densityCondIndep_of_univ_of_pairwiseMarkov (μ : ∀ v, Measure (X v))
    [∀ v, SigmaFinite (μ v)] [∀ v, NeZero (μ v)] {G : SimpleGraph V}
    {f : (∀ v, X v) → ℝ≥0} (hf : Measurable f) (hpos : ∀ x, 0 < f x)
    (hfin : ∀ T x, densityMargin μ f T x ≠ ⊤) (hpw : DensityIsPairwiseMarkov μ G f) :
    ∀ n : ℕ, ∀ A B S : Finset V, Disjoint A B → Disjoint A S → Disjoint B S →
      A ∪ B ∪ S = univ → A.card + B.card = n → IsSeparated G A B S →
      DensityCondIndep μ f A B S := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A B S hAB hAS hBS hU hcard hsep
    by_cases hAe : A = ∅
    · subst hAe
      exact densityCondIndep_empty_left
    by_cases hBe : B = ∅
    · subst hBe
      exact densityCondIndep_empty_right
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
      have h1 : DensityCondIndep μ f A {b} (S ∪ B') :=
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
      have h2 : DensityCondIndep μ f A B' (S ∪ {b}) :=
        ih (A.card + B'.card) hcard2 A B' (S ∪ {b})
          (disjoint_of_subset_right (Finset.erase_subset b B) hAB)
          (disjoint_union_right.2 ⟨hAS,
            disjoint_of_subset_right (singleton_subset_iff.2 hbB) hAB⟩)
          (disjoint_union_right.2 ⟨disjoint_of_subset_left (Finset.erase_subset b B) hBS,
            hdisj_bB'.symm⟩)
          hU2 rfl hsep2
      have hcomb := densityCondIndep_union_of_pos μ hf hpos hfin
        (disjoint_of_subset_right (singleton_subset_iff.2 hbB) hAB)
        (disjoint_of_subset_right (Finset.erase_subset b B) hAB) hAS hdisj_bB'
        (disjoint_of_subset_left (singleton_subset_iff.2 hbB) hBS)
        (disjoint_of_subset_left (Finset.erase_subset b B) hBS)
        h1 h2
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
        have h1 : DensityCondIndep μ f B {a} (S ∪ A') :=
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
        have h2 : DensityCondIndep μ f B A' (S ∪ {a}) :=
          ih (B.card + A'.card) hcard2 B A' (S ∪ {a})
            (disjoint_of_subset_right (Finset.erase_subset a A) hAB.symm)
            (disjoint_union_right.2 ⟨hBS,
              disjoint_of_subset_right (singleton_subset_iff.2 haA) hAB.symm⟩)
            (disjoint_union_right.2 ⟨disjoint_of_subset_left (Finset.erase_subset a A) hAS,
              hdisj_aA'.symm⟩)
            hU2 rfl hsep2
        have hcomb := (densityCondIndep_union_of_pos μ hf hpos hfin
          (disjoint_of_subset_right (singleton_subset_iff.2 haA) hAB.symm)
          (disjoint_of_subset_right (Finset.erase_subset a A) hAB.symm) hBS hdisj_aA'
          (disjoint_of_subset_left (singleton_subset_iff.2 haA) hAS)
          (disjoint_of_subset_left (Finset.erase_subset a A) hAS)
          h1 h2).symm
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

private theorem densityCondIndep_of_outside_card_of_pairwiseMarkov (μ : ∀ v, Measure (X v))
    [∀ v, SigmaFinite (μ v)] [∀ v, NeZero (μ v)] {G : SimpleGraph V}
    {f : (∀ v, X v) → ℝ≥0} (hf : Measurable f) (hpos : ∀ x, 0 < f x)
    (hfin : ∀ T x, densityMargin μ f T x ≠ ⊤) (hpw : DensityIsPairwiseMarkov μ G f) :
    ∀ k : ℕ, ∀ A B S : Finset V, Disjoint A B → Disjoint A S → Disjoint B S →
      (univ \ (A ∪ B ∪ S)).card = k → IsSeparated G A B S →
      DensityCondIndep μ f A B S := by
  intro k
  induction k with
  | zero =>
    intro A B S hAB hAS hBS hk hsep
    have hU : A ∪ B ∪ S = univ := by
      rw [card_eq_zero, sdiff_eq_empty_iff_subset] at hk
      exact Subset.antisymm (subset_univ _) hk
    exact densityCondIndep_of_univ_of_pairwiseMarkov μ hf hpos hfin hpw
      (A.card + B.card) A B S hAB hAS hBS hU rfl hsep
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
      have hAB' := disjoint_insert_left.2 ⟨hvB, hAB⟩
      have hAS' := disjoint_insert_left.2 ⟨hvS, hAS⟩
      have hcond := ih (insert v A) B S hAB' hAS' hBS hkA hsepA
      exact hcond.mono_left_of_disjoint μ hf (subset_insert v A) hAB' hAS' hBS
    · have hkB : (univ \ (A ∪ insert v B ∪ S)).card = k := by
        have heq : univ \ (A ∪ insert v B ∪ S) = (univ \ (A ∪ B ∪ S)).erase v := by
          ext w
          simp only [mem_sdiff, mem_univ, true_and, mem_union, mem_insert, mem_erase]
          tauto
        rw [heq, card_erase_of_mem hv, hk]
        omega
      have hAB' := disjoint_insert_right.2 ⟨hvA, hAB⟩
      have hBS' := disjoint_insert_left.2 ⟨hvS, hBS⟩
      have hcond := ih A (insert v B) S hAB' hAS hBS' hkB hsepB
      exact hcond.mono_right_of_disjoint μ hf (subset_insert v B) hAB' hAS hBS'

/-- **Pairwise Markov Implies Global Markov for Continuous / General Positive Densities**
(Wasserman, Theorem 18.1). -/
theorem DensityIsPairwiseMarkov.isGlobalMarkov_of_pos (μ : ∀ v, Measure (X v))
    [∀ v, SigmaFinite (μ v)] [∀ v, NeZero (μ v)] {G : SimpleGraph V}
    {f : (∀ v, X v) → ℝ≥0} (hf : Measurable f) (hpos : ∀ x, 0 < f x)
    (hfin : ∀ T x, densityMargin μ f T x ≠ ⊤) (hpw : DensityIsPairwiseMarkov μ G f) :
    DensityIsGlobalMarkov μ G f :=
  fun A B S hAB hAS hBS hsep ↦
    densityCondIndep_of_outside_card_of_pairwiseMarkov μ hf hpos hfin hpw _ A B S hAB hAS hBS
      rfl hsep

/-- **Equivalence of Pairwise and Global Markov for Continuous / General Positive Densities**
(Wasserman, Theorems 18.1 & 18.3). -/
theorem densityPairwiseMarkov_iff_globalMarkov_of_pos (μ : ∀ v, Measure (X v))
    [∀ v, SigmaFinite (μ v)] [∀ v, NeZero (μ v)] {G : SimpleGraph V}
    {f : (∀ v, X v) → ℝ≥0} (hf : Measurable f) (hpos : ∀ x, 0 < f x)
    (hfin : ∀ T x, densityMargin μ f T x ≠ ⊤) :
    DensityIsPairwiseMarkov μ G f ↔ DensityIsGlobalMarkov μ G f := by
  classical
  exact ⟨DensityIsPairwiseMarkov.isGlobalMarkov_of_pos μ hf hpos hfin,
    fun hG u v huv hnadj ↦ by
      have hL : DensityIsLocalMarkov μ G f := hG.isLocalMarkov
      exact (hL.isPairwiseMarkov_of_pos μ hf hpos hfin) u v huv hnadj⟩

/-- **Equivalence of Local and Global Markov for Continuous / General Positive Densities**
(Wasserman, Theorems 18.1 & 18.3). -/
theorem densityLocalMarkov_iff_globalMarkov_of_pos (μ : ∀ v, Measure (X v))
    [∀ v, SigmaFinite (μ v)] [∀ v, NeZero (μ v)] {G : SimpleGraph V}
    [∀ v, Fintype (G.neighborSet v)] {f : (∀ v, X v) → ℝ≥0} (hf : Measurable f)
    (hpos : ∀ x, 0 < f x) (hfin : ∀ T x, densityMargin μ f T x ≠ ⊤) :
    DensityIsLocalMarkov μ G f ↔ DensityIsGlobalMarkov μ G f :=
  ⟨fun hL ↦ (hL.isPairwiseMarkov_of_pos μ hf hpos hfin).isGlobalMarkov_of_pos μ hf hpos hfin,
    DensityIsGlobalMarkov.isLocalMarkov⟩

/-- **Equivalence of Pairwise and Local Markov for Continuous / General Positive Densities**
(Wasserman, Theorems 18.1 & 18.3). -/
theorem densityPairwiseMarkov_iff_localMarkov_of_pos (μ : ∀ v, Measure (X v))
    [∀ v, SigmaFinite (μ v)] [∀ v, NeZero (μ v)] {G : SimpleGraph V}
    [∀ v, Fintype (G.neighborSet v)] {f : (∀ v, X v) → ℝ≥0} (hf : Measurable f)
    (hpos : ∀ x, 0 < f x) (hfin : ∀ T x, densityMargin μ f T x ≠ ⊤) :
    DensityIsPairwiseMarkov μ G f ↔ DensityIsLocalMarkov μ G f :=
  ⟨fun hpw ↦ (hpw.isGlobalMarkov_of_pos μ hf hpos hfin).isLocalMarkov,
    fun hL ↦ hL.isPairwiseMarkov_of_pos μ hf hpos hfin⟩

end DensityMarkovProperties

section DensityHammersleyClifford

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {X : V → Type*} [∀ v, MeasurableSpace (X v)]

/-- **Measurable Gibbs Factorization** over `G` (Wasserman, §18.3):
measurable strictly positive clique potentials `ψ C` (with `ψ C = 1` on non-cliques) factorizing
`f x = ∏ C, ψ C x`. -/
def MeasurableGibbsFactorizes (G : SimpleGraph V) (f : (∀ v, X v) → ℝ≥0) : Prop :=
  ∃ ψ : Finset V → (∀ v, X v) → ℝ≥0,
    (∀ C, Measurable (ψ C)) ∧
    (∀ C, DependsOn (ψ C) (C : Set V)) ∧
    (∀ C, ¬ IsClique G C → ∀ x, ψ C x = 1) ∧
    (∀ C x, 0 < ψ C x) ∧
    (∀ x, f x = ∏ C : Finset V, ψ C x)

omit [DecidableEq V] in
theorem MeasurableGibbsFactorizes.gibbsFactorizes {G : SimpleGraph V} {f : (∀ v, X v) → ℝ≥0}
    (hg : MeasurableGibbsFactorizes G f) : GibbsFactorizes G f := by
  obtain ⟨ψ, -, hdep, hnc, hpos, hprod⟩ := hg
  exact ⟨ψ, hdep, hnc, hpos, hprod⟩

omit [DecidableEq V] in
theorem MeasurableGibbsFactorizes.measurable {G : SimpleGraph V} {f : (∀ v, X v) → ℝ≥0}
    (hg : MeasurableGibbsFactorizes G f) : Measurable f := by
  obtain ⟨ψ, hm, -, -, -, hprod⟩ := hg
  rw [show f = fun x ↦ ∏ C : Finset V, ψ C x from funext hprod]
  exact Finset.measurable_prod _ fun C _ ↦ hm C

omit [DecidableEq V] in
theorem MeasurableGibbsFactorizes.pos {G : SimpleGraph V} {f : (∀ v, X v) → ℝ≥0}
    (hg : MeasurableGibbsFactorizes G f) : ∀ x, 0 < f x :=
  hg.gibbsFactorizes.pos

private lemma singleton_pi_equiv {V : Type*} [Fintype V] {X : V → Type*}
    [∀ v, MeasurableSpace (X v)] (μ : ∀ v, Measure (X v)) [∀ v, SigmaFinite (μ v)]
    {P : V → Prop} [DecidablePred P] {a : V} (ha : ∀ w, P w ↔ w = a) :
    ∃ Φ : X a ≃ᵐ (∀ w : {w : V // P w}, X w.val),
      MeasurePreserving Φ (μ a) (Measure.pi fun w : {w : V // P w} ↦ μ w.val) ∧
        ∀ (t : X a) (h : P a), Φ t ⟨a, h⟩ = t := by
  let e : Unit ≃ {w : V // P w} :=
    { toFun := fun _ ↦ ⟨a, (ha a).2 rfl⟩
      invFun := fun _ ↦ ()
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨w, hw⟩ ↦ by
        obtain rfl : w = a := (ha w).1 hw
        rfl }
  have hp₁ : MeasurePreserving (MeasurableEquiv.funUnique Unit (X a)).symm
      (μ a) (Measure.pi fun _ : Unit ↦ μ a) :=
    (measurePreserving_funUnique (μ a) Unit).symm
  have hp₂ : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun w : {w : V // P w} ↦ X w.val) e)
      (Measure.pi fun _ : Unit ↦ μ a) (Measure.pi fun w : {w : V // P w} ↦ μ w.val) :=
    measurePreserving_piCongrLeft (fun w : {w : V // P w} ↦ μ w.val) e
  let Φ : X a ≃ᵐ (∀ w : {w : V // P w}, X w.val) :=
    (MeasurableEquiv.funUnique Unit (X a)).symm.trans
      (MeasurableEquiv.piCongrLeft (fun w : {w : V // P w} ↦ X w.val) e)
  refine ⟨Φ, hp₂.comp hp₁, fun t h ↦ ?_⟩
  change Φ t (e ()) = t
  simp only [Φ, MeasurableEquiv.trans_apply]
  exact Equiv.piCongrLeft_apply_apply (fun w : {w : V // P w} ↦ X w.val) e _ ()

private theorem densityCondIndep_of_factorization (μ : ∀ v, Measure (X v))
    [∀ v, SigmaFinite (μ v)] {f g h : (∀ v, X v) → ℝ≥0} (hg_m : Measurable g)
    (hh_m : Measurable h) {u v : V} (huv : u ≠ v)
    (hg : DependsOn g (({u} ∪ (univ \ {u, v}) : Finset V) : Set V))
    (hh : DependsOn h (({v} ∪ (univ \ {u, v}) : Finset V) : Set V))
    (hprod : ∀ x, f x = g x * h x) :
    DensityCondIndep μ f {u} {v} (univ \ {u, v}) := by
  let S : Finset V := univ \ {u, v}
  have hm_u : ∀ x : ∀ w, X w,
      densityMargin μ f ({u} ∪ S) x =
        (g x : ℝ≥0∞) * ∫⁻ tv : X v, (h (Function.update x v tv) : ℝ≥0∞) ∂μ v := by
    intro x
    have hg_const : ∀ z : ∀ w : {w : V // w ∉ {u} ∪ S}, X w.val,
        g (mergeOut ({u} ∪ S) x z) = g x := fun z ↦
      hg fun w hw ↦ by
        have hw' : w ∈ ({u} ∪ S : Finset V) := Finset.mem_coe.1 hw
        rw [mergeOut, dite_eq_left hw']
    have hv_iff : ∀ w, w ∉ ({u} ∪ S : Finset V) ↔ w = v := by
      intro w
      by_cases hwu : w = u <;> by_cases hwv : w = v <;> simp [S, hwu, hwv, huv, huv.symm]
    obtain ⟨Φv, hmpv, hΦv⟩ := singleton_pi_equiv μ hv_iff
    have hmerge_v : ∀ tv : X v, mergeOut ({u} ∪ S) x (Φv tv) = Function.update x v tv := by
      intro tv
      ext w
      by_cases hwv : w = v
      · have hn : v ∉ ({u} ∪ S : Finset V) := (hv_iff v).2 rfl
        rw [hwv, mergeOut, dite_eq_right (fun h ↦ absurd h hn), hΦv tv hn, Function.update_self]
      · have hmem : w ∈ ({u} ∪ S : Finset V) := by
          by_contra hnm
          exact hwv ((hv_iff w).1 hnm)
        simp only [mergeOut, hmem, ↓reduceDIte, Function.update, hwv]
    have hint_eq :
        (∫⁻ z : ∀ w : {w : V // w ∉ {u} ∪ S}, X w.val, (h (mergeOut ({u} ∪ S) x z) : ℝ≥0∞)
            ∂Measure.pi (fun w : {w : V // w ∉ {u} ∪ S} ↦ μ w.val)) =
          ∫⁻ tv : X v, (h (Function.update x v tv) : ℝ≥0∞) ∂μ v := by
      rw [← hmpv.lintegral_comp_emb Φv.measurableEmbedding]
      refine lintegral_congr fun tv ↦ ?_
      rw [hmerge_v tv]
    simp only [densityMargin, hprod, ENNReal.coe_mul, hg_const]
    have hh_out : Measurable
        (fun y : ∀ w : {w : V // w ∉ {u} ∪ S}, X w.val ↦
          (h (mergeOut ({u} ∪ S) x y) : ℝ≥0∞)) :=
      measurable_coe_nnreal_ennreal.comp (hh_m.comp (measurable_mergeOut_right ({u} ∪ S) x))
    rw [lintegral_const_mul _ hh_out, hint_eq]
  have hm_v : ∀ x : ∀ w, X w,
      densityMargin μ f ({v} ∪ S) x =
        (h x : ℝ≥0∞) * ∫⁻ tu : X u, (g (Function.update x u tu) : ℝ≥0∞) ∂μ u := by
    intro x
    have hh_const : ∀ z : ∀ w : {w : V // w ∉ {v} ∪ S}, X w.val,
        h (mergeOut ({v} ∪ S) x z) = h x := fun z ↦
      hh fun w hw ↦ by
        have hw' : w ∈ ({v} ∪ S : Finset V) := Finset.mem_coe.1 hw
        rw [mergeOut, dite_eq_left hw']
    have hu_iff : ∀ w, w ∉ ({v} ∪ S : Finset V) ↔ w = u := by
      intro w
      by_cases hwu : w = u <;> by_cases hwv : w = v <;> simp [S, hwu, hwv, huv, huv.symm]
    obtain ⟨Φu, hmpu, hΦu⟩ := singleton_pi_equiv μ hu_iff
    have hmerge_u : ∀ tu : X u, mergeOut ({v} ∪ S) x (Φu tu) = Function.update x u tu := by
      intro tu
      ext w
      by_cases hwu : w = u
      · have hn : u ∉ ({v} ∪ S : Finset V) := (hu_iff u).2 rfl
        rw [hwu, mergeOut, dite_eq_right (fun h ↦ absurd h hn), hΦu tu hn, Function.update_self]
      · have hmem : w ∈ ({v} ∪ S : Finset V) := by
          by_contra hnm
          exact hwu ((hu_iff w).1 hnm)
        simp only [mergeOut, hmem, ↓reduceDIte, Function.update, hwu]
    have hint_eq :
        (∫⁻ z : ∀ w : {w : V // w ∉ {v} ∪ S}, X w.val, (g (mergeOut ({v} ∪ S) x z) : ℝ≥0∞)
            ∂Measure.pi (fun w : {w : V // w ∉ {v} ∪ S} ↦ μ w.val)) =
          ∫⁻ tu : X u, (g (Function.update x u tu) : ℝ≥0∞) ∂μ u := by
      rw [← hmpu.lintegral_comp_emb Φu.measurableEmbedding]
      refine lintegral_congr fun tu ↦ ?_
      rw [hmerge_u tu]
    simp only [densityMargin, hprod, ENNReal.coe_mul, hh_const, mul_comm (g _ : ℝ≥0∞)]
    have hg_out : Measurable
        (fun y : ∀ w : {w : V // w ∉ {v} ∪ S}, X w.val ↦
          (g (mergeOut ({v} ∪ S) x y) : ℝ≥0∞)) :=
      measurable_coe_nnreal_ennreal.comp (hg_m.comp (measurable_mergeOut_right ({v} ∪ S) x))
    rw [lintegral_const_mul _ hg_out, hint_eq]
  have hm_S : ∀ x : ∀ w, X w,
      densityMargin μ f S x =
        (∫⁻ tu : X u, (g (Function.update x u tu) : ℝ≥0∞) ∂μ u) *
          (∫⁻ tv : X v, (h (Function.update x v tv) : ℝ≥0∞) ∂μ v) := by
    intro x
    have hf_meas : Measurable f := by
      rw [show f = fun x ↦ g x * h x from funext hprod]
      exact hg_m.mul hh_m
    have hsub : ({u} : Finset V) ⊆ {u} ∪ S := subset_union_left
    have hsdiff : ({u} ∪ S) \ {u} = S := by
      ext w
      simp only [S, mem_sdiff, mem_union, mem_singleton, mem_univ, true_and, mem_insert, not_or]
      tauto
    have hm_split := lintegral_densityMargin_eq_densityMargin_sdiff μ hf_meas hsub x
    rw [hsdiff] at hm_split
    obtain ⟨Φu, hmpu, hΦu⟩ := singleton_pi_equiv μ (P := fun w ↦ w ∈ ({u} : Finset V))
      (fun w ↦ mem_singleton)
    have hmerge_in : ∀ tu : X u, mergeIn {u} x (Φu tu) = Function.update x u tu := by
      intro tu
      ext w
      by_cases hwu : w = u
      · subst hwu
        simp [mergeIn, hΦu tu (mem_singleton_self _)]
      · simp [mergeIn, Function.update, hwu]
    have h_inner_indep : ∀ tu : X u,
        (∫⁻ tv : X v, (h (Function.update (Function.update x u tu) v tv) : ℝ≥0∞) ∂μ v) =
          ∫⁻ tv : X v, (h (Function.update x v tv) : ℝ≥0∞) ∂μ v := by
      intro tu
      refine lintegral_congr fun tv ↦ ?_
      congr 1
      refine hh fun w hw ↦ ?_
      have hwu : w ≠ u := by
        simp only [mem_coe, mem_union, mem_singleton, mem_sdiff, mem_univ, true_and,
          mem_insert, not_or] at hw
        rcases hw with rfl | h'
        · exact huv.symm
        · exact h'.1
      by_cases hwv : w = v
      · subst hwv; simp
      · simp [Function.update, hwu, hwv]
    have hg_upd_meas : Measurable (fun tu : X u ↦ (g (Function.update x u tu) : ℝ≥0∞)) := by
      refine measurable_coe_nnreal_ennreal.comp (hg_m.comp (Measurable.of_eval fun w ↦ ?_))
      by_cases hwu : w = u
      · subst hwu
        simp only [Function.update_self]
        exact measurable_id
      · simp only [Function.update, hwu, ↓reduceDIte]
        exact measurable_const
    have h_emb :
        (∫⁻ y : ∀ w : {w : V // w ∈ ({u} : Finset V)}, X w.val,
            densityMargin μ f ({u} ∪ S) (mergeIn {u} x y)
            ∂Measure.pi (fun w : {w : V // w ∈ ({u} : Finset V)} ↦ μ w.val)) =
          ∫⁻ tu : X u, densityMargin μ f ({u} ∪ S) (mergeIn {u} x (Φu tu)) ∂μ u := by
      convert (hmpu.lintegral_comp_emb Φu.measurableEmbedding
        (fun y : ∀ w : {w : V // w ∈ ({u} : Finset V)}, X w.val ↦
          densityMargin μ f ({u} ∪ S) (mergeIn {u} x y))).symm
    rw [← hm_split, h_emb]
    simp_rw [hmerge_in, hm_u, h_inner_indep]
    exact lintegral_mul_const _ hg_upd_meas
  intro x
  have hU : {u} ∪ {v} ∪ S = univ := by
    ext w
    simp only [S, mem_union, mem_singleton, mem_sdiff, mem_univ, true_and, mem_insert, not_or]
    tauto
  rw [hU, densityMargin_univ, hprod x, ENNReal.coe_mul, hm_u x, hm_v x, hm_S x]
  ring

/-- Every law with a measurable Gibbs clique factorization is pairwise Markov. -/
theorem MeasurableGibbsFactorizes.densityIsPairwiseMarkov (μ : ∀ v, Measure (X v))
    [∀ v, SigmaFinite (μ v)] {G : SimpleGraph V} {f : (∀ v, X v) → ℝ≥0}
    (hg : MeasurableGibbsFactorizes G f) : DensityIsPairwiseMarkov μ G f := by
  obtain ⟨ψ, hm, hdep, hnonclique, -, hprod⟩ := hg
  intro u v huv hnadj
  let g : (∀ w, X w) → ℝ≥0 := fun y ↦ ∏ C ∈ univ.filter (fun C : Finset V ↦ u ∈ C), ψ C y
  let h : (∀ w, X w) → ℝ≥0 := fun y ↦ ∏ C ∈ univ.filter (fun C : Finset V ↦ u ∉ C), ψ C y
  have hg_m : Measurable g := Finset.measurable_prod _ fun C _ ↦ hm C
  have hh_m : Measurable h := Finset.measurable_prod _ fun C _ ↦ hm C
  have hgp : ∀ y, f y = g y * h y := fun y ↦ by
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
  exact densityCondIndep_of_factorization μ hg_m hh_m huv hdep_g hdep_h hgp

private lemma density_cross_ratio_log_zero (μ : ∀ v, Measure (X v)) [∀ v, SigmaFinite (μ v)]
    [∀ v, NeZero (μ v)] {G : SimpleGraph V} {f : (∀ v, X v) → ℝ≥0} (hf : Measurable f)
    (hpos : ∀ x, 0 < f x) (hfin : ∀ T x, densityMargin μ f T x ≠ ⊤)
    (hpw : DensityIsPairwiseMarkov μ G f) {u v : V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v)
    (y x : ∀ v, X v) :
    Real.log (f (Function.update (Function.update y u (x u)) v (x v))) -
      Real.log (f (Function.update y u (x u))) -
      Real.log (f (Function.update y v (x v))) +
      Real.log (f y) = 0 := by
  let z₁₁ := Function.update (Function.update y u (x u)) v (x v)
  let z₁₀ := Function.update y u (x u)
  let z₀₁ := Function.update y v (x v)
  let z₀₀ := y
  let S : Finset V := univ \ {u, v}
  have hS_union_uv : {u} ∪ {v} ∪ S = univ := by
    ext w
    simp only [S, mem_union, mem_singleton, mem_sdiff, mem_univ, true_and, mem_insert, not_or,
      iff_true]
    tauto
  have hS_agree : ∀ z : ∀ w, X w, (∀ w ∈ S, z w = z₀₀ w) →
      densityMargin μ f S z = densityMargin μ f S z₀₀ := fun z hz ↦
    dependsOn_densityMargin μ f S fun w hw ↦ hz w (Finset.mem_coe.1 hw)
  have hmS₁₁ : densityMargin μ f S z₁₁ = densityMargin μ f S z₀₀ := hS_agree z₁₁ fun w hw ↦ by
    have hw_not := (mem_sdiff.1 hw).2
    simp only [mem_insert, mem_singleton, not_or] at hw_not
    simp [z₁₁, z₀₀, hw_not.1, hw_not.2]
  have hmS₁₀ : densityMargin μ f S z₁₀ = densityMargin μ f S z₀₀ := hS_agree z₁₀ fun w hw ↦ by
    have hw_not := (mem_sdiff.1 hw).2
    simp only [mem_insert, mem_singleton, not_or] at hw_not
    simp [z₁₀, z₀₀, hw_not.1]
  have hmS₀₁ : densityMargin μ f S z₀₁ = densityMargin μ f S z₀₀ := hS_agree z₀₁ fun w hw ↦ by
    have hw_not := (mem_sdiff.1 hw).2
    simp only [mem_insert, mem_singleton, not_or] at hw_not
    simp [z₀₁, z₀₀, hw_not.2]
  have hmu_eq : densityMargin μ f ({u} ∪ S) z₁₁ = densityMargin μ f ({u} ∪ S) z₁₀ := by
    refine dependsOn_densityMargin μ f ({u} ∪ S) fun w hw ↦ ?_
    have hwv : w ≠ v := by
      rcases mem_union.1 (Finset.mem_coe.1 hw) with hwu | hwS
      · rw [mem_singleton.1 hwu]; exact huv
      · have hw_not := (mem_sdiff.1 hwS).2
        simp only [mem_insert, mem_singleton, not_or] at hw_not
        exact hw_not.2
    simp [z₁₁, z₁₀, hwv]
  have hmu_eq' : densityMargin μ f ({u} ∪ S) z₀₁ = densityMargin μ f ({u} ∪ S) z₀₀ := by
    refine dependsOn_densityMargin μ f ({u} ∪ S) fun w hw ↦ ?_
    have hwv : w ≠ v := by
      rcases mem_union.1 (Finset.mem_coe.1 hw) with hwu | hwS
      · rw [mem_singleton.1 hwu]; exact huv
      · have hw_not := (mem_sdiff.1 hwS).2
        simp only [mem_insert, mem_singleton, not_or] at hw_not
        exact hw_not.2
    simp [z₀₁, z₀₀, hwv]
  have hmv_eq : densityMargin μ f ({v} ∪ S) z₁₁ = densityMargin μ f ({v} ∪ S) z₀₁ := by
    refine dependsOn_densityMargin μ f ({v} ∪ S) fun w hw ↦ ?_
    have hwu : w ≠ u := by
      rcases mem_union.1 (Finset.mem_coe.1 hw) with hwv | hwS
      · rw [mem_singleton.1 hwv]; exact huv.symm
      · have hw_not := (mem_sdiff.1 hwS).2
        simp only [mem_insert, mem_singleton, not_or] at hw_not
        exact hw_not.1
    by_cases hwv : w = v
    · subst hwv; simp [z₁₁, z₀₁]
    · simp [z₁₁, z₀₁, hwu, hwv]
  have hmv_eq' : densityMargin μ f ({v} ∪ S) z₁₀ = densityMargin μ f ({v} ∪ S) z₀₀ := by
    refine dependsOn_densityMargin μ f ({v} ∪ S) fun w hw ↦ ?_
    have hwu : w ≠ u := by
      rcases mem_union.1 (Finset.mem_coe.1 hw) with hwv | hwS
      · rw [mem_singleton.1 hwv]; exact huv.symm
      · have hw_not := (mem_sdiff.1 hwS).2
        simp only [mem_insert, mem_singleton, not_or] at hw_not
        exact hw_not.1
    simp [z₁₀, z₀₀, hwu]
  have hcond := hpw u v huv hnadj
  have hc11 := hcond z₁₁
  have hc10 := hcond z₁₀
  have hc01 := hcond z₀₁
  have hc00 := hcond z₀₀
  rw [hS_union_uv, densityMargin_univ] at hc11 hc10 hc01 hc00
  change densityMargin μ f S z₁₁ * (f z₁₁ : ℝ≥0∞) =
      densityMargin μ f ({u} ∪ S) z₁₁ * densityMargin μ f ({v} ∪ S) z₁₁ at hc11
  change densityMargin μ f S z₁₀ * (f z₁₀ : ℝ≥0∞) =
      densityMargin μ f ({u} ∪ S) z₁₀ * densityMargin μ f ({v} ∪ S) z₁₀ at hc10
  change densityMargin μ f S z₀₁ * (f z₀₁ : ℝ≥0∞) =
      densityMargin μ f ({u} ∪ S) z₀₁ * densityMargin μ f ({v} ∪ S) z₀₁ at hc01
  change densityMargin μ f S z₀₀ * (f z₀₀ : ℝ≥0∞) =
      densityMargin μ f ({u} ∪ S) z₀₀ * densityMargin μ f ({v} ∪ S) z₀₀ at hc00
  rw [hmS₁₁] at hc11
  rw [hmS₁₀] at hc10
  rw [hmS₀₁] at hc01
  have hmS_pos : densityMargin μ f S z₀₀ ≠ 0 := (densityMargin_pos μ hf hpos S z₀₀).ne'
  have hmS_fin : densityMargin μ f S z₀₀ ≠ ⊤ := hfin S z₀₀
  have hmul :
      (densityMargin μ f S z₀₀ * (f z₁₁ : ℝ≥0∞)) * (densityMargin μ f S z₀₀ * (f z₀₀ : ℝ≥0∞)) =
        (densityMargin μ f S z₀₀ * (f z₁₀ : ℝ≥0∞)) *
          (densityMargin μ f S z₀₀ * (f z₀₁ : ℝ≥0∞)) := by
    rw [hc11, hc00, hc10, hc01, hmu_eq, hmu_eq', hmv_eq, hmv_eq']
    ring
  have hsq_pos : densityMargin μ f S z₀₀ * densityMargin μ f S z₀₀ ≠ 0 :=
    mul_ne_zero hmS_pos hmS_pos
  have hsq_fin : densityMargin μ f S z₀₀ * densityMargin μ f S z₀₀ ≠ ⊤ :=
    ENNReal.mul_ne_top hmS_fin hmS_fin
  have h_enn :
      (densityMargin μ f S z₀₀ * densityMargin μ f S z₀₀) * ((f z₁₁ : ℝ≥0∞) * (f z₀₀ : ℝ≥0∞)) =
        (densityMargin μ f S z₀₀ * densityMargin μ f S z₀₀) *
          ((f z₁₀ : ℝ≥0∞) * (f z₀₁ : ℝ≥0∞)) := by
    calc (densityMargin μ f S z₀₀ * densityMargin μ f S z₀₀) * ((f z₁₁ : ℝ≥0∞) * (f z₀₀ : ℝ≥0∞))
        = (densityMargin μ f S z₀₀ * (f z₁₁ : ℝ≥0∞)) *
            (densityMargin μ f S z₀₀ * (f z₀₀ : ℝ≥0∞)) := by ring
      _ = (densityMargin μ f S z₀₀ * (f z₁₀ : ℝ≥0∞)) *
            (densityMargin μ f S z₀₀ * (f z₀₁ : ℝ≥0∞)) := hmul
      _ = (densityMargin μ f S z₀₀ * densityMargin μ f S z₀₀) *
            ((f z₁₀ : ℝ≥0∞) * (f z₀₁ : ℝ≥0∞)) := by ring
  have hf_enn : (f z₁₁ : ℝ≥0∞) * (f z₀₀ : ℝ≥0∞) = (f z₁₀ : ℝ≥0∞) * (f z₀₁ : ℝ≥0∞) :=
    ennreal_mul_left_cancel hsq_pos hsq_fin h_enn
  have hf_real : (f z₁₁ : ℝ) * (f z₀₀ : ℝ) = (f z₁₀ : ℝ) * (f z₀₁ : ℝ) := by
    have hnn : f z₁₁ * f z₀₀ = f z₁₀ * f z₀₁ := by
      exact_mod_cast hf_enn
    exact_mod_cast hnn
  have hlog :
      Real.log ((f z₁₁ : ℝ) * (f z₀₀ : ℝ)) = Real.log ((f z₁₀ : ℝ) * (f z₀₁ : ℝ)) :=
    congrArg Real.log hf_real
  rw [Real.log_mul (by exact_mod_cast (hpos z₁₁).ne') (by exact_mod_cast (hpos z₀₀).ne'),
    Real.log_mul (by exact_mod_cast (hpos z₁₀).ne') (by exact_mod_cast (hpos z₀₁).ne')] at hlog
  change Real.log (f z₁₁) - Real.log (f z₁₀) - Real.log (f z₀₁) + Real.log (f z₀₀) = 0
  linarith

/-- **Pairwise Markov Implies Measurable Gibbs Factorization for Continuous Positive Densities**
(half of continuous Hammersley–Clifford). -/
theorem DensityIsPairwiseMarkov.measurableGibbsFactorizes_of_pos (μ : ∀ v, Measure (X v))
    [∀ v, SigmaFinite (μ v)] [∀ v, NeZero (μ v)] [∀ v, Nonempty (X v)]
    {G : SimpleGraph V} {f : (∀ v, X v) → ℝ≥0} (hf : Measurable f) (hpos : ∀ x, 0 < f x)
    (hfin : ∀ T x, densityMargin μ f T x ≠ ⊤) (hpw : DensityIsPairwiseMarkov μ G f) :
    MeasurableGibbsFactorizes G f := by
  classical
  let x₀ : ∀ v, X v := fun v ↦ Classical.arbitrary (X v)
  let ψ : Finset V → (∀ v, X v) → ℝ≥0 := fun C x ↦
    Real.toNNReal (Real.exp (if IsClique G C then mobiusPotential f x₀ C x else 0))
  have hcross : ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v → ∀ y x : ∀ v, X v,
      Real.log (f (Function.update (Function.update y u (x u)) v (x v))) -
        Real.log (f (Function.update y u (x u))) -
        Real.log (f (Function.update y v (x v))) +
        Real.log (f y) = 0 :=
    fun _ _ huv hnadj y x ↦ density_cross_ratio_log_zero μ hf hpos hfin hpw huv hnadj y x
  have hm_mob : ∀ C : Finset V, Measurable (mobiusPotential f x₀ C) := fun C ↦ by
    refine Finset.measurable_sum _ fun B _ ↦ measurable_const.mul ?_
    have hov_m : Measurable (override x₀ B) := by
      refine Measurable.of_eval fun v ↦ ?_
      by_cases hvB : v ∈ B
      · simp only [override, hvB]
        exact measurable_pi_apply v
      · simp only [override, hvB]
        exact measurable_const
    exact Real.measurable_log.comp (NNReal.continuous_coe.measurable.comp (hf.comp hov_m))
  refine ⟨ψ, ?_, ?_, ?_, ?_, ?_⟩
  · intro C
    by_cases hC : IsClique G C
    · simp only [ψ, hC, ↓reduceIte]
      exact continuous_real_toNNReal.measurable.comp (Real.measurable_exp.comp (hm_mob C))
    · simp only [ψ, hC, ↓reduceIte, Real.exp_zero, Real.toNNReal_one]
      exact measurable_const
  · intro C x x' hxx'
    apply NNReal.coe_injective
    dsimp only [ψ]
    rw [Real.coe_toNNReal _ (Real.exp_pos _).le, Real.coe_toNNReal _ (Real.exp_pos _).le]
    split_ifs
    · exact congrArg Real.exp (dependsOn_mobiusPotential f x₀ C hxx')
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
    have hterm : ∀ C : Finset V, (ψ C x : ℝ) = Real.exp (mobiusPotential f x₀ C x) := by
      intro C
      dsimp only [ψ]
      rw [Real.coe_toNNReal _ (Real.exp_pos _).le]
      split_ifs with hC
      · rfl
      · rw [mobiusPotential_eq_zero_of_cross_ratio hcross x₀ hC x]
    simp_rw [hterm, ← Real.exp_sum, sum_mobiusPotential_eq_log]
    exact (Real.exp_log (NNReal.coe_pos.2 (hpos x))).symm

/-- **Hammersley–Clifford Theorem for Continuous / General Positive Densities**
(Wasserman, Theorem 18.4 / §18.3): a measurable strictly positive density `f` with finite
marginals Gibbs-factorizes over `G` iff it satisfies the pairwise Markov property. -/
theorem density_hammersley_clifford (μ : ∀ v, Measure (X v)) [∀ v, SigmaFinite (μ v)]
    [∀ v, NeZero (μ v)] [∀ v, Nonempty (X v)] {G : SimpleGraph V} {f : (∀ v, X v) → ℝ≥0}
    (hf : Measurable f) (hpos : ∀ x, 0 < f x) (hfin : ∀ T x, densityMargin μ f T x ≠ ⊤) :
    MeasurableGibbsFactorizes G f ↔ DensityIsPairwiseMarkov μ G f :=
  ⟨fun hg ↦ hg.densityIsPairwiseMarkov μ,
    DensityIsPairwiseMarkov.measurableGibbsFactorizes_of_pos μ hf hpos hfin⟩

/-- **Hammersley–Clifford Theorem for Continuous / General Positive Densities (Global Form)**. -/
theorem density_gibbsFactorizes_iff_globalMarkov_of_pos (μ : ∀ v, Measure (X v))
    [∀ v, SigmaFinite (μ v)] [∀ v, NeZero (μ v)] [∀ v, Nonempty (X v)] {G : SimpleGraph V}
    {f : (∀ v, X v) → ℝ≥0} (hf : Measurable f) (hpos : ∀ x, 0 < f x)
    (hfin : ∀ T x, densityMargin μ f T x ≠ ⊤) :
    MeasurableGibbsFactorizes G f ↔ DensityIsGlobalMarkov μ G f :=
  (density_hammersley_clifford μ hf hpos hfin).trans
    (densityPairwiseMarkov_iff_globalMarkov_of_pos μ hf hpos hfin)

/-- **Hammersley–Clifford Theorem for Continuous / General Positive Densities (Local Form)**. -/
theorem density_gibbsFactorizes_iff_localMarkov_of_pos (μ : ∀ v, Measure (X v))
    [∀ v, SigmaFinite (μ v)] [∀ v, NeZero (μ v)] [∀ v, Nonempty (X v)] {G : SimpleGraph V}
    [∀ v, Fintype (G.neighborSet v)] {f : (∀ v, X v) → ℝ≥0} (hf : Measurable f)
    (hpos : ∀ x, 0 < f x) (hfin : ∀ T x, densityMargin μ f T x ≠ ⊤) :
    MeasurableGibbsFactorizes G f ↔ DensityIsLocalMarkov μ G f :=
  (density_hammersley_clifford μ hf hpos hfin).trans
    (densityPairwiseMarkov_iff_localMarkov_of_pos μ hf hpos hfin)

end DensityHammersleyClifford

section BridgesAndGGM

open scoped Matrix

/-- **Discrete Counting-Measure Marginal Bridge**: under `Measure.count` on finite alphabets,
`densityMargin` equals the finite-sum marginal `TauCeti.GraphicalModel.margin`. -/
theorem densityMargin_count_eq_margin {V : Type*} [Fintype V] [DecidableEq V]
    {X : V → Type*} [∀ v, MeasurableSpace (X v)] [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    [∀ v, MeasurableSingletonClass (X v)] (f : (∀ v, X v) → ℝ≥0) (S : Finset V)
    (x : ∀ v, X v) :
    densityMargin (fun _ ↦ Measure.count) f S x = (margin f S x : ℝ≥0∞) := by
  rw [densityMargin, lintegral_countable']
  have hsing : ∀ y : ∀ w : {w : V // w ∉ S}, X w,
      (Measure.pi fun _ : {w : V // w ∉ S} ↦ (Measure.count : Measure (X _))) {y} = 1 := by
    intro y
    rw [Measure.pi_singleton]
    simp [Measure.count_singleton']
  simp_rw [hsing, mul_one, tsum_fintype, margin_def, ENNReal.ofNNReal_finsetSum]
  refine Finset.sum_bij (fun y _ ↦ mergeOut S x y) ?_ ?_ ?_ ?_
  · intro y _
    refine mem_filter.2 ⟨mem_univ _, fun v hv ↦ ?_⟩
    simp [mergeOut, hv]
  · intro y₁ _ y₂ _ heq
    ext ⟨v, hv⟩
    have hv_eq := congrFun heq v
    simpa [mergeOut, hv] using hv_eq
  · intro z hz
    have hzS := (mem_filter.1 hz).2
    refine ⟨fun ⟨v, _⟩ ↦ z v, mem_univ _, ?_⟩
    ext v
    by_cases hv : v ∈ S
    · simp [mergeOut, hv, hzS v hv]
    · simp [mergeOut, hv]
  · intro _ _; rfl

/-- **Discrete Counting-Measure Conditional Independence Bridge**:
under `Measure.count` on finite alphabets, `DensityCondIndep` is equivalent to `CondIndep`. -/
theorem densityCondIndep_count_iff_condIndep {V : Type*} [Fintype V] [DecidableEq V]
    {X : V → Type*} [∀ v, MeasurableSpace (X v)] [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    [∀ v, MeasurableSingletonClass (X v)] (f : (∀ v, X v) → ℝ≥0) (A B S : Finset V) :
    DensityCondIndep (fun _ ↦ Measure.count) f A B S ↔ CondIndep f A B S := by
  rw [TauCeti.GraphicalModel.condIndep_iff]
  simp only [DensityCondIndep, densityMargin_count_eq_margin, ← ENNReal.coe_mul, ENNReal.coe_inj]

/-- **Almost-Everywhere Density Conditional Independence** (Wasserman, §17.1–§17.2 & §18.1):
`DensityCondIndepAE μ f A B S` holds when `m(S) * m(A ∪ B ∪ S) = m(A ∪ S) * m(B ∪ S)`
holds `Measure.pi μ`-almost everywhere. -/
def DensityCondIndepAE {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
    [∀ v, MeasurableSpace (X v)] (μ : ∀ v, Measure (X v)) (f : (∀ v, X v) → ℝ≥0)
    (A B S : Finset V) : Prop :=
  ∀ᵐ x ∂Measure.pi μ,
    densityMargin μ f S x * densityMargin μ f (A ∪ B ∪ S) x =
      densityMargin μ f (A ∪ S) x * densityMargin μ f (B ∪ S) x

private lemma nonempty_of_isProbabilityMeasure_withDensity {V : Type*} [Fintype V]
    {X : V → Type*} [∀ v, MeasurableSpace (X v)] (μ : ∀ v, Measure (X v))
    (f : (∀ v, X v) → ℝ≥0)
    [hP : IsProbabilityMeasure ((Measure.pi μ).withDensity fun x ↦ (f x : ℝ≥0∞))] :
    ∀ v, Nonempty (X v) := fun v ↦ by
  by_contra! hv
  have h1 := hP.measure_univ
  rw [show (Set.univ : Set (∀ v, X v)) = ∅ from
      Set.eq_empty_of_forall_notMem fun x _ ↦ hv.elim (x v), measure_empty] at h1
  exact zero_ne_one h1

private lemma split_pi_lintegral {V : Type*} [Fintype V] [DecidableEq V]
    {X : V → Type*} [∀ v, MeasurableSpace (X v)]
    (μ : ∀ v, Measure (X v)) [∀ v, SigmaFinite (μ v)]
    (x₀ : ∀ v, X v) (T : Finset V) (G : (∀ v, X v) → ℝ≥0∞) (hG : Measurable G) :
    (∫⁻ x, G x ∂Measure.pi μ) =
      ∫⁻ y : ∀ v : {v : V // v ∈ T}, X v.val,
        ∫⁻ z : ∀ v : {v : V // v ∉ T}, X v.val,
          G (mergeOut T (mergeIn T x₀ y) z)
          ∂Measure.pi (fun w : {w : V // w ∉ T} ↦ μ w.val)
        ∂Measure.pi (fun w : {w : V // w ∈ T} ↦ μ w.val) := by
  let Ψ := MeasurableEquiv.piEquivPiSubtypeProd X (fun v ↦ v ∈ T)
  have hmp := measurePreserving_piEquivPiSubtypeProd μ (fun v ↦ v ∈ T)
  have hG' : Measurable (fun p : (∀ v : {v : V // v ∈ T}, X v.val) ×
      (∀ v : {v : V // v ∉ T}, X v.val) ↦ G (mergeOut T (mergeIn T x₀ p.fst) p.snd)) := by
    refine hG.comp (Measurable.of_eval fun v ↦ ?_)
    by_cases hvT : v ∈ T
    · simp only [mergeOut, mergeIn, hvT, ↓reduceDIte]
      exact (measurable_pi_apply (⟨v, hvT⟩ : {v : V // v ∈ T})).comp measurable_fst
    · simp only [mergeOut, hvT, ↓reduceDIte]
      exact (measurable_pi_apply (⟨v, hvT⟩ : {v : V // v ∉ T})).comp measurable_snd
  let GP : (∀ v : {v : V // v ∈ T}, X v.val) × (∀ v : {v : V // v ∉ T}, X v.val) → ℝ≥0∞ :=
    fun p ↦ G (mergeOut T (mergeIn T x₀ p.fst) p.snd)
  have hcomp : ∀ x : ∀ v, X v, GP (Ψ x) = G x := by
    intro x
    dsimp only [GP]
    congr 1
    ext v
    by_cases hvT : v ∈ T
    · simp only [mergeOut, mergeIn, hvT, ↓reduceDIte]
      rfl
    · simp only [mergeOut, hvT, ↓reduceDIte]
      rfl
  rw [show (∫⁻ x, G x ∂Measure.pi μ) = ∫⁻ x, GP (Ψ x) ∂Measure.pi μ from
      lintegral_congr fun x ↦ (hcomp x).symm,
    hmp.lintegral_comp_emb Ψ.measurableEmbedding GP, lintegral_prod GP hG'.aemeasurable]
  convert rfl

private lemma densityMargin_ne_top_ae_slice {V : Type*} [Fintype V] [DecidableEq V]
    {X : V → Type*} [∀ v, MeasurableSpace (X v)]
    (μ : ∀ v, Measure (X v)) [∀ v, SigmaFinite (μ v)]
    {f : (∀ v, X v) → ℝ≥0} (hf : Measurable f) (x₀ : ∀ v, X v)
    [IsProbabilityMeasure ((Measure.pi μ).withDensity fun x ↦ (f x : ℝ≥0∞))] (T : Finset V) :
    ∀ᵐ y : ∀ v : {v : V // v ∈ T}, X v.val
      ∂Measure.pi (fun w : {w : V // w ∈ T} ↦ μ w.val),
      densityMargin μ f T (mergeIn T x₀ y) ≠ ⊤ := by
  have hint_eq_one : ∫⁻ x : ∀ v, X v, (f x : ℝ≥0∞) ∂Measure.pi μ = 1 := by
    rw [← setLIntegral_univ, ← withDensity_apply _ .univ, measure_univ]
  have hint_T :
      ∫⁻ y : ∀ v : {v : V // v ∈ T}, X v.val, densityMargin μ f T (mergeIn T x₀ y)
        ∂Measure.pi (fun w : {w : V // w ∈ T} ↦ μ w.val) = 1 := by
    change ∫⁻ y, ∫⁻ z, (f (mergeOut T (mergeIn T x₀ y) z) : ℝ≥0∞)
        ∂Measure.pi (fun w : {w : V // w ∉ T} ↦ μ w.val)
        ∂Measure.pi (fun w : {w : V // w ∈ T} ↦ μ w.val) = 1
    rw [← split_pi_lintegral μ x₀ T (fun x ↦ (f x : ℝ≥0∞))
      (measurable_coe_nnreal_ennreal.comp hf)]
    exact hint_eq_one
  have hm : Measurable (fun y : ∀ v : {v : V // v ∈ T}, X v.val ↦
      densityMargin μ f T (mergeIn T x₀ y)) :=
    (measurable_densityMargin μ hf T).comp (measurable_mergeIn T x₀)
  exact (ae_lt_top hm (hint_T ▸ ENNReal.one_ne_top)).mono fun _ hy ↦ hy.ne

/-- **A.e. Finite Marginals for Probability Densities**: if `(Measure.pi μ).withDensity (f ·)`
is a probability measure wrt a `σ`-finite product measure `Measure.pi μ`, then every coordinate
marginal `densityMargin μ f T` is finite `Measure.pi μ`-a.e. -/
theorem densityMargin_ne_top_ae_of_isProbabilityMeasure {V : Type*} [Fintype V] [DecidableEq V]
    {X : V → Type*} [∀ v, MeasurableSpace (X v)]
    (μ : ∀ v, Measure (X v)) [∀ v, SigmaFinite (μ v)]
    {f : (∀ v, X v) → ℝ≥0} (hf : Measurable f)
    [IsProbabilityMeasure ((Measure.pi μ).withDensity fun x ↦ (f x : ℝ≥0∞))] (T : Finset V) :
    ∀ᵐ x ∂Measure.pi μ, densityMargin μ f T x ≠ ⊤ := by
  have hne : ∀ v : V, Nonempty (X v) := nonempty_of_isProbabilityMeasure_withDensity μ f
  let x₀ : ∀ v, X v := fun v ↦ Classical.arbitrary (X v)
  have hmp := measurePreserving_piEquivPiSubtypeProd μ (fun v ↦ v ∈ T)
  have hyT := densityMargin_ne_top_ae_slice μ hf x₀ T
  have hpi : ∀ᵐ x ∂Measure.pi μ,
      densityMargin μ f T (mergeIn T x₀ (fun w : {v : V // v ∈ T} ↦ x w.val)) ≠ ⊤ :=
    hmp.quasiMeasurePreserving.ae (by convert Measure.quasiMeasurePreserving_fst.ae hyT)
  refine hpi.mono fun x hx ↦ ?_
  have hdep : densityMargin μ f T (mergeIn T x₀ (fun w : {v : V // v ∈ T} ↦ x w.val)) =
      densityMargin μ f T x :=
    dependsOn_densityMargin μ f T fun v hvT ↦ by simp [mergeIn, Finset.mem_coe.mp hvT]
  rwa [hdep] at hx

private lemma neZero_of_isProbabilityMeasure_withDensity {V : Type*} [Fintype V]
    {X : V → Type*} [∀ v, MeasurableSpace (X v)]
    (μ : ∀ v, Measure (X v)) [∀ v, SigmaFinite (μ v)] (f : (∀ v, X v) → ℝ≥0)
    [hP : IsProbabilityMeasure ((Measure.pi μ).withDensity fun x ↦ (f x : ℝ≥0∞))] :
    ∀ v : V, NeZero (μ v) := by
  intro v
  refine ⟨fun h0 ↦ ?_⟩
  have hpi0 : (Measure.pi μ) Set.univ = 0 := by
    rw [Measure.pi_univ]
    exact Finset.prod_eq_zero (Finset.mem_univ v) (by simp [h0])
  have hP0 : ((Measure.pi μ).withDensity fun x ↦ (f x : ℝ≥0∞)) Set.univ = 0 :=
    withDensity_absolutelyContinuous _ _ hpi0
  have h1 := hP.measure_univ
  rw [hP0] at h1
  exact zero_ne_one h1

private lemma pi_rest_ne_zero {V : Type*} [Fintype V] [DecidableEq V]
    {X : V → Type*} [∀ v, MeasurableSpace (X v)]
    (μ : ∀ v, Measure (X v)) [∀ v, SigmaFinite (μ v)] [∀ v, NeZero (μ v)] (E : Finset V) :
    Measure.pi (fun w : {w : V // w ∉ E} ↦ μ w.val) ≠ 0 := by
  intro h0
  have huniv : Measure.pi (fun w : {w : V // w ∉ E} ↦ μ w.val) Set.univ = 0 := by
    rw [h0]
    rfl
  rw [Measure.pi_univ, Finset.prod_eq_zero_iff] at huniv
  rcases huniv with ⟨w, _, hw⟩
  exact NeZero.ne (μ w.val) (Measure.measure_univ_eq_zero.mp hw)

private lemma condExp_piPreimage_eq_densityMargin_div {V : Type*} [Fintype V] [DecidableEq V]
    {X : V → Type*} [∀ v, MeasurableSpace (X v)] [∀ v, StandardBorelSpace (X v)]
    (μ : ∀ v, Measure (X v)) [∀ v, SigmaFinite (μ v)]
    {f : (∀ v, X v) → ℝ≥0} (hf : Measurable f) (x₀ : ∀ v, X v)
    [IsProbabilityMeasure ((Measure.pi μ).withDensity fun x ↦ (f x : ℝ≥0∞))]
    (S T : Finset V) (hTS : Disjoint T S)
    (E₀ : Set (∀ v : {v : V // v ∈ T}, X v.val)) (hE₀ : MeasurableSet E₀) :
    let P : Measure (∀ v, X v) := (Measure.pi μ).withDensity fun x ↦ (f x : ℝ≥0∞)
    let πS : (∀ v, X v) → (∀ v : {v : V // v ∈ S}, X v.val) := fun x v ↦ x v.val
    let πT : (∀ v, X v) → (∀ v : {v : V // v ∈ T}, X v.val) := fun x v ↦ x v.val
    let N_val := fun x ↦ ∫⁻ y : ∀ v : {v : V // v ∈ T}, X v.val,
      E₀.indicator (fun y ↦ densityMargin μ f (T ∪ S) (mergeIn T (mergeIn S x₀ (πS x)) y)) y
      ∂Measure.pi (fun w : {w : V // w ∈ T} ↦ μ w.val)
    P⟦πT ⁻¹' E₀ | MeasurableSpace.comap πS inferInstance⟧ =ᵐ[P]
      fun x ↦ (N_val x / densityMargin μ f S (mergeIn S x₀ (πS x))).toReal := by
  intro P πS πT N_val
  let g_fn : (∀ v, X v) → ℝ := fun x ↦
    (N_val x / densityMargin μ f S (mergeIn S x₀ (πS x))).toReal
  have hπS : Measurable πS := Measurable.of_eval fun v ↦ measurable_pi_apply v.val
  have hπT : Measurable πT := Measurable.of_eval fun v ↦ measurable_pi_apply v.val
  have hmS : MeasurableSpace.comap πS inferInstance ≤ _ := hπS.comap_le
  have hE_ind : Integrable ((πT ⁻¹' E₀).indicator (1 : (∀ v, X v) → ℝ)) P :=
    (integrable_const (1 : ℝ)).indicator (hπT hE₀)
  have hmS_agree : ∀ x : ∀ v, X v,
      densityMargin μ f S (mergeIn S x₀ (πS x)) = densityMargin μ f S x := fun x ↦
    dependsOn_densityMargin μ f S fun v hvS ↦ by simp [mergeIn, Finset.mem_coe.mp hvS, πS]
  have hN_le : ∀ x : ∀ v, X v, N_val x ≤ densityMargin μ f S x := by
    intro x
    have hmono : N_val x ≤ ∫⁻ y : ∀ v : {v : V // v ∈ T}, X v.val,
        densityMargin μ f (T ∪ S) (mergeIn T (mergeIn S x₀ (πS x)) y)
        ∂Measure.pi (fun w : {w : V // w ∈ T} ↦ μ w.val) :=
      lintegral_mono fun y ↦ Set.indicator_le_self _ _ _
    have hsdiff : (T ∪ S) \ T = S := Finset.union_sdiff_cancel_left hTS
    have hint := lintegral_densityMargin_eq_densityMargin_sdiff μ hf
      (subset_union_left : T ⊆ T ∪ S) (mergeIn S x₀ (πS x))
    rw [hsdiff, hmS_agree] at hint
    exact hmono.trans_eq hint
  have hN_meas_yS :
      Measurable (fun yS : ∀ v : {v : V // v ∈ S}, X v.val ↦
        ∫⁻ yT : ∀ v : {v : V // v ∈ T}, X v.val,
          E₀.indicator (fun yT ↦ densityMargin μ f (T ∪ S) (mergeIn T (mergeIn S x₀ yS) yT)) yT
          ∂Measure.pi (fun w : {w : V // w ∈ T} ↦ μ w.val)) := by
    have hm_pair : Measurable (fun p : (∀ v : {v : V // v ∈ S}, X v.val) ×
        (∀ v : {v : V // v ∈ T}, X v.val) ↦
        E₀.indicator (fun yT ↦ densityMargin μ f (T ∪ S) (mergeIn T (mergeIn S x₀ p.fst) yT))
          p.snd) := by
      refine Measurable.indicator ?_ (measurable_snd hE₀)
      refine (measurable_densityMargin μ hf (T ∪ S)).comp (Measurable.of_eval fun v ↦ ?_)
      by_cases hvT : v ∈ T
      · simp only [mergeIn, hvT, ↓reduceDIte]
        exact (measurable_pi_apply (⟨v, hvT⟩ : {v : V // v ∈ T})).comp measurable_snd
      · by_cases hvS : v ∈ S
        · simp only [mergeIn, hvT, hvS, ↓reduceDIte]
          exact (measurable_pi_apply (⟨v, hvS⟩ : {v : V // v ∈ S})).comp measurable_fst
        · simp only [mergeIn, hvT, hvS, ↓reduceDIte]
          exact measurable_const
    exact hm_pair.lintegral_prod_right'
  have hS_meas_yS :
      Measurable (fun yS : ∀ v : {v : V // v ∈ S}, X v.val ↦
        densityMargin μ f S (mergeIn S x₀ yS)) :=
    (measurable_densityMargin μ hf S).comp (measurable_mergeIn S x₀)
  have hg_sm : StronglyMeasurable[MeasurableSpace.comap πS inferInstance] g_fn := by
    let hS_fn : (∀ v : {v : V // v ∈ S}, X v.val) → ℝ := fun yS ↦
      ((∫⁻ yT : ∀ v : {v : V // v ∈ T}, X v.val,
          E₀.indicator (fun yT ↦ densityMargin μ f (T ∪ S) (mergeIn T (mergeIn S x₀ yS) yT)) yT
          ∂Measure.pi (fun w : {w : V // w ∈ T} ↦ μ w.val)) /
        densityMargin μ f S (mergeIn S x₀ yS)).toReal
    exact (hN_meas_yS.div hS_meas_yS).ennreal_toReal.stronglyMeasurable.comp_measurable
      (comap_measurable πS)
  have hg_bd : ∀ x : ∀ v, X v, g_fn x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦ by
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    have hdiv_le : N_val x / densityMargin μ f S (mergeIn S x₀ (πS x)) ≤ 1 := by
      rw [hmS_agree]
      exact ENNReal.div_le_of_le_mul (by simpa [one_mul] using hN_le x)
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hdiv_le)
  have hg_int : Integrable g_fn P :=
    Integrable.of_mem_Icc 0 1 (hg_sm.mono hmS).aemeasurable (ae_of_all _ fun x ↦ hg_bd x)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hmS hE_ind
    (fun _ _ _ ↦ hg_int.integrableOn) (fun s hs _ ↦ ?_) hg_sm.aestronglyMeasurable).symm
  rcases hs with ⟨U₀, hU₀, rfl⟩
  have hg_lint :
      (∫ x in πS ⁻¹' U₀, g_fn x ∂P) = (∫⁻ x in πS ⁻¹' U₀, ENNReal.ofReal (g_fn x) ∂P).toReal :=
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x ↦ (hg_bd x).left)
      ((hg_sm.mono hmS).aestronglyMeasurable.restrict)
  have hrhs_lint :
      (∫ x in πS ⁻¹' U₀, (πT ⁻¹' E₀).indicator (1 : (∀ v, X v) → ℝ) x ∂P) =
        (P (πS ⁻¹' U₀ ∩ πT ⁻¹' E₀)).toReal := by
    have hnn : ∀ᵐ x ∂P.restrict (πS ⁻¹' U₀),
        0 ≤ (πT ⁻¹' E₀).indicator (1 : (∀ v, X v) → ℝ) x :=
      ae_of_all _ fun x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
    rw [integral_eq_lintegral_of_nonneg_ae hnn hE_ind.aestronglyMeasurable.restrict]
    have hind_eq : ∀ x, ENNReal.ofReal ((πT ⁻¹' E₀).indicator (1 : (∀ v, X v) → ℝ) x) =
        (πT ⁻¹' E₀).indicator 1 x := fun x ↦ by
      by_cases hx : x ∈ πT ⁻¹' E₀ <;> simp [hx]
    simp_rw [hind_eq]
    rw [setLIntegral_indicator (hπT hE₀)]
    simp [Set.inter_comm]
  rw [hg_lint, hrhs_lint]
  congr 1
  have hofReal_eq : ∀ x, ENNReal.ofReal (g_fn x) =
      N_val x / densityMargin μ f S (mergeIn S x₀ (πS x)) := fun x ↦ by
    refine ENNReal.ofReal_toReal ?_
    rw [hmS_agree]
    exact ne_top_of_le_ne_top ENNReal.one_ne_top
      (ENNReal.div_le_of_le_mul (by simpa [one_mul] using hN_le x))
  simp_rw [hofReal_eq]
  let φ_left : (∀ v, X v) → ℝ≥0∞ := (πS ⁻¹' U₀).indicator
    (fun x ↦ N_val x / densityMargin μ f S (mergeIn S x₀ (πS x)))
  have hφ_left_meas : Measurable φ_left :=
    Measurable.indicator ((hN_meas_yS.comp hπS).div (hS_meas_yS.comp hπS)) (hπS hU₀)
  have h_lhs_eq :
      (∫⁻ x in πS ⁻¹' U₀, N_val x / densityMargin μ f S (mergeIn S x₀ (πS x)) ∂P) =
        ∫⁻ yS : ∀ v : {v : V // v ∈ S}, X v.val, U₀.indicator (fun yS ↦
          ∫⁻ yT : ∀ v : {v : V // v ∈ T}, X v.val, E₀.indicator
            (fun yT ↦ densityMargin μ f (T ∪ S) (mergeIn T (mergeIn S x₀ yS) yT)) yT
            ∂Measure.pi (fun w : {w : V // w ∈ T} ↦ μ w.val)) yS
          ∂Measure.pi (fun w : {w : V // w ∈ S} ↦ μ w.val) := by
    rw [← lintegral_indicator (hπS hU₀)]
    change (∫⁻ x, φ_left x ∂(Measure.pi μ).withDensity fun x ↦ (f x : ℝ≥0∞)) = _
    have hf_enn : Measurable (fun x : ∀ v, X v ↦ (f x : ℝ≥0∞)) :=
      measurable_coe_nnreal_ennreal.comp hf
    let F_lhs : (∀ v, X v) → ℝ≥0∞ := fun x ↦ (f x : ℝ≥0∞) * φ_left x
    have hF_lhs_meas : Measurable F_lhs := hf_enn.mul hφ_left_meas
    rw [lintegral_withDensity_eq_lintegral_mul _ hf_enn hφ_left_meas]
    change (∫⁻ x, F_lhs x ∂Measure.pi μ) = _
    rw [split_pi_lintegral μ x₀ S F_lhs hF_lhs_meas]
    refine lintegral_congr_ae ?_
    filter_upwards [densityMargin_ne_top_ae_slice μ hf x₀ S] with yS hyS_fin
    dsimp only [F_lhs]
    have hmerge_πS : ∀ z : ∀ v : {v : V // v ∉ S}, X v.val,
        πS (mergeOut S (mergeIn S x₀ yS) z) = yS := fun z ↦ by
      ext ⟨v, hvS⟩
      simp [πS, mergeOut, mergeIn, hvS]
    by_cases hyS : yS ∈ U₀
    · by_cases hm0 : densityMargin μ f S (mergeIn S x₀ yS) = 0
      · have hzero_z : ∀ z : ∀ v : {v : V // v ∉ S}, X v.val,
            φ_left (mergeOut S (mergeIn S x₀ yS) z) = 0 := fun z ↦ by
          have hz_mem : mergeOut S (mergeIn S x₀ yS) z ∈ πS ⁻¹' U₀ := by
            rw [Set.mem_preimage, hmerge_πS z]
            exact hyS
          have hz_x : densityMargin μ f S (mergeIn S x₀ (πS (mergeOut S (mergeIn S x₀ yS) z))) =
              0 := by
            rw [hmerge_πS z]; exact hm0
          have hN_zero : N_val (mergeOut S (mergeIn S x₀ yS) z) = 0 := by
            refine le_antisymm ?_ zero_le
            calc N_val (mergeOut S (mergeIn S x₀ yS) z)
                ≤ densityMargin μ f S (mergeOut S (mergeIn S x₀ yS) z) := hN_le _
              _ = densityMargin μ f S (mergeIn S x₀ (πS (mergeOut S (mergeIn S x₀ yS) z))) :=
                  (hmS_agree _).symm
              _ = 0 := hz_x
          simp only [φ_left, Set.indicator_of_mem hz_mem, hz_x, hN_zero, ENNReal.zero_div]
        have hrhs_zero : (∫⁻ yT : ∀ v : {v : V // v ∈ T}, X v.val, E₀.indicator (fun yT ↦
            densityMargin μ f (T ∪ S) (mergeIn T (mergeIn S x₀ yS) yT)) yT
            ∂Measure.pi (fun w : {w : V // w ∈ T} ↦ μ w.val)) = 0 := by
          refine le_antisymm ?_ zero_le
          have hsdiff : (T ∪ S) \ T = S := Finset.union_sdiff_cancel_left hTS
          calc (∫⁻ yT : ∀ v : {v : V // v ∈ T}, X v.val, E₀.indicator (fun yT ↦
                densityMargin μ f (T ∪ S) (mergeIn T (mergeIn S x₀ yS) yT)) yT
                ∂Measure.pi (fun w : {w : V // w ∈ T} ↦ μ w.val))
              ≤ ∫⁻ yT, densityMargin μ f (T ∪ S) (mergeIn T (mergeIn S x₀ yS) yT)
                  ∂Measure.pi (fun w : {w : V // w ∈ T} ↦ μ w.val) :=
                lintegral_mono fun yT ↦ Set.indicator_le_self _ _ _
            _ = densityMargin μ f S (mergeIn S x₀ yS) := by
                rw [lintegral_densityMargin_eq_densityMargin_sdiff μ hf
                  (subset_union_left : T ⊆ T ∪ S), hsdiff]
            _ = 0 := hm0
        simp only [hzero_z, mul_zero, lintegral_zero, Set.indicator_of_mem hyS, hrhs_zero]
      · have hconst : ∀ z : ∀ v : {v : V // v ∉ S}, X v.val,
            φ_left (mergeOut S (mergeIn S x₀ yS) z) =
              (∫⁻ yT : ∀ v : {v : V // v ∈ T}, X v.val, E₀.indicator (fun yT ↦
                densityMargin μ f (T ∪ S) (mergeIn T (mergeIn S x₀ yS) yT)) yT
                ∂Measure.pi (fun w : {w : V // w ∈ T} ↦ μ w.val)) /
                densityMargin μ f S (mergeIn S x₀ yS) := fun z ↦ by
          have hz_mem : mergeOut S (mergeIn S x₀ yS) z ∈ πS ⁻¹' U₀ := by
            rw [Set.mem_preimage, hmerge_πS z]
            exact hyS
          simp only [φ_left, Set.indicator_of_mem hz_mem, N_val, hmerge_πS z]
        simp_rw [hconst, mul_comm (f _ : ℝ≥0∞)]
        have hf_out : Measurable
            (fun z : ∀ v : {v : V // v ∉ S}, X v.val ↦
              (f (mergeOut S (mergeIn S x₀ yS) z) : ℝ≥0∞)) :=
          measurable_coe_nnreal_ennreal.comp
            (hf.comp (measurable_mergeOut_right S (mergeIn S x₀ yS)))
        rw [lintegral_const_mul _ hf_out, Set.indicator_of_mem hyS]
        have hmS_out : (∫⁻ z : ∀ v : {v : V // v ∉ S}, X v.val,
            (f (mergeOut S (mergeIn S x₀ yS) z) : ℝ≥0∞)
            ∂Measure.pi (fun w : {w : V // w ∉ S} ↦ μ w.val)) =
            densityMargin μ f S (mergeIn S x₀ yS) := rfl
        rw [hmS_out, ENNReal.div_mul_cancel hm0 hyS_fin]
    · have hzero : ∀ z : ∀ v : {v : V // v ∉ S}, X v.val,
          φ_left (mergeOut S (mergeIn S x₀ yS) z) = 0 := fun z ↦ by
        have hz_nmem : mergeOut S (mergeIn S x₀ yS) z ∉ πS ⁻¹' U₀ := by
          rw [Set.mem_preimage, hmerge_πS z]
          exact hyS
        simp only [φ_left, Set.indicator_of_notMem hz_nmem]
      simp_rw [hzero, mul_zero, lintegral_zero, Set.indicator_of_notMem hyS]
  have h_rhs_eq : P (πS ⁻¹' U₀ ∩ πT ⁻¹' E₀) =
      ∫⁻ yS : ∀ v : {v : V // v ∈ S}, X v.val, U₀.indicator (fun yS ↦
        ∫⁻ yT : ∀ v : {v : V // v ∈ T}, X v.val, E₀.indicator
          (fun yT ↦ densityMargin μ f (T ∪ S) (mergeIn T (mergeIn S x₀ yS) yT)) yT
          ∂Measure.pi (fun w : {w : V // w ∈ T} ↦ μ w.val)) yS
        ∂Measure.pi (fun w : {w : V // w ∈ S} ↦ μ w.val) := by
    have hset : MeasurableSet (πS ⁻¹' U₀ ∩ πT ⁻¹' E₀) := (hπS hU₀).inter (hπT hE₀)
    rw [withDensity_apply _ hset]
    let ind : (∀ v, X v) → ℝ≥0∞ := (πS ⁻¹' U₀ ∩ πT ⁻¹' E₀).indicator 1
    have hind_meas : Measurable ind := measurable_const.indicator hset
    let F_ind : (∀ v, X v) → ℝ≥0∞ := fun x ↦ (f x : ℝ≥0∞) * ind x
    have hF_ind_meas : Measurable F_ind := (measurable_coe_nnreal_ennreal.comp hf).mul hind_meas
    rw [show (∫⁻ x in πS ⁻¹' U₀ ∩ πT ⁻¹' E₀, (f x : ℝ≥0∞) ∂Measure.pi μ) =
        ∫⁻ x, F_ind x ∂Measure.pi μ by
        rw [← lintegral_indicator hset]
        refine lintegral_congr fun x ↦ ?_
        by_cases hx : x ∈ πS ⁻¹' U₀ ∩ πT ⁻¹' E₀ <;> simp [F_ind, ind, hx]]
    rw [split_pi_lintegral μ x₀ (T ∪ S) F_ind hF_ind_meas]
    have hmpTS := measurePreserving_piFinsetUnion hTS μ
    let G₀ : (∀ w : {w : V // w ∈ T ∪ S}, X w.val) → ℝ≥0∞ := fun yTS ↦
      ∫⁻ z : ∀ v : {v : V // v ∉ T ∪ S}, X v.val,
        (f (mergeOut (T ∪ S) (mergeIn (T ∪ S) x₀ yTS) z) : ℝ≥0∞) *
          ind (mergeOut (T ∪ S) (mergeIn (T ∪ S) x₀ yTS) z)
        ∂Measure.pi (fun w : {w : V // w ∉ T ∪ S} ↦ μ w.val)
    have hG₀_meas : Measurable G₀ := by
      have hpair_m : Measurable
          (fun p : (∀ w : {w : V // w ∈ T ∪ S}, X w.val) ×
              (∀ v : {v : V // v ∉ T ∪ S}, X v.val) ↦
            mergeOut (T ∪ S) (mergeIn (T ∪ S) x₀ p.fst) p.snd) := by
        refine Measurable.of_eval fun v ↦ ?_
        by_cases hv : v ∈ T ∪ S
        · simp only [mergeOut, mergeIn, hv, ↓reduceDIte]
          exact (measurable_pi_apply (⟨v, hv⟩ : {v : V // v ∈ T ∪ S})).comp measurable_fst
        · simp only [mergeOut, hv, ↓reduceDIte]
          exact (measurable_pi_apply (⟨v, hv⟩ : {v : V // v ∉ T ∪ S})).comp measurable_snd
      exact ((measurable_coe_nnreal_ennreal.comp (hf.comp hpair_m)).mul
        (hind_meas.comp hpair_m)).lintegral_prod_right'
    change (∫⁻ yTS, G₀ yTS ∂Measure.pi fun w : {w : V // w ∈ T ∪ S} ↦ μ w.val) = _
    rw [← hmpTS.lintegral_comp_emb
      (MeasurableEquiv.piFinsetUnion (fun v ↦ X v) hTS).measurableEmbedding G₀]
    have hmerge_TS : ∀ (yT : ∀ w : {w : V // w ∈ T}, X w.val)
        (yS : ∀ w : {w : V // w ∈ S}, X w.val) (z : ∀ w : {w : V // w ∉ T ∪ S}, X w.val),
        mergeOut (T ∪ S)
            (mergeIn (T ∪ S) x₀ (MeasurableEquiv.piFinsetUnion (fun v ↦ X v) hTS (yT, yS))) z =
          mergeOut (T ∪ S) (mergeIn T (mergeIn S x₀ yS) yT) z := by
      intro yT yS z
      ext v
      by_cases hvTS : v ∈ T ∪ S
      · rcases mem_union.mp hvTS with hvT | hvS
        · simp only [mergeOut, mergeIn, hvTS, ↓reduceDIte, hvT]
          change Equiv.piFinsetUnion X hTS (yT, yS) ⟨v, hvTS⟩ = yT ⟨v, hvT⟩
          exact Equiv.piFinsetUnion_left X hTS hvT hvTS
        · have hvT : v ∉ T := fun hvT ↦ disjoint_left.mp hTS hvT hvS
          simp only [mergeOut, mergeIn, hvTS, ↓reduceDIte, hvT, hvS]
          change Equiv.piFinsetUnion X hTS (yT, yS) ⟨v, hvTS⟩ = yS ⟨v, hvS⟩
          exact Equiv.piFinsetUnion_right X hTS hvS hvTS
      · simp [mergeOut, hvTS]
    have h_pair_meas : Measurable
        (fun p : (∀ w : {w : V // w ∈ T}, X w.val) × (∀ w : {w : V // w ∈ S}, X w.val) ↦
          G₀ (MeasurableEquiv.piFinsetUnion (fun v ↦ X v) hTS p)) :=
      hG₀_meas.comp (MeasurableEquiv.piFinsetUnion (fun v ↦ X v) hTS).measurable
    rw [lintegral_prod_symm _ h_pair_meas.aemeasurable]
    refine lintegral_congr fun yS ↦ ?_
    by_cases hyS : yS ∈ U₀
    · rw [Set.indicator_of_mem hyS]
      refine lintegral_congr fun yT ↦ ?_
      by_cases hyT : yT ∈ E₀
      · rw [Set.indicator_of_mem hyT]
        have hmem_ind : ∀ z : ∀ w : {w : V // w ∉ T ∪ S}, X w.val,
            ind (mergeOut (T ∪ S) (mergeIn T (mergeIn S x₀ yS) yT) z) = 1 := fun z ↦ by
          have h1 : πS (mergeOut (T ∪ S) (mergeIn T (mergeIn S x₀ yS) yT) z) = yS := by
            ext ⟨v, hvS⟩
            have hvT : v ∉ T := disjoint_right.mp hTS hvS
            simp [πS, mergeOut, mergeIn, mem_union_right T hvS, hvT, hvS]
          have h2 : πT (mergeOut (T ∪ S) (mergeIn T (mergeIn S x₀ yS) yT) z) = yT := by
            ext ⟨v, hvT⟩
            simp [πT, mergeOut, mergeIn, mem_union_left S hvT, hvT]
          simp [ind, Set.mem_inter_iff, Set.mem_preimage, h1, h2, hyS, hyT]
        simp only [G₀, hmerge_TS, hmem_ind, mul_one]
        rfl
      · rw [Set.indicator_of_notMem hyT]
        have hmem_ind : ∀ z : ∀ w : {w : V // w ∉ T ∪ S}, X w.val,
            ind (mergeOut (T ∪ S) (mergeIn T (mergeIn S x₀ yS) yT) z) = 0 := fun z ↦ by
          have h2 : πT (mergeOut (T ∪ S) (mergeIn T (mergeIn S x₀ yS) yT) z) = yT := by
            ext ⟨v, hvT⟩
            simp [πT, mergeOut, mergeIn, mem_union_left S hvT, hvT]
          simp [ind, Set.mem_inter_iff, Set.mem_preimage, h2, hyT]
        simp [G₀, hmerge_TS, hmem_ind]
    · rw [Set.indicator_of_notMem hyS]
      have hzero : ∀ yT : ∀ w : {w : V // w ∈ T}, X w.val,
          G₀ (MeasurableEquiv.piFinsetUnion (fun v ↦ X v) hTS (yT, yS)) = 0 := fun yT ↦ by
        have hmem_ind : ∀ z : ∀ w : {w : V // w ∉ T ∪ S}, X w.val,
            ind (mergeOut (T ∪ S) (mergeIn T (mergeIn S x₀ yS) yT) z) = 0 := fun z ↦ by
          have h1 : πS (mergeOut (T ∪ S) (mergeIn T (mergeIn S x₀ yS) yT) z) = yS := by
            ext ⟨v, hvS⟩
            have hvT : v ∉ T := disjoint_right.mp hTS hvS
            simp [πS, mergeOut, mergeIn, mem_union_right T hvS, hvT, hvS]
          simp [ind, Set.mem_inter_iff, Set.mem_preimage, h1, hyS]
        simp [G₀, hmerge_TS, hmem_ind]
      simp [hzero]
  exact h_lhs_eq.trans h_rhs_eq.symm

private lemma densityMargin_ne_zero_ae_withDensity {V : Type*} [Fintype V] [DecidableEq V]
    {X : V → Type*} [∀ v, MeasurableSpace (X v)]
    (μ : ∀ v, Measure (X v)) [∀ v, SigmaFinite (μ v)]
    {f : (∀ v, X v) → ℝ≥0} (hf : Measurable f)
    [IsProbabilityMeasure ((Measure.pi μ).withDensity fun x ↦ (f x : ℝ≥0∞))]
    (S : Finset V) :
    ∀ᵐ x ∂((Measure.pi μ).withDensity fun x ↦ (f x : ℝ≥0∞)), densityMargin μ f S x ≠ 0 := by
  have _hne := nonempty_of_isProbabilityMeasure_withDensity μ f
  let x₀ : ∀ v, X v := fun v ↦ Classical.arbitrary (X v)
  let πS : (∀ v, X v) → (∀ v : {v : V // v ∈ S}, X v.val) := fun x v ↦ x v.val
  have hπS : Measurable πS := Measurable.of_eval fun v ↦ measurable_pi_apply v.val
  let E : Set (∀ v : {v : V // v ∈ S}, X v.val) :=
    {yS | densityMargin μ f S (mergeIn S x₀ yS) = 0}
  have hEm : MeasurableSet E :=
    ((measurable_densityMargin μ hf S).comp (measurable_mergeIn S x₀)) (measurableSet_singleton 0)
  have hset_eq : {x : ∀ v, X v | densityMargin μ f S x = 0} = πS ⁻¹' E := by
    ext x
    have hmS_agree : densityMargin μ f S (mergeIn S x₀ (πS x)) = densityMargin μ f S x :=
      dependsOn_densityMargin μ f S fun v hvS ↦ by simp [mergeIn, Finset.mem_coe.mp hvS, πS]
    simp [E, hmS_agree]
  rw [ae_iff]
  simp only [Classical.not_not, hset_eq]
  rw [withDensity_apply _ (hπS hEm), ← lintegral_indicator (hπS hEm)]
  have hGm : Measurable ((πS ⁻¹' E).indicator fun x : ∀ v, X v ↦ (f x : ℝ≥0∞)) :=
    (measurable_coe_nnreal_ennreal.comp hf).indicator (hπS hEm)
  rw [split_pi_lintegral μ x₀ S _ hGm]
  have hzero : ∀ yS, (∫⁻ z : ∀ v : {v : V // v ∉ S}, X v.val,
      (πS ⁻¹' E).indicator (fun x : ∀ v, X v ↦ (f x : ℝ≥0∞))
        (mergeOut S (mergeIn S x₀ yS) z)
      ∂Measure.pi (fun w : {w : V // w ∉ S} ↦ μ w.val)) = 0 := by
    intro yS
    by_cases hyS : yS ∈ E
    · have hm0 : densityMargin μ f S (mergeIn S x₀ yS) = 0 := hyS
      refine le_antisymm ?_ zero_le
      calc (∫⁻ z, (πS ⁻¹' E).indicator (fun x : ∀ v, X v ↦ (f x : ℝ≥0∞))
              (mergeOut S (mergeIn S x₀ yS) z)
              ∂Measure.pi (fun w : {w : V // w ∉ S} ↦ μ w.val))
          ≤ ∫⁻ z, (f (mergeOut S (mergeIn S x₀ yS) z) : ℝ≥0∞)
              ∂Measure.pi (fun w : {w : V // w ∉ S} ↦ μ w.val) :=
            lintegral_mono fun z ↦ Set.indicator_le_self _ _ _
        _ = densityMargin μ f S (mergeIn S x₀ yS) := rfl
        _ = 0 := hm0
    · have hnot : ∀ z : ∀ v : {v : V // v ∉ S}, X v.val,
          mergeOut S (mergeIn S x₀ yS) z ∉ πS ⁻¹' E := by
        intro z hz
        apply hyS
        have hπS_out : πS (mergeOut S (mergeIn S x₀ yS) z) = yS := by
          ext ⟨v, hvS⟩; simp [πS, mergeOut, mergeIn, hvS]
        rwa [Set.mem_preimage, hπS_out] at hz
      simp_rw [Set.indicator_of_notMem (hnot _), lintegral_zero]
  simp_rw [hzero, lintegral_zero]

/-- **General `CondIndepFun` ↔ `DensityCondIndepAE` Equivalence** (Wasserman, §17.1 & §18.1):
for any measurable probability density `f` wrt `Measure.pi μ` on standard Borel spaces and
pairwise disjoint `A, B, S` (without requiring strict positivity `hpos`, uniform finite marginals
`hfin`, or `NeZero (μ v)`), coordinate conditional independence `CondIndepFun` holds iff
`DensityCondIndepAE μ f A B S` holds. -/
theorem densityCondIndepAE_iff_condIndepFun_general {V : Type*} [Fintype V] [DecidableEq V]
    {X : V → Type*} [∀ v, MeasurableSpace (X v)] [∀ v, StandardBorelSpace (X v)]
    (μ : ∀ v, Measure (X v)) [∀ v, SigmaFinite (μ v)]
    {f : (∀ v, X v) → ℝ≥0} (hf : Measurable f)
    {A B S : Finset V} (hAB : Disjoint A B) (hAS : Disjoint A S) (hBS : Disjoint B S)
    [IsProbabilityMeasure ((Measure.pi μ).withDensity fun x ↦ (f x : ℝ≥0∞))] :
    DensityCondIndepAE μ f A B S ↔
      CondIndepFun
        (MeasurableSpace.comap (fun (x : ∀ v, X v) (v : {v : V // v ∈ S}) ↦ x v.val) inferInstance)
        (Measurable.comap_le (Measurable.of_eval fun v ↦ measurable_pi_apply v.val))
        (fun (x : ∀ v, X v) (v : {v : V // v ∈ A}) ↦ x v.val)
        (fun (x : ∀ v, X v) (v : {v : V // v ∈ B}) ↦ x v.val)
        ((Measure.pi μ).withDensity fun x ↦ (f x : ℝ≥0∞)) := by
  have hnz : ∀ v, NeZero (μ v) := neZero_of_isProbabilityMeasure_withDensity μ f
  let P : Measure (∀ v, X v) := (Measure.pi μ).withDensity fun x ↦ (f x : ℝ≥0∞)
  let πS : (∀ v, X v) → (∀ v : {v : V // v ∈ S}, X v.val) := fun x v ↦ x v.val
  let πA : (∀ v, X v) → (∀ v : {v : V // v ∈ A}, X v.val) := fun x v ↦ x v.val
  let πB : (∀ v, X v) → (∀ v : {v : V // v ∈ B}, X v.val) := fun x v ↦ x v.val
  have hπS : Measurable πS := Measurable.of_eval fun v ↦ measurable_pi_apply v.val
  have hπA : Measurable πA := Measurable.of_eval fun v ↦ measurable_pi_apply v.val
  have hπB : Measurable πB := Measurable.of_eval fun v ↦ measurable_pi_apply v.val
  have hne : ∀ v : V, Nonempty (X v) := nonempty_of_isProbabilityMeasure_withDensity μ f
  let x₀ : ∀ v, X v := fun v ↦ Classical.arbitrary (X v)
  let N_fn (T : Finset V) (E₀ : Set (∀ v : {v : V // v ∈ T}, X v.val)) (x : ∀ v, X v) : ℝ≥0∞ :=
    ∫⁻ y : ∀ v : {v : V // v ∈ T}, X v.val,
      E₀.indicator (fun y ↦ densityMargin μ f (T ∪ S) (mergeIn T (mergeIn S x₀ (πS x)) y)) y
      ∂Measure.pi (fun w : {w : V // w ∈ T} ↦ μ w.val)
  have hmS_agree : ∀ x : ∀ v, X v,
      densityMargin μ f S (mergeIn S x₀ (πS x)) = densityMargin μ f S x := fun x ↦
    dependsOn_densityMargin μ f S fun v hvS ↦ by simp [mergeIn, Finset.mem_coe.mp hvS, πS]
  have hN_le : ∀ (T : Finset V) (E₀ : Set (∀ v : {v : V // v ∈ T}, X v.val)) (x : ∀ v, X v),
      Disjoint T S → N_fn T E₀ x ≤ densityMargin μ f S x := by
    intro T E₀ x hTS
    have hmono : N_fn T E₀ x ≤ ∫⁻ y : ∀ v : {v : V // v ∈ T}, X v.val,
        densityMargin μ f (T ∪ S) (mergeIn T (mergeIn S x₀ (πS x)) y)
        ∂Measure.pi (fun w : {w : V // w ∈ T} ↦ μ w.val) :=
      lintegral_mono fun y ↦ Set.indicator_le_self _ _ _
    have hsdiff : (T ∪ S) \ T = S := Finset.union_sdiff_cancel_left hTS
    have hint := lintegral_densityMargin_eq_densityMargin_sdiff μ hf
      (subset_union_left : T ⊆ T ∪ S) (mergeIn S x₀ (πS x))
    rw [hsdiff, hmS_agree] at hint
    exact hmono.trans_eq hint
  let μS := Measure.pi (fun w : {w : V // w ∈ S} ↦ μ w.val)
  let μA := Measure.pi (fun w : {w : V // w ∈ A} ↦ μ w.val)
  let μB := Measure.pi (fun w : {w : V // w ∈ B} ↦ μ w.val)
  let μAB := μA.prod μB
  let μrest := Measure.pi (fun w : {w : V // w ∉ A ∪ B ∪ S} ↦ μ w.val)
  let eAB := MeasurableEquiv.piFinsetUnion (fun v ↦ X v) hAB
  let eABS := MeasurableEquiv.piFinsetUnion (fun v ↦ X v)
    (disjoint_union_left.mpr ⟨hAS, hBS⟩)
  let Ψ := (MeasurableEquiv.piEquivPiSubtypeProd X (fun v ↦ v ∈ A ∪ B ∪ S)).trans
    ((eABS.symm.trans (MeasurableEquiv.prodCongr eAB.symm (.refl _) |>.trans
      MeasurableEquiv.prodComm)).prodCongr (.refl _))
  have hmpAB : MeasurePreserving eAB μAB (Measure.pi fun w : {w : V // w ∈ A ∪ B} ↦ μ w.val) := by
    convert measurePreserving_piFinsetUnion hAB μ
  have hmpABS : MeasurePreserving eABS.symm
      (Measure.pi fun w : {w : V // w ∈ A ∪ B ∪ S} ↦ μ w.val)
      ((Measure.pi fun w : {w : V // w ∈ A ∪ B} ↦ μ w.val).prod μS) := by
    convert (measurePreserving_piFinsetUnion (disjoint_union_left.mpr ⟨hAS, hBS⟩) μ).symm
  have hmpSplit : MeasurePreserving
      (MeasurableEquiv.piEquivPiSubtypeProd X (fun v ↦ v ∈ A ∪ B ∪ S))
      (Measure.pi μ)
      ((Measure.pi fun w : {w : V // w ∈ A ∪ B ∪ S} ↦ μ w.val).prod μrest) := by
    convert measurePreserving_piEquivPiSubtypeProd μ (fun v ↦ v ∈ A ∪ B ∪ S)
  have hmpΨ : MeasurePreserving Ψ (Measure.pi μ) ((μS.prod μAB).prod μrest) := by
    convert ((Measure.measurePreserving_swap.comp
      ((hmpAB.symm.prod (MeasurePreserving.id _)).comp hmpABS)).prod
      (MeasurePreserving.id _)).comp hmpSplit
    rfl
  let m_SABS : (∀ w : {w : V // w ∈ S}, X w.val) ×
      ((∀ w : {w : V // w ∈ A}, X w.val) × (∀ w : {w : V // w ∈ B}, X w.val)) →
      ∀ v, X v :=
    fun p ↦ mergeIn A (mergeIn B (mergeIn S x₀ p.fst) p.snd.snd) p.snd.fst
  have hm_SABS_eq : ∀ p z v, v ∈ A ∪ B ∪ S → (Ψ.symm (p, z)) v = m_SABS p v := by
    intro ⟨yS, ⟨yA, yB⟩⟩ z v hv
    rcases mem_union.mp hv with hvAB | hvS
    · rcases mem_union.mp hvAB with hvA | hvB
      · have h1 : (Ψ.symm ((yS, (yA, yB)), z)) v = yA ⟨v, hvA⟩ := by
          change ((MeasurableEquiv.piEquivPiSubtypeProd X (fun v ↦ v ∈ A ∪ B ∪ S)).symm
            (eABS (eAB (yA, yB), yS), z)) v = yA ⟨v, hvA⟩
          simp only [MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, hv, ↓reduceDIte]
          rw [show (eABS (eAB (yA, yB), yS)) ⟨v, hv⟩ = eAB (yA, yB) ⟨v, hvAB⟩ from
            Equiv.piFinsetUnion_left X (disjoint_union_left.mpr ⟨hAS, hBS⟩) hvAB hv]
          exact Equiv.piFinsetUnion_left X hAB hvA hvAB
        simpa [m_SABS, mergeIn, hvA] using h1
      · have hvA : v ∉ A := disjoint_right.mp hAB hvB
        have h1 : (Ψ.symm ((yS, (yA, yB)), z)) v = yB ⟨v, hvB⟩ := by
          change ((MeasurableEquiv.piEquivPiSubtypeProd X (fun v ↦ v ∈ A ∪ B ∪ S)).symm
            (eABS (eAB (yA, yB), yS), z)) v = yB ⟨v, hvB⟩
          simp only [MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, hv, ↓reduceDIte]
          rw [show (eABS (eAB (yA, yB), yS)) ⟨v, hv⟩ = eAB (yA, yB) ⟨v, hvAB⟩ from
            Equiv.piFinsetUnion_left X (disjoint_union_left.mpr ⟨hAS, hBS⟩) hvAB hv]
          exact Equiv.piFinsetUnion_right X hAB hvB hvAB
        simpa [m_SABS, mergeIn, hvA, hvB] using h1
    · have hvA : v ∉ A := disjoint_right.mp hAS hvS
      have hvB : v ∉ B := disjoint_right.mp hBS hvS
      have h1 : (Ψ.symm ((yS, (yA, yB)), z)) v = yS ⟨v, hvS⟩ := by
        change ((MeasurableEquiv.piEquivPiSubtypeProd X (fun v ↦ v ∈ A ∪ B ∪ S)).symm
          (eABS (eAB (yA, yB), yS), z)) v = yS ⟨v, hvS⟩
        simp only [MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, hv, ↓reduceDIte]
        exact Equiv.piFinsetUnion_right X (disjoint_union_left.mpr ⟨hAS, hBS⟩) hvS hv
      simpa [m_SABS, mergeIn, hvA, hvB, hvS] using h1
  have hm_SABS_m : ∀ (T : Finset V) (_hTS : T ⊆ A ∪ B ∪ S) p z,
      densityMargin μ f T (Ψ.symm (p, z)) = densityMargin μ f T (m_SABS p) := fun T hT p z ↦
    dependsOn_densityMargin μ f T fun v hv ↦ hm_SABS_eq p z v (hT (Finset.mem_coe.mp hv))
  have hpi_fin_S : ∀ᵐ x ∂P, densityMargin μ f S (mergeIn S x₀ (πS x)) ≠ ⊤ := by
    have hx := densityMargin_ne_top_ae_of_isProbabilityMeasure μ hf S
    refine withDensity_absolutelyContinuous _ _ (hx.mono fun x hx' ↦ ?_)
    rwa [hmS_agree]
  constructor
  · intro hCI
    have hprod_ae : ∀ᵐ (p : (∀ w : {w : V // w ∈ S}, X w.val) ×
          ((∀ w : {w : V // w ∈ A}, X w.val) × (∀ w : {w : V // w ∈ B}, X w.val)))
        ∂(μS.prod μAB),
        let m := m_SABS p
        densityMargin μ f S m * densityMargin μ f (A ∪ B ∪ S) m =
          densityMargin μ f (A ∪ S) m * densityMargin μ f (B ∪ S) m := by
      have h1 : ∀ᵐ (q : ((∀ w : {w : V // w ∈ S}, X w.val) ×
            ((∀ w : {w : V // w ∈ A}, X w.val) × (∀ w : {w : V // w ∈ B}, X w.val))) ×
            (∀ w : {w : V // w ∉ A ∪ B ∪ S}, X w.val)) ∂((μS.prod μAB).prod μrest),
          densityMargin μ f S (m_SABS q.fst) * densityMargin μ f (A ∪ B ∪ S) (m_SABS q.fst) =
            densityMargin μ f (A ∪ S) (m_SABS q.fst) *
              densityMargin μ f (B ∪ S) (m_SABS q.fst) := by
        refine (hmpΨ.symm.quasiMeasurePreserving.ae hCI).mono fun ⟨p, z⟩ hxz ↦ ?_
        rw [hm_SABS_m S subset_union_right p z, hm_SABS_m (A ∪ B ∪ S) Subset.rfl p z,
          hm_SABS_m (A ∪ S) (union_subset (subset_union_left.trans subset_union_left)
            subset_union_right) p z,
          hm_SABS_m (B ∪ S) (union_subset (subset_union_right.trans subset_union_left)
            subset_union_right) p z] at hxz
        exact hxz
      have h2 := Measure.ae_ae_of_ae_prod h1
      have hnz : (ae μrest).NeBot := ae_neBot.mpr (pi_rest_ne_zero μ (A ∪ B ∪ S))
      exact h2.mono fun p hp ↦ (@Filter.eventually_const _ (ae μrest) hnz _).mp hp
    have h_inner_S : ∀ᵐ yS ∂μS, ∀ᵐ (p : (∀ w : {w : V // w ∈ A}, X w.val) ×
          (∀ w : {w : V // w ∈ B}, X w.val)) ∂μAB,
        let w := mergeIn A (mergeIn B (mergeIn S x₀ yS) p.snd) p.fst
        densityMargin μ f S w * densityMargin μ f (A ∪ B ∪ S) w =
          densityMargin μ f (A ∪ S) w * densityMargin μ f (B ∪ S) w :=
      Measure.ae_ae_of_ae_prod hprod_ae
    have h_outer_x : ∀ᵐ x ∂P, ∀ᵐ (p : (∀ w : {w : V // w ∈ A}, X w.val) ×
          (∀ w : {w : V // w ∈ B}, X w.val)) ∂μAB,
        let w := mergeIn A (mergeIn B (mergeIn S x₀ (πS x)) p.snd) p.fst
        densityMargin μ f S w * densityMargin μ f (A ∪ B ∪ S) w =
          densityMargin μ f (A ∪ S) w * densityMargin μ f (B ∪ S) w := by
      have hmpS := measurePreserving_piEquivPiSubtypeProd μ (fun v ↦ v ∈ S)
      have h_pi_S : ∀ᵐ x ∂Measure.pi μ, ∀ᵐ p ∂μAB,
          let w := mergeIn A (mergeIn B (mergeIn S x₀ (πS x)) p.snd) p.fst
          densityMargin μ f S w * densityMargin μ f (A ∪ B ∪ S) w =
            densityMargin μ f (A ∪ S) w * densityMargin μ f (B ∪ S) w :=
        hmpS.quasiMeasurePreserving.ae (by convert Measure.quasiMeasurePreserving_fst.ae h_inner_S)
      exact withDensity_absolutelyContinuous _ _ h_pi_S
    rw [condIndepFun_iff_condExp_inter_preimage_eq_mul hπA hπB]
    intro s₀ t₀ hs₀ ht₀
    have hAB_S : Disjoint (A ∪ B) S := disjoint_union_left.mpr ⟨hAS, hBS⟩
    let E_AB : Set (∀ w : {w : V // w ∈ A ∪ B}, X w.val) := eAB '' (s₀ ×ˢ t₀)
    have hE_AB_meas : MeasurableSet E_AB :=
      eAB.measurableEmbedding.measurableSet_image.mpr (hs₀.prod ht₀)
    have hpre_eq :
        πA ⁻¹' s₀ ∩ πB ⁻¹' t₀ =
          (fun (x : ∀ v, X v) (v : {v : V // v ∈ A ∪ B}) ↦ x v.val) ⁻¹' E_AB := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_preimage, E_AB, Set.mem_image, Set.mem_prod]
      constructor
      · rintro ⟨hxA, hxB⟩
        refine ⟨(πA x, πB x), ⟨hxA, hxB⟩, ?_⟩
        ext ⟨v, hvAB⟩
        rcases mem_union.mp hvAB with hvA | hvB
        · change Equiv.piFinsetUnion X hAB (πA x, πB x) ⟨v, hvAB⟩ = x v
          rw [Equiv.piFinsetUnion_left X hAB hvA hvAB]
        · change Equiv.piFinsetUnion X hAB (πA x, πB x) ⟨v, hvAB⟩ = x v
          rw [Equiv.piFinsetUnion_right X hAB hvB hvAB]
      · rintro ⟨⟨yA, yB⟩, ⟨hyA, hyB⟩, heq⟩
        constructor
        · convert hyA
          ext ⟨v, hvA⟩
          have heq_v := congrFun heq ⟨v, mem_union_left B hvA⟩
          have hleft : Equiv.piFinsetUnion X hAB (yA, yB) ⟨v, mem_union_left B hvA⟩ =
              yA ⟨v, hvA⟩ :=
            Equiv.piFinsetUnion_left X hAB hvA (mem_union_left B hvA)
          exact heq_v.symm.trans hleft
        · convert hyB
          ext ⟨v, hvB⟩
          have heq_v := congrFun heq ⟨v, mem_union_right A hvB⟩
          have hright : Equiv.piFinsetUnion X hAB (yA, yB) ⟨v, mem_union_right A hvB⟩ =
              yB ⟨v, hvB⟩ :=
            Equiv.piFinsetUnion_right X hAB hvB (mem_union_right A hvB)
          exact heq_v.symm.trans hright
    have hcA := condExp_piPreimage_eq_densityMargin_div μ hf x₀ S A hAS s₀ hs₀
    have hcB := condExp_piPreimage_eq_densityMargin_div μ hf x₀ S B hBS t₀ ht₀
    have hcAB := condExp_piPreimage_eq_densityMargin_div μ hf x₀ S (A ∪ B) hAB_S E_AB
      hE_AB_meas
    rw [hpre_eq]
    have hP_nz : ∀ᵐ x ∂P, densityMargin μ f S (mergeIn S x₀ (πS x)) ≠ 0 := by
      filter_upwards [densityMargin_ne_zero_ae_withDensity μ hf S] with x hx
      rwa [hmS_agree]
    filter_upwards [hcA, hcB, hcAB, h_outer_x, hpi_fin_S, hP_nz] with
        x hxA hxB hxAB hpt_x hmS_fin hmS_pos
    rw [hxA, hxB, hxAB]
    let mS : ℝ≥0∞ := densityMargin μ f S (mergeIn S x₀ (πS x))
    let F_AB : (∀ w : {w : V // w ∈ A ∪ B}, X w.val) → ℝ≥0∞ := fun yAB ↦
      densityMargin μ f ((A ∪ B) ∪ S) (mergeIn (A ∪ B) (mergeIn S x₀ (πS x)) yAB)
    let F_A : (∀ w : {w : V // w ∈ A}, X w.val) → ℝ≥0∞ := fun yA ↦
      densityMargin μ f (A ∪ S) (mergeIn A (mergeIn S x₀ (πS x)) yA)
    let F_B : (∀ w : {w : V // w ∈ B}, X w.val) → ℝ≥0∞ := fun yB ↦
      densityMargin μ f (B ∪ S) (mergeIn B (mergeIn S x₀ (πS x)) yB)
    have hF_AB_meas : Measurable F_AB :=
      (measurable_densityMargin μ hf ((A ∪ B) ∪ S)).comp
        (measurable_mergeIn (A ∪ B) (mergeIn S x₀ (πS x)))
    have hF_A_meas : Measurable F_A :=
      (measurable_densityMargin μ hf (A ∪ S)).comp (measurable_mergeIn A (mergeIn S x₀ (πS x)))
    have hF_B_meas : Measurable F_B :=
      (measurable_densityMargin μ hf (B ∪ S)).comp (measurable_mergeIn B (mergeIn S x₀ (πS x)))
    have hmerge_AB :
        ∀ (yA : ∀ w : {w : V // w ∈ A}, X w.val) (yB : ∀ w : {w : V // w ∈ B}, X w.val),
          mergeIn (A ∪ B) (mergeIn S x₀ (πS x)) (eAB (yA, yB)) =
            mergeIn A (mergeIn B (mergeIn S x₀ (πS x)) yB) yA := by
      intro yA yB
      ext v
      by_cases hvAB : v ∈ A ∪ B
      · rcases mem_union.mp hvAB with hvA | hvB
        · simp only [mergeIn, hvAB, ↓reduceDIte, hvA]
          change Equiv.piFinsetUnion X hAB (yA, yB) ⟨v, hvAB⟩ = yA ⟨v, hvA⟩
          exact Equiv.piFinsetUnion_left X hAB hvA hvAB
        · have hvA : v ∉ A := disjoint_right.mp hAB hvB
          simp only [mergeIn, hvAB, ↓reduceDIte, hvA, hvB]
          change Equiv.piFinsetUnion X hAB (yA, yB) ⟨v, hvAB⟩ = yB ⟨v, hvB⟩
          exact Equiv.piFinsetUnion_right X hAB hvB hvAB
      · have hvA : v ∉ A := fun h ↦ hvAB (mem_union_left B h)
        have hvB : v ∉ B := fun h ↦ hvAB (mem_union_right A h)
        simp [mergeIn, hvAB, hvA, hvB]
    have hE_pre : eAB ⁻¹' E_AB = s₀ ×ˢ t₀ := Set.preimage_image_eq _ eAB.injective
    have hpt : ∀ᵐ p : (∀ w : {w : V // w ∈ A}, X w.val) × (∀ w : {w : V // w ∈ B}, X w.val)
        ∂μAB,
        E_AB.indicator F_AB (eAB p) * mS = s₀.indicator F_A p.fst * t₀.indicator F_B p.snd := by
      refine hpt_x.mono fun ⟨yA, yB⟩ hpt_w ↦ ?_
      have hmem_iff : eAB (yA, yB) ∈ E_AB ↔ yA ∈ s₀ ∧ yB ∈ t₀ := by
        change (yA, yB) ∈ eAB ⁻¹' E_AB ↔ _
        rw [hE_pre, Set.mem_prod]
      by_cases hyA : yA ∈ s₀
      · by_cases hyB : yB ∈ t₀
        · have hyAB : eAB (yA, yB) ∈ E_AB := hmem_iff.mpr ⟨hyA, hyB⟩
          rw [Set.indicator_of_mem hyAB, Set.indicator_of_mem hyA, Set.indicator_of_mem hyB]
          let w : ∀ v, X v := mergeIn A (mergeIn B (mergeIn S x₀ (πS x)) yB) yA
          have hm_AB : F_AB (eAB (yA, yB)) = densityMargin μ f ((A ∪ B) ∪ S) w := by
            simp only [F_AB, hmerge_AB yA yB, w]
          have hm_S : mS = densityMargin μ f S w :=
            dependsOn_densityMargin μ f S fun v hvS ↦ by
              have hvA : v ∉ A := disjoint_right.mp hAS (Finset.mem_coe.mp hvS)
              have hvB : v ∉ B := disjoint_right.mp hBS (Finset.mem_coe.mp hvS)
              simp [w, mergeIn, hvA, hvB]
          have hm_A : F_A yA = densityMargin μ f (A ∪ S) w :=
            dependsOn_densityMargin μ f (A ∪ S) fun v hvAS ↦ by
              rcases mem_union.mp (Finset.mem_coe.mp hvAS) with hvA | hvS
              · simp [w, mergeIn, hvA]
              · have hvA : v ∉ A := disjoint_right.mp hAS hvS
                have hvB : v ∉ B := disjoint_right.mp hBS hvS
                simp [w, mergeIn, hvA, hvB]
          have hm_B : F_B yB = densityMargin μ f (B ∪ S) w :=
            dependsOn_densityMargin μ f (B ∪ S) fun v hvBS ↦ by
              rcases mem_union.mp (Finset.mem_coe.mp hvBS) with hvB | hvS
              · have hvA : v ∉ A := disjoint_right.mp hAB hvB
                simp [w, mergeIn, hvA, hvB]
              · have hvA : v ∉ A := disjoint_right.mp hAS hvS
                have hvB : v ∉ B := disjoint_right.mp hBS hvS
                simp [w, mergeIn, hvA, hvB]
          rw [hm_AB, hm_S, hm_A, hm_B, mul_comm]
          exact hpt_w
        · have hyAB : eAB (yA, yB) ∉ E_AB := fun h ↦ hyB (hmem_iff.mp h).right
          simp [hyAB, hyB]
      · have hyAB : eAB (yA, yB) ∉ E_AB := fun h ↦ hyA (hmem_iff.mp h).left
        simp [hyAB, hyA]
    have h_num : N_fn (A ∪ B) E_AB x * mS = N_fn A s₀ x * N_fn B t₀ x := by
      calc N_fn (A ∪ B) E_AB x * mS
          = ∫⁻ yAB, E_AB.indicator F_AB yAB * mS
              ∂Measure.pi (fun w : {w : V // w ∈ A ∪ B} ↦ μ w.val) := by
            simpa [N_fn, F_AB] using
              (lintegral_mul_const mS (hF_AB_meas.indicator hE_AB_meas)).symm
        _ = ∫⁻ p, E_AB.indicator F_AB (eAB p) * mS ∂μAB := by
            rw [← hmpAB.lintegral_comp_emb eAB.measurableEmbedding
              (fun yAB ↦ E_AB.indicator F_AB yAB * mS)]
        _ = ∫⁻ p, s₀.indicator F_A p.fst * t₀.indicator F_B p.snd ∂μAB :=
            lintegral_congr_ae hpt
        _ = N_fn A s₀ x * N_fn B t₀ x :=
            lintegral_prod_mul (hF_A_meas.indicator hs₀).aemeasurable
              (hF_B_meas.indicator ht₀).aemeasurable
    rw [← ENNReal.toReal_mul]
    congr 1
    calc N_fn (A ∪ B) E_AB x / densityMargin μ f S (mergeIn S x₀ (πS x))
        = N_fn (A ∪ B) E_AB x * mS⁻¹ := by rw [div_eq_mul_inv]
      _ = (N_fn (A ∪ B) E_AB x * mS) * (mS⁻¹ * mS⁻¹) := by
          rw [← mul_assoc, mul_assoc (N_fn (A ∪ B) E_AB x) mS mS⁻¹,
            ENNReal.mul_inv_cancel hmS_pos hmS_fin, mul_one]
      _ = (N_fn A s₀ x * N_fn B t₀ x) * (mS⁻¹ * mS⁻¹) := by rw [h_num]
      _ = (N_fn A s₀ x / densityMargin μ f S (mergeIn S x₀ (πS x))) *
            (N_fn B t₀ x / densityMargin μ f S (mergeIn S x₀ (πS x))) := by
          change _ = (N_fn A s₀ x / mS) * (N_fn B t₀ x / mS)
          simp only [div_eq_mul_inv]
          ring
  · intro hCIF
    have hce := (condIndepFun_iff_condExp_inter_preimage_eq_mul hπA hπB).mp hCIF
    let d₁ : (∀ w : {w : V // w ∈ S}, X w.val) ×
        ((∀ w : {w : V // w ∈ A}, X w.val) × (∀ w : {w : V // w ∈ B}, X w.val)) → ℝ≥0∞ :=
      fun p ↦ densityMargin μ f (A ∪ B ∪ S) (m_SABS p)
    let d₂ : (∀ w : {w : V // w ∈ S}, X w.val) ×
        ((∀ w : {w : V // w ∈ A}, X w.val) × (∀ w : {w : V // w ∈ B}, X w.val)) → ℝ≥0∞ :=
      fun p ↦ densityMargin μ f (A ∪ S) (m_SABS p) * densityMargin μ f (B ∪ S) (m_SABS p) /
        densityMargin μ f S (m_SABS p)
    have hm_SABS : Measurable m_SABS := by
      refine Measurable.of_eval fun v ↦ ?_
      by_cases hvA : v ∈ A
      · simp only [m_SABS, mergeIn, hvA, ↓reduceDIte]
        exact (measurable_pi_apply (⟨v, hvA⟩ : {v : V // v ∈ A})).comp measurable_snd.fst
      · by_cases hvB : v ∈ B
        · simp only [m_SABS, mergeIn, hvA, hvB, ↓reduceDIte]
          exact (measurable_pi_apply (⟨v, hvB⟩ : {v : V // v ∈ B})).comp measurable_snd.snd
        · by_cases hvS : v ∈ S
          · simp only [m_SABS, mergeIn, hvA, hvB, hvS, ↓reduceDIte]
            exact (measurable_pi_apply (⟨v, hvS⟩ : {v : V // v ∈ S})).comp measurable_fst
          · simp only [m_SABS, mergeIn, hvA, hvB, hvS, ↓reduceDIte]
            exact measurable_const
    have hd₁_m : Measurable d₁ := (measurable_densityMargin μ hf (A ∪ B ∪ S)).comp hm_SABS
    have hd₂_m : Measurable d₂ :=
      (((measurable_densityMargin μ hf (A ∪ S)).comp hm_SABS).mul
        ((measurable_densityMargin μ hf (B ∪ S)).comp hm_SABS)).div
        ((measurable_densityMargin μ hf S).comp hm_SABS)
    let μ_SABS := μS.prod μAB
    let ν₁ := μ_SABS.withDensity d₁
    let ν₂ := μ_SABS.withDensity d₂
    have hν₁_rect : ∀ (u₀ : Set (∀ w : {w : V // w ∈ S}, X w.val))
        (s₀ : Set (∀ w : {w : V // w ∈ A}, X w.val))
        (t₀ : Set (∀ w : {w : V // w ∈ B}, X w.val)),
        MeasurableSet u₀ → MeasurableSet s₀ → MeasurableSet t₀ →
        ν₁ (u₀ ×ˢ (s₀ ×ˢ t₀)) = ∫⁻ yS in u₀,
          N_fn (A ∪ B) (eAB '' (s₀ ×ˢ t₀)) (mergeIn S x₀ yS) ∂μS := by
      intro u₀ s₀ t₀ hu₀ hs₀ ht₀
      have hset : MeasurableSet (u₀ ×ˢ (s₀ ×ˢ t₀)) := hu₀.prod (hs₀.prod ht₀)
      rw [withDensity_apply _ hset, ← lintegral_indicator hset]
      have heq_prod :
          (u₀ ×ˢ (s₀ ×ˢ t₀)).indicator d₁ = fun p ↦
            u₀.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.fst *
              ((s₀ ×ˢ t₀).indicator (fun _ ↦ (1 : ℝ≥0∞)) p.snd * d₁ p) := by
        ext ⟨yS, yAB⟩
        by_cases hyS : yS ∈ u₀ <;> by_cases hyAB : yAB ∈ s₀ ×ˢ t₀ <;>
          simp [Set.mem_prod, hyS, hyAB]
      have hprod_m : Measurable (fun p : (∀ w : {w : V // w ∈ S}, X w.val) ×
          ((∀ w : {w : V // w ∈ A}, X w.val) × (∀ w : {w : V // w ∈ B}, X w.val)) ↦
          u₀.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.fst *
            ((s₀ ×ˢ t₀).indicator (fun _ ↦ (1 : ℝ≥0∞)) p.snd * d₁ p)) :=
        ((measurable_const.indicator hu₀).comp measurable_fst).mul
          (((measurable_const.indicator (hs₀.prod ht₀)).comp measurable_snd).mul hd₁_m)
      rw [heq_prod]
      dsimp only [μ_SABS]
      rw [lintegral_prod _ hprod_m.aemeasurable]
      rw [← setLIntegral_univ]
      have hin : ∀ yS : ∀ w : {w : V // w ∈ S}, X w.val,
          (∫⁻ yAB, u₀.indicator (fun _ ↦ (1 : ℝ≥0∞)) yS *
              ((s₀ ×ˢ t₀).indicator (fun _ ↦ (1 : ℝ≥0∞)) yAB * d₁ (yS, yAB)) ∂μAB) =
            u₀.indicator (fun yS ↦ N_fn (A ∪ B) (eAB '' (s₀ ×ˢ t₀)) (mergeIn S x₀ yS)) yS := by
        intro yS
        by_cases hyS : yS ∈ u₀
        · simp_rw [Set.indicator_of_mem hyS, one_mul]
          have hN_eq : N_fn (A ∪ B) (eAB '' (s₀ ×ˢ t₀)) (mergeIn S x₀ yS) =
              ∫⁻ yAB, (s₀ ×ˢ t₀).indicator (fun _ ↦ (1 : ℝ≥0∞)) yAB * d₁ (yS, yAB) ∂μAB := by
            dsimp only [N_fn]
            have hπS_eq : πS (mergeIn S x₀ yS) = yS := by
              ext ⟨v, hvS⟩
              simp [πS, mergeIn, hvS]
            simp_rw [hπS_eq]
            rw [← hmpAB.lintegral_comp_emb eAB.measurableEmbedding]
            refine lintegral_congr fun ⟨yA, yB⟩ ↦ ?_
            have hmem : eAB (yA, yB) ∈ eAB '' (s₀ ×ˢ t₀) ↔ (yA, yB) ∈ s₀ ×ˢ t₀ := by
              rw [Set.mem_image]
              constructor
              · rintro ⟨p, hp, hpe⟩
                rwa [← eAB.injective hpe]
              · intro hp
                exact ⟨(yA, yB), hp, rfl⟩
            have hmerge_AB : mergeIn (A ∪ B) (mergeIn S x₀ yS) (eAB (yA, yB)) =
                m_SABS (yS, (yA, yB)) := by
              ext v
              by_cases hvAB : v ∈ A ∪ B
              · rcases mem_union.mp hvAB with hvA | hvB
                · simp only [mergeIn, hvAB, ↓reduceDIte, m_SABS, hvA]
                  change Equiv.piFinsetUnion X hAB (yA, yB) ⟨v, hvAB⟩ = yA ⟨v, hvA⟩
                  exact Equiv.piFinsetUnion_left X hAB hvA hvAB
                · have hvA : v ∉ A := disjoint_right.mp hAB hvB
                  simp only [mergeIn, hvAB, ↓reduceDIte, m_SABS, hvA, hvB]
                  change Equiv.piFinsetUnion X hAB (yA, yB) ⟨v, hvAB⟩ = yB ⟨v, hvB⟩
                  exact Equiv.piFinsetUnion_right X hAB hvB hvAB
              · have hvA : v ∉ A := fun h ↦ hvAB (mem_union_left B h)
                have hvB : v ∉ B := fun h ↦ hvAB (mem_union_right A h)
                simp [mergeIn, m_SABS, hvAB, hvA, hvB]
            by_cases hyAB : (yA, yB) ∈ s₀ ×ˢ t₀
            · rw [Set.indicator_of_mem (hmem.mpr hyAB), Set.indicator_of_mem hyAB, one_mul,
                hmerge_AB]
            · rw [Set.indicator_of_notMem (mt hmem.mp hyAB), Set.indicator_of_notMem hyAB,
                zero_mul]
          simpa using hN_eq.symm
        · simp [hyS]
      simp_rw [hin, setLIntegral_univ, lintegral_indicator hu₀]
    have hν₁_univ : ν₁ Set.univ = 1 := by
      have huniv : (Set.univ : Set ((∀ w : {w : V // w ∈ S}, X w.val) ×
          ((∀ w : {w : V // w ∈ A}, X w.val) × (∀ w : {w : V // w ∈ B}, X w.val)))) =
          Set.univ ×ˢ (Set.univ ×ˢ Set.univ) := by simp
      rw [huniv, hν₁_rect Set.univ Set.univ Set.univ .univ .univ .univ, setLIntegral_univ]
      have hN_univ : ∀ yS : ∀ w : {w : V // w ∈ S}, X w.val,
          N_fn (A ∪ B) (eAB '' (Set.univ ×ˢ Set.univ)) (mergeIn S x₀ yS) =
            densityMargin μ f S (mergeIn S x₀ yS) := fun yS ↦ by
        have himg : eAB '' (Set.univ ×ˢ Set.univ) = Set.univ := by
          rw [Set.univ_prod_univ, Set.image_univ, EquivLike.range_eq_univ]
        simp only [N_fn, himg, Set.indicator_univ]
        have hπS_eq : πS (mergeIn S x₀ yS) = yS := by
          ext ⟨v, hvS⟩
          simp [πS, mergeIn, hvS]
        simp_rw [hπS_eq]
        have hsdiff : (A ∪ B ∪ S) \ (A ∪ B) = S :=
          Finset.union_sdiff_cancel_left (disjoint_union_left.mpr ⟨hAS, hBS⟩)
        rw [lintegral_densityMargin_eq_densityMargin_sdiff μ hf
          (subset_union_left : A ∪ B ⊆ A ∪ B ∪ S) (mergeIn S x₀ yS), hsdiff]
      simp_rw [hN_univ]
      have hint_S : ∫⁻ yS, densityMargin μ f S (mergeIn S x₀ yS) ∂μS =
          ∫⁻ x, (f x : ℝ≥0∞) ∂Measure.pi μ := by
        change ∫⁻ yS, ∫⁻ z, (f (mergeOut S (mergeIn S x₀ yS) z) : ℝ≥0∞)
            ∂Measure.pi (fun w : {w : V // w ∉ S} ↦ μ w.val) ∂μS = _
        exact (split_pi_lintegral μ x₀ S (fun x ↦ (f x : ℝ≥0∞))
          (measurable_coe_nnreal_ennreal.comp hf)).symm
      rw [hint_S, ← setLIntegral_univ, ← withDensity_apply _ .univ, measure_univ]
    have hfin_ν₁ : IsFiniteMeasure ν₁ := ⟨by rw [hν₁_univ]; exact ENNReal.one_lt_top⟩
    have hν₂_rect : ∀ (u₀ : Set (∀ w : {w : V // w ∈ S}, X w.val))
        (s₀ : Set (∀ w : {w : V // w ∈ A}, X w.val))
        (t₀ : Set (∀ w : {w : V // w ∈ B}, X w.val)),
        MeasurableSet u₀ → MeasurableSet s₀ → MeasurableSet t₀ →
        ν₂ (u₀ ×ˢ (s₀ ×ˢ t₀)) = ∫⁻ yS in u₀,
          (N_fn A s₀ (mergeIn S x₀ yS) * N_fn B t₀ (mergeIn S x₀ yS)) /
            densityMargin μ f S (mergeIn S x₀ yS) ∂μS := by
      intro u₀ s₀ t₀ hu₀ hs₀ ht₀
      have hset : MeasurableSet (u₀ ×ˢ (s₀ ×ˢ t₀)) := hu₀.prod (hs₀.prod ht₀)
      rw [withDensity_apply _ hset, ← lintegral_indicator hset]
      have heq_prod :
          (u₀ ×ˢ (s₀ ×ˢ t₀)).indicator d₂ = fun p ↦
            u₀.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.fst *
              ((s₀ ×ˢ t₀).indicator (fun _ ↦ (1 : ℝ≥0∞)) p.snd * d₂ p) := by
        ext ⟨yS, yAB⟩
        by_cases hyS : yS ∈ u₀ <;> by_cases hyAB : yAB ∈ s₀ ×ˢ t₀ <;>
          simp [Set.mem_prod, hyS, hyAB]
      have hprod_m : Measurable (fun p : (∀ w : {w : V // w ∈ S}, X w.val) ×
          ((∀ w : {w : V // w ∈ A}, X w.val) × (∀ w : {w : V // w ∈ B}, X w.val)) ↦
          u₀.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.fst *
            ((s₀ ×ˢ t₀).indicator (fun _ ↦ (1 : ℝ≥0∞)) p.snd * d₂ p)) :=
        ((measurable_const.indicator hu₀).comp measurable_fst).mul
          (((measurable_const.indicator (hs₀.prod ht₀)).comp measurable_snd).mul hd₂_m)
      rw [heq_prod]
      dsimp only [μ_SABS]
      rw [lintegral_prod _ hprod_m.aemeasurable]
      have hin : ∀ yS : ∀ w : {w : V // w ∈ S}, X w.val,
          (∫⁻ yAB, u₀.indicator (fun _ ↦ (1 : ℝ≥0∞)) yS *
              ((s₀ ×ˢ t₀).indicator (fun _ ↦ (1 : ℝ≥0∞)) yAB * d₂ (yS, yAB)) ∂μAB) =
            u₀.indicator (fun yS ↦
              (N_fn A s₀ (mergeIn S x₀ yS) * N_fn B t₀ (mergeIn S x₀ yS)) /
                densityMargin μ f S (mergeIn S x₀ yS)) yS := by
        intro yS
        have hπS_eq : πS (mergeIn S x₀ yS) = yS := by
          ext ⟨v, hvS⟩
          simp [πS, mergeIn, hvS]
        by_cases hyS : yS ∈ u₀
        · simp_rw [Set.indicator_of_mem hyS, one_mul]
          let mS_val : ℝ≥0∞ := densityMargin μ f S (mergeIn S x₀ yS)
          let gA : (∀ w : {w : V // w ∈ A}, X w.val) → ℝ≥0∞ := fun yA ↦
            s₀.indicator (fun yA ↦
              densityMargin μ f (A ∪ S) (mergeIn A (mergeIn S x₀ yS) yA)) yA
          let gB : (∀ w : {w : V // w ∈ B}, X w.val) → ℝ≥0∞ := fun yB ↦
            t₀.indicator (fun yB ↦
              densityMargin μ f (B ∪ S) (mergeIn B (mergeIn S x₀ yS) yB)) yB
          have hgA_m : Measurable gA :=
            ((measurable_densityMargin μ hf (A ∪ S)).comp
              (measurable_mergeIn A (mergeIn S x₀ yS))).indicator hs₀
          have hgB_m : Measurable gB :=
            ((measurable_densityMargin μ hf (B ∪ S)).comp
              (measurable_mergeIn B (mergeIn S x₀ yS))).indicator ht₀
          have heq_f : ∀ p : (∀ w : {w : V // w ∈ A}, X w.val) ×
                (∀ w : {w : V // w ∈ B}, X w.val),
              (s₀ ×ˢ t₀).indicator (fun _ ↦ (1 : ℝ≥0∞)) p * d₂ (yS, p) =
                (gA p.fst * gB p.snd) * mS_val⁻¹ := by
            rintro ⟨yA, yB⟩
            have hm_A : densityMargin μ f (A ∪ S) (m_SABS (yS, (yA, yB))) =
                densityMargin μ f (A ∪ S) (mergeIn A (mergeIn S x₀ yS) yA) :=
              dependsOn_densityMargin μ f (A ∪ S) fun v hvAS ↦ by
                rcases mem_union.mp (Finset.mem_coe.mp hvAS) with hvA | hvS
                · simp [m_SABS, mergeIn, hvA]
                · have hvA : v ∉ A := disjoint_right.mp hAS hvS
                  have hvB : v ∉ B := disjoint_right.mp hBS hvS
                  simp [m_SABS, mergeIn, hvA, hvB, hvS]
            have hm_B : densityMargin μ f (B ∪ S) (m_SABS (yS, (yA, yB))) =
                densityMargin μ f (B ∪ S) (mergeIn B (mergeIn S x₀ yS) yB) :=
              dependsOn_densityMargin μ f (B ∪ S) fun v hvBS ↦ by
                rcases mem_union.mp (Finset.mem_coe.mp hvBS) with hvB | hvS
                · have hvA : v ∉ A := disjoint_right.mp hAB hvB
                  simp [m_SABS, mergeIn, hvA, hvB]
                · have hvA : v ∉ A := disjoint_right.mp hAS hvS
                  have hvB : v ∉ B := disjoint_right.mp hBS hvS
                  simp [m_SABS, mergeIn, hvA, hvB, hvS]
            have hm_S : densityMargin μ f S (m_SABS (yS, (yA, yB))) = mS_val :=
              dependsOn_densityMargin μ f S fun v hvS ↦ by
                have hvA : v ∉ A := disjoint_right.mp hAS (Finset.mem_coe.mp hvS)
                have hvB : v ∉ B := disjoint_right.mp hBS (Finset.mem_coe.mp hvS)
                simp [m_SABS, mergeIn, hvA, hvB]
            by_cases hyA : yA ∈ s₀ <;> by_cases hyB : yB ∈ t₀
            · simp [gA, gB, hyA, hyB, d₂, hm_A, hm_B, hm_S, div_eq_mul_inv]
            · simp [gB, hyB]
            · simp [gA, hyA]
            · simp [gA, hyA]
          simp_rw [heq_f]
          have hgAB_m : Measurable fun p : (∀ w : {w : V // w ∈ A}, X w.val) ×
              (∀ w : {w : V // w ∈ B}, X w.val) ↦ gA p.fst * gB p.snd :=
            (hgA_m.comp measurable_fst).mul (hgB_m.comp measurable_snd)
          rw [lintegral_mul_const _ hgAB_m,
            lintegral_prod_mul hgA_m.aemeasurable hgB_m.aemeasurable, ← div_eq_mul_inv]
          simp only [N_fn, hπS_eq, gA, gB, mS_val, μA, μB]
        · simp [hyS]
      simp_rw [hin]
      rw [lintegral_indicator hu₀]
    have h_ν_eq : ν₁ = ν₂ := by
      have h_rect_all : ∀ (u₀ : Set (∀ w : {w : V // w ∈ S}, X w.val))
          (s₀ : Set (∀ w : {w : V // w ∈ A}, X w.val))
          (t₀ : Set (∀ w : {w : V // w ∈ B}, X w.val)),
          MeasurableSet u₀ → MeasurableSet s₀ → MeasurableSet t₀ →
          ν₁ (u₀ ×ˢ (s₀ ×ˢ t₀)) = ν₂ (u₀ ×ˢ (s₀ ×ˢ t₀)) := by
        intro u₀ s₀ t₀ hu₀ hs₀ ht₀
        rw [hν₁_rect u₀ s₀ t₀ hu₀ hs₀ ht₀, hν₂_rect u₀ s₀ t₀ hu₀ hs₀ ht₀]
        refine lintegral_congr_ae (ae_restrict_of_ae ?_)
        have hAB_S : Disjoint (A ∪ B) S := disjoint_union_left.mpr ⟨hAS, hBS⟩
        let E_AB : Set (∀ w : {w : V // w ∈ A ∪ B}, X w.val) := eAB '' (s₀ ×ˢ t₀)
        have hE_AB_meas : MeasurableSet E_AB :=
          eAB.measurableEmbedding.measurableSet_image.mpr (hs₀.prod ht₀)
        have hpre_eq :
            πA ⁻¹' s₀ ∩ πB ⁻¹' t₀ =
              (fun (x : ∀ v, X v) (v : {v : V // v ∈ A ∪ B}) ↦ x v.val) ⁻¹' E_AB := by
          ext x
          simp only [Set.mem_inter_iff, Set.mem_preimage, E_AB, Set.mem_image, Set.mem_prod]
          constructor
          · rintro ⟨hxA, hxB⟩
            refine ⟨(πA x, πB x), ⟨hxA, hxB⟩, ?_⟩
            ext ⟨v, hvAB⟩
            rcases mem_union.mp hvAB with hvA | hvB
            · change Equiv.piFinsetUnion X hAB (πA x, πB x) ⟨v, hvAB⟩ = x v
              rw [Equiv.piFinsetUnion_left X hAB hvA hvAB]
            · change Equiv.piFinsetUnion X hAB (πA x, πB x) ⟨v, hvAB⟩ = x v
              rw [Equiv.piFinsetUnion_right X hAB hvB hvAB]
          · rintro ⟨⟨yA, yB⟩, ⟨hyA, hyB⟩, heq⟩
            constructor
            · convert hyA
              ext ⟨v, hvA⟩
              have heq_v := congrFun heq ⟨v, mem_union_left B hvA⟩
              have hleft : Equiv.piFinsetUnion X hAB (yA, yB) ⟨v, mem_union_left B hvA⟩ =
                  yA ⟨v, hvA⟩ :=
                Equiv.piFinsetUnion_left X hAB hvA (mem_union_left B hvA)
              exact heq_v.symm.trans hleft
            · convert hyB
              ext ⟨v, hvB⟩
              have heq_v := congrFun heq ⟨v, mem_union_right A hvB⟩
              have hright : Equiv.piFinsetUnion X hAB (yA, yB) ⟨v, mem_union_right A hvB⟩ =
                  yB ⟨v, hvB⟩ :=
                Equiv.piFinsetUnion_right X hAB hvB (mem_union_right A hvB)
              exact heq_v.symm.trans hright
        have hcA := condExp_piPreimage_eq_densityMargin_div μ hf x₀ S A hAS s₀ hs₀
        have hcB := condExp_piPreimage_eq_densityMargin_div μ hf x₀ S B hBS t₀ ht₀
        have hcAB := condExp_piPreimage_eq_densityMargin_div μ hf x₀ S (A ∪ B) hAB_S E_AB
          hE_AB_meas
        have hmN_yS : ∀ (T : Finset V) (E₀ : Set (∀ v : {v : V // v ∈ T}, X v.val)),
            MeasurableSet E₀ → Measurable fun yS : ∀ v : {v : V // v ∈ S}, X v.val ↦
              N_fn T E₀ (mergeIn S x₀ yS) := by
          intro T E₀ hE₀
          have hπS_id : ∀ yS : ∀ v : {v : V // v ∈ S}, X v.val,
              πS (mergeIn S x₀ yS) = yS := fun yS ↦ by
            ext ⟨v, hvS⟩; simp [πS, mergeIn, hvS]
          have heq : (fun yS : ∀ v : {v : V // v ∈ S}, X v.val ↦
                N_fn T E₀ (mergeIn S x₀ yS)) =
              fun yS ↦ ∫⁻ yT : ∀ v : {v : V // v ∈ T}, X v.val,
                E₀.indicator (fun yT ↦ densityMargin μ f (T ∪ S) (mergeIn T (mergeIn S x₀ yS) yT))
                  yT
                ∂Measure.pi (fun w : {w : V // w ∈ T} ↦ μ w.val) := by
            ext yS; dsimp only [N_fn]; simp_rw [hπS_id]
          rw [heq]
          have hm_pair : Measurable (fun p : (∀ v : {v : V // v ∈ S}, X v.val) ×
              (∀ v : {v : V // v ∈ T}, X v.val) ↦
              E₀.indicator (fun yT ↦
                densityMargin μ f (T ∪ S) (mergeIn T (mergeIn S x₀ p.fst) yT)) p.snd) := by
            refine Measurable.indicator ?_ (measurable_snd hE₀)
            refine (measurable_densityMargin μ hf (T ∪ S)).comp (Measurable.of_eval fun v ↦ ?_)
            by_cases hvT : v ∈ T
            · simp only [mergeIn, hvT, ↓reduceDIte]
              exact (measurable_pi_apply (⟨v, hvT⟩ : {v : V // v ∈ T})).comp measurable_snd
            · by_cases hvS : v ∈ S
              · simp only [mergeIn, hvT, hvS, ↓reduceDIte]
                exact (measurable_pi_apply (⟨v, hvS⟩ : {v : V // v ∈ S})).comp measurable_fst
              · simp only [mergeIn, hvT, hvS, ↓reduceDIte]
                exact measurable_const
          exact hm_pair.lintegral_prod_right'
        have hmS_m : Measurable fun yS : ∀ v : {v : V // v ∈ S}, X v.val ↦
            densityMargin μ f S (mergeIn S x₀ yS) :=
          (measurable_densityMargin μ hf S).comp (measurable_mergeIn S x₀)
        let Q_lhs : (∀ w : {w : V // w ∈ S}, X w.val) → ℝ≥0∞ :=
          fun yS ↦ N_fn (A ∪ B) E_AB (mergeIn S x₀ yS)
        let Q_rhs : (∀ w : {w : V // w ∈ S}, X w.val) → ℝ≥0∞ := fun yS ↦
          N_fn A s₀ (mergeIn S x₀ yS) * N_fn B t₀ (mergeIn S x₀ yS) /
            densityMargin μ f S (mergeIn S x₀ yS)
        have hQ_lhs_m : Measurable Q_lhs := hmN_yS (A ∪ B) E_AB hE_AB_meas
        have hQ_rhs_m : Measurable Q_rhs :=
          ((hmN_yS A s₀ hs₀).mul (hmN_yS B t₀ ht₀)).div hmS_m
        let B₀ : Set (∀ w : {w : V // w ∈ S}, X w.val) :=
          {yS | 0 < densityMargin μ f S (mergeIn S x₀ yS) ∧
            densityMargin μ f S (mergeIn S x₀ yS) ≠ ⊤ ∧ Q_lhs yS ≠ Q_rhs yS}
        have hB₀_m : MeasurableSet B₀ := by
          have hne_m : MeasurableSet {yS | Q_lhs yS ≠ Q_rhs yS} := by
            rw [show {yS | Q_lhs yS ≠ Q_rhs yS} =
                {yS | Q_lhs yS < Q_rhs yS} ∪ {yS | Q_rhs yS < Q_lhs yS} from by
              ext yS; exact ne_iff_lt_or_gt]
            exact (measurableSet_lt hQ_lhs_m hQ_rhs_m).union
              (measurableSet_lt hQ_rhs_m hQ_lhs_m)
          have hmS_pos_m : MeasurableSet {yS | 0 < densityMargin μ f S (mergeIn S x₀ yS)} :=
            hmS_m measurableSet_Ioi
          have hmS_fin_m : MeasurableSet {yS | densityMargin μ f S (mergeIn S x₀ yS) ≠ ⊤} :=
            hmS_m (measurableSet_singleton ⊤).compl
          have hB₀_eq : B₀ = {yS | 0 < densityMargin μ f S (mergeIn S x₀ yS)} ∩
              ({yS | densityMargin μ f S (mergeIn S x₀ yS) ≠ ⊤} ∩
                {yS | Q_lhs yS ≠ Q_rhs yS}) := by
            ext yS; simp [B₀]
          rw [hB₀_eq]
          exact hmS_pos_m.inter (hmS_fin_m.inter hne_m)
        have hP_B₀ : P (πS ⁻¹' B₀) = 0 := by
          have hP_ae_n : ∀ᵐ x ∂P, x ∉ πS ⁻¹' B₀ := by
            have hP_pos_x : ∀ᵐ x ∂P, 0 < densityMargin μ f S (mergeIn S x₀ (πS x)) := by
              filter_upwards [densityMargin_ne_zero_ae_withDensity μ hf S] with x hx
              rw [hmS_agree]
              exact pos_iff_ne_zero.mpr hx
            filter_upwards [hce s₀ t₀ hs₀ ht₀, hcA, hcB, hcAB, hP_pos_x, hpi_fin_S] with
                x hce_x hxA hxB hxAB hmS_pos hmS_fin
            rintro ⟨_, _, hne_Q⟩
            rw [hpre_eq, hxAB, hxA, hxB] at hce_x
            let mS_x : ℝ≥0∞ := densityMargin μ f S (mergeIn S x₀ (πS x))
            have hmS_x_eq : mS_x = densityMargin μ f S x := hmS_agree x
            have hmS_pos' : mS_x ≠ 0 := hmS_pos.ne'
            have hAB_ntop : N_fn (A ∪ B) E_AB x / mS_x ≠ ⊤ :=
              ne_top_of_le_ne_top ENNReal.one_ne_top
                (ENNReal.div_le_of_le_mul (by
                  simpa [one_mul, hmS_x_eq] using hN_le (A ∪ B) E_AB x hAB_S))
            have hA_ntop : N_fn A s₀ x / mS_x ≠ ⊤ :=
              ne_top_of_le_ne_top ENNReal.one_ne_top
                (ENNReal.div_le_of_le_mul (by simpa [one_mul, hmS_x_eq] using hN_le A s₀ x hAS))
            have hB_ntop : N_fn B t₀ x / mS_x ≠ ⊤ :=
              ne_top_of_le_ne_top ENNReal.one_ne_top
                (ENNReal.div_le_of_le_mul (by simpa [one_mul, hmS_x_eq] using hN_le B t₀ x hBS))
            have hdiv_eq : N_fn (A ∪ B) E_AB x / mS_x =
                (N_fn A s₀ x / mS_x) * (N_fn B t₀ x / mS_x) := by
              have hof := congrArg ENNReal.ofReal hce_x
              rw [ENNReal.ofReal_toReal hAB_ntop, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
                ENNReal.ofReal_toReal hA_ntop, ENNReal.ofReal_toReal hB_ntop] at hof
              exact hof
            have heq_N : N_fn (A ∪ B) E_AB x =
                N_fn A s₀ x * N_fn B t₀ x / mS_x := by
              calc N_fn (A ∪ B) E_AB x
                  = (N_fn (A ∪ B) E_AB x / mS_x) * mS_x :=
                    (ENNReal.div_mul_cancel hmS_pos' hmS_fin).symm
                _ = ((N_fn A s₀ x / mS_x) * (N_fn B t₀ x / mS_x)) * mS_x := by rw [hdiv_eq]
                _ = (N_fn A s₀ x * N_fn B t₀ x) / mS_x := by
                    simp only [div_eq_mul_inv]
                    calc (N_fn A s₀ x * mS_x⁻¹) * (N_fn B t₀ x * mS_x⁻¹) * mS_x
                        = (N_fn A s₀ x * N_fn B t₀ x * mS_x⁻¹) * (mS_x⁻¹ * mS_x) := by ring
                      _ = N_fn A s₀ x * N_fn B t₀ x * mS_x⁻¹ := by
                          rw [ENNReal.inv_mul_cancel hmS_pos' hmS_fin, mul_one]
            apply hne_Q
            dsimp only [Q_lhs, Q_rhs]
            have h1 : N_fn (A ∪ B) E_AB (mergeIn S x₀ (πS x)) = N_fn (A ∪ B) E_AB x := by
              dsimp only [N_fn]; simp_rw [show πS (mergeIn S x₀ (πS x)) = πS x from by
                ext ⟨v, hvS⟩; simp [πS, mergeIn, hvS]]
            have h2 : N_fn A s₀ (mergeIn S x₀ (πS x)) = N_fn A s₀ x := by
              dsimp only [N_fn]; simp_rw [show πS (mergeIn S x₀ (πS x)) = πS x from by
                ext ⟨v, hvS⟩; simp [πS, mergeIn, hvS]]
            have h3 : N_fn B t₀ (mergeIn S x₀ (πS x)) = N_fn B t₀ x := by
              dsimp only [N_fn]; simp_rw [show πS (mergeIn S x₀ (πS x)) = πS x from by
                ext ⟨v, hvS⟩; simp [πS, mergeIn, hvS]]
            rw [h1, h2, h3]
            exact heq_N
          simpa [Set.preimage] using ae_iff.mp hP_ae_n
        have hμS_B₀ : μS B₀ = 0 := by
          rw [withDensity_apply _ (hπS hB₀_m), ← lintegral_indicator (hπS hB₀_m)] at hP_B₀
          have hGm : Measurable ((πS ⁻¹' B₀).indicator fun x : ∀ v, X v ↦ (f x : ℝ≥0∞)) :=
            (measurable_coe_nnreal_ennreal.comp hf).indicator (hπS hB₀_m)
          rw [split_pi_lintegral μ x₀ S _ hGm] at hP_B₀
          have hslice_eq : ∀ yS : ∀ v : {v : V // v ∈ S}, X v.val,
              (∫⁻ z : ∀ v : {v : V // v ∉ S}, X v.val,
                (πS ⁻¹' B₀).indicator (fun x : ∀ v, X v ↦ (f x : ℝ≥0∞))
                  (mergeOut S (mergeIn S x₀ yS) z)
                ∂Measure.pi (fun w : {w : V // w ∉ S} ↦ μ w.val)) =
                B₀.indicator (fun yS ↦ densityMargin μ f S (mergeIn S x₀ yS)) yS := by
            intro yS
            have hπS_out : ∀ z : ∀ v : {v : V // v ∉ S}, X v.val,
                πS (mergeOut S (mergeIn S x₀ yS) z) = yS := fun z ↦ by
              ext ⟨v, hvS⟩; simp [πS, mergeOut, mergeIn, hvS]
            by_cases hyS : yS ∈ B₀
            · have hz_in : ∀ z : ∀ v : {v : V // v ∉ S}, X v.val,
                  mergeOut S (mergeIn S x₀ yS) z ∈ πS ⁻¹' B₀ := fun z ↦ by
                rw [Set.mem_preimage, hπS_out z]; exact hyS
              simp_rw [Set.indicator_of_mem (hz_in _), Set.indicator_of_mem hyS]
              rfl
            · have hz_out : ∀ z : ∀ v : {v : V // v ∉ S}, X v.val,
                  mergeOut S (mergeIn S x₀ yS) z ∉ πS ⁻¹' B₀ := fun z hz ↦ by
                apply hyS; rwa [Set.mem_preimage, hπS_out z] at hz
              simp_rw [Set.indicator_of_notMem (hz_out _), lintegral_zero,
                Set.indicator_of_notMem hyS]
          simp_rw [hslice_eq, lintegral_indicator hB₀_m] at hP_B₀
          have h_zero_ae := (setLIntegral_eq_zero_iff hB₀_m hmS_m).mp hP_B₀
          have h_nB0 : ∀ᵐ yS ∂μS, yS ∉ B₀ := by
            filter_upwards [h_zero_ae] with yS hyS_z hyS_B₀
            exact hyS_B₀.left.ne' (hyS_z hyS_B₀)
          simpa using ae_iff.mp h_nB0
        have hN_yS_ae : ∀ᵐ yS ∂μS, Q_lhs yS = Q_rhs yS := by
          have hB₀_ae : ∀ᵐ yS ∂μS, yS ∉ B₀ := ae_iff.mpr (by simpa using hμS_B₀)
          filter_upwards [hB₀_ae, densityMargin_ne_top_ae_slice μ hf x₀ S] with
              yS hyS_nB hmS_fin
          by_cases hm0 : densityMargin μ f S (mergeIn S x₀ yS) = 0
          · have h_le_mS : ∀ (T : Finset V) (hTS : Disjoint T S)
                (E_T : Set (∀ v : {v : V // v ∈ T}, X v.val)),
                N_fn T E_T (mergeIn S x₀ yS) ≤ densityMargin μ f S (mergeIn S x₀ yS) := by
              intro T hTS E_T
              exact hN_le T E_T (mergeIn S x₀ yS) hTS
            have hL0 : N_fn (A ∪ B) E_AB (mergeIn S x₀ yS) = 0 :=
              le_antisymm ((h_le_mS (A ∪ B) hAB_S E_AB).trans hm0.le) zero_le
            have hA0 : N_fn A s₀ (mergeIn S x₀ yS) = 0 :=
              le_antisymm ((h_le_mS A hAS s₀).trans hm0.le) zero_le
            simp [Q_lhs, Q_rhs, hL0, hA0, hm0]
          · by_contra hne_Q
            exact hyS_nB ⟨pos_iff_ne_zero.mpr hm0, hmS_fin, hne_Q⟩
        exact hN_yS_ae
      refine Measure.ext_prod fun {u₀} {w} hu₀ hw ↦ ?_
      let α₁ := (ν₁.restrict (u₀ ×ˢ Set.univ)).map Prod.snd
      let α₂ := (ν₂.restrict (u₀ ×ˢ Set.univ)).map Prod.snd
      have hα₁ : α₁ = α₂ := by
        refine Measure.ext_prod fun {s₀} {t₀} hs₀ ht₀ ↦ ?_
        have hsub : Prod.snd ⁻¹' (s₀ ×ˢ t₀) ∩ (u₀ ×ˢ Set.univ) = u₀ ×ˢ (s₀ ×ˢ t₀) := by
          ext ⟨a, b⟩
          simp [Set.mem_prod, and_comm]
        rw [Measure.map_apply measurable_snd (hs₀.prod ht₀),
          Measure.map_apply measurable_snd (hs₀.prod ht₀),
          Measure.restrict_apply (measurable_snd (hs₀.prod ht₀)),
          Measure.restrict_apply (measurable_snd (hs₀.prod ht₀)), hsub]
        exact h_rect_all u₀ s₀ t₀ hu₀ hs₀ ht₀
      have hsub_w : Prod.snd ⁻¹' w ∩ (u₀ ×ˢ Set.univ) = u₀ ×ˢ w := by
        ext ⟨a, b⟩
        simp [Set.mem_prod, and_comm]
      have h1_w : ν₁ (u₀ ×ˢ w) = α₁ w := by
        rw [Measure.map_apply measurable_snd hw, Measure.restrict_apply (measurable_snd hw), hsub_w]
      have h2_w : ν₂ (u₀ ×ˢ w) = α₂ w := by
        rw [Measure.map_apply measurable_snd hw, Measure.restrict_apply (measurable_snd hw), hsub_w]
      rw [h1_w, h2_w, hα₁]
    have hd_ae : d₁ =ᵐ[μ_SABS] d₂ :=
      (MeasureTheory.withDensity_eq_iff_of_sigmaFinite hd₁_m.aemeasurable hd₂_m.aemeasurable).mp
        h_ν_eq
    have hmS_ntop_p : ∀ᵐ p ∂μ_SABS, densityMargin μ f S (m_SABS p) ≠ ⊤ := by
      have hx := densityMargin_ne_top_ae_of_isProbabilityMeasure μ hf S
      have h_prod : ∀ᵐ q ∂(μ_SABS.prod μrest), densityMargin μ f S (m_SABS q.fst) ≠ ⊤ := by
        refine (hmpΨ.symm.quasiMeasurePreserving.ae hx).mono fun ⟨p, z⟩ hzx ↦ ?_
        rwa [← hm_SABS_m S subset_union_right p z]
      have hnz : (ae μrest).NeBot := ae_neBot.mpr (pi_rest_ne_zero μ (A ∪ B ∪ S))
      exact (Measure.ae_ae_of_ae_prod h_prod).mono fun p hp ↦
        (@Filter.eventually_const _ (ae μrest) hnz _).mp hp
    have hmS_zero_imp_A : ∀ᵐ p ∂μ_SABS,
        densityMargin μ f S (m_SABS p) = 0 →
          densityMargin μ f (A ∪ S) (m_SABS p) = 0 := by
      let Z_S : Set (∀ w : {w : V // w ∈ S}, X w.val) :=
        {yS | densityMargin μ f S (mergeIn S x₀ yS) = 0}
      have hZ_Sm : MeasurableSet Z_S :=
        ((measurable_densityMargin μ hf S).comp (measurable_mergeIn S x₀))
          (measurableSet_singleton 0)
      let g_ind : (∀ w : {w : V // w ∈ S}, X w.val) ×
          ((∀ w : {w : V // w ∈ A}, X w.val) × (∀ w : {w : V // w ∈ B}, X w.val)) → ℝ≥0∞ :=
        fun p ↦ Z_S.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.fst * densityMargin μ f (A ∪ S) (m_SABS p)
      have hg_m : Measurable g_ind :=
        ((measurable_const.indicator hZ_Sm).comp measurable_fst).mul
          ((measurable_densityMargin μ hf (A ∪ S)).comp hm_SABS)
      have h_int_zero : ∫⁻ p, g_ind p ∂μ_SABS = 0 := by
        dsimp only [μ_SABS]
        rw [lintegral_prod _ hg_m.aemeasurable]
        have hinner0 : ∀ yS, (∫⁻ yAB : (∀ w : {w : V // w ∈ A}, X w.val) ×
              (∀ w : {w : V // w ∈ B}, X w.val), g_ind (yS, yAB) ∂μAB) = 0 := by
          intro yS
          by_cases hyS : yS ∈ Z_S
          · have hm0 : densityMargin μ f S (mergeIn S x₀ yS) = 0 := hyS
            have heq_yAB : ∀ p : (∀ w : {w : V // w ∈ A}, X w.val) ×
                  (∀ w : {w : V // w ∈ B}, X w.val),
                g_ind (yS, p) =
                  densityMargin μ f (A ∪ S) (mergeIn A (mergeIn S x₀ yS) p.fst) := fun p ↦ by
              simp only [g_ind, Set.indicator_of_mem hyS, one_mul]
              exact dependsOn_densityMargin μ f (A ∪ S) fun v hvAS ↦ by
                rcases mem_union.mp (Finset.mem_coe.mp hvAS) with hvA | hvS
                · simp [m_SABS, mergeIn, hvA]
                · have hvA : v ∉ A := disjoint_right.mp hAS hvS
                  have hvB : v ∉ B := disjoint_right.mp hBS hvS
                  simp [m_SABS, mergeIn, hvA, hvB, hvS]
            simp_rw [heq_yAB]
            have hm_A : AEMeasurable (fun yAB : (∀ w : {w : V // w ∈ A}, X w.val) ×
                  (∀ w : {w : V // w ∈ B}, X w.val) ↦
                densityMargin μ f (A ∪ S) (mergeIn A (mergeIn S x₀ yS) yAB.fst)) (μA.prod μB) :=
              (((measurable_densityMargin μ hf (A ∪ S)).comp
                (measurable_mergeIn A (mergeIn S x₀ yS))).comp measurable_fst).aemeasurable
            dsimp only [μAB]
            rw [lintegral_prod _ hm_A]
            have hA_zero : (∫⁻ yA, densityMargin μ f (A ∪ S) (mergeIn A (mergeIn S x₀ yS) yA)
                ∂μA) = 0 := by
              have hsdiff : (A ∪ S) \ A = S := Finset.union_sdiff_cancel_left hAS
              rw [lintegral_densityMargin_eq_densityMargin_sdiff μ hf
                (subset_union_left : A ⊆ A ∪ S), hsdiff, hm0]
            have hcon : ∀ yA, (∫⁻ _yB,
                densityMargin μ f (A ∪ S) (mergeIn A (mergeIn S x₀ yS) yA) ∂μB) =
                densityMargin μ f (A ∪ S) (mergeIn A (mergeIn S x₀ yS) yA) * μB Set.univ :=
              fun _ ↦ by rw [lintegral_const]
            simp_rw [hcon]
            have hm_f : Measurable (fun yA ↦
                densityMargin μ f (A ∪ S) (mergeIn A (mergeIn S x₀ yS) yA)) :=
              (measurable_densityMargin μ hf (A ∪ S)).comp
                (measurable_mergeIn A (mergeIn S x₀ yS))
            rw [lintegral_mul_const (μB Set.univ) hm_f, hA_zero, zero_mul]
          · simp_rw [g_ind, Set.indicator_of_notMem hyS, zero_mul, lintegral_zero]
        simp_rw [hinner0, lintegral_zero]
      have hg_ae0 := (lintegral_eq_zero_iff hg_m).mp h_int_zero
      filter_upwards [hg_ae0] with p hp hmS0
      have hp_mem : p.fst ∈ Z_S := by
        dsimp only [Z_S]
        have hm_eq_S : densityMargin μ f S (mergeIn S x₀ p.fst) =
            densityMargin μ f S (m_SABS p) :=
          dependsOn_densityMargin μ f S fun v hvS ↦ by
            have hvA : v ∉ A := disjoint_right.mp hAS (Finset.mem_coe.mp hvS)
            have hvB : v ∉ B := disjoint_right.mp hBS (Finset.mem_coe.mp hvS)
            simp [m_SABS, mergeIn, hvA, hvB]
        exact hm_eq_S.trans hmS0
      simpa [g_ind, Set.indicator_of_mem hp_mem] using hp
    have h_p_ae : ∀ᵐ p ∂μ_SABS,
        densityMargin μ f S (m_SABS p) * densityMargin μ f (A ∪ B ∪ S) (m_SABS p) =
          densityMargin μ f (A ∪ S) (m_SABS p) * densityMargin μ f (B ∪ S) (m_SABS p) := by
      filter_upwards [hd_ae, hmS_ntop_p, hmS_zero_imp_A] with p hdp hmS_fin hmS0_A
      by_cases hmS0 : densityMargin μ f S (m_SABS p) = 0
      · rw [hmS0, zero_mul, hmS0_A hmS0, zero_mul]
      · calc densityMargin μ f S (m_SABS p) * densityMargin μ f (A ∪ B ∪ S) (m_SABS p)
            = densityMargin μ f S (m_SABS p) * d₁ p := rfl
          _ = densityMargin μ f S (m_SABS p) * d₂ p := by rw [hdp]
          _ = densityMargin μ f (A ∪ S) (m_SABS p) * densityMargin μ f (B ∪ S) (m_SABS p) := by
              dsimp only [d₂]
              rw [mul_comm (densityMargin μ f S (m_SABS p)), ENNReal.div_mul_cancel hmS0 hmS_fin]
    have h_prod_all : ∀ᵐ (q : ((∀ w : {w : V // w ∈ S}, X w.val) ×
          ((∀ w : {w : V // w ∈ A}, X w.val) × (∀ w : {w : V // w ∈ B}, X w.val))) ×
          (∀ w : {w : V // w ∉ A ∪ B ∪ S}, X w.val)) ∂(μ_SABS.prod μrest),
        densityMargin μ f S (m_SABS q.fst) * densityMargin μ f (A ∪ B ∪ S) (m_SABS q.fst) =
          densityMargin μ f (A ∪ S) (m_SABS q.fst) *
            densityMargin μ f (B ∪ S) (m_SABS q.fst) :=
      Measure.quasiMeasurePreserving_fst.ae h_p_ae
    refine (hmpΨ.quasiMeasurePreserving.ae h_prod_all).mono fun x hx ↦ ?_
    have hm_self : ∀ T ⊆ A ∪ B ∪ S, densityMargin μ f T (m_SABS (Ψ x).fst) =
        densityMargin μ f T x := fun T hT ↦ by
      have h1 := hm_SABS_m T hT (Ψ x).fst (Ψ x).snd
      rw [Ψ.symm_apply_apply x] at h1
      exact h1.symm
    change densityMargin μ f S (m_SABS (Ψ x).fst) *
        densityMargin μ f (A ∪ B ∪ S) (m_SABS (Ψ x).fst) =
      densityMargin μ f (A ∪ S) (m_SABS (Ψ x).fst) *
        densityMargin μ f (B ∪ S) (m_SABS (Ψ x).fst) at hx
    rwa [hm_self S subset_union_right, hm_self (A ∪ B ∪ S) Subset.rfl,
      hm_self (A ∪ S) (union_subset (subset_union_left.trans subset_union_left) subset_union_right),
      hm_self (B ∪ S) (union_subset (subset_union_right.trans subset_union_left)
        subset_union_right)] at hx

/-- **Bidirectional `CondIndepFun` ↔ `DensityCondIndepAE` Equivalence** (Wasserman, §17.1 & §18.1):
for any strictly positive measurable probability density `f` wrt `Measure.pi μ` on standard Borel
spaces and pairwise disjoint `A, B, S`, coordinate conditional independence `CondIndepFun` holds
iff `DensityCondIndepAE μ f A B S` holds (without any uniform finite-marginal assumption `hfin`). -/
theorem densityCondIndepAE_iff_condIndepFun {V : Type*} [Fintype V] [DecidableEq V]
    {X : V → Type*} [∀ v, MeasurableSpace (X v)] [∀ v, StandardBorelSpace (X v)]
    (μ : ∀ v, Measure (X v)) [∀ v, SigmaFinite (μ v)] [∀ v, NeZero (μ v)]
    {f : (∀ v, X v) → ℝ≥0} (hf : Measurable f) (_hpos : ∀ x, 0 < f x)
    {A B S : Finset V} (hAB : Disjoint A B) (hAS : Disjoint A S) (hBS : Disjoint B S)
    [IsProbabilityMeasure ((Measure.pi μ).withDensity fun x ↦ (f x : ℝ≥0∞))] :
    DensityCondIndepAE μ f A B S ↔
      CondIndepFun
        (MeasurableSpace.comap (fun (x : ∀ v, X v) (v : {v : V // v ∈ S}) ↦ x v.val) inferInstance)
        (Measurable.comap_le (Measurable.of_eval fun v ↦ measurable_pi_apply v.val))
        (fun (x : ∀ v, X v) (v : {v : V // v ∈ A}) ↦ x v.val)
        (fun (x : ∀ v, X v) (v : {v : V // v ∈ B}) ↦ x v.val)
        ((Measure.pi μ).withDensity fun x ↦ (f x : ℝ≥0∞)) :=
  densityCondIndepAE_iff_condIndepFun_general μ hf hAB hAS hBS

/-- **Almost-Everywhere Intersection Property for Positive Probability Densities**
(Wasserman, Theorem 17.2 / §18.1): for any strictly positive probability density wrt `Measure.pi μ`,
`DensityCondIndepAE` satisfies intersection on pairwise disjoint blocks without `hfin`. -/
theorem densityCondIndepAE_intersection_of_pos {V : Type*} [Fintype V] [DecidableEq V]
    {X : V → Type*} [∀ v, MeasurableSpace (X v)]
    (μ : ∀ v, Measure (X v)) [∀ v, SigmaFinite (μ v)] [∀ v, NeZero (μ v)]
    {f : (∀ v, X v) → ℝ≥0} (hf : Measurable f) (hpos : ∀ x, 0 < f x)
    [IsProbabilityMeasure ((Measure.pi μ).withDensity fun x ↦ (f x : ℝ≥0∞))]
    {A B D S : Finset V} (_hAB : Disjoint A B) (hAD : Disjoint A D) (_hAS : Disjoint A S)
    (hBD : Disjoint B D) (_hBS : Disjoint B S) (hDS : Disjoint D S)
    (hB : DensityCondIndepAE μ f A B (S ∪ D)) (hD : DensityCondIndepAE μ f A D (S ∪ B)) :
    DensityCondIndepAE μ f A (B ∪ D) S := by
  have hne : ∀ v : V, Nonempty (X v) := nonempty_of_isProbabilityMeasure_withDensity μ f
  let x₀ : ∀ v, X v := fun v ↦ Classical.arbitrary (X v)
  have hy : ∀ᵐ y ∂Measure.pi μ,
      densityMargin μ f (A ∪ (S ∪ D)) y * densityMargin μ f (S ∪ B) y =
        densityMargin μ f (A ∪ (S ∪ B)) y * densityMargin μ f (S ∪ D) y := by
    filter_upwards [hB, hD,
      densityMargin_ne_top_ae_of_isProbabilityMeasure μ hf (B ∪ (S ∪ D))] with y h₁ h₂ hm_fin
    rw [show A ∪ D ∪ (S ∪ B) = A ∪ B ∪ (S ∪ D) by ac_rfl,
      show D ∪ (S ∪ B) = B ∪ (S ∪ D) by ac_rfl] at h₂
    have hm_pos : densityMargin μ f (B ∪ (S ∪ D)) y ≠ 0 :=
      (densityMargin_pos μ hf hpos (B ∪ (S ∪ D)) y).ne'
    have hmul :
        densityMargin μ f (B ∪ (S ∪ D)) y *
            (densityMargin μ f (A ∪ (S ∪ D)) y * densityMargin μ f (S ∪ B) y) =
          densityMargin μ f (B ∪ (S ∪ D)) y *
            (densityMargin μ f (A ∪ (S ∪ B)) y * densityMargin μ f (S ∪ D) y) := by
      calc densityMargin μ f (B ∪ (S ∪ D)) y *
            (densityMargin μ f (A ∪ (S ∪ D)) y * densityMargin μ f (S ∪ B) y)
          = densityMargin μ f (S ∪ B) y *
              (densityMargin μ f (A ∪ (S ∪ D)) y * densityMargin μ f (B ∪ (S ∪ D)) y) := by ring
        _ = densityMargin μ f (S ∪ B) y *
              (densityMargin μ f (S ∪ D) y * densityMargin μ f (A ∪ B ∪ (S ∪ D)) y) := by rw [← h₁]
        _ = densityMargin μ f (S ∪ D) y *
              (densityMargin μ f (S ∪ B) y * densityMargin μ f (A ∪ B ∪ (S ∪ D)) y) := by ring
        _ = densityMargin μ f (S ∪ D) y *
              (densityMargin μ f (A ∪ (S ∪ B)) y * densityMargin μ f (B ∪ (S ∪ D)) y) := by rw [h₂]
        _ = densityMargin μ f (B ∪ (S ∪ D)) y *
              (densityMargin μ f (A ∪ (S ∪ B)) y * densityMargin μ f (S ∪ D) y) := by ring
    exact ennreal_mul_left_cancel hm_pos hm_fin hmul
  have hs1 : (A ∪ (S ∪ D)) \ D = A ∪ S := by
    ext v
    simp only [mem_sdiff, mem_union]
    constructor
    · rintro ⟨hvA | hvS | hvD, hnvD⟩
      · exact Or.inl hvA
      · exact Or.inr hvS
      · exact absurd hvD hnvD
    · rintro (hvA | hvS)
      · exact ⟨Or.inl hvA, disjoint_left.mp hAD hvA⟩
      · exact ⟨Or.inr (Or.inl hvS), disjoint_right.mp hDS hvS⟩
  have hs2 : (S ∪ D) \ D = S := by
    ext v
    simp only [mem_sdiff, mem_union]
    constructor
    · rintro ⟨hvS | hvD, hnvD⟩
      · exact hvS
      · exact absurd hvD hnvD
    · intro hvS
      exact ⟨Or.inl hvS, disjoint_right.mp hDS hvS⟩
  have hAB_S : DensityCondIndepAE μ f A B S := by
    let ΦD := (MeasurableEquiv.piEquivPiSubtypeProd X (fun v ↦ v ∈ D)).trans
      MeasurableEquiv.prodComm
    have hmpΦD : MeasurePreserving ΦD (Measure.pi μ)
        ((Measure.pi fun w : {w : V // w ∉ D} ↦ μ w.val).prod
          (Measure.pi fun w : {w : V // w ∈ D} ↦ μ w.val)) := by
      convert Measure.measurePreserving_swap.comp
        (measurePreserving_piEquivPiSubtypeProd μ (fun v ↦ v ∈ D))
      rfl
    let base (yDc : ∀ v : {v : V // v ∉ D}, X v.val) : ∀ v, X v :=
      fun v ↦ if hv : v ∈ D then x₀ v else yDc ⟨v, hv⟩
    have hΦD_eq : ∀ yDc yD, ΦD.symm (yDc, yD) = mergeIn D (base yDc) yD := by
      intro yDc yD
      ext v
      change (MeasurableEquiv.piEquivPiSubtypeProd X (fun v ↦ v ∈ D)).symm (yD, yDc) v =
        mergeIn D (base yDc) yD v
      rw [MeasurableEquiv.piEquivPiSubtypeProd_symm_apply]
      by_cases hv : v ∈ D
      · simp [mergeIn, hv]
      · simp [mergeIn, base, hv]
    have hy_prod : ∀ᵐ p ∂((Measure.pi fun w : {w : V // w ∉ D} ↦ μ w.val).prod
          (Measure.pi fun w : {w : V // w ∈ D} ↦ μ w.val)),
        densityMargin μ f (A ∪ (S ∪ D)) (mergeIn D (base p.fst) p.snd) *
            densityMargin μ f (S ∪ B) (mergeIn D (base p.fst) p.snd) =
          densityMargin μ f (A ∪ (S ∪ B)) (mergeIn D (base p.fst) p.snd) *
            densityMargin μ f (S ∪ D) (mergeIn D (base p.fst) p.snd) := by
      refine (hmpΦD.symm.quasiMeasurePreserving.ae hy).mono fun ⟨yDc, yD⟩ h ↦ ?_
      rwa [← hΦD_eq yDc yD]
    have hy_Dc : ∀ᵐ yDc ∂(Measure.pi fun w : {w : V // w ∉ D} ↦ μ w.val),
        densityMargin μ f S (base yDc) * densityMargin μ f (A ∪ B ∪ S) (base yDc) =
          densityMargin μ f (A ∪ S) (base yDc) * densityMargin μ f (B ∪ S) (base yDc) := by
      refine (Measure.ae_ae_of_ae_prod hy_prod).mono fun yDc hyD ↦ ?_
      let x := base yDc
      have hD_sub1 : D ⊆ A ∪ (S ∪ D) := subset_union_right.trans subset_union_right
      have hD_sub2 : D ⊆ S ∪ D := subset_union_right
      have hSB_indep : ∀ z : ∀ v : {v : V // v ∈ D}, X v.val,
          densityMargin μ f (S ∪ B) (mergeIn D x z) = densityMargin μ f (S ∪ B) x := fun z ↦
        dependsOn_densityMargin μ f (S ∪ B) fun v hvSB ↦ by
          have hvD : v ∉ D := by
            rcases mem_union.mp (Finset.mem_coe.mp hvSB) with hvS | hvB
            · exact disjoint_right.mp hDS hvS
            · exact disjoint_left.mp hBD hvB
          simp [mergeIn, hvD]
      have hASB_indep : ∀ z : ∀ v : {v : V // v ∈ D}, X v.val,
          densityMargin μ f (A ∪ (S ∪ B)) (mergeIn D x z) =
            densityMargin μ f (A ∪ (S ∪ B)) x := fun z ↦
        dependsOn_densityMargin μ f (A ∪ (S ∪ B)) fun v hvASB ↦ by
          have hvD : v ∉ D := by
            rcases mem_union.mp (Finset.mem_coe.mp hvASB) with hvA | hvSB
            · exact disjoint_left.mp hAD hvA
            · rcases mem_union.mp hvSB with hvS | hvB
              · exact disjoint_right.mp hDS hvS
              · exact disjoint_left.mp hBD hvB
          simp [mergeIn, hvD]
      have h_int := lintegral_congr_ae hyD
      have h1 :
          (∫⁻ z : ∀ v : {v : V // v ∈ D}, X v.val,
              densityMargin μ f (A ∪ (S ∪ D)) (mergeIn D x z) *
                densityMargin μ f (S ∪ B) (mergeIn D x z)
              ∂Measure.pi (fun v : {v : V // v ∈ D} ↦ μ v.val)) =
            densityMargin μ f (A ∪ S) x * densityMargin μ f (S ∪ B) x := by
        simp_rw [hSB_indep, mul_comm _ (densityMargin μ f (S ∪ B) x)]
        have hm_asd : Measurable
            (fun z : ∀ v : {v : V // v ∈ D}, X v.val ↦
              densityMargin μ f (A ∪ (S ∪ D)) (mergeIn D x z)) :=
          (measurable_densityMargin μ hf _).comp (measurable_mergeIn D x)
        rw [lintegral_const_mul _ hm_asd,
          lintegral_densityMargin_eq_densityMargin_sdiff μ hf hD_sub1 x, hs1, mul_comm]
      have h2 :
          (∫⁻ z : ∀ v : {v : V // v ∈ D}, X v.val,
              densityMargin μ f (A ∪ (S ∪ B)) (mergeIn D x z) *
                densityMargin μ f (S ∪ D) (mergeIn D x z)
              ∂Measure.pi (fun v : {v : V // v ∈ D} ↦ μ v.val)) =
            densityMargin μ f (A ∪ (S ∪ B)) x * densityMargin μ f S x := by
        simp_rw [hASB_indep]
        have hm_sd : Measurable
            (fun z : ∀ v : {v : V // v ∈ D}, X v.val ↦
              densityMargin μ f (S ∪ D) (mergeIn D x z)) :=
          (measurable_densityMargin μ hf _).comp (measurable_mergeIn D x)
        rw [lintegral_const_mul _ hm_sd,
          lintegral_densityMargin_eq_densityMargin_sdiff μ hf hD_sub2 x, hs2]
      have hres := h1.symm.trans (h_int.trans h2)
      rw [show A ∪ B ∪ S = A ∪ (S ∪ B) by ac_rfl, show B ∪ S = S ∪ B by ac_rfl]
      calc densityMargin μ f S x * densityMargin μ f (A ∪ (S ∪ B)) x
          = densityMargin μ f (A ∪ (S ∪ B)) x * densityMargin μ f S x := mul_comm _ _
        _ = densityMargin μ f (A ∪ S) x * densityMargin μ f (S ∪ B) x := hres.symm
    have h_res_prod : ∀ᵐ p ∂((Measure.pi fun w : {w : V // w ∉ D} ↦ μ w.val).prod
          (Measure.pi fun w : {w : V // w ∈ D} ↦ μ w.val)),
        densityMargin μ f S (base p.fst) * densityMargin μ f (A ∪ B ∪ S) (base p.fst) =
          densityMargin μ f (A ∪ S) (base p.fst) * densityMargin μ f (B ∪ S) (base p.fst) :=
      Measure.quasiMeasurePreserving_fst.ae hy_Dc
    refine (hmpΦD.quasiMeasurePreserving.ae h_res_prod).mono fun x hx ↦ ?_
    have hagree : ∀ T, T ⊆ A ∪ B ∪ S → densityMargin μ f T (base (ΦD x).fst) =
        densityMargin μ f T x := fun T hT ↦
      dependsOn_densityMargin μ f T fun v hv ↦ by
        have hvD : v ∉ D := by
          rcases mem_union.mp (hT (Finset.mem_coe.mp hv)) with hvAB | hvS
          · rcases mem_union.mp hvAB with hvA | hvB
            · exact disjoint_left.mp hAD hvA
            · exact disjoint_left.mp hBD hvB
          · exact disjoint_right.mp hDS hvS
        simp only [base, hvD, ↓reduceDIte]
        rfl
    change densityMargin μ f S (base (ΦD x).fst) *
        densityMargin μ f (A ∪ B ∪ S) (base (ΦD x).fst) =
      densityMargin μ f (A ∪ S) (base (ΦD x).fst) *
        densityMargin μ f (B ∪ S) (base (ΦD x).fst) at hx
    rwa [hagree S subset_union_right, hagree (A ∪ B ∪ S) Subset.rfl,
      hagree (A ∪ S) (union_subset (subset_union_left.trans subset_union_left) subset_union_right),
      hagree (B ∪ S) (union_subset (subset_union_right.trans subset_union_left)
        subset_union_right)] at hx
  filter_upwards [hAB_S, hD,
    densityMargin_ne_top_ae_of_isProbabilityMeasure μ hf (B ∪ S)] with x h1 h2 hmBS_fin
  have hmBS_pos : densityMargin μ f (B ∪ S) x ≠ 0 := (densityMargin_pos μ hf hpos (B ∪ S) x).ne'
  rw [show A ∪ D ∪ (S ∪ B) = A ∪ (B ∪ D) ∪ S by ac_rfl,
    show D ∪ (S ∪ B) = B ∪ D ∪ S by ac_rfl,
    show A ∪ (S ∪ B) = A ∪ B ∪ S by ac_rfl] at h2
  have hmul :
      densityMargin μ f (B ∪ S) x *
          (densityMargin μ f S x * densityMargin μ f (A ∪ (B ∪ D) ∪ S) x) =
        densityMargin μ f (B ∪ S) x *
          (densityMargin μ f (A ∪ S) x * densityMargin μ f (B ∪ D ∪ S) x) := by
    calc densityMargin μ f (B ∪ S) x *
          (densityMargin μ f S x * densityMargin μ f (A ∪ (B ∪ D) ∪ S) x)
        = densityMargin μ f S x *
            (densityMargin μ f (B ∪ S) x * densityMargin μ f (A ∪ (B ∪ D) ∪ S) x) := by ring
      _ = densityMargin μ f S x *
            (densityMargin μ f (A ∪ B ∪ S) x * densityMargin μ f (B ∪ D ∪ S) x) := by
          rw [show S ∪ B = B ∪ S by ac_rfl] at h2
          rw [h2]
      _ = densityMargin μ f (B ∪ D ∪ S) x *
            (densityMargin μ f S x * densityMargin μ f (A ∪ B ∪ S) x) := by ring
      _ = densityMargin μ f (B ∪ D ∪ S) x *
            (densityMargin μ f (A ∪ S) x * densityMargin μ f (B ∪ S) x) := by rw [h1]
      _ = densityMargin μ f (B ∪ S) x *
            (densityMargin μ f (A ∪ S) x * densityMargin μ f (B ∪ D ∪ S) x) := by ring
  exact ennreal_mul_left_cancel hmBS_pos hmBS_fin hmul

/-- **Measure-Theoretic `ProbabilityTheory.CondIndepFun` Bridge**:
if `(Measure.pi μ).withDensity (f ·)` is a probability measure on standard Borel coordinate spaces
with positive measurable density `f` and finite marginals, then `DensityCondIndep μ f A B S` implies
true conditional independence `CondIndepFun` of the coordinate projections onto `A` and `B`
given the projection onto `S`. -/
theorem densityCondIndep_imp_condIndepFun {V : Type*} [Fintype V] [DecidableEq V]
    {X : V → Type*} [∀ v, MeasurableSpace (X v)] [∀ v, StandardBorelSpace (X v)]
    (μ : ∀ v, Measure (X v)) [∀ v, SigmaFinite (μ v)] [∀ v, NeZero (μ v)]
    {f : (∀ v, X v) → ℝ≥0} (hf : Measurable f) (hpos : ∀ x, 0 < f x)
    (_hfin : ∀ T x, densityMargin μ f T x ≠ ⊤)
    {A B S : Finset V} (hAB : Disjoint A B) (hAS : Disjoint A S) (hBS : Disjoint B S)
    (hCI : DensityCondIndep μ f A B S)
    [IsProbabilityMeasure ((Measure.pi μ).withDensity fun x ↦ (f x : ℝ≥0∞))] :
    CondIndepFun
      (MeasurableSpace.comap (fun (x : ∀ v, X v) (v : {v : V // v ∈ S}) ↦ x v.val) inferInstance)
      (Measurable.comap_le (Measurable.of_eval fun v ↦ measurable_pi_apply v.val))
      (fun (x : ∀ v, X v) (v : {v : V // v ∈ A}) ↦ x v.val)
      (fun (x : ∀ v, X v) (v : {v : V // v ∈ B}) ↦ x v.val)
      ((Measure.pi μ).withDensity fun x ↦ (f x : ℝ≥0∞)) :=
  (densityCondIndepAE_iff_condIndepFun μ hf hpos hAB hAS hBS).mp (ae_of_all _ hCI)

/-- **Multivariate Gaussian Graphical Model Density** (Wasserman, §18.3 / §18.5):
density `Z⁻¹ * exp (-1/2 * (x - m)ᵀ Ω (x - m))` on `ℝ^p` parameterized by mean `m`,
precision matrix `Ω`, and normalizing constant `Z`. -/
noncomputable def ggmDensity {p : ℕ} (m : Fin p → ℝ) (Ω : Matrix (Fin p) (Fin p) ℝ)
    (Z : ℝ) (x : Fin p → ℝ) : ℝ≥0 :=
  Real.toNNReal (Z⁻¹ * Real.exp (-(1 / 2 : ℝ) * ((x - m) ⬝ᵥ (Ω *ᵥ (x - m)))))

private lemma lintegral_pi_fin_prod :
    ∀ {k : ℕ} (g : Fin k → ℝ → ℝ≥0∞), (∀ i, Measurable (g i)) →
      (∫⁻ y : Fin k → ℝ, ∏ i, g i (y i) ∂Measure.pi (fun _ : Fin k ↦ (volume : Measure ℝ))) =
        ∏ i, ∫⁻ t : ℝ, g i t ∂volume
  | 0, g, _ => by
      simp only [Finset.univ_eq_empty, Finset.prod_empty, lintegral_const, Measure.pi_univ,
        one_mul]
  | k + 1, g, hg => by
      let Φ_sub := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin (k + 1) ↦ ℝ)
        (fun i ↦ i = 0)
      have hmp_sub := measurePreserving_piEquivPiSubtypeProd
        (fun _ : Fin (k + 1) ↦ (volume : Measure ℝ)) (fun i : Fin (k + 1) ↦ i = 0)
      obtain ⟨Φ₀, hmp₀, hΦ₀⟩ := singleton_pi_equiv (X := fun _ : Fin (k + 1) ↦ ℝ)
        (fun _ ↦ (volume : Measure ℝ)) (P := fun i : Fin (k + 1) ↦ i = 0) (a := 0)
        (fun _ ↦ Iff.rfl)
      let e_tail : Fin k ≃ {i : Fin (k + 1) // i ≠ 0} :=
        { toFun := fun i ↦ ⟨i.succ, Fin.succ_ne_zero i⟩
          invFun := fun ⟨i, hi⟩ ↦ i.pred hi
          left_inv := fun i ↦ Fin.pred_succ i
          right_inv := fun ⟨i, hi⟩ ↦ Subtype.ext (Fin.succ_pred i hi) }
      let Φ_tail : (Fin k → ℝ) ≃ᵐ (∀ w : {i : Fin (k + 1) // i ≠ 0}, ℝ) :=
        MeasurableEquiv.piCongrLeft (fun _ : {i : Fin (k + 1) // i ≠ 0} ↦ ℝ) e_tail
      have hmp_tail : MeasurePreserving Φ_tail
          (Measure.pi (fun _ : Fin k ↦ (volume : Measure ℝ)))
          (Measure.pi (fun _ : {i : Fin (k + 1) // i ≠ 0} ↦ (volume : Measure ℝ))) :=
        measurePreserving_piCongrLeft (fun _ ↦ (volume : Measure ℝ)) e_tail
      let Ψ : ℝ × (Fin k → ℝ) ≃ᵐ (Fin (k + 1) → ℝ) :=
        (Φ₀.prodCongr Φ_tail).trans Φ_sub.symm
      have hmp_Ψ : MeasurePreserving Ψ
          ((volume : Measure ℝ).prod (Measure.pi (fun _ : Fin k ↦ (volume : Measure ℝ))))
          (Measure.pi (fun _ : Fin (k + 1) ↦ (volume : Measure ℝ))) :=
        hmp_sub.symm.comp (hmp₀.prod hmp_tail)
      have hsplit : ∀ (t : ℝ) (z : Fin k → ℝ),
          (∏ i : Fin (k + 1), g i (Ψ (t, z) i)) = g 0 t * ∏ i : Fin k, g i.succ (z i) := by
        intro t z
        rw [Fin.prod_univ_succ]
        refine congrArg₂ (· * ·) ?_ ?_
        · have h0 : Ψ (t, z) 0 = Φ₀ t ⟨0, rfl⟩ := by
            change (Φ_sub.symm (Φ₀ t, Φ_tail z)) 0 = _
            simp [Φ_sub, MeasurableEquiv.piEquivPiSubtypeProd]
          rw [h0, hΦ₀ t rfl]
        · refine Finset.prod_congr rfl fun i _ ↦ ?_
          have hi : Ψ (t, z) i.succ = Φ_tail z ⟨i.succ, Fin.succ_ne_zero i⟩ := by
            change (Φ_sub.symm (Φ₀ t, Φ_tail z)) i.succ = _
            simp [Φ_sub, MeasurableEquiv.piEquivPiSubtypeProd, Fin.succ_ne_zero i]
          have htail : Φ_tail z ⟨i.succ, Fin.succ_ne_zero i⟩ = z i := by
            change Φ_tail z (e_tail i) = z i
            exact Equiv.piCongrLeft_apply_apply (fun _ ↦ ℝ) e_tail z i
          rw [hi, htail]
      have hprod_meas : Measurable (fun z : Fin k → ℝ ↦ ∏ i : Fin k, g i.succ (z i)) :=
        Finset.measurable_prod _ fun i _ ↦ (hg i.succ).comp (measurable_pi_apply i)
      rw [← hmp_Ψ.lintegral_comp_emb Ψ.measurableEmbedding
        (fun y : Fin (k + 1) → ℝ ↦ ∏ i, g i (y i))]
      simp_rw [hsplit]
      rw [lintegral_prod_mul (hg 0).aemeasurable hprod_meas.aemeasurable,
        lintegral_pi_fin_prod (fun i : Fin k ↦ g i.succ) (fun i ↦ hg i.succ),
        Fin.prod_univ_succ]

/-- Every coordinate marginal of a multivariate Gaussian graphical model with positive definite
precision matrix `Ω` and `0 < Z` is finite everywhere on `ℝ^p`. -/
theorem ggm_densityMargin_ne_top {p : ℕ} {m : Fin p → ℝ} {Ω : Matrix (Fin p) (Fin p) ℝ}
    {Z : ℝ} (hΩ : Ω.PosDef) (hZ : 0 < Z) (S : Finset (Fin p)) (x : Fin p → ℝ) :
    densityMargin (fun _ : Fin p ↦ (volume : Measure ℝ)) (ggmDensity m Ω Z) S x ≠ ⊤ := by
  have hcoercive : ∃ c : ℝ, 0 < c ∧ ∀ y : Fin p → ℝ, c * ∑ i : Fin p, y i ^ 2 ≤ y ⬝ᵥ (Ω *ᵥ y) := by
    by_cases hp : p = 0
    · subst hp
      exact ⟨1, zero_lt_one, fun y ↦ by simp⟩
    · have hp_pos : 0 < p := Nat.pos_of_ne_zero hp
      let q : EuclideanSpace ℝ (Fin p) → ℝ := fun v ↦ v.ofLp ⬝ᵥ (Ω *ᵥ v.ofLp)
      have hcont_sum : ∀ (s : Finset (Fin p))
          (g : Fin p → EuclideanSpace ℝ (Fin p) → ℝ), (∀ i, Continuous (g i)) →
          Continuous (fun v ↦ ∑ i ∈ s, g i v) := fun s g hg ↦
        Finset.induction_on s continuous_const fun a s' ha hs' ↦ by
          have hfun : (fun v ↦ ∑ i ∈ insert a s', g i v) = fun v ↦ g a v + ∑ i ∈ s', g i v :=
            funext fun v ↦ Finset.sum_insert ha
          rw [hfun]
          exact (hg a).add hs'
      have hq_cont : Continuous q := by
        dsimp only [q, dotProduct, Matrix.mulVec]
        refine hcont_sum _ _ fun i ↦ (PiLp.continuous_apply 2 _ i).mul ?_
        exact hcont_sum _ _ fun j ↦ continuous_const.mul (PiLp.continuous_apply 2 _ j)
      have hs_comp : IsCompact (Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1) :=
        isCompact_sphere 0 1
      let u₀ : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (Pi.single ⟨0, hp_pos⟩ (1 : ℝ))
      have hu₀ : u₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1 := by
        have hnorm_sq : ‖u₀‖ ^ 2 = 1 := by
          rw [EuclideanSpace.real_norm_sq_eq]
          change ∑ i : Fin p, (Pi.single (M := fun _ : Fin p ↦ ℝ) ⟨0, hp_pos⟩ (1 : ℝ) i) ^ 2 = 1
          rw [Finset.sum_eq_single ⟨0, hp_pos⟩]
          · simp
          · intro j _ hj
            simp [Pi.single_eq_of_ne hj]
          · intro hmem
            exact absurd (Finset.mem_univ _) hmem
        rw [Metric.mem_sphere, dist_zero_right]
        nlinarith [norm_nonneg u₀]
      obtain ⟨v₀, hv₀_mem, hv₀_min⟩ :=
        hs_comp.exists_isMinOn ⟨u₀, hu₀⟩ hq_cont.continuousOn
      have hv₀_ne : v₀.ofLp ≠ 0 := by
        intro h0
        have hnorm : ‖v₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hv₀_mem
        have hv0 : v₀ = 0 := WithLp.ofLp_injective 2 h0
        simp [hv0] at hnorm
      have hc_pos : 0 < q v₀ := by
        simpa [q] using hΩ.dotProduct_mulVec_pos hv₀_ne
      refine ⟨q v₀, hc_pos, fun y ↦ ?_⟩
      by_cases hy : y = 0
      · subst hy; simp
      · let v : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 y
        have hv_ne : v ≠ 0 := fun h ↦ hy (congrArg WithLp.ofLp h)
        have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.2 hv_ne
        let u : EuclideanSpace ℝ (Fin p) := (‖v‖⁻¹) • v
        have hu_mem : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1 := by
          rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
            inv_mul_cancel₀ hv_norm_pos.ne']
        have hmin : q v₀ ≤ q u := hv₀_min hu_mem
        have hqu : q u = (‖v‖ ^ 2)⁻¹ * (y ⬝ᵥ (Ω *ᵥ y)) := by
          have hu_eq : ∀ i, u.ofLp i = ‖v‖⁻¹ * y i := fun i ↦ rfl
          simp only [q, dotProduct, Matrix.mulVec, hu_eq]
          have hterm : ∀ i j : Fin p,
              (‖v‖⁻¹ * y i) * (Ω i j * (‖v‖⁻¹ * y j)) =
                (‖v‖ ^ 2)⁻¹ * (y i * (Ω i j * y j)) := fun i j ↦ by
            rw [← inv_pow]
            ring
          calc ∑ i : Fin p, (‖v‖⁻¹ * y i) * ∑ j : Fin p, Ω i j * (‖v‖⁻¹ * y j)
              = ∑ i : Fin p, ∑ j : Fin p, (‖v‖⁻¹ * y i) * (Ω i j * (‖v‖⁻¹ * y j)) := by
                  refine Finset.sum_congr rfl fun i _ ↦ ?_
                  exact Finset.mul_sum _ _ _
            _ = ∑ i : Fin p, ∑ j : Fin p, (‖v‖ ^ 2)⁻¹ * (y i * (Ω i j * y j)) := by
                  refine Finset.sum_congr rfl fun i _ ↦
                    Finset.sum_congr rfl fun j _ ↦ hterm i j
            _ = (‖v‖ ^ 2)⁻¹ * ∑ i : Fin p, y i * ∑ j : Fin p, Ω i j * y j := by
                  simp_rw [← Finset.mul_sum]
        rw [hqu] at hmin
        have hv_sq_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos hv_norm_pos
        have hsum_sq : ‖v‖ ^ 2 = ∑ i : Fin p, y i ^ 2 :=
          EuclideanSpace.real_norm_sq_eq v
        rw [← hsum_sq]
        exact (le_mul_inv_iff₀ hv_sq_pos).1 (by simpa [mul_comm] using hmin)
  obtain ⟨c, hc, hquad⟩ := hcoercive
  have hpoint : ∀ z : ∀ w : {w : Fin p // w ∉ S}, ℝ,
      (ggmDensity m Ω Z (mergeOut S x z) : ℝ≥0∞) ≤
        ENNReal.ofReal Z⁻¹ *
          ∏ i : {i : Fin p // i ∉ S},
            ENNReal.ofReal (Real.exp (-(c / 2) * (z i - m i.val) ^ 2)) := by
    intro z
    dsimp only [ggmDensity]
    change ENNReal.ofReal _ ≤ _
    have hsum_ge :
        c * ∑ i : {i : Fin p // i ∉ S}, (z i - m i.val) ^ 2 ≤
          ((mergeOut S x z - m) ⬝ᵥ (Ω *ᵥ (mergeOut S x z - m))) := by
      have hquad_x := hquad (mergeOut S x z - m)
      have hsub :
          ∑ i : {i : Fin p // i ∉ S}, (z i - m i.val) ^ 2 ≤
            ∑ i : Fin p, (mergeOut S x z i - m i) ^ 2 := by
        rw [← Finset.sum_filter_add_sum_filter_not (univ : Finset (Fin p)) (fun i ↦ i ∉ S)]
        have hpart1 :
            ∑ i : {i : Fin p // i ∉ S}, (z i - m i.val) ^ 2 =
              ∑ i ∈ univ.filter (fun i : Fin p ↦ i ∉ S), (mergeOut S x z i - m i) ^ 2 := by
          refine Finset.sum_bij (fun i _ ↦ i.val)
            (fun i _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, i.property⟩)
            (fun i j _ _ h ↦ Subtype.ext h)
            (fun i hi ↦ ⟨⟨i, (Finset.mem_filter.1 hi).2⟩, Finset.mem_univ _, rfl⟩)
            (fun i _ ↦ by
              have hi : i.val ∉ S := i.property
              simp only [mergeOut, hi, ↓reduceDIte])
        rw [hpart1]
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
      exact (mul_le_mul_of_nonneg_left hsub hc.le).trans hquad_x
    have hexp_le :
        Real.exp (-(1 / 2 : ℝ) * ((mergeOut S x z - m) ⬝ᵥ (Ω *ᵥ (mergeOut S x z - m)))) ≤
          ∏ i : {i : Fin p // i ∉ S}, Real.exp (-(c / 2) * (z i - m i.val) ^ 2) := by
      rw [← Real.exp_sum, Real.exp_le_exp]
      rw [← Finset.mul_sum]
      linarith
    have hle_real :
        Z⁻¹ * Real.exp (-(1 / 2 : ℝ) * ((mergeOut S x z - m) ⬝ᵥ (Ω *ᵥ (mergeOut S x z - m)))) ≤
          Z⁻¹ * ∏ i : {i : Fin p // i ∉ S}, Real.exp (-(c / 2) * (z i - m i.val) ^ 2) :=
      mul_le_mul_of_nonneg_left hexp_le (inv_nonneg.2 hZ.le)
    calc ENNReal.ofReal
          (Z⁻¹ * Real.exp (-(1 / 2 : ℝ) * ((mergeOut S x z - m) ⬝ᵥ (Ω *ᵥ (mergeOut S x z - m)))))
        ≤ ENNReal.ofReal
            (Z⁻¹ * ∏ i : {i : Fin p // i ∉ S}, Real.exp (-(c / 2) * (z i - m i.val) ^ 2)) :=
          ENNReal.ofReal_le_ofReal hle_real
      _ = ENNReal.ofReal Z⁻¹ * ENNReal.ofReal
            (∏ i : {i : Fin p // i ∉ S}, Real.exp (-(c / 2) * (z i - m i.val) ^ 2)) :=
          ENNReal.ofReal_mul (inv_nonneg.2 hZ.le)
      _ = ENNReal.ofReal Z⁻¹ *
            ∏ i : {i : Fin p // i ∉ S},
              ENNReal.ofReal (Real.exp (-(c / 2) * (z i - m i.val) ^ 2)) := by
          congr 1
          exact ENNReal.ofReal_prod_of_nonneg fun i _ ↦ (Real.exp_pos _).le
  have hmono : densityMargin (fun _ ↦ volume) (ggmDensity m Ω Z) S x ≤
      ENNReal.ofReal Z⁻¹ *
        ∫⁻ z : ∀ w : {w : Fin p // w ∉ S}, ℝ,
          ∏ i : {i : Fin p // i ∉ S}, ENNReal.ofReal (Real.exp (-(c / 2) * (z i - m i.val) ^ 2))
          ∂Measure.pi (fun _ : {w : Fin p // w ∉ S} ↦ (volume : Measure ℝ)) := by
    have hm_prod : Measurable (fun z : ∀ w : {w : Fin p // w ∉ S}, ℝ ↦
        ∏ i : {i : Fin p // i ∉ S}, ENNReal.ofReal (Real.exp (-(c / 2) * (z i - m i.val) ^ 2))) :=
      Finset.measurable_prod _ fun i _ ↦ by
        exact ENNReal.continuous_ofReal.measurable.comp
          (Real.continuous_exp.measurable.comp
            (measurable_const.mul ((measurable_pi_apply i).sub_const _ |>.pow_const 2)))
    calc densityMargin (fun _ ↦ volume) (ggmDensity m Ω Z) S x
        ≤ ∫⁻ z : ∀ w : {w : Fin p // w ∉ S}, ℝ,
            ENNReal.ofReal Z⁻¹ *
              ∏ i : {i : Fin p // i ∉ S},
                ENNReal.ofReal (Real.exp (-(c / 2) * (z i - m i.val) ^ 2))
            ∂Measure.pi (fun _ ↦ (volume : Measure ℝ)) := lintegral_mono hpoint
      _ = _ := lintegral_const_mul _ hm_prod
  let e := (Fintype.equivFin {i : Fin p // i ∉ S}).symm
  let Φ : (Fin (Fintype.card {i : Fin p // i ∉ S}) → ℝ) ≃ᵐ (∀ i : {i : Fin p // i ∉ S}, ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : {i : Fin p // i ∉ S} ↦ ℝ) e
  have hmp : MeasurePreserving Φ
      (Measure.pi (fun _ : Fin (Fintype.card {i : Fin p // i ∉ S}) ↦ (volume : Measure ℝ)))
      (Measure.pi (fun _ : {i : Fin p // i ∉ S} ↦ (volume : Measure ℝ))) :=
    measurePreserving_piCongrLeft (fun _ ↦ (volume : Measure ℝ)) e
  have hint_prod :
      (∫⁻ z : ∀ w : {w : Fin p // w ∉ S}, ℝ,
        ∏ i : {i : Fin p // i ∉ S}, ENNReal.ofReal (Real.exp (-(c / 2) * (z i - m i.val) ^ 2))
        ∂Measure.pi (fun _ ↦ (volume : Measure ℝ))) =
        ∏ j : Fin (Fintype.card {i : Fin p // i ∉ S}),
          ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (-(c / 2) * (t - m (e j).val) ^ 2)) ∂volume := by
    rw [← hmp.lintegral_comp_emb Φ.measurableEmbedding]
    have hcomp_prod : ∀ y : Fin (Fintype.card {i : Fin p // i ∉ S}) → ℝ,
        (∏ i : {i : Fin p // i ∉ S}, ENNReal.ofReal (Real.exp (-(c / 2) * (Φ y i - m i.val) ^ 2))) =
          ∏ j : Fin (Fintype.card {i : Fin p // i ∉ S}),
            ENNReal.ofReal (Real.exp (-(c / 2) * (y j - m (e j).val) ^ 2)) := fun y ↦ by
      refine (Fintype.prod_equiv e _ _ fun j ↦ ?_).symm
      rw [show Φ y (e j) = y j from Equiv.piCongrLeft_apply_apply (fun _ ↦ ℝ) e y j]
    simp_rw [hcomp_prod]
    refine lintegral_pi_fin_prod
      (fun j t ↦ ENNReal.ofReal (Real.exp (-(c / 2) * (t - m (e j).val) ^ 2))) fun j ↦ ?_
    exact ENNReal.continuous_ofReal.measurable.comp
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul ((measurable_id.sub_const _).pow_const 2)))
  have h1d_fin : ∀ μ₀ : ℝ,
      (∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (-(c / 2) * (t - μ₀) ^ 2)) ∂volume) < ⊤ := fun μ₀ ↦ by
    have hshift :
        (∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (-(c / 2) * (t - μ₀) ^ 2)) ∂volume) =
          ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (-(c / 2) * t ^ 2)) ∂volume :=
      lintegral_sub_right_eq_self
        (fun t : ℝ ↦ ENNReal.ofReal (Real.exp (-(c / 2) * t ^ 2))) μ₀
    rw [hshift]
    have henorm : ∀ t : ℝ,
        ENNReal.ofReal (Real.exp (-(c / 2) * t ^ 2)) = ‖Real.exp (-(c / 2) * t ^ 2)‖ₑ := fun t ↦
      (Real.eNorm_eq_ofReal (Real.exp_pos _).le).symm
    simp_rw [henorm]
    exact (integrable_exp_neg_mul_sq (half_pos hc)).hasFiniteIntegral
  have hlt_top : ENNReal.ofReal Z⁻¹ *
      (∏ j : Fin (Fintype.card {i : Fin p // i ∉ S}),
        ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (-(c / 2) * (t - m (e j).val) ^ 2)) ∂volume) < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.prod_lt_top fun j _ ↦ h1d_fin _)
  rw [hint_prod] at hmono
  exact (hmono.trans_lt hlt_top).ne

/-- **Gaussian Graphical Model Factorization and Markov Properties** (Wasserman, §18.3 / §18.5):
a multivariate Gaussian density `ggmDensity m Ω Z` with positive definite precision matrix `Ω`
satisfying `Ω u v = 0` whenever `u ≠ v` and `¬ G.Adj u v` Gibbs-factorizes over `G` and satisfies
both `DensityIsGlobalMarkov` and `DensityIsPairwiseMarkov` with respect to Lebesgue product
measure on `ℝ^p`. -/
theorem ggm_gibbsFactorizes_and_globalMarkov {p : ℕ} (G : SimpleGraph (Fin p))
    {m : Fin p → ℝ} {Ω : Matrix (Fin p) (Fin p) ℝ} {Z : ℝ} (hΩ : Ω.PosDef) (hZ : 0 < Z)
    (hG : ∀ u v : Fin p, u ≠ v → ¬ G.Adj u v → Ω u v = 0) :
    MeasurableGibbsFactorizes G (ggmDensity m Ω Z) ∧
      DensityIsGlobalMarkov (fun _ : Fin p ↦ (volume : Measure ℝ)) G (ggmDensity m Ω Z) ∧
      DensityIsPairwiseMarkov (fun _ : Fin p ↦ (volume : Measure ℝ)) G (ggmDensity m Ω Z) := by
  let pairEnergy : Finset (Fin p) → (Fin p → ℝ) → ℝ := fun C x ↦
    ∑ u ∈ C, ∑ v ∈ C,
      if ({u, v} : Finset (Fin p)) = C then -(1 / 2 : ℝ) * Ω u v * (x u - m u) * (x v - m v)
      else 0
  let ψ : Finset (Fin p) → (Fin p → ℝ) → ℝ≥0 := fun C x ↦
    Real.toNNReal ((if C = ∅ then Z⁻¹ else 1) * Real.exp (pairEnergy C x))
  have hgibbs : MeasurableGibbsFactorizes G (ggmDensity m Ω Z) := by
    refine ⟨ψ, ?_, ?_, ?_, ?_, ?_⟩
    · intro C
      refine continuous_real_toNNReal.measurable.comp
        (measurable_const.mul (Real.measurable_exp.comp ?_))
      dsimp only [pairEnergy]
      refine Finset.measurable_sum _ fun u _ ↦ Finset.measurable_sum _ fun v _ ↦ ?_
      by_cases hC : ({u, v} : Finset (Fin p)) = C
      · simp only [hC, ↓reduceIte]
        exact (measurable_const.mul ((measurable_pi_apply u).sub_const _)).mul
          ((measurable_pi_apply v).sub_const _)
      · simp only [hC, ↓reduceIte]
        exact measurable_const
    · intro C x y hxy
      dsimp only [ψ, pairEnergy]
      congr 3
      refine Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v hv ↦ ?_
      rw [hxy u (Finset.mem_coe.2 hu), hxy v (Finset.mem_coe.2 hv)]
    · intro C hC x
      have hne : C ≠ ∅ := by
        rintro rfl
        exact hC fun u hu ↦ absurd hu (Finset.notMem_empty u)
      have henergy0 : pairEnergy C x = 0 := by
        dsimp only [pairEnergy]
        refine Finset.sum_eq_zero fun u hu ↦ Finset.sum_eq_zero fun v hv ↦ ?_
        split_ifs with hpair
        · have huv : u ≠ v := by
            rintro rfl
            apply hC
            intro a ha b hb hab
            have h1 : a = u := by simpa [← hpair] using ha
            have h2 : b = u := by simpa [← hpair] using hb
            exact absurd (h1.trans h2.symm) hab
          have hnot_adj : ¬ G.Adj u v := by
            intro hadj
            apply hC
            intro a ha b hb hab
            have ha' : a = u ∨ a = v := by simpa [← hpair] using ha
            have hb' : b = u ∨ b = v := by simpa [← hpair] using hb
            rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
            · exact absurd rfl hab
            · exact hadj
            · exact hadj.symm
            · exact absurd rfl hab
          rw [hG u v huv hnot_adj]
          ring
        · rfl
      apply NNReal.coe_injective
      dsimp only [ψ]
      rw [ite_eq_right_iff.2 fun h ↦ absurd h hne, henergy0, Real.exp_zero, mul_one,
        Real.coe_toNNReal _ zero_le_one, NNReal.coe_one]
    · intro C x
      refine Real.toNNReal_pos.2 (mul_pos ?_ (Real.exp_pos _))
      split_ifs
      · exact inv_pos.2 hZ
      · exact zero_lt_one
    · intro x
      apply NNReal.coe_injective
      rw [NNReal.coe_prod]
      have hcoe : ∀ C : Finset (Fin p),
          (ψ C x : ℝ) = (if C = ∅ then Z⁻¹ else 1) * Real.exp (pairEnergy C x) := fun C ↦ by
        dsimp only [ψ]
        refine Real.coe_toNNReal _ (mul_nonneg ?_ (Real.exp_pos _).le)
        split_ifs
        · exact inv_nonneg.2 hZ.le
        · exact zero_le_one
      simp_rw [hcoe, Finset.prod_mul_distrib, ← Real.exp_sum]
      have hprod_Z : (∏ C : Finset (Fin p), if C = ∅ then Z⁻¹ else 1) = Z⁻¹ := by
        simp
      have hsum_energy : (∑ C : Finset (Fin p), pairEnergy C x) =
          -(1 / 2 : ℝ) * ((x - m) ⬝ᵥ (Ω *ᵥ (x - m))) := by
        have hpair_univ : ∀ C : Finset (Fin p), pairEnergy C x =
            ∑ u : Fin p, ∑ v : Fin p,
              if ({u, v} : Finset (Fin p)) = C then
                -(1 / 2 : ℝ) * Ω u v * (x u - m u) * (x v - m v)
              else 0 := fun C ↦ by
          dsimp only [pairEnergy]
          have hinner : ∀ u : Fin p,
              (∑ v ∈ C, if ({u, v} : Finset (Fin p)) = C then
                  -(1 / 2 : ℝ) * Ω u v * (x u - m u) * (x v - m v) else 0) =
                ∑ v : Fin p, if ({u, v} : Finset (Fin p)) = C then
                  -(1 / 2 : ℝ) * Ω u v * (x u - m u) * (x v - m v) else 0 := fun u ↦ by
            refine Finset.sum_subset (Finset.subset_univ C) fun v _ hvC ↦ ?_
            exact ite_eq_right_iff.2 fun h ↦ absurd (by rw [← h]; simp) hvC
          simp_rw [hinner]
          refine Finset.sum_subset (Finset.subset_univ C) fun u _ huC ↦ ?_
          refine Finset.sum_eq_zero fun v _ ↦ ?_
          exact ite_eq_right_iff.2 fun h ↦ absurd (by rw [← h]; simp) huC
        simp_rw [hpair_univ]
        rw [Finset.sum_comm]
        have hswap2 : ∀ u : Fin p,
            (∑ C : Finset (Fin p), ∑ v : Fin p,
              if ({u, v} : Finset (Fin p)) = C then
                -(1 / 2 : ℝ) * Ω u v * (x u - m u) * (x v - m v) else 0) =
              ∑ v : Fin p, -(1 / 2 : ℝ) * Ω u v * (x u - m u) * (x v - m v) := fun u ↦ by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          simp [Finset.mem_univ]
        simp_rw [hswap2]
        dsimp only [dotProduct, Matrix.mulVec]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ ↦ by
          simp only [Pi.sub_apply]
          ring
      rw [hprod_Z, hsum_energy]
      dsimp only [ggmDensity]
      exact Real.coe_toNNReal _ (mul_nonneg (inv_nonneg.2 hZ.le) (Real.exp_pos _).le)
  refine ⟨hgibbs,
    (density_gibbsFactorizes_iff_globalMarkov_of_pos (fun _ ↦ volume) hgibbs.measurable
      hgibbs.pos (ggm_densityMargin_ne_top hΩ hZ)).1 hgibbs,
    (density_hammersley_clifford (fun _ ↦ volume) hgibbs.measurable hgibbs.pos
      (ggm_densityMargin_ne_top hΩ hZ)).1 hgibbs⟩

end BridgesAndGGM

end ContinuousDensityGraphicalModels

end AllOfStatistics.Ch18
