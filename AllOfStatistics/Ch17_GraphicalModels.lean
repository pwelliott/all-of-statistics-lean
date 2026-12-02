/-
Copyright (c) 2026 All of Statistics Formalization Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: All of Statistics Formalization Contributors
-/
module

public import TauCeti.Probability.GraphicalModel.CondIndep
import Mathlib.Algebra.BigOperators.Fin

/-!
# Chapter 17: Graphical Models

Formalization of finite directed acyclic graphs (DAGs), recursive DAG factorization, and
conditional independence for Markov chains on `TauCeti.GraphicalModel.CondIndep` from
Chapter 17 of Larry Wasserman's *All of Statistics*.

## Main definitions

* `AllOfStatistics.Ch17.DAG`: finite directed acyclic graph with acyclicity witnessed by a
  strict topological rank function `rank : V → ℕ`.
* `AllOfStatistics.Ch17.DAG.parents`: the finset of parents of a vertex `v`.
* `AllOfStatistics.Ch17.FactorsOverDAG`: recursive factorization of a finite probability table
  into normalized conditional factors `∏ v, f v x_{pa(v)} (x v)`.
* `AllOfStatistics.Ch17.chainDAG3`: the 3-node Markov chain DAG `0 → 1 → 2` on `Fin 3`.

## Main results

* `AllOfStatistics.Ch17.markov_chain_condIndep`: **3-Node Markov Chain Conditional
  Independence** — if `p x = p0 (x a) * k1 (x a) (x b) * k2 (x b) (x c)` for distinct
  `a, b, c : V`, then `a ⊥ c | b` (`CondIndep p {a} {c} {b}`).
* `AllOfStatistics.Ch17.condIndep_of_factorsOver_chainDAG3`: any law factoring over
  `chainDAG3` satisfies `CondIndep p {0} {2} {1}`.
-/

@[expose] public section

open Finset TauCeti.GraphicalModel
open scoped NNReal

namespace AllOfStatistics.Ch17

/-- A finite **directed acyclic graph (DAG)** on vertex type `V`, with decidable directed
edges and acyclicity witnessed by a strict topological ordering `rank : V → ℕ`. -/
structure DAG (V : Type*) [Fintype V] [DecidableEq V] where
  /-- Directed edge relation `u → v`. -/
  edge : V → V → Prop
  /-- Decidability of directed edges. -/
  decEdge : DecidableRel edge := by infer_instance
  /-- Acyclicity witnessed by a strict topological rank function. -/
  acyclic : ∃ rank : V → ℕ, ∀ u v, edge u v → rank u < rank v

attribute [instance] DAG.decEdge

namespace DAG

variable {V : Type*} [Fintype V] [DecidableEq V] (G : DAG V)

/-- The **parent set** `pa(v) = {u ∈ V | u → v}` of a vertex `v` in a DAG `G`. -/
def parents (v : V) : Finset V :=
  univ.filter (fun u ↦ G.edge u v)

@[simp]
theorem mem_parents {u v : V} : u ∈ G.parents v ↔ G.edge u v := by
  simp [parents]

/-- A DAG has no self-loops. -/
theorem irrefl (v : V) : ¬ G.edge v v := by
  obtain ⟨rank, hrank⟩ := G.acyclic
  intro h
  exact (hrank v v h).false

/-- A DAG has no 2-cycles: if `u → v`, then `¬ (v → u)`. -/
theorem asymm {u v : V} (h : G.edge u v) : ¬ G.edge v u := by
  obtain ⟨rank, hrank⟩ := G.acyclic
  intro h'
  exact Nat.lt_asymm (hrank u v h) (hrank v u h')

end DAG

/-- Recursive **DAG factorization** (Wasserman, Definition 17.2):
a law `p : (∀ v, X v) → ℝ≥0` factors over `G` if there exist normalized conditional probability
tables `f v pa y` (with `∑ y, f v pa y = 1`) such that
`p x = ∏ v, f v (x|_{pa(v)}) (x v)`. -/
def FactorsOverDAG {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
    [∀ v, Fintype (X v)] (G : DAG V) (p : (∀ v, X v) → ℝ≥0) : Prop :=
  ∃ f : ∀ v : V, ((u : G.parents v) → X u) → X v → ℝ≥0,
    (∀ v pa, ∑ y : X v, f v pa y = 1) ∧
    (∀ x, p x = ∏ v : V, f v (fun u ↦ x u.val) (x v))

section MarkovChain

section Equiv

variable {V : Type*} [DecidableEq V] {X : V → Type*}

private def splitABC_equiv {a b c : V} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (x : ∀ v, X v) :
    (X a × X b × X c) × {y : ∀ v, X v // y a = x a ∧ y b = x b ∧ y c = x c} ≃
      (∀ v, X v) where
  toFun z v :=
    if ha : a = v then ha ▸ z.1.1
    else if hb : b = v then hb ▸ z.1.2.1
    else if hc : c = v then hc ▸ z.1.2.2
    else z.2.val v
  invFun y :=
    ((y a, y b, y c),
      ⟨fun v ↦ if ha : a = v then ha ▸ x a
        else if hb : b = v then hb ▸ x b
        else if hc : c = v then hc ▸ x c
        else y v,
        by simp [hab, hbc, hac]⟩)
  left_inv z := by
    rcases z with ⟨⟨xa, xb, xc⟩, ⟨y, hya, hyb, hyc⟩⟩
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) (Subtype.ext (funext fun v ↦ ?_))
    · simp
    · simp [hab]
    · simp [hac, hbc]
    · dsimp only
      split_ifs with ha hb hc
      · subst ha; exact hya.symm
      · subst hb; exact hyb.symm
      · subst hc; exact hyc.symm
      · rfl
  right_inv y := funext fun v ↦ by
    dsimp only
    split_ifs with ha hb hc
    · subst ha; rfl
    · subst hb; rfl
    · subst hc; rfl
    · rfl

@[simp]
private theorem splitABC_equiv_apply_a {a b c : V} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (x : ∀ v, X v) (xa : X a) (xb : X b) (xc : X c)
    (y : {y : ∀ v, X v // y a = x a ∧ y b = x b ∧ y c = x c}) :
    splitABC_equiv hab hbc hac x ((xa, xb, xc), y) a = xa := by
  simp [splitABC_equiv]

@[simp]
private theorem splitABC_equiv_apply_b {a b c : V} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (x : ∀ v, X v) (xa : X a) (xb : X b) (xc : X c)
    (y : {y : ∀ v, X v // y a = x a ∧ y b = x b ∧ y c = x c}) :
    splitABC_equiv hab hbc hac x ((xa, xb, xc), y) b = xb := by
  simp [splitABC_equiv, hab]

@[simp]
private theorem splitABC_equiv_apply_c {a b c : V} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (x : ∀ v, X v) (xa : X a) (xb : X b) (xc : X c)
    (y : {y : ∀ v, X v // y a = x a ∧ y b = x b ∧ y c = x c}) :
    splitABC_equiv hab hbc hac x ((xa, xb, xc), y) c = xc := by
  simp [splitABC_equiv, hac, hbc]

end Equiv

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)]

private theorem margin_eq_card_mul_of_subset {p : (∀ v, X v) → ℝ≥0} {a b c : V}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    {p0 : X a → ℝ≥0} {k1 : X a → X b → ℝ≥0} {k2 : X b → X c → ℝ≥0}
    (hp : ∀ x, p x = p0 (x a) * k1 (x a) (x b) * k2 (x b) (x c))
    {S : Finset V} (hS : S ⊆ {a, b, c}) (x : ∀ v, X v) :
    margin p S x =
      (Fintype.card {y : ∀ v, X v // y a = x a ∧ y b = x b ∧ y c = x c} : ℝ≥0) *
        ∑ xa : X a, ∑ xb : X b, ∑ xc : X c,
          (if (a ∈ S → xa = x a) ∧ (b ∈ S → xb = x b) ∧ (c ∈ S → xc = x c) then
            p0 xa * k1 xa xb * k2 xb xc else 0) := by
  rw [margin_def, Finset.sum_filter]
  let e := splitABC_equiv (X := X) hab hbc hac x
  have heq : (∑ y : ∀ v, X v, if ∀ v ∈ S, y v = x v then p y else 0) =
      ∑ z : (X a × X b × X c) × {y : ∀ v, X v // y a = x a ∧ y b = x b ∧ y c = x c},
        if ∀ v ∈ S, e z v = x v then p (e z) else 0 :=
    (Fintype.sum_equiv e _ _ (fun _ ↦ rfl)).symm
  rw [heq, Fintype.sum_prod_type, Finset.sum_comm]
  have hinner (y : {y : ∀ v, X v // y a = x a ∧ y b = x b ∧ y c = x c}) :
      (∑ t : X a × X b × X c, if ∀ v ∈ S, e (t, y) v = x v then p (e (t, y)) else 0) =
        ∑ xa : X a, ∑ xb : X b, ∑ xc : X c,
          if (a ∈ S → xa = x a) ∧ (b ∈ S → xb = x b) ∧ (c ∈ S → xc = x c) then
            p0 xa * k1 xa xb * k2 xb xc else 0 := by
    simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun xa _ ↦ Finset.sum_congr rfl fun xb _ ↦
      Finset.sum_congr rfl fun xc _ ↦ ?_
    have hp_eq : p (e ((xa, xb, xc), y)) = p0 xa * k1 xa xb * k2 xb xc := by
      rw [hp]
      simp [e]
    have hcond : (∀ v ∈ S, e ((xa, xb, xc), y) v = x v) ↔
        ((a ∈ S → xa = x a) ∧ (b ∈ S → xb = x b) ∧ (c ∈ S → xc = x c)) := by
      constructor
      · intro h
        refine ⟨fun ha ↦ ?_, fun hb ↦ ?_, fun hc ↦ ?_⟩
        · simpa [e] using h a ha
        · simpa [e] using h b hb
        · simpa [e] using h c hc
      · rintro ⟨ha, hb, hc⟩ v hv
        have hv' : v = a ∨ v = b ∨ v = c := by simpa [mem_insert, mem_singleton] using hS hv
        rcases hv' with rfl | rfl | rfl
        · simpa [e] using ha hv
        · simpa [e] using hb hv
        · simpa [e] using hc hv
    rw [if_congr hcond hp_eq rfl]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **3-Node Markov Chain Conditional Independence** (Wasserman, Section 17.2):
for distinct vertices `a, b, c : V`, any finite law `p` factoring as
`p x = p0 (x a) * k1 (x a) (x b) * k2 (x b) (x c)` satisfies `a ⊥ c | b`
(`TauCeti.GraphicalModel.CondIndep p {a} {c} {b}`). -/
theorem markov_chain_condIndep {p : (∀ v, X v) → ℝ≥0} {a b c : V}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    {p0 : X a → ℝ≥0} {k1 : X a → X b → ℝ≥0} {k2 : X b → X c → ℝ≥0}
    (hp : ∀ x, p x = p0 (x a) * k1 (x a) (x b) * k2 (x b) (x c)) :
    CondIndep p {a} {c} {b} := condIndep_iff.2 fun x ↦ by
  set N : ℝ≥0 := (Fintype.card {y : ∀ v, X v // y a = x a ∧ y b = x b ∧ y c = x c} : ℝ≥0)
  have hb : margin p {b} x = N * ((∑ xa : X a, p0 xa * k1 xa (x b)) * ∑ xc : X c, k2 (x b) xc) := by
    rw [margin_eq_card_mul_of_subset hab hbc hac hp (by intro v hv; simp at hv; simp [hv])]
    congr 1
    have h1 : ∀ xa : X a, ∑ xb : X b, ∑ xc : X c,
        (if (a ∈ ({b} : Finset V) → xa = x a) ∧ (b ∈ ({b} : Finset V) → xb = x b) ∧
            (c ∈ ({b} : Finset V) → xc = x c) then p0 xa * k1 xa xb * k2 xb xc else 0) =
        ∑ xc : X c, p0 xa * k1 xa (x b) * k2 (x b) xc := by
      intro xa
      simp [hab, hbc.symm]
    simp_rw [h1, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
  have hab_m : margin p ({a} ∪ {b}) x =
      N * (p0 (x a) * k1 (x a) (x b) * ∑ xc : X c, k2 (x b) xc) := by
    rw [margin_eq_card_mul_of_subset hab hbc hac hp (by
      intro v hv
      simp only [mem_union, mem_singleton] at hv
      rcases hv with rfl | rfl <;> simp)]
    congr 1
    simp [hac.symm, hbc.symm, ite_and, Finset.mul_sum]
  have hcb_m : margin p ({c} ∪ {b}) x =
      N * ((∑ xa : X a, p0 xa * k1 xa (x b)) * k2 (x b) (x c)) := by
    rw [margin_eq_card_mul_of_subset hab hbc hac hp (by
      intro v hv
      simp only [mem_union, mem_singleton] at hv
      rcases hv with rfl | rfl <;> simp)]
    congr 1
    simp [hac, hab, ite_and, Finset.sum_mul]
  have habc_m : margin p ({a} ∪ {c} ∪ {b}) x =
      N * (p0 (x a) * k1 (x a) (x b) * k2 (x b) (x c)) := by
    rw [margin_eq_card_mul_of_subset hab hbc hac hp (by
      intro v hv
      simp only [mem_union, mem_singleton] at hv
      rcases hv with (rfl | rfl) | rfl <;> simp)]
    congr 1
    simp [ite_and]
  rw [hb, hab_m, hcb_m, habc_m]
  ring

end MarkovChain

/-- The 3-node Markov chain DAG `0 → 1 → 2` on `Fin 3`. -/
def chainDAG3 : DAG (Fin 3) where
  edge u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2)
  acyclic := ⟨Fin.val, fun _ _ h ↦ by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide⟩

/-- Every law factoring over `chainDAG3` satisfies conditional independence `0 ⊥ 2 | 1`. -/
theorem condIndep_of_factorsOver_chainDAG3 {X : Fin 3 → Type*} [∀ v, Fintype (X v)]
    [∀ v, DecidableEq (X v)] {p : (∀ v, X v) → ℝ≥0}
    (hfac : FactorsOverDAG chainDAG3 p) :
    CondIndep p {0} {2} {1} := by
  obtain ⟨f, _, hp⟩ := hfac
  let p0 : X 0 → ℝ≥0 := fun xa ↦
    f 0 (fun u ↦ False.elim (by have hu := u.property; simp [chainDAG3, DAG.parents] at hu)) xa
  let k1 : X 0 → X 1 → ℝ≥0 := fun xa xb ↦
    f 1 (fun u ↦
      (show 0 = u.val from
        (by simpa [chainDAG3, DAG.parents] using u.property : u.val = 0).symm) ▸ xa) xb
  let k2 : X 1 → X 2 → ℝ≥0 := fun xb xc ↦
    f 2 (fun u ↦
      (show 1 = u.val from
        (by simpa [chainDAG3, DAG.parents] using u.property : u.val = 1).symm) ▸ xb) xc
  refine markov_chain_condIndep (by decide) (by decide) (by decide) (p0 := p0) (k1 := k1)
    (k2 := k2) fun x ↦ ?_
  rw [hp x, Fin.prod_univ_three]
  have h0 : (fun u : chainDAG3.parents 0 ↦ x u.val) =
      fun u ↦ False.elim (by have hu := u.property; simp [chainDAG3, DAG.parents] at hu) := by
    ext u
    have hu := u.property
    simp [chainDAG3, DAG.parents] at hu
  have h1 : (fun u : chainDAG3.parents 1 ↦ x u.val) =
      fun u ↦
        (show 0 = u.val from
          (by simpa [chainDAG3, DAG.parents] using u.property : u.val = 0).symm) ▸ x 0 := by
    ext ⟨u, hu⟩
    have hu' : u = 0 := by simpa [chainDAG3, DAG.parents] using hu
    subst hu'
    rfl
  have h2 : (fun u : chainDAG3.parents 2 ↦ x u.val) =
      fun u ↦
        (show 1 = u.val from
          (by simpa [chainDAG3, DAG.parents] using u.property : u.val = 1).symm) ▸ x 1 := by
    ext ⟨u, hu⟩
    have hu' : u = 1 := by simpa [chainDAG3, DAG.parents] using hu
    subst hu'
    rfl
  simp only [p0, k1, k2]
  rw [h0, h1, h2]

end AllOfStatistics.Ch17
