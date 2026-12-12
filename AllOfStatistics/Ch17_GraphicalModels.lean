/-
Copyright (c) 2026 All of Statistics Formalization Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: All of Statistics Formalization Contributors
-/
module

public import AllOfStatistics.Ch18_UndirectedGraphs
public import TauCeti.Probability.GraphicalModel.CondIndep
public import TauCeti.Probability.GraphicalModel.ChainRule
public import TauCeti.Probability.GraphicalModel.Intersection
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Chapter 17: Graphical Models

Formalization of finite directed acyclic graphs (DAGs), conditional independence, recursive DAG
factorization, the local Markov property, d-separation soundness and completeness + faithfulness,
and Verma–Pearl Markov equivalence from Chapter 17 of Larry Wasserman's *All of Statistics* — both
for finite discrete probability tables (`TauCeti.GraphicalModel.CondIndep`) and for general
`σ`-finite product-measure spaces, continuous densities (`Ch18.DensityCondIndep`),
`ProbabilityTheory.CondIndepFun` (`ProbCondIndep`), and continuous `ℝ^p` linear Gaussian DAGs.

## Main definitions

* `AllOfStatistics.Ch17.DAG`: finite directed acyclic graph with acyclicity witnessed by a
  strict topological rank function `rank : V → ℕ`.
* `AllOfStatistics.Ch17.DAG.parents`: the finset of parents of a vertex `v`.
* `AllOfStatistics.Ch17.FactorsOverDAG`: recursive factorization of a finite probability table
  into normalized conditional factors `∏ v, f v x_{pa(v)} (x v)`.
* `AllOfStatistics.Ch17.ProbCondIndep`: measure-theoretic conditional independence
  (`ProbabilityTheory.CondIndepFun`) of coordinate projections `A ⊥ B | S`.
* `AllOfStatistics.Ch17.MeasurableFactorsOverDAG` & `AllOfStatistics.Ch17.DensityIsLocalMarkovDAG`:
  general `σ`-finite product-measure DAG factorization and local Markov property.
* `AllOfStatistics.Ch17.gaussianDAGDensity`: continuous `ℝ^p` linear Gaussian DAG density.
* `AllOfStatistics.Ch17.MeasurableMarkovEquivalent`: Verma–Pearl Markov equivalence over general
  strictly positive product-measure densities.

## Main results

* `AllOfStatistics.Ch17.condIndep_graphoid_axioms`,
  `AllOfStatistics.Ch17.probCondIndep_semigraphoid`,
  `AllOfStatistics.Ch17.densityCondIndep_disjoint_graphoid`: semi-graphoid and graphoid axioms
  for finite tables, arbitrary finite product probability laws, and general positive densities.
* `AllOfStatistics.Ch17.factorsOverDAG_iff_localMarkov`,
  `AllOfStatistics.Ch17.measurableFactorsOverDAG_iff_densityLocalMarkov`: local Markov ↔ DAG
  factorization equivalence for discrete tables and general `σ`-finite product densities.
* `AllOfStatistics.Ch17.d_separation_sound`, `AllOfStatistics.Ch17.density_d_separation_sound`,
  `AllOfStatistics.Ch17.probCondIndep_of_isDSeparated`,
  `AllOfStatistics.Ch17.gaussianDAG_probCondIndep_of_isDSeparated`: d-separation soundness for
  finite laws, general product densities, `CondIndepFun`, and continuous `ℝ^p` Gaussian DAGs.
* `AllOfStatistics.Ch17.markovEquivalent_iff_sameSkeletonAndColliders`,
  `AllOfStatistics.Ch17.measurableMarkovEquivalent_iff_sameSkeletonAndColliders`: Verma–Pearl
  Markov equivalence characterization on finite tables and general product-measure densities.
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

/-- Recursive **DAG factorization** (Wasserman, Definition 17.3):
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

section GraphoidAxioms

/-! ### Graphoid and Semi-Graphoid Axioms (Wasserman, Definition 17.1 & Theorem 17.2) -/

/-- A **semi-graphoid** is a ternary independence relation satisfying Dawid's four axioms:
symmetry, decomposition, weak union, and contraction (Wasserman, Definition 17.1). -/
structure IsSemiGraphoid {V : Type*} [DecidableEq V]
    (indep : Finset V → Finset V → Finset V → Prop) : Prop where
  /-- Symmetry: `X ⊥ Y | Z → Y ⊥ X | Z`. -/
  symm : ∀ {X Y Z}, indep X Y Z → indep Y X Z
  /-- Decomposition: `X ⊥ (Y ∪ W) | Z → X ⊥ Y | Z`. -/
  decomp : ∀ {X Y W Z}, indep X (Y ∪ W) Z → indep X Y Z
  /-- Weak union: `X ⊥ (Y ∪ W) | Z → X ⊥ W | (Z ∪ Y)`. -/
  weakUnion : ∀ {X Y W Z}, indep X (Y ∪ W) Z → indep X W (Z ∪ Y)
  /-- Contraction: `X ⊥ Y | Z` and `X ⊥ W | (Z ∪ Y)` imply `X ⊥ (Y ∪ W) | Z`. -/
  contraction : ∀ {X Y W Z}, indep X Y Z → indep X W (Z ∪ Y) → indep X (Y ∪ W) Z

/-- A **graphoid** extends a semi-graphoid with the intersection axiom on disjoint variable sets
`Y` and `W` (Wasserman, Definition 17.1). Note that `Disjoint Y W` is required here because
`Finset V` sets are not implicitly assumed disjoint, and intersection fails on overlapping sets
even for positive distributions (see
`TauCeti.GraphicalModel.exists_pos_condIndep_and_not_condIndep`). -/
structure IsGraphoid {V : Type*} [DecidableEq V]
    (indep : Finset V → Finset V → Finset V → Prop) :
    Prop extends IsSemiGraphoid indep where
  /-- Intersection: `Disjoint Y W → X ⊥ Y | (Z ∪ W) → X ⊥ W | (Z ∪ Y) → X ⊥ (Y ∪ W) | Z`. -/
  intersection : ∀ {X Y W Z}, Disjoint Y W →
    indep X Y (Z ∪ W) → indep X W (Z ∪ Y) → indep X (Y ∪ W) Z

section

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)]

/-- **Symmetry** for conditional independence (Wasserman, Theorem 17.2). -/
theorem condIndep_symmetry {p : (∀ v, X v) → ℝ≥0} {A B S : Finset V}
    (h : CondIndep p A B S) : CondIndep p B A S :=
  h.symm

/-- **Decomposition** for conditional independence (Wasserman, Theorem 17.2). -/
theorem condIndep_decomposition {p : (∀ v, X v) → ℝ≥0} {A B D S : Finset V}
    (h : CondIndep p A (B ∪ D) S) : CondIndep p A B S :=
  (condIndep_union_iff.1 h).1

/-- **Weak Union** for conditional independence (Wasserman, Theorem 17.2). -/
theorem condIndep_weakUnion {p : (∀ v, X v) → ℝ≥0} {A B D S : Finset V}
    (h : CondIndep p A (B ∪ D) S) : CondIndep p A D (S ∪ B) :=
  (condIndep_union_iff.1 h).2

/-- **Contraction** for conditional independence (Wasserman, Theorem 17.2). -/
theorem condIndep_contraction {p : (∀ v, X v) → ℝ≥0} {A B D S : Finset V}
    (h1 : CondIndep p A B S) (h2 : CondIndep p A D (S ∪ B)) :
    CondIndep p A (B ∪ D) S :=
  condIndep_union_iff.2 ⟨h1, h2⟩

/-- Every finite law `p` satisfies the **semi-graphoid axioms**
(symmetry, decomposition, weak union, contraction) for `TauCeti.GraphicalModel.CondIndep`. -/
theorem condIndep_semigraphoid (p : (∀ v, X v) → ℝ≥0) :
    IsSemiGraphoid (CondIndep p) where
  symm h := condIndep_symmetry h
  decomp h := condIndep_decomposition h
  weakUnion h := condIndep_weakUnion h
  contraction h1 h2 := condIndep_contraction h1 h2

/-- **Intersection** (5th graphoid axiom) for strictly positive finite laws
(Wasserman, Theorem 17.2): if `∀ x, 0 < p x`, `Disjoint Y W`, `A ⊥ Y | (Z ∪ W)`, and
`A ⊥ W | (Z ∪ Y)`, then `A ⊥ (Y ∪ W) | Z`. -/
theorem condIndep_intersection_pos {p : (∀ v, X v) → ℝ≥0} (hp : ∀ x, 0 < p x)
    {A Y W Z : Finset V} (hYW : Disjoint Y W)
    (hAY : CondIndep p A Y (Z ∪ W)) (hAW : CondIndep p A W (Z ∪ Y)) :
    CondIndep p A (Y ∪ W) Z :=
  condIndep_union_of_pos hp hYW hAY hAW

/-- **Graphoid Axioms** (Wasserman, Theorem 17.2): every strictly positive finite law satisfies
all five graphoid axioms (symmetry, decomposition, weak union, contraction, and intersection on
disjoint sets `Y` and `W`). -/
theorem condIndep_graphoid_axioms {p : (∀ v, X v) → ℝ≥0} (hp : ∀ x, 0 < p x) :
    IsGraphoid (CondIndep p) where
  toIsSemiGraphoid := condIndep_semigraphoid p
  intersection hYW hAY hAW := condIndep_intersection_pos hp hYW hAY hAW

end

end GraphoidAxioms

/-! ### DAG Ancestry, Local Markov Property, and Theorem 17.6 -/

namespace DAG

variable {V : Type*} [Fintype V] [DecidableEq V] (G : DAG V)

/-- Directed reachability `u →* v` (zero or more directed edges) in `G`. -/
def IsReachable (u v : V) : Prop :=
  Relation.ReflTransGen G.edge u v

/-- A vertex `w` reachable from `u` in `G` has topological rank at least `rank u`. -/
theorem rank_le_of_isReachable {rank : V → ℕ}
    (hrank : ∀ a b, G.edge a b → rank a < rank b) {u v : V}
    (h : G.IsReachable u v) : rank u ≤ rank v := by
  induction h with
  | refl => exact le_rfl
  | tail _ hbc ih => exact ih.trans (hrank _ _ hbc).le

/-- A vertex reachable from `u` via at least one directed edge has strictly larger rank. -/
theorem rank_lt_of_transGen {rank : V → ℕ}
    (hrank : ∀ a b, G.edge a b → rank a < rank b) {u v : V}
    (h : Relation.TransGen G.edge u v) : rank u < rank v := by
  induction h with
  | single hab => exact hrank _ _ hab
  | tail _ hbc ih => exact ih.trans (hrank _ _ hbc)

/-- A DAG has no nonempty directed cycles. -/
theorem transGen_irrefl (v : V) : ¬ Relation.TransGen G.edge v v := by
  obtain ⟨rank, hrank⟩ := G.acyclic
  intro h
  exact (G.rank_lt_of_transGen hrank h).false

/-- Strict **descendants** `{w | v →+ w}` of a vertex `v` in `G` (excluding `v` itself). -/
noncomputable def descendants (v : V) : Finset V :=
  letI : DecidablePred (fun w ↦ Relation.TransGen G.edge v w) := Classical.decPred _
  univ.filter (fun w ↦ Relation.TransGen G.edge v w)

@[simp]
theorem mem_descendants {v w : V} : w ∈ G.descendants v ↔ Relation.TransGen G.edge v w := by
  simp [descendants]

/-- **Non-descendants** of `v` in `G`: all vertices other than `v` and its strict descendants,
equivalently `{w | ¬ IsReachable G v w}`. -/
noncomputable def nonDescendants (v : V) : Finset V :=
  letI : DecidablePred (fun w ↦ ¬ G.IsReachable v w) := Classical.decPred _
  univ.filter (fun w ↦ ¬ G.IsReachable v w)

@[simp]
theorem mem_nonDescendants {v w : V} : w ∈ G.nonDescendants v ↔ ¬ G.IsReachable v w := by
  simp [nonDescendants]

theorem mem_nonDescendants_iff_ne_and_not_mem_descendants {v w : V} :
    w ∈ G.nonDescendants v ↔ w ≠ v ∧ w ∉ G.descendants v := by
  simp only [mem_nonDescendants, IsReachable, mem_descendants,
    Relation.reflTransGen_iff_eq_or_transGen, not_or]

theorem self_notMem_descendants (v : V) : v ∉ G.descendants v := by
  rw [mem_descendants]
  exact G.transGen_irrefl v

theorem self_notMem_nonDescendants (v : V) : v ∉ G.nonDescendants v := by
  rw [mem_nonDescendants]
  exact fun h ↦ h Relation.ReflTransGen.refl

theorem parents_subset_nonDescendants (v : V) : G.parents v ⊆ G.nonDescendants v := by
  intro u hu
  rw [mem_nonDescendants]
  obtain ⟨rank, hrank⟩ := G.acyclic
  intro hreach
  have h1 : rank u < rank v := hrank u v (G.mem_parents.1 hu)
  have h2 : rank v ≤ rank u := G.rank_le_of_isReachable hrank hreach
  exact Nat.not_lt_of_ge h2 h1

/-- A set `A : Finset V` is **ancestral** (downward-closed) in `G` if `pa(v) ⊆ A` for every
`v ∈ A`. -/
def IsAncestral (A : Finset V) : Prop :=
  ∀ v ∈ A, G.parents v ⊆ A

/-- The **ancestral closure** `An(S)` of `S : Finset V`: all vertices in `V` that have a
directed path (of length `≥ 0`) to some vertex in `S`. -/
noncomputable def ancestralClosure (S : Finset V) : Finset V :=
  letI : DecidablePred (fun u ↦ ∃ w ∈ S, G.IsReachable u w) := Classical.decPred _
  univ.filter (fun u ↦ ∃ w ∈ S, G.IsReachable u w)

@[simp]
theorem mem_ancestralClosure {S : Finset V} {u : V} :
    u ∈ G.ancestralClosure S ↔ ∃ w ∈ S, G.IsReachable u w := by
  simp [ancestralClosure]

theorem subset_ancestralClosure (S : Finset V) : S ⊆ G.ancestralClosure S := by
  intro u hu
  exact G.mem_ancestralClosure.2 ⟨u, hu, Relation.ReflTransGen.refl⟩

theorem isAncestral_ancestralClosure (S : Finset V) :
    G.IsAncestral (G.ancestralClosure S) := by
  intro v hv u hu
  obtain ⟨w, hwS, hvw⟩ := G.mem_ancestralClosure.1 hv
  exact G.mem_ancestralClosure.2 ⟨w, hwS, Relation.ReflTransGen.head (G.mem_parents.1 hu) hvw⟩

theorem isAncestral_empty : G.IsAncestral ∅ := fun _ hv ↦ by simp at hv

theorem isAncestral_univ : G.IsAncestral univ := fun _ _ _ _ ↦ mem_univ _

theorem isAncestral_nonDescendants (v : V) : G.IsAncestral (G.nonDescendants v) := by
  intro w hw u hu
  rw [mem_nonDescendants] at hw ⊢
  intro hreach
  exact hw (Relation.ReflTransGen.tail hreach (G.mem_parents.1 hu))

theorem isAncestral_insert_nonDescendants (v : V) :
    G.IsAncestral (insert v (G.nonDescendants v)) := by
  intro w hw u hu
  rcases mem_insert.1 hw with hwv | hw'
  · rw [hwv] at hu
    exact mem_insert_of_mem (G.parents_subset_nonDescendants v hu)
  · exact mem_insert_of_mem (G.isAncestral_nonDescendants v w hw' hu)

end DAG

section LocalMarkov

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)]

/-- The **Local Markov Property** for a DAG `G` (Wasserman, Definition 17.5 / Theorem 17.6):
every variable `v` is conditionally independent of its non-descendants given its parents. -/
def IsLocalMarkovDAG (G : DAG V) (p : (∀ v, X v) → ℝ≥0) : Prop :=
  ∀ v : V, CondIndep p {v} (G.nonDescendants v) (G.parents v)

/-- Conditioning on `pa(v)`, independence from `nonDescendants(v)` is equivalent to
independence from `nonDescendants(v) \ pa(v)` since `pa(v) ⊆ nonDescendants(v)`. -/
theorem isLocalMarkovDAG_iff_sdiff {G : DAG V} {p : (∀ v, X v) → ℝ≥0} :
    IsLocalMarkovDAG G p ↔
      ∀ v : V, CondIndep p {v} (G.nonDescendants v \ G.parents v) (G.parents v) := by
  refine forall_congr' fun v ↦ ?_
  have hunion : G.nonDescendants v \ G.parents v ∪ G.parents v = G.nonDescendants v :=
    sdiff_union_of_subset (G.parents_subset_nonDescendants v)
  constructor
  · intro h
    exact h.mono_right sdiff_subset
  · intro h
    rw [← hunion]
    have hsub : G.parents v ⊆ G.nonDescendants v \ G.parents v ∪ G.parents v := subset_union_right
    rw [union_comm (G.nonDescendants v \ G.parents v) (G.parents v)] at hsub ⊢
    rw [union_comm (G.parents v)]
    exact condIndep_union_iff.2 ⟨h, (condIndep_of_subset hsub).symm⟩

private theorem sum_margin_update (p : (∀ v, X v) → ℝ≥0)
    {T : Finset V} {s : V} (hs : s ∈ T) (x : ∀ v, X v) :
    ∑ y : X s, margin p T (Function.update x s y) = margin p (T.erase s) x := by
  have hsum := sum_margin_eq_margin_sdiff (p := p) (singleton_subset_iff.2 hs) x
  rw [sdiff_singleton_eq_erase] at hsum
  rw [← hsum]
  refine Finset.sum_bij (fun y _ ↦ Function.update x s y) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro y _
    simp only [mem_filter, mem_univ, true_and]
    intro w hw
    have hws : w ≠ s := by simpa using hw
    simp [Function.update, hws]
  · intro y1 _ y2 _ h
    simpa using congr_fun h s
  · intro z hz
    simp only [mem_filter, mem_univ, true_and] at hz
    refine ⟨z s, mem_univ _, funext fun w ↦ ?_⟩
    by_cases hw : w = s
    · subst hw; simp
    · have hws : w ∉ ({s} : Finset V) := by simpa using hw
      simp [Function.update, hw, hz w hws]

/-- If `p` factors over a DAG `G` with normalized conditional tables `f`, then the margin on any
ancestral set `A` equals the partial product `∏ v ∈ A, f v (x|_{pa(v)}) (x v)`. -/
theorem margin_of_factorsOverDAG_ancestral {G : DAG V} {p : (∀ v, X v) → ℝ≥0}
    {f : ∀ v : V, ((u : G.parents v) → X u) → X v → ℝ≥0}
    (hfsum : ∀ v pa, ∑ y : X v, f v pa y = 1)
    (hp : ∀ x, p x = ∏ v : V, f v (fun u ↦ x u.val) (x v))
    {A : Finset V} (hA : G.IsAncestral A) (x : ∀ v, X v) :
    margin p A x = ∏ v ∈ A, f v (fun u ↦ x u.val) (x v) := by
  obtain ⟨rank, hrank⟩ := G.acyclic
  suffices h : ∀ k (B : Finset V), #(univ \ B) = k → G.IsAncestral B →
      ∀ y, margin p B y = ∏ v ∈ B, f v (fun u ↦ y u.val) (y v) from
    h #(univ \ A) A rfl hA x
  intro k
  induction k with
  | zero =>
    intro B hcard _ y
    have hBuniv : B = univ := by
      rw [card_eq_zero, sdiff_eq_empty_iff_subset] at hcard
      exact eq_univ_iff_forall.2 fun v ↦ hcard (mem_univ v)
    rw [hBuniv, margin_univ, hp]
  | succ k ih =>
    intro B hcard hB y
    have hne : (univ \ B).Nonempty := by
      rw [← card_pos, hcard]
      exact Nat.succ_pos k
    obtain ⟨s, hs, hsmin⟩ := (univ \ B).exists_min_image rank hne
    have hsB : s ∉ B := (mem_sdiff.1 hs).2
    let B' := insert s B
    have hB' : G.IsAncestral B' := by
      intro v hv u hu
      rcases mem_insert.1 hv with hvs | hvB
      · rw [hvs] at hu
        have hlt : rank u < rank s := hrank u s (G.mem_parents.1 hu)
        have huNotDiff : u ∉ univ \ B := fun huDiff ↦
          Nat.not_lt_of_ge (hsmin u huDiff) hlt
        simp only [mem_sdiff, mem_univ, true_and, not_not] at huNotDiff
        exact mem_insert_of_mem huNotDiff
      · exact mem_insert_of_mem (hB v hvB hu)
    have hcard' : #(univ \ B') = k := by
      have hdiff : univ \ B' = (univ \ B).erase s := by
        ext w
        simp [B', mem_sdiff, mem_erase]
      rw [hdiff, card_erase_of_mem hs, hcard]
      simp
    have hsum := sum_margin_update p (mem_insert_self s B) y
    change ∑ ys : X s, margin p B' (Function.update y s ys) = margin p (B'.erase s) y at hsum
    rw [show B'.erase s = B from erase_insert hsB] at hsum
    rw [← hsum]
    have hterm : ∀ ys : X s, margin p B' (Function.update y s ys) =
        f s (fun u ↦ y u.val) ys * ∏ v ∈ B, f v (fun u ↦ y u.val) (y v) := by
      intro ys
      rw [ih B' hcard' hB' (Function.update y s ys), prod_insert hsB]
      have hs_pa : (fun u : G.parents s ↦ Function.update y s ys u.val) =
          fun u : G.parents s ↦ y u.val := by
        ext u
        have hgu : G.edge u.val s := G.mem_parents.1 u.property
        have hus : u.val ≠ s := fun heq ↦ by rw [heq] at hgu; exact G.irrefl s hgu
        simp [Function.update, hus]
      have hrest : ∏ v ∈ B, f v (fun u ↦ Function.update y s ys u.val)
            (Function.update y s ys v) =
          ∏ v ∈ B, f v (fun u ↦ y u.val) (y v) := by
        refine prod_congr rfl fun v hv ↦ ?_
        have hvs : v ≠ s := fun heq ↦ hsB (heq ▸ hv)
        have hpa : (fun u : G.parents v ↦ Function.update y s ys u.val) =
            fun u : G.parents v ↦ y u.val := by
          ext u
          have huB : u.val ∈ B := hB v hv u.property
          have hus : u.val ≠ s := fun heq ↦ hsB (heq ▸ huB)
          simp [Function.update, hus]
        rw [hpa, Function.update_of_ne hvs]
      simp [hs_pa, hrest]
    simp_rw [hterm, ← sum_mul, hfsum, one_mul]

end LocalMarkov

section FactorsSum

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]

/-- Any law factoring over a DAG sums to `1`. -/
theorem factorsOverDAG_sum_eq_one {G : DAG V} {p : (∀ v, X v) → ℝ≥0}
    (hfac : FactorsOverDAG G p) : ∑ x, p x = 1 := by
  classical
  obtain ⟨f, hfsum, hp⟩ := hfac
  by_cases hne : Nonempty (∀ v, X v)
  · obtain ⟨x⟩ := hne
    have h0 := margin_of_factorsOverDAG_ancestral hfsum hp G.isAncestral_empty x
    simpa [margin_empty] using h0
  · exfalso
    have hEx : ∃ v : V, IsEmpty (X v) := by
      by_contra hAll
      push Not at hAll
      exact hne ⟨fun v ↦ Classical.arbitrary (X v)⟩
    obtain ⟨rank, hrank⟩ := G.acyclic
    let E : Finset V := univ.filter (fun v ↦ IsEmpty (X v))
    have hE : E.Nonempty := by
      obtain ⟨v, hv⟩ := hEx
      exact ⟨v, mem_filter.2 ⟨mem_univ v, hv⟩⟩
    obtain ⟨v, hvE, hvmin⟩ := E.exists_min_image rank hE
    have hv_empty : IsEmpty (X v) := (mem_filter.1 hvE).2
    have hpa_ne : ∀ u : G.parents v, Nonempty (X u.val) := by
      intro u
      by_contra hu
      have huE : u.val ∈ E := mem_filter.2 ⟨mem_univ _, not_nonempty_iff.1 hu⟩
      have hgu : G.edge u.val v := G.mem_parents.1 u.property
      exact Nat.not_lt_of_ge (hvmin u.val huE) (hrank u.val v hgu)
    have h0 := hfsum v (fun u ↦ Classical.choice (hpa_ne u))
    simp only [sum_empty, Finset.univ_eq_empty_iff.2 hv_empty] at h0
    exact zero_ne_one h0

end FactorsSum

section LocalMarkovCont

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)]

/-- Forward direction of Theorem 17.6: if `p` factors over `G`, then `p` satisfies the local
Markov property `IsLocalMarkovDAG G p`. -/
theorem factorsOverDAG_implies_localMarkov {G : DAG V} {p : (∀ v, X v) → ℝ≥0}
    (hfac : FactorsOverDAG G p) : IsLocalMarkovDAG G p := by
  obtain ⟨f, hfsum, hp⟩ := hfac
  intro v
  rw [condIndep_iff]
  intro x
  let ND := G.nonDescendants v
  let Pa := G.parents v
  have hvND : v ∉ ND := G.self_notMem_nonDescendants v
  have hPaND : Pa ⊆ ND := G.parents_subset_nonDescendants v
  have hND_anc : G.IsAncestral ND := G.isAncestral_nonDescendants v
  have hvND_anc : G.IsAncestral (insert v ND) := G.isAncestral_insert_nonDescendants v
  have hmND : ∀ y, margin p ND y = ∏ w ∈ ND, f w (fun u ↦ y u.val) (y w) :=
    margin_of_factorsOverDAG_ancestral hfsum hp hND_anc
  have hmvND : ∀ y, margin p (insert v ND) y =
      f v (fun u ↦ y u.val) (y v) * margin p ND y := by
    intro y
    rw [margin_of_factorsOverDAG_ancestral hfsum hp hvND_anc y, prod_insert hvND, hmND y]
  have hmvPa : margin p (insert v Pa) x = f v (fun u ↦ x u.val) (x v) * margin p Pa x := by
    have hsub1 : ND \ Pa ⊆ insert v ND := sdiff_subset.trans (subset_insert v ND)
    have hsub2 : ND \ Pa ⊆ ND := sdiff_subset
    have h1 := sum_margin_eq_margin_sdiff (p := p) hsub1 x
    have h2 := sum_margin_eq_margin_sdiff (p := p) hsub2 x
    have hs1 : insert v ND \ (ND \ Pa) = insert v Pa := by
      ext w
      simp only [mem_sdiff, mem_insert]
      by_cases hwv : w = v
      · subst hwv; simp [hvND]
      · have : w ∈ Pa → w ∈ ND := fun h ↦ hPaND h
        tauto
    have hs2 : ND \ (ND \ Pa) = Pa := Finset.sdiff_sdiff_eq_self hPaND
    rw [hs1] at h1
    rw [hs2] at h2
    rw [← h1, ← h2, mul_sum]
    refine sum_congr rfl fun y hy ↦ ?_
    simp only [mem_filter, mem_univ, true_and, mem_sdiff, not_and, not_not] at hy
    rw [hmvND y]
    have hyv : y v = x v := hy v (fun hv_in ↦ False.elim (hvND hv_in))
    have hypa : (fun u : G.parents v ↦ y u.val) = fun u : G.parents v ↦ x u.val := by
      ext u
      exact hy u.val (fun _ ↦ u.property)
    rw [hyv, hypa]
  have hunion1 : {v} ∪ ND ∪ Pa = insert v ND := by
    ext w
    simp only [mem_union, mem_singleton, mem_insert]
    tauto
  have hunion2 : {v} ∪ Pa = insert v Pa := by ext w; simp
  have hunion3 : ND ∪ Pa = ND := union_eq_left.2 hPaND
  rw [hunion1, hunion2, hunion3, hmvND x, hmvPa]
  ring

/-- Backward direction of Theorem 17.6: any normalized law (`∑ x, p x = 1`) satisfying the
local Markov property `IsLocalMarkovDAG G p` factors over `G`. -/
theorem localMarkov_implies_factorsOverDAG {G : DAG V} {p : (∀ v, X v) → ℝ≥0}
    (hp : ∑ x, p x = 1) (hlm : IsLocalMarkovDAG G p) : FactorsOverDAG G p := by
  have hne : Nonempty (∀ v, X v) := by
    by_contra hempty
    have hEmpty : IsEmpty (∀ v, X v) := not_nonempty_iff.1 hempty
    rw [Finset.univ_eq_empty_iff.2 hEmpty, sum_empty] at hp
    exact zero_ne_one hp
  obtain ⟨x0⟩ := hne
  let basePa : ∀ v : V, ((u : G.parents v) → X u) → ∀ w : V, X w :=
    fun v pa w ↦ if h : w ∈ G.parents v then pa ⟨w, h⟩ else x0 w
  let f : ∀ v : V, ((u : G.parents v) → X u) → X v → ℝ≥0 := fun v pa y ↦
    let z := basePa v pa
    if margin p (G.parents v) z = 0 then
      if y = x0 v then 1 else 0
    else
      margin p (insert v (G.parents v)) (Function.update z v y) / margin p (G.parents v) z
  refine ⟨f, ?_, ?_⟩
  · intro v pa
    dsimp only [f]
    set z := basePa v pa
    by_cases hz : margin p (G.parents v) z = 0
    · simp [hz]
    · simp only [hz, ↓reduceIte]
      simp_rw [div_eq_mul_inv]
      rw [← sum_mul, sum_margin_update p (mem_insert_self v (G.parents v)) z]
      have hv_not_pa : v ∉ G.parents v := fun hv ↦ G.irrefl v (G.mem_parents.1 hv)
      rw [erase_insert hv_not_pa, ← div_eq_mul_inv]
      exact div_self hz
  · obtain ⟨rank, hrank⟩ := G.acyclic
    suffices h : ∀ k (A : Finset V), #A = k → G.IsAncestral A →
        ∀ x, margin p A x = ∏ v ∈ A, f v (fun u ↦ x u.val) (x v) by
      intro x
      simpa [margin_univ] using h #univ univ rfl G.isAncestral_univ x
    intro k
    induction k with
    | zero =>
      intro A hcard _ x
      rw [card_eq_zero.1 hcard, margin_empty, hp, prod_empty]
    | succ k ih =>
      intro A hcard hA x
      have hAne : A.Nonempty := by rw [← card_pos, hcard]; exact Nat.succ_pos k
      obtain ⟨v, hvA, hvmax⟩ := A.exists_max_image rank hAne
      let A' := A.erase v
      have hcard' : #A' = k := by rw [card_erase_of_mem hvA, hcard]; simp
      have hA' : G.IsAncestral A' := by
        intro w hw u hu
        have hwA : w ∈ A := erase_subset _ _ hw
        have huA : u ∈ A := hA w hwA hu
        have hwu : w ≠ v := (mem_erase.1 hw).1
        have huv : u ≠ v := by
          intro heq
          subst heq
          exact Nat.not_lt_of_ge (hvmax w hwA) (hrank u w (G.mem_parents.1 hu))
        exact mem_erase.2 ⟨huv, huA⟩
      have hpa_sub : G.parents v ⊆ A' := by
        intro u hu
        have huA : u ∈ A := hA v hvA hu
        have hgu : G.edge u v := G.mem_parents.1 hu
        have huv : u ≠ v := fun heq ↦ G.irrefl v (heq ▸ hgu)
        exact mem_erase.2 ⟨huv, huA⟩
      have hA'_sub_nd : A' ⊆ G.nonDescendants v := by
        intro w hw
        rw [DAG.mem_nonDescendants]
        intro hreach
        rcases Relation.reflTransGen_iff_eq_or_transGen.1 hreach with rfl | htrans
        · exact (mem_erase.1 hw).1 rfl
        · exact Nat.not_lt_of_ge (hvmax w (erase_subset _ _ hw))
            (G.rank_lt_of_transGen hrank htrans)
      have hci := condIndep_iff.1 ((hlm v).mono_right hA'_sub_nd) x
      have hunion1 : {v} ∪ A' ∪ G.parents v = A := by
        ext w
        simp only [mem_union, mem_singleton, A', mem_erase]
        by_cases hw : w = v
        · subst hw; simp [hvA]
        · have : w ∈ G.parents v → w ∈ A := fun h ↦ hA v hvA h
          tauto
      have hunion2 : {v} ∪ G.parents v = insert v (G.parents v) := by ext w; simp
      have hunion3 : A' ∪ G.parents v = A' := union_eq_left.2 hpa_sub
      rw [hunion1, hunion2, hunion3] at hci
      have hprod : ∏ w ∈ A, f w (fun u ↦ x u.val) (x w) =
          f v (fun u ↦ x u.val) (x v) * ∏ w ∈ A', f w (fun u ↦ x u.val) (x w) := by
        rw [← insert_erase hvA, prod_insert (notMem_erase v A)]
      rw [hprod, ← ih A' hcard' hA' x]
      by_cases hmA' : margin p A' x = 0
      · have hmA : margin p A x = 0 :=
          margin_eq_zero_of_subset (erase_subset v A) hmA'
        rw [hmA, hmA', mul_zero]
      · have hmpa : margin p (G.parents v) x ≠ 0 := by
          intro h0
          exact hmA' (margin_eq_zero_of_subset hpa_sub h0)
        have hz_eq_pa : margin p (G.parents v) (basePa v (fun u ↦ x u.val)) =
            margin p (G.parents v) x := by
          refine dependsOn_margin fun w hw ↦ ?_
          exact dite_eq_left hw
        have hz_eq_ins : margin p (insert v (G.parents v))
              (Function.update (basePa v (fun u ↦ x u.val)) v (x v)) =
            margin p (insert v (G.parents v)) x := by
          refine dependsOn_margin fun w hw ↦ ?_
          rcases mem_insert.1 hw with rfl | hwpa
          · simp
          · have hgw : G.edge w v := G.mem_parents.1 hwpa
            have hwv : w ≠ v := fun heq ↦ G.irrefl v (heq ▸ hgw)
            rw [Function.update_of_ne hwv]
            exact dite_eq_left hwpa
        have hfv : f v (fun u ↦ x u.val) (x v) =
            margin p (insert v (G.parents v)) x / margin p (G.parents v) x := by
          simp [f, hz_eq_pa, hz_eq_ins, hmpa]
        rw [hfv]
        symm
        calc margin p (insert v (G.parents v)) x / margin p (G.parents v) x * margin p A' x
            = (margin p (insert v (G.parents v)) x * margin p A' x) / margin p (G.parents v) x := by
              rw [div_mul_eq_mul_div]
          _ = (margin p (G.parents v) x * margin p A x) / margin p (G.parents v) x := by
              rw [hci]
          _ = margin p A x := mul_div_cancel_left₀ _ hmpa

/-- **Theorem 17.6** (Wasserman, *All of Statistics*): for a normalized finite probability mass
function `p` (`∑ x, p x = 1`), `p` factors over a DAG `G` if and only if `p` satisfies the
local Markov property with respect to `G`. Normalization is assumed because `FactorsOverDAG`
enforces normalized conditional factors summing to `1`, whereas `CondIndep` is scale-invariant. -/
theorem factorsOverDAG_iff_localMarkov {G : DAG V} {p : (∀ v, X v) → ℝ≥0}
    (hp : ∑ x, p x = 1) :
    FactorsOverDAG G p ↔ IsLocalMarkovDAG G p :=
  ⟨factorsOverDAG_implies_localMarkov, localMarkov_implies_factorsOverDAG hp⟩

end LocalMarkovCont

/-! ### d-Separation, Moralization, and Theorem 17.10 -/

namespace DAG

variable {V : Type*} [Fintype V] [DecidableEq V] (G : DAG V)

private theorem list_getElem_congr {α : Type*} {l : List α} {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) (hij : i = j) : l[i] = l[j] := by
  subst hij; rfl

/-- The **skeleton** (undirected underlying graph) of a DAG `G`: vertices `u` and `v` are
adjacent iff `u → v` or `v → u` in `G`. -/
def skeleton : SimpleGraph V where
  Adj u v := G.edge u v ∨ G.edge v u
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun v h ↦ by rcases h with h | h <;> exact G.irrefl v h⟩

@[simp]
theorem skeleton_adj {u v : V} : G.skeleton.Adj u v ↔ G.edge u v ∨ G.edge v u :=
  Iff.rfl

/-- An undirected walk `l` in `G.skeleton` is **active** (d-connecting) given `S : Finset V`
when:
1. Only interior colliders `l[i]` (`l[i - 1] → l[i] ← l[i + 1]`) may belong to `S`, and
2. Every interior collider has a descendant in `S` (`∃ s ∈ S, IsReachable G l[i] s`). -/
def IsActiveWalk (S : Finset V) (l : List V) : Prop :=
  l ≠ [] ∧ l.IsChain G.skeleton.Adj ∧
    (∀ (i : ℕ) (_hi : i < l.length), l[i] ∈ S →
      ∃ (h0 : 0 < i) (h1 : i + 1 < l.length),
        G.edge l[i - 1] l[i] ∧ G.edge l[i + 1] l[i]) ∧
    (∀ (i : ℕ) (_h0 : 0 < i) (_h1 : i + 1 < l.length),
      G.edge l[i - 1] l[i] → G.edge l[i + 1] l[i] →
        ∃ s ∈ S, G.IsReachable l[i] s)

/-- An **active trail** given `S` is a simple (`Nodup`) active walk given `S`. -/
def IsActiveTrail (S : Finset V) (l : List V) : Prop :=
  l.Nodup ∧ G.IsActiveWalk S l

/-- **d-Separation** (Wasserman, Definition 17.8): `A` and `B` are d-separated by `S` in `G`
if there is no active trail given `S` from any vertex in `A` to any vertex in `B`. -/
def IsDSeparated (A B S : Finset V) : Prop :=
  ∀ (l : List V) (hl : l ≠ []), l.head hl ∈ A → l.getLast hl ∈ B →
    ¬ G.IsActiveTrail S l

theorem isDSeparated_comm {A B S : Finset V} :
    G.IsDSeparated A B S ↔ G.IsDSeparated B A S := by
  suffices h : ∀ X Y : Finset V, G.IsDSeparated X Y S → G.IsDSeparated Y X S from
    ⟨h A B, h B A⟩
  intro X Y hsep l hl hhead hlast hact
  refine hsep l.reverse (List.reverse_ne_nil_iff.2 hl) ?_ ?_ ?_
  · simpa [List.head_reverse] using hlast
  · simpa [List.getLast_reverse] using hhead
  · rcases hact with ⟨hnodup, _, hchain, hnoncol, hcol⟩
    refine ⟨List.nodup_reverse.2 hnodup, List.reverse_ne_nil_iff.2 hl, ?_, ?_, ?_⟩
    · rw [List.isChain_reverse]
      exact hchain.imp fun _ _ h ↦ h.symm
    · intro i hi his
      have hi' : l.length - 1 - i < l.length := by
        simp only [List.length_reverse] at hi
        omega
      rw [List.getElem_reverse] at his
      obtain ⟨h0', h1', he1, he2⟩ := hnoncol (l.length - 1 - i) hi' his
      simp only [List.length_reverse] at hi
      have h0 : 0 < i := by omega
      have h1 : i + 1 < l.reverse.length := by simp; omega
      refine ⟨h0, h1, ?_, ?_⟩
      · rw [List.getElem_reverse, List.getElem_reverse]
        rw [list_getElem_congr (by omega) (by omega)
          (by omega : l.length - 1 - (i - 1) = l.length - 1 - i + 1)]
        exact he2
      · rw [List.getElem_reverse, List.getElem_reverse]
        rw [list_getElem_congr (by omega) (by omega)
          (by omega : l.length - 1 - (i + 1) = l.length - 1 - i - 1)]
        exact he1
    · intro i h0 h1 he1 he2
      simp only [List.length_reverse] at h1
      rw [List.getElem_reverse, List.getElem_reverse] at he1 he2
      rw [list_getElem_congr (by omega) (by omega)
        (by omega : l.length - 1 - (i - 1) = l.length - 1 - i + 1)] at he1
      rw [list_getElem_congr (by omega) (by omega)
        (by omega : l.length - 1 - (i + 1) = l.length - 1 - i - 1)] at he2
      rw [List.getElem_reverse]
      exact hcol (l.length - 1 - i) (by omega) (by omega) he2 he1

/-- Every vertex `v` is d-separated from its non-descendants `G.nonDescendants v` by its
parents `G.parents v`. -/
theorem isDSeparated_nonDescendants (v : V) :
    G.IsDSeparated {v} (G.nonDescendants v) (G.parents v) := by
  intro l hl hhead hlast ⟨_, _, hchain, hnoncol, hcol⟩
  have hpos : 0 < l.length := List.length_pos_of_ne_nil hl
  have hl0 : l[0] = v := by
    have hv := hhead
    rw [List.head_eq_getElem_zero hl] at hv
    simpa using hv
  have hlen : 2 ≤ l.length := by
    by_contra hlt
    have h1 : l.length = 1 := by omega
    have hlast_eq : l.getLast hl = l[0] := by
      rw [List.getLast_eq_getElem hl]
      exact list_getElem_congr (by omega) (by omega) (by omega)
    rw [hlast_eq, hl0] at hlast
    exact G.self_notMem_nonDescendants v hlast
  rw [List.isChain_iff_getElem] at hchain
  have hed01 : G.edge v l[1] := by
    have hadj := hchain 0 (by omega)
    rw [hl0, skeleton_adj] at hadj
    rcases hadj with h01 | h10
    · exact h01
    · exfalso
      have hmem : l[1] ∈ G.parents v := G.mem_parents.2 h10
      obtain ⟨_, _, he01, _⟩ := hnoncol 1 (by omega) hmem
      rw [hl0] at he01
      exact G.asymm he01 h10
  have hdir : ∀ k (_hk : 1 ≤ k) (_hk2 : k < l.length),
      G.edge l[k - 1] l[k] ∧ Relation.TransGen G.edge v l[k] := by
    intro k
    induction k with
    | zero => intro hk; omega
    | succ k ih =>
      intro hk hk2
      rcases eq_or_lt_of_le hk with hk1 | hk1
      · have hk0 : k = 0 := by omega
        subst hk0
        simpa [hl0] using ⟨hed01, Relation.TransGen.single hed01⟩
      · obtain ⟨hed_prev, htrans_prev⟩ := ih (by omega) (by omega)
        have hadj := hchain k hk2
        rw [skeleton_adj] at hadj
        have hnot_rev : ¬ G.edge l[k + 1] l[k] := by
          intro hrev
          obtain ⟨s, hs, hreach⟩ := hcol k (by omega) hk2 hed_prev hrev
          have hsv : G.edge s v := G.mem_parents.1 hs
          have hcyc : Relation.TransGen G.edge v v := by
            rcases Relation.reflTransGen_iff_eq_or_transGen.1
              (hreach : Relation.ReflTransGen G.edge l[k] s) with hks | htr
            · rw [hks] at hsv
              exact Relation.TransGen.tail htrans_prev hsv
            · exact Relation.TransGen.tail (htrans_prev.trans htr) hsv
          exact G.transGen_irrefl v hcyc
        have hed_cur : G.edge l[k] l[k + 1] := hadj.resolve_right hnot_rev
        exact ⟨hed_cur, Relation.TransGen.tail htrans_prev hed_cur⟩
  obtain ⟨_, htrans_last⟩ := hdir (l.length - 1) (by omega) (by omega)
  rw [List.getLast_eq_getElem hl] at hlast
  rw [mem_nonDescendants] at hlast
  exact hlast htrans_last.to_reflTransGen

/-- Semi-active walk given `(An, S)`: like an active walk, except every interior collider is
only required to belong to `An` rather than having a descendant in `S`. -/
private def IsSemiActiveWalk (An S : Finset V) (l : List V) : Prop :=
  l ≠ [] ∧ l.IsChain G.skeleton.Adj ∧
    (∀ (i : ℕ) (_hi : i < l.length), l[i] ∈ S →
      ∃ (h0 : 0 < i) (h1 : i + 1 < l.length),
        G.edge l[i - 1] l[i] ∧ G.edge l[i + 1] l[i]) ∧
    (∀ (i : ℕ) (_h0 : 0 < i) (_h1 : i + 1 < l.length),
      G.edge l[i - 1] l[i] → G.edge l[i + 1] l[i] →
        l[i] ∈ An)

/-- Adjacency in the **moral graph** on `An`: distinct `u, v ∈ An` joined by a directed edge
or sharing a common child `w ∈ An`. -/
def moralAdj (An : Finset V) (u v : V) : Prop :=
  u ∈ An ∧ v ∈ An ∧ u ≠ v ∧
    (G.edge u v ∨ G.edge v u ∨ ∃ w ∈ An, G.edge u w ∧ G.edge v w)

theorem moralAdj_symm {An : Finset V} {u v : V} (h : G.moralAdj An u v) :
    G.moralAdj An v u := by
  rcases h with ⟨hu, hv, huv, hrest⟩
  refine ⟨hv, hu, huv.symm, ?_⟩
  rcases hrest with h1 | h2 | ⟨w, hw, h1, h2⟩
  · exact Or.inr (Or.inl h1)
  · exact Or.inl h2
  · exact Or.inr (Or.inr ⟨w, hw, h2, h1⟩)

/-- **Moral graph separation**: `A` and `B` are separated by `S` in the moralized ancestral
graph `moral(G[An(A ∪ B ∪ S)])`. -/
def IsMoralSeparated (A B S : Finset V) : Prop :=
  ∀ (l : List V) (hl : l ≠ []), l.head hl ∈ A → l.getLast hl ∈ B →
    l.IsChain (G.moralAdj (G.ancestralClosure (A ∪ B ∪ S))) →
    (∀ v ∈ l, v ∈ G.ancestralClosure (A ∪ B ∪ S) ∧ v ∉ S) → False

private theorem activeTrail_exists_of_activeWalk {S : Finset V} :
    ∀ n (l : List V), l.length = n → G.IsActiveWalk S l →
      ∃ t : List V, ∃ (ht : t ≠ []) (hl : l ≠ []),
        t.head ht = l.head hl ∧ t.getLast ht = l.getLast hl ∧ G.IsActiveTrail S t := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro l hlen hwalk
    by_cases hnodup : l.Nodup
    · exact ⟨l, hwalk.1, hwalk.1, rfl, rfl, hnodup, hwalk⟩
    · have hinj : ¬ Function.Injective (fun i : Fin l.length ↦ l[i.val]) := by
        simpa [List.nodup_iff_injective_getElem] using hnodup
      rw [Function.Injective] at hinj
      push Not at hinj
      obtain ⟨i₀, j₀, hij_eq, hij_ne⟩ := hinj
      have hlt_or : i₀.val < j₀.val ∨ j₀.val < i₀.val :=
        lt_or_gt_of_ne (fun h ↦ hij_ne (Fin.ext h))
      obtain ⟨i, j, hi_lt_j, hj_len, hij⟩ :
          ∃ (i j : ℕ) (_hi : i < j) (_hj : j < l.length), l[i] = l[j] := by
        rcases hlt_or with hlt | hlt
        · exact ⟨i₀.val, j₀.val, hlt, j₀.isLt, hij_eq⟩
        · exact ⟨j₀.val, i₀.val, hlt, i₀.isLt, hij_eq.symm⟩
      have hi_len : i < l.length := hi_lt_j.trans hj_len
      rcases hwalk with ⟨hl_ne, hchain, hnoncol, hcol⟩
      rw [List.isChain_iff_getElem] at hchain
      let l₁ := l.take (i + 1)
      let l₂ := l.drop (j + 1)
      let l' := l₁ ++ l₂
      have hl1_len : l₁.length = i + 1 := List.length_take_of_le hi_len
      have hl'_len : l'.length = i + 1 + (l.length - (j + 1)) := by
        simp [l', l₁, l₂, hl1_len, List.length_drop]
      have hl'_lt : l'.length < l.length := by omega
      have hl'_ne : l' ≠ [] := by
        intro h0
        have : l'.length = 0 := by simp [h0]
        omega
      have hl'_get_left : ∀ k (hk : k ≤ i),
          have hk' : k < l'.length := by omega
          l'[k] = l[k] := by
        intro k hk hk'
        have hk1 : k < l₁.length := by omega
        rw [List.getElem_append_left hk1, List.getElem_take]
      have hl'_get_right : ∀ k (hk1 : i ≤ k) (hk2 : k < l'.length),
          l'[k] = l[k + (j - i)] := by
        intro k hk1 hk2
        rcases eq_or_lt_of_le hk1 with hki | hk_gt
        · subst hki
          rw [hl'_get_left i (le_refl i)]
          simpa only [list_getElem_congr (by omega) (by omega)
            (by omega : j = i + (j - i))] using hij
        · have hk_ge : l₁.length ≤ k := by omega
          rw [List.getElem_append_right hk_ge, List.getElem_drop]
          exact list_getElem_congr (by omega) (by omega) (by omega)
      have hl'_head : l'.head hl'_ne = l.head hl_ne := by
        rw [List.head_eq_getElem_zero, List.head_eq_getElem_zero]
        exact hl'_get_left 0 (Nat.zero_le i)
      have hl'_last : l'.getLast hl'_ne = l.getLast hl_ne := by
        rw [List.getLast_eq_getElem, List.getLast_eq_getElem]
        have hk1 : i ≤ l'.length - 1 := by omega
        rw [hl'_get_right (l'.length - 1) hk1 (Nat.sub_lt (Nat.pos_of_ne_zero (by omega)) one_pos)]
        exact list_getElem_congr (by omega) (by omega) (by omega)
      have hl'_chain : l'.IsChain G.skeleton.Adj := by
        rw [List.isChain_iff_getElem]
        intro k hk
        by_cases hki : k < i
        · rw [hl'_get_left k (by omega), hl'_get_left (k + 1) (by omega)]
          exact hchain k (by omega)
        · have hk_ge : i ≤ k := by omega
          rw [hl'_get_right k hk_ge (by omega), hl'_get_right (k + 1) (by omega) hk]
          rw [list_getElem_congr (by omega) (by omega)
            (by omega : k + 1 + (j - i) = k + (j - i) + 1)]
          exact hchain (k + (j - i)) (by omega)
      have hl'_noncol : ∀ k (hk : k < l'.length), l'[k] ∈ S →
          ∃ (h0 : 0 < k) (h1 : k + 1 < l'.length),
            G.edge l'[k - 1] l'[k] ∧ G.edge l'[k + 1] l'[k] := by
        intro k hk hmem
        by_cases hki : k < i
        · rw [hl'_get_left k (by omega)] at hmem
          obtain ⟨h0, _, he1, he2⟩ := hnoncol k (by omega) hmem
          have hk1 : k + 1 < l'.length := by omega
          refine ⟨h0, hk1, ?_, ?_⟩
          · rw [hl'_get_left (k - 1) (by omega), hl'_get_left k (by omega)]; exact he1
          · rw [hl'_get_left (k + 1) (by omega), hl'_get_left k (by omega)]; exact he2
        · by_cases hk_eq : k = i
          · subst hk_eq
            rw [hl'_get_left k (le_refl k)] at hmem
            obtain ⟨h0, _, he1, _⟩ := hnoncol k (by omega) hmem
            have hmem_j : l[j] ∈ S := hij ▸ hmem
            obtain ⟨_, _, _, he2j⟩ := hnoncol j hj_len hmem_j
            have hk1 : k + 1 < l'.length := by omega
            refine ⟨h0, hk1, ?_, ?_⟩
            · rw [hl'_get_left (k - 1) (by omega), hl'_get_left k (le_refl k)]; exact he1
            · rw [hl'_get_right (k + 1) (by omega) hk1, hl'_get_left k (le_refl k)]
              rw [list_getElem_congr (by omega) (by omega)
                (by omega : k + 1 + (j - k) = j + 1), hij]
              exact he2j
          · have hk_gt : i < k := by omega
            rw [hl'_get_right k (by omega) hk] at hmem
            obtain ⟨_, _, he1, he2⟩ := hnoncol (k + (j - i)) (by omega) hmem
            have hk0 : 0 < k := by omega
            have hk1 : k + 1 < l'.length := by omega
            refine ⟨hk0, hk1, ?_, ?_⟩
            · rw [hl'_get_right (k - 1) (by omega) (by omega), hl'_get_right k (by omega) hk]
              rw [list_getElem_congr (by omega) (by omega)
                (by omega : k - 1 + (j - i) = k + (j - i) - 1)]
              exact he1
            · rw [hl'_get_right (k + 1) (by omega) hk1, hl'_get_right k (by omega) hk]
              rw [list_getElem_congr (by omega) (by omega)
                (by omega : k + 1 + (j - i) = k + (j - i) + 1)]
              exact he2
      have hl'_col : ∀ k (h0 : 0 < k) (h1 : k + 1 < l'.length),
          G.edge l'[k - 1] l'[k] → G.edge l'[k + 1] l'[k] →
            ∃ s ∈ S, G.IsReachable l'[k] s := by
        intro k h0 h1 he1 he2
        by_cases hki : k < i
        · rw [hl'_get_left (k - 1) (by omega), hl'_get_left k (by omega)] at he1
          rw [hl'_get_left (k + 1) (by omega), hl'_get_left k (by omega)] at he2
          rw [hl'_get_left k (by omega)]
          exact hcol k h0 (by omega) he1 he2
        · by_cases hk_eq : k = i
          · subst hk_eq
            rw [hl'_get_left (k - 1) (by omega), hl'_get_left k (le_refl k)] at he1
            rw [hl'_get_right (k + 1) (by omega) h1, hl'_get_left k (le_refl k)] at he2
            rw [list_getElem_congr (by omega) (by omega)
              (by omega : k + 1 + (j - k) = j + 1)] at he2
            rw [hl'_get_left k (le_refl k)]
            by_cases hed_k : G.edge l[k + 1] l[k]
            · exact hcol k h0 (by omega) he1 hed_k
            · by_cases hed_j : G.edge l[j - 1] l[j]
              · have he2' : G.edge l[j + 1] l[j] := hij ▸ he2
                obtain ⟨s, hs, hreach⟩ := hcol j (by omega) (by omega) hed_j he2'
                exact ⟨s, hs, hij ▸ hreach⟩
              · have h_kj1 : k + 1 < j := by
                  by_contra hge
                  have hkj : k + 1 = j := by omega
                  have hadj := hchain k (by omega)
                  rw [list_getElem_congr (by omega) (by omega) hkj, hij] at hadj
                  rw [skeleton_adj] at hadj
                  rcases hadj with hself | hself <;> exact G.irrefl l[j] hself
                have h_out : G.edge l[k] l[k + 1] :=
                  ((skeleton_adj G).1 (hchain k (by omega))).resolve_right hed_k
                have hed_j' : ¬ G.edge l[j - 1] l[j - 1 + 1] := by
                  intro hbad
                  rw [list_getElem_congr (by omega) (by omega)
                    (by omega : j - 1 + 1 = j)] at hbad
                  exact hed_j hbad
                have h_in : G.edge l[j] l[j - 1] := by
                  have hsym := ((skeleton_adj G).1 (hchain (j - 1) (by omega))).resolve_left hed_j'
                  rwa [list_getElem_congr (by omega) (by omega)
                    (by omega : j - 1 + 1 = j)] at hsym
                have hex : ∃ m, k < m ∧ m < j ∧
                    ∀ _hm : m + 1 < l.length, ¬ G.edge l[m] l[m + 1] := by
                  refine ⟨j - 1, by omega, by omega, fun _ hbad ↦ ?_⟩
                  rw [list_getElem_congr (by omega) (by omega)
                    (by omega : j - 1 + 1 = j)] at hbad
                  exact G.asymm h_in hbad
                classical
                let m := Nat.find hex
                have hm_spec : k < m ∧ m < j ∧
                    ∀ _hm : m + 1 < l.length, ¬ G.edge l[m] l[m + 1] := Nat.find_spec hex
                have hm_not : ¬ G.edge l[m] l[m + 1] := hm_spec.2.2 (by omega)
                have hm_min : ∀ r (_hrm : r < m) (_hkr : k < r) (_hrj : r < j)
                    (hrl : r + 1 < l.length), G.edge l[r] l[r + 1] := by
                  intro r hrm hkr hrj hrl
                  by_contra hbad
                  exact Nat.find_min hex hrm ⟨hkr, hrj, fun _ ↦ hbad⟩
                have hreach_m : ∀ r (_hkr : k ≤ r) (_hrm : r ≤ m) (_hrl : r < l.length),
                    G.IsReachable l[k] l[r] := by
                  intro r hkr hrm hrl
                  induction r with
                  | zero =>
                    have hk0 : k = 0 := by omega
                    subst hk0
                    exact Relation.ReflTransGen.refl
                  | succ r ihr =>
                    rcases eq_or_lt_of_le hkr with rfl | hlt_r
                    · exact Relation.ReflTransGen.refl
                    · have hprev := ihr (by omega) (by omega) (by omega)
                      have h_ed : G.edge l[r] l[r + 1] := by
                        by_cases hkr' : k = r
                        · rw [list_getElem_congr (by omega) (by omega) hkr'.symm]
                          rw [list_getElem_congr (by omega) (by omega) (by omega : r + 1 = k + 1)]
                          exact h_out
                        · exact hm_min r (by omega) (by omega) (by omega) (by omega)
                      exact Relation.ReflTransGen.tail hprev h_ed
                have hmk_reach : G.IsReachable l[k] l[m] :=
                  hreach_m m hm_spec.1.le (le_refl m) (by omega)
                have hm_prev : G.edge l[m - 1] l[m] := by
                  by_cases hmk1 : k = m - 1
                  · rw [list_getElem_congr (by omega) (by omega) hmk1.symm]
                    rw [list_getElem_congr (by omega) (by omega) (by omega : m = k + 1)]
                    exact h_out
                  · have h_ed := hm_min (m - 1) (by omega) (by omega) (by omega) (by omega)
                    rwa [list_getElem_congr (by omega) (by omega)
                      (by omega : m - 1 + 1 = m)] at h_ed
                have hm_next : G.edge l[m + 1] l[m] :=
                  ((skeleton_adj G).1 (hchain m (by omega))).resolve_left hm_not
                obtain ⟨s, hs, hms⟩ := hcol m (by omega) (by omega) hm_prev hm_next
                exact ⟨s, hs, hmk_reach.trans hms⟩
          · have hk_gt : i < k := by omega
            rw [hl'_get_right (k - 1) (by omega) (by omega),
              hl'_get_right k (by omega) (by omega)] at he1
            rw [hl'_get_right (k + 1) (by omega) h1,
              hl'_get_right k (by omega) (by omega)] at he2
            rw [list_getElem_congr (by omega) (by omega)
              (by omega : k - 1 + (j - i) = k + (j - i) - 1)] at he1
            rw [list_getElem_congr (by omega) (by omega)
              (by omega : k + 1 + (j - i) = k + (j - i) + 1)] at he2
            rw [hl'_get_right k (by omega) (by omega)]
            exact hcol (k + (j - i)) (by omega) (by omega) he1 he2
      obtain ⟨t, ht, hne_l', hhead', hlast', hact'⟩ :=
        ih l'.length (hlen ▸ hl'_lt) l' rfl ⟨hl'_ne, hl'_chain, hl'_noncol, hl'_col⟩
      refine ⟨t, ht, hl_ne, ?_, ?_, hact'⟩
      · simpa [hl'_head] using hhead'
      · simpa [hl'_last] using hlast'

private theorem directedChain_of_isReachable {u v : V} (h : G.IsReachable u v) :
    ∃ d : List V, ∃ hd : d ≠ [],
      d.IsChain G.edge ∧ d.head hd = u ∧ d.getLast hd = v := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    exact ⟨[v], by simp, List.isChain_singleton _, rfl, rfl⟩
  | @head a b hab hbc ih =>
    obtain ⟨d, hd, hchain, hhead, hlast⟩ := ih
    rcases d with _ | ⟨x, xs⟩
    · exact absurd rfl hd
    · simp only [List.head_cons] at hhead
      subst hhead
      refine ⟨a :: x :: xs, by simp, ?_, rfl, ?_⟩
      · exact List.isChain_cons_cons.2 ⟨hab, hchain⟩
      · simpa using hlast

private theorem semiActiveWalk_of_moralPath {An S : Finset V}
    (l : List V) (hl : l ≠ []) (hchain : l.IsChain (G.moralAdj An))
    (hmem : ∀ v ∈ l, v ∈ An ∧ v ∉ S) :
    ∃ w : List V, ∃ hw : w ≠ [],
      w.head hw = l.head hl ∧ w.getLast hw = l.getLast hl ∧ G.IsSemiActiveWalk An S w := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a rest ih =>
    rcases rest with _ | ⟨b, bs⟩
    · refine ⟨[a], by simp, rfl, rfl, by simp, List.isChain_singleton _, ?_, ?_⟩
      · intro i hi his
        have hi0 : i = 0 := by simpa using hi
        subst hi0
        exact absurd his (hmem a (by simp)).2
      · intro i h0 h1
        simp only [List.length_singleton] at h1
        omega
    · have hadj : G.moralAdj An a b := (List.isChain_cons_cons.1 hchain).1
      have hchain_rest : (b :: bs).IsChain (G.moralAdj An) := (List.isChain_cons_cons.1 hchain).2
      have hmem_rest : ∀ v ∈ b :: bs, v ∈ An ∧ v ∉ S := fun v hv ↦ hmem v (by simp [hv])
      obtain ⟨w, hw, hhead_w, hlast_w, hw_ne, hw_chain, hw_noncol, hw_col⟩ :=
        ih (by simp) hchain_rest hmem_rest
      rcases w with _ | ⟨wb, wbs⟩
      · exact absurd rfl hw_ne
      simp only [List.head_cons] at hhead_w
      have hwb : wb = b := by simpa using hhead_w
      subst hwb
      have ha_mem : a ∈ An ∧ a ∉ S := hmem a (by simp)
      have hb_mem : wb ∈ An ∧ wb ∉ S := hmem wb (by simp)
      rcases hadj with ⟨_, _, _, hed⟩
      by_cases hskel : G.skeleton.Adj a wb
      · refine ⟨a :: wb :: wbs, by simp, rfl, by simpa using hlast_w, by simp,
          List.isChain_cons_cons.2 ⟨hskel, hw_chain⟩, ?_, ?_⟩
        · intro i hi his
          rcases i with _ | i
          · exact absurd his ha_mem.2
          · simp only [List.getElem_cons_succ] at his
            obtain ⟨h0', h1', he1, he2⟩ := hw_noncol i (by simpa using hi) his
            refine ⟨Nat.succ_pos i, by simpa using h1', ?_, ?_⟩
            · rcases i with _ | i'
              · omega
              · simpa using he1
            · simpa using he2
        · intro i h0 h1 he1 he2
          rcases i with _ | i
          · omega
          · rcases i with _ | i'
            · simpa using hb_mem.1
            · exact hw_col (i' + 1) (Nat.succ_pos i') (by simpa using h1)
                (by simpa using he1) (by simpa using he2)
      · have hw_ex : ∃ c ∈ An, G.edge a c ∧ G.edge wb c := by
          rcases hed with h1 | h2 | h3
          · exact absurd ((skeleton_adj G).2 (Or.inl h1)) hskel
          · exact absurd ((skeleton_adj G).2 (Or.inr h2)) hskel
          · exact h3
        obtain ⟨c, hcAn, hac, hbc⟩ := hw_ex
        refine ⟨a :: c :: wb :: wbs, by simp, rfl, by simpa using hlast_w, by simp, ?_, ?_, ?_⟩
        · refine List.isChain_cons_cons.2 ⟨(skeleton_adj G).2 (Or.inl hac),
            List.isChain_cons_cons.2 ⟨(skeleton_adj G).2 (Or.inr hbc), hw_chain⟩⟩
        · intro i hi his
          rcases i with _ | i
          · exact absurd his ha_mem.2
          · rcases i with _ | i
            · exact ⟨one_pos, by simp, hac, hbc⟩
            · simp only [List.getElem_cons_succ] at his
              obtain ⟨h0', h1', he1, he2⟩ := hw_noncol i (by simpa using hi) his
              refine ⟨by omega, by simpa using h1', ?_, ?_⟩
              · rcases i with _ | i'
                · omega
                · simpa using he1
              · simpa using he2
        · intro i h0 h1 he1 he2
          rcases i with _ | i
          · omega
          · rcases i with _ | i
            · simpa using hcAn
            · rcases i with _ | i'
              · exfalso
                simp only [List.getElem_cons_succ, List.getElem_cons_zero] at he1
                exact G.asymm hbc he1
              · exact hw_col (i' + 1) (Nat.succ_pos i') (by simpa using h1)
                  (by simpa using he1) (by simpa using he2)

private noncomputable def badColliders (S : Finset V) (l : List V) : Finset ℕ :=
  let P : ℕ → Prop := fun i ↦ ∃ (h0 : 0 < i) (h1 : i + 1 < l.length),
    G.edge l[i - 1] l[i] ∧ G.edge l[i + 1] l[i] ∧ ¬ ∃ s ∈ S, G.IsReachable l[i] s
  letI : DecidablePred P := Classical.decPred P
  (Finset.range l.length).filter P

private theorem mem_badColliders {S : Finset V} {l : List V} {i : ℕ} :
    i ∈ G.badColliders S l ↔ ∃ (h0 : 0 < i) (h1 : i + 1 < l.length),
      G.edge l[i - 1] l[i] ∧ G.edge l[i + 1] l[i] ∧ ¬ ∃ s ∈ S, G.IsReachable l[i] s := by
  simp only [badColliders, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  rintro ⟨_, h1, _⟩
  omega

private theorem activeWalk_of_semiActiveWalk {A B S : Finset V} :
    ∀ k (l : List V) (hl : l ≠ []),
      (G.badColliders S l).card = k →
      l.head hl ∈ A → l.getLast hl ∈ B →
      G.IsSemiActiveWalk (G.ancestralClosure (A ∪ B ∪ S)) S l →
      ∃ w : List V, ∃ hw : w ≠ [], w.head hw ∈ A ∧ w.getLast hw ∈ B ∧ G.IsActiveWalk S w := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro l hl hcard hhead hlast ⟨hl_ne, hchain, hnoncol, hcol⟩
    by_cases hzero : (G.badColliders S l).card = 0
    · refine ⟨l, hl, hhead, hlast, hl_ne, hchain, hnoncol, ?_⟩
      intro i h0 h1 he1 he2
      by_contra hnot
      have hmem : i ∈ G.badColliders S l := (G.mem_badColliders).2 ⟨h0, h1, he1, he2, hnot⟩
      rw [Finset.card_eq_zero.1 hzero] at hmem
      simp at hmem
    · have hne_bad : (G.badColliders S l).Nonempty := Finset.card_pos.1 (Nat.pos_of_ne_zero hzero)
      obtain ⟨i, hi_bad⟩ := hne_bad
      obtain ⟨h0i, h1i, he1i, he2i, hnotS⟩ := (G.mem_badColliders).1 hi_bad
      have hiAn : l[i] ∈ G.ancestralClosure (A ∪ B ∪ S) := hcol i h0i h1i he1i he2i
      obtain ⟨z, hzABS, hreach_z⟩ := G.mem_ancestralClosure.1 hiAn
      have hz_notS : z ∉ S := fun hzS ↦ hnotS ⟨z, hzS, hreach_z⟩
      have hzAB : z ∈ A ∪ B := by
        rcases Finset.mem_union.1 hzABS with hzAB | hzS
        · exact hzAB
        · exact False.elim (hz_notS hzS)
      obtain ⟨d, hd_ne, hd_chain, hd_head, hd_last⟩ := G.directedChain_of_isReachable hreach_z
      have hd_len_pos : 0 < d.length := List.length_pos_of_ne_nil hd_ne
      have hd_notS : ∀ j (hj : j < d.length), d[j] ∉ S := by
        intro j hj hjS
        have hreach_j : G.IsReachable l[i] d[j] := by
          rw [← hd_head, List.head_eq_getElem_zero hd_ne]
          clear hjS
          induction j with
          | zero => exact Relation.ReflTransGen.refl
          | succ j ihj =>
            have hed : G.edge d[j] d[j + 1] := (List.isChain_iff_getElem.1 hd_chain) j hj
            exact Relation.ReflTransGen.tail (ihj (by omega)) hed
        exact hnotS ⟨d[j], hjS, hreach_j⟩
      have hd0 : d[0] = l[i] := by
        rw [← List.head_eq_getElem_zero hd_ne]
        exact hd_head
      have hd_last_el : d[d.length - 1] = z := by
        rw [← List.getLast_eq_getElem hd_ne]
        exact hd_last
      have hi_notS : l[i] ∉ S := by
        rw [← hd0]
        exact hd_notS 0 hd_len_pos
      rw [List.isChain_iff_getElem] at hchain hd_chain
      rcases Finset.mem_union.1 hzAB with hzA | hzB
      · let r := d.length
        let l' := d.reverse ++ l.drop (i + 1)
        have hl'_len : l'.length = r + (l.length - (i + 1)) := by
          simp [l', r, List.length_drop]
        have hl'_ne : l' ≠ [] := by
          intro h0
          have : l'.length = 0 := by simp [h0]
          omega
        have hl'_get_left : ∀ m (hm : m < r),
            have hm' : m < l'.length := by omega
            l'[m] = d[r - 1 - m] := by
          intro m hm hm'
          have hm1 : m < d.reverse.length := by simpa [r] using hm
          rw [List.getElem_append_left hm1, List.getElem_reverse]
        have hl'_get_right : ∀ m (hm1 : r - 1 ≤ m) (hm2 : m < l'.length),
            l'[m] = l[m + i + 1 - r] := by
          intro m hm1 hm2
          rcases eq_or_lt_of_le hm1 with hmr | hm_gt
          · have hmr' : m = r - 1 := hmr.symm
            subst hmr'
            rw [hl'_get_left (r - 1) (by omega)]
            rw [list_getElem_congr (by omega) (by omega) (by omega : r - 1 - (r - 1) = 0), hd0]
            exact list_getElem_congr (by omega) (by omega) (by omega)
          · have hlen_rev : d.reverse.length = r := by simp [r]
            have hm_ge : d.reverse.length ≤ m := by omega
            rw [List.getElem_append_right hm_ge, List.getElem_drop]
            exact list_getElem_congr (by omega) (by omega) (by omega)
        have hl'_head : l'.head hl'_ne ∈ A := by
          rw [List.head_eq_getElem_zero, hl'_get_left 0 hd_len_pos]
          rw [list_getElem_congr (by omega) (by omega) (by omega : r - 1 - 0 = r - 1)]
          rwa [hd_last_el]
        have hl'_last : l'.getLast hl'_ne ∈ B := by
          rw [List.getLast_eq_getElem, hl'_get_right (l'.length - 1) (by omega) (by omega)]
          rw [list_getElem_congr (by omega) (by omega) (by omega : l'.length - 1 + i + 1 - r =
            l.length - 1)]
          rwa [← List.getLast_eq_getElem hl_ne]
        have hl'_chain : l'.IsChain G.skeleton.Adj := by
          rw [List.isChain_iff_getElem]
          intro m hm
          by_cases hmr : m + 1 < r
          · rw [hl'_get_left m (by omega), hl'_get_left (m + 1) hmr]
            have hed : G.edge d[r - 1 - (m + 1)] d[r - 1 - m] := by
              have hc := hd_chain (r - 1 - (m + 1)) (by omega)
              rwa [list_getElem_congr (by omega) (by omega)
                (by omega : r - 1 - (m + 1) + 1 = r - 1 - m)] at hc
            exact (skeleton_adj G).2 (Or.inr hed)
          · have hm1 : r - 1 ≤ m := by omega
            rw [hl'_get_right m hm1 (by omega), hl'_get_right (m + 1) (by omega) hm]
            rw [list_getElem_congr (by omega) (by omega)
              (by omega : m + 1 + i + 1 - r = m + i + 1 - r + 1)]
            exact hchain (m + i + 1 - r) (by omega)
        have hl'_noncol : ∀ m (hm : m < l'.length), l'[m] ∈ S →
            ∃ (h0 : 0 < m) (h1 : m + 1 < l'.length),
              G.edge l'[m - 1] l'[m] ∧ G.edge l'[m + 1] l'[m] := by
          intro m hm hmem
          by_cases hmr : m < r
          · rw [hl'_get_left m hmr] at hmem
            exact absurd hmem (hd_notS _ (by omega))
          · have hm_gt : r ≤ m := by omega
            rw [hl'_get_right m (by omega) hm] at hmem
            obtain ⟨_, _, he1, he2⟩ := hnoncol (m + i + 1 - r) (by omega) hmem
            have hm0 : 0 < m := by omega
            have hm1 : m + 1 < l'.length := by omega
            refine ⟨hm0, hm1, ?_, ?_⟩
            · rw [hl'_get_right (m - 1) (by omega) (by omega), hl'_get_right m (by omega) hm]
              rw [list_getElem_congr (by omega) (by omega)
                (by omega : m - 1 + i + 1 - r = m + i + 1 - r - 1)]
              exact he1
            · rw [hl'_get_right (m + 1) (by omega) hm1, hl'_get_right m (by omega) hm]
              rw [list_getElem_congr (by omega) (by omega)
                (by omega : m + 1 + i + 1 - r = m + i + 1 - r + 1)]
              exact he2
        have hl'_not_col_left : ∀ m (_hm0 : 0 < m) (_hmr : m < r) (_hm_len : m < l'.length),
            ¬ G.edge l'[m - 1] l'[m] := by
          intro m hm0 hmr hm_len he1
          rw [hl'_get_left (m - 1) (by omega), hl'_get_left m hmr] at he1
          have hed : G.edge d[r - 1 - m] d[r - 1 - (m - 1)] := by
            have hc := hd_chain (r - 1 - m) (by omega)
            rwa [list_getElem_congr (by omega) (by omega)
              (by omega : r - 1 - m + 1 = r - 1 - (m - 1))] at hc
          exact G.asymm hed he1
        have hl'_col : ∀ m (h0 : 0 < m) (h1 : m + 1 < l'.length),
            G.edge l'[m - 1] l'[m] → G.edge l'[m + 1] l'[m] →
              l'[m] ∈ G.ancestralClosure (A ∪ B ∪ S) := by
          intro m h0 h1 he1 he2
          by_cases hmr : m < r
          · exact False.elim (hl'_not_col_left m h0 hmr (by omega) he1)
          · have hm_gt : r ≤ m := by omega
            rw [hl'_get_right (m - 1) (by omega) (by omega),
              hl'_get_right m (by omega) (by omega)] at he1
            rw [hl'_get_right (m + 1) (by omega) h1,
              hl'_get_right m (by omega) (by omega)] at he2
            rw [list_getElem_congr (by omega) (by omega)
              (by omega : m - 1 + i + 1 - r = m + i + 1 - r - 1)] at he1
            rw [list_getElem_congr (by omega) (by omega)
              (by omega : m + 1 + i + 1 - r = m + i + 1 - r + 1)] at he2
            rw [hl'_get_right m (by omega) (by omega)]
            exact hcol (m + i + 1 - r) (by omega) (by omega) he1 he2
        have hbad_sub : (G.badColliders S l').card < k := by
          rw [← hcard]
          let f : ℕ → ℕ := fun m ↦ m + i + 1 - r
          have hm_ge_of_mem : ∀ m ∈ G.badColliders S l', r ≤ m := by
            intro m hm
            obtain ⟨hm0, hm1, he1, _⟩ := (G.mem_badColliders).1 hm
            by_contra hlt
            exact hl'_not_col_left m hm0 (by omega) (by omega) he1
          have hmaps : ∀ m ∈ G.badColliders S l', f m ∈ (G.badColliders S l).erase i := by
            intro m hm
            have hm_ge : r ≤ m := hm_ge_of_mem m hm
            obtain ⟨hm0, hm1, he1, he2, hnot⟩ := (G.mem_badColliders).1 hm
            rw [hl'_get_right (m - 1) (by omega) (by omega),
              hl'_get_right m (by omega) (by omega)] at he1
            rw [hl'_get_right (m + 1) (by omega) hm1,
              hl'_get_right m (by omega) (by omega)] at he2
            rw [hl'_get_right m (by omega) (by omega)] at hnot
            dsimp only [f] at *
            rw [list_getElem_congr (by omega) (by omega)
              (by omega : m - 1 + i + 1 - r = m + i + 1 - r - 1)] at he1
            rw [list_getElem_congr (by omega) (by omega)
              (by omega : m + 1 + i + 1 - r = m + i + 1 - r + 1)] at he2
            refine Finset.mem_erase.2 ⟨by omega, (G.mem_badColliders).2 ?_⟩
            exact ⟨by omega, by omega, he1, he2, hnot⟩
          have hinj : ∀ m₁ ∈ G.badColliders S l', ∀ m₂ ∈ G.badColliders S l',
              f m₁ = f m₂ → m₁ = m₂ := by
            intro m₁ hm1 m₂ hm2 hfeq
            have h1' : r ≤ m₁ := hm_ge_of_mem m₁ hm1
            have h2' : r ≤ m₂ := hm_ge_of_mem m₂ hm2
            dsimp [f] at hfeq
            omega
          have hle := Finset.card_le_card_of_injOn f hmaps hinj
          have herase : ((G.badColliders S l).erase i).card < (G.badColliders S l).card :=
            Finset.card_erase_lt_of_mem hi_bad
          exact hle.trans_lt herase
        exact ih (G.badColliders S l').card hbad_sub l' hl'_ne rfl hl'_head hl'_last
          ⟨hl'_ne, hl'_chain, hl'_noncol, hl'_col⟩
      · let l' := l.take i ++ d
        have hl'_len : l'.length = i + d.length := by
          simp [l', List.length_take, Nat.min_eq_left (by omega : i ≤ l.length)]
        have hl'_ne : l' ≠ [] := by
          intro h0
          have : l'.length = 0 := by simp [h0]
          omega
        have hl'_get_left : ∀ m (hm : m ≤ i),
            have hm' : m < l'.length := by omega
            l'[m] = l[m] := by
          intro m hm hm'
          have hlen_take : (l.take i).length = i := List.length_take_of_le (by omega)
          rcases eq_or_lt_of_le hm with hmi | hlt
          · have hm_ge : (l.take i).length ≤ m := by omega
            rw [List.getElem_append_right hm_ge]
            rw [list_getElem_congr (by omega) (by omega) (by omega : m - (l.take i).length = 0),
              hd0]
            exact list_getElem_congr (by omega) (by omega) hmi.symm
          · have hm1 : m < (l.take i).length := by omega
            rw [List.getElem_append_left hm1, List.getElem_take]
        have hl'_get_right : ∀ m (hm1 : i ≤ m) (hm2 : m < l'.length),
            l'[m] = d[m - i] := by
          intro m hm1 hm2
          have hlen_take : (l.take i).length = i := List.length_take_of_le (by omega)
          have hm_ge : (l.take i).length ≤ m := by omega
          rw [List.getElem_append_right hm_ge]
          exact list_getElem_congr (by omega) (by omega) (by omega)
        have hl'_head : l'.head hl'_ne ∈ A := by
          rw [List.head_eq_getElem_zero, hl'_get_left 0 (Nat.zero_le i)]
          rwa [← List.head_eq_getElem_zero hl_ne]
        have hl'_last : l'.getLast hl'_ne ∈ B := by
          rw [List.getLast_eq_getElem, hl'_get_right (l'.length - 1) (by omega) (by omega)]
          rw [list_getElem_congr (by omega) (by omega)
            (by omega : l'.length - 1 - i = d.length - 1)]
          rwa [hd_last_el]
        have hl'_chain : l'.IsChain G.skeleton.Adj := by
          rw [List.isChain_iff_getElem]
          intro m hm
          by_cases hmi : m < i
          · rw [hl'_get_left m (by omega), hl'_get_left (m + 1) (by omega)]
            exact hchain m (by omega)
          · have hm_ge : i ≤ m := by omega
            rw [hl'_get_right m hm_ge (by omega), hl'_get_right (m + 1) (by omega) hm]
            rw [list_getElem_congr (by omega) (by omega) (by omega : m + 1 - i = m - i + 1)]
            exact (skeleton_adj G).2 (Or.inl (hd_chain (m - i) (by omega)))
        have hl'_noncol : ∀ m (hm : m < l'.length), l'[m] ∈ S →
            ∃ (h0 : 0 < m) (h1 : m + 1 < l'.length),
              G.edge l'[m - 1] l'[m] ∧ G.edge l'[m + 1] l'[m] := by
          intro m hm hmem
          by_cases hmi : m < i
          · rw [hl'_get_left m (by omega)] at hmem
            obtain ⟨h0, _, he1, he2⟩ := hnoncol m (by omega) hmem
            have hm1 : m + 1 < l'.length := by omega
            refine ⟨h0, hm1, ?_, ?_⟩
            · rw [hl'_get_left (m - 1) (by omega), hl'_get_left m (by omega)]; exact he1
            · rw [hl'_get_left (m + 1) (by omega), hl'_get_left m (by omega)]; exact he2
          · have hm_ge : i ≤ m := by omega
            rw [hl'_get_right m hm_ge hm] at hmem
            exact absurd hmem (hd_notS (m - i) (by omega))
        have hl'_col : ∀ m (h0 : 0 < m) (h1 : m + 1 < l'.length),
            G.edge l'[m - 1] l'[m] → G.edge l'[m + 1] l'[m] →
              l'[m] ∈ G.ancestralClosure (A ∪ B ∪ S) := by
          intro m h0 h1 he1 he2
          by_cases hmi : m < i
          · rw [hl'_get_left (m - 1) (by omega), hl'_get_left m (by omega)] at he1
            rw [hl'_get_left (m + 1) (by omega), hl'_get_left m (by omega)] at he2
            rw [hl'_get_left m (by omega)]
            exact hcol m h0 (by omega) he1 he2
          · exfalso
            have hm_ge : i ≤ m := by omega
            rw [hl'_get_right m hm_ge (by omega), hl'_get_right (m + 1) (by omega) h1] at he2
            have hed : G.edge d[m - i] d[m - i + 1] := hd_chain (m - i) (by omega)
            rw [list_getElem_congr (by omega) (by omega) (by omega : m - i + 1 = m + 1 - i)] at hed
            exact G.asymm hed he2
        have hbad_sub : (G.badColliders S l').card < k := by
          rw [← hcard]
          have hsub : G.badColliders S l' ⊆ (G.badColliders S l).erase i := by
            intro m hm
            obtain ⟨hm0, hm1, he1, he2, hnot⟩ := (G.mem_badColliders).1 hm
            have hmi : m < i := by
              by_contra hge
              have hm_ge : i ≤ m := by omega
              rw [hl'_get_right m hm_ge (by omega), hl'_get_right (m + 1) (by omega) hm1] at he2
              have hed : G.edge d[m - i] d[m - i + 1] := hd_chain (m - i) (by omega)
              rw [list_getElem_congr (by omega) (by omega)
                (by omega : m - i + 1 = m + 1 - i)] at hed
              exact G.asymm hed he2
            rw [hl'_get_left (m - 1) (by omega), hl'_get_left m (by omega)] at he1
            rw [hl'_get_left (m + 1) (by omega), hl'_get_left m (by omega)] at he2
            rw [hl'_get_left m (by omega)] at hnot
            exact Finset.mem_erase.2 ⟨by omega,
              (G.mem_badColliders).2 ⟨hm0, by omega, he1, he2, hnot⟩⟩
          exact (Finset.card_le_card hsub).trans_lt (Finset.card_erase_lt_of_mem hi_bad)
        exact ih (G.badColliders S l').card hbad_sub l' hl'_ne rfl hl'_head hl'_last
          ⟨hl'_ne, hl'_chain, hl'_noncol, hl'_col⟩

private theorem mem_ancestralClosure_of_activeTrail {A B S : Finset V}
    (t : List V) (ht : t ≠ []) (hhead : t.head ht ∈ A) (hlast : t.getLast ht ∈ B)
    (hact : G.IsActiveTrail S t) :
    ∀ (i : ℕ) (_hi : i < t.length), t[i] ∈ G.ancestralClosure (A ∪ B ∪ S) := by
  obtain ⟨rank, hrank⟩ := G.acyclic
  let M : ℕ := Finset.univ.sup rank + 1
  have hM : ∀ v : V, rank v < M := fun v ↦ Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ v))
  rcases hact with ⟨_, _, hchain, _, hcol⟩
  rw [List.isChain_iff_getElem] at hchain
  suffices h : ∀ d i (hi : i < t.length), M - rank t[i] = d →
      t[i] ∈ G.ancestralClosure (A ∪ B ∪ S) from
    fun i hi ↦ h (M - rank t[i]) i hi rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro i hi hdiff
    by_cases hi0 : i = 0
    · subst hi0
      rw [← List.head_eq_getElem_zero ht]
      exact G.subset_ancestralClosure _ (Finset.mem_union_left _ (Finset.mem_union_left _ hhead))
    · by_cases hilast : i + 1 = t.length
      · rw [list_getElem_congr (by omega) (by omega) (by omega : i = t.length - 1)]
        rw [← List.getLast_eq_getElem ht]
        exact G.subset_ancestralClosure _ (Finset.mem_union_left _ (Finset.mem_union_right _ hlast))
      · have h0 : 0 < i := Nat.pos_of_ne_zero hi0
        have h1 : i + 1 < t.length := by omega
        by_cases hcol_i : G.edge t[i - 1] t[i] ∧ G.edge t[i + 1] t[i]
        · obtain ⟨s, hs, hreach⟩ := hcol i h0 h1 hcol_i.1 hcol_i.2
          exact G.mem_ancestralClosure.2 ⟨s, Finset.mem_union_right _ hs, hreach⟩
        · have hout : G.edge t[i] t[i - 1] ∨ G.edge t[i] t[i + 1] := by
            have hadj1 := (skeleton_adj G).1 (hchain (i - 1) (by omega))
            have hadj2 := (skeleton_adj G).1 (hchain i h1)
            rw [list_getElem_congr (by omega) (by omega) (by omega : i - 1 + 1 = i)] at hadj1
            rcases hadj1 with h1' | h1' <;> rcases hadj2 with h2' | h2'
            · exact Or.inr h2'
            · exact absurd ⟨h1', h2'⟩ hcol_i
            · exact Or.inl h1'
            · exact Or.inl h1'
          rcases hout with hleft | hright
          · have hlt : rank t[i] < rank t[i - 1] := hrank _ _ hleft
            have hsub : M - rank t[i - 1] < d := by
              have := hM t[i - 1]
              omega
            have hprev := ih (M - rank t[i - 1]) hsub (i - 1) (by omega) rfl
            exact G.isAncestral_ancestralClosure _ t[i - 1] hprev (G.mem_parents.2 hleft)
          · have hlt : rank t[i] < rank t[i + 1] := hrank _ _ hright
            have hsub : M - rank t[i + 1] < d := by
              have := hM t[i + 1]
              omega
            have hnext := ih (M - rank t[i + 1]) hsub (i + 1) h1 rfl
            exact G.isAncestral_ancestralClosure _ t[i + 1] hnext (G.mem_parents.2 hright)

private theorem moralPath_of_activeTrail_aux {An S : Finset V} :
    ∀ n (t : List V) (ht : t ≠ []), t.length = n → t.Nodup → t.IsChain G.skeleton.Adj →
      (∀ v ∈ t, v ∈ An) →
      (∀ (i : ℕ) (_hi : i < t.length), t[i] ∈ S →
        ∃ (h0 : 0 < i) (h1 : i + 1 < t.length),
          G.edge t[i - 1] t[i] ∧ G.edge t[i + 1] t[i]) →
      ∃ l : List V, ∃ hl : l ≠ [], l.head hl = t.head ht ∧ l.getLast hl = t.getLast ht ∧
        l.IsChain (G.moralAdj An) ∧ (∀ v ∈ l, v ∈ An ∧ v ∉ S) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro t ht hlen hnodup hchain hAn hnoncol
    rcases t with _ | ⟨a, rest⟩
    · exact absurd rfl ht
    rcases rest with _ | ⟨b, bs⟩
    · have haS : a ∉ S := fun ha ↦ by
        obtain ⟨h0, h1, _⟩ := hnoncol 0 (by simp) ha
        omega
      refine ⟨[a], by simp, rfl, rfl, List.isChain_singleton _, fun v hv ↦ ?_⟩
      simp only [List.mem_singleton] at hv
      rw [hv]
      exact ⟨hAn a (by simp), haS⟩
    rcases bs with _ | ⟨c, cs⟩
    · have haS : a ∉ S := fun ha ↦ by
        obtain ⟨h0, _, _⟩ := hnoncol 0 (by simp) ha
        omega
      have hbS : b ∉ S := fun hb ↦ by
        obtain ⟨_, h1, _⟩ := hnoncol 1 (by simp) hb
        simp only [List.length_cons, List.length_nil] at h1
        omega
      have hab : a ≠ b := by
        simpa using (List.nodup_cons.1 hnodup).1
      have hadj : G.moralAdj An a b := by
        refine ⟨hAn a (by simp), hAn b (by simp), hab, ?_⟩
        rcases (skeleton_adj G).1 (List.isChain_cons_cons.1 hchain).1 with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
      refine ⟨[a, b], by simp, rfl, rfl, List.isChain_cons_cons.2 ⟨hadj, List.isChain_singleton _⟩,
        fun v hv ↦ ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact ⟨hAn _ (by simp), haS⟩
      · exact ⟨hAn _ (by simp), hbS⟩
    · have haS : a ∉ S := fun ha ↦ by
        obtain ⟨h0, _, _⟩ := hnoncol 0 (by simp) ha
        omega
      by_cases hbS : b ∈ S
      · obtain ⟨_, _, heab, hecb⟩ := hnoncol 1 (by simp) hbS
        simp only [List.getElem_cons_succ, List.getElem_cons_zero] at heab hecb
        have hcS : c ∉ S := fun hc ↦ by
          obtain ⟨_, _, hebc, _⟩ := hnoncol 2 (by simp) hc
          simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hebc
          exact G.asymm hecb hebc
        have hac : a ≠ c := by
          have := (List.nodup_cons.1 hnodup).1
          intro heq
          apply this
          simp [heq]
        have hadj_ac : G.moralAdj An a c :=
          ⟨hAn a (by simp), hAn c (by simp), hac,
            Or.inr (Or.inr ⟨b, hAn b (by simp), heab, hecb⟩)⟩
        have hc_nodup : (c :: cs).Nodup := (List.nodup_cons.1 (List.nodup_cons.1 hnodup).2).2
        have hc_chain : (c :: cs).IsChain G.skeleton.Adj :=
          (List.isChain_cons_cons.1 (List.isChain_cons_cons.1 hchain).2).2
        have hc_An : ∀ v ∈ c :: cs, v ∈ An := fun v hv ↦ hAn v (by simp [hv])
        have hc_noncol : ∀ (i : ℕ) (hi : i < (c :: cs).length), (c :: cs)[i] ∈ S →
            ∃ (h0 : 0 < i) (h1 : i + 1 < (c :: cs).length),
              G.edge (c :: cs)[i - 1] (c :: cs)[i] ∧ G.edge (c :: cs)[i + 1] (c :: cs)[i] := by
          intro i hi his
          rcases i with _ | i
          · exact absurd his hcS
          · obtain ⟨_, h1', he1, he2⟩ := hnoncol (i + 3) (by simpa using hi) (by simpa using his)
            have h1'' : i + 1 + 1 < (c :: cs).length := by
              simp only [List.length_cons] at h1' ⊢
              omega
            refine ⟨Nat.succ_pos i, h1'', ?_, ?_⟩
            · rcases i with _ | i'
              · simpa using he1
              · simpa using he1
            · simpa using he2
        obtain ⟨l', hl', hhead', hlast', hchain', hmem'⟩ :=
          ih (c :: cs).length (by simp [← hlen]) (c :: cs) (by simp) rfl hc_nodup hc_chain hc_An
            hc_noncol
        rcases l' with _ | ⟨x, xs⟩
        · exact absurd rfl hl'
        simp only [List.head_cons] at hhead'
        have hxc : x = c := by simpa using hhead'
        subst hxc
        refine ⟨a :: x :: xs, by simp, rfl, by simpa using hlast',
          List.isChain_cons_cons.2 ⟨hadj_ac, hchain'⟩, fun v hv ↦ ?_⟩
        rcases List.mem_cons.1 hv with rfl | hv'
        · exact ⟨hAn _ (by simp), haS⟩
        · exact hmem' v hv'
      · have hab : a ≠ b := by
          have := (List.nodup_cons.1 hnodup).1
          intro heq
          apply this
          simp [heq]
        have hadj_ab : G.moralAdj An a b := by
          refine ⟨hAn a (by simp), hAn b (by simp), hab, ?_⟩
          rcases (skeleton_adj G).1 (List.isChain_cons_cons.1 hchain).1 with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
        have hb_nodup : (b :: c :: cs).Nodup := (List.nodup_cons.1 hnodup).2
        have hb_chain : (b :: c :: cs).IsChain G.skeleton.Adj :=
          (List.isChain_cons_cons.1 hchain).2
        have hb_An : ∀ v ∈ b :: c :: cs, v ∈ An := fun v hv ↦ hAn v (by simp [hv])
        have hb_noncol : ∀ (i : ℕ) (hi : i < (b :: c :: cs).length), (b :: c :: cs)[i] ∈ S →
            ∃ (h0 : 0 < i) (h1 : i + 1 < (b :: c :: cs).length),
              G.edge (b :: c :: cs)[i - 1] (b :: c :: cs)[i] ∧
              G.edge (b :: c :: cs)[i + 1] (b :: c :: cs)[i] := by
          intro i hi his
          rcases i with _ | i
          · exact absurd his hbS
          · obtain ⟨_, h1', he1, he2⟩ := hnoncol (i + 2) (by simpa using hi) (by simpa using his)
            refine ⟨Nat.succ_pos i, by simpa using h1', ?_, ?_⟩
            · rcases i with _ | i'
              · simpa using he1
              · simpa using he1
            · simpa using he2
        obtain ⟨l', hl', hhead', hlast', hchain', hmem'⟩ :=
          ih (b :: c :: cs).length (by simp [← hlen]) (b :: c :: cs) (by simp) rfl hb_nodup hb_chain
            hb_An hb_noncol
        rcases l' with _ | ⟨x, xs⟩
        · exact absurd rfl hl'
        simp only [List.head_cons] at hhead'
        have hxb : x = b := by simpa using hhead'
        subst hxb
        refine ⟨a :: x :: xs, by simp, rfl, by simpa using hlast',
          List.isChain_cons_cons.2 ⟨hadj_ab, hchain'⟩, fun v hv ↦ ?_⟩
        rcases List.mem_cons.1 hv with rfl | hv'
        · exact ⟨hAn _ (by simp), haS⟩
        · exact hmem' v hv'

/-- Equivalence of trail **d-separation** and separation in the **moralized ancestral graph**
`moral(G[An(A ∪ B ∪ S)])` (Lauritzen–Dawid–Larsen–Leimer / Verma–Pearl). -/
theorem isDSeparated_iff_isMoralSeparated {A B S : Finset V} :
    G.IsDSeparated A B S ↔ G.IsMoralSeparated A B S := by
  constructor
  · intro hdsep l hl hhead hlast hchain hmem
    obtain ⟨w, hw, hwhead, hwlast, hsemi⟩ :=
      G.semiActiveWalk_of_moralPath l hl hchain hmem
    rw [← hwhead] at hhead
    rw [← hwlast] at hlast
    obtain ⟨w', hw', hw'head, hw'last, hact⟩ :=
      G.activeWalk_of_semiActiveWalk (G.badColliders S w).card w hw rfl hhead hlast hsemi
    obtain ⟨t, ht, hne, hthead, htlast, htrail⟩ :=
      G.activeTrail_exists_of_activeWalk w'.length w' rfl hact
    rw [← hthead] at hw'head
    rw [← htlast] at hw'last
    exact hdsep t ht hw'head hw'last htrail
  · intro hmsep t ht hhead hlast htrail
    have hAn : ∀ v ∈ t, v ∈ G.ancestralClosure (A ∪ B ∪ S) := by
      intro v hv
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hv
      exact G.mem_ancestralClosure_of_activeTrail t ht hhead hlast htrail i hi
    rcases htrail with ⟨hnodup, _, hchain, hnoncol, _⟩
    obtain ⟨l, hl, hlhead, hllast, hlchain, hlmem⟩ :=
      G.moralPath_of_activeTrail_aux t.length t ht rfl hnodup hchain hAn hnoncol
    rw [← hlhead] at hhead
    rw [← hllast] at hlast
    exact hmsep l hl hhead hlast hlchain hlmem

end DAG

section DSeparationSound

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)]

private theorem condIndep_sdiff_iff {p : (∀ v, X v) → ℝ≥0} (A B S : Finset V) :
    CondIndep p A B S ↔ CondIndep p (A \ S) (B \ S) S := by
  have hA : A \ S ∪ (A ∩ S) = A := Finset.sdiff_union_inter A S
  have hB : B \ S ∪ (B ∩ S) = B := Finset.sdiff_union_inter B S
  have h1 : CondIndep p A B S ↔ CondIndep p (A \ S) B S := by
    conv_lhs => rw [← hA]
    rw [condIndep_comm, condIndep_union_iff, condIndep_comm (A := B),
      condIndep_comm (A := B)]
    have htriv : CondIndep p (A ∩ S) B (S ∪ (A \ S)) :=
      condIndep_of_subset (Finset.inter_subset_right.trans subset_union_left)
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, htriv⟩⟩
  rw [h1]
  conv_lhs => rw [← hB]
  rw [condIndep_union_iff]
  have htriv2 : CondIndep p (A \ S) (B ∩ S) (S ∪ (B \ S)) :=
    (condIndep_of_subset (Finset.inter_subset_right.trans subset_union_left)).symm
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, htriv2⟩⟩

private noncomputable def patchCfg (x : ∀ v, X v) {U : Finset V}
    (z : (w : U) → X w.val) (v : V) : X v :=
  if h : v ∈ U then z ⟨v, h⟩ else x v

private theorem sum_margin_patch (p : (∀ v, X v) → ℝ≥0) {An U : Finset V} (hU : U ⊆ An)
    (x : ∀ v, X v) :
    margin p (An \ U) x = ∑ z : ((w : U) → X w.val), margin p An (patchCfg x z) := by
  rw [← sum_margin_eq_margin_sdiff (p := p) hU x]
  symm
  refine Finset.sum_bij (fun z _ ↦ patchCfg x z) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro z _
    simp only [mem_filter, mem_univ, true_and]
    intro v hv
    simp [patchCfg, hv]
  · intro z1 _ z2 _ h
    ext w
    have h' := congr_fun h w.val
    simp only [patchCfg] at h'
    rw [dite_eq_left w.property, dite_eq_left w.property] at h'
    exact h'
  · intro y hy
    simp only [mem_filter, mem_univ, true_and] at hy
    refine ⟨fun w ↦ y w.val, mem_univ _, funext fun v ↦ ?_⟩
    dsimp only [patchCfg]
    split_ifs with hv
    · rfl
    · exact (hy v hv).symm

private theorem condIndep_of_margin_ancestral_mul {p : (∀ v, X v) → ℝ≥0}
    {CA CB S : Finset V} (hAS : Disjoint CA S) (hBS : Disjoint CB S) (hAB : Disjoint CA CB)
    {gA gB : (∀ v, X v) → ℝ≥0}
    (hgA : DependsOn gA (CA ∪ S : Set V)) (hgB : DependsOn gB (CB ∪ S : Set V))
    (hm : ∀ y, margin p (CA ∪ CB ∪ S) y = gA y * gB y) :
    CondIndep p CA CB S := by
  classical
  rw [condIndep_iff]
  intro x
  let An := CA ∪ CB ∪ S
  have hmCB : margin p (CA ∪ S) x = gA x * ∑ zB : ((w : CB) → X w.val), gB (patchCfg x zB) := by
    have hdiff : An \ CB = CA ∪ S := by
      ext v
      simp only [An, mem_sdiff, mem_union]
      have h1 : v ∈ CA → v ∉ CB := fun h ↦ Finset.disjoint_left.1 hAB h
      have h2 : v ∈ S → v ∉ CB := fun h ↦ Finset.disjoint_right.1 hBS h
      tauto
    have hsub : CB ⊆ An := subset_union_right.trans subset_union_left
    rw [← hdiff, sum_margin_patch p hsub x]
    have hterm : ∀ zB : ((w : CB) → X w.val),
        margin p An (patchCfg x zB) = gA x * gB (patchCfg x zB) := by
      intro zB
      rw [hm (patchCfg x zB)]
      congr 1
      refine hgA fun v hv ↦ ?_
      simp only [Set.mem_union, Finset.mem_coe] at hv
      have hvCB : v ∉ CB := by
        rcases hv with hCA | hS
        · exact Finset.disjoint_left.1 hAB hCA
        · exact Finset.disjoint_right.1 hBS hS
      simp [patchCfg, hvCB]
    simp_rw [hterm, ← mul_sum]
  have hmCA : margin p (CB ∪ S) x = (∑ zA : ((w : CA) → X w.val), gA (patchCfg x zA)) * gB x := by
    have hdiff : An \ CA = CB ∪ S := by
      ext v
      simp only [An, mem_sdiff, mem_union]
      have h1 : v ∈ CB → v ∉ CA := fun h ↦ Finset.disjoint_right.1 hAB h
      have h2 : v ∈ S → v ∉ CA := fun h ↦ Finset.disjoint_right.1 hAS h
      tauto
    have hsub : CA ⊆ An := subset_union_left.trans subset_union_left
    rw [← hdiff, sum_margin_patch p hsub x]
    have hterm : ∀ zA : ((w : CA) → X w.val),
        margin p An (patchCfg x zA) = gA (patchCfg x zA) * gB x := by
      intro zA
      rw [hm (patchCfg x zA)]
      congr 1
      refine hgB fun v hv ↦ ?_
      simp only [Set.mem_union, Finset.mem_coe] at hv
      have hvCA : v ∉ CA := by
        rcases hv with hCB | hS
        · exact Finset.disjoint_right.1 hAB hCB
        · exact Finset.disjoint_right.1 hAS hS
      simp [patchCfg, hvCA]
    simp_rw [hterm, ← sum_mul]
  have hmS : margin p S x =
      (∑ zA : ((w : CA) → X w.val), gA (patchCfg x zA)) *
        (∑ zB : ((w : CB) → X w.val), gB (patchCfg x zB)) := by
    have hdiff : An \ (CA ∪ CB) = S := by
      ext v
      simp only [An, mem_sdiff, mem_union]
      have h1 : v ∈ S → v ∉ CA := fun h ↦ Finset.disjoint_right.1 hAS h
      have h2 : v ∈ S → v ∉ CB := fun h ↦ Finset.disjoint_right.1 hBS h
      tauto
    have hsub : CA ∪ CB ⊆ An := subset_union_left
    rw [← hdiff, sum_margin_patch p hsub x]
    let e : (((w : CA) → X w.val) × ((w : CB) → X w.val)) ≃
        ((w : (CA ∪ CB : Finset V)) → X w.val) :=
      { toFun := fun p w ↦
          if h : w.val ∈ CA then p.1 ⟨w.val, h⟩
          else p.2 ⟨w.val, (mem_union.1 w.property).resolve_left h⟩
        invFun := fun z ↦
          (fun w ↦ z ⟨w.val, mem_union_left CB w.property⟩,
           fun w ↦ z ⟨w.val, mem_union_right CA w.property⟩)
        left_inv := fun ⟨zA, zB⟩ ↦ by
          refine Prod.ext (funext fun w ↦ ?_) (funext fun w ↦ ?_)
          · simp [w.property]
          · have hnot : w.val ∉ CA := Finset.disjoint_right.1 hAB w.property
            simp [hnot]
        right_inv := fun z ↦ funext fun w ↦ by
          dsimp only
          split_ifs <;> rfl }
    rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
    have hterm : ∀ zA zB, margin p An (patchCfg x (e (zA, zB))) =
        gA (patchCfg x zA) * gB (patchCfg x zB) := by
      intro zA zB
      rw [hm (patchCfg x (e (zA, zB)))]
      congr 1
      · refine hgA fun v hv ↦ ?_
        simp only [Set.mem_union, Finset.mem_coe] at hv
        rcases hv with hCA | hS
        · simp [patchCfg, e, hCA]
        · have hvCA : v ∉ CA := Finset.disjoint_right.1 hAS hS
          have hvCB : v ∉ CB := Finset.disjoint_right.1 hBS hS
          simp [patchCfg, hvCA, hvCB]
      · refine hgB fun v hv ↦ ?_
        simp only [Set.mem_union, Finset.mem_coe] at hv
        rcases hv with hCB | hS
        · have hvCA : v ∉ CA := Finset.disjoint_right.1 hAB hCB
          simp [patchCfg, e, hCB, hvCA]
        · have hvCA : v ∉ CA := Finset.disjoint_right.1 hAS hS
          have hvCB : v ∉ CB := Finset.disjoint_right.1 hBS hS
          simp [patchCfg, hvCA, hvCB]
    simp_rw [hterm, sum_mul_sum]
  rw [hmS, hm x, hmCB, hmCA]
  ring

/-- Soundness via the **moralized ancestral graph**: if `p` factors over `G` and `A` and `B`
are separated by `S` in `moral(G[An(A ∪ B ∪ S)])`, then `A ⊥ B | S` under `p`. -/
theorem condIndep_of_isMoralSeparated {G : DAG V} {p : (∀ v, X v) → ℝ≥0}
    (hfac : FactorsOverDAG G p) {A B S : Finset V} (hm : G.IsMoralSeparated A B S) :
    CondIndep p A B S := by
  classical
  obtain ⟨f, hfsum, hp⟩ := hfac
  let An := G.ancestralClosure (A ∪ B ∪ S)
  let step : V → V → Prop := fun u v ↦ u ∉ S ∧ v ∉ S ∧ G.moralAdj An u v
  let CA : Finset V := (An \ S).filter fun v ↦ ∃ a ∈ A \ S, Relation.ReflTransGen step a v
  let CB : Finset V := (An \ S) \ CA
  have hS_sub : S ⊆ An := subset_union_right.trans (G.subset_ancestralClosure _)
  have hCA_sub : CA ⊆ An \ S := Finset.filter_subset _ _
  have hCB_sub : CB ⊆ An \ S := sdiff_subset
  have hCA_S : Disjoint CA S := disjoint_sdiff_self_left.mono_left hCA_sub
  have hCB_S : Disjoint CB S := disjoint_sdiff_self_left.mono_left hCB_sub
  have hCA_CB : Disjoint CA CB := disjoint_sdiff_self_right
  have hpart : CA ∪ CB ∪ S = An := by
    ext v
    simp only [mem_union, CB, mem_sdiff]
    by_cases hvS : v ∈ S
    · simp [hvS, hS_sub hvS]
    · by_cases hvAn : v ∈ An
      · by_cases hvCA : v ∈ CA <;> simp [hvS, hvAn, hvCA]
      · have : v ∉ CA := fun h ↦ hvAn (mem_sdiff.1 (hCA_sub h)).1
        simp [hvS, hvAn, this]
  have hA_sub_CA : A \ S ⊆ CA := by
    intro a ha
    rw [mem_sdiff] at ha
    have haAn : a ∈ An := G.subset_ancestralClosure _ (mem_union_left _ (mem_union_left _ ha.1))
    exact Finset.mem_filter.2 ⟨mem_sdiff.2 ⟨haAn, ha.2⟩, a, mem_sdiff.2 ha,
      Relation.ReflTransGen.refl⟩
  have hB_sub_CB : B \ S ⊆ CB := by
    intro b hb
    rw [mem_sdiff] at hb
    have hbAn : b ∈ An := G.subset_ancestralClosure _ (mem_union_left _ (mem_union_right _ hb.1))
    refine mem_sdiff.2 ⟨mem_sdiff.2 ⟨hbAn, hb.2⟩, fun hbCA ↦ ?_⟩
    obtain ⟨_, a, haAS, hreach⟩ := Finset.mem_filter.1 hbCA
    have haAS' := mem_sdiff.1 haAS
    have haAn : a ∈ An := G.subset_ancestralClosure _ (mem_union_left _ (mem_union_left _ haAS'.1))
    have hbS : b ∉ S := hb.2
    have hpath : ∀ {a0 : V}, a0 ∈ An → a0 ∉ S → Relation.ReflTransGen step a0 b →
        ∃ l : List V, ∃ hl : l ≠ [], l.head hl = a0 ∧ l.getLast hl = b ∧
          l.IsChain (G.moralAdj An) ∧ (∀ v ∈ l, v ∈ An ∧ v ∉ S) := by
      intro a0 ha0An ha0S hreach0
      induction hreach0 using Relation.ReflTransGen.head_induction_on with
      | refl =>
        exact ⟨[b], by simp, rfl, rfl, List.isChain_singleton _,
          fun v hv ↦ by simp only [List.mem_singleton] at hv; rw [hv]; exact ⟨hbAn, hbS⟩⟩
      | @head x y hxy hyb ih =>
        rcases hxy with ⟨hxS, hyS, hmor⟩
        have hxAn : x ∈ An := hmor.1
        have hyAn : y ∈ An := hmor.2.1
        obtain ⟨l, hl, hhead, hlast, hchain, hmem⟩ := ih hyAn hyS
        rcases l with _ | ⟨z, zs⟩
        · exact absurd rfl hl
        simp only [List.head_cons] at hhead
        have hzy : z = y := hhead
        subst hzy
        refine ⟨x :: z :: zs, by simp, rfl, by simpa using hlast,
          List.isChain_cons_cons.2 ⟨hmor, hchain⟩, fun v hv ↦ ?_⟩
        rcases List.mem_cons.1 hv with rfl | hv'
        · exact ⟨hxAn, hxS⟩
        · exact hmem v hv'
    obtain ⟨l, hl, hhead, hlast, hchain, hmem⟩ := hpath haAn haAS'.2 hreach
    rw [← hhead] at haAS'
    rw [← hlast] at hb
    exact hm l hl haAS'.1 hb.1 hchain hmem
  have hno_moral : ∀ u ∈ CA, ∀ w ∈ CB, ¬ G.moralAdj An u w := by
    intro u huCA w hwCB hmor
    obtain ⟨huDiff, a, haAS, hreach⟩ := Finset.mem_filter.1 huCA
    have huS : u ∉ S := (mem_sdiff.1 huDiff).2
    have hwDiff := mem_sdiff.1 (hCB_sub hwCB)
    have hwCA : w ∈ CA := Finset.mem_filter.2 ⟨mem_sdiff.2 hwDiff, a, haAS,
      Relation.ReflTransGen.tail hreach ⟨huS, hwDiff.2, hmor⟩⟩
    exact (mem_sdiff.1 hwCB).2 hwCA
  let AnA : Finset V := An.filter fun v ↦ (insert v (G.parents v) ∩ CA).Nonempty
  let AnB : Finset V := An \ AnA
  let gA : (∀ v, X v) → ℝ≥0 := fun y ↦ ∏ v ∈ AnA, f v (fun u ↦ y u.val) (y v)
  let gB : (∀ v, X v) → ℝ≥0 := fun y ↦ ∏ v ∈ AnB, f v (fun u ↦ y u.val) (y v)
  have hAn_anc : G.IsAncestral An := G.isAncestral_ancestralClosure _
  have hfam_sub : ∀ v ∈ An, insert v (G.parents v) ⊆ An := by
    intro v hv w hw
    rcases mem_insert.1 hw with rfl | hwpa
    · exact hv
    · exact hAn_anc v hv hwpa
  have hfam_A : ∀ v ∈ AnA, insert v (G.parents v) ⊆ CA ∪ S := by
    intro v hv w hw
    have hvAn : v ∈ An := (Finset.mem_filter.1 hv).1
    obtain ⟨u, hu⟩ := (Finset.mem_filter.1 hv).2
    rcases mem_inter.1 hu with ⟨hufam, huCA⟩
    have hwAn : w ∈ An := hfam_sub v hvAn hw
    rw [← hpart] at hwAn
    rcases mem_union.1 hwAn with hwCAB | hwS
    · rcases mem_union.1 hwCAB with hwCA | hwCB
      · exact mem_union_left _ hwCA
      · exfalso
        have huAn : u ∈ An := (mem_sdiff.1 (hCA_sub huCA)).1
        have hwAn' : w ∈ An := (mem_sdiff.1 (hCB_sub hwCB)).1
        have huw : u ≠ w := fun heq ↦ Finset.disjoint_left.1 hCA_CB huCA (heq ▸ hwCB)
        have hmor : G.moralAdj An u w := by
          refine ⟨huAn, hwAn', huw, ?_⟩
          rcases mem_insert.1 hufam with rfl | hupa <;> rcases mem_insert.1 hw with rfl | hwpa
          · exact absurd rfl huw
          · exact Or.inr (Or.inl (G.mem_parents.1 hwpa))
          · exact Or.inl (G.mem_parents.1 hupa)
          · exact Or.inr (Or.inr ⟨v, hvAn, G.mem_parents.1 hupa, G.mem_parents.1 hwpa⟩)
        exact hno_moral u huCA w hwCB hmor
    · exact mem_union_right _ hwS
  have hfam_B : ∀ v ∈ AnB, insert v (G.parents v) ⊆ CB ∪ S := by
    intro v hv w hw
    have hvAn : v ∈ An := (mem_sdiff.1 hv).1
    have hvNot : ¬ (insert v (G.parents v) ∩ CA).Nonempty := fun hne ↦
      (mem_sdiff.1 hv).2 (Finset.mem_filter.2 ⟨hvAn, hne⟩)
    have hwAn : w ∈ An := hfam_sub v hvAn hw
    rw [← hpart] at hwAn
    rcases mem_union.1 hwAn with hwCAB | hwS
    · rcases mem_union.1 hwCAB with hwCA | hwCB
      · exact False.elim (hvNot ⟨w, mem_inter.2 ⟨hw, hwCA⟩⟩)
      · exact mem_union_left _ hwCB
    · exact mem_union_right _ hwS
  have hgA : DependsOn gA (CA ∪ S : Set V) := by
    intro y1 y2 hagree
    refine prod_congr rfl fun v hv ↦ ?_
    have hvSub := hfam_A v hv
    have hv_eq : y1 v = y2 v := by
      have hv_mem := hvSub (mem_insert_self v (G.parents v))
      exact hagree v (by simpa using hv_mem)
    have hpa_eq : (fun u : G.parents v ↦ y1 u.val) = fun u : G.parents v ↦ y2 u.val := by
      ext u
      have hu_mem := hvSub (mem_insert_of_mem u.property)
      exact hagree u.val (by simpa using hu_mem)
    rw [hv_eq, hpa_eq]
  have hgB : DependsOn gB (CB ∪ S : Set V) := by
    intro y1 y2 hagree
    refine prod_congr rfl fun v hv ↦ ?_
    have hvSub := hfam_B v hv
    have hv_eq : y1 v = y2 v := by
      have hv_mem := hvSub (mem_insert_self v (G.parents v))
      exact hagree v (by simpa using hv_mem)
    have hpa_eq : (fun u : G.parents v ↦ y1 u.val) = fun u : G.parents v ↦ y2 u.val := by
      ext u
      have hu_mem := hvSub (mem_insert_of_mem u.property)
      exact hagree u.val (by simpa using hu_mem)
    rw [hv_eq, hpa_eq]
  have hm_eq : ∀ y, margin p (CA ∪ CB ∪ S) y = gA y * gB y := by
    intro y
    rw [hpart, margin_of_factorsOverDAG_ancestral hfsum hp hAn_anc y]
    have hpartAn : AnA ∪ AnB = An := union_sdiff_of_subset (Finset.filter_subset _ _)
    have hdisjAn : Disjoint AnA AnB := disjoint_sdiff_self_right
    rw [← hpartAn, Finset.prod_union hdisjAn]
  have hci_CA_CB : CondIndep p CA CB S :=
    condIndep_of_margin_ancestral_mul hCA_S hCB_S hCA_CB hgA hgB hm_eq
  exact (condIndep_sdiff_iff A B S).2 ((hci_CA_CB.mono_left hA_sub_CA).mono_right hB_sub_CB)

/-- **Theorem 17.10 — Soundness of d-Separation** (Wasserman, *All of Statistics*):
if a finite law `p` factors over a DAG `G` and `A` and `B` are d-separated by `S` in `G`, then
`A ⊥ B | S` holds under `p`. Note that soundness holds for *all* distributions factoring over
`G`; the converse completeness direction holds only under the additional assumption of
faithfulness. -/
theorem d_separation_sound {G : DAG V} {p : (∀ v, X v) → ℝ≥0}
    (hfac : FactorsOverDAG G p) {A B S : Finset V} (hdsep : G.IsDSeparated A B S) :
    CondIndep p A B S :=
  condIndep_of_isMoralSeparated hfac (G.isDSeparated_iff_isMoralSeparated.1 hdsep)

end DSeparationSound

/-! ### Skeleton, Unshielded Colliders, Markov Equivalence, and Theorem 17.13 -/

namespace DAG

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- An **unshielded collider** (immorality / v-structure) in `G`: a triple `(a, b, c)` with
`a ≠ c`, `a → b ← c`, and no edge between `a` and `c` in the skeleton of `G`. -/
def IsUnshieldedCollider (G : DAG V) (a b c : V) : Prop :=
  a ≠ c ∧ G.edge a b ∧ G.edge c b ∧ ¬ G.skeleton.Adj a c

/-- Two DAGs on `V` have the **same skeleton and unshielded colliders** if they have the same
undirected adjacencies and the same v-structures `(a, b, c)`. -/
def SameSkeletonAndUnshieldedColliders (G₁ G₂ : DAG V) : Prop :=
  (∀ u v, G₁.skeleton.Adj u v ↔ G₂.skeleton.Adj u v) ∧
    (∀ a b c, G₁.IsUnshieldedCollider a b c ↔ G₂.IsUnshieldedCollider a b c)

theorem sameSkeleton_iff {G₁ G₂ : DAG V} :
    G₁.skeleton = G₂.skeleton ↔ ∀ u v, G₁.skeleton.Adj u v ↔ G₂.skeleton.Adj u v := by
  constructor
  · intro h u v; rw [h]
  · intro h; ext u v; exact h u v

/-- Two DAGs on `V` encode the **same d-separation relations** across all finite variable sets. -/
def SameDSeparations (G₁ G₂ : DAG V) : Prop :=
  ∀ A B S : Finset V, G₁.IsDSeparated A B S ↔ G₂.IsDSeparated A B S

private theorem nodup_of_isChain_edge (G : DAG V) {d : List V} (hc : d.IsChain G.edge) :
    d.Nodup := by
  obtain ⟨rank, hrank⟩ := G.acyclic
  rw [List.isChain_iff_getElem] at hc
  have hmono : ∀ a b (_ha : a < d.length) (_hb : b < d.length), a < b → rank d[a] < rank d[b] := by
    intro a b ha hb hab
    induction b with
    | zero => omega
    | succ b ihb =>
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.1 hab) with rfl | hlt
      · exact hrank _ _ (hc a hb)
      · exact (ihb (by omega) hlt).trans (hrank _ _ (hc b hb))
  rw [List.nodup_iff_injective_getElem]
  intro i j hij
  dsimp only at hij
  rcases lt_trichotomy i.val j.val with hlt | heq | hgt
  · have hlt_r := hmono i.val j.val i.isLt j.isLt hlt
    rw [hij] at hlt_r
    exact False.elim hlt_r.false
  · exact Fin.ext heq
  · have hlt_r := hmono j.val i.val j.isLt i.isLt hgt
    rw [hij] at hlt_r
    exact False.elim hlt_r.false

open Classical in
private noncomputable def minReachDist (G : DAG V) (S : Finset V) (v : V) : ℕ :=
  if h : ∃ r : ℕ, ∃ (d : List V) (hd : d ≠ []),
      d.length = r + 1 ∧ d.IsChain G.edge ∧ d.head hd = v ∧ d.getLast hd ∈ S then
    Nat.find h
  else 0

private theorem exists_minReachChain (G : DAG V) {S : Finset V} {v : V}
    (hreach : ∃ s ∈ S, G.IsReachable v s) :
    ∃ (d : List V) (hd : d ≠ []),
      d.length = G.minReachDist S v + 1 ∧ d.IsChain G.edge ∧
        d.head hd = v ∧ d.getLast hd ∈ S ∧
        (∀ r < G.minReachDist S v, ¬ ∃ (d' : List V) (hd' : d' ≠ []),
          d'.length = r + 1 ∧ d'.IsChain G.edge ∧ d'.head hd' = v ∧ d'.getLast hd' ∈ S) := by
  classical
  have hex : ∃ r : ℕ, ∃ (d : List V) (hd : d ≠ []),
      d.length = r + 1 ∧ d.IsChain G.edge ∧ d.head hd = v ∧ d.getLast hd ∈ S := by
    obtain ⟨s, hs, hvs⟩ := hreach
    obtain ⟨d, hd, hchain, hhead, hlast⟩ := G.directedChain_of_isReachable hvs
    have hpos : 0 < d.length := List.length_pos_of_ne_nil hd
    refine ⟨d.length - 1, d, hd, by omega, hchain, hhead, ?_⟩
    rwa [hlast]
  have hdef : G.minReachDist S v = Nat.find hex := by
    dsimp only [minReachDist]
    exact dite_eq_left hex
  obtain ⟨d, hd, hlen, hchain, hhead, hlast⟩ := Nat.find_spec hex
  refine ⟨d, hd, hdef ▸ hlen, hchain, hhead, hlast, fun r hr ↦ ?_⟩
  rw [hdef] at hr
  exact Nat.find_min hex hr

open Classical in
private noncomputable def colScore (G : DAG V) (S : Finset V) (t : List V) : ℕ :=
  ∑ i ∈ Finset.range t.length,
    if _h : 0 < i ∧ i + 1 < t.length then
      if G.edge t[i - 1] t[i] ∧ G.edge t[i + 1] t[i] then G.minReachDist S t[i] else 0
    else 0

private def spliceAt {α : Type*} (t : List α) (p q : ℕ) : List α :=
  t.take (p + 1) ++ t.drop (q + 1)

private theorem spliceAt_length {α : Type*} {t : List α} {p q : ℕ}
    (hp : p < q) (hq : q < t.length) :
    (spliceAt t p q).length = p + 1 + (t.length - (q + 1)) := by
  simp [spliceAt, List.length_take_of_le (by omega : p + 1 ≤ t.length), List.length_drop]

private theorem spliceAt_ne_nil {α : Type*} {t : List α} {p q : ℕ}
    (hp : p < q) (hq : q < t.length) : spliceAt t p q ≠ [] := by
  intro h0
  have hlen := spliceAt_length hp hq
  rw [h0] at hlen
  simp only [List.length_nil] at hlen
  omega

private theorem spliceAt_getElem_left {α : Type*} {t : List α} {p q : ℕ}
    (hp : p < q) (hq : q < t.length) {a : ℕ} (ha : a ≤ p)
    (ha' : a < (spliceAt t p q).length) :
    (spliceAt t p q)[a] = t[a]'(by omega) := by
  have htake : (t.take (p + 1)).length = p + 1 := List.length_take_of_le (by omega)
  have h1 : a < (t.take (p + 1)).length := by omega
  dsimp only [spliceAt] at ha' ⊢
  rw [List.getElem_append_left h1, List.getElem_take]

private theorem spliceAt_getElem_right {α : Type*} {t : List α} {p q : ℕ}
    (hp : p < q) (hq : q < t.length) {a : ℕ} (ha1 : p + 1 ≤ a)
    (ha2 : a < (spliceAt t p q).length) :
    (spliceAt t p q)[a] = t[a + (q - p)]'(by have := spliceAt_length hp hq; omega) := by
  have hlen := spliceAt_length hp hq
  have htake : (t.take (p + 1)).length = p + 1 := List.length_take_of_le (by omega)
  have h1 : (t.take (p + 1)).length ≤ a := by omega
  dsimp only [spliceAt] at ha2 hlen ⊢
  rw [List.getElem_append_right h1, List.getElem_drop]
  exact list_getElem_congr (by omega) (by omega) (by omega)

private theorem spliceAt_nodup {α : Type*} {t : List α} {p q : ℕ}
    (hp : p < q) (_hq : q < t.length) (hnodup : t.Nodup) : (spliceAt t p q).Nodup := by
  have hsub_drop : (t.drop (q + 1)).Sublist (t.drop (p + 1)) := by
    have hsplit := (List.take_append_drop (q - p) (t.drop (p + 1))).symm
    have hdrop : (t.drop (p + 1)).drop (q - p) = t.drop (q + 1) := by
      rw [List.drop_drop]
      congr 1
      omega
    rw [hdrop] at hsplit
    rw [hsplit]
    exact List.sublist_append_right _ _
  have hsub : (spliceAt t p q).Sublist t := by
    have h1 : (t.take (p + 1) ++ t.drop (q + 1)).Sublist (t.take (p + 1) ++ t.drop (p + 1)) :=
      List.Sublist.append (List.Sublist.refl _) hsub_drop
    rwa [List.take_append_drop (p + 1) t] at h1
  exact hsub.nodup hnodup

private theorem spliceAt_head {α : Type*} {t : List α} {p q : ℕ}
    (hp : p < q) (hq : q < t.length) (ht : t ≠ []) :
    (spliceAt t p q).head (spliceAt_ne_nil hp hq) = t.head ht := by
  have hlen := spliceAt_length hp hq
  rw [List.head_eq_getElem_zero, List.head_eq_getElem_zero]
  exact spliceAt_getElem_left hp hq (Nat.zero_le p) (by omega)

private theorem spliceAt_getLast {α : Type*} {t : List α} {p q : ℕ}
    (hp : p < q) (hq : q + 1 < t.length) (ht : t ≠ []) :
    (spliceAt t p q).getLast (spliceAt_ne_nil hp (by omega)) = t.getLast ht := by
  have hlen := spliceAt_length hp (by omega : q < t.length)
  rw [List.getLast_eq_getElem, List.getLast_eq_getElem]
  rw [spliceAt_getElem_right hp (by omega) (by omega) (by omega)]
  exact list_getElem_congr (by omega) (by omega) (by omega)

private theorem spliceAt_chain_props (G : DAG V) {t : List V} {S : Finset V}
    (hact : G.IsActiveTrail S t) {p q : ℕ} (hp : p < q) (hq : q + 1 < t.length)
    (hadj : G.skeleton.Adj t[p] t[q + 1]) :
    let t' := spliceAt t p q
    ∃ hlen : t'.length = p + 1 + (t.length - (q + 1)),
      t'.IsChain G.skeleton.Adj ∧
      (∀ k (hk : k < t'.length), k < p → t'[k] ∈ S →
        ∃ (hk0 : 0 < k) (hk1 : k + 1 < t'.length),
          G.edge t'[k - 1] t'[k] ∧ G.edge t'[k + 1] t'[k]) ∧
      (∀ k (hk : k < t'.length), p + 1 < k → t'[k] ∈ S →
        ∃ (hk0 : 0 < k) (hk1 : k + 1 < t'.length),
          G.edge t'[k - 1] t'[k] ∧ G.edge t'[k + 1] t'[k]) ∧
      (∀ k (hk0 : 0 < k) (hk1 : k + 1 < t'.length), k < p →
        G.edge t'[k - 1] t'[k] → G.edge t'[k + 1] t'[k] →
          ∃ s ∈ S, G.IsReachable t'[k] s) ∧
      (∀ k (hk0 : 0 < k) (hk1 : k + 1 < t'.length), p + 1 < k →
        G.edge t'[k - 1] t'[k] → G.edge t'[k + 1] t'[k] →
          ∃ s ∈ S, G.IsReachable t'[k] s) := by
  rcases hact with ⟨_, _, hchain, hnoncol, hcol⟩
  have hchain_idx := List.isChain_iff_getElem.1 hchain
  have hq' : q < t.length := by omega
  have hlen : (spliceAt t p q).length = p + 1 + (t.length - (q + 1)) := spliceAt_length hp hq'
  refine ⟨hlen, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.isChain_iff_getElem]
    intro k hk
    by_cases hkp : k < p
    · rw [spliceAt_getElem_left hp hq' (by omega) (by omega),
        spliceAt_getElem_left hp hq' (by omega) hk]
      exact hchain_idx k (by omega)
    · by_cases hkeq : k = p
      · subst hkeq
        rw [spliceAt_getElem_left hp hq' (le_refl k) (by omega),
          spliceAt_getElem_right hp hq' (le_refl (k + 1)) hk]
        rw [list_getElem_congr (by omega) (by omega) (by omega : k + 1 + (q - k) = q + 1)]
        exact hadj
      · rw [spliceAt_getElem_right hp hq' (by omega) (by omega),
          spliceAt_getElem_right hp hq' (by omega) hk]
        rw [list_getElem_congr (by omega) (by omega) (by omega : k + 1 + (q - p) = k + (q - p) + 1)]
        exact hchain_idx (k + (q - p)) (by omega)
  · intro k hk hkp hmem
    rw [spliceAt_getElem_left hp hq' (by omega) hk] at hmem
    obtain ⟨hk0, _, he1, he2⟩ := hnoncol k (by omega) hmem
    refine ⟨hk0, by omega, ?_, ?_⟩
    · rw [spliceAt_getElem_left hp hq' (by omega) (by omega),
        spliceAt_getElem_left hp hq' (by omega) hk]; exact he1
    · rw [spliceAt_getElem_left hp hq' (by omega) (by omega),
        spliceAt_getElem_left hp hq' (by omega) hk]; exact he2
  · intro k hk hkp hmem
    rw [spliceAt_getElem_right hp hq' (by omega) hk] at hmem
    obtain ⟨_, _, he1, he2⟩ := hnoncol (k + (q - p)) (by omega) hmem
    refine ⟨by omega, by omega, ?_, ?_⟩
    · rw [spliceAt_getElem_right hp hq' (by omega) (by omega),
        spliceAt_getElem_right hp hq' (by omega) hk]
      rw [list_getElem_congr (by omega) (by omega) (by omega : k - 1 + (q - p) = k + (q - p) - 1)]
      exact he1
    · rw [spliceAt_getElem_right hp hq' (by omega) (by omega),
        spliceAt_getElem_right hp hq' (by omega) hk]
      rw [list_getElem_congr (by omega) (by omega) (by omega : k + 1 + (q - p) = k + (q - p) + 1)]
      exact he2
  · intro k hk0 hk1 hkp he1 he2
    rw [spliceAt_getElem_left hp hq' (by omega) (by omega),
      spliceAt_getElem_left hp hq' (by omega) (by omega)] at he1
    rw [spliceAt_getElem_left hp hq' (by omega) (by omega),
      spliceAt_getElem_left hp hq' (by omega) (by omega)] at he2
    rw [spliceAt_getElem_left hp hq' (by omega) (by omega)]
    exact hcol k hk0 (by omega) he1 he2
  · intro k hk0 hk1 hkp he1 he2
    rw [spliceAt_getElem_right hp hq' (by omega) (by omega),
      spliceAt_getElem_right hp hq' (by omega) (by omega)] at he1
    rw [spliceAt_getElem_right hp hq' (by omega) hk1,
      spliceAt_getElem_right hp hq' (by omega) (by omega)] at he2
    rw [list_getElem_congr (by omega) (by omega)
      (by omega : k - 1 + (q - p) = k + (q - p) - 1)] at he1
    rw [list_getElem_congr (by omega) (by omega)
      (by omega : k + 1 + (q - p) = k + (q - p) + 1)] at he2
    rw [spliceAt_getElem_right hp hq' (by omega) (by omega)]
    exact hcol (k + (q - p)) (by omega) (by omega) he1 he2

private def replaceAt {α : Type*} (t : List α) (i : ℕ) (x : α) : List α :=
  t.take i ++ [x] ++ t.drop (i + 1)

private theorem replaceAt_length {α : Type*} {t : List α} {i : ℕ} {x : α} (hi : i < t.length) :
    (replaceAt t i x).length = t.length := by
  simp [replaceAt, List.length_take_of_le (by omega : i ≤ t.length), List.length_drop]; omega

private theorem replaceAt_getElem {α : Type*} {t : List α} {i : ℕ} {x : α} (hi : i < t.length)
    {a : ℕ} (ha : a < (replaceAt t i x).length) :
    (replaceAt t i x)[a] =
      if a = i then x else t[a]'(by have := replaceAt_length (x := x) hi; omega) := by
  have htake : (t.take i).length = i := List.length_take_of_le (by omega)
  have hlen1 : (t.take i ++ [x]).length = i + 1 := by simp [htake]
  have hlen := replaceAt_length (x := x) hi
  dsimp only [replaceAt] at ha hlen ⊢
  by_cases hai : a < i
  · rw [List.getElem_append_left (by omega : a < (t.take i ++ [x]).length),
      List.getElem_append_left (by omega : a < (t.take i).length), List.getElem_take]
    simp [Nat.ne_of_lt hai]
  · by_cases ha_eq : a = i
    · subst ha_eq
      rw [List.getElem_append_left (by omega : a < (t.take a ++ [x]).length),
        List.getElem_append_right (by omega : (t.take a).length ≤ a)]
      simp [htake]
    · rw [List.getElem_append_right (by omega : (t.take i ++ [x]).length ≤ a), List.getElem_drop]
      simp only [ha_eq, ↓reduceIte]
      exact list_getElem_congr (by omega) (by omega) (by omega)

private theorem directedChain_transfer {G₁ G₂ : DAG V}
    (hskel : ∀ u v, G₁.skeleton.Adj u v ↔ G₂.skeleton.Adj u v)
    (hcol : ∀ a b c, G₁.IsUnshieldedCollider a b c ↔ G₂.IsUnshieldedCollider a b c)
    {S : Finset V} {v : V} {d : List V} (hd_ne : d ≠ [])
    (hd_len : d.length = G₁.minReachDist S v + 1) (hd_chain : d.IsChain G₁.edge)
    (hd_head : d.head hd_ne = v) (hd_last : d.getLast hd_ne ∈ S)
    (hd_min : ∀ r < G₁.minReachDist S v, ¬ ∃ (d' : List V) (hd' : d' ≠ []),
      d'.length = r + 1 ∧ d'.IsChain G₁.edge ∧ d'.head hd' = v ∧ d'.getLast hd' ∈ S)
    (h01 : ∀ (_hlt : 1 < d.length), G₂.edge v d[1]) :
    ∃ s ∈ S, G₂.IsReachable v s := by
  have hd_chain_idx := List.isChain_iff_getElem.1 hd_chain
  have hd_nodup := G₁.nodup_of_isChain_edge hd_chain
  have hd_nodup_idx := List.nodup_iff_injective_getElem.1 hd_nodup
  have hd0 : d[0] = v := by rw [← List.head_eq_getElem_zero hd_ne]; exact hd_head
  rcases Nat.eq_zero_or_pos (G₁.minReachDist S v) with hr0 | hr_pos
  · rw [hr0, zero_add] at hd_len
    have hlast_eq : d.getLast hd_ne = d[0] := by
      rw [List.getLast_eq_getElem hd_ne]
      exact list_getElem_congr (by omega) (by omega) (by omega)
    rw [hlast_eq, hd0] at hd_last
    exact ⟨v, hd_last, Relation.ReflTransGen.refl⟩
  · have hdir_g2 : ∀ q (_hq : q + 1 < d.length), G₂.edge d[q] d[q + 1] := by
      intro q
      induction q with
      | zero =>
        intro hq
        rw [hd0]
        exact h01 hq
      | succ q ihq =>
        intro hq
        have hed_prev2 : G₂.edge d[q] d[q + 1] := ihq (by omega)
        have hed_prev1 : G₁.edge d[q] d[q + 1] := hd_chain_idx q (by omega)
        have hed_cur1 : G₁.edge d[q + 1] d[q + 2] := hd_chain_idx (q + 1) hq
        have hadj_g2 : G₂.skeleton.Adj d[q + 1] d[q + 2] :=
          (hskel _ _).1 ((skeleton_adj G₁).2 (Or.inl hed_cur1))
        have hnot_skip : ¬ G₁.skeleton.Adj d[q] d[q + 2] := by
          intro hadj_s
          obtain ⟨rank₁, hrank₁⟩ := G₁.acyclic
          have hed_skip : G₁.edge d[q] d[q + 2] := by
            rcases (skeleton_adj G₁).1 hadj_s with h | h
            · exact h
            · have := hrank₁ _ _ hed_prev1; have := hrank₁ _ _ hed_cur1
              have := hrank₁ _ _ h; omega
          let d' := spliceAt d q (q + 1)
          have hq1_lt : q + 1 < d.length := by omega
          have hd'_len_eq : d'.length = G₁.minReachDist S v := by
            dsimp only [d']
            rw [spliceAt_length (by omega) hq1_lt]
            omega
          have hd'_ne : d' ≠ [] := spliceAt_ne_nil (by omega) hq1_lt
          have hd'_chain : d'.IsChain G₁.edge := by
            rw [List.isChain_iff_getElem]
            intro a ha
            have ha' : a + 1 < (spliceAt d q (q + 1)).length := ha
            have hlen_sp : (spliceAt d q (q + 1)).length = d.length - 1 := by
              rw [spliceAt_length (by omega) hq1_lt]
              omega
            dsimp only [d']
            by_cases haq : a < q
            · rw [spliceAt_getElem_left (by omega) hq1_lt (by omega) (by omega),
                spliceAt_getElem_left (by omega) hq1_lt (by omega) ha']
              exact hd_chain_idx a (by omega)
            · by_cases ha_eq : a = q
              · subst ha_eq
                rw [spliceAt_getElem_left (by omega) hq1_lt (le_refl a) (by omega),
                  spliceAt_getElem_right (by omega) hq1_lt (le_refl (a + 1)) ha']
                rw [list_getElem_congr (by omega) (by omega)
                  (by omega : a + 1 + (a + 1 - a) = a + 2)]
                exact hed_skip
              · rw [spliceAt_getElem_right (by omega) hq1_lt (by omega) (by omega),
                  spliceAt_getElem_right (by omega) hq1_lt (by omega) ha']
                rw [list_getElem_congr (by omega) (by omega)
                  (by omega : a + 1 + (q + 1 - q) = a + (q + 1 - q) + 1)]
                exact hd_chain_idx (a + (q + 1 - q)) (by omega)
          have hd'_head : d'.head hd'_ne = v := by
            rw [spliceAt_head (by omega) hq1_lt hd_ne, hd_head]
          have hd'_last : d'.getLast hd'_ne ∈ S := by
            rw [spliceAt_getLast (by omega) hq hd_ne]
            exact hd_last
          exact hd_min (G₁.minReachDist S v - 1) (by omega)
            ⟨d', hd'_ne, by omega, hd'_chain, hd'_head, hd'_last⟩
        have hnot_skip2 : ¬ G₂.skeleton.Adj d[q] d[q + 2] :=
          fun h ↦ hnot_skip ((hskel _ _).2 h)
        have hne : d[q] ≠ d[q + 2] := by
          intro heq
          have hfin : (⟨q, by omega⟩ : Fin d.length) = ⟨q + 2, by omega⟩ := hd_nodup_idx heq
          have hval : q = q + 2 := congrArg Fin.val hfin
          omega
        have hnot_uc1 : ¬ G₁.IsUnshieldedCollider d[q] d[q + 1] d[q + 2] := fun h ↦
          G₁.asymm hed_cur1 h.2.2.1
        have hnot_uc2 : ¬ G₂.IsUnshieldedCollider d[q] d[q + 1] d[q + 2] := fun h ↦
          hnot_uc1 ((hcol _ _ _).2 h)
        rcases (skeleton_adj G₂).1 hadj_g2 with h | h
        · exact h
        · exact absurd ⟨hne, hed_prev2, h, hnot_skip2⟩ hnot_uc2
    have hreach_d : ∀ q (_hq : q < d.length), G₂.IsReachable v d[q] := by
      intro q hq
      induction q with
      | zero => rw [hd0]; exact Relation.ReflTransGen.refl
      | succ q ihq => exact Relation.ReflTransGen.tail (ihq (by omega)) (hdir_g2 q hq)
    refine ⟨d.getLast hd_ne, hd_last, ?_⟩
    rw [List.getLast_eq_getElem hd_ne]
    exact hreach_d (d.length - 1) (by omega)

private theorem activeTrail_hd1_not_in_t {G₁ : DAG V} {A B S : Finset V}
    {t : List V} (ht : t ≠ []) (hhead : t.head ht ∈ A) (hlast : t.getLast ht ∈ B)
    (hact : G₁.IsActiveTrail S t)
    (hmin_len : ∀ (t' : List V) (ht' : t' ≠ []),
      t'.length < t.length → t'.head ht' ∈ A → t'.getLast ht' ∈ B → ¬ G₁.IsActiveTrail S t')
    {i : ℕ} (_h0 : 0 < i) (h1 : i + 1 < t.length)
    (he1 : G₁.edge t[i - 1] t[i]) (he2 : G₁.edge t[i + 1] t[i])
    {d1 : V} (hed_d01 : G₁.edge t[i] d1) (hedL : G₁.edge t[i - 1] d1) (hedR : G₁.edge t[i + 1] d1)
    (hreach_d1 : ∃ s ∈ S, G₁.IsReachable d1 s) :
    d1 ∉ t := by
  have hact_saved := hact
  rcases hact with ⟨hnodup, _, _, hnoncol1, hcol1⟩
  obtain ⟨rank₁, hrank₁⟩ := G₁.acyclic
  intro hmem
  obtain ⟨k, hk, htk⟩ := List.mem_iff_getElem.1 hmem
  by_cases hk_lt : k < i - 1
  · let t'' := spliceAt t k i
    have hadj_ki : G₁.skeleton.Adj t[k] t[i + 1] := by
      rw [htk]
      exact (skeleton_adj G₁).2 (Or.inr hedR)
    obtain ⟨ht''_len, ht''_chain, hl1, hr1, hl2, hr2⟩ :=
      G₁.spliceAt_chain_props hact_saved (by omega : k < i) h1 hadj_ki
    have ht''_len_eq : t''.length = t.length - (i - k) := by
      dsimp only [t'']
      rw [ht''_len]
      omega
    have ht''_ne : t'' ≠ [] := spliceAt_ne_nil (by omega) (by omega)
    have ht''_nodup : t''.Nodup := spliceAt_nodup (by omega) (by omega) hnodup
    have ht''_head : t''.head ht''_ne = t.head ht := spliceAt_head (by omega) (by omega) ht
    have ht''_last : t''.getLast ht''_ne = t.getLast ht := spliceAt_getLast (by omega) h1 ht
    have hnotS_next : t[i + 1] ∉ S := by
      intro hmem'
      obtain ⟨_, _, he_rev, _⟩ := hnoncol1 (i + 1) (by omega) hmem'
      rw [list_getElem_congr (by omega) (by omega) (by omega : i + 1 - 1 = i)] at he_rev
      exact G₁.asymm he2 he_rev
    have ht''_act : G₁.IsActiveTrail S t'' := by
      refine ⟨ht''_nodup, ht''_ne, ht''_chain, ?_, ?_⟩
      · intro a ha hmem'
        rcases lt_trichotomy a k with hlt | heq | hgt
        · exact hl1 a ha hlt hmem'
        · subst heq
          rw [spliceAt_getElem_left (by omega) (by omega) (le_refl a) ha] at hmem'
          obtain ⟨ha0, _, hea1, _⟩ := hnoncol1 a (by omega) hmem'
          refine ⟨ha0, by omega, ?_, ?_⟩
          · rw [spliceAt_getElem_left (by omega) (by omega) (by omega) (by omega),
              spliceAt_getElem_left (by omega) (by omega) (le_refl a) ha]
            exact hea1
          · rw [spliceAt_getElem_right (by omega) (by omega) (le_refl (a + 1)) (by omega),
              spliceAt_getElem_left (by omega) (by omega) (le_refl a) ha]
            rw [list_getElem_congr (by omega) (by omega) (by omega : a + 1 + (i - a) = i + 1),
              htk]
            exact hedR
        · rcases eq_or_lt_of_le (by omega : k + 1 ≤ a) with ha1 | ha_gt
          · rw [spliceAt_getElem_right (by omega) (by omega) (by omega) ha,
              list_getElem_congr (by omega) (by omega)
                (by omega : a + (i - k) = i + 1)] at hmem'
            exact absurd hmem' hnotS_next
          · exact hr1 a ha ha_gt hmem'
      · intro a ha0 ha1 hea1 hea2
        rcases lt_trichotomy a k with hlt | heq | hgt
        · exact hl2 a ha0 ha1 hlt hea1 hea2
        · subst heq
          rw [spliceAt_getElem_left (by omega) (by omega) (le_refl a) (by omega), htk]
          exact hreach_d1
        · rcases eq_or_lt_of_le (by omega : k + 1 ≤ a) with ha1' | ha_gt
          · rw [spliceAt_getElem_right (by omega) (by omega) (by omega) (by omega),
              list_getElem_congr (by omega) (by omega) (by omega : a + (i - k) = i + 1)]
            obtain ⟨s, hs, hrs⟩ := hreach_d1
            exact ⟨s, hs, Relation.ReflTransGen.head hedR hrs⟩
          · exact hr2 a ha0 ha1 ha_gt hea1 hea2
    exact hmin_len t'' ht''_ne (by omega) (ht''_head ▸ hhead) (ht''_last ▸ hlast) ht''_act
  · by_cases hk_le : k ≤ i + 1
    · have hk_range : k = i - 1 ∨ k = i ∨ k = i + 1 := by omega
      rcases hk_range with hk_eq | hk_eq | hk_eq
      · have htk' : t[i - 1] = d1 :=
          (list_getElem_congr (by omega) (by omega) hk_eq.symm).trans htk
        have h1r := hrank₁ _ _ he1
        have h2r := hrank₁ _ _ hed_d01
        rw [← htk'] at h2r
        omega
      · have htk' : t[i] = d1 :=
          (list_getElem_congr (by omega) (by omega) hk_eq.symm).trans htk
        rw [← htk'] at hed_d01
        exact G₁.irrefl t[i] hed_d01
      · have htk' : t[i + 1] = d1 :=
          (list_getElem_congr (by omega) (by omega) hk_eq.symm).trans htk
        have h1r := hrank₁ _ _ he2
        have h2r := hrank₁ _ _ hed_d01
        rw [← htk'] at h2r
        omega
    · have hk_gt : i + 1 < k := by omega
      let t'' := spliceAt t (i - 1) (k - 1)
      have hadj_ik : G₁.skeleton.Adj t[i - 1] t[k - 1 + 1] := by
        rw [list_getElem_congr (by omega) (by omega) (by omega : k - 1 + 1 = k), htk]
        exact (skeleton_adj G₁).2 (Or.inl hedL)
      obtain ⟨ht''_len, ht''_chain, hl1, hr1, hl2, hr2⟩ :=
        G₁.spliceAt_chain_props hact_saved (by omega : i - 1 < k - 1) (by omega) hadj_ik
      have ht''_len_eq : t''.length = t.length - (k - i) := by
        dsimp only [t'']
        rw [ht''_len]
        omega
      have ht''_ne : t'' ≠ [] := spliceAt_ne_nil (by omega) (by omega)
      have ht''_nodup : t''.Nodup := spliceAt_nodup (by omega) (by omega) hnodup
      have ht''_head : t''.head ht''_ne = t.head ht := spliceAt_head (by omega) (by omega) ht
      have ht''_last : t''.getLast ht''_ne = t.getLast ht :=
        spliceAt_getLast (by omega) (by omega) ht
      have hnotS_prev : t[i - 1] ∉ S := by
        intro hmem'
        obtain ⟨_, _, _, he_rev⟩ := hnoncol1 (i - 1) (by omega) hmem'
        rw [list_getElem_congr (by omega) (by omega) (by omega : i - 1 + 1 = i)] at he_rev
        exact G₁.asymm he1 he_rev
      have ht''_act : G₁.IsActiveTrail S t'' := by
        refine ⟨ht''_nodup, ht''_ne, ht''_chain, ?_, ?_⟩
        · intro a ha hmem'
          rcases lt_trichotomy a (i - 1) with hlt | heq | hgt
          · exact hl1 a ha hlt hmem'
          · rw [spliceAt_getElem_left (by omega) (by omega) (le_of_eq heq) ha,
              list_getElem_congr (by omega) (by omega) heq] at hmem'
            exact absurd hmem' hnotS_prev
          · rcases eq_or_lt_of_le (by omega : i ≤ a) with hia | ha_gt
            · rw [spliceAt_getElem_right (by omega) (by omega) (by omega) ha,
                list_getElem_congr (by omega) (by omega)
                  (by omega : a + (k - 1 - (i - 1)) = k)] at hmem'
              obtain ⟨_, _, _, hek2⟩ := hnoncol1 k (by omega) hmem'
              refine ⟨by omega, by omega, ?_, ?_⟩
              · rw [spliceAt_getElem_left (by omega) (by omega) (by omega : a - 1 ≤ i - 1)
                    (by omega),
                  spliceAt_getElem_right (by omega) (by omega) (by omega) (by omega)]
                rw [list_getElem_congr (by omega) (by omega) (by omega : a - 1 = i - 1),
                  list_getElem_congr (by omega) (by omega)
                    (by omega : a + (k - 1 - (i - 1)) = k), htk]
                exact hedL
              · rw [spliceAt_getElem_right (by omega) (by omega) (by omega) (by omega),
                  spliceAt_getElem_right (by omega) (by omega) (by omega) (by omega)]
                rw [list_getElem_congr (by omega) (by omega)
                  (by omega : a + 1 + (k - 1 - (i - 1)) = k + 1)]
                rw [list_getElem_congr (by omega) (by omega)
                  (by omega : a + (k - 1 - (i - 1)) = k)]
                exact hek2
            · exact hr1 a ha (by omega) hmem'
        · intro a ha0 ha1 hea1 hea2
          rcases lt_trichotomy a (i - 1) with hlt | heq | hgt
          · exact hl2 a ha0 ha1 hlt hea1 hea2
          · subst heq
            rw [spliceAt_getElem_left (by omega) (by omega) le_rfl (by omega)]
            obtain ⟨s, hs, hrs⟩ := hreach_d1
            exact ⟨s, hs, Relation.ReflTransGen.head hedL hrs⟩
          · rcases eq_or_lt_of_le (by omega : i ≤ a) with hia | ha_gt
            · rw [spliceAt_getElem_right (by omega) (by omega) (by omega) (by omega),
                list_getElem_congr (by omega) (by omega)
                  (by omega : a + (k - 1 - (i - 1)) = k), htk]
              exact hreach_d1
            · exact hr2 a ha0 ha1 (by omega) hea1 hea2
      exact hmin_len t'' ht''_ne (by omega) (ht''_head ▸ hhead) (ht''_last ▸ hlast) ht''_act

private theorem activeTrail_collider_reach {G₁ G₂ : DAG V}
    (hskel : ∀ u v, G₁.skeleton.Adj u v ↔ G₂.skeleton.Adj u v)
    (hcol : ∀ a b c, G₁.IsUnshieldedCollider a b c ↔ G₂.IsUnshieldedCollider a b c)
    {A B S : Finset V} {t : List V} (ht : t ≠ []) (hhead : t.head ht ∈ A)
    (hlast : t.getLast ht ∈ B) (hact : G₁.IsActiveTrail S t)
    (hmin_len : ∀ (t' : List V) (ht' : t' ≠ []),
      t'.length < t.length → t'.head ht' ∈ A → t'.getLast ht' ∈ B → ¬ G₁.IsActiveTrail S t')
    (hmin_score : ∀ (t' : List V) (ht' : t' ≠ []),
      t'.length = t.length → t'.head ht' ∈ A → t'.getLast ht' ∈ B →
        G₁.IsActiveTrail S t' → ¬ G₁.colScore S t' < G₁.colScore S t)
    (hcol_fwd : ∀ (j : ℕ) (_h0 : 0 < j) (_h1 : j + 1 < t.length),
      G₁.edge t[j - 1] t[j] → G₁.edge t[j + 1] t[j] →
        G₂.edge t[j - 1] t[j] ∧ G₂.edge t[j + 1] t[j])
    {i : ℕ} (h0 : 0 < i) (h1 : i + 1 < t.length)
    (he1 : G₁.edge t[i - 1] t[i]) (he2 : G₁.edge t[i + 1] t[i]) :
    ∃ s ∈ S, G₂.IsReachable t[i] s := by
  have hact_saved := hact
  rcases hact with ⟨hnodup, _, hchain1, hnoncol1, hcol1⟩
  have hchain1_idx := List.isChain_iff_getElem.1 hchain1
  have hnodup_idx := List.nodup_iff_injective_getElem.1 hnodup
  obtain ⟨d, hd_ne, hd_len, hd_chain, hd_head, hd_last, hd_min⟩ :=
    G₁.exists_minReachChain (hcol1 i h0 h1 he1 he2)
  have hd_chain_idx := List.isChain_iff_getElem.1 hd_chain
  have hd0 : d[0] = t[i] := by rw [← List.head_eq_getElem_zero hd_ne]; exact hd_head
  refine G₁.directedChain_transfer hskel hcol hd_ne hd_len hd_chain hd_head hd_last hd_min ?_
  intro hd1_len
  have hed_d01 : G₁.edge t[i] d[1] := by rw [← hd0]; exact hd_chain_idx 0 hd1_len
  have hcol_g2 := hcol_fwd i h0 h1 he1 he2
  have hnot_both : ¬ (G₁.skeleton.Adj t[i - 1] d[1] ∧ G₁.skeleton.Adj t[i + 1] d[1]) := by
    rintro ⟨hadjL, hadjR⟩
    obtain ⟨rank₁, hrank₁⟩ := G₁.acyclic
    have hedL : G₁.edge t[i - 1] d[1] := by
      rcases (skeleton_adj G₁).1 hadjL with h | h
      · exact h
      · have := hrank₁ _ _ he1; have := hrank₁ _ _ hed_d01; have := hrank₁ _ _ h; omega
    have hedR : G₁.edge t[i + 1] d[1] := by
      rcases (skeleton_adj G₁).1 hadjR with h | h
      · exact h
      · have := hrank₁ _ _ he2; have := hrank₁ _ _ hed_d01; have := hrank₁ _ _ h; omega
    have hreach_d1 : ∃ s ∈ S, G₁.IsReachable d[1] s := by
      refine ⟨d.getLast hd_ne, hd_last, ?_⟩
      rw [List.getLast_eq_getElem hd_ne]
      have htail : ∀ q (_hq1 : 1 ≤ q) (_hq2 : q < d.length), G₁.IsReachable d[1] d[q] := by
        intro q hq1 hq2
        induction q with
        | zero => omega
        | succ q ihq =>
          rcases eq_or_lt_of_le hq1 with hq1' | hq1'
          · have hq0 : q = 0 := by omega
            subst hq0
            exact Relation.ReflTransGen.refl
          · exact Relation.ReflTransGen.tail (ihq (by omega) (by omega)) (hd_chain_idx q hq2)
      exact htail (d.length - 1) (by omega) (by omega)
    have hd1_not_in_t : d[1] ∉ t :=
      G₁.activeTrail_hd1_not_in_t ht hhead hlast hact_saved hmin_len h0 h1 he1 he2 hed_d01 hedL
        hedR hreach_d1
    let t_rep := replaceAt t i d[1]
    have htrep_len : t_rep.length = t.length := replaceAt_length (by omega)
    have htrep_ne : t_rep ≠ [] := by
      intro h0'
      have : t_rep.length = 0 := by simp [h0']
      omega
    have htrep_get : ∀ a (ha : a < t_rep.length),
        t_rep[a] = if a = i then d[1] else t[a]'(by omega) :=
      fun a ha ↦ replaceAt_getElem (by omega) ha
    have htrep_nodup : t_rep.Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro a b hab
      dsimp only at hab
      rw [htrep_get a.val a.isLt, htrep_get b.val b.isLt] at hab
      apply Fin.ext
      split_ifs at hab with ha_i hb_i hb_i
      · exact ha_i.trans hb_i.symm
      · exact False.elim (hd1_not_in_t (hab ▸ List.getElem_mem (by omega)))
      · exact False.elim (hd1_not_in_t (hab.symm ▸ List.getElem_mem (by omega)))
      · have hfin : (⟨a.val, by omega⟩ : Fin t.length) = ⟨b.val, by omega⟩ := hnodup_idx hab
        exact Fin.mk.inj hfin
    have htrep_chain : t_rep.IsChain G₁.skeleton.Adj := by
      rw [List.isChain_iff_getElem]
      intro a ha
      rw [htrep_get a (by omega), htrep_get (a + 1) ha]
      split_ifs with h1a h2a h2a
      · omega
      · subst h1a; exact (skeleton_adj G₁).2 (Or.inr hedR)
      · rw [list_getElem_congr (by omega) (by omega) (by omega : a = i - 1)]
        exact (skeleton_adj G₁).2 (Or.inl hedL)
      · exact hchain1_idx a (by omega)
    have htrep_edge_left : ∀ j (hj0 : 0 < j) (hj1 : j + 1 < t.length), j ≠ i →
        (G₁.edge (t_rep[j - 1]'(by omega)) (t_rep[j]'(by omega)) ↔
          G₁.edge t[j - 1] t[j]) := by
      intro j hj0 hj1 hji
      rw [htrep_get (j - 1) (by omega), htrep_get j (by omega)]
      by_cases hj1i : j - 1 = i
      · have hji1 : j = i + 1 := by omega
        subst hji1
        simp only [hj1i, ↓reduceIte, hji]
        constructor
        · intro h; exact absurd h (G₁.asymm hedR)
        · intro h; exact absurd h (G₁.asymm he2)
      · simp [hj1i, hji]
    have htrep_edge_right : ∀ j (hj0 : 0 < j) (hj1 : j + 1 < t.length), j ≠ i →
        (G₁.edge (t_rep[j + 1]'(by omega)) (t_rep[j]'(by omega)) ↔
          G₁.edge t[j + 1] t[j]) := by
      intro j hj0 hj1 hji
      rw [htrep_get (j + 1) (by omega), htrep_get j (by omega)]
      by_cases hj1i : j + 1 = i
      · simp only [hj1i, ↓reduceIte, hji]
        constructor
        · intro h
          rw [list_getElem_congr (by omega) (by omega) (by omega : j = i - 1)] at h
          exact absurd h (G₁.asymm hedL)
        · intro h
          rw [list_getElem_congr (by omega) (by omega) (by omega : j = i - 1)] at h
          exact absurd h (G₁.asymm he1)
      · simp [hj1i, hji]
    have htrep_act : G₁.IsActiveTrail S t_rep := by
      refine ⟨htrep_nodup, htrep_ne, htrep_chain, ?_, ?_⟩
      · intro j hj hmem
        rw [htrep_get j hj] at hmem
        by_cases hji : j = i
        · subst hji
          refine ⟨h0, by omega, ?_, ?_⟩
          · rw [htrep_get (j - 1) (by omega), htrep_get j (by omega)]
            have hne1 : j - 1 ≠ j := by omega
            simp only [hne1, ↓reduceIte, hedL]
          · rw [htrep_get (j + 1) (by omega), htrep_get j (by omega)]
            have hne2 : j + 1 ≠ j := by omega
            simp only [hne2, ↓reduceIte, hedR]
        · simp only [hji, ↓reduceIte] at hmem
          obtain ⟨hj0, hj1, hej1, hej2⟩ := hnoncol1 j (by omega) hmem
          refine ⟨hj0, by omega, ?_, ?_⟩
          · exact (htrep_edge_left j hj0 hj1 hji).2 hej1
          · exact (htrep_edge_right j hj0 hj1 hji).2 hej2
      · intro j hj0 hj1 hej1 hej2
        by_cases hji : j = i
        · subst hji
          rw [htrep_get j (by omega)]
          simpa using hreach_d1
        · have hej1' := (htrep_edge_left j hj0 (by omega) hji).1 hej1
          have hej2' := (htrep_edge_right j hj0 (by omega) hji).1 hej2
          rw [htrep_get j (by omega)]
          simp only [hji, ↓reduceIte]
          exact hcol1 j hj0 (by omega) hej1' hej2'
    have htrep_head : t_rep.head htrep_ne = t.head ht := by
      rw [List.head_eq_getElem_zero, List.head_eq_getElem_zero, htrep_get 0 (by omega)]
      have h0' : (0 : ℕ) ≠ i := h0.ne'.symm
      simp only [h0', ↓reduceIte]
    have htrep_last : t_rep.getLast htrep_ne = t.getLast ht := by
      rw [List.getLast_eq_getElem, List.getLast_eq_getElem,
        htrep_get (t_rep.length - 1) (by omega)]
      have hne_i : t_rep.length - 1 ≠ i := by omega
      simp only [hne_i, ↓reduceIte]
      exact list_getElem_congr (by omega) (by omega) (by omega)
    have hdist_lt : G₁.minReachDist S d[1] < G₁.minReachDist S t[i] := by
      by_contra hge
      have hle : G₁.minReachDist S t[i] ≤ G₁.minReachDist S d[1] := Nat.le_of_not_lt hge
      let d_tail := d.tail
      have hdt_ne : d_tail ≠ [] := by
        intro h0'
        have : d_tail.length = 0 := by simp [h0']
        simp [d_tail] at this
        omega
      have hdt_len : d_tail.length = (G₁.minReachDist S t[i] - 1) + 1 := by
        simp [d_tail, List.length_tail]; omega
      have hdt_chain : d_tail.IsChain G₁.edge := by
        rcases d with _ | ⟨d0, ds⟩
        · exact absurd rfl hd_ne
        · exact (List.isChain_cons.1 hd_chain).2
      have hdt_head : d_tail.head hdt_ne = d[1] := by
        rcases d with _ | ⟨d0, _ | ⟨d1, ds⟩⟩
        · exact absurd rfl hd_ne
        · simp at hd_len; omega
        · rfl
      have hdt_last : d_tail.getLast hdt_ne ∈ S := by
        rcases d with _ | ⟨d0, _ | ⟨d1, ds⟩⟩
        · exact absurd rfl hd_ne
        · simp at hd_len; omega
        · simpa [d_tail] using hd_last
      obtain ⟨_, _, _, _, _, _, hdt_min⟩ := G₁.exists_minReachChain hreach_d1
      exact hdt_min (G₁.minReachDist S t[i] - 1) (by omega)
        ⟨d_tail, hdt_ne, hdt_len, hdt_chain, hdt_head, hdt_last⟩
    have hscore_lt : G₁.colScore S t_rep < G₁.colScore S t := by
      dsimp only [colScore]
      have hrange : Finset.range t_rep.length = Finset.range t.length :=
        congrArg Finset.range htrep_len
      rw [hrange]
      refine Finset.sum_lt_sum ?_ ?_
      · intro j hj
        rw [Finset.mem_range] at hj
        by_cases hj_int : 0 < j ∧ j + 1 < t.length
        · rw [dite_eq_left_of_eq_true
              (eq_true (⟨hj_int.1, by omega⟩ : 0 < j ∧ j + 1 < t_rep.length)),
            dite_eq_left_of_eq_true (eq_true hj_int)]
          split_ifs with hc_rep hc_t
          · by_cases hji : j = i
            · subst hji
              rw [htrep_get j (by omega)]
              simp only [↓reduceIte]
              exact hdist_lt.le
            · rw [htrep_get j (by omega)]
              simp only [hji, ↓reduceIte, le_rfl]
          · exfalso
            by_cases hji : j = i
            · subst hji; exact hc_t ⟨he1, he2⟩
            · exact hc_t ⟨(htrep_edge_left j hj_int.1 hj_int.2 hji).1 hc_rep.1,
                (htrep_edge_right j hj_int.1 hj_int.2 hji).1 hc_rep.2⟩
          · exact Nat.zero_le _
          · exact le_rfl
        · rw [dite_eq_right_of_eq_false
              (eq_false (by omega : ¬ (0 < j ∧ j + 1 < t_rep.length))),
            dite_eq_right_of_eq_false (eq_false hj_int)]
      · refine ⟨i, Finset.mem_range.2 (by omega), ?_⟩
        have hi_rep : 0 < i ∧ i + 1 < t_rep.length := ⟨h0, by omega⟩
        have hi_t : 0 < i ∧ i + 1 < t.length := ⟨h0, h1⟩
        have hc_t : G₁.edge t[i - 1] t[i] ∧ G₁.edge t[i + 1] t[i] := ⟨he1, he2⟩
        have hc_rep : G₁.edge (t_rep[i - 1]'(by omega)) (t_rep[i]'(by omega)) ∧
            G₁.edge (t_rep[i + 1]'(by omega)) (t_rep[i]'(by omega)) := by
          rw [htrep_get (i - 1) (by omega), htrep_get i (by omega), htrep_get (i + 1) (by omega)]
          have hne1 : i - 1 ≠ i := by omega
          have hne2 : i + 1 ≠ i := by omega
          simp only [hne1, hne2, ↓reduceIte, hedL, hedR, and_self]
        rw [dite_eq_left_of_eq_true (eq_true hi_rep), dite_eq_left_of_eq_true (eq_true hi_t)]
        rw [ite_eq_left_of_eq_true _ _ (eq_true hc_rep),
          ite_eq_left_of_eq_true _ _ (eq_true hc_t)]
        rw [htrep_get i (by omega)]
        simp only [↓reduceIte]
        exact hdist_lt
    exact hmin_score t_rep htrep_ne htrep_len (htrep_head ▸ hhead) (htrep_last ▸ hlast)
      htrep_act hscore_lt
  have hadj_g2 : G₂.skeleton.Adj t[i] d[1] :=
    (hskel _ _).1 ((skeleton_adj G₁).2 (Or.inl hed_d01))
  rcases not_and_or.1 hnot_both with hnotL | hnotR
  · have hnotL2 : ¬ G₂.skeleton.Adj t[i - 1] d[1] := fun h ↦ hnotL ((hskel _ _).2 h)
    have hne : t[i - 1] ≠ d[1] := by
      intro heq
      obtain ⟨rank₁, hrank₁⟩ := G₁.acyclic
      have h1r := hrank₁ _ _ he1
      have h2r := hrank₁ _ _ hed_d01
      rw [heq] at h1r
      omega
    have hnot_uc1 : ¬ G₁.IsUnshieldedCollider t[i - 1] t[i] d[1] := fun h ↦
      G₁.asymm hed_d01 h.2.2.1
    have hnot_uc2 : ¬ G₂.IsUnshieldedCollider t[i - 1] t[i] d[1] := fun h ↦
      hnot_uc1 ((hcol _ _ _).2 h)
    rcases (skeleton_adj G₂).1 hadj_g2 with h | h
    · exact h
    · exact absurd ⟨hne, hcol_g2.1, h, hnotL2⟩ hnot_uc2
  · have hnotR2 : ¬ G₂.skeleton.Adj t[i + 1] d[1] := fun h ↦ hnotR ((hskel _ _).2 h)
    have hne : t[i + 1] ≠ d[1] := by
      intro heq
      obtain ⟨rank₁, hrank₁⟩ := G₁.acyclic
      have h1r := hrank₁ _ _ he2
      have h2r := hrank₁ _ _ hed_d01
      rw [heq] at h1r
      omega
    have hnot_uc1 : ¬ G₁.IsUnshieldedCollider t[i + 1] t[i] d[1] := fun h ↦
      G₁.asymm hed_d01 h.2.2.1
    have hnot_uc2 : ¬ G₂.IsUnshieldedCollider t[i + 1] t[i] d[1] := fun h ↦
      hnot_uc1 ((hcol _ _ _).2 h)
    rcases (skeleton_adj G₂).1 hadj_g2 with h | h
    · exact h
    · exact absurd ⟨hne, hcol_g2.2, h, hnotR2⟩ hnot_uc2

private theorem activeTrail_transfer_aux {G₁ G₂ : DAG V}
    (hskel : ∀ u v, G₁.skeleton.Adj u v ↔ G₂.skeleton.Adj u v)
    (hcol : ∀ a b c, G₁.IsUnshieldedCollider a b c ↔ G₂.IsUnshieldedCollider a b c)
    {A B S : Finset V} (hnot : ¬ G₁.IsDSeparated A B S) :
    ¬ G₂.IsDSeparated A B S := by
  classical
  have hex_len : ∃ n : ℕ, ∃ (t : List V) (ht : t ≠ []),
      t.length = n ∧ t.head ht ∈ A ∧ t.getLast ht ∈ B ∧ G₁.IsActiveTrail S t := by
    by_contra hnone
    apply hnot
    intro t ht hhead hlast hact
    exact hnone ⟨t.length, t, ht, rfl, hhead, hlast, hact⟩
  let m := Nat.find hex_len
  have hex_score : ∃ c : ℕ, ∃ (t : List V) (ht : t ≠ []),
      t.length = m ∧ t.head ht ∈ A ∧ t.getLast ht ∈ B ∧ G₁.IsActiveTrail S t ∧
        G₁.colScore S t = c := by
    obtain ⟨t, ht, hlen, hhead, hlast, hact⟩ := Nat.find_spec hex_len
    exact ⟨G₁.colScore S t, t, ht, hlen, hhead, hlast, hact, rfl⟩
  obtain ⟨t, ht, hlen, hhead, hlast, hact, hscore⟩ := Nat.find_spec hex_score
  have hmin_len : ∀ (t' : List V) (ht' : t' ≠ []),
      t'.length < t.length → t'.head ht' ∈ A → t'.getLast ht' ∈ B →
        ¬ G₁.IsActiveTrail S t' := by
    intro t' ht' hlt hhead' hlast' hact'
    rw [hlen] at hlt
    exact Nat.find_min hex_len hlt ⟨t', ht', rfl, hhead', hlast', hact'⟩
  have hmin_score : ∀ (t' : List V) (ht' : t' ≠ []),
      t'.length = t.length → t'.head ht' ∈ A → t'.getLast ht' ∈ B →
        G₁.IsActiveTrail S t' → ¬ G₁.colScore S t' < G₁.colScore S t := by
    intro t' ht' hlen' hhead' hlast' hact' hlt
    rw [hscore] at hlt
    exact Nat.find_min hex_score hlt ⟨t', ht', hlen'.trans hlen, hhead', hlast', hact', rfl⟩
  have hact_saved := hact
  rcases hact with ⟨hnodup, _, hchain1, hnoncol1, hcol1⟩
  have hchain1_idx := List.isChain_iff_getElem.1 hchain1
  have hnodup_idx := List.nodup_iff_injective_getElem.1 hnodup
  -- Step 1: Every collider in `t` under `G₁` is unshielded, hence a collider under `G₂`.
  have hcol_fwd : ∀ (i : ℕ) (_h0 : 0 < i) (_h1 : i + 1 < t.length),
      G₁.edge t[i - 1] t[i] → G₁.edge t[i + 1] t[i] →
        G₂.edge t[i - 1] t[i] ∧ G₂.edge t[i + 1] t[i] := by
    intro i h0 h1 he1 he2
    have hnot_adj : ¬ G₁.skeleton.Adj t[i - 1] t[i + 1] := by
      intro hadj
      let t' := spliceAt t (i - 1) i
      obtain ⟨ht'_len, ht'_chain, hl1, hr1, hl2, hr2⟩ :=
        G₁.spliceAt_chain_props hact_saved (by omega : i - 1 < i) h1 hadj
      have ht'_len_eq : t'.length = t.length - 1 := by
        dsimp only [t']
        rw [ht'_len]
        omega
      have ht'_ne : t' ≠ [] := spliceAt_ne_nil (by omega) (by omega)
      have ht'_nodup : t'.Nodup := spliceAt_nodup (by omega) (by omega) hnodup
      have ht'_head : t'.head ht'_ne = t.head ht := spliceAt_head (by omega) (by omega) ht
      have ht'_last : t'.getLast ht'_ne = t.getLast ht := spliceAt_getLast (by omega) h1 ht
      obtain ⟨s, hs, hreach_s⟩ := hcol1 i h0 h1 he1 he2
      have hnotS_prev : t[i - 1] ∉ S := by
        intro hmem
        obtain ⟨_, _, _, he_rev⟩ := hnoncol1 (i - 1) (by omega) hmem
        rw [list_getElem_congr (by omega) (by omega) (by omega : i - 1 + 1 = i)] at he_rev
        exact G₁.asymm he1 he_rev
      have hnotS_next : t[i + 1] ∉ S := by
        intro hmem
        obtain ⟨_, _, he_rev, _⟩ := hnoncol1 (i + 1) (by omega) hmem
        rw [list_getElem_congr (by omega) (by omega) (by omega : i + 1 - 1 = i)] at he_rev
        exact G₁.asymm he2 he_rev
      have hact' : G₁.IsActiveTrail S t' := by
        refine ⟨ht'_nodup, ht'_ne, ht'_chain, ?_, ?_⟩
        · intro k hk hmem
          rcases lt_trichotomy k (i - 1) with hlt | heq | hgt
          · exact hl1 k hk hlt hmem
          · rw [spliceAt_getElem_left (by omega) (by omega) (le_of_eq heq) hk,
              list_getElem_congr (by omega) (by omega) heq] at hmem
            exact absurd hmem hnotS_prev
          · rcases eq_or_lt_of_le (by omega : i ≤ k) with hki | hkgt
            · rw [spliceAt_getElem_right (by omega) (by omega) (by omega) hk,
                list_getElem_congr (by omega) (by omega)
                  (by omega : k + (i - (i - 1)) = i + 1)] at hmem
              exact absurd hmem hnotS_next
            · exact hr1 k hk (by omega) hmem
        · intro k hk0 hk1 he1' he2'
          rcases lt_trichotomy k (i - 1) with hlt | heq | hgt
          · exact hl2 k hk0 hk1 hlt he1' he2'
          · rw [spliceAt_getElem_left (by omega) (by omega) (le_of_eq heq) (by omega),
              list_getElem_congr (by omega) (by omega) heq]
            exact ⟨s, hs, Relation.ReflTransGen.head he1 hreach_s⟩
          · rcases eq_or_lt_of_le (by omega : i ≤ k) with hki | hkgt
            · rw [spliceAt_getElem_right (by omega) (by omega) (by omega) (by omega),
                list_getElem_congr (by omega) (by omega)
                  (by omega : k + (i - (i - 1)) = i + 1)]
              exact ⟨s, hs, Relation.ReflTransGen.head he2 hreach_s⟩
            · exact hr2 k hk0 hk1 (by omega) he1' he2'
      refine hmin_len t' ht'_ne (by omega) (ht'_head ▸ hhead) (ht'_last ▸ hlast) hact'
    have hne : t[i - 1] ≠ t[i + 1] := by
      intro heq
      have hfin : (⟨i - 1, by omega⟩ : Fin t.length) = ⟨i + 1, by omega⟩ := hnodup_idx heq
      have hval : i - 1 = i + 1 := congrArg Fin.val hfin
      omega
    have huc1 : G₁.IsUnshieldedCollider t[i - 1] t[i] t[i + 1] := ⟨hne, he1, he2, hnot_adj⟩
    have huc2 := (hcol _ _ _).1 huc1
    exact ⟨huc2.2.1, huc2.2.2.1⟩
  -- Step 2: Every non-collider in `t` under `G₁` is also a non-collider under `G₂`.
  have hnoncol_fwd : ∀ (i : ℕ) (_h0 : 0 < i) (_h1 : i + 1 < t.length),
      ¬ (G₁.edge t[i - 1] t[i] ∧ G₁.edge t[i + 1] t[i]) →
        ¬ (G₂.edge t[i - 1] t[i] ∧ G₂.edge t[i + 1] t[i]) := by
    intro i h0 h1 hnot1 hcol2
    by_cases hadj : G₁.skeleton.Adj t[i - 1] t[i + 1]
    · let t' := spliceAt t (i - 1) i
      obtain ⟨ht'_len, ht'_chain, hl1, hr1, hl2, hr2⟩ :=
        G₁.spliceAt_chain_props hact_saved (by omega : i - 1 < i) h1 hadj
      have ht'_len_eq : t'.length = t.length - 1 := by
        dsimp only [t']
        rw [ht'_len]
        omega
      have ht'_ne : t' ≠ [] := spliceAt_ne_nil (by omega) (by omega)
      have ht'_nodup : t'.Nodup := spliceAt_nodup (by omega) (by omega) hnodup
      have ht'_head : t'.head ht'_ne = t.head ht := spliceAt_head (by omega) (by omega) ht
      have ht'_last : t'.getLast ht'_ne = t.getLast ht := spliceAt_getLast (by omega) h1 ht
      have hno_bad_prev : 0 < i - 1 → i - 1 + 1 < t'.length →
          G₁.edge t'[i - 1 - 1] t'[i - 1] → G₁.edge t'[i - 1 + 1] t'[i - 1] →
            ∃ s ∈ S, G₁.IsReachable t'[i - 1] s := by
        intro h0p h1p he1p he2p
        rw [spliceAt_getElem_left (by omega) (by omega) (le_refl (i - 1)) (by omega)]
        rw [spliceAt_getElem_left (by omega) (by omega) (by omega) (by omega),
          spliceAt_getElem_left (by omega) (by omega) (le_refl (i - 1)) (by omega)] at he1p
        rw [spliceAt_getElem_right (by omega) (by omega) (by omega) h1p,
          spliceAt_getElem_left (by omega) (by omega) (le_refl (i - 1)) (by omega)] at he2p
        rw [list_getElem_congr (by omega) (by omega)
          (by omega : i - 1 + 1 + (i - (i - 1)) = i + 1)] at he2p
        by_cases hed_ti : G₁.edge t[i] t[i - 1]
        · refine hcol1 (i - 1) h0p (by omega) he1p ?_
          rwa [list_getElem_congr (by omega) (by omega) (by omega : i - 1 + 1 = i)]
        · have hed_it : G₁.edge t[i - 1] t[i] := by
            have hadj0 := (skeleton_adj G₁).1 (hchain1_idx (i - 1) (by omega))
            rw [list_getElem_congr (by omega) (by omega) (by omega : i - 1 + 1 = i)] at hadj0
            exact hadj0.resolve_right hed_ti
          by_contra hnone
          have hno_i : ¬ ∃ s ∈ S, G₁.IsReachable t[i] s := by
            rintro ⟨s, hs, hreach⟩
            exact hnone ⟨s, hs, Relation.ReflTransGen.head hed_it hreach⟩
          have hnot_edge : ¬ G₁.edge t[i + 1] t[i] := fun hed2 ↦ hnot1 ⟨hed_it, hed2⟩
          have hed_next : G₁.edge t[i] t[i + 1] :=
            ((skeleton_adj G₁).1 (hchain1_idx i h1)).resolve_right hnot_edge
          obtain ⟨rank₁, hrank₁⟩ := G₁.acyclic
          have h1r := hrank₁ _ _ hed_it
          have h2r := hrank₁ _ _ hed_next
          have h3r := hrank₁ _ _ he2p
          omega
      have hno_bad_next : ∀ (_h0n : 0 < i) (h1n : i + 1 < t'.length),
          G₁.edge t'[i - 1] t'[i] → G₁.edge t'[i + 1] t'[i] →
            ∃ s ∈ S, G₁.IsReachable t'[i] s := by
        intro _h0n h1n he1n he2n
        rw [spliceAt_getElem_right (by omega) (by omega) (by omega) (by omega)]
        rw [list_getElem_congr (by omega) (by omega) (by omega : i + (i - (i - 1)) = i + 1)]
        rw [spliceAt_getElem_left (by omega) (by omega) (le_refl (i - 1)) (by omega),
          spliceAt_getElem_right (by omega) (by omega) (by omega) (by omega)] at he1n
        rw [list_getElem_congr (by omega) (by omega)
          (by omega : i + (i - (i - 1)) = i + 1)] at he1n
        rw [spliceAt_getElem_right (by omega) (by omega) (by omega) h1n,
          spliceAt_getElem_right (by omega) (by omega) (by omega) (by omega)] at he2n
        rw [list_getElem_congr (by omega) (by omega) (by omega : i + 1 + (i - (i - 1)) = i + 2),
          list_getElem_congr (by omega) (by omega) (by omega : i + (i - (i - 1)) = i + 1)] at he2n
        by_cases hed_ti : G₁.edge t[i] t[i + 1]
        · refine hcol1 (i + 1) (Nat.succ_pos i) (by omega) ?_ he2n
          rwa [list_getElem_congr (by omega) (by omega) (by omega : i + 1 - 1 = i)]
        · have hed_it : G₁.edge t[i + 1] t[i] :=
            ((skeleton_adj G₁).1 (hchain1_idx i h1)).resolve_left hed_ti
          by_contra hnone
          have hno_i : ¬ ∃ s ∈ S, G₁.IsReachable t[i] s := by
            rintro ⟨s, hs, hreach⟩
            exact hnone ⟨s, hs, Relation.ReflTransGen.head hed_it hreach⟩
          have hnot_edge : ¬ G₁.edge t[i - 1] t[i] := fun hed1 ↦ hnot1 ⟨hed1, hed_it⟩
          have hed_prev : G₁.edge t[i] t[i - 1] := by
            have hadj0 := (skeleton_adj G₁).1 (hchain1_idx (i - 1) (by omega))
            rw [list_getElem_congr (by omega) (by omega) (by omega : i - 1 + 1 = i)] at hadj0
            exact hadj0.resolve_left hnot_edge
          obtain ⟨rank₁, hrank₁⟩ := G₁.acyclic
          have h1r := hrank₁ _ _ hed_it
          have h2r := hrank₁ _ _ hed_prev
          have h3r := hrank₁ _ _ he1n
          omega
      by_cases hprevS : t[i - 1] ∈ S
      · obtain ⟨_, _, he1_p, he2_p⟩ := hnoncol1 (i - 1) (by omega) hprevS
        have he2_p' : G₁.edge t[i] t[i - 1] := by
          rwa [list_getElem_congr (l := t) (by omega) (by omega) (by omega : i - 1 + 1 = i)]
            at he2_p
        obtain ⟨_, he2_g2⟩ := hcol_fwd (i - 1) (by omega) (by omega) he1_p
          (by rwa [list_getElem_congr (l := t) (by omega) (by omega) (by omega : i - 1 + 1 = i)])
        rw [list_getElem_congr (by omega) (by omega) (by omega : i - 1 + 1 = i)] at he2_g2
        exact G₂.asymm he2_g2 hcol2.1
      · by_cases hnextS : t[i + 1] ∈ S
        · obtain ⟨_, _, he1_n, he2_n⟩ := hnoncol1 (i + 1) (by omega) hnextS
          obtain ⟨he1_g2, _⟩ := hcol_fwd (i + 1) (by omega) (by omega)
            (by rwa [list_getElem_congr (l := t) (by omega) (by omega) (by omega : i + 1 - 1 = i)])
            he2_n
          rw [list_getElem_congr (by omega) (by omega) (by omega : i + 1 - 1 = i)] at he1_g2
          exact G₂.asymm he1_g2 hcol2.2
        · exfalso
          refine hmin_len t' ht'_ne (by omega) (ht'_head ▸ hhead) (ht'_last ▸ hlast) ?_
          refine ⟨ht'_nodup, ht'_ne, ht'_chain, ?_, ?_⟩
          · intro k hk hmem
            rcases lt_trichotomy k (i - 1) with hlt | heq | hgt
            · exact hl1 k hk hlt hmem
            · rw [spliceAt_getElem_left (by omega) (by omega) (le_of_eq heq) hk,
                list_getElem_congr (by omega) (by omega) heq] at hmem
              exact absurd hmem hprevS
            · rcases eq_or_lt_of_le (by omega : i ≤ k) with hki | hkgt
              · rw [spliceAt_getElem_right (by omega) (by omega) (by omega) hk,
                  list_getElem_congr (by omega) (by omega)
                    (by omega : k + (i - (i - 1)) = i + 1)] at hmem
                exact absurd hmem hnextS
              · exact hr1 k hk (by omega) hmem
          · intro k hk0 hk1 he1' he2'
            rcases lt_trichotomy k (i - 1) with hlt | heq | hgt
            · exact hl2 k hk0 hk1 hlt he1' he2'
            · subst heq
              exact hno_bad_prev hk0 hk1 he1' he2'
            · rcases eq_or_lt_of_le (by omega : i ≤ k) with hki | hkgt
              · have hki' : k = i := hki.symm
                subst hki'
                exact hno_bad_next hk0 hk1 he1' he2'
              · exact hr2 k hk0 hk1 (by omega) he1' he2'
    · have hne : t[i - 1] ≠ t[i + 1] := by
        intro heq
        have hfin : (⟨i - 1, by omega⟩ : Fin t.length) = ⟨i + 1, by omega⟩ := hnodup_idx heq
        have hval : i - 1 = i + 1 := congrArg Fin.val hfin
        omega
      have hadj2 : ¬ G₂.skeleton.Adj t[i - 1] t[i + 1] := fun h ↦ hadj ((hskel _ _).2 h)
      have huc2 : G₂.IsUnshieldedCollider t[i - 1] t[i] t[i + 1] := ⟨hne, hcol2.1, hcol2.2, hadj2⟩
      have huc1 := (hcol _ _ _).2 huc2
      exact hnot1 ⟨huc1.2.1, huc1.2.2.1⟩
  -- Step 3: Every collider `t[i]` has a descendant in `S` in `G₂`.
  have hreach_fwd : ∀ (i : ℕ) (_h0 : 0 < i) (_h1 : i + 1 < t.length),
      G₁.edge t[i - 1] t[i] → G₁.edge t[i + 1] t[i] →
        ∃ s ∈ S, G₂.IsReachable t[i] s :=
    fun _ h0 h1 he1 he2 ↦
      G₁.activeTrail_collider_reach hskel hcol ht hhead hlast hact_saved hmin_len hmin_score
        hcol_fwd h0 h1 he1 he2
  intro hdsep2
  refine hdsep2 t ht hhead hlast ⟨hnodup, hact_saved.2.1, ?_, ?_, ?_⟩
  · exact hchain1.imp fun _ _ h ↦ (hskel _ _).1 h
  · intro i hi hmem
    obtain ⟨h0, h1, he1, he2⟩ := hnoncol1 i hi hmem
    exact ⟨h0, h1, hcol_fwd i h0 h1 he1 he2⟩
  · intro i h0 h1 he1 he2
    have he12 : G₁.edge t[i - 1] t[i] ∧ G₁.edge t[i + 1] t[i] := by
      by_contra hnot1
      exact hnoncol_fwd i h0 h1 hnot1 ⟨he1, he2⟩
    exact hreach_fwd i h0 h1 he12.1 he12.2

/-- **Verma–Pearl Lemma**: DAGs with the same skeleton and unshielded colliders have the
exact same d-separations. -/
theorem sameDSeparations_of_sameSkeletonAndUnshieldedColliders {G₁ G₂ : DAG V}
    (h : SameSkeletonAndUnshieldedColliders G₁ G₂) : SameDSeparations G₁ G₂ := by
  intro A B S
  have hsym : SameSkeletonAndUnshieldedColliders G₂ G₁ :=
    ⟨fun u v ↦ (h.1 u v).symm, fun a b c ↦ (h.2 a b c).symm⟩
  constructor
  · intro h1
    by_contra h2
    exact activeTrail_transfer_aux hsym.1 hsym.2 h2 h1
  · intro h2
    by_contra h1
    exact activeTrail_transfer_aux h.1 h.2 h1 h2

end DAG

section MarkovEquivalence

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Markov Equivalence** of two DAGs on `V` (Wasserman, Definition 17.12): `G₁` and `G₂`
allow the exact same set of factorizing finite probability distributions across all finite state
spaces `X : V → Type`. -/
def MarkovEquivalent (G₁ G₂ : DAG V) : Prop :=
  ∀ {X : V → Type} [∀ v, Fintype (X v)] (p : (∀ v, X v) → ℝ≥0),
    FactorsOverDAG G₁ p ↔ FactorsOverDAG G₂ p

/-- If `G₁` and `G₂` encode the same d-separations, then they are Markov equivalent
(for all finite state spaces in any universe `u`). -/
theorem factorsOverDAG_iff_of_sameDSeparations {G₁ G₂ : DAG V}
    (hsep : G₁.SameDSeparations G₂) {X : V → Type*} [∀ v, Fintype (X v)]
    (p : (∀ v, X v) → ℝ≥0) :
    FactorsOverDAG G₁ p ↔ FactorsOverDAG G₂ p := by
  let : ∀ v, DecidableEq (X v) := fun v ↦ Classical.decEq (X v)
  suffices h : ∀ H₁ H₂ : DAG V, H₁.SameDSeparations H₂ →
      FactorsOverDAG H₁ p → FactorsOverDAG H₂ p from
    ⟨h G₁ G₂ hsep, h G₂ G₁ (fun A B S ↦ (hsep A B S).symm)⟩
  intro H₁ H₂ hsep' hfac
  have hsum : ∑ x, p x = 1 := factorsOverDAG_sum_eq_one hfac
  refine (factorsOverDAG_iff_localMarkov hsum).2 fun v ↦ ?_
  have hd2 : H₂.IsDSeparated {v} (H₂.nonDescendants v) (H₂.parents v) :=
    H₂.isDSeparated_nonDescendants v
  have hd1 : H₁.IsDSeparated {v} (H₂.nonDescendants v) (H₂.parents v) :=
    (hsep' {v} (H₂.nonDescendants v) (H₂.parents v)).2 hd2
  exact d_separation_sound hfac hd1

theorem markovEquivalent_of_sameDSeparations {G₁ G₂ : DAG V}
    (hsep : G₁.SameDSeparations G₂) : MarkovEquivalent G₁ G₂ :=
  fun {_X} _ p ↦ factorsOverDAG_iff_of_sameDSeparations hsep p

private noncomputable def splitSubsetBool (T : Finset V) :
    (V → Bool) ≃ ((w : T) → Bool) × ((w : {w : V // w ∉ T}) → Bool) where
  toFun y := (fun w ↦ y w.val, fun w ↦ y w.val)
  invFun z v := if h : v ∈ T then z.1 ⟨v, h⟩ else z.2 ⟨v, h⟩
  left_inv y := funext fun v ↦ by dsimp only; split_ifs <;> rfl
  right_inv z := by
    rcases z with ⟨z1, z2⟩
    refine Prod.ext (funext fun w ↦ ?_) (funext fun w ↦ ?_)
    · simp [w.property]
    · simp [w.property]

private theorem margin_bool_depends (T S K : Finset V) (hKS : ∀ w ∉ T, w ∈ K ↔ w ∈ S)
    (g : ((w : T) → Bool) → ℝ≥0) (x : V → Bool) :
    let q : (V → Bool) → ℝ≥0 := fun y ↦ g (fun w ↦ y w.val)
    margin q K x =
      (#(letI := Classical.decPred (fun z : ({w : V // w ∉ T} → Bool) ↦
          ∀ w, w.val ∈ S → z w = x w.val);
        univ.filter fun z : ({w : V // w ∉ T} → Bool) ↦ ∀ w, w.val ∈ S → z w = x w.val) : ℝ≥0) *
        ∑ t : ((w : T) → Bool), if ∀ w : T, w.val ∈ K → t w = x w.val then g t else 0 := by
  classical
  intro q
  let R := {w : V // w ∉ T}
  let F : Finset (R → Bool) := univ.filter fun z ↦ ∀ w : R, w.val ∈ S → z w = x w.val
  have hFK : ∀ z : R → Bool, (∀ w : R, w.val ∈ K → z w = x w.val) ↔ z ∈ F := by
    intro z
    simp only [F, Finset.mem_filter, mem_univ, true_and]
    exact forall_congr' fun w ↦ by rw [hKS w.val w.property]
  rw [margin_def, Finset.sum_filter]
  let e := splitSubsetBool T
  have heq : (∑ y : V → Bool, if ∀ v ∈ K, y v = x v then q y else 0) =
      ∑ z : ((w : T) → Bool) × (R → Bool),
        if ∀ v ∈ K, e.symm z v = x v then q (e.symm z) else 0 := by
    rw [← Fintype.sum_equiv e.symm _ _ (fun _ ↦ rfl)]
  rw [heq, Fintype.sum_prod_type, Finset.sum_comm]
  have hinner : ∀ z : R → Bool,
      (∑ t : ((w : T) → Bool), if ∀ v ∈ K, e.symm (t, z) v = x v then q (e.symm (t, z)) else 0) =
        if z ∈ F then
          ∑ t : ((w : T) → Bool), if ∀ w : T, w.val ∈ K → t w = x w.val then g t else 0
        else 0 := by
    intro z
    by_cases hz : z ∈ F
    · simp only [hz, ↓reduceIte]
      refine sum_congr rfl fun t _ ↦ ?_
      have hq : q (e.symm (t, z)) = g t := by
        dsimp only [q]
        congr 1
        ext w
        simp [e, splitSubsetBool, w.property]
      have hcond : (∀ v ∈ K, e.symm (t, z) v = x v) ↔ (∀ w : T, w.val ∈ K → t w = x w.val) := by
        constructor
        · intro h w hw
          have := h w.val hw
          simpa [e, splitSubsetBool, w.property] using this
        · intro h v hv
          by_cases hvT : v ∈ T
          · simpa [e, splitSubsetBool, hvT] using h ⟨v, hvT⟩ hv
          · simpa [e, splitSubsetBool, hvT] using
              (Finset.mem_filter.1 hz).2 ⟨v, hvT⟩ ((hKS v hvT).1 hv)
      rw [if_congr hcond hq rfl]
    · simp only [hz, ↓reduceIte]
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      have hnot : ¬ (∀ v ∈ K, e.symm (t, z) v = x v) := by
        intro h
        apply hz
        refine Finset.mem_filter.2 ⟨mem_univ _, fun w hw ↦ ?_⟩
        have := h w.val ((hKS w.val w.property).2 hw)
        simpa [e, splitSubsetBool, w.property] using this
      simp [hnot]
  simp_rw [hinner, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  have hFeq : F =
      (letI := Classical.decPred (fun z : ({w : V // w ∉ T} → Bool) ↦
          ∀ w, w.val ∈ S → z w = x w.val);
        univ.filter fun z : ({w : V // w ∉ T} → Bool) ↦
          ∀ w, w.val ∈ S → z w = x w.val) := by
    ext z
    simp [F, R]
  rw [hFeq]

private theorem card_bool_filter_ne_zero (T S : Finset V) (x : V → Bool) :
    (#(letI := Classical.decPred (fun z : ({w : V // w ∉ T} → Bool) ↦
        ∀ w, w.val ∈ S → z w = x w.val);
      univ.filter fun z : ({w : V // w ∉ T} → Bool) ↦
        ∀ w, w.val ∈ S → z w = x w.val) : ℝ≥0) ≠ 0 := by
  classical
  have hne : (univ.filter fun z : ({w : V // w ∉ T} → Bool) ↦
      ∀ w, w.val ∈ S → z w = x w.val).Nonempty :=
    ⟨fun w ↦ x w.val, Finset.mem_filter.2 ⟨mem_univ _, fun _ _ ↦ rfl⟩⟩
  simpa using (Finset.card_pos.2 hne).ne'

private theorem not_condIndep_bool_eq {u v : V} (huv : u ≠ v) {S : Finset V}
    (huS : u ∉ S) (hvS : v ∉ S) :
    ¬ CondIndep (fun y : V → Bool ↦ if y v = y u then (1 : ℝ≥0) else 0) {u} {v} S := by
  intro hci
  have hAt := condIndep_iff.1 hci (fun _ ↦ false)
  let T : Finset V := {u, v}
  let g : ((w : T) → Bool) → ℝ≥0 :=
    fun t ↦ if t ⟨v, by simp [T]⟩ = t ⟨u, by simp [T]⟩ then 1 else 0
  let e : ((w : T) → Bool) ≃ Bool × Bool :=
    { toFun := fun t ↦ (t ⟨u, by simp [T]⟩, t ⟨v, by simp [T]⟩)
      invFun := fun p w ↦ if w.val = u then p.1 else p.2
      left_inv := fun t ↦ funext fun w ↦ by
        rcases mem_insert.1 w.property with hwu | hwv
        · have hw : (⟨u, by simp [T]⟩ : T) = w := Subtype.ext hwu.symm
          simp [hwu, hw]
        · have hwv' : w.val = v := mem_singleton.1 hwv
          have hw : (⟨v, by simp [T]⟩ : T) = w := Subtype.ext hwv'.symm
          simp [hwv', huv.symm, hw]
      right_inv := fun ⟨a, b⟩ ↦ by simp [huv.symm] }
  let C : ℝ≥0 :=
    (#(letI := Classical.decPred (fun z : ({w : V // w ∉ T} → Bool) ↦
        ∀ w, w.val ∈ S → z w = false);
      univ.filter fun z : ({w : V // w ∉ T} → Bool) ↦ ∀ w, w.val ∈ S → z w = false) : ℝ≥0)
  have hC0 : C ≠ 0 := card_bool_filter_ne_zero T S (fun _ ↦ false)
  have hm_eq : ∀ K : Finset V, (∀ w ∉ T, w ∈ K ↔ w ∈ S) →
      margin (fun y : V → Bool ↦ if y v = y u then (1 : ℝ≥0) else 0) K (fun _ ↦ false) =
        C * ∑ p : Bool × Bool,
          if (if u ∈ K then p.1 = false else True) ∧ (if v ∈ K then p.2 = false else True) then
            (if p.2 = p.1 then (1 : ℝ≥0) else 0) else 0 := by
    intro K hKS
    have hC := margin_bool_depends T S K hKS g (fun _ ↦ false)
    have hq_eq : (fun y : V → Bool ↦ g (fun w ↦ y w.val)) =
        (fun y : V → Bool ↦ if y v = y u then (1 : ℝ≥0) else 0) := rfl
    rw [hq_eq] at hC
    rw [hC, ← Fintype.sum_equiv e.symm _ _ (fun _ ↦ rfl)]
    congr 1
    refine sum_congr rfl fun ⟨a, b⟩ _ ↦ ?_
    have hg : g (e.symm (a, b)) = if b = a then 1 else 0 := by
      simp [g, e, huv.symm]
    have hcond : (∀ w : T, w.val ∈ K → e.symm (a, b) w = false) ↔
        ((if u ∈ K then a = false else True) ∧ (if v ∈ K then b = false else True)) := by
      constructor
      · intro h
        constructor
        · by_cases huK : u ∈ K
          · simpa [e, huK] using h ⟨u, by simp [T]⟩ huK
          · simp [huK]
        · by_cases hvK : v ∈ K
          · simpa [e, huv.symm, hvK] using h ⟨v, by simp [T]⟩ hvK
          · simp [hvK]
      · rintro ⟨ha, hb⟩ w hwK
        rcases mem_insert.1 w.property with hwu | hwv
        · have huK : u ∈ K := hwu ▸ hwK
          simp [e, hwu]
          simpa [huK] using ha
        · have hwv' : w.val = v := mem_singleton.1 hwv
          have hvK : v ∈ K := hwv' ▸ hwK
          simp [e, hwv', huv.symm]
          simpa [hvK] using hb
    rw [if_congr hcond hg rfl]
  have hmS := hm_eq S (fun _ _ ↦ Iff.rfl)
  have hmuS := hm_eq ({u} ∪ S) (fun w hw ↦ by
    have : w ≠ u := fun h ↦ hw (by simp [T, h])
    simp [this])
  have hmvS := hm_eq ({v} ∪ S) (fun w hw ↦ by
    have : w ≠ v := fun h ↦ hw (by simp [T, h])
    simp [this])
  have hmuvS := hm_eq ({u} ∪ {v} ∪ S) (fun w hw ↦ by
    have hw1 : w ≠ u := fun h ↦ hw (by simp [T, h])
    have hw2 : w ≠ v := fun h ↦ hw (by simp [T, h])
    simp [hw1, hw2])
  have hmS' : margin (fun y : V → Bool ↦ if y v = y u then (1 : ℝ≥0) else 0) S
      (fun _ ↦ false) = C * 2 := by
    rw [hmS, Fintype.sum_prod_type]
    simp [huS, hvS]
  have hmuS' : margin (fun y : V → Bool ↦ if y v = y u then (1 : ℝ≥0) else 0) ({u} ∪ S)
      (fun _ ↦ false) = C * 1 := by
    rw [hmuS, Fintype.sum_prod_type]
    simp [huS, hvS, huv.symm]
  have hmvS' : margin (fun y : V → Bool ↦ if y v = y u then (1 : ℝ≥0) else 0) ({v} ∪ S)
      (fun _ ↦ false) = C * 1 := by
    rw [hmvS, Fintype.sum_prod_type]
    simp [huS, hvS, huv]
  have hmuvS' : margin (fun y : V → Bool ↦ if y v = y u then (1 : ℝ≥0) else 0) ({u} ∪ {v} ∪ S)
      (fun _ ↦ false) = C * 1 := by
    rw [hmuvS, Fintype.sum_prod_type]
    simp
  rw [hmS', hmuS', hmvS', hmuvS'] at hAt
  have h21 : (2 : ℝ≥0) * (C * C) = (1 : ℝ≥0) * (C * C) := by
    calc (2 : ℝ≥0) * (C * C) = C * 2 * (C * 1) := by ring
      _ = C * 1 * (C * 1) := hAt
      _ = (1 : ℝ≥0) * (C * C) := by ring
  have hCC : C * C ≠ 0 := mul_ne_zero hC0 hC0
  have h2eq1 : (2 : ℝ≥0) = 1 := mul_right_cancel₀ hCC h21
  norm_num at h2eq1

private theorem not_condIndep_bool_xor {a b c : V} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    {S : Finset V} (haS : a ∉ S) (hbS : b ∈ S) (hcS : c ∉ S) :
    ¬ CondIndep (fun y : V → Bool ↦ if y b = xor (y a) (y c) then (1 : ℝ≥0) else 0) {a} {c} S := by
  intro hci
  have hAt := condIndep_iff.1 hci (fun _ ↦ false)
  let T : Finset V := {a, b, c}
  let g : ((w : T) → Bool) → ℝ≥0 :=
    fun t ↦ if t ⟨b, by simp [T]⟩ = xor (t ⟨a, by simp [T]⟩) (t ⟨c, by simp [T]⟩) then 1 else 0
  let e : ((w : T) → Bool) ≃ Bool × Bool × Bool :=
    { toFun := fun t ↦ (t ⟨a, by simp [T]⟩, t ⟨b, by simp [T]⟩, t ⟨c, by simp [T]⟩)
      invFun := fun p w ↦
        if w.val = a then p.1 else if w.val = b then p.2.1 else p.2.2
      left_inv := fun t ↦ funext fun w ↦ by
        rcases mem_insert.1 w.property with hwa | hbc'
        · have hw : (⟨a, by simp [T]⟩ : T) = w := Subtype.ext hwa.symm
          simp [hwa, hw]
        · rcases mem_insert.1 hbc' with hwb | hwc
          · have hw : (⟨b, by simp [T]⟩ : T) = w := Subtype.ext hwb.symm
            simp [hwb, hab.symm, hw]
          · have hwc' : w.val = c := mem_singleton.1 hwc
            have hw : (⟨c, by simp [T]⟩ : T) = w := Subtype.ext hwc'.symm
            simp [hwc', hac.symm, hbc.symm, hw]
      right_inv := fun ⟨xa, xb, xc⟩ ↦ by simp [hab.symm, hac.symm, hbc.symm] }
  let C : ℝ≥0 :=
    (#(letI := Classical.decPred (fun z : ({w : V // w ∉ T} → Bool) ↦
        ∀ w, w.val ∈ S → z w = false);
      univ.filter fun z : ({w : V // w ∉ T} → Bool) ↦ ∀ w, w.val ∈ S → z w = false) : ℝ≥0)
  have hC0 : C ≠ 0 := card_bool_filter_ne_zero T S (fun _ ↦ false)
  have hm_eq : ∀ K : Finset V, (∀ w ∉ T, w ∈ K ↔ w ∈ S) →
      margin (fun y : V → Bool ↦ if y b = xor (y a) (y c) then (1 : ℝ≥0) else 0) K
          (fun _ ↦ false) =
        C * ∑ p : Bool × Bool × Bool,
          if (if a ∈ K then p.1 = false else True) ∧
             (if b ∈ K then p.2.1 = false else True) ∧
             (if c ∈ K then p.2.2 = false else True) then
            (if p.2.1 = xor p.1 p.2.2 then (1 : ℝ≥0) else 0) else 0 := by
    intro K hKS
    have hC := margin_bool_depends T S K hKS g (fun _ ↦ false)
    have hq_eq : (fun y : V → Bool ↦ g (fun w ↦ y w.val)) =
        (fun y : V → Bool ↦ if y b = xor (y a) (y c) then (1 : ℝ≥0) else 0) := rfl
    rw [hq_eq] at hC
    rw [hC, ← Fintype.sum_equiv e.symm _ _ (fun _ ↦ rfl)]
    congr 1
    refine sum_congr rfl fun ⟨xa, xb, xc⟩ _ ↦ ?_
    have hg : g (e.symm (xa, xb, xc)) = if xb = xor xa xc then 1 else 0 := by
      simp [g, e, hab.symm, hac.symm, hbc.symm]
    have hcond : (∀ w : T, w.val ∈ K → e.symm (xa, xb, xc) w = false) ↔
        ((if a ∈ K then xa = false else True) ∧
         (if b ∈ K then xb = false else True) ∧
         (if c ∈ K then xc = false else True)) := by
      constructor
      · intro h
        refine ⟨?_, ?_, ?_⟩
        · by_cases haK : a ∈ K
          · simpa [e, haK] using h ⟨a, by simp [T]⟩ haK
          · simp [haK]
        · by_cases hbK : b ∈ K
          · simpa [e, hab.symm, hbK] using h ⟨b, by simp [T]⟩ hbK
          · simp [hbK]
        · by_cases hcK : c ∈ K
          · simpa [e, hac.symm, hbc.symm, hcK] using h ⟨c, by simp [T]⟩ hcK
          · simp [hcK]
      · rintro ⟨ha, hb, hc⟩ w hwK
        rcases mem_insert.1 w.property with hwa | hbc'
        · have haK : a ∈ K := hwa ▸ hwK
          simp [e, hwa]
          simpa [haK] using ha
        · rcases mem_insert.1 hbc' with hwb | hwc
          · have hbK : b ∈ K := hwb ▸ hwK
            simp [e, hwb, hab.symm]
            simpa [hbK] using hb
          · have hwc' : w.val = c := mem_singleton.1 hwc
            have hcK : c ∈ K := hwc' ▸ hwK
            simp [e, hwc', hac.symm, hbc.symm]
            simpa [hcK] using hc
    rw [if_congr hcond hg rfl]
  have hmS := hm_eq S (fun _ _ ↦ Iff.rfl)
  have hmaS := hm_eq ({a} ∪ S) (fun w hw ↦ by
    have : w ≠ a := fun h ↦ hw (by simp [T, h])
    simp [this])
  have hmcS := hm_eq ({c} ∪ S) (fun w hw ↦ by
    have : w ≠ c := fun h ↦ hw (by simp [T, h])
    simp [this])
  have hmacS := hm_eq ({a} ∪ {c} ∪ S) (fun w hw ↦ by
    have hw1 : w ≠ a := fun h ↦ hw (by simp [T, h])
    have hw2 : w ≠ c := fun h ↦ hw (by simp [T, h])
    simp [hw1, hw2])
  have hbool (f : Bool → ℝ≥0) : (∑ b : Bool, f b) = f false + f true := by
    have hu : (univ : Finset Bool) = {false, true} := by decide
    rw [hu, Finset.sum_pair (by decide)]
  have hmS' : margin (fun y : V → Bool ↦ if y b = xor (y a) (y c) then (1 : ℝ≥0) else 0) S
      (fun _ ↦ false) = C * 2 := by
    rw [hmS]
    simp_rw [Fintype.sum_prod_type, hbool]
    simp [haS, hbS, hcS]
    norm_num
  have hmaS' : margin (fun y : V → Bool ↦ if y b = xor (y a) (y c) then (1 : ℝ≥0) else 0)
      ({a} ∪ S) (fun _ ↦ false) = C * 1 := by
    rw [hmaS]
    simp_rw [Fintype.sum_prod_type, hbool]
    simp [hbS, hcS, hac.symm]
  have hmcS' : margin (fun y : V → Bool ↦ if y b = xor (y a) (y c) then (1 : ℝ≥0) else 0)
      ({c} ∪ S) (fun _ ↦ false) = C * 1 := by
    rw [hmcS]
    simp_rw [Fintype.sum_prod_type, hbool]
    simp [haS, hbS, hac]
  have hmacS' : margin (fun y : V → Bool ↦ if y b = xor (y a) (y c) then (1 : ℝ≥0) else 0)
      ({a} ∪ {c} ∪ S) (fun _ ↦ false) = C * 1 := by
    rw [hmacS]
    simp_rw [Fintype.sum_prod_type, hbool]
    simp [hbS]
  rw [hmS', hmaS', hmcS', hmacS'] at hAt
  have h21 : (2 : ℝ≥0) * (C * C) = (1 : ℝ≥0) * (C * C) := by
    calc (2 : ℝ≥0) * (C * C) = C * 2 * (C * 1) := by ring
      _ = C * 1 * (C * 1) := hAt
      _ = (1 : ℝ≥0) * (C * C) := by ring
  have hCC : C * C ≠ 0 := mul_ne_zero hC0 hC0
  have h2eq1 : (2 : ℝ≥0) = 1 := mul_right_cancel₀ hCC h21
  norm_num at h2eq1

/-- If two DAGs are Markov equivalent, then they have the same skeleton and the same
unshielded colliders. -/
theorem sameSkeletonAndUnshieldedColliders_of_markovEquivalent {G₁ G₂ : DAG V}
    (hme : MarkovEquivalent G₁ G₂) : G₁.SameSkeletonAndUnshieldedColliders G₂ := by
  classical
  have hskel : ∀ u v, G₁.skeleton.Adj u v ↔ G₂.skeleton.Adj u v := by
    suffices hdir : ∀ H₁ H₂ : DAG V, MarkovEquivalent H₁ H₂ →
        ∀ u v, H₁.edge u v → H₂.skeleton.Adj u v by
      intro u v
      constructor
      · intro h
        rcases (DAG.skeleton_adj G₁).1 h with huv | hvu
        · exact hdir G₁ G₂ hme u v huv
        · exact (hdir G₁ G₂ hme v u hvu).symm
      · intro h
        have hme' : MarkovEquivalent G₂ G₁ := fun {_X} _ p ↦ (hme p).symm
        rcases (DAG.skeleton_adj G₂).1 h with huv | hvu
        · exact hdir G₂ G₁ hme' u v huv
        · exact (hdir G₂ G₁ hme' v u hvu).symm
    intro H₁ H₂ hme' u v huv
    by_contra hnot
    have huv_ne : u ≠ v := fun heq ↦ H₁.irrefl v (heq ▸ huv)
    obtain ⟨rank₂, hrank₂⟩ := H₂.acyclic
    have hci_not : ∃ S : Finset V, u ∉ S ∧ v ∉ S ∧ H₂.IsDSeparated {u} {v} S := by
      by_cases hle : rank₂ u ≤ rank₂ v
      · have hu_nd : u ∈ H₂.nonDescendants v := by
          rw [DAG.mem_nonDescendants]
          intro hreach
          rcases Relation.reflTransGen_iff_eq_or_transGen.1 hreach with hvu | htrans
          · exact huv_ne hvu
          · have hlt := H₂.rank_lt_of_transGen hrank₂ htrans
            omega
        have hu_not_pa : u ∉ H₂.parents v := fun h ↦
          hnot ((DAG.skeleton_adj H₂).2 (Or.inl (H₂.mem_parents.1 h)))
        have hv_not_pa : v ∉ H₂.parents v := fun h ↦ H₂.irrefl v (H₂.mem_parents.1 h)
        refine ⟨H₂.parents v, hu_not_pa, hv_not_pa, ?_⟩
        intro l hl hhead hlast hact
        have hd := H₂.isDSeparated_nonDescendants v
        rw [DAG.isDSeparated_comm] at hd
        exact hd l hl ((mem_singleton.1 hhead).symm ▸ hu_nd) hlast hact
      · have hv_nd : v ∈ H₂.nonDescendants u := by
          rw [DAG.mem_nonDescendants]
          intro hreach
          rcases Relation.reflTransGen_iff_eq_or_transGen.1 hreach with huv' | htrans
          · exact huv_ne huv'.symm
          · have hlt := H₂.rank_lt_of_transGen hrank₂ htrans
            omega
        have hu_not_pa : u ∉ H₂.parents u := fun h ↦ H₂.irrefl u (H₂.mem_parents.1 h)
        have hv_not_pa : v ∉ H₂.parents u := fun h ↦
          hnot ((DAG.skeleton_adj H₂).2 (Or.inr (H₂.mem_parents.1 h)))
        refine ⟨H₂.parents u, hu_not_pa, hv_not_pa, ?_⟩
        intro l hl hhead hlast hact
        have hd := H₂.isDSeparated_nonDescendants u
        exact hd l hl hhead ((mem_singleton.1 hlast).symm ▸ hv_nd) hact
    obtain ⟨S, huS, hvS, hdsep⟩ := hci_not
    let f : ∀ w : V, ((z : H₁.parents w) → Bool) → Bool → ℝ≥0 := fun w pa y ↦
      if h : w = v then
        if y = pa ⟨u, h ▸ H₁.mem_parents.2 huv⟩ then 1 else 0
      else (2⁻¹ : ℝ≥0)
    let p : (V → Bool) → ℝ≥0 := fun x ↦ ∏ w : V, f w (fun z ↦ x z.val) (x w)
    have hfac1 : FactorsOverDAG H₁ p := by
      refine ⟨f, fun w pa ↦ ?_, fun _ ↦ rfl⟩
      dsimp only [f]
      split_ifs with hw
      · cases pa ⟨u, hw ▸ H₁.mem_parents.2 huv⟩ <;> simp
      · norm_num
    have hfac2 : FactorsOverDAG H₂ p := (hme' p).1 hfac1
    have hci_p : CondIndep p {u} {v} S := d_separation_sound hfac2 hdsep
    let q : (V → Bool) → ℝ≥0 := fun x ↦ if x v = x u then (1 : ℝ≥0) else 0
    have hpq : p = ((2⁻¹ : ℝ≥0) ^ (Fintype.card V - 1)) • q := by
      ext x
      have hv_mem : v ∈ (univ : Finset V) := mem_univ v
      dsimp only [p]
      rw [← Finset.mul_prod_erase univ _ hv_mem]
      have hrest : ∏ w ∈ univ.erase v, f w (fun z ↦ x z.val) (x w) =
          (2⁻¹ : ℝ≥0) ^ (Fintype.card V - 1) := by
        have hterm : ∀ w ∈ univ.erase v, f w (fun z ↦ x z.val) (x w) = (2⁻¹ : ℝ≥0) := by
          intro w hw
          have hwv : w ≠ v := (mem_erase.1 hw).1
          simp [f, hwv]
        rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_erase_of_mem hv_mem,
          Finset.card_univ]
      rw [hrest]
      simp [f, q, Pi.smul_apply, smul_eq_mul, mul_comm]
    have hci_q : CondIndep q {u} {v} S := by
      rw [hpq] at hci_p
      exact (condIndep_smul_iff (pow_ne_zero _ (by norm_num))).1 hci_p
    exact not_condIndep_bool_eq huv_ne huS hvS hci_q
  refine ⟨hskel, ?_⟩
  suffices huc : ∀ H₁ H₂ : DAG V, MarkovEquivalent H₁ H₂ →
      (∀ u v, H₁.skeleton.Adj u v ↔ H₂.skeleton.Adj u v) →
      ∀ a b c, H₁.IsUnshieldedCollider a b c → H₂.IsUnshieldedCollider a b c by
    intro a b c
    exact ⟨huc G₁ G₂ hme hskel a b c,
      huc G₂ G₁ (fun {_X} _ p ↦ (hme p).symm) (fun u v ↦ (hskel u v).symm) a b c⟩
  intro H₁ H₂ hme' hskel' a b c ⟨hac, hab1, hcb1, hnot_ac⟩
  by_contra hnot_uc2
  have hadj_ab2 : H₂.skeleton.Adj a b := (hskel' a b).1 ((DAG.skeleton_adj H₁).2 (Or.inl hab1))
  have hadj_cb2 : H₂.skeleton.Adj c b := (hskel' c b).1 ((DAG.skeleton_adj H₁).2 (Or.inl hcb1))
  have hnot_ac2 : ¬ H₂.skeleton.Adj a c := fun h ↦ hnot_ac ((hskel' a c).2 h)
  have hnot_both2 : ¬ (H₂.edge a b ∧ H₂.edge c b) := fun h ↦
    hnot_uc2 ⟨hac, h.1, h.2, hnot_ac2⟩
  have hab_ne : a ≠ b := fun h ↦ H₁.irrefl b (h ▸ hab1)
  have hbc_ne : b ≠ c := fun h ↦ H₁.irrefl b (h ▸ hcb1)
  obtain ⟨rank₂, hrank₂⟩ := H₂.acyclic
  have hsep_ex : ∃ S : Finset V, a ∉ S ∧ b ∈ S ∧ c ∉ S ∧ H₂.IsDSeparated {a} {c} S := by
    by_cases hle : rank₂ a ≤ rank₂ c
    · have hbc2 : H₂.edge b c := by
        by_contra hnot_bc2
        have hcb2 : H₂.edge c b := ((DAG.skeleton_adj H₂).1 hadj_cb2).resolve_right hnot_bc2
        have hnot_ab2 : ¬ H₂.edge a b := fun h ↦ hnot_both2 ⟨h, hcb2⟩
        have hba2 : H₂.edge b a := ((DAG.skeleton_adj H₂).1 hadj_ab2).resolve_left hnot_ab2
        have h1 := hrank₂ _ _ hcb2
        have h2 := hrank₂ _ _ hba2
        omega
      have ha_nd : a ∈ H₂.nonDescendants c := by
        rw [DAG.mem_nonDescendants]
        intro hreach
        rcases Relation.reflTransGen_iff_eq_or_transGen.1 hreach with hca | htrans
        · exact hac hca
        · have := H₂.rank_lt_of_transGen hrank₂ htrans; omega
      have haS : a ∉ H₂.parents c := fun h ↦
        hnot_ac2 ((DAG.skeleton_adj H₂).2 (Or.inl (H₂.mem_parents.1 h)))
      have hbS : b ∈ H₂.parents c := H₂.mem_parents.2 hbc2
      have hcS : c ∉ H₂.parents c := fun h ↦ H₂.irrefl c (H₂.mem_parents.1 h)
      refine ⟨H₂.parents c, haS, hbS, hcS, ?_⟩
      intro l hl hhead hlast hact
      have hd := H₂.isDSeparated_nonDescendants c
      rw [DAG.isDSeparated_comm] at hd
      exact hd l hl ((mem_singleton.1 hhead).symm ▸ ha_nd) hlast hact
    · have hba2 : H₂.edge b a := by
        by_contra hnot_ba2
        have hab2 : H₂.edge a b := ((DAG.skeleton_adj H₂).1 hadj_ab2).resolve_right hnot_ba2
        have hnot_cb2 : ¬ H₂.edge c b := fun h ↦ hnot_both2 ⟨hab2, h⟩
        have hbc2 : H₂.edge b c := ((DAG.skeleton_adj H₂).1 hadj_cb2).resolve_left hnot_cb2
        have h1 := hrank₂ _ _ hab2
        have h2 := hrank₂ _ _ hbc2
        omega
      have hc_nd : c ∈ H₂.nonDescendants a := by
        rw [DAG.mem_nonDescendants]
        intro hreach
        rcases Relation.reflTransGen_iff_eq_or_transGen.1 hreach with hac' | htrans
        · exact hac hac'.symm
        · have := H₂.rank_lt_of_transGen hrank₂ htrans; omega
      have haS : a ∉ H₂.parents a := fun h ↦ H₂.irrefl a (H₂.mem_parents.1 h)
      have hbS : b ∈ H₂.parents a := H₂.mem_parents.2 hba2
      have hcS : c ∉ H₂.parents a := fun h ↦
        hnot_ac2 ((DAG.skeleton_adj H₂).2 (Or.inr (H₂.mem_parents.1 h)))
      refine ⟨H₂.parents a, haS, hbS, hcS, ?_⟩
      intro l hl hhead hlast hact
      have hd := H₂.isDSeparated_nonDescendants a
      exact hd l hl hhead ((mem_singleton.1 hlast).symm ▸ hc_nd) hact
  obtain ⟨S, haS, hbS, hcS, hdsep⟩ := hsep_ex
  let f : ∀ w : V, ((z : H₁.parents w) → Bool) → Bool → ℝ≥0 := fun w pa y ↦
    if h : w = b then
      if y = xor (pa ⟨a, h ▸ H₁.mem_parents.2 hab1⟩) (pa ⟨c, h ▸ H₁.mem_parents.2 hcb1⟩) then 1
      else 0
    else (2⁻¹ : ℝ≥0)
  let p : (V → Bool) → ℝ≥0 := fun x ↦ ∏ w : V, f w (fun z ↦ x z.val) (x w)
  have hfac1 : FactorsOverDAG H₁ p := by
    refine ⟨f, fun w pa ↦ ?_, fun _ ↦ rfl⟩
    dsimp only [f]
    split_ifs with hw
    · cases xor (pa ⟨a, hw ▸ H₁.mem_parents.2 hab1⟩) (pa ⟨c, hw ▸ H₁.mem_parents.2 hcb1⟩) <;>
        simp
    · norm_num
  have hfac2 : FactorsOverDAG H₂ p := (hme' p).1 hfac1
  have hci_p : CondIndep p {a} {c} S := d_separation_sound hfac2 hdsep
  let q : (V → Bool) → ℝ≥0 := fun x ↦ if x b = xor (x a) (x c) then (1 : ℝ≥0) else 0
  have hpq : p = ((2⁻¹ : ℝ≥0) ^ (Fintype.card V - 1)) • q := by
    ext x
    have hb_mem : b ∈ (univ : Finset V) := mem_univ b
    dsimp only [p]
    rw [← Finset.mul_prod_erase univ _ hb_mem]
    have hrest : ∏ w ∈ univ.erase b, f w (fun z ↦ x z.val) (x w) =
        (2⁻¹ : ℝ≥0) ^ (Fintype.card V - 1) := by
      have hterm : ∀ w ∈ univ.erase b, f w (fun z ↦ x z.val) (x w) = (2⁻¹ : ℝ≥0) := by
        intro w hw
        have hwb : w ≠ b := (mem_erase.1 hw).1
        simp [f, hwb]
      rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_erase_of_mem hb_mem,
        Finset.card_univ]
    rw [hrest]
    simp [f, q, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hci_q : CondIndep q {a} {c} S := by
    rw [hpq] at hci_p
    exact (condIndep_smul_iff (pow_ne_zero _ (by norm_num))).1 hci_p
  exact not_condIndep_bool_xor hab_ne hbc_ne hac haS hbS hcS hci_q

/-- **Theorem 17.13 (Verma–Pearl Characterization of Markov Equivalence)**
(Wasserman, *All of Statistics*): two DAGs on `V` are Markov equivalent (allow the exact same
factoring distributions) if and only if they have the same skeleton and the same unshielded
colliders. -/
theorem markovEquivalent_iff_sameSkeletonAndColliders (G₁ G₂ : DAG V) :
    MarkovEquivalent G₁ G₂ ↔ G₁.SameSkeletonAndUnshieldedColliders G₂ :=
  ⟨sameSkeletonAndUnshieldedColliders_of_markovEquivalent,
   fun h ↦ markovEquivalent_of_sameDSeparations
     (DAG.sameDSeparations_of_sameSkeletonAndUnshieldedColliders h)⟩

/-- Two DAGs are Markov equivalent if and only if they encode the exact same d-separations. -/
theorem markovEquivalent_iff_sameDSeparations (G₁ G₂ : DAG V) :
    MarkovEquivalent G₁ G₂ ↔ G₁.SameDSeparations G₂ :=
  ⟨fun h ↦ DAG.sameDSeparations_of_sameSkeletonAndUnshieldedColliders
      (sameSkeletonAndUnshieldedColliders_of_markovEquivalent h),
   markovEquivalent_of_sameDSeparations⟩

/-- Two DAGs have the same d-separations if and only if they have the same skeleton and the
same unshielded colliders. -/
theorem sameDSeparations_iff_sameSkeletonAndColliders (G₁ G₂ : DAG V) :
    G₁.SameDSeparations G₂ ↔ G₁.SameSkeletonAndUnshieldedColliders G₂ :=
  (markovEquivalent_iff_sameDSeparations G₁ G₂).symm.trans
    (markovEquivalent_iff_sameSkeletonAndColliders G₁ G₂)

/-- Universe-polymorphic lifting of `MarkovEquivalent`: if `G₁` and `G₂` are Markov
equivalent (tested over finite state spaces in `Type`), then they allow the exact same
factoring distributions over finite state spaces in *any* universe. -/
theorem factorsOverDAG_iff_of_markovEquivalent {G₁ G₂ : DAG V}
    (hme : MarkovEquivalent G₁ G₂) {X : V → Type*} [∀ v, Fintype (X v)]
    (p : (∀ v, X v) → ℝ≥0) :
    FactorsOverDAG G₁ p ↔ FactorsOverDAG G₂ p :=
  factorsOverDAG_iff_of_sameDSeparations
    ((markovEquivalent_iff_sameDSeparations G₁ G₂).1 hme) p

end MarkovEquivalence

section DSeparationComplete

/-! ### Completeness of d-Separation & Faithfulness (Wasserman, Theorem 17.10) -/

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `CondIndep` is invariant under changing the `DecidableEq` instances on the value spaces. -/
theorem condIndep_congr_dec {X : V → Type*} [∀ v, Fintype (X v)]
    (d₁ d₂ : ∀ v, DecidableEq (X v)) {p : (∀ v, X v) → ℝ≥0} {A B S : Finset V} :
    @CondIndep V _ _ X _ d₁ p A B S ↔ @CondIndep V _ _ X _ d₂ p A B S := by
  have hd : d₁ = d₂ := funext fun v ↦ Subsingleton.elim (d₁ v) (d₂ v)
  subst hd
  rfl

private theorem margin_const_bool (dec : ∀ _ : V, DecidableEq Bool)
    (T : Finset V) (x : V → Bool) :
    @margin V _ _ (fun _ ↦ Bool) _ dec (fun _ ↦ (1 : ℝ≥0)) T x =
      ((2 ^ (Fintype.card V - T.card) : ℕ) : ℝ≥0) := by
  have hd : dec = fun _ ↦ instDecidableEqBool := funext fun _ ↦ Subsingleton.elim _ _
  subst hd
  rw [@margin_const V _ _ (fun _ ↦ Bool) _ (fun _ ↦ instDecidableEqBool), mul_one]
  congr 1
  let e : {y : V → Bool // ∀ v ∈ T, y v = x v} ≃ ({w : V // w ∉ T} → Bool) :=
    { toFun := fun y w ↦ y.val w.val
      invFun := fun z ↦ ⟨fun v ↦ if hv : v ∈ T then x v else z ⟨v, hv⟩,
        fun v hv ↦ by simp [hv]⟩
      left_inv := fun y ↦ Subtype.ext (funext fun v ↦ by
        dsimp only
        split_ifs with hv
        · exact (y.property v hv).symm
        · rfl)
      right_inv := fun z ↦ funext fun w ↦ by
        dsimp only
        simp [w.property] }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool]
  have hsub : Fintype.card {w : V // w ∉ T} = Fintype.card V - T.card := by
    rw [Fintype.card_subtype (fun w : V ↦ w ∉ T)]
    have hfilt : (univ.filter fun w : V ↦ w ∉ T) = univ \ T := by
      ext w
      simp
    rw [hfilt, Finset.card_sdiff_of_subset (subset_univ T), Finset.card_univ]
  rw [hsub]

private theorem condIndep_const_bool_iff (dec : ∀ _ : V, DecidableEq Bool)
    {A B S : Finset V} :
    @CondIndep V _ _ (fun _ ↦ Bool) _ dec (fun _ ↦ (1 : ℝ≥0)) A B S ↔
      A ∩ B ⊆ S := by
  have hd : dec = fun _ ↦ instDecidableEqBool := funext fun _ ↦ Subsingleton.elim _ _
  subst hd
  rw [condIndep_iff]
  have hiff : (∀ x : V → Bool,
      margin (fun _ ↦ (1 : ℝ≥0)) S x * margin (fun _ ↦ (1 : ℝ≥0)) (A ∪ B ∪ S) x =
      margin (fun _ ↦ (1 : ℝ≥0)) (A ∪ S) x * margin (fun _ ↦ (1 : ℝ≥0)) (B ∪ S) x) ↔
      (Fintype.card V - S.card) + (Fintype.card V - (A ∪ B ∪ S).card) =
        (Fintype.card V - (A ∪ S).card) + (Fintype.card V - (B ∪ S).card) := by
    simp_rw [margin_const_bool]
    rw [forall_const]
    norm_cast
    rw [← pow_add, ← pow_add]
    exact Nat.pow_right_inj (by decide)
  rw [hiff]
  have hS : S.card ≤ Fintype.card V := Finset.card_le_univ S
  have hABS : (A ∪ B ∪ S).card ≤ Fintype.card V := Finset.card_le_univ _
  have hAS : (A ∪ S).card ≤ Fintype.card V := Finset.card_le_univ _
  have hBS : (B ∪ S).card ≤ Fintype.card V := Finset.card_le_univ _
  have hcu := Finset.card_union_add_card_inter (A ∪ S) (B ∪ S)
  have hu : (A ∪ S) ∪ (B ∪ S) = A ∪ B ∪ S := by
    ext v
    simp only [mem_union]
    tauto
  have hi : (A ∪ S) ∩ (B ∪ S) = (A ∩ B) ∪ S := by
    ext v
    simp only [mem_inter, mem_union]
    tauto
  rw [hu, hi] at hcu
  constructor
  · intro heq v hv
    rcases mem_inter.1 hv with ⟨hvA, hvB⟩
    by_contra hvS
    have hlt : S.card < ((A ∩ B) ∪ S).card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
        ⟨subset_union_right, fun h ↦ hvS (h ▸ mem_union_left S (mem_inter.2 ⟨hvA, hvB⟩))⟩)
    omega
  · intro hsub
    have heq_inter : (A ∩ B) ∪ S = S := union_eq_right.2 hsub
    rw [heq_inter] at hcu
    omega

private noncomputable def trailIdx {α : Type*} (l : List α) (v : α) : Option (Fin l.length) :=
  open Classical in
  if h : ∃ k : Fin l.length, l[k.val] = v then some (Classical.choose h) else none

private theorem trailIdx_eq_some_iff {α : Type*} {l : List α} (hl : l.Nodup)
    {v : α} {k : Fin l.length} :
    trailIdx l v = some k ↔ l[k.val] = v := by
  classical
  dsimp only [trailIdx]
  split_ifs with h
  · constructor
    · intro hsome
      have hk : Classical.choose h = k := Option.some.inj hsome
      rw [← hk]
      exact Classical.choose_spec h
    · intro hkv
      congr 1
      exact (List.nodup_iff_injective_getElem.1 hl) ((Classical.choose_spec h).trans hkv.symm)
  · constructor
    · intro hnone
      exact absurd hnone (by simp)
    · intro hkv
      exact False.elim (h ⟨k, hkv⟩)

private theorem trailIdx_eq_none_iff {α : Type*} {l : List α} {v : α} :
    trailIdx l v = none ↔ v ∉ l := by
  classical
  dsimp only [trailIdx]
  split_ifs with h
  · simp only [false_iff, not_not]
    obtain ⟨k, hk⟩ := h
    exact hk ▸ List.getElem_mem k.isLt
  · simp only [true_iff]
    intro hv
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hv
    exact h ⟨⟨k, hk⟩, rfl⟩

private def isColliderIdx (G : DAG V) (l : List V) (i : ℕ) : Prop :=
  if _h : 0 < i ∧ i + 1 < l.length then G.edge l[i - 1] l[i] ∧ G.edge l[i + 1] l[i] else False

private theorem isColliderIdx_iff {G : DAG V} {l : List V} {i : ℕ} :
    isColliderIdx G l i ↔
      ∃ (_h0 : 0 < i) (_h1 : i + 1 < l.length), G.edge l[i - 1] l[i] ∧ G.edge l[i + 1] l[i] := by
  dsimp only [isColliderIdx]
  split_ifs with h
  · exact ⟨fun ⟨e1, e2⟩ ↦ ⟨h.1, h.2, e1, e2⟩, fun ⟨_, _, e1, e2⟩ ↦ ⟨e1, e2⟩⟩
  · exact ⟨False.elim, fun ⟨h0, h1, _⟩ ↦ h ⟨h0, h1⟩⟩

private theorem not_isColliderIdx_zero (G : DAG V) (l : List V) :
    ¬ isColliderIdx G l 0 := by
  intro h
  obtain ⟨h0, _⟩ := isColliderIdx_iff.1 h
  exact Nat.lt_irrefl 0 h0

private theorem not_isColliderIdx_last (G : DAG V) (l : List V) :
    ¬ isColliderIdx G l (l.length - 1) := by
  intro h
  obtain ⟨_, h1, _⟩ := isColliderIdx_iff.1 h
  omega

private theorem not_isColliderIdx_pred_of_isColliderIdx {G : DAG V} {l : List V} {i : ℕ}
    (hi : isColliderIdx G l i) : ¬ isColliderIdx G l (i - 1) := by
  intro hp
  obtain ⟨h0, _, hi1, _⟩ := isColliderIdx_iff.1 hi
  obtain ⟨_, _, _, he2⟩ := isColliderIdx_iff.1 hp
  rw [DAG.list_getElem_congr (by omega) (by omega) (by omega : i - 1 + 1 = i)] at he2
  exact G.asymm hi1 he2

private def leftTrailPa (G : DAG V) (l : List V) (v : V) (k : Fin l.length)
    (hkv : l[k.val] = v) : Option (G.parents v) :=
  if h0 : 0 < k.val then
    if he : G.edge l[k.val - 1] l[k.val] then
      some ⟨l[k.val - 1], G.mem_parents.2 (hkv ▸ he)⟩
    else none
  else none

private def rightTrailPa (G : DAG V) (l : List V) (v : V) (k : Fin l.length)
    (hkv : l[k.val] = v) : Option (G.parents v) :=
  if h1 : k.val + 1 < l.length then
    if he : G.edge l[k.val + 1] l[k.val] then
      some ⟨l[k.val + 1], G.mem_parents.2 (hkv ▸ he)⟩
    else none
  else none

private theorem leftTrailPa_eq_some {G : DAG V} {l : List V} {v : V} {k : Fin l.length}
    {hkv : l[k.val] = v} (h0 : 0 < k.val) (he : G.edge l[k.val - 1] l[k.val]) :
    leftTrailPa G l v k hkv = some ⟨l[k.val - 1], G.mem_parents.2 (hkv ▸ he)⟩ := by
  simp [leftTrailPa, h0, he]

private theorem leftTrailPa_eq_none {G : DAG V} {l : List V} {v : V} {k : Fin l.length}
    {hkv : l[k.val] = v} (hnot : ¬ ∃ (_h0 : 0 < k.val), G.edge l[k.val - 1] l[k.val]) :
    leftTrailPa G l v k hkv = none := by
  dsimp only [leftTrailPa]
  split_ifs with h0 he
  · exact False.elim (hnot ⟨h0, he⟩)
  · rfl
  · rfl

private theorem rightTrailPa_eq_some {G : DAG V} {l : List V} {v : V} {k : Fin l.length}
    {hkv : l[k.val] = v} (h1 : k.val + 1 < l.length) (he : G.edge l[k.val + 1] l[k.val]) :
    rightTrailPa G l v k hkv = some ⟨l[k.val + 1], G.mem_parents.2 (hkv ▸ he)⟩ := by
  simp [rightTrailPa, h1, he]

private theorem rightTrailPa_eq_none {G : DAG V} {l : List V} {v : V} {k : Fin l.length}
    {hkv : l[k.val] = v} (hnot : ¬ ∃ (_h1 : k.val + 1 < l.length), G.edge l[k.val + 1] l[k.val]) :
    rightTrailPa G l v k hkv = none := by
  dsimp only [rightTrailPa]
  split_ifs with h1 he
  · exact False.elim (hnot ⟨h1, he⟩)
  · rfl
  · rfl

private noncomputable def cpdBit0 (G : DAG V) (l : List V) (hnodup : l.Nodup) (m : ℕ)
    (v : V) (pa : (u : G.parents v) → Bool × (Fin m → Bool)) (b : Bool) : ℝ≥0 :=
  match h : trailIdx l v with
  | none => if b = false then 1 else 0
  | some k =>
    have hkv : l[k.val] = v := (trailIdx_eq_some_iff hnodup).1 h
    match leftTrailPa G l v k hkv, rightTrailPa G l v k hkv with
    | some u₁, some u₂ => if b = xor (pa u₁).1 (pa u₂).1 then 1 else 0
    | some u₁, none => if b = (pa u₁).1 then 1 else 0
    | none, some u₂ => if b = (pa u₂).1 then 1 else 0
    | none, none => (2⁻¹ : ℝ≥0)

private theorem sum_cpdBit0 (G : DAG V) (l : List V) (hnodup : l.Nodup) (m : ℕ)
    (v : V) (pa : (u : G.parents v) → Bool × (Fin m → Bool)) :
    ∑ b : Bool, cpdBit0 G l hnodup m v pa b = 1 := by
  dsimp only [cpdBit0]
  split
  · simp
  · split <;> simp

private theorem cpdBit0_at_trail {G : DAG V} {l : List V} (hnodup : l.Nodup) (m : ℕ)
    (k : Fin l.length) (pa : (u : G.parents l[k.val]) → Bool × (Fin m → Bool)) (b : Bool) :
    cpdBit0 G l hnodup m l[k.val] pa b =
      match leftTrailPa G l l[k.val] k rfl, rightTrailPa G l l[k.val] k rfl with
      | some u₁, some u₂ => if b = xor (pa u₁).1 (pa u₂).1 then 1 else 0
      | some u₁, none => if b = (pa u₁).1 then 1 else 0
      | none, some u₂ => if b = (pa u₂).1 then 1 else 0
      | none, none => (2⁻¹ : ℝ≥0) := by
  have hk : trailIdx l l[k.val] = some k := (trailIdx_eq_some_iff hnodup).2 rfl
  dsimp only [cpdBit0]
  split
  · next h => exact absurd (h.symm.trans hk) (by simp)
  · next k' h =>
    have hkk' : k' = k := Option.some.inj (h.symm.trans hk)
    subst hkk'
    cases leftTrailPa G l l[k'.val] k' rfl <;>
      cases rightTrailPa G l l[k'.val] k' rfl <;> rfl

private theorem cpdBit0_not_mem {G : DAG V} {l : List V} (hnodup : l.Nodup) (m : ℕ)
    {v : V} (hv : v ∉ l) (pa : (u : G.parents v) → Bool × (Fin m → Bool)) (b : Bool) :
    cpdBit0 G l hnodup m v pa b = if b = false then 1 else 0 := by
  have hn : trailIdx l v = none := trailIdx_eq_none_iff.2 hv
  dsimp only [cpdBit0]
  split
  · rfl
  · next k h => exact absurd (h.symm.trans hn) (by simp)

private structure ColliderRelay (G : DAG V) (S : Finset V) (v : V) where
  q : List V
  hne : q ≠ []
  chain : q.IsChain G.edge
  nodup : q.Nodup
  head_eq : q.head hne = v
  last_mem : q.getLast hne ∈ S

private noncomputable def cpdRelay (G : DAG V) (l : List V) (S : Finset V)
    (relays : ∀ i : Fin l.length, isColliderIdx G l i.val → ColliderRelay G S l[i.val])
    (v : V) (i : Fin l.length) (pa : (u : G.parents v) → Bool × (Fin l.length → Bool))
    (b : Bool) : ℝ≥0 :=
  open Classical in
  if hi : isColliderIdx G l i.val then
    let r := relays i hi
    match h : trailIdx r.q v with
    | none => if b = false then 1 else 0
    | some t =>
      if ht0 : t.val = 0 then
        have hqt : r.q[t.val] = v := (trailIdx_eq_some_iff r.nodup).1 h
        have h0q : 0 < r.q.length := List.length_pos_of_ne_nil r.hne
        have hqt0 : r.q[0] = v := by simpa [ht0] using hqt
        have hlv : l[i.val] = v := by
          rwa [← List.head_eq_getElem_zero r.hne, r.head_eq] at hqt0
        have hc := isColliderIdx_iff.1 hi
        have _hi0 : 0 < i.val := hc.choose
        have _hi1 : i.val + 1 < l.length := hc.choose_spec.choose
        let u₁ : G.parents v := ⟨l[i.val - 1], G.mem_parents.2 (hlv ▸ hc.choose_spec.choose_spec.1)⟩
        let u₂ : G.parents v := ⟨l[i.val + 1], G.mem_parents.2 (hlv ▸ hc.choose_spec.choose_spec.2)⟩
        if b = xor (pa u₁).1 (pa u₂).1 then 1 else 0
      else
        have htpos : 0 < t.val := Nat.pos_of_ne_zero ht0
        have hed : G.edge r.q[t.val - 1] r.q[t.val] := by
          have hc := (List.isChain_iff_getElem.1 r.chain) (t.val - 1) (by omega)
          rwa [DAG.list_getElem_congr (by omega) (by omega) (by omega : t.val - 1 + 1 = t.val)]
            at hc
        have hqv : r.q[t.val] = v := (trailIdx_eq_some_iff r.nodup).1 h
        let u : G.parents v := ⟨r.q[t.val - 1], G.mem_parents.2 (hqv ▸ hed)⟩
        if b = (pa u).2 i then 1 else 0
  else
    if b = false then 1 else 0

private theorem sum_cpdRelay (G : DAG V) (l : List V) (S : Finset V)
    (relays : ∀ i : Fin l.length, isColliderIdx G l i.val → ColliderRelay G S l[i.val])
    (v : V) (i : Fin l.length) (pa : (u : G.parents v) → Bool × (Fin l.length → Bool)) :
    ∑ b : Bool, cpdRelay G l S relays v i pa b = 1 := by
  dsimp only [cpdRelay]
  split_ifs with hi
  · split
    · simp
    · split_ifs <;> simp
  · simp

private theorem cpdRelay_head {G : DAG V} {l : List V} {S : Finset V}
    {relays : ∀ i : Fin l.length, isColliderIdx G l i.val → ColliderRelay G S l[i.val]}
    {i : Fin l.length} (hi : isColliderIdx G l i.val)
    {h0 : 0 < i.val} {h1 : i.val + 1 < l.length}
    {he1 : G.edge l[i.val - 1] l[i.val]} {he2 : G.edge l[i.val + 1] l[i.val]}
    (pa : (u : G.parents l[i.val]) → Bool × (Fin l.length → Bool)) (b : Bool) :
    cpdRelay G l S relays l[i.val] i pa b =
      if b = xor (pa ⟨l[i.val - 1], G.mem_parents.2 he1⟩).1
          (pa ⟨l[i.val + 1], G.mem_parents.2 he2⟩).1 then 1 else 0 := by
  let r := relays i hi
  have h0q : 0 < r.q.length := List.length_pos_of_ne_nil r.hne
  have hq0 : r.q[0] = l[i.val] := by
    rw [← List.head_eq_getElem_zero r.hne, r.head_eq]
  have ht : trailIdx r.q l[i.val] = some ⟨0, h0q⟩ := (trailIdx_eq_some_iff r.nodup).2 hq0
  dsimp only [cpdRelay]
  rw [dite_eq_left hi]
  split
  · next h => exact absurd (h.symm.trans ht) (by simp)
  · next t h =>
    have htt : t = ⟨0, h0q⟩ := Option.some.inj (h.symm.trans ht)
    subst htt
    simp

private theorem cpdRelay_step {G : DAG V} {l : List V} {S : Finset V}
    {relays : ∀ i : Fin l.length, isColliderIdx G l i.val → ColliderRelay G S l[i.val]}
    {i : Fin l.length} (hi : isColliderIdx G l i.val)
    {t : ℕ} (ht0 : 0 < t) (ht : t < (relays i hi).q.length)
    (hed : G.edge (relays i hi).q[t - 1] (relays i hi).q[t])
    (pa : (u : G.parents (relays i hi).q[t]) → Bool × (Fin l.length → Bool)) (b : Bool) :
    cpdRelay G l S relays (relays i hi).q[t] i pa b =
      if b = (pa ⟨(relays i hi).q[t - 1], G.mem_parents.2 hed⟩).2 i then 1 else 0 := by
  let r := relays i hi
  have ht_idx : trailIdx r.q r.q[t] = some ⟨t, ht⟩ := (trailIdx_eq_some_iff r.nodup).2 rfl
  dsimp only [cpdRelay]
  rw [dite_eq_left hi]
  split
  · next h => exact absurd (h.symm.trans ht_idx) (by simp)
  · next t' h =>
    have htt : t' = ⟨t, ht⟩ := Option.some.inj (h.symm.trans ht_idx)
    subst htt
    rw [dite_eq_right ht0.ne']

private def isNonColliderVertex (G : DAG V) (l : List V) (v : V) : Prop :=
  ∃ k : Fin l.length, l[k.val] = v ∧ ¬ isColliderIdx G l k.val

private theorem isNonColliderVertex_at {G : DAG V} {l : List V} (hnodup : l.Nodup)
    (k : Fin l.length) :
    isNonColliderVertex G l l[k.val] ↔ ¬ isColliderIdx G l k.val := by
  constructor
  · rintro ⟨k', hk', hnc⟩
    have hkk' : k' = k := (List.nodup_iff_injective_getElem.1 hnodup) hk'
    exact hkk' ▸ hnc
  · exact fun hnc ↦ ⟨k, rfl, hnc⟩

private theorem not_condIndep_of_activeTrail {G : DAG V} {A B S : Finset V}
    (hsub : A ∩ B ⊆ S) {l : List V} (hl : l ≠ []) (hhead : l.head hl ∈ A)
    (hlast : l.getLast hl ∈ B) (hact : G.IsActiveTrail S l) :
    ∃ (Y : Type) (_ : Fintype Y) (p : (V → Y) → ℝ≥0),
      FactorsOverDAG G p ∧
        ¬ @CondIndep V _ _ (fun _ ↦ Y) _ (fun _ ↦ Classical.decEq Y) p A B S := by
  classical
  rcases hact with ⟨hnodup, _, hchain, hnoncol, hcol⟩
  have hnoncol' : ∀ i (hi : i < l.length), l[i] ∈ S → isColliderIdx G l i := fun i hi his ↦
    isColliderIdx_iff.2 (hnoncol i hi his)
  have hrel_ex : ∀ i : Fin l.length, isColliderIdx G l i.val →
      Nonempty (ColliderRelay G S l[i.val]) := by
    intro i hi
    obtain ⟨h0, h1, he1, he2⟩ := isColliderIdx_iff.1 hi
    obtain ⟨s, hs, hreach⟩ := hcol i.val h0 h1 he1 he2
    obtain ⟨q, hq, hq_chain, hq_head, hq_last⟩ := G.directedChain_of_isReachable hreach
    exact ⟨⟨q, hq, hq_chain, G.nodup_of_isChain_edge hq_chain, hq_head, hq_last ▸ hs⟩⟩
  let relays : ∀ i : Fin l.length, isColliderIdx G l i.val → ColliderRelay G S l[i.val] :=
    fun i hi ↦ Classical.choice (hrel_ex i hi)
  let Y : Type := Bool × (Fin l.length → Bool)
  let f : ∀ v : V, ((u : G.parents v) → Y) → Y → ℝ≥0 := fun v pa y ↦
    cpdBit0 G l hnodup l.length v pa y.1 *
      ∏ i : Fin l.length, cpdRelay G l S relays v i pa (y.2 i)
  let p : (V → Y) → ℝ≥0 := fun w ↦ ∏ v : V, f v (fun u ↦ w u.val) (w v)
  have hfac : FactorsOverDAG G p := by
    refine ⟨f, fun v pa ↦ ?_, fun _ ↦ rfl⟩
    dsimp only [f]
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [sum_cpdBit0, one_mul, ← Fintype.prod_sum]
    refine Finset.prod_eq_one fun i _ ↦ sum_cpdRelay G l S relays v i pa
  let x : V → Y := fun _ ↦ (false, fun _ ↦ false)
  let y : V → Y := fun v ↦ (decide (isNonColliderVertex G l v), fun _ ↦ false)
  have hx1 : ∀ v, (x v).1 = false := fun _ ↦ rfl
  have hx2 : ∀ v i, (x v).2 i = false := fun _ _ ↦ rfl
  have hy2 : ∀ v i, (y v).2 i = false := fun _ _ ↦ rfl
  have hpx : 0 < p x := by
    refine Finset.prod_pos fun v _ ↦ mul_pos ?_ (Finset.prod_pos fun i _ ↦ ?_)
    · dsimp only [cpdBit0]
      split
      · simp [hx1]
      · split <;> simp [hx1]
    · dsimp only [cpdRelay]
      split
      · split
        · simp [hx2]
        · split
          · simp [hx1, hx2]
          · simp [hx2]
      · simp [hx2]
  have hy_at : ∀ (k : Fin l.length),
      (y l[k.val]).1 = decide (¬ isColliderIdx G l k.val) := by
    intro k
    by_cases h : isColliderIdx G l k.val <;>
      simp [y, isNonColliderVertex_at hnodup k, h]
  have hpy : 0 < p y := by
    refine Finset.prod_pos fun v _ ↦ mul_pos ?_ (Finset.prod_pos fun i _ ↦ ?_)
    · rcases h : trailIdx l v with _ | k
      · have hv : v ∉ l := trailIdx_eq_none_iff.1 h
        rw [cpdBit0_not_mem hnodup l.length hv]
        have hnc : ¬ isNonColliderVertex G l v := by
          rintro ⟨k, rfl, _⟩
          exact hv (List.getElem_mem k.isLt)
        simp [y, hnc]
      · have hkv : l[k.val] = v := (trailIdx_eq_some_iff hnodup).1 h
        subst hkv
        rw [cpdBit0_at_trail]
        by_cases hcol_k : isColliderIdx G l k.val
        · obtain ⟨h0, h1, he1, he2⟩ := isColliderIdx_iff.1 hcol_k
          rw [leftTrailPa_eq_some h0 he1, rightTrailPa_eq_some h1 he2]
          have hncL : ¬ isColliderIdx G l (k.val - 1) :=
            not_isColliderIdx_pred_of_isColliderIdx hcol_k
          have hncR : ¬ isColliderIdx G l (k.val + 1) := by
            intro hcR
            have hcR' := not_isColliderIdx_pred_of_isColliderIdx hcR
            rw [show k.val + 1 - 1 = k.val by omega] at hcR'
            exact hcR' hcol_k
          have hy0 : (y l[k.val]).1 = false := by simp [hy_at k, hcol_k]
          have hyL : (y l[k.val - 1]).1 = true := by
            rw [hy_at ⟨k.val - 1, by omega⟩]
            exact decide_eq_true hncL
          have hyR : (y l[k.val + 1]).1 = true := by
            rw [hy_at ⟨k.val + 1, h1⟩]
            exact decide_eq_true hncR
          simp [hy0, hyL, hyR]
        · have hy0 : (y l[k.val]).1 = true := by simpa [hy_at k] using hcol_k
          rcases eq_or_ne (leftTrailPa G l l[k.val] k rfl) none with hL | hL
          · rcases eq_or_ne (rightTrailPa G l l[k.val] k rfl) none with hR | hR
            · rw [hL, hR]
              norm_num
            · obtain ⟨u₂, hu₂⟩ := Option.ne_none_iff_exists'.1 hR
              rw [hL, hu₂]
              have hk1 : ∃ h1 : k.val + 1 < l.length, G.edge l[k.val + 1] l[k.val] := by
                dsimp only [rightTrailPa] at hu₂
                split_ifs at hu₂ with h1 he
                exact ⟨h1, he⟩
              have hu₂_val : u₂.val = l[k.val + 1]'hk1.choose := by
                dsimp only [rightTrailPa] at hu₂
                split_ifs at hu₂ with h1 he
                exact congrArg Subtype.val (Option.some.inj hu₂).symm
              have hncR : ¬ isColliderIdx G l (k.val + 1) := by
                intro hcR
                obtain ⟨_, _, he_rev, _⟩ := isColliderIdx_iff.1 hcR
                rw [DAG.list_getElem_congr (by omega) (by omega)
                  (by omega : k.val + 1 - 1 = k.val)] at he_rev
                exact G.asymm hk1.choose_spec he_rev
              have hyR : (y u₂.val).1 = true := by
                rw [hu₂_val, hy_at ⟨k.val + 1, hk1.choose⟩]
                exact decide_eq_true hncR
              simp [hy0, hyR]
          · obtain ⟨u₁, hu₁⟩ := Option.ne_none_iff_exists'.1 hL
            have hk0 : ∃ h0 : 0 < k.val, G.edge l[k.val - 1] l[k.val] := by
              dsimp only [leftTrailPa] at hu₁
              split_ifs at hu₁ with h0 he
              exact ⟨h0, he⟩
            have hu₁_val : u₁.val = l[k.val - 1] := by
              dsimp only [leftTrailPa] at hu₁
              split_ifs at hu₁ with h0 he
              exact congrArg Subtype.val (Option.some.inj hu₁).symm
            have hR : rightTrailPa G l l[k.val] k rfl = none := by
              refine rightTrailPa_eq_none ?_
              rintro ⟨h1, he2⟩
              exact hcol_k (isColliderIdx_iff.2 ⟨hk0.choose, h1, hk0.choose_spec, he2⟩)
            rw [hu₁, hR]
            have hncL : ¬ isColliderIdx G l (k.val - 1) := by
              intro hcL
              obtain ⟨_, _, _, he_rev⟩ := isColliderIdx_iff.1 hcL
              rw [DAG.list_getElem_congr (by omega) (by omega)
                (by omega : k.val - 1 + 1 = k.val)] at he_rev
              exact G.asymm hk0.choose_spec he_rev
            have hyL : (y u₁.val).1 = true := by
              rw [hu₁_val, hy_at ⟨k.val - 1, by omega⟩]
              exact decide_eq_true hncL
            simp [hy0, hyL]
    · dsimp only [cpdRelay]
      split
      · next hi =>
        split
        · simp [hy2]
        · next t h =>
          split
          · next ht0 =>
            have hncL : ¬ isColliderIdx G l (i.val - 1) :=
              not_isColliderIdx_pred_of_isColliderIdx hi
            have hc_i := isColliderIdx_iff.1 hi
            have h1 : i.val + 1 < l.length := hc_i.choose_spec.choose
            have hncR : ¬ isColliderIdx G l (i.val + 1) := by
              intro hcR
              have hcR' := not_isColliderIdx_pred_of_isColliderIdx hcR
              rw [show i.val + 1 - 1 = i.val by omega] at hcR'
              exact hcR' hi
            have hyL : (y l[i.val - 1]).1 = true := by
              rw [hy_at ⟨i.val - 1, by omega⟩]
              exact decide_eq_true hncL
            have hyR : (y l[i.val + 1]).1 = true := by
              rw [hy_at ⟨i.val + 1, h1⟩]
              exact decide_eq_true hncR
            have hlv : l[i.val] = v := by
              have hqt : (relays i hi).q[t.val] = v :=
                (trailIdx_eq_some_iff (relays i hi).nodup).1 h
              have _h0q : 0 < (relays i hi).q.length :=
                List.length_pos_of_ne_nil (relays i hi).hne
              have hqt0 : (relays i hi).q[0] = v := by simpa [ht0] using hqt
              rwa [← List.head_eq_getElem_zero (relays i hi).hne,
                (relays i hi).head_eq] at hqt0
            subst hlv
            simp [hyL, hyR, hy2]
          · simp [hy2]
      · simp [hy2]
  have hyS : ∀ s ∈ S, y s = x s := by
    intro s hs
    apply Prod.ext
    · dsimp only [y, x]
      have hnc : ¬ isNonColliderVertex G l s := by
        rintro ⟨k, hks, hknc⟩
        exact hknc (hnoncol' k.val k.isLt (hks ▸ hs))
      simp [hnc]
    · rfl
  have hlen_pos : 0 < l.length := List.length_pos_of_ne_nil hl
  have hprop : ∀ w : V → Y, 0 < p w → (∀ s ∈ S, w s = x s) →
      (w l[l.length - 1]).1 = (w l[0]).1 := by
    intro w hpw hwS
    have hf_ne : ∀ v, f v (fun u ↦ w u.val) (w v) ≠ 0 := by
      intro v hv0
      have hp0 : p w = 0 := Finset.prod_eq_zero (mem_univ v) hv0
      exact hpw.ne' hp0
    have hbit0_ne : ∀ v, cpdBit0 G l hnodup l.length v (fun u ↦ w u.val) (w v).1 ≠ 0 := by
      intro v hv0
      apply hf_ne v
      dsimp only [f]
      rw [hv0, zero_mul]
    have hrel_ne : ∀ v i, cpdRelay G l S relays v i (fun u ↦ w u.val) ((w v).2 i) ≠ 0 := by
      intro v i hv0
      apply hf_ne v
      dsimp only [f]
      rw [Finset.prod_eq_zero (mem_univ i) hv0, mul_zero]
    have hcol_jump : ∀ i : Fin l.length, isColliderIdx G l i.val →
        ∀ (_h1 : i.val + 1 < l.length), (w l[i.val - 1]).1 = (w l[i.val + 1]).1 := by
      intro i hi h1_i
      let r := relays i hi
      have hr_false : ∀ d t (ht : t < r.q.length), r.q.length - 1 - t = d →
          (w r.q[t]).2 i = false := by
        intro d
        induction d with
        | zero =>
          intro t ht hd
          have htlast : t = r.q.length - 1 := by omega
          subst htlast
          have hmemS : r.q[r.q.length - 1] ∈ S := by
            rw [← List.getLast_eq_getElem r.hne]
            exact r.last_mem
          rw [hwS _ hmemS]
        | succ d ih =>
          intro t ht hd
          have ht1 : t + 1 < r.q.length := by omega
          have hnext := ih (t + 1) ht1 (by omega)
          dsimp only [r] at ht1
          have hed : G.edge (relays i hi).q[t] (relays i hi).q[t + 1] :=
            (List.isChain_iff_getElem.1 (relays i hi).chain) t ht1
          have hed' : G.edge (relays i hi).q[(t + 1) - 1] (relays i hi).q[t + 1] := by
            rwa [DAG.list_getElem_congr (by omega) (by omega) (by omega : t + 1 - 1 = t)]
          have hne0 := hrel_ne r.q[t + 1] i
          have hstep := cpdRelay_step (relays := relays) hi (by omega : 0 < t + 1) ht1 hed'
            (fun u ↦ w u.val) ((w (relays i hi).q[t + 1]).2 i)
          dsimp only [r] at hne0
          rw [hstep] at hne0
          have heq : (w r.q[t + 1]).2 i = (w r.q[t]).2 i := by
            by_contra hneq
            exact hne0 (ite_eq_right_iff.2 fun h ↦ absurd h hneq)
          exact heq.symm.trans hnext
      have h0q : 0 < r.q.length := List.length_pos_of_ne_nil r.hne
      have hhead_false : (w l[i.val]).2 i = false := by
        have hq0 : r.q[0] = l[i.val] := by
          rw [← List.head_eq_getElem_zero r.hne, r.head_eq]
        rw [← hq0]
        exact hr_false (r.q.length - 1 - 0) 0 h0q rfl
      obtain ⟨h0, _, he1, he2⟩ := isColliderIdx_iff.1 hi
      have hne0 := hrel_ne l[i.val] i
      rw [cpdRelay_head hi (h0 := h0) (h1 := h1_i) (he1 := he1) (he2 := he2)] at hne0
      have hxor : (w l[i.val]).2 i = xor (w l[i.val - 1]).1 (w l[i.val + 1]).1 := by
        by_contra hneq
        exact hne0 (ite_eq_right_iff.2 fun h ↦ absurd h hneq)
      rw [hhead_false] at hxor
      cases hL : (w l[i.val - 1]).1 <;> cases hR : (w l[i.val + 1]).1 <;>
        simp [hL, hR] at hxor <;> rfl
    have hwalk_eq : ∀ j (hj : j < l.length), ¬ isColliderIdx G l j →
        (w l[j]).1 = (w l[0]).1 := by
      intro j
      induction j using Nat.strong_induction_on with
      | ind j ih =>
        intro hj hnc
        rcases Nat.eq_zero_or_pos j with rfl | hjpos
        · rfl
        · by_cases hc_prev : isColliderIdx G l (j - 1)
          · obtain ⟨h0p, h1p, _, _⟩ := isColliderIdx_iff.1 hc_prev
            have hnc2 : ¬ isColliderIdx G l (j - 2) := by
              have := not_isColliderIdx_pred_of_isColliderIdx hc_prev
              rwa [show j - 1 - 1 = j - 2 by omega] at this
            have ih2 := ih (j - 2) (by omega) (by omega) hnc2
            have hjump := hcol_jump ⟨j - 1, by omega⟩ hc_prev (by dsimp only; omega)
            dsimp only at hjump
            rw [DAG.list_getElem_congr (by omega) (by omega) (by omega : j - 1 - 1 = j - 2),
              DAG.list_getElem_congr (by omega) (by omega) (by omega : j - 1 + 1 = j)] at hjump
            exact hjump.symm.trans ih2
          · have ih1 := ih (j - 1) (by omega) (by omega) hc_prev
            have hadj := (List.isChain_iff_getElem.1 hchain) (j - 1) (by omega)
            rw [DAG.skeleton_adj,
              DAG.list_getElem_congr (by omega) (by omega) (by omega : j - 1 + 1 = j)] at hadj
            rcases hadj with hed | hed
            · let k : Fin l.length := ⟨j, hj⟩
              have hL : leftTrailPa G l l[k.val] k rfl =
                  some ⟨l[j - 1], G.mem_parents.2 hed⟩ :=
                leftTrailPa_eq_some hjpos hed
              have hR : rightTrailPa G l l[k.val] k rfl = none := by
                refine rightTrailPa_eq_none ?_
                rintro ⟨h1, heR⟩
                exact hnc (isColliderIdx_iff.2 ⟨hjpos, h1, hed, heR⟩)
              have hne0 := hbit0_ne l[j]
              change cpdBit0 G l hnodup l.length l[k.val] (fun u ↦ w u.val) (w l[k.val]).1 ≠ 0
                at hne0
              rw [cpdBit0_at_trail, hL, hR] at hne0
              dsimp only [k] at hne0
              have heq : (w l[j]).1 = (w l[j - 1]).1 := by
                by_contra hneq
                exact hne0 (ite_eq_right_iff.2 fun h ↦ absurd h hneq)
              exact heq.trans ih1
            · let k : Fin l.length := ⟨j - 1, by omega⟩
              have hk_val : k.val = j - 1 := rfl
              have hk1 : k.val + 1 < l.length := by rw [hk_val]; omega
              have he' : G.edge l[k.val + 1] l[k.val] := by
                rwa [DAG.list_getElem_congr (by omega) (by omega) (by omega : k.val + 1 = j)]
              have hR : rightTrailPa G l l[k.val] k rfl =
                  some ⟨l[k.val + 1], G.mem_parents.2 he'⟩ :=
                rightTrailPa_eq_some hk1 he'
              have hL : leftTrailPa G l l[k.val] k rfl = none := by
                refine leftTrailPa_eq_none ?_
                rintro ⟨h0, heL⟩
                exact hc_prev (isColliderIdx_iff.2 ⟨h0, hk1, heL, he'⟩)
              have hne0 := hbit0_ne l[j - 1]
              change cpdBit0 G l hnodup l.length l[k.val] (fun u ↦ w u.val) (w l[k.val]).1 ≠ 0
                at hne0
              rw [cpdBit0_at_trail, hL, hR] at hne0
              dsimp only [k] at hne0
              have heq : (w l[j - 1]).1 = (w l[j - 1 + 1]).1 := by
                by_contra hneq
                exact hne0 (ite_eq_right_iff.2 fun h ↦ absurd h hneq)
              rw [DAG.list_getElem_congr (by omega) (by omega) (by omega : j - 1 + 1 = j)] at heq
              exact heq.symm.trans ih1
    exact hwalk_eq (l.length - 1) (by omega) (not_isColliderIdx_last G l)
  refine ⟨Y, inferInstance, p, hfac, ?_⟩
  intro hci
  have hci' : CondIndep p A B S := (condIndep_congr_dec _ _).1 hci
  let z : V → Y := fun v ↦ if v ∈ A ∪ S then x v else y v
  have hAt := condIndep_iff.1 hci' z
  have hmS : 0 < margin p S z := by
    refine hpx.trans_le (le_margin.trans_eq (dependsOn_margin fun v hv ↦ ?_))
    dsimp only [z]
    split_ifs with h
    · rfl
    · exact absurd (mem_union_right A (Finset.mem_coe.1 hv)) h
  have hmAS : 0 < margin p (A ∪ S) z := by
    refine hpx.trans_le (le_margin.trans_eq (dependsOn_margin fun v hv ↦ ?_))
    dsimp only [z]
    split_ifs with h
    · rfl
    · exact absurd (Finset.mem_coe.1 hv) h
  have hmBS : 0 < margin p (B ∪ S) z := by
    refine hpy.trans_le (le_margin.trans_eq (dependsOn_margin fun v hv ↦ ?_))
    dsimp only [z]
    have hv' : v ∈ B ∪ S := Finset.mem_coe.1 hv
    split_ifs with hvAS
    · by_cases hvS : v ∈ S
      · exact hyS v hvS
      · have hvA : v ∈ A := (mem_union.1 hvAS).resolve_right hvS
        have hvB : v ∈ B := (mem_union.1 hv').resolve_right hvS
        exact hyS v (hsub (mem_inter.2 ⟨hvA, hvB⟩))
    · rfl
  have hmABS : margin p (A ∪ B ∪ S) z = 0 := by
    rw [margin_def, Finset.sum_eq_zero_iff]
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    by_contra hpw0
    have hpw : 0 < p w := pos_iff_ne_zero.2 hpw0
    have hwS : ∀ s ∈ S, w s = x s := fun s hs ↦ by
      have hs1 := hw s (mem_union_right _ hs)
      simpa [z, hs] using hs1
    have heq_ends := hprop w hpw hwS
    have hl0_memA : l[0] ∈ A := by
      rwa [← List.head_eq_getElem_zero hl]
    have h0_eq : w l[0] = x l[0] := by
      have h0_z := hw l[0] (mem_union_left _ (mem_union_left _ hl0_memA))
      simpa [z, hl0_memA] using h0_z
    have hlast_memB : l[l.length - 1] ∈ B := by
      rwa [← List.getLast_eq_getElem hl]
    have hlast_notS : l[l.length - 1] ∉ S := fun hmem ↦
      not_isColliderIdx_last G l (hnoncol' (l.length - 1)
        (Nat.sub_lt (List.length_pos_of_ne_nil hl) one_pos) hmem)
    have hlast_notA : l[l.length - 1] ∉ A := fun hmem ↦
      hlast_notS (hsub (mem_inter.2 ⟨hmem, hlast_memB⟩))
    have hlast_eq : w l[l.length - 1] = y l[l.length - 1] := by
      have hl_z := hw l[l.length - 1] (mem_union_left _ (mem_union_right _ hlast_memB))
      simpa [z, hlast_notA, hlast_notS] using hl_z
    have hx0 : (x l[0]).1 = false := rfl
    have hylast : (y l[l.length - 1]).1 = true := by
      have hpos_len : 0 < l.length := List.length_pos_of_ne_nil hl
      have hk_last : (y l[(⟨l.length - 1, by omega⟩ : Fin l.length).val]).1 =
          decide (¬ isColliderIdx G l (l.length - 1)) := hy_at ⟨l.length - 1, by omega⟩
      simpa [not_isColliderIdx_last G l] using hk_last
    rw [h0_eq, hlast_eq, hx0, hylast] at heq_ends
    exact absurd heq_ends (by decide)
  rw [hmABS, mul_zero] at hAt
  exact (mul_pos hmAS hmBS).ne hAt

open Classical in
/-- **Theorem 17.10 — Completeness of d-Separation** (Wasserman, *All of Statistics*):
if `A` and `B` are not d-separated by `S` in `G`, then there exists a finite state space `Y`
and a probability distribution `p : (V → Y) → ℝ≥0` factoring over `G` such that `A ⊥ B | S`
fails under `p`. -/
theorem d_separation_complete {G : DAG V} {A B S : Finset V}
    (hnot : ¬ G.IsDSeparated A B S) :
    ∃ (Y : Type) (_ : Fintype Y) (p : (V → Y) → ℝ≥0),
      FactorsOverDAG G p ∧ ¬ CondIndep p A B S := by
  by_cases hsub : A ∩ B ⊆ S
  · have hex : ∃ (l : List V) (hl : l ≠ []),
        l.head hl ∈ A ∧ l.getLast hl ∈ B ∧ G.IsActiveTrail S l := by
      by_contra hnone
      apply hnot
      intro l hl hhead hlast hact
      exact hnone ⟨l, hl, hhead, hlast, hact⟩
    obtain ⟨l, hl, hhead, hlast, hact⟩ := hex
    obtain ⟨Y, hfin, p, hfac, hnotci⟩ := not_condIndep_of_activeTrail hsub hl hhead hlast hact
    refine ⟨Y, hfin, p, hfac, fun hci ↦ hnotci ?_⟩
    exact (condIndep_congr_dec _ _).1 hci
  · let f : ∀ v : V, ((u : G.parents v) → Bool) → Bool → ℝ≥0 := fun _ _ _ ↦ (2⁻¹ : ℝ≥0)
    let p : (V → Bool) → ℝ≥0 := fun w ↦ ∏ v : V, f v (fun u ↦ w u.val) (w v)
    have hfac : FactorsOverDAG G p := ⟨f, fun _ _ ↦ by norm_num [Fintype.sum_bool], fun _ ↦ rfl⟩
    have hp_eq : p = ((2⁻¹ : ℝ≥0) ^ Fintype.card V) • (fun _ : V → Bool ↦ (1 : ℝ≥0)) := by
      ext w
      simp [p, f, Pi.smul_apply, smul_eq_mul]
    refine ⟨Bool, inferInstance, p, hfac, fun hci ↦ hsub ?_⟩
    have hci' : @CondIndep V _ _ (fun _ ↦ Bool) _ (fun _ ↦ instDecidableEqBool) p A B S :=
      (condIndep_congr_dec _ _).1 hci
    rw [hp_eq] at hci'
    have hci1 := (condIndep_smul_iff (pow_ne_zero _ (by norm_num))).1 hci'
    exact (condIndep_const_bool_iff _).1 hci1

/-- **Theorem 17.10 (Full Soundness & Completeness of d-Separation)** (Wasserman,
*All of Statistics*): `A` and `B` are d-separated by `S` in `G` if and only if `A ⊥ B | S`
holds for every finite state space `Y` and every distribution `p : (V → Y) → ℝ≥0` factoring over
`G`. -/
theorem d_separation_iff_forall_factorsOverDAG {G : DAG V} {A B S : Finset V} :
    G.IsDSeparated A B S ↔
      ∀ (Y : Type) [Fintype Y] [DecidableEq Y] (p : (V → Y) → ℝ≥0),
        FactorsOverDAG G p → CondIndep p A B S := by
  constructor
  · intro hsep Y _ _ p hfac
    exact d_separation_sound hfac hsep
  · intro h
    by_contra hnot
    obtain ⟨Y, hfin, p, hfac, hnotci⟩ := d_separation_complete hnot
    exact hnotci ((condIndep_congr_dec _ _).1
      (@h Y hfin (Classical.decEq Y) p hfac))

/-- Heterogeneous-alphabet version of `d_separation_iff_forall_factorsOverDAG`: `A` and `B` are
d-separated by `S` in `G` if and only if `A ⊥ B | S` holds for all finite state spaces
`X : V → Type` and all laws `p : (∀ v, X v) → ℝ≥0` factoring over `G`. -/
theorem d_separation_iff_forall_factorsOverDAG_pi {G : DAG V} {A B S : Finset V} :
    G.IsDSeparated A B S ↔
      ∀ {X : V → Type} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
        (p : (∀ v, X v) → ℝ≥0), FactorsOverDAG G p → CondIndep p A B S := by
  constructor
  · intro hsep X _ _ p hfac
    exact d_separation_sound hfac hsep
  · intro h
    by_contra hnot
    obtain ⟨Y, _, p, hfac, hnotci⟩ := d_separation_complete hnot
    exact hnotci ((condIndep_congr_dec _ _).1
      (@h (fun _ ↦ Y) _ (fun _ ↦ Classical.decEq Y) p hfac))

/-- A distribution `p : (V → Y) → ℝ≥0` factoring over a DAG `G` is **faithful** to `G`
(Wasserman, Section 17.3 / Theorem 17.10) if `p` exhibits no conditional independences beyond
those entailed by d-separation in `G`. Because `A` and `B` are not assumed disjoint here,
degenerate deterministic distributions fail faithfulness even on edgeless nonempty graphs via
`{v} ⊥ {v} | ∅`; see `IsFaithfulDisjoint` for the pairwise-disjoint variant. -/
def IsFaithful (G : DAG V) {Y : Type*} [Fintype Y] [DecidableEq Y]
    (p : (V → Y) → ℝ≥0) : Prop :=
  FactorsOverDAG G p ∧ ∀ A B S, CondIndep p A B S → G.IsDSeparated A B S

/-- Heterogeneous-alphabet version of `IsFaithful`: a law `p : (∀ v, X v) → ℝ≥0` factoring over
`G` is **faithful** to `G` if every conditional independence `A ⊥ B | S` under `p` is entailed
by d-separation in `G`. -/
def IsFaithfulPi (G : DAG V) {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    (p : (∀ v, X v) → ℝ≥0) : Prop :=
  FactorsOverDAG G p ∧ ∀ A B S, CondIndep p A B S → G.IsDSeparated A B S

/-- Disjoint-set version of faithfulness (matching Wasserman / `Ch18` convention): a law
`p : (V → Y) → ℝ≥0` factoring over `G` is faithful on pairwise disjoint triples `(A, B, S)` if
`CondIndep p A B S` implies `G.IsDSeparated A B S` whenever `A`, `B`, `S` are pairwise
disjoint. -/
def IsFaithfulDisjoint (G : DAG V) {Y : Type*} [Fintype Y] [DecidableEq Y]
    (p : (V → Y) → ℝ≥0) : Prop :=
  FactorsOverDAG G p ∧
    ∀ A B S, Disjoint A B → Disjoint A S → Disjoint B S →
      CondIndep p A B S → G.IsDSeparated A B S

/-- **Theorem 17.10 (Faithful Characterization)** (Wasserman, *All of Statistics*): under any
distribution `p : (V → Y) → ℝ≥0` faithful to `G`, `A` and `B` are d-separated by `S` in `G` if
and only if `A ⊥ B | S` under `p`. -/
theorem d_separation_iff_condIndep_of_faithful {G : DAG V} {Y : Type*} [Fintype Y]
    [DecidableEq Y] {p : (V → Y) → ℝ≥0} (hp : IsFaithful G p) {A B S : Finset V} :
    G.IsDSeparated A B S ↔ CondIndep p A B S :=
  ⟨fun hsep ↦ d_separation_sound hp.1 hsep, fun hci ↦ hp.2 A B S hci⟩

/-- **Theorem 17.10 (Faithful Characterization, Heterogeneous Alphabets)**: under any law
`p : (∀ v, X v) → ℝ≥0` satisfying `IsFaithfulPi G p`, `A` and `B` are d-separated by `S` in `G`
if and only if `A ⊥ B | S` under `p`. -/
theorem d_separation_iff_condIndep_of_faithful_pi {G : DAG V} {X : V → Type*}
    [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {p : (∀ v, X v) → ℝ≥0}
    (hp : IsFaithfulPi G p) {A B S : Finset V} :
    G.IsDSeparated A B S ↔ CondIndep p A B S :=
  ⟨fun hsep ↦ d_separation_sound hp.1 hsep, fun hci ↦ hp.2 A B S hci⟩

/-- Under a law `p : (V → Y) → ℝ≥0` satisfying `IsFaithfulDisjoint G p`, d-separation and
conditional independence agree on every pairwise disjoint triple `(A, B, S)`. -/
theorem d_separation_iff_condIndep_of_faithfulDisjoint {G : DAG V} {Y : Type*} [Fintype Y]
    [DecidableEq Y] {p : (V → Y) → ℝ≥0} (hp : IsFaithfulDisjoint G p) {A B S : Finset V}
    (hAB : Disjoint A B) (hAS : Disjoint A S) (hBS : Disjoint B S) :
    G.IsDSeparated A B S ↔ CondIndep p A B S :=
  ⟨fun hsep ↦ d_separation_sound hp.1 hsep, fun hci ↦ hp.2 A B S hAB hAS hBS hci⟩

/-- A distribution `p : (V → Y) → ℝ≥0` is faithful to `G` if and only if it factors over `G`
and its conditional independences coincide exactly with d-separation in `G`. -/
theorem isFaithful_iff {G : DAG V} {Y : Type*} [Fintype Y] [DecidableEq Y]
    {p : (V → Y) → ℝ≥0} :
    IsFaithful G p ↔
      FactorsOverDAG G p ∧ ∀ A B S, G.IsDSeparated A B S ↔ CondIndep p A B S :=
  ⟨fun hp ↦ ⟨hp.1, fun _ _ _ ↦ d_separation_iff_condIndep_of_faithful hp⟩,
   fun ⟨hfac, hiff⟩ ↦ ⟨hfac, fun A B S hci ↦ (hiff A B S).2 hci⟩⟩

/-- A distribution `p : (∀ v, X v) → ℝ≥0` satisfies `IsFaithfulPi G p` if and only if it
factors over `G` and its conditional independences coincide with d-separation in `G`. -/
theorem isFaithfulPi_iff {G : DAG V} {X : V → Type*} [∀ v, Fintype (X v)]
    [∀ v, DecidableEq (X v)] {p : (∀ v, X v) → ℝ≥0} :
    IsFaithfulPi G p ↔
      FactorsOverDAG G p ∧ ∀ A B S, G.IsDSeparated A B S ↔ CondIndep p A B S :=
  ⟨fun hp ↦ ⟨hp.1, fun _ _ _ ↦ d_separation_iff_condIndep_of_faithful_pi hp⟩,
   fun ⟨hfac, hiff⟩ ↦ ⟨hfac, fun A B S hci ↦ (hiff A B S).2 hci⟩⟩

private theorem not_isDSeparated_of_edge {G : DAG V} {u v : V} (huv : G.edge u v) :
    ¬ G.IsDSeparated {u} {v} ∅ := by
  have huv_ne : u ≠ v := fun heq ↦ G.irrefl v (heq ▸ huv)
  intro hsep
  refine hsep [u, v] (by simp) (by simp) (by simp) ?_
  refine ⟨List.nodup_cons.2 ⟨by simp [huv_ne], List.nodup_singleton v⟩, by simp, ?_, ?_, ?_⟩
  · exact List.isChain_cons_cons.2
      ⟨(DAG.skeleton_adj G).2 (Or.inl huv), List.isChain_singleton _⟩
  · intro i hi his
    simp at his
  · intro i h0 h1
    simp only [List.length_cons, List.length_nil] at h1
    omega

private theorem exists_pointMassFalse_factorsOverDAG (G : DAG V) :
    ∃ p : (V → Bool) → ℝ≥0,
      FactorsOverDAG G p ∧ ∀ A B : Finset V, CondIndep p A B ∅ := by
  let f : ∀ w : V, ((u : G.parents w) → Bool) → Bool → ℝ≥0 :=
    fun _ _ b ↦ if b = false then 1 else 0
  let p : (V → Bool) → ℝ≥0 := fun w ↦ ∏ u : V, f u (fun z ↦ w z.val) (w u)
  have hfac : FactorsOverDAG G p := ⟨f, fun _ _ ↦ by simp [f], fun _ ↦ rfl⟩
  have hp_nz : ∀ w, p w ≠ 0 → ∀ u, w u = false := by
    intro w hpw u
    by_contra hu
    apply hpw
    refine Finset.prod_eq_zero (mem_univ u) ?_
    simp [f, hu]
  refine ⟨p, hfac, fun A B ↦ condIndep_of_determined fun y z hy hz _ w _ ↦ ?_⟩
  rw [hp_nz y hy w, hp_nz z hz w]

/-- A DAG `G` on `V` has a non-faithful factoring Boolean distribution if and only if `V` is
nonempty. -/
theorem exists_nonfaithful_distribution_iff (G : DAG V) :
    (∃ p : (V → Bool) → ℝ≥0, FactorsOverDAG G p ∧ ¬ IsFaithful G p) ↔ Nonempty V := by
  constructor
  · rintro ⟨p, hfac, hnf⟩
    by_contra hempty
    have hEmpty : IsEmpty V := not_nonempty_iff.1 hempty
    apply hnf
    refine ⟨hfac, fun A B S _ l hl _ _ _ ↦ ?_⟩
    exact hEmpty.false (l.head hl)
  · rintro ⟨v⟩
    obtain ⟨p, hfac, hci⟩ := exists_pointMassFalse_factorsOverDAG G
    have hnot_sep : ¬ G.IsDSeparated {v} {v} ∅ := by
      intro hsep
      refine hsep [v] (by simp) (by simp) (by simp) ?_
      refine ⟨List.nodup_singleton v, by simp, List.isChain_singleton v, ?_, ?_⟩
      · intro i hi his
        simp at his
      · intro i h0 h1
        simp only [List.length_singleton] at h1
        omega
    exact ⟨p, hfac, fun hf ↦ hnot_sep (hf.2 {v} {v} ∅ (hci {v} {v}))⟩

/-- A DAG `G` on `V` has a non-`IsFaithfulDisjoint` factoring Boolean distribution if and only if
`G` has at least one directed edge. On an edgeless DAG, every disjoint triple `(A, B, S)` is
d-separated, whereas on any edge `u → v` the point mass at `false` fails faithfulness on
`{u}`, `{v}`, `∅`. -/
theorem exists_disjoint_nonfaithful_distribution_iff (G : DAG V) :
    (∃ p : (V → Bool) → ℝ≥0, FactorsOverDAG G p ∧ ¬ IsFaithfulDisjoint G p) ↔
      ∃ u v, G.edge u v := by
  constructor
  · rintro ⟨p, hfac, hnf⟩
    by_contra hno
    push Not at hno
    apply hnf
    refine ⟨hfac, fun A B S hAB _ _ _ l hl hhead hlast ⟨_, _, hchain, _, _⟩ ↦ ?_⟩
    have hpos_len : 0 < l.length := List.length_pos_of_ne_nil hl
    have h2 : 1 < l.length := by
      by_contra hle
      have hlen1 : l.length = 1 := by omega
      have hl0A : l[0] ∈ A := by rwa [← List.head_eq_getElem_zero hl]
      have hl0B : l[0] ∈ B := by
        have : l.getLast hl = l[0] := by
          rw [List.getLast_eq_getElem hl]
          exact DAG.list_getElem_congr (by omega) (by omega) (by omega)
        rwa [← this]
      exact Finset.disjoint_left.1 hAB hl0A hl0B
    have hadj := (List.isChain_iff_getElem.1 hchain) 0 h2
    rw [DAG.skeleton_adj] at hadj
    rcases hadj with hed | hed
    · exact hno l[0] l[1] hed
    · exact hno l[1] l[0] hed
  · rintro ⟨u, v, huv⟩
    obtain ⟨p, hfac, hci⟩ := exists_pointMassFalse_factorsOverDAG G
    have huv_ne : u ≠ v := fun heq ↦ G.irrefl v (heq ▸ huv)
    refine ⟨p, hfac, fun hf ↦ not_isDSeparated_of_edge huv ?_⟩
    exact hf.2 {u} {v} ∅ (Finset.disjoint_singleton.2 huv_ne)
      (disjoint_empty_right _) (disjoint_empty_right _) (hci {u} {v})

/-- A DAG `G` on `V` has a strictly positive non-faithful factoring Boolean distribution if
and only if `G` has at least one directed edge. -/
theorem exists_pos_nonfaithful_distribution_iff (G : DAG V) :
    (∃ p : (V → Bool) → ℝ≥0,
      (∀ x, 0 < p x) ∧ FactorsOverDAG G p ∧ ¬ IsFaithful G p) ↔
      ∃ u v, G.edge u v := by
  constructor
  · rintro ⟨p, hpos, hfac, hnf⟩
    by_contra hno
    push Not at hno
    apply hnf
    refine ⟨hfac, fun A B S hci l hl hhead hlast ⟨_, _, hchain, hnoncol, _⟩ ↦ ?_⟩
    have hlen1 : l.length = 1 := by
      by_contra hne1
      have hpos_len : 0 < l.length := List.length_pos_of_ne_nil hl
      have h2 : 1 < l.length := by omega
      have hadj := (List.isChain_iff_getElem.1 hchain) 0 h2
      rw [DAG.skeleton_adj] at hadj
      rcases hadj with hed | hed
      · exact hno l[0] l[1] hed
      · exact hno l[1] l[0] hed
    have hl0A : l[0] ∈ A := by rwa [← List.head_eq_getElem_zero hl]
    have hl0B : l[0] ∈ B := by
      have : l.getLast hl = l[0] := by
        rw [List.getLast_eq_getElem hl]
        exact DAG.list_getElem_congr (by omega) (by omega) (by omega)
      rwa [← this]
    have hl0S : l[0] ∉ S := fun hs ↦ by
      obtain ⟨h0, _⟩ := hnoncol 0 (by omega) hs
      omega
    have : Nonempty (V → Bool) := ⟨fun _ ↦ false⟩
    have hsub := CondIndep.subsingleton_of_pos hci hpos hl0A hl0B hl0S
    exact Bool.false_ne_true (Subsingleton.elim false true)
  · rintro ⟨u, v, huv⟩
    let f : ∀ w : V, ((z : G.parents w) → Bool) → Bool → ℝ≥0 := fun _ _ _ ↦ (2⁻¹ : ℝ≥0)
    let p : (V → Bool) → ℝ≥0 := fun w ↦ ∏ z : V, f z (fun r ↦ w r.val) (w z)
    have hfac : FactorsOverDAG G p := ⟨f, fun _ _ ↦ by norm_num [Fintype.sum_bool], fun _ ↦ rfl⟩
    have hpos : ∀ x, 0 < p x := fun x ↦ Finset.prod_pos fun _ _ ↦ by norm_num [f]
    have hp_eq : p = ((2⁻¹ : ℝ≥0) ^ Fintype.card V) • (fun _ : V → Bool ↦ (1 : ℝ≥0)) := by
      ext w
      simp [p, f, Pi.smul_apply, smul_eq_mul]
    have huv_ne : u ≠ v := fun heq ↦ G.irrefl v (heq ▸ huv)
    have hci : CondIndep p {u} {v} ∅ := by
      rw [hp_eq]
      refine (condIndep_smul_iff (pow_ne_zero _ (by norm_num))).2 ?_
      rw [condIndep_const_bool_iff]
      intro w hw
      simp only [mem_inter, mem_singleton] at hw
      exact False.elim (huv_ne (hw.1.symm.trans hw.2))
    exact ⟨p, hpos, hfac, fun hf ↦ not_isDSeparated_of_edge huv (hf.2 {u} {v} ∅ hci)⟩

end DSeparationComplete

section ContinuousDensityDAG

/-! ### General Product-Measure, `CondIndepFun`, and Gaussian DAG Models (`17.1`–`17.13`) -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

section MeasureConditionalIndependence

variable {V : Type*} {X : V → Type*} [∀ v, MeasurableSpace (X v)]

@[instance_reducible]
private def subSigma (X : V → Type*) [∀ v, MeasurableSpace (X v)] (S : Finset V) :
    MeasurableSpace (∀ v, X v) :=
  MeasurableSpace.comap (fun (x : ∀ v, X v) (v : {v : V // v ∈ S}) ↦ x v.val) inferInstance

private lemma subSigma_eq_iSup (S : Finset V) :
    subSigma X S = ⨆ (v : V) (_ : v ∈ S), MeasurableSpace.comap (fun x ↦ x v) inferInstance := by
  dsimp only [subSigma]
  change (⨆ u : {u : V // u ∈ S},
      MeasurableSpace.comap (fun (y : ∀ w : {w : V // w ∈ S}, X w.val) ↦ y u) inferInstance).comap
      (fun (x : ∀ v, X v) (u : {u : V // u ∈ S}) ↦ x u.val) = _
  rw [MeasurableSpace.comap_iSup]
  simp_rw [MeasurableSpace.comap_comp]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun u ↦ ?_
    exact le_iSup₂ (f := fun v (_ : v ∈ S) ↦
      MeasurableSpace.comap (fun (x : ∀ w, X w) ↦ x v) inferInstance) u.val u.property
  · refine iSup₂_le fun v hv ↦ ?_
    exact le_iSup (fun u : {u : V // u ∈ S} ↦
      MeasurableSpace.comap (fun (x : ∀ w, X w) ↦ x u.val) inferInstance) ⟨v, hv⟩

private lemma subSigma_le_pi (S : Finset V) :
    subSigma X S ≤ MeasurableSpace.pi :=
  (Measurable.of_eval fun (v : {v : V // v ∈ S}) ↦ measurable_pi_apply v.val).comap_le

private lemma subSigma_union [DecidableEq V] (A B : Finset V) :
    subSigma X (A ∪ B) = subSigma X A ⊔ subSigma X B := by
  rw [subSigma_eq_iSup, subSigma_eq_iSup, subSigma_eq_iSup]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun v hv ↦ ?_
    rcases mem_union.1 hv with hvA | hvB
    · exact le_sup_of_le_left (le_iSup₂ (f := fun w _ ↦
        MeasurableSpace.comap (fun (x : ∀ u, X u) ↦ x w) inferInstance) v hvA)
    · exact le_sup_of_le_right (le_iSup₂ (f := fun w _ ↦
        MeasurableSpace.comap (fun (x : ∀ u, X u) ↦ x w) inferInstance) v hvB)
  · refine sup_le ?_ ?_
    · refine iSup₂_le fun v hvA ↦ ?_
      exact le_iSup₂ (f := fun w _ ↦
        MeasurableSpace.comap (fun (x : ∀ u, X u) ↦ x w) inferInstance) v (mem_union_left B hvA)
    · refine iSup₂_le fun v hvB ↦ ?_
      exact le_iSup₂ (f := fun w _ ↦
        MeasurableSpace.comap (fun (x : ∀ u, X u) ↦ x w) inferInstance) v (mem_union_right A hvB)

/-- **Measure-Theoretic Conditional Independence `X_A ⊥ X_B | X_S`** (Wasserman, Definition 17.1):
for any finite probability (or finite) measure `P` on `∀ v, X v` with standard Borel coordinates,
the coordinate projections onto `A` and `B` are conditionally independent given `X_S` under
`ProbabilityTheory.CondIndepFun`. -/
def ProbCondIndep {V : Type*} [DecidableEq V] {X : V → Type*} [∀ v, MeasurableSpace (X v)]
    [Fintype V] [∀ v, StandardBorelSpace (X v)]
    (P : Measure (∀ v, X v)) [IsFiniteMeasure P] (A B S : Finset V) : Prop :=
  CondIndepFun
    (MeasurableSpace.comap (fun (x : ∀ v, X v) (v : {v : V // v ∈ S}) ↦ x v.val) inferInstance)
    (Measurable.comap_le (Measurable.of_eval fun v ↦ measurable_pi_apply v.val))
    (fun (x : ∀ v, X v) (v : {v : V // v ∈ A}) ↦ x v.val)
    (fun (x : ∀ v, X v) (v : {v : V // v ∈ B}) ↦ x v.val) P

/-- Bridge from `Ch18.DensityCondIndep` on `(Measure.pi μ).withDensity (f ·)` to `ProbCondIndep`
(`ProbabilityTheory.CondIndepFun`) on general standard Borel product spaces. -/
theorem densityCondIndep_imp_probCondIndep {V : Type*} [Fintype V] [DecidableEq V]
    {X : V → Type*} [∀ v, MeasurableSpace (X v)] [∀ v, StandardBorelSpace (X v)]
    (μ : ∀ v, Measure (X v)) [∀ v, SigmaFinite (μ v)] [∀ v, NeZero (μ v)]
    {f : (∀ v, X v) → ℝ≥0} (hf : Measurable f) (hpos : ∀ x, 0 < f x)
    (hfin : ∀ T x, Ch18.densityMargin μ f T x ≠ ⊤)
    {A B S : Finset V} (hAB : Disjoint A B) (hAS : Disjoint A S) (hBS : Disjoint B S)
    (hCI : Ch18.DensityCondIndep μ f A B S)
    [IsProbabilityMeasure ((Measure.pi μ).withDensity fun x ↦ (f x : ℝ≥0∞))] :
    ProbCondIndep ((Measure.pi μ).withDensity fun x ↦ (f x : ℝ≥0∞)) A B S :=
  Ch18.densityCondIndep_imp_condIndepFun μ hf hpos hfin hAB hAS hBS hCI

/-- Bridge between general counting-measure `Ch18.DensityCondIndep` and finite `CondIndep`. -/
theorem densityCondIndep_count_iff {V : Type*} [Fintype V] [DecidableEq V]
    {X : V → Type*} [∀ v, MeasurableSpace (X v)] [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    [∀ v, MeasurableSingletonClass (X v)] (f : (∀ v, X v) → ℝ≥0) (A B S : Finset V) :
    Ch18.DensityCondIndep (fun _ ↦ Measure.count) f A B S ↔ CondIndep f A B S :=
  Ch18.densityCondIndep_count_iff_condIndep f A B S

private def interPi (m₁ m₂ : MeasurableSpace Ω) : Set (Set Ω) :=
  {E : Set Ω | ∃ s t, MeasurableSet[m₁] s ∧ MeasurableSet[m₂] t ∧ s ∩ t = E}

private lemma isPiSystem_interPi (m₁ m₂ : MeasurableSpace Ω) :
    IsPiSystem (interPi m₁ m₂) := by
  rintro _ ⟨s₁, t₁, hs₁, ht₁, rfl⟩ _ ⟨s₂, t₂, hs₂, ht₂, rfl⟩ _
  exact ⟨s₁ ∩ s₂, t₁ ∩ t₂, hs₁.inter hs₂, ht₁.inter ht₂, by ac_rfl⟩

private lemma sup_eq_generateFrom_interPi {Ω : Type*} (m₁ m₂ : MeasurableSpace Ω) :
    m₁ ⊔ m₂ = MeasurableSpace.generateFrom (interPi m₁ m₂) := by
  have hm1 : m₁ ≤ m₁ ⊔ m₂ := le_sup_left
  have hm2 : m₂ ≤ m₁ ⊔ m₂ := le_sup_right
  refine le_antisymm (sup_le ?_ ?_) (MeasurableSpace.generateFrom_le ?_)
  · intro s hs
    exact MeasurableSpace.measurableSet_generateFrom ⟨s, Set.univ, hs, .univ, Set.inter_univ s⟩
  · intro t ht
    exact MeasurableSpace.measurableSet_generateFrom ⟨Set.univ, t, .univ, ht, Set.univ_inter t⟩
  · rintro _ ⟨s, t, hs, ht, rfl⟩
    exact (hm1 s hs).inter (hm2 t ht)

private lemma forall_setIntegral_eq_of_interPi {Ω : Type*} {m₁ m₂ : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ)
    {μ : Measure Ω} [IsFiniteMeasure μ]
    {g₁ g₂ : Ω → ℝ} (hg₁ : Integrable g₁ μ) (hg₂ : Integrable g₂ μ)
    (hinter : ∀ s t, MeasurableSet[m₁] s → MeasurableSet[m₂] t →
      ∫ x in s ∩ t, g₁ x ∂μ = ∫ x in s ∩ t, g₂ x ∂μ) :
    ∀ E : Set Ω, MeasurableSet[m₁ ⊔ m₂] E →
      ∫ x in E, g₁ x ∂μ = ∫ x in E, g₂ x ∂μ := by
  intro E hE
  have hle : m₁ ⊔ m₂ ≤ mΩ := sup_le hm₁ hm₂
  have hinter_all : ∀ s (hs : MeasurableSet[m₁ ⊔ m₂] s),
      ∫ x in s, g₁ x ∂μ = ∫ x in s, g₂ x ∂μ := by
    refine MeasurableSpace.induction_on_inter
      (sup_eq_generateFrom_interPi m₁ m₂) (isPiSystem_interPi m₁ m₂)
      (by simp) ?_ ?_ ?_
    · rintro _ ⟨s, t, hs, ht, rfl⟩
      exact hinter s t hs ht
    · intro u hu ih
      have hu0 : MeasurableSet u := hle u hu
      have h1 := setIntegral_compl hu0 hg₁
      have h2 := setIntegral_compl hu0 hg₂
      have huniv : ∫ x in Set.univ, g₁ x ∂μ = ∫ x in Set.univ, g₂ x ∂μ := by
        simpa [Set.univ_inter] using hinter Set.univ Set.univ .univ .univ
      simp only [setIntegral_univ] at huniv
      linarith
    · intro f hdisj hfm ih
      have hf0 : ∀ i, MeasurableSet (f i) := fun i ↦ hle (f i) (hfm i)
      rw [integral_iUnion hf0 hdisj hg₁.integrableOn,
        integral_iUnion hf0 hdisj hg₂.integrableOn]
      exact tsum_congr ih
  exact hinter_all E hE

private lemma norm_le_one_of_condExp_indicator {Ω : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] (hm : m ≤ mΩ) (μ : Measure Ω) [IsFiniteMeasure μ]
    {s : Set Ω} (hs : MeasurableSet s) :
    ∀ᵐ ω ∂μ, ‖(μ⟦s | m⟧) ω‖ ≤ 1 := by
  have hind_nn : 0 ≤ᵐ[μ] s.indicator (fun _ ↦ (1 : ℝ)) :=
    Filter.Eventually.of_forall fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω
  have hind_le : s.indicator (fun _ ↦ (1 : ℝ)) ≤ᵐ[μ] fun _ ↦ (1 : ℝ) :=
    Filter.Eventually.of_forall fun ω ↦ by
      by_cases hω : ω ∈ s <;> simp [hω]
  have hf_int : Integrable (s.indicator (fun _ ↦ (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hs
  have h0 : 0 ≤ᵐ[μ] μ⟦s | m⟧ := condExp_nonneg hind_nn
  have h1 : μ⟦s | m⟧ ≤ᵐ[μ] fun _ ↦ (1 : ℝ) := by
    have hconst : μ[fun _ : Ω ↦ (1 : ℝ) | m] = fun _ ↦ (1 : ℝ) := condExp_const hm (1 : ℝ)
    exact (condExp_mono hf_int (integrable_const (1 : ℝ)) hind_le).trans_eq
      (Filter.EventuallyEq.of_eq hconst)
  filter_upwards [h0, h1] with ω hω0 hω1
  rw [Real.norm_of_nonneg hω0]
  exact hω1

private lemma condExp_sup_eq_of_condIndep {Ω : Type*} {mS mA mB : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (hmS : mS ≤ mΩ) (hmA : mA ≤ mΩ) (hmB : mB ≤ mΩ)
    (h : CondIndep mS mA mB hmS μ) {sA : Set Ω} (hsA : MeasurableSet[mA] sA) :
    μ⟦sA | mS ⊔ mB⟧ =ᵐ[μ] μ⟦sA | mS⟧ := by
  have hci := (condIndep_iff mS mA mB hmS hmA hmB μ).1 h
  have hf_int : Integrable (sA.indicator (fun _ ↦ (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator (hmA sA hsA)
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (sup_le hmS hmB) hf_int
    (fun s _ _ ↦ integrable_condExp.integrableOn) ?_ ?_
  · intro E hE _
    refine forall_setIntegral_eq_of_interPi hmS hmB integrable_condExp hf_int ?_ E hE
    intro s t hs ht
    have ht_ind_int : Integrable (t.indicator (fun _ ↦ (1 : ℝ))) μ :=
      (integrable_const (1 : ℝ)).indicator (hmB t ht)
    have hmul_lhs :
        μ[μ⟦sA | mS⟧ * t.indicator (fun _ ↦ (1 : ℝ)) | mS] =ᵐ[μ]
          μ⟦sA | mS⟧ * μ⟦t | mS⟧ :=
      condExp_stronglyMeasurable_mul_of_bound hmS stronglyMeasurable_condExp ht_ind_int
        1 (norm_le_one_of_condExp_indicator hmS μ (hmA sA hsA))
    have hci_sAt : μ⟦sA ∩ t | mS⟧ =ᵐ[μ] μ⟦sA | mS⟧ * μ⟦t | mS⟧ := hci sA t hsA ht
    have h_lhs_eq :
        ∫ x in s ∩ t, (μ⟦sA | mS⟧) x ∂μ =
          ∫ x in s, (μ⟦sA | mS⟧ * t.indicator (fun _ ↦ (1 : ℝ))) x ∂μ := by
      rw [Set.inter_comm s t, ← Measure.restrict_restrict (hmB t ht),
        ← integral_indicator (hmB t ht)]
      refine setIntegral_congr_ae (hmS s hs) (Filter.Eventually.of_forall fun x _ ↦ ?_)
      by_cases hxt : x ∈ t <;> simp [hxt]
    have h_rhs_eq :
        ∫ x in s ∩ t, sA.indicator (fun _ ↦ (1 : ℝ)) x ∂μ =
          ∫ x in s, (sA ∩ t).indicator (fun _ ↦ (1 : ℝ)) x ∂μ := by
      rw [Set.inter_comm s t, ← Measure.restrict_restrict (hmB t ht),
        ← integral_indicator (hmB t ht)]
      refine setIntegral_congr_ae (hmS s hs) (Filter.Eventually.of_forall fun x _ ↦ ?_)
      by_cases hxA : x ∈ sA <;> by_cases hxt : x ∈ t <;> simp [hxA, hxt]
    have h_sAt_int : Integrable ((sA ∩ t).indicator (fun _ ↦ (1 : ℝ))) μ :=
      (integrable_const (1 : ℝ)).indicator ((hmA sA hsA).inter (hmB t ht))
    have h_mul_int : Integrable (μ⟦sA | mS⟧ * t.indicator (fun _ ↦ (1 : ℝ))) μ := by
      have hbd : ∀ᵐ x ∂μ, ‖(μ⟦sA | mS⟧) x‖ ≤ 1 :=
        norm_le_one_of_condExp_indicator hmS μ (hmA sA hsA)
      refine Integrable.bdd_mul ht_ind_int ?_ hbd
      exact (stronglyMeasurable_condExp.mono hmS).aestronglyMeasurable
    calc ∫ x in s ∩ t, (μ⟦sA | mS⟧) x ∂μ
        = ∫ x in s, (μ⟦sA | mS⟧ * t.indicator (fun _ ↦ (1 : ℝ))) x ∂μ := h_lhs_eq
      _ = ∫ x in s, (μ[μ⟦sA | mS⟧ * t.indicator (fun _ ↦ (1 : ℝ)) | mS]) x ∂μ :=
          (setIntegral_condExp hmS h_mul_int hs).symm
      _ = ∫ x in s, (μ⟦sA | mS⟧ * μ⟦t | mS⟧) x ∂μ :=
          setIntegral_congr_ae (hmS s hs) (hmul_lhs.mono fun _ hx _ ↦ hx)
      _ = ∫ x in s, (μ⟦sA ∩ t | mS⟧) x ∂μ :=
          setIntegral_congr_ae (hmS s hs) (hci_sAt.symm.mono fun _ hx _ ↦ hx)
      _ = ∫ x in s, (sA ∩ t).indicator (fun _ ↦ (1 : ℝ)) x ∂μ :=
          setIntegral_condExp hmS h_sAt_int hs
      _ = ∫ x in s ∩ t, sA.indicator (fun _ ↦ (1 : ℝ)) x ∂μ := h_rhs_eq.symm
  · have hsm : StronglyMeasurable[mS ⊔ mB] (μ⟦sA | mS⟧) :=
      stronglyMeasurable_condExp.mono (le_sup_left : mS ≤ mS ⊔ mB)
    exact hsm.aestronglyMeasurable

private lemma condIndep_weakUnion_sigma {Ω : Type*} {mS mA mB mD : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (hmS : mS ≤ mΩ) (hmA : mA ≤ mΩ) (hmB : mB ≤ mΩ) (hmD : mD ≤ mΩ)
    (h : CondIndep mS mA (mB ⊔ mD) hmS μ) :
    CondIndep (mS ⊔ mB) mA mD (sup_le hmS hmB) μ := by
  have hmSB : mS ⊔ mB ≤ mΩ := sup_le hmS hmB
  have hci := (condIndep_iff mS mA (mB ⊔ mD) hmS hmA (sup_le hmB hmD) μ).1 h
  have hAB : CondIndep mS mA mB hmS μ := condIndep_of_condIndep_of_le_right h le_sup_left
  refine (condIndep_iff (mS ⊔ mB) mA mD hmSB hmA hmD μ).2 fun sA sD hsA hsD ↦ ?_
  have hA_sup : μ⟦sA | mS ⊔ mB⟧ =ᵐ[μ] μ⟦sA | mS⟧ :=
    condExp_sup_eq_of_condIndep hmS hmA hmB hAB hsA
  have hf_int : Integrable ((sA ∩ sD).indicator (fun _ ↦ (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator ((hmA sA hsA).inter (hmD sD hsD))
  have hsD_int : Integrable (sD.indicator (fun _ ↦ (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator (hmD sD hsD)
  have hprod_int : Integrable (μ⟦sA | mS⟧ * sD.indicator (fun _ ↦ (1 : ℝ))) μ := by
    refine Integrable.bdd_mul hsD_int ?_ (norm_le_one_of_condExp_indicator hmS μ (hmA sA hsA))
    exact (stronglyMeasurable_condExp.mono hmS).aestronglyMeasurable
  have hcond_eq :
      μ⟦sA ∩ sD | mS ⊔ mB⟧ =ᵐ[μ] μ[μ⟦sA | mS⟧ * sD.indicator (fun _ ↦ (1 : ℝ)) | mS ⊔ mB] := by
    symm
    refine ae_eq_condExp_of_forall_setIntegral_eq hmSB hf_int
      (fun s _ _ ↦ integrable_condExp.integrableOn) ?_
      stronglyMeasurable_condExp.aestronglyMeasurable
    intro E hE _
    rw [setIntegral_condExp hmSB hprod_int hE]
    refine forall_setIntegral_eq_of_interPi hmS hmB hprod_int hf_int ?_ E hE
    intro s t hs ht
    have hD_le : mD ≤ mB ⊔ mD := le_sup_right
    have hB_le : mB ≤ mB ⊔ mD := le_sup_left
    have hDt_m : MeasurableSet[mB ⊔ mD] (sD ∩ t) := (hD_le sD hsD).inter (hB_le t ht)
    have hDt_ind_int : Integrable ((sD ∩ t).indicator (fun _ ↦ (1 : ℝ))) μ :=
      (integrable_const (1 : ℝ)).indicator ((hmD sD hsD).inter (hmB t ht))
    have h_lhs :
        ∫ x in s ∩ t, (μ⟦sA | mS⟧ * sD.indicator (fun _ ↦ (1 : ℝ))) x ∂μ =
          ∫ x in s, (μ⟦sA | mS⟧ * (sD ∩ t).indicator (fun _ ↦ (1 : ℝ))) x ∂μ := by
      rw [Set.inter_comm s t, ← Measure.restrict_restrict (hmB t ht),
        ← integral_indicator (hmB t ht)]
      refine setIntegral_congr_ae (hmS s hs) (Filter.Eventually.of_forall fun x _ ↦ ?_)
      by_cases hxt : x ∈ t <;> by_cases hxD : x ∈ sD <;> simp [hxt, hxD]
    have h_rhs :
        ∫ x in s ∩ t, (sA ∩ sD).indicator (fun _ ↦ (1 : ℝ)) x ∂μ =
          ∫ x in s, (sA ∩ (sD ∩ t)).indicator (fun _ ↦ (1 : ℝ)) x ∂μ := by
      rw [Set.inter_comm s t, ← Measure.restrict_restrict (hmB t ht),
        ← integral_indicator (hmB t ht)]
      refine setIntegral_congr_ae (hmS s hs) (Filter.Eventually.of_forall fun x _ ↦ ?_)
      by_cases hxA : x ∈ sA <;> by_cases hxD : x ∈ sD <;> by_cases hxt : x ∈ t <;>
        simp [hxA, hxD, hxt]
    have hmul_S :
        μ[μ⟦sA | mS⟧ * (sD ∩ t).indicator (fun _ ↦ (1 : ℝ)) | mS] =ᵐ[μ]
          μ⟦sA | mS⟧ * μ⟦sD ∩ t | mS⟧ :=
      condExp_stronglyMeasurable_mul_of_bound hmS stronglyMeasurable_condExp hDt_ind_int
        1 (norm_le_one_of_condExp_indicator hmS μ (hmA sA hsA))
    have hci_sDt := hci sA (sD ∩ t) hsA hDt_m
    have hsADt_int : Integrable ((sA ∩ (sD ∩ t)).indicator (fun _ ↦ (1 : ℝ))) μ :=
      (integrable_const (1 : ℝ)).indicator
        ((hmA sA hsA).inter ((hmD sD hsD).inter (hmB t ht)))
    calc ∫ x in s ∩ t, (μ⟦sA | mS⟧ * sD.indicator (fun _ ↦ (1 : ℝ))) x ∂μ
        = ∫ x in s, (μ⟦sA | mS⟧ * (sD ∩ t).indicator (fun _ ↦ (1 : ℝ))) x ∂μ := h_lhs
      _ = ∫ x in s, (μ[μ⟦sA | mS⟧ * (sD ∩ t).indicator (fun _ ↦ (1 : ℝ)) | mS]) x ∂μ :=
          (setIntegral_condExp hmS
            (Integrable.bdd_mul hDt_ind_int
              (stronglyMeasurable_condExp.mono hmS).aestronglyMeasurable
              (norm_le_one_of_condExp_indicator hmS μ (hmA sA hsA))) hs).symm
      _ = ∫ x in s, (μ⟦sA | mS⟧ * μ⟦sD ∩ t | mS⟧) x ∂μ :=
          setIntegral_congr_ae (hmS s hs) (hmul_S.mono fun _ hx _ ↦ hx)
      _ = ∫ x in s, (μ⟦sA ∩ (sD ∩ t) | mS⟧) x ∂μ :=
          setIntegral_congr_ae (hmS s hs) (hci_sDt.symm.mono fun _ hx _ ↦ hx)
      _ = ∫ x in s, (sA ∩ (sD ∩ t)).indicator (fun _ ↦ (1 : ℝ)) x ∂μ :=
          setIntegral_condExp hmS hsADt_int hs
      _ = ∫ x in s ∩ t, (sA ∩ sD).indicator (fun _ ↦ (1 : ℝ)) x ∂μ := h_rhs.symm
  have h_pull :
      μ[μ⟦sA | mS⟧ * sD.indicator (fun _ ↦ (1 : ℝ)) | mS ⊔ mB] =ᵐ[μ]
        μ⟦sA | mS⟧ * μ⟦sD | mS ⊔ mB⟧ :=
    condExp_stronglyMeasurable_mul_of_bound hmSB
      (stronglyMeasurable_condExp.mono le_sup_left) hsD_int
      1 (norm_le_one_of_condExp_indicator hmS μ (hmA sA hsA))
  refine hcond_eq.trans (h_pull.trans ?_)
  filter_upwards [hA_sup] with ω hω
  simp only [Pi.mul_apply, hω]

private lemma condIndep_contraction_sigma {Ω : Type*} {mS mA mB mD : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (hmS : mS ≤ mΩ) (hmA : mA ≤ mΩ) (hmB : mB ≤ mΩ) (hmD : mD ≤ mΩ)
    (h1 : CondIndep mS mA mB hmS μ)
    (h2 : CondIndep (mS ⊔ mB) mA mD (sup_le hmS hmB) μ) :
    CondIndep mS mA (mB ⊔ mD) hmS μ := by
  have hmSB : mS ⊔ mB ≤ mΩ := sup_le hmS hmB
  have h2_ci := (condIndep_iff (mS ⊔ mB) mA mD hmSB hmA hmD μ).1 h2
  have hpiA : IsPiSystem {s : Set Ω | MeasurableSet[mA] s} :=
    fun _ hs _ ht _ ↦ hs.inter ht
  refine CondIndepSets.condIndep (m' := mS) (m₁ := mA) (m₂ := mB ⊔ mD) hmA (sup_le hmB hmD)
    hpiA (isPiSystem_interPi mB mD) (@MeasurableSpace.generateFrom_measurableSet Ω mA).symm
    (sup_eq_generateFrom_interPi mB mD) ?_
  rw [condIndepSets_iff mS hmS {s : Set Ω | MeasurableSet[mA] s} (interPi mB mD)
    (fun _ hs ↦ hmA _ hs) (fun _ ⟨_, _, hb, hd, he⟩ ↦ he ▸ (hmB _ hb).inter (hmD _ hd)) μ]
  intro sA sBD hsA hsBD
  rcases hsBD with ⟨sB, sD, hsB, hsD, rfl⟩
  have hA_sup : μ⟦sA | mS ⊔ mB⟧ =ᵐ[μ] μ⟦sA | mS⟧ :=
    condExp_sup_eq_of_condIndep hmS hmA hmB h1 hsA
  have h_tower_lhs :
      μ⟦sA ∩ (sB ∩ sD) | mS⟧ =ᵐ[μ] μ[μ⟦sA ∩ (sB ∩ sD) | mS ⊔ mB⟧ | mS] :=
    (condExp_condExp_of_le (le_sup_left : mS ≤ mS ⊔ mB) hmSB).symm
  have h_tower_rhs :
      μ⟦sB ∩ sD | mS⟧ =ᵐ[μ] μ[μ⟦sB ∩ sD | mS ⊔ mB⟧ | mS] :=
    (condExp_condExp_of_le (le_sup_left : mS ≤ mS ⊔ mB) hmSB).symm
  have hmB_le : mB ≤ mS ⊔ mB := le_sup_right
  have hsB_SB : MeasurableSet[mS ⊔ mB] sB := hmB_le sB hsB
  have hsAD_int : Integrable ((sA ∩ sD).indicator (fun _ ↦ (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator ((hmA sA hsA).inter (hmD sD hsD))
  have hsD_int : Integrable (sD.indicator (fun _ ↦ (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator (hmD sD hsD)
  have hind_AD :
      μ⟦sA ∩ (sB ∩ sD) | mS ⊔ mB⟧ =ᵐ[μ] sB.indicator (μ⟦sA ∩ sD | mS ⊔ mB⟧) := by
    have hset : (sA ∩ (sB ∩ sD)).indicator (fun _ ↦ (1 : ℝ)) =
        sB.indicator ((sA ∩ sD).indicator (fun _ ↦ (1 : ℝ))) := by
      ext x
      by_cases hxA : x ∈ sA <;> by_cases hxB : x ∈ sB <;> by_cases hxD : x ∈ sD <;>
        simp [hxA, hxB, hxD]
    rw [hset]
    exact condExp_indicator hsAD_int hsB_SB
  have hind_D :
      μ⟦sB ∩ sD | mS ⊔ mB⟧ =ᵐ[μ] sB.indicator (μ⟦sD | mS ⊔ mB⟧) := by
    have hset : (sB ∩ sD).indicator (fun _ ↦ (1 : ℝ)) =
        sB.indicator (sD.indicator (fun _ ↦ (1 : ℝ))) := by
      ext x
      by_cases hxB : x ∈ sB <;> by_cases hxD : x ∈ sD <;> simp [hxB, hxD]
    rw [hset]
    exact condExp_indicator hsD_int hsB_SB
  have h_inner :
      μ⟦sA ∩ (sB ∩ sD) | mS ⊔ mB⟧ =ᵐ[μ] μ⟦sA | mS⟧ * μ⟦sB ∩ sD | mS ⊔ mB⟧ := by
    filter_upwards [hind_AD, h2_ci sA sD hsA hsD, hA_sup, hind_D] with ω h1w h2w h3w h4w
    rw [h1w, Pi.mul_apply, h4w]
    by_cases hωB : ω ∈ sB
    · simp only [Set.indicator_of_mem hωB, h2w, h3w, Pi.mul_apply]
    · simp only [Set.indicator_of_notMem hωB, mul_zero]
  have h_cond_eq :
      μ[μ⟦sA ∩ (sB ∩ sD) | mS ⊔ mB⟧ | mS] =ᵐ[μ]
        μ[μ⟦sA | mS⟧ * μ⟦sB ∩ sD | mS ⊔ mB⟧ | mS] :=
    condExp_congr_ae h_inner
  have h_pull :
      μ[μ⟦sA | mS⟧ * μ⟦sB ∩ sD | mS ⊔ mB⟧ | mS] =ᵐ[μ]
        μ⟦sA | mS⟧ * μ[μ⟦sB ∩ sD | mS ⊔ mB⟧ | mS] :=
    condExp_stronglyMeasurable_mul_of_bound hmS stronglyMeasurable_condExp
      integrable_condExp 1 (norm_le_one_of_condExp_indicator hmS μ (hmA sA hsA))
  refine h_tower_lhs.trans (h_cond_eq.trans (h_pull.trans ?_))
  filter_upwards [h_tower_rhs] with ω hω
  simp only [Pi.mul_apply, hω]

private lemma condIndep_congr_left {Ω : Type*} {m₁ m₂ mA mB : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (heq : m₁ = m₂) (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ) :
    CondIndep m₁ mA mB hm₁ μ ↔ CondIndep m₂ mA mB hm₂ μ := by
  subst heq
  rfl

/-- **General Measure-Theoretic Semi-Graphoid Axioms** (Wasserman, Theorem 17.2):
every finite probability (or finite) measure `P` on a finite product of standard Borel spaces
satisfies all four semi-graphoid axioms (symmetry, decomposition, weak union, contraction) for
`ProbCondIndep P` (`ProbabilityTheory.CondIndepFun`). -/
theorem probCondIndep_semigraphoid {V : Type*} [DecidableEq V] {X : V → Type*}
    [∀ v, MeasurableSpace (X v)] [Fintype V] [∀ v, StandardBorelSpace (X v)]
    (P : Measure (∀ v, X v)) [IsFiniteMeasure P] :
    IsSemiGraphoid (ProbCondIndep P) where
  symm h := h.symm
  decomp {A B D S} h := by
    dsimp only [ProbCondIndep] at h ⊢
    rw [condIndepFun_iff_condIndep] at h ⊢
    change CondIndep (subSigma X S) (subSigma X A) (subSigma X (B ∪ D)) (subSigma_le_pi S) P at h
    rw [subSigma_union] at h
    exact condIndep_of_condIndep_of_le_right h le_sup_left
  weakUnion {A B D S} h := by
    dsimp only [ProbCondIndep] at h ⊢
    rw [condIndepFun_iff_condIndep] at h ⊢
    change CondIndep (subSigma X S) (subSigma X A) (subSigma X (B ∪ D)) (subSigma_le_pi S) P at h
    rw [subSigma_union] at h
    have hwu := condIndep_weakUnion_sigma (subSigma_le_pi S) (subSigma_le_pi A)
      (subSigma_le_pi B) (subSigma_le_pi D) h
    have heq : subSigma X (S ∪ B) = subSigma X S ⊔ subSigma X B := subSigma_union S B
    change CondIndep (subSigma X (S ∪ B)) (subSigma X A) (subSigma X D) (subSigma_le_pi _) P
    exact (condIndep_congr_left heq (subSigma_le_pi _) (sup_le (subSigma_le_pi S)
      (subSigma_le_pi B))).2 hwu
  contraction {A B D S} h1 h2 := by
    dsimp only [ProbCondIndep] at h1 h2 ⊢
    rw [condIndepFun_iff_condIndep] at h1 h2 ⊢
    change CondIndep (subSigma X S) (subSigma X A) (subSigma X B) (subSigma_le_pi S) P at h1
    change CondIndep (subSigma X (S ∪ B)) (subSigma X A) (subSigma X D) (subSigma_le_pi _) P at h2
    have heq : subSigma X (S ∪ B) = subSigma X S ⊔ subSigma X B := subSigma_union S B
    have h2' : CondIndep (subSigma X S ⊔ subSigma X B) (subSigma X A) (subSigma X D)
        (sup_le (subSigma_le_pi S) (subSigma_le_pi B)) P :=
      (condIndep_congr_left heq (subSigma_le_pi _) (sup_le (subSigma_le_pi S)
        (subSigma_le_pi B))).1 h2
    have hc := condIndep_contraction_sigma (subSigma_le_pi S) (subSigma_le_pi A)
      (subSigma_le_pi B) (subSigma_le_pi D) h1 h2'
    change CondIndep (subSigma X S) (subSigma X A) (subSigma X (B ∪ D)) (subSigma_le_pi S) P
    rw [subSigma_union]
    exact hc

/-- A **disjoint-block graphoid** is a ternary conditional independence relation satisfying symmetry
plus decomposition, weak union, contraction, and intersection on pairwise disjoint variable blocks
(Wasserman, Definition 17.1 & Theorem 17.2). Pairwise disjointness between conditioned and
conditioning blocks is required for pointwise density factorization relations on continuous product
spaces. -/
structure IsDisjointGraphoid {V : Type*} [DecidableEq V]
    (indep : Finset V → Finset V → Finset V → Prop) : Prop where
  /-- Symmetry: `X ⊥ Y | Z → Y ⊥ X | Z`. -/
  symm : ∀ {A B S}, indep A B S → indep B A S
  /-- Decomposition on disjoint blocks: `X ⊥ (Y ∪ W) | Z → X ⊥ Y | Z`. -/
  decomp : ∀ {A B D S}, Disjoint A B → Disjoint A D → Disjoint A S → Disjoint B S → Disjoint D S →
    indep A (B ∪ D) S → indep A B S
  /-- Weak union on disjoint blocks: `X ⊥ (Y ∪ W) | Z → X ⊥ W | (Z ∪ Y)`. -/
  weakUnion : ∀ {A B D S}, Disjoint A B → Disjoint A D → Disjoint A S → Disjoint B S →
    Disjoint D S → indep A (B ∪ D) S → indep A D (S ∪ B)
  /-- Contraction: `X ⊥ Y | Z → X ⊥ W | (Z ∪ Y) → X ⊥ (Y ∪ W) | Z`. -/
  contraction : ∀ {A B D S}, indep A B S → indep A D (S ∪ B) → indep A (B ∪ D) S
  /-- Intersection on pairwise disjoint blocks:
  `X ⊥ Y | (Z ∪ W) → X ⊥ W | (Z ∪ Y) → X ⊥ (Y ∪ W) | Z`. -/
  intersection : ∀ {A B D S}, Disjoint A B → Disjoint A D → Disjoint A S →
    Disjoint B D → Disjoint B S → Disjoint D S →
    indep A B (S ∪ D) → indep A D (S ∪ B) → indep A (B ∪ D) S

/-- **Disjoint-Block Graphoid Axioms for General Positive Densities** (Wasserman, Theorem 17.2):
any strictly positive measurable density `f` with finite marginals wrt a `σ`-finite product measure
satisfies all five graphoid axioms on pairwise disjoint blocks under `Ch18.DensityCondIndep`. -/
theorem densityCondIndep_disjoint_graphoid {V : Type*} [Fintype V] [DecidableEq V]
    {X : V → Type*} [∀ v, MeasurableSpace (X v)]
    (μ : ∀ v, Measure (X v)) [∀ v, SigmaFinite (μ v)] [∀ v, NeZero (μ v)]
    {f : (∀ v, X v) → ℝ≥0} (hf : Measurable f) (hpos : ∀ x, 0 < f x)
    (hfin : ∀ T x, Ch18.densityMargin μ f T x ≠ ⊤) :
    IsDisjointGraphoid (Ch18.DensityCondIndep μ f) where
  symm h := h.symm
  decomp hAB hAD hAS hBS hDS h :=
    h.mono_right_of_disjoint μ hf subset_union_left
      (disjoint_union_right.2 ⟨hAB, hAD⟩) hAS (disjoint_union_left.2 ⟨hBS, hDS⟩)
  weakUnion hAB hAD hAS hBS hDS h :=
    Ch18.DensityCondIndep.weak_union_of_pos μ hf hpos hfin hAB hAD hAS hBS hDS h
  contraction h1 h2 := Ch18.DensityCondIndep.contraction_of_pos μ hf hpos hfin h1 h2
  intersection hAB hAD hAS hBD hBS hDS hB hD :=
    Ch18.densityCondIndep_union_of_pos μ hf hpos hfin hAB hAD hAS hBD hBS hDS hB hD

private lemma densityCondIndep_sdiff_iff {V : Type*} [Fintype V] [DecidableEq V]
    {X : V → Type*} [∀ v, MeasurableSpace (X v)]
    (μ : ∀ v, Measure (X v)) (f : (∀ v, X v) → ℝ≥0) (A B S : Finset V) :
    Ch18.DensityCondIndep μ f A B S ↔
      Ch18.DensityCondIndep μ f (A \ S) (B \ S) S := by
  have h1 : A \ S ∪ B \ S ∪ S = A ∪ B ∪ S := by
    ext v
    simp only [mem_union, mem_sdiff]
    tauto
  have h2 : A \ S ∪ S = A ∪ S := Finset.sdiff_union_self_eq_union
  have h3 : B \ S ∪ S = B ∪ S := Finset.sdiff_union_self_eq_union
  simp only [Ch18.DensityCondIndep, h1, h2, h3]

end MeasureConditionalIndependence

section GeneralRVCondIndep

private lemma comap_prodMk {Ω α β : Type*} [mα : MeasurableSpace α] [mβ : MeasurableSpace β]
    (f : Ω → α) (g : Ω → β) :
    MeasurableSpace.comap (fun ω ↦ (f ω, g ω)) inferInstance =
      MeasurableSpace.comap f mα ⊔ MeasurableSpace.comap g mβ := by
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · refine Measurable.comap_le (f := fun ω ↦ (f ω, g ω)) ?_
    exact Measurable.prodMk
      ((measurable_iff_comap_le.mpr le_rfl).mono le_sup_left le_rfl)
      ((measurable_iff_comap_le.mpr le_rfl).mono le_sup_right le_rfl)
  · calc MeasurableSpace.comap f mα
        = (mα.comap Prod.fst).comap (fun ω ↦ (f ω, g ω)) :=
            (MeasurableSpace.comap_comp (g := fun ω ↦ (f ω, g ω)) (f := Prod.fst)).symm
      _ ≤ MeasurableSpace.comap (fun ω ↦ (f ω, g ω)) inferInstance :=
          MeasurableSpace.comap_mono measurable_fst.comap_le
  · calc MeasurableSpace.comap g mβ
        = (mβ.comap Prod.snd).comap (fun ω ↦ (f ω, g ω)) :=
            (MeasurableSpace.comap_comp (g := fun ω ↦ (f ω, g ω)) (f := Prod.snd)).symm
      _ ≤ MeasurableSpace.comap (fun ω ↦ (f ω, g ω)) inferInstance :=
          MeasurableSpace.comap_mono measurable_snd.comap_le

private lemma condIndep_congr {Ω : Type*} {mS mS' mA mA' mB mB' : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (hS : mS = mS') (hA : mA = mA') (hB : mB = mB')
    (hmS : mS ≤ mΩ) (hmS' : mS' ≤ mΩ) :
    CondIndep mS mA mB hmS μ ↔ CondIndep mS' mA' mB' hmS' μ := by
  subst hS hA hB
  rfl

private lemma subSigma_singleton {V : Type*} (X : V → Type*) [∀ v, MeasurableSpace (X v)]
    (k : V) :
    subSigma X ({k} : Finset V) =
      MeasurableSpace.comap (fun (x : ∀ v, X v) ↦ x k) inferInstance := by
  rw [subSigma_eq_iSup]
  simp

private lemma subSigma_pair {V : Type*} [DecidableEq V] (X : V → Type*)
    [∀ v, MeasurableSpace (X v)] (k₁ k₂ : V) :
    subSigma X ({k₁} ∪ {k₂} : Finset V) =
      MeasurableSpace.comap (fun (x : ∀ v, X v) ↦ (x k₁, x k₂)) inferInstance := by
  rw [subSigma_union, subSigma_singleton, subSigma_singleton, ← comap_prodMk]

/-- **General Random-Variable Conditional Independence `X ⊥ Y | Z`** (Wasserman,
Definition 17.1): arbitrary measurable random variables `X : Ω → α`, `Y : Ω → β`, `Z : Ω → γ`
on a standard Borel probability/finite space satisfy `ProbabilityTheory.CondIndepFun` given the
`σ`-algebra generated by `Z`. -/
def CondIndepRV {Ω α β γ : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (hZ : Measurable Z)
    (P : Measure Ω) [IsFiniteMeasure P] : Prop :=
  CondIndepFun (MeasurableSpace.comap Z inferInstance) hZ.comap_le X Y P

/-- **Definition 17.1 Compatibility**: coordinate-block `ProbCondIndep P A B S` is definitionally
`CondIndepRV` of the three coordinate projections `X_A`, `X_B`, `X_S`. -/
theorem probCondIndep_iff_condIndepRV {V : Type*} [DecidableEq V] {X : V → Type*}
    [∀ v, MeasurableSpace (X v)] [Fintype V] [∀ v, StandardBorelSpace (X v)]
    (P : Measure (∀ v, X v)) [IsFiniteMeasure P] (A B S : Finset V) :
    ProbCondIndep P A B S ↔
      CondIndepRV (fun x (v : {v : V // v ∈ A}) ↦ x v.val)
        (fun x (v : {v : V // v ∈ B}) ↦ x v.val)
        (fun x (v : {v : V // v ∈ S}) ↦ x v.val)
        (Measurable.of_eval fun v ↦ measurable_pi_apply v.val) P :=
  Iff.rfl

/-- **Bidirectional Positive-Density Bridge for Definition 17.1**: for any strictly positive
measurable probability density `f` wrt `Measure.pi μ` on standard Borel spaces and pairwise disjoint
blocks `A, B, S`, measure-theoretic `ProbCondIndep` holds iff `Ch18.DensityCondIndepAE μ f A B S`
holds (without any uniform finite-marginal assumption `hfin`). -/
theorem probCondIndep_iff_densityCondIndepAE {V : Type*} [Fintype V] [DecidableEq V]
    {X : V → Type*} [∀ v, MeasurableSpace (X v)] [∀ v, StandardBorelSpace (X v)]
    (μ : ∀ v, Measure (X v)) [∀ v, SigmaFinite (μ v)] [∀ v, NeZero (μ v)]
    {f : (∀ v, X v) → ℝ≥0} (hf : Measurable f) (hpos : ∀ x, 0 < f x)
    {A B S : Finset V} (hAB : Disjoint A B) (hAS : Disjoint A S) (hBS : Disjoint B S)
    [IsProbabilityMeasure ((Measure.pi μ).withDensity fun x ↦ (f x : ℝ≥0∞))] :
    ProbCondIndep ((Measure.pi μ).withDensity fun x ↦ (f x : ℝ≥0∞)) A B S ↔
      Ch18.DensityCondIndepAE μ f A B S :=
  (Ch18.densityCondIndepAE_iff_condIndepFun μ hf hpos hAB hAS hBS).symm

/-- **General `ProbCondIndep` ↔ `DensityCondIndepAE` Equivalence** (Wasserman, §17.1 & §18.1):
for any measurable probability density `f` (not necessarily everywhere positive, nor with uniformly
finite marginals) wrt `σ`-finite product measure `Measure.pi μ` on standard Borel spaces and
pairwise disjoint `A, B, S`, `ProbCondIndep` holds iff `Ch18.DensityCondIndepAE μ f A B S` holds. -/
theorem probCondIndep_iff_densityCondIndepAE_general {V : Type*} [Fintype V] [DecidableEq V]
    {X : V → Type*} [∀ v, MeasurableSpace (X v)] [∀ v, StandardBorelSpace (X v)]
    (μ : ∀ v, Measure (X v)) [∀ v, SigmaFinite (μ v)]
    {f : (∀ v, X v) → ℝ≥0} (hf : Measurable f)
    {A B S : Finset V} (hAB : Disjoint A B) (hAS : Disjoint A S) (hBS : Disjoint B S)
    [IsProbabilityMeasure ((Measure.pi μ).withDensity fun x ↦ (f x : ℝ≥0∞))] :
    ProbCondIndep ((Measure.pi μ).withDensity fun x ↦ (f x : ℝ≥0∞)) A B S ↔
      Ch18.DensityCondIndepAE μ f A B S :=
  (Ch18.densityCondIndepAE_iff_condIndepFun_general μ hf hAB hAS hBS).symm

/-- **Finite Discrete Bidirectional Equivalence (Definition 17.1)**: on finite discrete product
spaces with strictly positive probability table `f`, measure-theoretic `ProbCondIndep` wrt
`(Measure.pi (fun _ ↦ Measure.count)).withDensity (f ·)` holds if and only if textbook `CondIndep`
holds. -/
theorem probCondIndep_count_iff_condIndep {V : Type*} [Fintype V] [DecidableEq V]
    {X : V → Type*} [∀ v, MeasurableSpace (X v)] [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    [∀ v, StandardBorelSpace (X v)] [∀ v, MeasurableSingletonClass (X v)]
    (f : (∀ v, X v) → ℝ≥0) (hpos : ∀ x, 0 < f x)
    {A B S : Finset V} (hAB : Disjoint A B) (hAS : Disjoint A S) (hBS : Disjoint B S)
    [IsProbabilityMeasure
      ((Measure.pi fun _ : V ↦ (Measure.count : Measure (X _))).withDensity
        fun x ↦ (f x : ℝ≥0∞))] :
    ProbCondIndep ((Measure.pi fun _ : V ↦ (Measure.count : Measure (X _))).withDensity
      fun x ↦ (f x : ℝ≥0∞)) A B S ↔ CondIndep f A B S := by
  have hne : ∀ v : V, Nonempty (X v) := by
    intro v
    by_contra hv
    have hempty : IsEmpty (X v) := not_nonempty_iff.mp hv
    have hempty_pi : IsEmpty (∀ w : V, X w) :=
      ⟨fun x ↦ hempty.false (x v)⟩
    have huniv : ((Measure.pi fun w : V ↦ (Measure.count : Measure (X w))).withDensity
        fun x ↦ (f x : ℝ≥0∞)) Set.univ = 0 := by
      simp [Set.eq_empty_of_isEmpty (Set.univ : Set (∀ w : V, X w))]
    have h1 := measure_univ (μ := (Measure.pi fun w : V ↦
      (Measure.count : Measure (X w))).withDensity fun x ↦ (f x : ℝ≥0∞))
    rw [huniv] at h1
    exact zero_ne_one h1
  have hnz : ∀ v : V, NeZero (Measure.count : Measure (X v)) := by
    intro v
    refine ⟨fun h0 ↦ ?_⟩
    have h1 : (Measure.count : Measure (X v)) {Classical.arbitrary (X v)} = 1 :=
      Measure.count_singleton (Classical.arbitrary (X v))
    rw [h0] at h1
    simp at h1
  have hms : MeasurableSingletonClass (∀ v, X v) :=
    ⟨fun x ↦ by
      rw [← Set.univ_pi_singleton]
      exact MeasurableSet.univ_pi fun v ↦ measurableSet_singleton (x v)⟩
  have hf : Measurable f := fun s _ ↦ (Set.toFinite (f ⁻¹' s)).measurableSet
  rw [probCondIndep_iff_densityCondIndepAE (fun _ ↦ Measure.count) hf hpos hAB hAS hBS]
  have h_ae_iff :
      Ch18.DensityCondIndepAE (fun _ ↦ Measure.count) f A B S ↔
        Ch18.DensityCondIndep (fun _ ↦ Measure.count) f A B S := by
    constructor
    · intro hAE x
      by_contra hx
      have hnull : (Measure.pi fun _ : V ↦ (Measure.count : Measure (X _))) {x} = 0 :=
        measure_mono_null (Set.singleton_subset_iff.mpr hx) (ae_iff.mp hAE)
      simp [Measure.pi_singleton] at hnull
    · exact fun h ↦ Filter.Eventually.of_forall h
  exact h_ae_iff.trans (densityCondIndep_count_iff f A B S)

/-- **Discrete-to-Measure `ProbCondIndep` Bridge (Unrestricted)**: on finite coordinate spaces
with arbitrary probability table `f` (without requiring everywhere positivity), measure-theoretic
`ProbCondIndep` wrt `(Measure.pi (fun _ ↦ Measure.count)).withDensity (f ·)` holds if and only if
textbook `CondIndep` holds. -/
theorem probCondIndep_count_iff_condIndep_general {V : Type*} [Fintype V] [DecidableEq V]
    {X : V → Type*} [∀ v, MeasurableSpace (X v)] [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    [∀ v, StandardBorelSpace (X v)] [∀ v, MeasurableSingletonClass (X v)]
    (f : (∀ v, X v) → ℝ≥0)
    {A B S : Finset V} (hAB : Disjoint A B) (hAS : Disjoint A S) (hBS : Disjoint B S)
    [IsProbabilityMeasure
      ((Measure.pi fun _ : V ↦ (Measure.count : Measure (X _))).withDensity
        fun x ↦ (f x : ℝ≥0∞))] :
    ProbCondIndep ((Measure.pi fun _ : V ↦ (Measure.count : Measure (X _))).withDensity
      fun x ↦ (f x : ℝ≥0∞)) A B S ↔ CondIndep f A B S := by
  have hf : Measurable f := fun s _ ↦ (Set.toFinite (f ⁻¹' s)).measurableSet
  rw [probCondIndep_iff_densityCondIndepAE_general (fun _ ↦ Measure.count) hf hAB hAS hBS]
  have h_ae_iff :
      Ch18.DensityCondIndepAE (fun _ ↦ Measure.count) f A B S ↔
        Ch18.DensityCondIndep (fun _ ↦ Measure.count) f A B S := by
    constructor
    · intro hAE x
      by_contra hx
      have hnull : (Measure.pi fun _ : V ↦ (Measure.count : Measure (X _))) {x} = 0 :=
        measure_mono_null (Set.singleton_subset_iff.mpr hx) (ae_iff.mp hAE)
      simp [Measure.pi_singleton] at hnull
    · exact fun h ↦ Filter.Eventually.of_forall h
  exact h_ae_iff.trans (densityCondIndep_count_iff f A B S)

/-- **Theorem 17.2 (1) — Symmetry for General Random Variables**:
`X ⊥ Y | Z → Y ⊥ X | Z`. -/
theorem condIndepRV_symm {Ω α β γ : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {hZ : Measurable Z}
    {P : Measure Ω} [IsFiniteMeasure P] (hCI : CondIndepRV X Y Z hZ P) :
    CondIndepRV Y X Z hZ P :=
  hCI.symm

/-- **Theorem 17.2 (2) — Left Decomposition for General Random Variables**:
`X ⊥ Y | Z` and `U = h(X)` implies `h(X) ⊥ Y | Z`. -/
theorem condIndepRV_comp_left {Ω α β γ α' : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace α']
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {hZ : Measurable Z}
    {P : Measure Ω} [IsFiniteMeasure P] (hCI : CondIndepRV X Y Z hZ P)
    {h : α → α'} (hh : Measurable h) :
    CondIndepRV (h ∘ X) Y Z hZ P :=
  CondIndepFun.comp (ψ := id) hCI hh measurable_id

/-- **Theorem 17.2 (2) — Right Decomposition for General Random Variables**:
`X ⊥ Y | Z` and `U = h(Y)` implies `X ⊥ h(Y) | Z`. -/
theorem condIndepRV_comp_right {Ω α β γ β' : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace β']
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {hZ : Measurable Z}
    {P : Measure Ω} [IsFiniteMeasure P] (hCI : CondIndepRV X Y Z hZ P)
    {g : β → β'} (hg : Measurable g) :
    CondIndepRV X (g ∘ Y) Z hZ P :=
  CondIndepFun.comp (φ := id) hCI measurable_id hg

/-- **Theorem 17.2 (2) — Two-Sided Measurable Function Decomposition**:
`X ⊥ Y | Z` implies `h(X) ⊥ g(Y) | Z` for any measurable functions `h, g`. -/
theorem condIndepRV_comp {Ω α β γ α' β' : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [MeasurableSpace α'] [MeasurableSpace β']
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {hZ : Measurable Z}
    {P : Measure Ω} [IsFiniteMeasure P] (hCI : CondIndepRV X Y Z hZ P)
    {h : α → α'} {g : β → β'} (hh : Measurable h) (hg : Measurable g) :
    CondIndepRV (h ∘ X) (g ∘ Y) Z hZ P :=
  CondIndepFun.comp hCI hh hg

/-- **Theorem 17.2 (3) — Weak Union for Arbitrary Measurable Transform `U = h(X)`**:
if `X ⊥ Y | Z` and `U = h(X)`, then `X ⊥ Y | (Z, h(X))` (Wasserman, Theorem 17.2(3) verbatim). -/
theorem condIndepRV_weakUnion_comp_left {Ω α β γ α' : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace α']
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    {P : Measure Ω} [IsFiniteMeasure P] (hCI : CondIndepRV X Y Z hZ P)
    {h : α → α'} (hh : Measurable h) :
    CondIndepRV X Y (fun ω ↦ (Z ω, h (X ω))) (hZ.prodMk (hh.comp hX)) P := by
  have hYX := hCI.symm
  dsimp only [CondIndepRV] at hYX ⊢
  rw [condIndepFun_iff_condIndep] at hYX ⊢
  have hmU_le : MeasurableSpace.comap (fun ω ↦ h (X ω)) inferInstance ≤
      MeasurableSpace.comap X inferInstance := by
    rw [show (fun ω ↦ h (X ω)) = h ∘ X from rfl, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hh.comap_le
  have hsup : MeasurableSpace.comap (fun ω ↦ h (X ω)) inferInstance ⊔
      MeasurableSpace.comap X inferInstance = MeasurableSpace.comap X inferInstance :=
    sup_eq_right.mpr hmU_le
  have hYX' : CondIndep (MeasurableSpace.comap Z inferInstance)
      (MeasurableSpace.comap Y inferInstance)
      (MeasurableSpace.comap (fun ω ↦ h (X ω)) inferInstance ⊔
        MeasurableSpace.comap X inferInstance) hZ.comap_le P := by
    rw [hsup]
    exact hYX
  have hwu := condIndep_weakUnion_sigma hZ.comap_le hY.comap_le
    (hh.comp hX).comap_le hX.comap_le hYX'
  have hfinal := (condIndep_congr_left
    (comap_prodMk Z (fun ω ↦ h (X ω))).symm
    (sup_le hZ.comap_le (hh.comp hX).comap_le)
    (hZ.prodMk (hh.comp hX)).comap_le).mp hwu
  exact ((condIndepFun_iff_condIndep _ (hZ.prodMk (hh.comp hX)).comap_le Y X P).mpr hfinal).symm

/-- **Theorem 17.2 (3) — Right-Sided Weak Union for `V = g(Y)`**:
if `X ⊥ Y | Z` and `V = g(Y)`, then `X ⊥ Y | (Z, g(Y))`. -/
theorem condIndepRV_weakUnion_comp_right {Ω α β γ β' : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace β']
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    {P : Measure Ω} [IsFiniteMeasure P] (hCI : CondIndepRV X Y Z hZ P)
    {g : β → β'} (hg : Measurable g) :
    CondIndepRV X Y (fun ω ↦ (Z ω, g (Y ω))) (hZ.prodMk (hg.comp hY)) P :=
  (condIndepRV_weakUnion_comp_left hY hX hZ hCI.symm hg).symm

/-- **Theorem 17.2 (3) — Pair Weak Union for General Random Variables**:
if `X ⊥ (Y, W) | Z`, then `X ⊥ W | (Z, Y)`. -/
theorem condIndepRV_weakUnion_prod_right {Ω α β δ γ : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace δ] [MeasurableSpace γ]
    {X : Ω → α} {Y : Ω → β} {W : Ω → δ} {Z : Ω → γ}
    (hX : Measurable X) (hY : Measurable Y) (hW : Measurable W) (hZ : Measurable Z)
    {P : Measure Ω} [IsFiniteMeasure P]
    (hCI : CondIndepRV X (fun ω ↦ (Y ω, W ω)) Z hZ P) :
    CondIndepRV X W (fun ω ↦ (Z ω, Y ω)) (hZ.prodMk hY) P := by
  dsimp only [CondIndepRV] at hCI ⊢
  rw [condIndepFun_iff_condIndep] at hCI ⊢
  have hCI' : CondIndep (MeasurableSpace.comap Z inferInstance)
      (MeasurableSpace.comap X inferInstance)
      (MeasurableSpace.comap Y inferInstance ⊔ MeasurableSpace.comap W inferInstance)
      hZ.comap_le P := by
    rw [← comap_prodMk Y W]
    exact hCI
  have hwu := condIndep_weakUnion_sigma hZ.comap_le hX.comap_le hY.comap_le hW.comap_le hCI'
  exact (condIndep_congr_left (comap_prodMk Z Y).symm
    (sup_le hZ.comap_le hY.comap_le) (hZ.prodMk hY).comap_le).mp hwu

/-- **Theorem 17.2 (4) — Contraction for General Random Variables**:
if `X ⊥ Y | Z` and `X ⊥ W | (Z, Y)`, then `X ⊥ (Y, W) | Z`. -/
theorem condIndepRV_contraction {Ω α β δ γ : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace δ] [MeasurableSpace γ]
    {X : Ω → α} {Y : Ω → β} {W : Ω → δ} {Z : Ω → γ}
    (hX : Measurable X) (hY : Measurable Y) (hW : Measurable W) (hZ : Measurable Z)
    {P : Measure Ω} [IsFiniteMeasure P]
    (h1 : CondIndepRV X Y Z hZ P)
    (h2 : CondIndepRV X W (fun ω ↦ (Z ω, Y ω)) (hZ.prodMk hY) P) :
    CondIndepRV X (fun ω ↦ (Y ω, W ω)) Z hZ P := by
  dsimp only [CondIndepRV] at h1 h2 ⊢
  rw [condIndepFun_iff_condIndep] at h1 h2 ⊢
  have h2' := (condIndep_congr_left (comap_prodMk Z Y)
    (hZ.prodMk hY).comap_le (sup_le hZ.comap_le hY.comap_le)).mp h2
  have hc := condIndep_contraction_sigma hZ.comap_le hX.comap_le hY.comap_le hW.comap_le h1 h2'
  rw [comap_prodMk Y W]
  exact hc

private lemma condExp_indicator_comp_map {Ω Ω' : Type*}
    [mΩ : MeasurableSpace Ω] {m' : MeasurableSpace Ω'} [mΩ' : MeasurableSpace Ω']
    (P : Measure Ω) [IsFiniteMeasure P] (T : Ω → Ω') (hT : Measurable T)
    (hm' : m' ≤ mΩ') (E : Set Ω') (hE : MeasurableSet E) :
    (fun ω ↦ ((P.map T)⟦E | m'⟧) (T ω)) =ᵐ[P] P⟦T ⁻¹' E | m'.comap T⟧ := by
  have hm'_comap : m'.comap T ≤ mΩ := (MeasurableSpace.comap_mono hm').trans hT.comap_le
  have hind_int : Integrable ((T ⁻¹' E).indicator fun _ ↦ (1 : ℝ)) P :=
    (integrable_const (1 : ℝ)).indicator (hT hE)
  have hg_int : Integrable (fun ω ↦ ((P.map T)⟦E | m'⟧) (T ω)) P :=
    (integrable_map_measure integrable_condExp.aestronglyMeasurable hT.aemeasurable).mp
      integrable_condExp
  have hg_sm : AEStronglyMeasurable[m'.comap T] (fun ω ↦ ((P.map T)⟦E | m'⟧) (T ω)) P :=
    (stronglyMeasurable_condExp.comp_measurable
      (measurable_iff_comap_le.mpr le_rfl)).aestronglyMeasurable
  refine ae_eq_condExp_of_forall_setIntegral_eq hm'_comap hind_int
    (fun _ _ _ ↦ hg_int.integrableOn) ?_ hg_sm
  intro s hs _
  rcases hs with ⟨t, ht, rfl⟩
  have hE_map_int : Integrable (E.indicator fun _ ↦ (1 : ℝ)) (P.map T) :=
    (integrable_const (1 : ℝ)).indicator hE
  have h1 : ∫ y in t, ((P.map T)⟦E | m'⟧) y ∂(P.map T) =
      ∫ ω in T ⁻¹' t, ((P.map T)⟦E | m'⟧) (T ω) ∂P :=
    setIntegral_map (hm' t ht)
      (stronglyMeasurable_condExp.mono hm').aestronglyMeasurable hT.aemeasurable
  have h2 : ∫ y in t, ((P.map T)⟦E | m'⟧) y ∂(P.map T) =
      ∫ y in t, E.indicator (fun _ ↦ (1 : ℝ)) y ∂(P.map T) :=
    setIntegral_condExp hm' hE_map_int ht
  have h3 : ∫ y in t, E.indicator (fun _ ↦ (1 : ℝ)) y ∂(P.map T) =
      ∫ ω in T ⁻¹' t, (T ⁻¹' E).indicator (fun _ ↦ (1 : ℝ)) ω ∂P :=
    setIntegral_map (hm' t ht) hE_map_int.aestronglyMeasurable hT.aemeasurable
  exact h1.symm.trans (h2.trans h3)

/-- **Pushforward Invariance of Conditional Independence**:
random variables `X' ∘ T`, `Y' ∘ T`, `Z' ∘ T` are conditionally independent under `P` if and only
if `X'`, `Y'`, `Z'` are conditionally independent under the pushforward measure `P.map T`. -/
theorem condIndepRV_comp_map_iff {Ω Ω' α β γ : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [mΩ' : MeasurableSpace Ω'] [StandardBorelSpace Ω']
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (P : Measure Ω) [IsFiniteMeasure P] (T : Ω → Ω') (hT : Measurable T)
    (X' : Ω' → α) (Y' : Ω' → β) (Z' : Ω' → γ)
    (hX' : Measurable X') (hY' : Measurable Y') (hZ' : Measurable Z') :
    CondIndepRV (X' ∘ T) (Y' ∘ T) (Z' ∘ T) (hZ'.comp hT) P ↔
      CondIndepRV X' Y' Z' hZ' (P.map T) := by
  have : IsFiniteMeasure (P.map T) := Measure.isFiniteMeasure_map P T
  dsimp only [CondIndepRV]
  rw [condIndepFun_iff_condExp_inter_preimage_eq_mul (hX'.comp hT) (hY'.comp hT),
    condIndepFun_iff_condExp_inter_preimage_eq_mul hX' hY']
  refine forall₄_congr fun s t hs ht ↦ ?_
  have hmZ' : MeasurableSpace.comap Z' inferInstance ≤ mΩ' := hZ'.comap_le
  have hm_eq : MeasurableSpace.comap (Z' ∘ T) inferInstance =
      (MeasurableSpace.comap Z' inferInstance).comap T :=
    MeasurableSpace.comap_comp.symm
  have h1 := condExp_indicator_comp_map P T hT hmZ' (X' ⁻¹' s ∩ Y' ⁻¹' t)
    ((hX' hs).inter (hY' ht))
  have h2 := condExp_indicator_comp_map P T hT hmZ' (X' ⁻¹' s) (hX' hs)
  have h3 := condExp_indicator_comp_map P T hT hmZ' (Y' ⁻¹' t) (hY' ht)
  rw [← hm_eq] at h1 h2 h3
  change (fun ω ↦ ((P.map T)⟦X' ⁻¹' s ∩ Y' ⁻¹' t |
      MeasurableSpace.comap Z' inferInstance⟧) (T ω)) =ᵐ[P]
    P[((X' ∘ T) ⁻¹' s ∩ (Y' ∘ T) ⁻¹' t).indicator fun _ ↦ (1 : ℝ) |
      MeasurableSpace.comap (Z' ∘ T) inferInstance] at h1
  change (fun ω ↦ ((P.map T)⟦X' ⁻¹' s |
      MeasurableSpace.comap Z' inferInstance⟧) (T ω)) =ᵐ[P]
    P[((X' ∘ T) ⁻¹' s).indicator fun _ ↦ (1 : ℝ) |
      MeasurableSpace.comap (Z' ∘ T) inferInstance] at h2
  change (fun ω ↦ ((P.map T)⟦Y' ⁻¹' t |
      MeasurableSpace.comap Z' inferInstance⟧) (T ω)) =ᵐ[P]
    P[((Y' ∘ T) ⁻¹' t).indicator fun _ ↦ (1 : ℝ) |
      MeasurableSpace.comap (Z' ∘ T) inferInstance] at h3
  have hmeas_lhs :
      Measurable ((P.map T)⟦X' ⁻¹' s ∩ Y' ⁻¹' t | MeasurableSpace.comap Z' inferInstance⟧) :=
    (stronglyMeasurable_condExp.mono hmZ').measurable
  have hmeas_rhs : Measurable (fun y ↦
      ((P.map T)⟦X' ⁻¹' s | MeasurableSpace.comap Z' inferInstance⟧) y *
        ((P.map T)⟦Y' ⁻¹' t | MeasurableSpace.comap Z' inferInstance⟧) y) :=
    (stronglyMeasurable_condExp.mono hmZ').measurable.mul
      (stronglyMeasurable_condExp.mono hmZ').measurable
  have hpred_eq :
      (∀ᵐ y ∂P.map T,
        ((P.map T)⟦X' ⁻¹' s ∩ Y' ⁻¹' t | MeasurableSpace.comap Z' inferInstance⟧) y =
          ((P.map T)⟦X' ⁻¹' s | MeasurableSpace.comap Z' inferInstance⟧) y *
            ((P.map T)⟦Y' ⁻¹' t | MeasurableSpace.comap Z' inferInstance⟧) y) ↔
      (∀ᵐ ω ∂P,
        ((P.map T)⟦X' ⁻¹' s ∩ Y' ⁻¹' t | MeasurableSpace.comap Z' inferInstance⟧) (T ω) =
          ((P.map T)⟦X' ⁻¹' s | MeasurableSpace.comap Z' inferInstance⟧) (T ω) *
            ((P.map T)⟦Y' ⁻¹' t | MeasurableSpace.comap Z' inferInstance⟧) (T ω)) :=
    ae_map_iff hT.aemeasurable (measurableSet_eq_fun hmeas_lhs hmeas_rhs)
  dsimp only [Filter.EventuallyEq]
  rw [hpred_eq]
  constructor
  · intro hP
    filter_upwards [h1, h2, h3, hP] with ω hw1 hw2 hw3 hω
    rw [hw1, hw2, hw3]
    exact hω
  · intro hmap
    filter_upwards [h1, h2, h3, hmap] with ω hw1 hw2 hw3 hω
    rw [← hw1, ← hw2, ← hw3]
    exact hω

/-- **Theorem 17.2 (5) — `ProbCondIndep` Intersection for Positive Probability Densities**:
for any strictly positive measurable probability density `f` wrt `Measure.pi μ` on standard Borel
product spaces and pairwise disjoint blocks `A, B, D, S`, `ProbCondIndep` satisfies the
intersection axiom without any uniform finite-marginal assumption `hfin`. -/
theorem probCondIndep_intersection_of_pos_density {V : Type*} [Fintype V] [DecidableEq V]
    {X : V → Type*} [∀ v, MeasurableSpace (X v)] [∀ v, StandardBorelSpace (X v)]
    (μ : ∀ v, Measure (X v)) [∀ v, SigmaFinite (μ v)] [∀ v, NeZero (μ v)]
    {f : (∀ v, X v) → ℝ≥0} (hf : Measurable f) (hpos : ∀ x, 0 < f x)
    [IsProbabilityMeasure ((Measure.pi μ).withDensity fun x ↦ (f x : ℝ≥0∞))]
    {A B D S : Finset V} (hAB : Disjoint A B) (hAD : Disjoint A D) (hAS : Disjoint A S)
    (hBD : Disjoint B D) (hBS : Disjoint B S) (hDS : Disjoint D S)
    (hB : ProbCondIndep ((Measure.pi μ).withDensity fun x ↦ (f x : ℝ≥0∞)) A B (S ∪ D))
    (hD : ProbCondIndep ((Measure.pi μ).withDensity fun x ↦ (f x : ℝ≥0∞)) A D (S ∪ B)) :
    ProbCondIndep ((Measure.pi μ).withDensity fun x ↦ (f x : ℝ≥0∞)) A (B ∪ D) S := by
  have hB' := (probCondIndep_iff_densityCondIndepAE μ hf hpos hAB
    (disjoint_union_right.mpr ⟨hAS, hAD⟩) (disjoint_union_right.mpr ⟨hBS, hBD⟩)).mp hB
  have hD' := (probCondIndep_iff_densityCondIndepAE μ hf hpos hAD
    (disjoint_union_right.mpr ⟨hAS, hAB⟩) (disjoint_union_right.mpr ⟨hDS, hBD.symm⟩)).mp hD
  have hBD_disj : Disjoint A (B ∪ D) := disjoint_union_right.mpr ⟨hAB, hAD⟩
  have hBDS_disj : Disjoint (B ∪ D) S := disjoint_union_left.mpr ⟨hBS, hDS⟩
  refine (probCondIndep_iff_densityCondIndepAE μ hf hpos hBD_disj hAS hBDS_disj).mpr ?_
  exact Ch18.densityCondIndepAE_intersection_of_pos μ hf hpos hAB hAD hAS hBD hBS hDS hB' hD'

/-- **Theorem 17.2 (Complete Graphoid Axioms for `ProbCondIndep`)**:
for any strictly positive measurable probability density `f` wrt `Measure.pi μ` on standard Borel
product spaces, `ProbCondIndep ((Measure.pi μ).withDensity (f ·))` forms an `IsDisjointGraphoid`
satisfying all five graphoid axioms (symmetry, decomposition, weak union, contraction, intersection)
without any uniform finite-marginal assumption `hfin`. -/
theorem probCondIndep_disjoint_graphoid {V : Type*} [Fintype V] [DecidableEq V]
    {X : V → Type*} [∀ v, MeasurableSpace (X v)] [∀ v, StandardBorelSpace (X v)]
    (μ : ∀ v, Measure (X v)) [∀ v, SigmaFinite (μ v)] [∀ v, NeZero (μ v)]
    {f : (∀ v, X v) → ℝ≥0} (hf : Measurable f) (hpos : ∀ x, 0 < f x)
    [IsProbabilityMeasure ((Measure.pi μ).withDensity fun x ↦ (f x : ℝ≥0∞))] :
    IsDisjointGraphoid (ProbCondIndep ((Measure.pi μ).withDensity fun x ↦ (f x : ℝ≥0∞))) where
  symm := (probCondIndep_semigraphoid _).symm
  decomp _ _ _ _ _ h := (probCondIndep_semigraphoid _).decomp h
  weakUnion _ _ _ _ _ h := (probCondIndep_semigraphoid _).weakUnion h
  contraction h1 h2 := (probCondIndep_semigraphoid _).contraction h1 h2
  intersection := probCondIndep_intersection_of_pos_density μ hf hpos

@[reducible]
private def fin4Type (α β δ γ : Type u) : Fin 4 → Type u
  | 0 => α
  | 1 => β
  | 2 => δ
  | 3 => γ

@[reducible]
private instance instMeasurableSpaceFin4Type (α β δ γ : Type u)
    [mα : MeasurableSpace α] [mβ : MeasurableSpace β]
    [mδ : MeasurableSpace δ] [mγ : MeasurableSpace γ] (i : Fin 4) :
    MeasurableSpace (fin4Type α β δ γ i) :=
  match i with
  | 0 => mα
  | 1 => mβ
  | 2 => mδ
  | 3 => mγ

private instance instStandardBorelSpaceFin4Type (α β δ γ : Type u)
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace δ] [MeasurableSpace γ]
    [StandardBorelSpace α] [StandardBorelSpace β]
    [StandardBorelSpace δ] [StandardBorelSpace γ] (i : Fin 4) :
    StandardBorelSpace (fin4Type α β δ γ i) :=
  match i with
  | 0 => inferInstance
  | 1 => inferInstance
  | 2 => inferInstance
  | 3 => inferInstance

@[reducible]
private def fin4Measure {α β δ γ : Type u} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace δ] [MeasurableSpace γ]
    (μα : Measure α) (μβ : Measure β) (μδ : Measure δ) (μγ : Measure γ)
    (i : Fin 4) : Measure (fin4Type α β δ γ i) :=
  match i with
  | 0 => μα
  | 1 => μβ
  | 2 => μδ
  | 3 => μγ

private def fin4Equiv (α β δ γ : Type u)
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace δ] [MeasurableSpace γ] :
    (α × β × δ × γ) ≃ᵐ (∀ i : Fin 4, fin4Type α β δ γ i) where
  toFun p i := match i with
    | 0 => p.fst
    | 1 => p.snd.fst
    | 2 => p.snd.snd.fst
    | 3 => p.snd.snd.snd
  invFun x := (x 0, x 1, x 2, x 3)
  left_inv _ := rfl
  right_inv x := by
    funext i
    fin_cases i <;> rfl
  measurable_toFun := by
    refine Measurable.of_eval fun i ↦ ?_
    fin_cases i
    · exact measurable_fst
    · exact measurable_fst.comp measurable_snd
    · exact measurable_fst.comp (measurable_snd.comp measurable_snd)
    · exact measurable_snd.comp (measurable_snd.comp measurable_snd)
  measurable_invFun :=
    (measurable_pi_apply (0 : Fin 4)).prodMk
      ((measurable_pi_apply (1 : Fin 4)).prodMk
        ((measurable_pi_apply (2 : Fin 4)).prodMk (measurable_pi_apply (3 : Fin 4))))

private lemma measurePreserving_fin4Equiv {α β δ γ : Type u}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace δ] [MeasurableSpace γ]
    (μα : Measure α) (μβ : Measure β) (μδ : Measure δ) (μγ : Measure γ)
    [SigmaFinite μα] [SigmaFinite μβ] [SigmaFinite μδ] [SigmaFinite μγ] :
    MeasurePreserving (fin4Equiv α β δ γ) (μα.prod (μβ.prod (μδ.prod μγ)))
      (Measure.pi (fin4Measure μα μβ μδ μγ)) := by
  have hsf : ∀ i : Fin 4, SigmaFinite (fin4Measure μα μβ μδ μγ i)
    | 0 => inferInstance
    | 1 => inferInstance
    | 2 => inferInstance
    | 3 => inferInstance
  refine ⟨(fin4Equiv α β δ γ).measurable, Eq.symm (Measure.pi_eq fun s hs ↦ ?_)⟩
  let s0 : Set α := s 0
  let s1 : Set β := s 1
  let s2 : Set δ := s 2
  let s3 : Set γ := s 3
  have heq : (fin4Equiv α β δ γ) ⁻¹' (Set.pi Set.univ s) = s0 ×ˢ (s1 ×ˢ (s2 ×ˢ s3)) := by
    ext ⟨a, b, c, d⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, fin4Equiv]
    constructor
    · intro h
      exact ⟨h 0, h 1, h 2, h 3⟩
    · rintro ⟨h0, h1, h2, h3⟩ i
      fin_cases i <;> assumption
  rw [Measure.map_apply (fin4Equiv α β δ γ).measurable (MeasurableSet.univ_pi hs), heq,
    Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, Fin.prod_univ_four]
  dsimp only [s0, s1, s2, s3, fin4Measure]
  simp only [mul_assoc]

private lemma map_withDensity_equiv {τ₁ τ₂ : Type*} [MeasurableSpace τ₁] [MeasurableSpace τ₂]
    (ν : Measure τ₁) (g : τ₁ → ℝ≥0∞) (hg : Measurable g) (e : τ₁ ≃ᵐ τ₂) :
    (ν.withDensity g).map e = (ν.map e).withDensity (g ∘ e.symm) := by
  ext s hs
  rw [Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable hs),
    withDensity_apply _ hs, ← lintegral_indicator (e.measurable hs), ← lintegral_indicator hs,
    lintegral_map ((hg.comp e.symm.measurable).indicator hs) e.measurable]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ e ⁻¹' s
  · have hxs : e x ∈ s := hx
    simp [hx, hxs]
  · have hxs : e x ∉ s := hx
    simp [hx, hxs]

/-- **Theorem 17.2 (5) — General Random-Variable Intersection for Strictly Positive Densities**:
if `(X, Y, W, Z)` has a joint law `(μα.prod (μβ.prod (μδ.prod μγ))).withDensity (f ·)` with
strictly positive measurable density `f` on standard Borel spaces, then `X ⊥ Y | (Z, W)` and
`X ⊥ W | (Z, Y)` imply `X ⊥ (Y, W) | Z` (Wasserman, Theorem 17.2(5)). -/
theorem condIndepRV_intersection_of_pos_density {Ω : Type*} {α β δ γ : Type u}
    [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace α] [StandardBorelSpace α]
    [MeasurableSpace β] [StandardBorelSpace β]
    [MeasurableSpace δ] [StandardBorelSpace δ]
    [MeasurableSpace γ] [StandardBorelSpace γ]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → α) (Y : Ω → β) (W : Ω → δ) (Z : Ω → γ)
    (hX : Measurable X) (hY : Measurable Y) (hW : Measurable W) (hZ : Measurable Z)
    (μα : Measure α) (μβ : Measure β) (μδ : Measure δ) (μγ : Measure γ)
    [SigmaFinite μα] [SigmaFinite μβ] [SigmaFinite μδ] [SigmaFinite μγ]
    [NeZero μα] [NeZero μβ] [NeZero μδ] [NeZero μγ]
    {f : α × β × δ × γ → ℝ≥0} (hf : Measurable f) (hpos : ∀ p, 0 < f p)
    (hjoint : P.map (fun ω ↦ (X ω, Y ω, W ω, Z ω)) =
      (μα.prod (μβ.prod (μδ.prod μγ))).withDensity fun p ↦ (f p : ℝ≥0∞))
    (hXY : CondIndepRV X Y (fun ω ↦ (Z ω, W ω)) (hZ.prodMk hW) P)
    (hXW : CondIndepRV X W (fun ω ↦ (Z ω, Y ω)) (hZ.prodMk hY) P) :
    CondIndepRV X (fun ω ↦ (Y ω, W ω)) Z hZ P := by
  let e := fin4Equiv α β δ γ
  let T : Ω → (∀ i : Fin 4, fin4Type α β δ γ i) := fun ω ↦ e (X ω, Y ω, W ω, Z ω)
  have hj_meas : Measurable (fun ω ↦ (X ω, Y ω, W ω, Z ω)) :=
    hX.prodMk (hY.prodMk (hW.prodMk hZ))
  have hT : Measurable T := e.measurable.comp hj_meas
  let μ4 := fin4Measure μα μβ μδ μγ
  have hsf : ∀ i : Fin 4, SigmaFinite (μ4 i)
    | 0 => inferInstance
    | 1 => inferInstance
    | 2 => inferInstance
    | 3 => inferInstance
  have hnz : ∀ i : Fin 4, NeZero (μ4 i)
    | 0 => inferInstance
    | 1 => inferInstance
    | 2 => inferInstance
    | 3 => inferInstance
  let f4 : (∀ i : Fin 4, fin4Type α β δ γ i) → ℝ≥0 := fun x ↦ f (e.symm x)
  have hf4 : Measurable f4 := hf.comp e.symm.measurable
  have hpos4 : ∀ x, 0 < f4 x := fun x ↦ hpos (e.symm x)
  let P4 : Measure (∀ i : Fin 4, fin4Type α β δ γ i) :=
    (Measure.pi μ4).withDensity fun x ↦ (f4 x : ℝ≥0∞)
  have hmap_eq : P.map T = P4 := by
    change P.map (e ∘ fun ω ↦ (X ω, Y ω, W ω, Z ω)) = P4
    have hg : Measurable (fun p : α × β × δ × γ ↦ (f p : ℝ≥0∞)) :=
      measurable_coe_nnreal_ennreal.comp hf
    rw [← Measure.map_map e.measurable hj_meas, hjoint,
      map_withDensity_equiv _ _ hg e,
      (measurePreserving_fin4Equiv μα μβ μδ μγ).map_eq]
    rfl
  have hP4_prob : IsProbabilityMeasure P4 :=
    ⟨by rw [← hmap_eq, Measure.map_apply hT .univ]; exact measure_univ⟩
  have hXY_P4 : CondIndepRV (fun x ↦ x (0 : Fin 4)) (fun x ↦ x (1 : Fin 4))
      (fun x ↦ (x (3 : Fin 4), x (2 : Fin 4)))
      ((measurable_pi_apply (3 : Fin 4)).prodMk (measurable_pi_apply (2 : Fin 4))) P4 := by
    convert (condIndepRV_comp_map_iff P T hT (fun x ↦ x (0 : Fin 4)) (fun x ↦ x (1 : Fin 4))
      (fun x ↦ (x (3 : Fin 4), x (2 : Fin 4)))
      (measurable_pi_apply 0) (measurable_pi_apply 1)
      ((measurable_pi_apply 3).prodMk (measurable_pi_apply 2))).mp hXY
    exact hmap_eq.symm
  have hXW_P4 : CondIndepRV (fun x ↦ x (0 : Fin 4)) (fun x ↦ x (2 : Fin 4))
      (fun x ↦ (x (3 : Fin 4), x (1 : Fin 4)))
      ((measurable_pi_apply (3 : Fin 4)).prodMk (measurable_pi_apply (1 : Fin 4))) P4 := by
    convert (condIndepRV_comp_map_iff P T hT (fun x ↦ x (0 : Fin 4)) (fun x ↦ x (2 : Fin 4))
      (fun x ↦ (x (3 : Fin 4), x (1 : Fin 4)))
      (measurable_pi_apply 0) (measurable_pi_apply 2)
      ((measurable_pi_apply 3).prodMk (measurable_pi_apply 1))).mp hXW
    exact hmap_eq.symm
  have hPCI_01 : ProbCondIndep P4 ({0} : Finset (Fin 4)) {1} ({3} ∪ {2}) := by
    dsimp only [ProbCondIndep]
    dsimp only [CondIndepRV] at hXY_P4
    rw [condIndepFun_iff_condIndep] at hXY_P4 ⊢
    exact (condIndep_congr
      (subSigma_pair (fin4Type α β δ γ) 3 2)
      (subSigma_singleton (fin4Type α β δ γ) 0)
      (subSigma_singleton (fin4Type α β δ γ) 1)
      (subSigma_le_pi ({3} ∪ {2}))
      ((measurable_pi_apply 3).prodMk (measurable_pi_apply 2)).comap_le).mpr hXY_P4
  have hPCI_02 : ProbCondIndep P4 ({0} : Finset (Fin 4)) {2} ({3} ∪ {1}) := by
    dsimp only [ProbCondIndep]
    dsimp only [CondIndepRV] at hXW_P4
    rw [condIndepFun_iff_condIndep] at hXW_P4 ⊢
    exact (condIndep_congr
      (subSigma_pair (fin4Type α β δ γ) 3 1)
      (subSigma_singleton (fin4Type α β δ γ) 0)
      (subSigma_singleton (fin4Type α β δ γ) 2)
      (subSigma_le_pi ({3} ∪ {1}))
      ((measurable_pi_apply 3).prodMk (measurable_pi_apply 1)).comap_le).mpr hXW_P4
  have hPCI_0_12 : ProbCondIndep P4 ({0} : Finset (Fin 4)) ({1} ∪ {2}) {3} :=
    probCondIndep_intersection_of_pos_density μ4 hf4 hpos4
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hPCI_01 hPCI_02
  have h12_rv : CondIndepRV (fun x ↦ x (0 : Fin 4))
      (fun x ↦ (x (1 : Fin 4), x (2 : Fin 4))) (fun x ↦ x (3 : Fin 4))
      (measurable_pi_apply (3 : Fin 4)) P4 := by
    dsimp only [CondIndepRV]
    dsimp only [ProbCondIndep] at hPCI_0_12
    rw [condIndepFun_iff_condIndep] at hPCI_0_12 ⊢
    exact (condIndep_congr
      (subSigma_singleton (fin4Type α β δ γ) 3)
      (subSigma_singleton (fin4Type α β δ γ) 0)
      (subSigma_pair (fin4Type α β δ γ) 1 2)
      (subSigma_le_pi {3})
      (measurable_pi_apply (3 : Fin 4)).comap_le).mp hPCI_0_12
  have h12_map : CondIndepRV (fun x ↦ x (0 : Fin 4))
      (fun x ↦ (x (1 : Fin 4), x (2 : Fin 4))) (fun x ↦ x (3 : Fin 4))
      (measurable_pi_apply (3 : Fin 4)) (P.map T) := by
    convert h12_rv
  exact (condIndepRV_comp_map_iff P T hT (fun x ↦ x (0 : Fin 4))
    (fun x ↦ (x (1 : Fin 4), x (2 : Fin 4))) (fun x ↦ x (3 : Fin 4))
    (measurable_pi_apply 0) ((measurable_pi_apply 1).prodMk (measurable_pi_apply 2))
    (measurable_pi_apply 3)).mpr h12_map

end GeneralRVCondIndep

section MeasurableDAGFactorization

variable {V : Type*} [DecidableEq V]

private lemma measurable_mergeOut {X : V → Type*} [∀ v, MeasurableSpace (X v)] (S : Finset V) :
    Measurable (fun p : (∀ v, X v) × (∀ v : {v : V // v ∉ S}, X v.val) ↦
      Ch18.mergeOut S p.fst p.snd) := by
  refine Measurable.of_eval fun v ↦ ?_
  by_cases hv : v ∈ S
  · simp only [Ch18.mergeOut, hv, ↓reduceDIte]
    exact (measurable_pi_apply v).comp measurable_fst
  · simp only [Ch18.mergeOut, hv, ↓reduceDIte]
    exact (measurable_pi_apply (⟨v, hv⟩ : {v : V // v ∉ S})).comp measurable_snd

private lemma measurable_mergeIn {X : V → Type*} [∀ v, MeasurableSpace (X v)]
    (E : Finset V) (x : ∀ v, X v) :
    Measurable (fun y : ∀ v : {v : V // v ∈ E}, X v.val ↦ Ch18.mergeIn E x y) := by
  refine Measurable.of_eval fun v ↦ ?_
  by_cases hv : v ∈ E
  · simp only [Ch18.mergeIn, hv, ↓reduceDIte]
    exact measurable_pi_apply (⟨v, hv⟩ : {v : V // v ∈ E})
  · simp only [Ch18.mergeIn, hv, ↓reduceDIte]
    exact measurable_const

variable [Fintype V]

private lemma singleton_finset_pi_equiv {V : Type*} {X : V → Type*}
    [∀ v, MeasurableSpace (X v)] (μ : ∀ v, Measure (X v)) [∀ v, SigmaFinite (μ v)]
    (T : Finset V) {a : V} (ha : ∀ w, w ∈ T ↔ w = a) :
    ∃ Φ : X a ≃ᵐ (∀ w : T, X w.val),
      MeasurePreserving Φ (μ a) (Measure.pi fun w : T ↦ μ w.val) ∧
        ∀ (t : X a) (h : a ∈ T), Φ t ⟨a, h⟩ = t := by
  let e : Unit ≃ T :=
    { toFun := fun _ ↦ ⟨a, (ha a).2 rfl⟩
      invFun := fun _ ↦ ()
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨w, hw⟩ ↦ by
        obtain rfl : w = a := (ha w).1 hw
        rfl }
  have hp₁ : MeasurePreserving (MeasurableEquiv.funUnique Unit (X a)).symm
      (μ a) (Measure.pi fun _ : Unit ↦ μ a) :=
    (measurePreserving_funUnique (μ a) Unit).symm
  have hp₂ : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun w : T ↦ X w.val) e)
      (Measure.pi fun _ : Unit ↦ μ a) (Measure.pi fun w : T ↦ μ w.val) :=
    measurePreserving_piCongrLeft (fun w : T ↦ μ w.val) e
  let Φ : X a ≃ᵐ (∀ w : T, X w.val) :=
    (MeasurableEquiv.funUnique Unit (X a)).symm.trans
      (MeasurableEquiv.piCongrLeft (fun w : T ↦ X w.val) e)
  refine ⟨Φ, hp₂.comp hp₁, fun t h ↦ ?_⟩
  change Φ t (e ()) = t
  simp only [Φ, MeasurableEquiv.trans_apply]
  exact Equiv.piCongrLeft_apply_apply (fun w : T ↦ X w.val) e _ ()

/-- **General Product-Measure DAG Factorization** (Wasserman, Definition 17.3):
a density `f : (∀ v, X v) → ℝ≥0` factors over `G` with respect to product measure `Measure.pi μ`
if there exist jointly measurable conditional density kernels `κ v pa y` (with
`∫⁻ y, κ v pa y ∂μ v = 1` for every parent configuration `pa`) such that
`f x = ∏ v, κ v (x|_{pa(v)}) (x v)`. -/
def MeasurableFactorsOverDAG {V : Type*} [Fintype V] [DecidableEq V]
    {X : V → Type*} [∀ v, MeasurableSpace (X v)]
    (μ : ∀ v, Measure (X v)) (G : DAG V) (f : (∀ v, X v) → ℝ≥0) : Prop :=
  ∃ κ : ∀ v : V, ((u : G.parents v) → X u) → X v → ℝ≥0,
    (∀ v, Measurable (Function.uncurry (κ v))) ∧
    (∀ v pa, ∫⁻ y : X v, (κ v pa y : ℝ≥0∞) ∂μ v = 1) ∧
    (∀ x, f x = ∏ v : V, κ v (fun u ↦ x u.val) (x v))

/-- Every density factoring measurably over a DAG `G` is measurable. -/
theorem MeasurableFactorsOverDAG.measurable {X : V → Type*} [∀ v, MeasurableSpace (X v)]
    {μ : ∀ v, Measure (X v)} {G : DAG V} {f : (∀ v, X v) → ℝ≥0}
    (hfac : MeasurableFactorsOverDAG μ G f) : Measurable f := by
  obtain ⟨κ, hκ_meas, -, hprod⟩ := hfac
  rw [show f = fun x ↦ ∏ v : V, κ v (fun u ↦ x u.val) (x v) from funext hprod]
  refine Finset.measurable_prod _ fun v _ ↦ ?_
  have hpa : Measurable (fun x : ∀ w, X w ↦ ((fun u : G.parents v ↦ x u.val), x v)) :=
    (Measurable.of_eval fun u ↦ measurable_pi_apply u.val).prodMk (measurable_pi_apply v)
  exact (hκ_meas v).comp hpa

private lemma lintegral_densityMargin_update {X : V → Type*} [∀ v, MeasurableSpace (X v)]
    (μ : ∀ v, Measure (X v)) [∀ v, SigmaFinite (μ v)] {f : (∀ v, X v) → ℝ≥0}
    (hf : Measurable f) {T : Finset V} {s : V} (hs : s ∈ T) (x : ∀ v, X v) :
    ∫⁻ ys : X s, Ch18.densityMargin μ f T (Function.update x s ys) ∂μ s =
      Ch18.densityMargin μ f (T.erase s) x := by
  have hsub := Ch18.lintegral_densityMargin_eq_densityMargin_sdiff μ hf
    (singleton_subset_iff.2 hs) x
  rw [sdiff_singleton_eq_erase] at hsub
  rw [← hsub]
  obtain ⟨Φs, hmps, hΦs⟩ := singleton_finset_pi_equiv μ ({s} : Finset V) (fun _ ↦ mem_singleton)
  have hemb := hmps.lintegral_comp_emb Φs.measurableEmbedding
    (fun y : ∀ w : ({s} : Finset V), X w.val ↦
      Ch18.densityMargin μ f T (Ch18.mergeIn {s} x y))
  refine (lintegral_congr fun ys ↦ ?_).trans hemb
  have hupd : Ch18.mergeIn {s} x (Φs ys) = Function.update x s ys := by
    ext w
    by_cases hw : w = s
    · subst hw
      simp [Ch18.mergeIn, hΦs ys (mem_singleton_self _)]
    · simp [Ch18.mergeIn, Function.update, hw]
  rw [hupd]

private lemma densityMargin_empty_eq_lintegral {X : V → Type*} [∀ v, MeasurableSpace (X v)]
    (μ : ∀ v, Measure (X v)) [∀ v, SigmaFinite (μ v)] (f : (∀ v, X v) → ℝ≥0)
    (x : ∀ v, X v) :
    Ch18.densityMargin μ f ∅ x = ∫⁻ z : ∀ v, X v, (f z : ℝ≥0∞) ∂Measure.pi μ := by
  let e : V ≃ {v : V // v ∉ (∅ : Finset V)} :=
    { toFun := fun v ↦ ⟨v, notMem_empty v⟩
      invFun := fun v ↦ v.val
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  let Φ : (∀ v, X v) ≃ᵐ (∀ v : {v : V // v ∉ (∅ : Finset V)}, X v.val) :=
    MeasurableEquiv.piCongrLeft (fun v : {v : V // v ∉ (∅ : Finset V)} ↦ X v.val) e
  have hmp : MeasurePreserving Φ (Measure.pi μ)
      (Measure.pi fun v : {v : V // v ∉ (∅ : Finset V)} ↦ μ v.val) :=
    measurePreserving_piCongrLeft (fun v : {v : V // v ∉ (∅ : Finset V)} ↦ μ v.val) e
  rw [Ch18.densityMargin, ← hmp.lintegral_comp_emb Φ.measurableEmbedding]
  refine lintegral_congr fun z ↦ ?_
  have hmerge : Ch18.mergeOut ∅ x (Φ z) = z := by
    ext v
    have hnot : v ∉ (∅ : Finset V) := notMem_empty v
    change (if hv : v ∈ (∅ : Finset V) then x v else Φ z ⟨v, hv⟩) = z v
    rw [dite_eq_right (fun hv ↦ absurd hv hnot)]
    change Φ z (e v) = z v
    exact Equiv.piCongrLeft_apply_apply (fun w : {w : V // w ∉ (∅ : Finset V)} ↦ X w.val) e z v
  rw [hmerge]

/-- If `f` factors over a DAG `G` with normalized conditional density kernels `κ`, then the
marginal density on any ancestral set `A` equals the partial product
`∏ v ∈ A, (κ v (x|_{pa(v)}) (x v) : ℝ≥0∞)`. -/
theorem densityMargin_of_measurableFactorsOverDAG_ancestral {X : V → Type*}
    [∀ v, MeasurableSpace (X v)] (μ : ∀ v, Measure (X v)) [∀ v, SigmaFinite (μ v)]
    {G : DAG V} {f : (∀ v, X v) → ℝ≥0}
    {κ : ∀ v : V, ((u : G.parents v) → X u) → X v → ℝ≥0}
    (hκ_meas : ∀ v, Measurable (Function.uncurry (κ v)))
    (hκ_int : ∀ v pa, ∫⁻ y : X v, (κ v pa y : ℝ≥0∞) ∂μ v = 1)
    (hf : ∀ x, f x = ∏ v : V, κ v (fun u ↦ x u.val) (x v))
    {A : Finset V} (hA : G.IsAncestral A) (x : ∀ v, X v) :
    Ch18.densityMargin μ f A x = ∏ v ∈ A, (κ v (fun u ↦ x u.val) (x v) : ℝ≥0∞) := by
  have hf_meas : Measurable f :=
    MeasurableFactorsOverDAG.measurable ⟨κ, hκ_meas, hκ_int, hf⟩
  obtain ⟨rank, hrank⟩ := G.acyclic
  suffices h : ∀ k (B : Finset V), #(univ \ B) = k → G.IsAncestral B →
      ∀ y, Ch18.densityMargin μ f B y = ∏ v ∈ B, (κ v (fun u ↦ y u.val) (y v) : ℝ≥0∞) from
    h #(univ \ A) A rfl hA x
  intro k
  induction k with
  | zero =>
    intro B hcard _ y
    have hBuniv : B = univ := by
      rw [card_eq_zero, sdiff_eq_empty_iff_subset] at hcard
      exact eq_univ_iff_forall.2 fun v ↦ hcard (mem_univ v)
    rw [hBuniv, Ch18.densityMargin_univ, hf y, ENNReal.ofNNReal_finsetProd]
  | succ k ih =>
    intro B hcard hB y
    have hne : (univ \ B).Nonempty := by
      rw [← card_pos, hcard]
      exact Nat.succ_pos k
    obtain ⟨s, hs, hsmin⟩ := (univ \ B).exists_min_image rank hne
    have hsB : s ∉ B := (mem_sdiff.1 hs).2
    let B' := insert s B
    have hB' : G.IsAncestral B' := by
      intro v hv u hu
      rcases mem_insert.1 hv with hvs | hvB
      · rw [hvs] at hu
        have hlt : rank u < rank s := hrank u s (G.mem_parents.1 hu)
        have huNotDiff : u ∉ univ \ B := fun huDiff ↦
          Nat.not_lt_of_ge (hsmin u huDiff) hlt
        simp only [mem_sdiff, mem_univ, true_and, not_not] at huNotDiff
        exact mem_insert_of_mem huNotDiff
      · exact mem_insert_of_mem (hB v hvB hu)
    have hcard' : #(univ \ B') = k := by
      have hdiff : univ \ B' = (univ \ B).erase s := by
        ext w
        simp [B', mem_sdiff, mem_erase]
      rw [hdiff, card_erase_of_mem hs, hcard]
      simp
    have hsum := lintegral_densityMargin_update μ hf_meas (mem_insert_self s B) y
    change ∫⁻ ys : X s, Ch18.densityMargin μ f B' (Function.update y s ys) ∂μ s =
      Ch18.densityMargin μ f (B'.erase s) y at hsum
    rw [show B'.erase s = B from erase_insert hsB] at hsum
    rw [← hsum]
    have hterm : ∀ ys : X s,
        Ch18.densityMargin μ f B' (Function.update y s ys) =
          (κ s (fun u ↦ y u.val) ys : ℝ≥0∞) *
            ∏ v ∈ B, (κ v (fun u ↦ y u.val) (y v) : ℝ≥0∞) := by
      intro ys
      rw [ih B' hcard' hB' (Function.update y s ys), prod_insert hsB]
      have hs_pa : (fun u : G.parents s ↦ Function.update y s ys u.val) =
          fun u : G.parents s ↦ y u.val := by
        ext u
        have hgu : G.edge u.val s := G.mem_parents.1 u.property
        have hus : u.val ≠ s := fun heq ↦ by rw [heq] at hgu; exact G.irrefl s hgu
        simp [Function.update, hus]
      have hrest :
          (∏ v ∈ B, (κ v (fun u ↦ Function.update y s ys u.val)
              (Function.update y s ys v) : ℝ≥0∞)) =
            ∏ v ∈ B, (κ v (fun u ↦ y u.val) (y v) : ℝ≥0∞) := by
        refine prod_congr rfl fun v hv ↦ ?_
        have hvs : v ≠ s := fun heq ↦ hsB (heq ▸ hv)
        have hpa : (fun u : G.parents v ↦ Function.update y s ys u.val) =
            fun u : G.parents v ↦ y u.val := by
          ext u
          have huB : u.val ∈ B := hB v hv u.property
          have hus : u.val ≠ s := fun heq ↦ hsB (heq ▸ huB)
          simp [Function.update, hus]
        rw [hpa, Function.update_of_ne hvs]
      simp [hs_pa, hrest]
    have hκs_meas : Measurable (fun ys : X s ↦ (κ s (fun u ↦ y u.val) ys : ℝ≥0∞)) :=
      measurable_coe_nnreal_ennreal.comp ((hκ_meas s).comp (measurable_const.prodMk measurable_id))
    simp_rw [hterm]
    rw [lintegral_mul_const _ hκs_meas, hκ_int s _, one_mul]

/-- Any density factoring measurably over a DAG integrates to `1` wrt `Measure.pi μ`. -/
theorem measurableFactorsOverDAG_lintegral_eq_one {X : V → Type*} [∀ v, MeasurableSpace (X v)]
    (μ : ∀ v, Measure (X v)) [∀ v, SigmaFinite (μ v)] {G : DAG V} {f : (∀ v, X v) → ℝ≥0}
    (hfac : MeasurableFactorsOverDAG μ G f) :
    ∫⁻ x : ∀ v, X v, (f x : ℝ≥0∞) ∂Measure.pi μ = 1 := by
  classical
  obtain ⟨κ, hκ_meas, hκ_int, hf⟩ := hfac
  by_cases hne : Nonempty (∀ v, X v)
  · obtain ⟨x⟩ := hne
    have h0 := densityMargin_of_measurableFactorsOverDAG_ancestral μ hκ_meas hκ_int hf
      G.isAncestral_empty x
    rw [densityMargin_empty_eq_lintegral, prod_empty] at h0
    exact h0
  · exfalso
    have hEx : ∃ v : V, IsEmpty (X v) := by
      by_contra hAll
      push Not at hAll
      exact hne ⟨fun v ↦ Classical.arbitrary (X v)⟩
    obtain ⟨rank, hrank⟩ := G.acyclic
    let E : Finset V := univ.filter (fun v ↦ IsEmpty (X v))
    have hE : E.Nonempty := by
      obtain ⟨v, hv⟩ := hEx
      exact ⟨v, mem_filter.2 ⟨mem_univ v, hv⟩⟩
    obtain ⟨v, hvE, hvmin⟩ := E.exists_min_image rank hE
    have hv_empty : IsEmpty (X v) := (mem_filter.1 hvE).2
    have hpa_ne : ∀ u : G.parents v, Nonempty (X u.val) := by
      intro u
      by_contra hu
      have huE : u.val ∈ E := mem_filter.2 ⟨mem_univ _, not_nonempty_iff.1 hu⟩
      have hgu : G.edge u.val v := G.mem_parents.1 u.property
      exact Nat.not_lt_of_ge (hvmin u.val huE) (hrank u.val v hgu)
    have h0 := hκ_int v (fun u ↦ Classical.choice (hpa_ne u))
    have huniv_empty : (Set.univ : Set (X v)) = ∅ := Set.univ_eq_empty_iff.2 hv_empty
    have hint0 : ∫⁻ y : X v, (κ v (fun u ↦ Classical.choice (hpa_ne u)) y : ℝ≥0∞) ∂μ v = 0 := by
      rw [← setLIntegral_univ, huniv_empty, setLIntegral_empty]
    rw [hint0] at h0
    exact zero_ne_one h0

/-- Any density factoring measurably over a DAG induces a genuine `IsProbabilityMeasure` via
`(Measure.pi μ).withDensity (f ·)`. -/
theorem isProbabilityMeasure_of_measurableFactorsOverDAG {X : V → Type*}
    [∀ v, MeasurableSpace (X v)] (μ : ∀ v, Measure (X v)) [∀ v, SigmaFinite (μ v)]
    (G : DAG V) {f : (∀ v, X v) → ℝ≥0} (hfac : MeasurableFactorsOverDAG μ G f) :
    IsProbabilityMeasure ((Measure.pi μ).withDensity fun x ↦ (f x : ℝ≥0∞)) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  exact measurableFactorsOverDAG_lintegral_eq_one μ hfac

/-- Under counting measure on finite discrete coordinate spaces, `MeasurableFactorsOverDAG`
coincides with the discrete `FactorsOverDAG`. -/
theorem measurableFactorsOverDAG_count_iff {X : V → Type*} [∀ v, Fintype (X v)]
    [∀ v, MeasurableSpace (X v)] [∀ v, DiscreteMeasurableSpace (X v)]
    (G : DAG V) (f : (∀ v, X v) → ℝ≥0) :
    MeasurableFactorsOverDAG (fun _ ↦ Measure.count) G f ↔ FactorsOverDAG G f := by
  constructor
  · rintro ⟨κ, -, hκ_int, hf⟩
    refine ⟨κ, fun v pa ↦ ?_, hf⟩
    have h := hκ_int v pa
    rw [lintegral_count, tsum_fintype, ← ENNReal.ofNNReal_finsetSum, ← ENNReal.coe_one,
      ENNReal.coe_inj] at h
    simpa [NNReal.eq_iff] using h
  · rintro ⟨κ, hκ_sum, hf⟩
    refine ⟨κ, fun v ↦ measurable_of_countable _, fun v pa ↦ ?_, hf⟩
    rw [lintegral_count, tsum_fintype, ← ENNReal.ofNNReal_finsetSum]
    simp [hκ_sum v pa]

end MeasurableDAGFactorization

section GeneralLocalMarkov

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **General Product-Measure Local Markov Property** for a DAG `G` (Wasserman, Definition 17.5 /
Theorem 17.6): every variable `v` is conditionally independent of its non-descendants given its
parents under `Ch18.DensityCondIndep μ f`. -/
def DensityIsLocalMarkovDAG {V : Type*} [Fintype V] [DecidableEq V]
    {X : V → Type*} [∀ v, MeasurableSpace (X v)]
    (μ : ∀ v, Measure (X v)) (G : DAG V) (f : (∀ v, X v) → ℝ≥0) : Prop :=
  ∀ v : V, Ch18.DensityCondIndep μ f {v} (G.nonDescendants v) (G.parents v)

/-- Conditioning on `pa(v)`, density independence from `nonDescendants(v)` is equivalent to
density independence from `nonDescendants(v) \ pa(v)`. -/
theorem densityIsLocalMarkovDAG_iff_sdiff {X : V → Type*} [∀ v, MeasurableSpace (X v)]
    {μ : ∀ v, Measure (X v)} {G : DAG V} {f : (∀ v, X v) → ℝ≥0} :
    DensityIsLocalMarkovDAG μ G f ↔
      ∀ v : V, Ch18.DensityCondIndep μ f {v}
        (G.nonDescendants v \ G.parents v) (G.parents v) := by
  refine forall_congr' fun v ↦ ?_
  rw [densityCondIndep_sdiff_iff]
  have h1 : ({v} : Finset V) \ G.parents v = {v} := by
    have hvpa : v ∉ G.parents v := fun h ↦ G.irrefl v (G.mem_parents.1 h)
    ext w
    simp only [mem_sdiff, mem_singleton]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hvpa⟩⟩
  rw [h1]

/-- **Forward Direction of Theorem 17.6 (General Product-Measure Spaces)**:
if `f` factors measurably over `G`, then `f` satisfies `DensityIsLocalMarkovDAG μ G f`. -/
theorem measurableFactorsOverDAG_implies_densityLocalMarkov {X : V → Type*}
    [∀ v, MeasurableSpace (X v)] {μ : ∀ v, Measure (X v)} [∀ v, SigmaFinite (μ v)]
    {G : DAG V} {f : (∀ v, X v) → ℝ≥0} (hfac : MeasurableFactorsOverDAG μ G f) :
    DensityIsLocalMarkovDAG μ G f := by
  have hf_meas : Measurable f := hfac.measurable
  obtain ⟨κ, hκ_meas, hκ_int, hf⟩ := hfac
  intro v x
  let ND := G.nonDescendants v
  let Pa := G.parents v
  have hvND : v ∉ ND := G.self_notMem_nonDescendants v
  have hPaND : Pa ⊆ ND := G.parents_subset_nonDescendants v
  have hND_anc : G.IsAncestral ND := G.isAncestral_nonDescendants v
  have hvND_anc : G.IsAncestral (insert v ND) := G.isAncestral_insert_nonDescendants v
  have hmND : ∀ y, Ch18.densityMargin μ f ND y =
      ∏ w ∈ ND, (κ w (fun u ↦ y u.val) (y w) : ℝ≥0∞) :=
    densityMargin_of_measurableFactorsOverDAG_ancestral μ hκ_meas hκ_int hf hND_anc
  have hmvND : ∀ y, Ch18.densityMargin μ f (insert v ND) y =
      (κ v (fun u ↦ y u.val) (y v) : ℝ≥0∞) * Ch18.densityMargin μ f ND y := by
    intro y
    rw [densityMargin_of_measurableFactorsOverDAG_ancestral μ hκ_meas hκ_int hf hvND_anc y,
      prod_insert hvND, hmND y]
  have hmvPa : Ch18.densityMargin μ f (insert v Pa) x =
      (κ v (fun u ↦ x u.val) (x v) : ℝ≥0∞) * Ch18.densityMargin μ f Pa x := by
    have hsub1 : ND \ Pa ⊆ insert v ND := sdiff_subset.trans (subset_insert v ND)
    have hsub2 : ND \ Pa ⊆ ND := sdiff_subset
    have h1 := Ch18.lintegral_densityMargin_eq_densityMargin_sdiff μ hf_meas hsub1 x
    have h2 := Ch18.lintegral_densityMargin_eq_densityMargin_sdiff μ hf_meas hsub2 x
    have hs1 : insert v ND \ (ND \ Pa) = insert v Pa := by
      ext w
      simp only [mem_sdiff, mem_insert]
      by_cases hwv : w = v
      · subst hwv; simp [hvND]
      · have : w ∈ Pa → w ∈ ND := fun h ↦ hPaND h
        tauto
    have hs2 : ND \ (ND \ Pa) = Pa := Finset.sdiff_sdiff_eq_self hPaND
    rw [hs1] at h1
    rw [hs2] at h2
    rw [← h1, ← h2]
    have hm_nd_in : Measurable
        (fun y : ∀ w : {w : V // w ∈ ND \ Pa}, X w.val ↦
          Ch18.densityMargin μ f ND (Ch18.mergeIn (ND \ Pa) x y)) :=
      (Ch18.measurable_densityMargin μ hf_meas ND).comp (measurable_mergeIn (ND \ Pa) x)
    rw [← lintegral_const_mul _ hm_nd_in]
    refine lintegral_congr fun y ↦ ?_
    rw [hmvND (Ch18.mergeIn (ND \ Pa) x y)]
    congr 1
    have hvnot : v ∉ ND \ Pa := fun h ↦ hvND (mem_sdiff.1 h).1
    have hyv : Ch18.mergeIn (ND \ Pa) x y v = x v := by simp [Ch18.mergeIn, hvnot]
    have hypa : (fun u : G.parents v ↦ Ch18.mergeIn (ND \ Pa) x y u.val) =
        fun u : G.parents v ↦ x u.val := by
      ext u
      have hunot : u.val ∉ ND \ Pa := fun h ↦ (mem_sdiff.1 h).2 u.property
      simp [Ch18.mergeIn, hunot]
    rw [hyv, hypa]
  have hunion1 : {v} ∪ ND ∪ Pa = insert v ND := by
    ext w
    simp only [mem_union, mem_singleton, mem_insert]
    tauto
  have hunion2 : {v} ∪ Pa = insert v Pa := by ext w; simp
  have hunion3 : ND ∪ Pa = ND := union_eq_left.2 hPaND
  rw [hunion1, hunion2, hunion3, hmvND x, hmvPa]
  ring

/-- **Backward Direction of Theorem 17.6 (General Product-Measure Spaces)**:
any normalized (`∫⁻ x, f x ∂Measure.pi μ = 1`), strictly positive measurable density `f` with
finite marginals satisfying `DensityIsLocalMarkovDAG μ G f` factors measurably over `G`. -/
theorem densityLocalMarkov_implies_measurableFactorsOverDAG {X : V → Type*}
    [∀ v, MeasurableSpace (X v)] {μ : ∀ v, Measure (X v)} [∀ v, SigmaFinite (μ v)]
    [∀ v, NeZero (μ v)] {G : DAG V} {f : (∀ v, X v) → ℝ≥0}
    (hf : Measurable f) (hpos : ∀ x, 0 < f x)
    (hfin : ∀ T x, Ch18.densityMargin μ f T x ≠ ⊤)
    (hnorm : ∫⁻ x : ∀ v, X v, (f x : ℝ≥0∞) ∂Measure.pi μ = 1)
    (hlm : DensityIsLocalMarkovDAG μ G f) :
    MeasurableFactorsOverDAG μ G f := by
  have hne : Nonempty (∀ v, X v) := by
    by_contra hempty
    have hEmpty : IsEmpty (∀ v, X v) := not_nonempty_iff.1 hempty
    have huniv_empty : (Set.univ : Set (∀ v, X v)) = ∅ := Set.univ_eq_empty_iff.2 hEmpty
    rw [← setLIntegral_univ, huniv_empty, setLIntegral_empty] at hnorm
    exact zero_ne_one hnorm
  obtain ⟨x0⟩ := hne
  let basePa : ∀ v : V, ((u : G.parents v) → X u) → ∀ w : V, X w :=
    fun v pa w ↦ if h : w ∈ G.parents v then pa ⟨w, h⟩ else x0 w
  let κ : ∀ v : V, ((u : G.parents v) → X u) → X v → ℝ≥0 := fun v pa y ↦
    let z := basePa v pa
    (Ch18.densityMargin μ f (insert v (G.parents v)) (Function.update z v y) /
      Ch18.densityMargin μ f (G.parents v) z).toNNReal
  have hκ_fin : ∀ v pa y,
      Ch18.densityMargin μ f (insert v (G.parents v)) (Function.update (basePa v pa) v y) /
        Ch18.densityMargin μ f (G.parents v) (basePa v pa) ≠ ⊤ := fun v pa y ↦ by
    refine ENNReal.div_ne_top (hfin _ _) ?_
    exact (Ch18.densityMargin_pos μ hf hpos (G.parents v) (basePa v pa)).ne'
  refine ⟨κ, ?_, ?_, ?_⟩
  · intro v
    have hbase : Measurable (fun p : ((u : G.parents v) → X u) × X v ↦
        basePa v p.1) := by
      refine Measurable.of_eval fun w ↦ ?_
      by_cases hw : w ∈ G.parents v
      · simp only [basePa, hw, ↓reduceDIte]
        exact (measurable_pi_apply (⟨w, hw⟩ : G.parents v)).comp measurable_fst
      · simp only [basePa, hw, ↓reduceDIte]
        exact measurable_const
    have hupd : Measurable (fun p : ((u : G.parents v) → X u) × X v ↦
        Function.update (basePa v p.1) v p.2) := by
      refine Measurable.of_eval fun w ↦ ?_
      by_cases hw : w = v
      · subst hw
        simpa [Function.update] using measurable_snd
      · simp only [Function.update, hw]
        exact (measurable_pi_apply w).comp hbase
    have hnum : Measurable (fun p : ((u : G.parents v) → X u) × X v ↦
        Ch18.densityMargin μ f (insert v (G.parents v)) (Function.update (basePa v p.1) v p.2)) :=
      (Ch18.measurable_densityMargin μ hf (insert v (G.parents v))).comp hupd
    have hden : Measurable (fun p : ((u : G.parents v) → X u) × X v ↦
        Ch18.densityMargin μ f (G.parents v) (basePa v p.1)) :=
      (Ch18.measurable_densityMargin μ hf (G.parents v)).comp hbase
    exact ENNReal.measurable_toNNReal.comp (hnum.div hden)
  · intro v pa
    set z := basePa v pa
    have hz0 : Ch18.densityMargin μ f (G.parents v) z ≠ 0 :=
      (Ch18.densityMargin_pos μ hf hpos (G.parents v) z).ne'
    have hztop : Ch18.densityMargin μ f (G.parents v) z ≠ ⊤ := hfin (G.parents v) z
    have hcoe : ∀ y : X v, (κ v pa y : ℝ≥0∞) =
        Ch18.densityMargin μ f (insert v (G.parents v)) (Function.update z v y) /
          Ch18.densityMargin μ f (G.parents v) z := fun y ↦
      ENNReal.coe_toNNReal (hκ_fin v pa y)
    simp_rw [hcoe, div_eq_mul_inv]
    have hnum_m : Measurable (fun y : X v ↦
        Ch18.densityMargin μ f (insert v (G.parents v)) (Function.update z v y)) := by
      refine (Ch18.measurable_densityMargin μ hf _).comp (Measurable.of_eval fun w ↦ ?_)
      by_cases hw : w = v
      · subst hw; simp only [Function.update_self]; exact measurable_id
      · simp only [Function.update_of_ne hw]; exact measurable_const
    rw [lintegral_mul_const _ hnum_m,
      lintegral_densityMargin_update μ hf (mem_insert_self v (G.parents v)) z]
    have hv_not_pa : v ∉ G.parents v := fun hv ↦ G.irrefl v (G.mem_parents.1 hv)
    rw [erase_insert hv_not_pa, ← div_eq_mul_inv]
    exact ENNReal.div_self hz0 hztop
  · obtain ⟨rank, hrank⟩ := G.acyclic
    suffices h : ∀ k (A : Finset V), #A = k → G.IsAncestral A →
        ∀ x, Ch18.densityMargin μ f A x = ∏ v ∈ A, (κ v (fun u ↦ x u.val) (x v) : ℝ≥0∞) by
      intro x
      have hx := h #univ univ rfl G.isAncestral_univ x
      rw [Ch18.densityMargin_univ, ← ENNReal.ofNNReal_finsetProd, ENNReal.coe_inj] at hx
      exact hx
    intro k
    induction k with
    | zero =>
      intro A hcard _ x
      rw [card_eq_zero.1 hcard, densityMargin_empty_eq_lintegral, hnorm, prod_empty]
    | succ k ih =>
      intro A hcard hA x
      have hAne : A.Nonempty := by rw [← card_pos, hcard]; exact Nat.succ_pos k
      obtain ⟨v, hvA, hvmax⟩ := A.exists_max_image rank hAne
      let A' := A.erase v
      have hcard' : #A' = k := by rw [card_erase_of_mem hvA, hcard]; simp
      have hA' : G.IsAncestral A' := by
        intro w hw u hu
        have hwA : w ∈ A := erase_subset _ _ hw
        have huA : u ∈ A := hA w hwA hu
        have huv : u ≠ v := by
          intro heq
          subst heq
          exact Nat.not_lt_of_ge (hvmax w hwA) (hrank u w (G.mem_parents.1 hu))
        exact mem_erase.2 ⟨huv, huA⟩
      have hpa_sub : G.parents v ⊆ A' := by
        intro u hu
        have huA : u ∈ A := hA v hvA hu
        have hgu : G.edge u v := G.mem_parents.1 hu
        have huv : u ≠ v := fun heq ↦ G.irrefl v (heq ▸ hgu)
        exact mem_erase.2 ⟨huv, huA⟩
      have hv_not_A' : v ∉ A' := notMem_erase v A
      have hv_not_pa : v ∉ G.parents v := fun hv ↦ G.irrefl v (G.mem_parents.1 hv)
      have hA'_sub_nd : A' ⊆ G.nonDescendants v := by
        intro w hw
        rw [DAG.mem_nonDescendants]
        intro hreach
        rcases Relation.reflTransGen_iff_eq_or_transGen.1 hreach with rfl | htrans
        · exact (mem_erase.1 hw).1 rfl
        · exact Nat.not_lt_of_ge (hvmax w (erase_subset _ _ hw))
            (G.rank_lt_of_transGen hrank htrans)
      have hlm_sdiff := (densityIsLocalMarkovDAG_iff_sdiff.1 hlm) v
      have hdisj_v_nd : Disjoint ({v} : Finset V) (G.nonDescendants v \ G.parents v) := by
        rw [Finset.disjoint_singleton_left]
        exact fun h ↦ G.self_notMem_nonDescendants v (mem_sdiff.1 h).1
      have hdisj_v_pa : Disjoint ({v} : Finset V) (G.parents v) :=
        Finset.disjoint_singleton_left.2 hv_not_pa
      have hsub_sdiff : A' \ G.parents v ⊆ G.nonDescendants v \ G.parents v :=
        sdiff_subset_sdiff hA'_sub_nd le_rfl
      have hci_sdiff := hlm_sdiff.mono_right_of_disjoint μ hf hsub_sdiff hdisj_v_nd hdisj_v_pa
        disjoint_sdiff_self_left x
      have hunion1 : {v} ∪ (A' \ G.parents v) ∪ G.parents v = A := by
        ext w
        simp only [mem_union, mem_singleton, mem_sdiff, A', mem_erase]
        by_cases hw : w = v
        · subst hw; simp [hvA]
        · have : w ∈ G.parents v → w ∈ A := fun h ↦ hA v hvA h
          tauto
      have hunion2 : {v} ∪ G.parents v = insert v (G.parents v) := by ext w; simp
      have hunion3 : (A' \ G.parents v) ∪ G.parents v = A' := sdiff_union_of_subset hpa_sub
      rw [hunion1, hunion2, hunion3] at hci_sdiff
      have hprod : (∏ w ∈ A, (κ w (fun u ↦ x u.val) (x w) : ℝ≥0∞)) =
          (κ v (fun u ↦ x u.val) (x v) : ℝ≥0∞) *
            ∏ w ∈ A', (κ w (fun u ↦ x u.val) (x w) : ℝ≥0∞) := by
        rw [← insert_erase hvA, prod_insert hv_not_A']
      rw [hprod, ← ih A' hcard' hA' x]
      have hmpa_pos : Ch18.densityMargin μ f (G.parents v) x ≠ 0 :=
        (Ch18.densityMargin_pos μ hf hpos (G.parents v) x).ne'
      have hmpa_fin : Ch18.densityMargin μ f (G.parents v) x ≠ ⊤ := hfin (G.parents v) x
      have hz_eq_pa : Ch18.densityMargin μ f (G.parents v) (basePa v (fun u ↦ x u.val)) =
          Ch18.densityMargin μ f (G.parents v) x := by
        refine Ch18.dependsOn_densityMargin μ f (G.parents v) fun w hw ↦ ?_
        exact dite_eq_left (Finset.mem_coe.1 hw)
      have hz_eq_ins : Ch18.densityMargin μ f (insert v (G.parents v))
            (Function.update (basePa v (fun u ↦ x u.val)) v (x v)) =
          Ch18.densityMargin μ f (insert v (G.parents v)) x := by
        refine Ch18.dependsOn_densityMargin μ f (insert v (G.parents v)) fun w hw ↦ ?_
        rcases mem_insert.1 (Finset.mem_coe.1 hw) with rfl | hwpa
        · simp
        · have hgw : G.edge w v := G.mem_parents.1 hwpa
          have hwv : w ≠ v := fun heq ↦ G.irrefl v (heq ▸ hgw)
          rw [Function.update_of_ne hwv]
          exact dite_eq_left hwpa
      have hκv : (κ v (fun u ↦ x u.val) (x v) : ℝ≥0∞) =
          Ch18.densityMargin μ f (insert v (G.parents v)) x /
            Ch18.densityMargin μ f (G.parents v) x := by
        dsimp only [κ]
        rw [ENNReal.coe_toNNReal (hκ_fin v (fun u ↦ x u.val) (x v)), hz_eq_pa, hz_eq_ins]
      rw [hκv, div_eq_mul_inv, mul_comm _ (Ch18.densityMargin μ f A' x), ← mul_assoc,
        mul_comm (Ch18.densityMargin μ f A' x) (Ch18.densityMargin μ f (insert v (G.parents v)) x),
        ← hci_sdiff, mul_comm (Ch18.densityMargin μ f (G.parents v) x), mul_assoc,
        ENNReal.mul_inv_cancel hmpa_pos hmpa_fin, mul_one]

/-- **Theorem 17.6 (General Product-Measure Local Markov ↔ DAG Factorization)**:
under `σ`-finite positive product measure `Measure.pi μ`, for any normalized strictly positive
measurable density `f` with finite marginals, `f` factors measurably over `G` if and only if `f`
satisfies the local Markov property `DensityIsLocalMarkovDAG μ G f`. -/
theorem measurableFactorsOverDAG_iff_densityLocalMarkov {X : V → Type*}
    [∀ v, MeasurableSpace (X v)] {μ : ∀ v, Measure (X v)} [∀ v, SigmaFinite (μ v)]
    [∀ v, NeZero (μ v)] {G : DAG V} {f : (∀ v, X v) → ℝ≥0}
    (hf : Measurable f) (hpos : ∀ x, 0 < f x)
    (hfin : ∀ T x, Ch18.densityMargin μ f T x ≠ ⊤)
    (hnorm : ∫⁻ x : ∀ v, X v, (f x : ℝ≥0∞) ∂Measure.pi μ = 1) :
    MeasurableFactorsOverDAG μ G f ↔ DensityIsLocalMarkovDAG μ G f :=
  ⟨measurableFactorsOverDAG_implies_densityLocalMarkov,
   densityLocalMarkov_implies_measurableFactorsOverDAG hf hpos hfin hnorm⟩

/-- Any density factoring measurably over a DAG `G` induces a finite measure. -/
theorem isFiniteMeasure_of_measurableFactorsOverDAG {X : V → Type*}
    [∀ v, MeasurableSpace (X v)] (μ : ∀ v, Measure (X v)) [∀ v, SigmaFinite (μ v)]
    (G : DAG V) {f : (∀ v, X v) → ℝ≥0} (hfac : MeasurableFactorsOverDAG μ G f) :
    IsFiniteMeasure ((Measure.pi μ).withDensity fun x ↦ (f x : ℝ≥0∞)) :=
  ⟨by
    rw [(isProbabilityMeasure_of_measurableFactorsOverDAG μ G hfac).measure_univ]
    exact ENNReal.one_lt_top⟩

/-- Any strictly positive density factoring measurably over `G` on standard Borel coordinate
spaces satisfies the measure-theoretic local Markov property via `ProbabilityTheory.CondIndepFun`
(`ProbCondIndep`). -/
theorem probCondIndep_localMarkov_of_measurableFactorsOverDAG {X : V → Type*}
    [∀ v, MeasurableSpace (X v)] [∀ v, StandardBorelSpace (X v)]
    (μ : ∀ v, Measure (X v)) [∀ v, SigmaFinite (μ v)] [∀ v, NeZero (μ v)]
    {G : DAG V} {f : (∀ v, X v) → ℝ≥0}
    (hpos : ∀ x, 0 < f x) (hfin : ∀ T x, Ch18.densityMargin μ f T x ≠ ⊤)
    (hfac : MeasurableFactorsOverDAG μ G f) (v : V) :
    @ProbCondIndep V _ X _ _ _ ((Measure.pi μ).withDensity fun x ↦ (f x : ℝ≥0∞))
      (isFiniteMeasure_of_measurableFactorsOverDAG μ G hfac)
      {v} (G.nonDescendants v \ G.parents v) (G.parents v) := by
  have : IsProbabilityMeasure ((Measure.pi μ).withDensity fun x ↦ (f x : ℝ≥0∞)) :=
    isProbabilityMeasure_of_measurableFactorsOverDAG μ G hfac
  have hlm : Ch18.DensityCondIndep μ f {v} (G.nonDescendants v \ G.parents v) (G.parents v) :=
    densityIsLocalMarkovDAG_iff_sdiff.1
      (measurableFactorsOverDAG_implies_densityLocalMarkov hfac) v
  have hv_pa : v ∉ G.parents v := fun h ↦ G.irrefl v (G.mem_parents.1 h)
  have hv_nd : v ∉ G.nonDescendants v \ G.parents v := fun h ↦
    G.self_notMem_nonDescendants v (mem_sdiff.1 h).1
  exact densityCondIndep_imp_probCondIndep μ hfac.measurable hpos hfin
    (Finset.disjoint_singleton_left.2 hv_nd) (Finset.disjoint_singleton_left.2 hv_pa)
    disjoint_sdiff_self_left hlm

/-- **Almost-Everywhere General Product-Measure Local Markov Property** for a DAG `G` (Wasserman,
Definition 17.5 / Theorem 17.6): every variable `v` is conditionally independent of
`nonDescendants(v) \ parents(v)` given `parents(v)` under `Ch18.DensityCondIndepAE μ f`
(without requiring everywhere positivity `hpos` or everywhere finite marginals `hfin`). -/
def DensityIsLocalMarkovDAGAE {V : Type*} [Fintype V] [DecidableEq V]
    {X : V → Type*} [∀ v, MeasurableSpace (X v)]
    (μ : ∀ v, Measure (X v)) (G : DAG V) (f : (∀ v, X v) → ℝ≥0) : Prop :=
  ∀ v : V, Ch18.DensityCondIndepAE μ f {v} (G.nonDescendants v \ G.parents v) (G.parents v)

/-- Any measurable density factoring measurably over `G` on standard Borel coordinate spaces
satisfies the measure-theoretic local Markov property via `ProbabilityTheory.CondIndepFun`
(`ProbCondIndep`), without requiring everywhere positivity `hpos` or `hfin`. -/
theorem probCondIndep_localMarkov_of_measurableFactorsOverDAG_general {X : V → Type*}
    [∀ v, MeasurableSpace (X v)] [∀ v, StandardBorelSpace (X v)]
    (μ : ∀ v, Measure (X v)) [∀ v, SigmaFinite (μ v)]
    {G : DAG V} {f : (∀ v, X v) → ℝ≥0}
    (hfac : MeasurableFactorsOverDAG μ G f) (v : V) :
    @ProbCondIndep V _ X _ _ _ ((Measure.pi μ).withDensity fun x ↦ (f x : ℝ≥0∞))
      (isFiniteMeasure_of_measurableFactorsOverDAG μ G hfac)
      {v} (G.nonDescendants v \ G.parents v) (G.parents v) := by
  have : IsProbabilityMeasure ((Measure.pi μ).withDensity fun x ↦ (f x : ℝ≥0∞)) :=
    isProbabilityMeasure_of_measurableFactorsOverDAG μ G hfac
  have hlm :
      Ch18.DensityCondIndep μ f {v} (G.nonDescendants v \ G.parents v) (G.parents v) :=
    (densityIsLocalMarkovDAG_iff_sdiff.mp
      (measurableFactorsOverDAG_implies_densityLocalMarkov hfac)) v
  have hv_pa : v ∉ G.parents v := fun h ↦ G.irrefl v (G.mem_parents.mp h)
  have hv_nd : v ∉ G.nonDescendants v \ G.parents v := fun h ↦
    G.self_notMem_nonDescendants v (mem_sdiff.mp h).left
  exact (probCondIndep_iff_densityCondIndepAE_general μ hfac.measurable
    (Finset.disjoint_singleton_left.mpr hv_nd) (Finset.disjoint_singleton_left.mpr hv_pa)
    disjoint_sdiff_self_left).mpr (Filter.Eventually.of_forall hlm)

omit [DecidableEq V] in
private lemma neZero_of_lintegral_eq_one {X : V → Type*} [∀ v, MeasurableSpace (X v)]
    (μ : ∀ v, Measure (X v)) [∀ v, SigmaFinite (μ v)] {f : (∀ v, X v) → ℝ≥0}
    (hnorm : ∫⁻ x : ∀ v, X v, (f x : ℝ≥0∞) ∂Measure.pi μ = 1) :
    ∀ v : V, NeZero (μ v) := by
  intro v
  refine ⟨fun hv0 ↦ ?_⟩
  have huniv : (Measure.pi μ) Set.univ = 0 := by
    rw [Measure.pi_univ]
    exact Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv0])
  have hpi0 : Measure.pi μ = 0 := Measure.measure_univ_eq_zero.mp huniv
  rw [hpi0, lintegral_zero_measure] at hnorm
  exact zero_ne_one hnorm

private lemma exists_probDensity_of_sigmaFinite_neZero {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [SigmaFinite ν] [NeZero ν] :
    ∃ q : α → ℝ≥0, Measurable q ∧ ∫⁻ y : α, (q y : ℝ≥0∞) ∂ν = 1 := by
  have hex : ∃ n : ℕ, ν (spanningSets ν n) ≠ 0 := by
    by_contra hnone
    have hall : ∀ n : ℕ, ν (spanningSets ν n) = 0 := fun n ↦
      by_contra fun hn ↦ hnone ⟨n, hn⟩
    have h0 : ν Set.univ = 0 := by
      rw [← iUnion_spanningSets ν]
      exact measure_iUnion_null hall
    exact (NeZero.ne ν) (Measure.measure_univ_eq_zero.mp h0)
  obtain ⟨n, hn⟩ := hex
  let A : Set α := spanningSets ν n
  have hAm : MeasurableSet A := measurableSet_spanningSets ν n
  have hA_fin : ν A < ⊤ := measure_spanningSets_lt_top ν n
  let c : ℝ≥0 := (ν A)⁻¹.toNNReal
  refine ⟨A.indicator fun _ ↦ c, measurable_const.indicator hAm, ?_⟩
  have hcoe : ∀ y : α, ((A.indicator fun _ ↦ c) y : ℝ≥0∞) =
      A.indicator (fun _ ↦ (c : ℝ≥0∞)) y := fun y ↦ by
    by_cases hy : y ∈ A
    · simp [Set.indicator_of_mem hy]
    · simp [Set.indicator_of_notMem hy]
  simp_rw [hcoe, lintegral_indicator hAm, setLIntegral_const]
  have hc : (c : ℝ≥0∞) = (ν A)⁻¹ := ENNReal.coe_toNNReal (ENNReal.inv_ne_top.mpr hn)
  rw [hc]
  exact ENNReal.inv_mul_cancel hn hA_fin.ne

private lemma ae_mergeIn_of_ae {X : V → Type*} [∀ v, MeasurableSpace (X v)]
    (μ : ∀ v, Measure (X v)) [∀ v, SigmaFinite (μ v)] (E : Finset V)
    {P : (∀ v, X v) → Prop} (hP : ∀ᵐ x ∂Measure.pi μ, P x) :
    ∀ᵐ x ∂Measure.pi μ,
      ∀ᵐ y : ∀ w : {w : V // w ∈ E}, X w.val
        ∂Measure.pi (fun w : {w : V // w ∈ E} ↦ μ w.val), P (Ch18.mergeIn E x y) := by
  let Φ := MeasurableEquiv.piEquivPiSubtypeProd X (fun v ↦ v ∈ E)
  let μ_in := Measure.pi (fun w : {w : V // w ∈ E} ↦ μ w.val)
  let μ_out := Measure.pi (fun w : {w : V // w ∉ E} ↦ μ w.val)
  have hmp : MeasurePreserving Φ (Measure.pi μ) (μ_in.prod μ_out) := by
    convert measurePreserving_piEquivPiSubtypeProd μ (fun v ↦ v ∈ E)
  have h1 : ∀ᵐ q ∂(μ_in.prod μ_out), P (Φ.symm q) := hmp.symm.quasiMeasurePreserving.ae hP
  have h2 : ∀ᵐ r ∂(μ_out.prod μ_in), P (Φ.symm r.swap) :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae h1
  have h3 : ∀ᵐ z ∂μ_out, ∀ᵐ y ∂μ_in, P (Φ.symm (y, z)) := Measure.ae_ae_of_ae_prod h2
  have h4 : ∀ᵐ q ∂(μ_in.prod μ_out), ∀ᵐ y ∂μ_in, P (Φ.symm (y, q.snd)) :=
    Measure.quasiMeasurePreserving_snd.ae h3
  have h5 := hmp.quasiMeasurePreserving.ae h4
  refine h5.mono fun x hx ↦ hx.mono fun y hy ↦ ?_
  have hmerge : Φ.symm (y, (Φ x).snd) = Ch18.mergeIn E x y := by
    apply Φ.injective
    rw [Φ.apply_symm_apply]
    ext v
    · simp [Φ, Ch18.mergeIn]
    · simp [Φ, Ch18.mergeIn, v.property]
  rwa [hmerge] at hy

private lemma densityCondIndepAE_mono_right_of_disjoint {X : V → Type*}
    [∀ v, MeasurableSpace (X v)] (μ : ∀ v, Measure (X v)) [∀ v, SigmaFinite (μ v)]
    {f : (∀ v, X v) → ℝ≥0} (hf : Measurable f) {A B B' S : Finset V}
    (hBB' : B' ⊆ B) (hAB : Disjoint A B) (_hAS : Disjoint A S) (hBS : Disjoint B S)
    (h : Ch18.DensityCondIndepAE μ f A B S) : Ch18.DensityCondIndepAE μ f A B' S := by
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
      · exact ⟨Or.inl (Or.inl hvA), fun ⟨hvB, _⟩ ↦ disjoint_left.mp hAB hvA hvB⟩
      · exact ⟨Or.inl (Or.inr (hBB' hvB')), fun ⟨_, hnb⟩ ↦ hnb hvB'⟩
      · exact ⟨Or.inr hvS, fun ⟨hvB, _⟩ ↦ disjoint_right.mp hBS hvS hvB⟩
  have hsdiff_BS : (B ∪ S) \ E = B' ∪ S := by
    ext v
    simp only [E, mem_sdiff, mem_union]
    constructor
    · rintro ⟨hvB | hvS, hnv⟩
      · exact Or.inl (by by_contra hvB'; exact hnv ⟨hvB, hvB'⟩)
      · exact Or.inr hvS
    · rintro (hvB' | hvS)
      · exact ⟨Or.inl (hBB' hvB'), fun ⟨_, hnb⟩ ↦ hnb hvB'⟩
      · exact ⟨Or.inr hvS, fun ⟨hvB, _⟩ ↦ disjoint_right.mp hBS hvS hvB⟩
  refine (ae_mergeIn_of_ae μ E h).mono fun x hx ↦ ?_
  have hS_indep : ∀ y : ∀ v : {v : V // v ∈ E}, X v.val,
      Ch18.densityMargin μ f S (Ch18.mergeIn E x y) = Ch18.densityMargin μ f S x := fun y ↦ by
    refine Ch18.dependsOn_densityMargin μ f S fun v hvS ↦ ?_
    have hvE : v ∉ E := fun hvE ↦
      disjoint_right.mp hBS (Finset.mem_coe.mp hvS) (sdiff_subset hvE)
    simp [Ch18.mergeIn, hvE]
  have hAS_indep : ∀ y : ∀ v : {v : V // v ∈ E}, X v.val,
      Ch18.densityMargin μ f (A ∪ S) (Ch18.mergeIn E x y) =
        Ch18.densityMargin μ f (A ∪ S) x := fun y ↦ by
    refine Ch18.dependsOn_densityMargin μ f (A ∪ S) fun v hvAS ↦ ?_
    have hvE : v ∉ E := by
      intro hvE
      have hvB := sdiff_subset hvE
      rcases mem_union.mp (Finset.mem_coe.mp hvAS) with hvA | hvS
      · exact disjoint_left.mp hAB hvA hvB
      · exact disjoint_right.mp hBS hvS hvB
    simp [Ch18.mergeIn, hvE]
  have h_int := lintegral_congr_ae hx
  have h1 :
      (∫⁻ y : ∀ v : {v : V // v ∈ E}, X v.val,
          Ch18.densityMargin μ f S (Ch18.mergeIn E x y) *
            Ch18.densityMargin μ f (A ∪ B ∪ S) (Ch18.mergeIn E x y)
          ∂Measure.pi (fun v : {v : V // v ∈ E} ↦ μ v.val)) =
        Ch18.densityMargin μ f S x * Ch18.densityMargin μ f (A ∪ B' ∪ S) x := by
    simp_rw [hS_indep]
    have hm_abs : Measurable
        (fun y : ∀ v : {v : V // v ∈ E}, X v.val ↦
          Ch18.densityMargin μ f (A ∪ B ∪ S) (Ch18.mergeIn E x y)) :=
      (Ch18.measurable_densityMargin μ hf _).comp (measurable_mergeIn E x)
    rw [lintegral_const_mul _ hm_abs,
      Ch18.lintegral_densityMargin_eq_densityMargin_sdiff μ hf hET_ABS x, hsdiff_ABS]
  have h2 :
      (∫⁻ y : ∀ v : {v : V // v ∈ E}, X v.val,
          Ch18.densityMargin μ f (A ∪ S) (Ch18.mergeIn E x y) *
            Ch18.densityMargin μ f (B ∪ S) (Ch18.mergeIn E x y)
          ∂Measure.pi (fun v : {v : V // v ∈ E} ↦ μ v.val)) =
        Ch18.densityMargin μ f (A ∪ S) x * Ch18.densityMargin μ f (B' ∪ S) x := by
    simp_rw [hAS_indep]
    have hm_bs : Measurable
        (fun y : ∀ v : {v : V // v ∈ E}, X v.val ↦
          Ch18.densityMargin μ f (B ∪ S) (Ch18.mergeIn E x y)) :=
      (Ch18.measurable_densityMargin μ hf _).comp (measurable_mergeIn E x)
    rw [lintegral_const_mul _ hm_bs,
      Ch18.lintegral_densityMargin_eq_densityMargin_sdiff μ hf hET_BS x, hsdiff_BS]
  exact h1.symm.trans (h_int.trans h2)

private lemma densityMargin_congr_ae {X : V → Type*} [∀ v, MeasurableSpace (X v)]
    (μ : ∀ v, Measure (X v)) [∀ v, SigmaFinite (μ v)]
    {f' f : (∀ v, X v) → ℝ≥0} (h_ae : f' =ᵐ[Measure.pi μ] f) (T : Finset V) :
    ∀ᵐ x ∂Measure.pi μ, Ch18.densityMargin μ f' T x = Ch18.densityMargin μ f T x := by
  let Φ := MeasurableEquiv.piEquivPiSubtypeProd X (fun v ↦ v ∈ T)
  let μ_T := Measure.pi (fun w : {w : V // w ∈ T} ↦ μ w.val)
  let μ_nT := Measure.pi (fun w : {w : V // w ∉ T} ↦ μ w.val)
  have hmp : MeasurePreserving Φ (Measure.pi μ) (μ_T.prod μ_nT) := by
    convert measurePreserving_piEquivPiSubtypeProd μ (fun v ↦ v ∈ T)
  have h1 : ∀ᵐ q ∂(μ_T.prod μ_nT), f' (Φ.symm q) = f (Φ.symm q) :=
    hmp.symm.quasiMeasurePreserving.ae h_ae
  have h2 : ∀ᵐ y ∂μ_T, ∀ᵐ z ∂μ_nT, f' (Φ.symm (y, z)) = f (Φ.symm (y, z)) :=
    Measure.ae_ae_of_ae_prod h1
  have h3 : ∀ᵐ q ∂(μ_T.prod μ_nT), ∀ᵐ z ∂μ_nT,
      f' (Φ.symm (q.fst, z)) = f (Φ.symm (q.fst, z)) :=
    Measure.quasiMeasurePreserving_fst.ae h2
  have h4 := hmp.quasiMeasurePreserving.ae h3
  refine h4.mono fun x hx ↦ ?_
  dsimp only [Ch18.densityMargin]
  refine lintegral_congr_ae (hx.mono fun z hz ↦ ?_)
  have hmerge : Φ.symm ((Φ x).fst, z) = Ch18.mergeOut T x z := by
    apply Φ.injective
    rw [Φ.apply_symm_apply]
    ext v
    · simp [Φ, Ch18.mergeOut]
    · simp [Φ, Ch18.mergeOut, v.property]
  dsimp only
  rw [← hmerge, hz]

private lemma densityMargin_eq_zero_of_subset_ae {X : V → Type*} [∀ v, MeasurableSpace (X v)]
    (μ : ∀ v, Measure (X v)) [∀ v, SigmaFinite (μ v)]
    {f : (∀ v, X v) → ℝ≥0} (hf : Measurable f) {T₁ T₂ : Finset V} (hT : T₁ ⊆ T₂) :
    ∀ᵐ x ∂Measure.pi μ,
      Ch18.densityMargin μ f T₁ x = 0 → Ch18.densityMargin μ f T₂ x = 0 := by
  by_cases hne : Nonempty (∀ v, X v)
  · obtain ⟨x0⟩ := hne
    let E : Finset V := T₂ \ T₁
    let Φ := MeasurableEquiv.piEquivPiSubtypeProd X (fun v ↦ v ∈ E)
    let μ_in := Measure.pi (fun w : {w : V // w ∈ E} ↦ μ w.val)
    let μ_out := Measure.pi (fun w : {w : V // w ∉ E} ↦ μ w.val)
    have hmp : MeasurePreserving Φ (Measure.pi μ) (μ_in.prod μ_out) := by
      convert measurePreserving_piEquivPiSubtypeProd μ (fun v ↦ v ∈ E)
    let p : (∀ v : {v : V // v ∈ E}, X v.val) ×
        (∀ v : {v : V // v ∉ E}, X v.val) → Prop := fun q ↦
      Ch18.densityMargin μ f T₁ (Φ.symm q) = 0 → Ch18.densityMargin μ f T₂ (Φ.symm q) = 0
    have hp_meas : MeasurableSet {q | p q} := by
      have hm₁ : Measurable (fun q ↦ Ch18.densityMargin μ f T₁ (Φ.symm q)) :=
        (Ch18.measurable_densityMargin μ hf T₁).comp Φ.symm.measurable
      have hm₂ : Measurable (fun q ↦ Ch18.densityMargin μ f T₂ (Φ.symm q)) :=
        (Ch18.measurable_densityMargin μ hf T₂).comp Φ.symm.measurable
      have hset : {q | p q} =
          {q | Ch18.densityMargin μ f T₁ (Φ.symm q) ≠ 0} ∪
            {q | Ch18.densityMargin μ f T₂ (Φ.symm q) = 0} := by
        ext q
        by_cases hq : Ch18.densityMargin μ f T₁ (Φ.symm q) = 0 <;> simp [p, hq]
      rw [hset]
      exact (hm₁ (measurableSet_singleton 0).compl).union (hm₂ (measurableSet_singleton 0))
    have hp_swap_meas : MeasurableSet
        {r : (∀ v : {v : V // v ∉ E}, X v.val) ×
          (∀ v : {v : V // v ∈ E}, X v.val) | p r.swap} :=
      measurable_swap hp_meas
    have h_slice : ∀ z : ∀ v : {v : V // v ∉ E}, X v.val,
        ∀ᵐ y : ∀ v : {v : V // v ∈ E}, X v.val ∂μ_in, p (y, z) := by
      intro z
      let x₁ := Ch18.mergeOut E x0 z
      have hmerge : ∀ y, Φ.symm (y, z) = Ch18.mergeIn E x₁ y := fun y ↦ by
        apply Φ.injective
        rw [Φ.apply_symm_apply]
        ext v
        · simp [Φ, Ch18.mergeIn]
        · simp [Φ, Ch18.mergeIn, x₁, Ch18.mergeOut, v.property]
      have hm₁_indep : ∀ y,
          Ch18.densityMargin μ f T₁ (Ch18.mergeIn E x₁ y) =
            Ch18.densityMargin μ f T₁ x₁ := fun y ↦ by
        refine Ch18.dependsOn_densityMargin μ f T₁ fun v hvT ↦ ?_
        have hvE : v ∉ E := fun hvE ↦ (mem_sdiff.mp hvE).right (Finset.mem_coe.mp hvT)
        simp [Ch18.mergeIn, hvE]
      by_cases hm₁0 : Ch18.densityMargin μ f T₁ x₁ = 0
      · have hint : (∫⁻ y : ∀ v : {v : V // v ∈ E}, X v.val,
            Ch18.densityMargin μ f T₂ (Ch18.mergeIn E x₁ y) ∂μ_in) = 0 := by
          have hsdiff : T₂ \ E = T₁ := Finset.sdiff_sdiff_eq_self hT
          rw [Ch18.lintegral_densityMargin_eq_densityMargin_sdiff μ hf sdiff_subset x₁,
            hsdiff, hm₁0]
        have hm_in : Measurable (fun y : ∀ v : {v : V // v ∈ E}, X v.val ↦
            Ch18.densityMargin μ f T₂ (Ch18.mergeIn E x₁ y)) :=
          (Ch18.measurable_densityMargin μ hf T₂).comp (measurable_mergeIn E x₁)
        exact ((lintegral_eq_zero_iff hm_in).mp hint).mono fun y hy _ ↦ by
          rwa [hmerge y]
      · exact Filter.Eventually.of_forall fun y h0 ↦ by
          rw [hmerge y, hm₁_indep y] at h0
          exact False.elim (hm₁0 h0)
    have h_swapped : ∀ᵐ r ∂(μ_out.prod μ_in), p r.swap :=
      (Measure.ae_prod_iff_ae_ae hp_swap_meas).mpr (Filter.Eventually.of_forall h_slice)
    have h_prod : ∀ᵐ q ∂(μ_in.prod μ_out), p q :=
      Measure.measurePreserving_swap.quasiMeasurePreserving.ae h_swapped
    refine (hmp.quasiMeasurePreserving.ae h_prod).mono fun x hx ↦ ?_
    change p (Φ x) at hx
    dsimp only [p] at hx
    rwa [Φ.symm_apply_apply x] at hx
  · exact Filter.Eventually.of_forall fun x ↦ False.elim (hne ⟨x⟩)

/-- **Backward Direction of Theorem 17.6 (Unrestricted)**: any normalized
(`∫⁻ x, f x ∂Measure.pi μ = 1`) measurable density `f` satisfying `DensityIsLocalMarkovDAGAE μ G f`
agrees `Measure.pi μ`-a.e. with a density `f'` that factors measurably over `G` — without
requiring everywhere positivity `hpos` or uniformly finite marginals `hfin`. -/
theorem densityLocalMarkovAE_implies_exists_measurableFactorsOverDAG {X : V → Type*}
    [∀ v, MeasurableSpace (X v)] (μ : ∀ v, Measure (X v)) [∀ v, SigmaFinite (μ v)]
    {G : DAG V} {f : (∀ v, X v) → ℝ≥0} (hf : Measurable f)
    (hnorm : ∫⁻ x : ∀ v, X v, (f x : ℝ≥0∞) ∂Measure.pi μ = 1)
    (hlm : DensityIsLocalMarkovDAGAE μ G f) :
    ∃ f' : (∀ v, X v) → ℝ≥0, f' =ᵐ[Measure.pi μ] f ∧ MeasurableFactorsOverDAG μ G f' := by
  have hne : Nonempty (∀ v, X v) := by
    by_contra hempty
    have hEmpty : IsEmpty (∀ v, X v) := not_nonempty_iff.mp hempty
    have huniv_empty : (Set.univ : Set (∀ v, X v)) = ∅ := Set.univ_eq_empty_iff.mpr hEmpty
    rw [← setLIntegral_univ, huniv_empty, setLIntegral_empty] at hnorm
    exact zero_ne_one hnorm
  obtain ⟨x0⟩ := hne
  have hprob : IsProbabilityMeasure ((Measure.pi μ).withDensity fun x ↦ (f x : ℝ≥0∞)) :=
    ⟨by rw [withDensity_apply _ .univ, setLIntegral_univ]; exact hnorm⟩
  have hnz : ∀ v : V, NeZero (μ v) := neZero_of_lintegral_eq_one μ hnorm
  choose q hq_m hq_one using fun v : V ↦ exists_probDensity_of_sigmaFinite_neZero (μ v)
  let basePa : ∀ v : V, ((u : G.parents v) → X u) → ∀ w : V, X w :=
    fun v pa w ↦ if h : w ∈ G.parents v then pa ⟨w, h⟩ else x0 w
  let κ : ∀ v : V, ((u : G.parents v) → X u) → X v → ℝ≥0 := fun v pa y ↦
    let z := basePa v pa
    let mPa := Ch18.densityMargin μ f (G.parents v) z
    if 0 < mPa ∧ mPa < ⊤ then
      (Ch18.densityMargin μ f (insert v (G.parents v)) (Function.update z v y) / mPa).toNNReal
    else q v y
  have hκ_meas : ∀ v, Measurable (Function.uncurry (κ v)) := by
    intro v
    have hbase : Measurable (fun p : ((u : G.parents v) → X u) × X v ↦
        basePa v p.fst) := by
      refine Measurable.of_eval fun w ↦ ?_
      by_cases hw : w ∈ G.parents v
      · simp only [basePa, hw, ↓reduceDIte]
        exact (measurable_pi_apply (⟨w, hw⟩ : G.parents v)).comp measurable_fst
      · simp only [basePa, hw, ↓reduceDIte]
        exact measurable_const
    have hupd : Measurable (fun p : ((u : G.parents v) → X u) × X v ↦
        Function.update (basePa v p.fst) v p.snd) := by
      refine Measurable.of_eval fun w ↦ ?_
      by_cases hw : w = v
      · subst hw
        simpa [Function.update] using measurable_snd
      · simp only [Function.update, hw]
        exact (measurable_pi_apply w).comp hbase
    have hnum : Measurable (fun p : ((u : G.parents v) → X u) × X v ↦
        Ch18.densityMargin μ f (insert v (G.parents v))
          (Function.update (basePa v p.fst) v p.snd)) :=
      (Ch18.measurable_densityMargin μ hf (insert v (G.parents v))).comp hupd
    have hden : Measurable (fun p : ((u : G.parents v) → X u) × X v ↦
        Ch18.densityMargin μ f (G.parents v) (basePa v p.fst)) :=
      (Ch18.measurable_densityMargin μ hf (G.parents v)).comp hbase
    have hs_good : MeasurableSet {p : ((u : G.parents v) → X u) × X v |
        0 < Ch18.densityMargin μ f (G.parents v) (basePa v p.fst) ∧
          Ch18.densityMargin μ f (G.parents v) (basePa v p.fst) < ⊤} :=
      (hden measurableSet_Ioi).inter (hden measurableSet_Iio)
    have hq_snd : Measurable (fun p : ((u : G.parents v) → X u) × X v ↦ q v p.snd) :=
      (hq_m v).comp measurable_snd
    exact Measurable.ite hs_good (ENNReal.measurable_toNNReal.comp (hnum.div hden)) hq_snd
  have hκ_int : ∀ v pa, ∫⁻ y : X v, (κ v pa y : ℝ≥0∞) ∂μ v = 1 := by
    intro v pa
    set z := basePa v pa
    set mPa := Ch18.densityMargin μ f (G.parents v) z
    by_cases hgood : 0 < mPa ∧ mPa < ⊤
    · have hnum_m : Measurable (fun y : X v ↦
          Ch18.densityMargin μ f (insert v (G.parents v)) (Function.update z v y)) := by
        refine (Ch18.measurable_densityMargin μ hf _).comp (Measurable.of_eval fun w ↦ ?_)
        by_cases hw : w = v
        · subst hw; simp only [Function.update_self]; exact measurable_id
        · simp only [Function.update_of_ne hw]; exact measurable_const
      have hm_int : (∫⁻ y : X v,
          Ch18.densityMargin μ f (insert v (G.parents v)) (Function.update z v y) ∂μ v) = mPa := by
        have hv_not_pa : v ∉ G.parents v := fun hv ↦ G.irrefl v (G.mem_parents.mp hv)
        rw [lintegral_densityMargin_update μ hf (mem_insert_self v (G.parents v)) z,
          erase_insert hv_not_pa]
      have hnum_ntop : ∀ᵐ y ∂μ v,
          Ch18.densityMargin μ f (insert v (G.parents v)) (Function.update z v y) ≠ ⊤ :=
        (ae_lt_top hnum_m (hm_int ▸ hgood.right.ne)).mono fun _ hy ↦ hy.ne
      have h_ae_coe : ∀ᵐ y ∂μ v, (κ v pa y : ℝ≥0∞) =
          Ch18.densityMargin μ f (insert v (G.parents v)) (Function.update z v y) * mPa⁻¹ := by
        refine hnum_ntop.mono fun y hy ↦ ?_
        have hdiv_ntop := ENNReal.div_ne_top hy hgood.left.ne'
        simp only [κ, z, mPa, hgood, and_self, ↓reduceIte]
        rw [ENNReal.coe_toNNReal hdiv_ntop, div_eq_mul_inv]
      rw [lintegral_congr_ae h_ae_coe, lintegral_mul_const _ hnum_m, hm_int, ← div_eq_mul_inv]
      exact ENNReal.div_self hgood.left.ne' hgood.right.ne
    · have hcoe : ∀ y : X v, (κ v pa y : ℝ≥0∞) = (q v y : ℝ≥0∞) := fun y ↦ by
        simp [κ, z, mPa, hgood]
      simp_rw [hcoe]
      exact hq_one v
  have hmargin : ∀ k (A : Finset V), #A = k → G.IsAncestral A →
      ∀ᵐ x ∂Measure.pi μ, Ch18.densityMargin μ f A x =
        ∏ v ∈ A, (κ v (fun u ↦ x u.val) (x v) : ℝ≥0∞) := by
    intro k
    induction k with
    | zero =>
      intro A hcard _
      refine Filter.Eventually.of_forall fun x ↦ ?_
      rw [card_eq_zero.mp hcard, densityMargin_empty_eq_lintegral, hnorm, prod_empty]
    | succ k ih =>
      intro A hcard hA
      have hAne : A.Nonempty := by rw [← card_pos, hcard]; exact Nat.succ_pos k
      obtain ⟨rank, hrank⟩ := G.acyclic
      obtain ⟨v, hvA, hvmax⟩ := A.exists_max_image rank hAne
      let A' := A.erase v
      have hcard' : #A' = k := by rw [card_erase_of_mem hvA, hcard]; simp
      have hA' : G.IsAncestral A' := by
        intro w hw u hu
        have hwA : w ∈ A := erase_subset _ _ hw
        have huA : u ∈ A := hA w hwA hu
        have huv : u ≠ v := by
          intro heq
          subst heq
          exact Nat.not_lt_of_ge (hvmax w hwA) (hrank u w (G.mem_parents.mp hu))
        exact mem_erase.mpr ⟨huv, huA⟩
      have hpa_sub : G.parents v ⊆ A' := by
        intro u hu
        have huA : u ∈ A := hA v hvA hu
        have hgu : G.edge u v := G.mem_parents.mp hu
        have huv : u ≠ v := fun heq ↦ G.irrefl v (heq ▸ hgu)
        exact mem_erase.mpr ⟨huv, huA⟩
      have hv_not_A' : v ∉ A' := notMem_erase v A
      have hv_not_pa : v ∉ G.parents v := fun hv ↦ G.irrefl v (G.mem_parents.mp hv)
      have hA'_sub_nd : A' ⊆ G.nonDescendants v := by
        intro w hw
        rw [DAG.mem_nonDescendants]
        intro hreach
        rcases Relation.reflTransGen_iff_eq_or_transGen.mp hreach with rfl | htrans
        · exact (mem_erase.mp hw).left rfl
        · exact Nat.not_lt_of_ge (hvmax w (erase_subset _ _ hw))
            (G.rank_lt_of_transGen hrank htrans)
      have hdisj_v_nd : Disjoint ({v} : Finset V) (G.nonDescendants v \ G.parents v) := by
        rw [Finset.disjoint_singleton_left]
        exact fun h ↦ G.self_notMem_nonDescendants v (mem_sdiff.mp h).left
      have hdisj_v_pa : Disjoint ({v} : Finset V) (G.parents v) :=
        Finset.disjoint_singleton_left.mpr hv_not_pa
      have hsub_sdiff : A' \ G.parents v ⊆ G.nonDescendants v \ G.parents v :=
        sdiff_subset_sdiff hA'_sub_nd le_rfl
      have hci_sdiff := densityCondIndepAE_mono_right_of_disjoint μ hf hsub_sdiff hdisj_v_nd
        hdisj_v_pa disjoint_sdiff_self_left (hlm v)
      have hunion1 : {v} ∪ (A' \ G.parents v) ∪ G.parents v = A := by
        ext w
        simp only [mem_union, mem_singleton, mem_sdiff, A', mem_erase]
        by_cases hw : w = v
        · subst hw; simp [hvA]
        · have : w ∈ G.parents v → w ∈ A := fun h ↦ hA v hvA h
          tauto
      have hunion2 : {v} ∪ G.parents v = insert v (G.parents v) := by ext w; simp
      have hunion3 : (A' \ G.parents v) ∪ G.parents v = A' := sdiff_union_of_subset hpa_sub
      have hmpa_ntop := Ch18.densityMargin_ne_top_ae_of_isProbabilityMeasure μ hf (G.parents v)
      have hmvpa_ntop :=
        Ch18.densityMargin_ne_top_ae_of_isProbabilityMeasure μ hf (insert v (G.parents v))
      have hzero_A := densityMargin_eq_zero_of_subset_ae μ hf (hpa_sub.trans (erase_subset v A))
      have hzero_A' := densityMargin_eq_zero_of_subset_ae μ hf hpa_sub
      filter_upwards [ih A' hcard' hA', hci_sdiff, hmpa_ntop, hmvpa_ntop, hzero_A, hzero_A'] with
          x hx_ih hx_ci hx_pa_ntop hx_vpa_ntop hx_zA hx_zA'
      rw [hunion1, hunion2, hunion3] at hx_ci
      have hprod : (∏ w ∈ A, (κ w (fun u ↦ x u.val) (x w) : ℝ≥0∞)) =
          (κ v (fun u ↦ x u.val) (x v) : ℝ≥0∞) *
            ∏ w ∈ A', (κ w (fun u ↦ x u.val) (x w) : ℝ≥0∞) := by
        rw [← insert_erase hvA, prod_insert hv_not_A']
      rw [hprod, ← hx_ih]
      by_cases hm0 : Ch18.densityMargin μ f (G.parents v) x = 0
      · rw [hx_zA hm0, hx_zA' hm0, mul_zero]
      · have hz_eq_pa : Ch18.densityMargin μ f (G.parents v) (basePa v (fun u ↦ x u.val)) =
            Ch18.densityMargin μ f (G.parents v) x := by
          refine Ch18.dependsOn_densityMargin μ f (G.parents v) fun w hw ↦ ?_
          exact dite_eq_left (Finset.mem_coe.mp hw)
        have hz_eq_ins : Ch18.densityMargin μ f (insert v (G.parents v))
              (Function.update (basePa v (fun u ↦ x u.val)) v (x v)) =
            Ch18.densityMargin μ f (insert v (G.parents v)) x := by
          refine Ch18.dependsOn_densityMargin μ f (insert v (G.parents v)) fun w hw ↦ ?_
          rcases mem_insert.mp (Finset.mem_coe.mp hw) with rfl | hwpa
          · simp
          · have hgw : G.edge w v := G.mem_parents.mp hwpa
            have hwv : w ≠ v := fun heq ↦ G.irrefl v (heq ▸ hgw)
            rw [Function.update_of_ne hwv]
            exact dite_eq_left hwpa
        have hgood : 0 < Ch18.densityMargin μ f (G.parents v) x ∧
            Ch18.densityMargin μ f (G.parents v) x < ⊤ :=
          ⟨pos_iff_ne_zero.mpr hm0, lt_top_iff_ne_top.mpr hx_pa_ntop⟩
        have hdiv_ntop : Ch18.densityMargin μ f (insert v (G.parents v)) x /
            Ch18.densityMargin μ f (G.parents v) x ≠ ⊤ := ENNReal.div_ne_top hx_vpa_ntop hm0
        have hκv : (κ v (fun u ↦ x u.val) (x v) : ℝ≥0∞) =
            Ch18.densityMargin μ f (insert v (G.parents v)) x /
              Ch18.densityMargin μ f (G.parents v) x := by
          dsimp only [κ]
          rw [hz_eq_pa, hz_eq_ins]
          simp only [hgood, and_self, ↓reduceIte]
          exact ENNReal.coe_toNNReal hdiv_ntop
        rw [hκv, div_eq_mul_inv, mul_comm _ (Ch18.densityMargin μ f A' x), ← mul_assoc,
          mul_comm (Ch18.densityMargin μ f A' x)
            (Ch18.densityMargin μ f (insert v (G.parents v)) x),
          ← hx_ci, mul_comm (Ch18.densityMargin μ f (G.parents v) x), mul_assoc,
          ENNReal.mul_inv_cancel hm0 hx_pa_ntop, mul_one]
  let f' : (∀ v, X v) → ℝ≥0 := fun x ↦ ∏ v : V, κ v (fun u ↦ x u.val) (x v)
  refine ⟨f', ?_, ⟨κ, hκ_meas, hκ_int, fun _ ↦ rfl⟩⟩
  refine (hmargin #univ univ rfl G.isAncestral_univ).mono fun x hx ↦ ?_
  rw [Ch18.densityMargin_univ, ← ENNReal.ofNNReal_finsetProd, ENNReal.coe_inj] at hx
  exact hx.symm

/-- **Theorem 17.6 (General Product-Measure Local Markov ↔ A.e. DAG Factorization, Unrestricted)**:
for any normalized measurable density `f` wrt `σ`-finite product measure `Measure.pi μ`, `f` agrees
`Measure.pi μ`-a.e. with a density `f'` factoring measurably over `G` if and only if `f` satisfies
`DensityIsLocalMarkovDAGAE μ G f` — without requiring `hpos`, `hfin`, or `NeZero`. -/
theorem exists_measurableFactorsOverDAG_iff_densityLocalMarkovAE {X : V → Type*}
    [∀ v, MeasurableSpace (X v)] (μ : ∀ v, Measure (X v)) [∀ v, SigmaFinite (μ v)]
    {G : DAG V} {f : (∀ v, X v) → ℝ≥0} (hf : Measurable f)
    (hnorm : ∫⁻ x : ∀ v, X v, (f x : ℝ≥0∞) ∂Measure.pi μ = 1) :
    (∃ f' : (∀ v, X v) → ℝ≥0, f' =ᵐ[Measure.pi μ] f ∧ MeasurableFactorsOverDAG μ G f') ↔
      DensityIsLocalMarkovDAGAE μ G f := by
  constructor
  · rintro ⟨f', hf'_ae, hfac'⟩ v
    have hlm' :=
      (densityIsLocalMarkovDAG_iff_sdiff.mp
        (measurableFactorsOverDAG_implies_densityLocalMarkov hfac')) v
    have hS := densityMargin_congr_ae μ hf'_ae (G.parents v)
    have hABS := densityMargin_congr_ae μ hf'_ae
      ({v} ∪ (G.nonDescendants v \ G.parents v) ∪ G.parents v)
    have hAS := densityMargin_congr_ae μ hf'_ae ({v} ∪ G.parents v)
    have hBS := densityMargin_congr_ae μ hf'_ae ((G.nonDescendants v \ G.parents v) ∪ G.parents v)
    filter_upwards [hS, hABS, hAS, hBS] with x hxS hxABS hxAS hxBS
    rw [← hxS, ← hxABS, ← hxAS, ← hxBS]
    exact hlm' x
  · exact densityLocalMarkovAE_implies_exists_measurableFactorsOverDAG μ hf hnorm

/-- **Theorem 17.6 (Probabilistic Local Markov ↔ A.e. DAG Factorization, Unrestricted)**:
on standard Borel coordinate spaces with `σ`-finite product measure `Measure.pi μ` and any
measurable probability density `f`, `f` agrees `Measure.pi μ`-a.e. with a density `f'` factoring
measurably over `G` if and only if the induced distribution satisfies `ProbCondIndep` local Markov
conditions at every vertex `v`. -/
theorem exists_measurableFactorsOverDAG_iff_probLocalMarkov {X : V → Type*}
    [∀ v, MeasurableSpace (X v)] [∀ v, StandardBorelSpace (X v)]
    (μ : ∀ v, Measure (X v)) [∀ v, SigmaFinite (μ v)]
    {G : DAG V} {f : (∀ v, X v) → ℝ≥0} (hf : Measurable f)
    [IsProbabilityMeasure ((Measure.pi μ).withDensity fun x ↦ (f x : ℝ≥0∞))] :
    (∃ f' : (∀ v, X v) → ℝ≥0, f' =ᵐ[Measure.pi μ] f ∧ MeasurableFactorsOverDAG μ G f') ↔
      ∀ v : V, ProbCondIndep ((Measure.pi μ).withDensity fun x ↦ (f x : ℝ≥0∞))
        {v} (G.nonDescendants v \ G.parents v) (G.parents v) := by
  have hnorm : ∫⁻ x : ∀ v, X v, (f x : ℝ≥0∞) ∂Measure.pi μ = 1 := by
    rw [← setLIntegral_univ, ← withDensity_apply _ .univ, measure_univ]
  rw [exists_measurableFactorsOverDAG_iff_densityLocalMarkovAE μ hf hnorm]
  refine forall_congr' fun v ↦ ?_
  have hv_pa : v ∉ G.parents v := fun h ↦ G.irrefl v (G.mem_parents.mp h)
  have hv_nd : v ∉ G.nonDescendants v \ G.parents v := fun h ↦
    G.self_notMem_nonDescendants v (mem_sdiff.mp h).left
  exact (probCondIndep_iff_densityCondIndepAE_general μ hf
    (Finset.disjoint_singleton_left.mpr hv_nd) (Finset.disjoint_singleton_left.mpr hv_pa)
    disjoint_sdiff_self_left).symm

end GeneralLocalMarkov

section GeneralDSeparation

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem densityCondIndep_of_margin_ancestral_mul {X : V → Type*}
    [∀ v, MeasurableSpace (X v)] (μ : ∀ v, Measure (X v)) [∀ v, SigmaFinite (μ v)]
    {f : (∀ v, X v) → ℝ≥0} (hf : Measurable f) {CA CB S : Finset V}
    (hAS : Disjoint CA S) (hBS : Disjoint CB S) (hAB : Disjoint CA CB)
    {gA gB : (∀ v, X v) → ℝ≥0∞} (hgA_meas : Measurable gA) (hgB_meas : Measurable gB)
    (hgA : DependsOn gA (CA ∪ S : Set V)) (hgB : DependsOn gB (CB ∪ S : Set V))
    (hm : ∀ y, Ch18.densityMargin μ f (CA ∪ CB ∪ S) y = gA y * gB y) :
    Ch18.DensityCondIndep μ f CA CB S := by
  intro x
  let IA : ℝ≥0∞ :=
    ∫⁻ yA : (∀ v : CA, X v.val), gA (Ch18.mergeIn CA x yA) ∂Measure.pi fun v : CA ↦ μ v.val
  let IB : ℝ≥0∞ :=
    ∫⁻ yB : (∀ v : CB, X v.val), gB (Ch18.mergeIn CB x yB) ∂Measure.pi fun v : CB ↦ μ v.val
  have hCA_CB_S_diff_CB : (CA ∪ CB ∪ S) \ CB = CA ∪ S := by
    ext v
    simp only [mem_sdiff, mem_union]
    have h1 : v ∈ CA → v ∉ CB := fun h ↦ Finset.disjoint_left.1 hAB h
    have h2 : v ∈ S → v ∉ CB := fun h ↦ Finset.disjoint_left.1 hBS.symm h
    tauto
  have hCA_CB_S_diff_CA : (CA ∪ CB ∪ S) \ CA = CB ∪ S := by
    ext v
    simp only [mem_sdiff, mem_union]
    have h1 : v ∈ CB → v ∉ CA := fun h ↦ Finset.disjoint_left.1 hAB.symm h
    have h2 : v ∈ S → v ∉ CA := fun h ↦ Finset.disjoint_left.1 hAS.symm h
    tauto
  have hCA_S_diff_CA : (CA ∪ S) \ CA = S := by
    ext v
    simp only [mem_sdiff, mem_union]
    have h1 : v ∈ S → v ∉ CA := fun h ↦ Finset.disjoint_left.1 hAS.symm h
    tauto
  have hmCA_S_eq : ∀ z : ∀ v, X v, Ch18.densityMargin μ f (CA ∪ S) z =
      gA z * ∫⁻ yB : (∀ v : CB, X v.val), gB (Ch18.mergeIn CB z yB)
        ∂Measure.pi fun v : CB ↦ μ v.val := by
    intro z
    have hsub : CB ⊆ CA ∪ CB ∪ S := subset_union_right.trans subset_union_left
    have hI := Ch18.lintegral_densityMargin_eq_densityMargin_sdiff μ hf hsub z
    rw [hCA_CB_S_diff_CB] at hI
    rw [← hI]
    simp_rw [hm]
    have hconst : ∀ yB : (∀ v : CB, X v.val), gA (Ch18.mergeIn CB z yB) = gA z := by
      intro yB
      refine hgA fun v hv ↦ ?_
      simp only [Set.mem_union, Finset.mem_coe] at hv
      have hv_not_CB : v ∉ CB := by
        rcases hv with hvCA | hvS
        · exact Finset.disjoint_left.1 hAB hvCA
        · exact Finset.disjoint_left.1 hBS.symm hvS
      simp [Ch18.mergeIn, hv_not_CB]
    simp_rw [hconst]
    exact lintegral_const_mul _ (hgB_meas.comp (measurable_mergeIn CB z))
  have hmCA_S : Ch18.densityMargin μ f (CA ∪ S) x = gA x * IB := hmCA_S_eq x
  have hmCB_S : Ch18.densityMargin μ f (CB ∪ S) x = IA * gB x := by
    have hsub : CA ⊆ CA ∪ CB ∪ S := subset_union_left.trans subset_union_left
    have hI := Ch18.lintegral_densityMargin_eq_densityMargin_sdiff μ hf hsub x
    rw [hCA_CB_S_diff_CA] at hI
    rw [← hI]
    simp_rw [hm]
    have hconst : ∀ yA : (∀ v : CA, X v.val), gB (Ch18.mergeIn CA x yA) = gB x := by
      intro yA
      refine hgB fun v hv ↦ ?_
      simp only [Set.mem_union, Finset.mem_coe] at hv
      have hv_not_CA : v ∉ CA := by
        rcases hv with hvCB | hvS
        · exact Finset.disjoint_left.1 hAB.symm hvCB
        · exact Finset.disjoint_left.1 hAS.symm hvS
      simp [Ch18.mergeIn, hv_not_CA]
    simp_rw [hconst]
    exact lintegral_mul_const _ (hgA_meas.comp (measurable_mergeIn CA x))
  have hmS : Ch18.densityMargin μ f S x = IA * IB := by
    have hI := Ch18.lintegral_densityMargin_eq_densityMargin_sdiff μ hf
      (subset_union_left : CA ⊆ CA ∪ S) x
    rw [hCA_S_diff_CA] at hI
    rw [← hI]
    simp_rw [hmCA_S_eq]
    have hconstIB : ∀ yA : (∀ v : CA, X v.val),
        (∫⁻ yB : (∀ v : CB, X v.val), gB (Ch18.mergeIn CB (Ch18.mergeIn CA x yA) yB)
          ∂Measure.pi fun v : CB ↦ μ v.val) = IB := by
      intro yA
      refine lintegral_congr fun yB ↦ hgB fun v hv ↦ ?_
      simp only [Set.mem_union, Finset.mem_coe] at hv
      rcases hv with hvCB | hvS
      · simp [Ch18.mergeIn, hvCB]
      · have hv_not_CB : v ∉ CB := Finset.disjoint_left.1 hBS.symm hvS
        have hv_not_CA : v ∉ CA := Finset.disjoint_left.1 hAS.symm hvS
        simp [Ch18.mergeIn, hv_not_CB, hv_not_CA]
    simp_rw [hconstIB]
    exact lintegral_mul_const _ (hgA_meas.comp (measurable_mergeIn CA x))
  rw [hmS, hm x, hmCA_S, hmCB_S]
  ac_rfl

/-- Soundness of d-separation via the **moralized ancestral graph** for general product-measure
densities: if `f` factors measurably over `G` and `A` and `B` are d-separated by `S` in `G`,
then `Ch18.DensityCondIndep μ f A B S` (Theorem 17.10). -/
theorem density_d_separation_sound {X : V → Type*} [∀ v, MeasurableSpace (X v)]
    (μ : ∀ v, Measure (X v)) [∀ v, SigmaFinite (μ v)] {G : DAG V} {f : (∀ v, X v) → ℝ≥0}
    (hfac : MeasurableFactorsOverDAG μ G f) {A B S : Finset V} (hdsep : G.IsDSeparated A B S) :
    Ch18.DensityCondIndep μ f A B S := by
  classical
  have hm : G.IsMoralSeparated A B S := G.isDSeparated_iff_isMoralSeparated.1 hdsep
  have hf_meas : Measurable f := hfac.measurable
  obtain ⟨κ, hκ_meas, hκ_int, hf_prod⟩ := hfac
  let An := G.ancestralClosure (A ∪ B ∪ S)
  let step : V → V → Prop := fun u v ↦ u ∉ S ∧ v ∉ S ∧ G.moralAdj An u v
  let CA : Finset V := (An \ S).filter fun v ↦ ∃ a ∈ A \ S, Relation.ReflTransGen step a v
  let CB : Finset V := (An \ S) \ CA
  have hS_sub : S ⊆ An := subset_union_right.trans (G.subset_ancestralClosure _)
  have hCA_sub : CA ⊆ An \ S := Finset.filter_subset _ _
  have hCB_sub : CB ⊆ An \ S := sdiff_subset
  have hCA_S : Disjoint CA S := disjoint_sdiff_self_left.mono_left hCA_sub
  have hCB_S : Disjoint CB S := disjoint_sdiff_self_left.mono_left hCB_sub
  have hCA_CB : Disjoint CA CB := disjoint_sdiff_self_right
  have hpart : CA ∪ CB ∪ S = An := by
    ext v
    simp only [mem_union, CB, mem_sdiff]
    by_cases hvS : v ∈ S
    · simp [hvS, hS_sub hvS]
    · by_cases hvAn : v ∈ An
      · by_cases hvCA : v ∈ CA <;> simp [hvS, hvAn, hvCA]
      · have : v ∉ CA := fun h ↦ hvAn (mem_sdiff.1 (hCA_sub h)).1
        simp [hvS, hvAn, this]
  have hA_sub_CA : A \ S ⊆ CA := by
    intro a ha
    rw [mem_sdiff] at ha
    have haAn : a ∈ An := G.subset_ancestralClosure _ (mem_union_left _ (mem_union_left _ ha.1))
    exact Finset.mem_filter.2 ⟨mem_sdiff.2 ⟨haAn, ha.2⟩, a, mem_sdiff.2 ha,
      Relation.ReflTransGen.refl⟩
  have hB_sub_CB : B \ S ⊆ CB := by
    intro b hb
    rw [mem_sdiff] at hb
    have hbAn : b ∈ An := G.subset_ancestralClosure _ (mem_union_left _ (mem_union_right _ hb.1))
    refine mem_sdiff.2 ⟨mem_sdiff.2 ⟨hbAn, hb.2⟩, fun hbCA ↦ ?_⟩
    obtain ⟨_, a, haAS, hreach⟩ := Finset.mem_filter.1 hbCA
    have haAS' := mem_sdiff.1 haAS
    have haAn : a ∈ An := G.subset_ancestralClosure _ (mem_union_left _ (mem_union_left _ haAS'.1))
    have hbS : b ∉ S := hb.2
    have hpath : ∀ {a0 : V}, a0 ∈ An → a0 ∉ S → Relation.ReflTransGen step a0 b →
        ∃ l : List V, ∃ hl : l ≠ [], l.head hl = a0 ∧ l.getLast hl = b ∧
          l.IsChain (G.moralAdj An) ∧ (∀ v ∈ l, v ∈ An ∧ v ∉ S) := by
      intro a0 ha0An ha0S hreach0
      induction hreach0 using Relation.ReflTransGen.head_induction_on with
      | refl =>
        exact ⟨[b], by simp, rfl, rfl, List.isChain_singleton _,
          fun v hv ↦ by simp only [List.mem_singleton] at hv; rw [hv]; exact ⟨hbAn, hbS⟩⟩
      | @head x y hxy hyb ih =>
        rcases hxy with ⟨hxS, hyS, hmor⟩
        have hxAn : x ∈ An := hmor.1
        have hyAn : y ∈ An := hmor.2.1
        obtain ⟨l, hl, hhead, hlast, hchain, hmem⟩ := ih hyAn hyS
        rcases l with _ | ⟨z, zs⟩
        · exact absurd rfl hl
        simp only [List.head_cons] at hhead
        have hzy : z = y := hhead
        subst hzy
        refine ⟨x :: z :: zs, by simp, rfl, by simpa using hlast,
          List.isChain_cons_cons.2 ⟨hmor, hchain⟩, fun v hv ↦ ?_⟩
        rcases List.mem_cons.1 hv with rfl | hv'
        · exact ⟨hxAn, hxS⟩
        · exact hmem v hv'
    obtain ⟨l, hl, hhead, hlast, hchain, hmem⟩ := hpath haAn haAS'.2 hreach
    rw [← hhead] at haAS'
    rw [← hlast] at hb
    exact hm l hl haAS'.1 hb.1 hchain hmem
  have hno_moral : ∀ u ∈ CA, ∀ w ∈ CB, ¬ G.moralAdj An u w := by
    intro u huCA w hwCB hmor
    obtain ⟨huDiff, a, haAS, hreach⟩ := Finset.mem_filter.1 huCA
    have huS : u ∉ S := (mem_sdiff.1 huDiff).2
    have hwDiff := mem_sdiff.1 (hCB_sub hwCB)
    have hwCA : w ∈ CA := Finset.mem_filter.2 ⟨mem_sdiff.2 hwDiff, a, haAS,
      Relation.ReflTransGen.tail hreach ⟨huS, hwDiff.2, hmor⟩⟩
    exact (mem_sdiff.1 hwCB).2 hwCA
  let AnA : Finset V := An.filter fun v ↦ (insert v (G.parents v) ∩ CA).Nonempty
  let AnB : Finset V := An \ AnA
  let gA : (∀ v, X v) → ℝ≥0∞ := fun y ↦ ∏ v ∈ AnA, (κ v (fun u ↦ y u.val) (y v) : ℝ≥0∞)
  let gB : (∀ v, X v) → ℝ≥0∞ := fun y ↦ ∏ v ∈ AnB, (κ v (fun u ↦ y u.val) (y v) : ℝ≥0∞)
  have hAn_anc : G.IsAncestral An := G.isAncestral_ancestralClosure _
  have hfam_sub : ∀ v ∈ An, insert v (G.parents v) ⊆ An := by
    intro v hv w hw
    rcases mem_insert.1 hw with rfl | hwpa
    · exact hv
    · exact hAn_anc v hv hwpa
  have hfam_A : ∀ v ∈ AnA, insert v (G.parents v) ⊆ CA ∪ S := by
    intro v hv w hw
    have hvAn : v ∈ An := (Finset.mem_filter.1 hv).1
    obtain ⟨u, hu⟩ := (Finset.mem_filter.1 hv).2
    rcases mem_inter.1 hu with ⟨hufam, huCA⟩
    have hwAn : w ∈ An := hfam_sub v hvAn hw
    rw [← hpart] at hwAn
    rcases mem_union.1 hwAn with hwCAB | hwS
    · rcases mem_union.1 hwCAB with hwCA | hwCB
      · exact mem_union_left _ hwCA
      · exfalso
        have huAn : u ∈ An := (mem_sdiff.1 (hCA_sub huCA)).1
        have hwAn' : w ∈ An := (mem_sdiff.1 (hCB_sub hwCB)).1
        have huw : u ≠ w := fun heq ↦ Finset.disjoint_left.1 hCA_CB huCA (heq ▸ hwCB)
        have hmor : G.moralAdj An u w := by
          refine ⟨huAn, hwAn', huw, ?_⟩
          rcases mem_insert.1 hufam with rfl | hupa <;> rcases mem_insert.1 hw with rfl | hwpa
          · exact absurd rfl huw
          · exact Or.inr (Or.inl (G.mem_parents.1 hwpa))
          · exact Or.inl (G.mem_parents.1 hupa)
          · exact Or.inr (Or.inr ⟨v, hvAn, G.mem_parents.1 hupa, G.mem_parents.1 hwpa⟩)
        exact hno_moral u huCA w hwCB hmor
    · exact mem_union_right _ hwS
  have hfam_B : ∀ v ∈ AnB, insert v (G.parents v) ⊆ CB ∪ S := by
    intro v hv w hw
    have hvAn : v ∈ An := (mem_sdiff.1 hv).1
    have hvNot : ¬ (insert v (G.parents v) ∩ CA).Nonempty := fun hne ↦
      (mem_sdiff.1 hv).2 (Finset.mem_filter.2 ⟨hvAn, hne⟩)
    have hwAn : w ∈ An := hfam_sub v hvAn hw
    rw [← hpart] at hwAn
    rcases mem_union.1 hwAn with hwCAB | hwS
    · rcases mem_union.1 hwCAB with hwCA | hwCB
      · exact False.elim (hvNot ⟨w, mem_inter.2 ⟨hw, hwCA⟩⟩)
      · exact mem_union_left _ hwCB
    · exact mem_union_right _ hwS
  have hgA : DependsOn gA (CA ∪ S : Set V) := by
    intro y1 y2 hagree
    refine prod_congr rfl fun v hv ↦ ?_
    have hvSub := hfam_A v hv
    have hv_eq : y1 v = y2 v := by
      have hv_mem := hvSub (mem_insert_self v (G.parents v))
      exact hagree v (by simpa using hv_mem)
    have hpa_eq : (fun u : G.parents v ↦ y1 u.val) = fun u : G.parents v ↦ y2 u.val := by
      ext u
      have hu_mem := hvSub (mem_insert_of_mem u.property)
      exact hagree u.val (by simpa using hu_mem)
    rw [hv_eq, hpa_eq]
  have hgB : DependsOn gB (CB ∪ S : Set V) := by
    intro y1 y2 hagree
    refine prod_congr rfl fun v hv ↦ ?_
    have hvSub := hfam_B v hv
    have hv_eq : y1 v = y2 v := by
      have hv_mem := hvSub (mem_insert_self v (G.parents v))
      exact hagree v (by simpa using hv_mem)
    have hpa_eq : (fun u : G.parents v ↦ y1 u.val) = fun u : G.parents v ↦ y2 u.val := by
      ext u
      have hu_mem := hvSub (mem_insert_of_mem u.property)
      exact hagree u.val (by simpa using hu_mem)
    rw [hv_eq, hpa_eq]
  have hgA_meas : Measurable gA := by
    refine Finset.measurable_prod AnA fun v _ ↦ measurable_coe_nnreal_ennreal.comp ?_
    exact (hκ_meas v).comp ((Measurable.of_eval fun u ↦ measurable_pi_apply u.val).prodMk
      (measurable_pi_apply v))
  have hgB_meas : Measurable gB := by
    refine Finset.measurable_prod AnB fun v _ ↦ measurable_coe_nnreal_ennreal.comp ?_
    exact (hκ_meas v).comp ((Measurable.of_eval fun u ↦ measurable_pi_apply u.val).prodMk
      (measurable_pi_apply v))
  have hm_eq : ∀ y, Ch18.densityMargin μ f (CA ∪ CB ∪ S) y = gA y * gB y := by
    intro y
    rw [hpart,
      densityMargin_of_measurableFactorsOverDAG_ancestral μ hκ_meas hκ_int hf_prod hAn_anc y]
    have hpartAn : AnA ∪ AnB = An := union_sdiff_of_subset (Finset.filter_subset _ _)
    have hdisjAn : Disjoint AnA AnB := disjoint_sdiff_self_right
    rw [← hpartAn, Finset.prod_union hdisjAn]
  have hci_CA_CB : Ch18.DensityCondIndep μ f CA CB S :=
    densityCondIndep_of_margin_ancestral_mul μ hf_meas hCA_S hCB_S hCA_CB hgA_meas hgB_meas
      hgA hgB hm_eq
  have hci_A_CB : Ch18.DensityCondIndep μ f (A \ S) CB S :=
    hci_CA_CB.mono_left_of_disjoint μ hf_meas hA_sub_CA hCA_CB hCA_S hCB_S
  have hci_sdiff : Ch18.DensityCondIndep μ f (A \ S) (B \ S) S :=
    hci_A_CB.mono_right_of_disjoint μ hf_meas hB_sub_CB (hCA_CB.mono_left hA_sub_CA)
      disjoint_sdiff_self_left hCB_S
  exact (densityCondIndep_sdiff_iff μ f A B S).2 hci_sdiff

/-- **Measure-Theoretic Soundness of d-Separation** (Theorem 17.10):
on standard Borel coordinate spaces, any strictly positive density with finite marginals that
factors measurably over `G` satisfies `ProbCondIndep` (`ProbabilityTheory.CondIndepFun`)
whenever `A` and `B` are d-separated by `S` in `G`. -/
theorem probCondIndep_of_isDSeparated {X : V → Type*} [∀ v, MeasurableSpace (X v)]
    [∀ v, StandardBorelSpace (X v)] (μ : ∀ v, Measure (X v))
    [∀ v, SigmaFinite (μ v)] [∀ v, NeZero (μ v)]
    {G : DAG V} {f : (∀ v, X v) → ℝ≥0}
    (hpos : ∀ x, 0 < f x) (hfin : ∀ T x, Ch18.densityMargin μ f T x ≠ ⊤)
    (hfac : MeasurableFactorsOverDAG μ G f) {A B S : Finset V}
    (hAB : Disjoint A B) (hAS : Disjoint A S) (hBS : Disjoint B S)
    (hdsep : G.IsDSeparated A B S) :
    @ProbCondIndep V _ X _ _ _ ((Measure.pi μ).withDensity fun x ↦ (f x : ℝ≥0∞))
      (isFiniteMeasure_of_measurableFactorsOverDAG μ G hfac) A B S := by
  have : IsProbabilityMeasure ((Measure.pi μ).withDensity fun x ↦ (f x : ℝ≥0∞)) :=
    isProbabilityMeasure_of_measurableFactorsOverDAG μ G hfac
  exact densityCondIndep_imp_probCondIndep μ hfac.measurable hpos hfin hAB hAS hBS
    (density_d_separation_sound μ hfac hdsep)

/-- A product-measure density `f` factoring measurably over `G` is **faithful** to `G`
(Wasserman, Section 17.3 / Theorem 17.10) if `f` exhibits no conditional independences under
`Ch18.DensityCondIndep` beyond those entailed by d-separation in `G`. -/
def DensityIsFaithful {X : V → Type*} [∀ v, MeasurableSpace (X v)]
    (μ : ∀ v, Measure (X v)) (G : DAG V) (f : (∀ v, X v) → ℝ≥0) : Prop :=
  MeasurableFactorsOverDAG μ G f ∧
    ∀ A B S : Finset V, Ch18.DensityCondIndep μ f A B S → G.IsDSeparated A B S

/-- Disjoint-block faithfulness for general product-measure densities: `f` factors measurably over
`G` and every conditional independence among pairwise disjoint blocks `A, B, S` corresponds to
d-separation in `G`. -/
def DensityIsFaithfulDisjoint {X : V → Type*} [∀ v, MeasurableSpace (X v)]
    (μ : ∀ v, Measure (X v)) (G : DAG V) (f : (∀ v, X v) → ℝ≥0) : Prop :=
  MeasurableFactorsOverDAG μ G f ∧
    ∀ A B S : Finset V, Disjoint A B → Disjoint A S → Disjoint B S →
      Ch18.DensityCondIndep μ f A B S → G.IsDSeparated A B S

/-- Under a faithful product-measure density `f`, d-separation characterizes density conditional
independence (Theorem 17.10). -/
theorem density_d_separation_iff_of_faithful {X : V → Type*} [∀ v, MeasurableSpace (X v)]
    (μ : ∀ v, Measure (X v)) [∀ v, SigmaFinite (μ v)] {G : DAG V} {f : (∀ v, X v) → ℝ≥0}
    (hf : DensityIsFaithful μ G f) (A B S : Finset V) :
    G.IsDSeparated A B S ↔ Ch18.DensityCondIndep μ f A B S :=
  ⟨fun hsep ↦ density_d_separation_sound μ hf.1 hsep, fun hci ↦ hf.2 A B S hci⟩

/-- Under a disjoint-faithful product-measure density `f`, d-separation of disjoint blocks `A, B, S`
characterizes density conditional independence (Theorem 17.10). -/
theorem density_d_separation_iff_of_faithfulDisjoint {X : V → Type*} [∀ v, MeasurableSpace (X v)]
    (μ : ∀ v, Measure (X v)) [∀ v, SigmaFinite (μ v)] {G : DAG V} {f : (∀ v, X v) → ℝ≥0}
    (hf : DensityIsFaithfulDisjoint μ G f) {A B S : Finset V}
    (hAB : Disjoint A B) (hAS : Disjoint A S) (hBS : Disjoint B S) :
    G.IsDSeparated A B S ↔ Ch18.DensityCondIndep μ f A B S :=
  ⟨fun hsep ↦ density_d_separation_sound μ hf.1 hsep, fun hci ↦ hf.2 A B S hAB hAS hBS hci⟩

/-- **Full Soundness & Completeness of d-Separation over General Product Measures**
(Theorem 17.10): `A` and `B` are d-separated by `S` in `G` if and only if
`Ch18.DensityCondIndep μ f A B S` holds across all measurable coordinate spaces, `σ`-finite
factor measures `μ`, and densities `f` factoring measurably over `G`. -/
theorem density_d_separation_iff_forall_measurableFactorsOverDAG {G : DAG V} {A B S : Finset V} :
    G.IsDSeparated A B S ↔
      ∀ (X : V → Type) [∀ v, MeasurableSpace (X v)]
        (μ : ∀ v, Measure (X v)) [∀ v, SigmaFinite (μ v)]
        (f : (∀ v, X v) → ℝ≥0),
        MeasurableFactorsOverDAG μ G f → Ch18.DensityCondIndep μ f A B S := by
  constructor
  · intro hsep X _ μ _ f hfac
    exact density_d_separation_sound μ hfac hsep
  · intro h
    by_contra hnot
    obtain ⟨Y, _, p, hfac, hnotci⟩ := d_separation_complete hnot
    let : MeasurableSpace Y := ⊤
    have : DiscreteMeasurableSpace Y := ⟨fun _ ↦ trivial⟩
    let : DecidableEq Y := Classical.decEq Y
    have hfac_meas : MeasurableFactorsOverDAG (fun _ : V ↦ (Measure.count : Measure Y)) G p :=
      (measurableFactorsOverDAG_count_iff G p).2 hfac
    have hci := h (fun _ ↦ Y) (fun _ ↦ Measure.count) p hfac_meas
    rw [densityCondIndep_count_iff] at hci
    exact hnotci ((condIndep_congr_dec _ _).1 hci)

/-- **Measure-Theoretic Soundness of d-Separation (Unrestricted)** (Wasserman, Theorem 17.10):
on standard Borel coordinate spaces, any measurable density factoring measurably over `G` satisfies
`ProbCondIndep` (`ProbabilityTheory.CondIndepFun`) whenever `A` and `B` are d-separated by `S` in
`G`, without requiring everywhere positivity `hpos` or `hfin`. -/
theorem probCondIndep_of_isDSeparated_general {X : V → Type*} [∀ v, MeasurableSpace (X v)]
    [∀ v, StandardBorelSpace (X v)] (μ : ∀ v, Measure (X v)) [∀ v, SigmaFinite (μ v)]
    {G : DAG V} {f : (∀ v, X v) → ℝ≥0} (hfac : MeasurableFactorsOverDAG μ G f)
    {A B S : Finset V} (hAB : Disjoint A B) (hAS : Disjoint A S) (hBS : Disjoint B S)
    (hdsep : G.IsDSeparated A B S) :
    @ProbCondIndep V _ X _ _ _ ((Measure.pi μ).withDensity fun x ↦ (f x : ℝ≥0∞))
      (isFiniteMeasure_of_measurableFactorsOverDAG μ G hfac) A B S := by
  have : IsProbabilityMeasure ((Measure.pi μ).withDensity fun x ↦ (f x : ℝ≥0∞)) :=
    isProbabilityMeasure_of_measurableFactorsOverDAG μ G hfac
  exact (probCondIndep_iff_densityCondIndepAE_general μ hfac.measurable hAB hAS hBS).mpr
    (Filter.Eventually.of_forall (density_d_separation_sound μ hfac hdsep))

/-- Measure-theoretic disjoint-block faithfulness for general product-measure densities (Theorem
17.10): `f` factors measurably over `G` and every conditional independence under
`ProbabilityTheory.CondIndepFun` (`ProbCondIndep`) among pairwise disjoint blocks `A, B, S`
corresponds to d-separation in `G`. -/
def ProbIsFaithfulDisjoint {X : V → Type*} [∀ v, MeasurableSpace (X v)]
    [∀ v, StandardBorelSpace (X v)] (μ : ∀ v, Measure (X v)) [∀ v, SigmaFinite (μ v)]
    (G : DAG V) (f : (∀ v, X v) → ℝ≥0) : Prop :=
  ∃ hfac : MeasurableFactorsOverDAG μ G f,
    ∀ A B S : Finset V, Disjoint A B → Disjoint A S → Disjoint B S →
      @ProbCondIndep V _ X _ _ _ ((Measure.pi μ).withDensity fun x ↦ (f x : ℝ≥0∞))
        (isFiniteMeasure_of_measurableFactorsOverDAG μ G hfac) A B S → G.IsDSeparated A B S

/-- Under a measure-theoretically disjoint-faithful product-measure density `f` (Theorem 17.10),
d-separation of disjoint blocks `A, B, S` characterizes `ProbCondIndep` without `hpos`/`hfin`. -/
theorem probCondIndep_d_separation_iff_of_faithfulDisjoint {X : V → Type*}
    [∀ v, MeasurableSpace (X v)] [∀ v, StandardBorelSpace (X v)]
    (μ : ∀ v, Measure (X v)) [∀ v, SigmaFinite (μ v)]
    {G : DAG V} {f : (∀ v, X v) → ℝ≥0} (hfac : MeasurableFactorsOverDAG μ G f)
    (hf : ProbIsFaithfulDisjoint μ G f) {A B S : Finset V}
    (hAB : Disjoint A B) (hAS : Disjoint A S) (hBS : Disjoint B S) :
    G.IsDSeparated A B S ↔
      @ProbCondIndep V _ X _ _ _ ((Measure.pi μ).withDensity fun x ↦ (f x : ℝ≥0∞))
        (isFiniteMeasure_of_measurableFactorsOverDAG μ G hfac) A B S := by
  obtain ⟨_, hfaith⟩ := hf
  exact ⟨fun hsep ↦ probCondIndep_of_isDSeparated_general μ hfac hAB hAS hBS hsep,
    fun hci ↦ hfaith A B S hAB hAS hBS hci⟩

/-- **Full Measure-Theoretic Soundness & Completeness of d-Separation** (Theorem 17.10):
for pairwise disjoint `A, B, S`, `A` and `B` are d-separated by `S` in `G` if and only if
`ProbabilityTheory.CondIndepFun` (`ProbCondIndep`) holds across all standard Borel coordinate
spaces, `σ`-finite factor measures `μ`, and densities `f` factoring measurably over `G`. -/
theorem probCondIndep_d_separation_iff_forall_measurableFactorsOverDAG {G : DAG V}
    {A B S : Finset V} (hAB : Disjoint A B) (hAS : Disjoint A S) (hBS : Disjoint B S) :
    G.IsDSeparated A B S ↔
      ∀ (X : V → Type) [∀ v, MeasurableSpace (X v)] [∀ v, StandardBorelSpace (X v)]
        (μ : ∀ v, Measure (X v)) [∀ v, SigmaFinite (μ v)]
        (f : (∀ v, X v) → ℝ≥0) (hfac : MeasurableFactorsOverDAG μ G f),
        @ProbCondIndep V _ X _ _ _ ((Measure.pi μ).withDensity fun x ↦ (f x : ℝ≥0∞))
          (isFiniteMeasure_of_measurableFactorsOverDAG μ G hfac) A B S := by
  constructor
  · intro hsep X _ _ μ _ f hfac
    exact probCondIndep_of_isDSeparated_general μ hfac hAB hAS hBS hsep
  · intro h
    by_contra hnot
    obtain ⟨Y, _, p, hfac, hnotci⟩ := d_separation_complete hnot
    let : MeasurableSpace Y := ⊤
    have : DiscreteMeasurableSpace Y := ⟨fun _ ↦ trivial⟩
    let : DecidableEq Y := Classical.decEq Y
    have hfac_meas : MeasurableFactorsOverDAG (fun _ : V ↦ (Measure.count : Measure Y)) G p :=
      (measurableFactorsOverDAG_count_iff G p).mpr hfac
    have : IsProbabilityMeasure
        ((Measure.pi fun _ : V ↦ (Measure.count : Measure Y)).withDensity fun x ↦ (p x : ℝ≥0∞)) :=
      isProbabilityMeasure_of_measurableFactorsOverDAG (fun _ ↦ Measure.count) G hfac_meas
    have hci := h (fun _ ↦ Y) (fun _ ↦ Measure.count) p hfac_meas
    rw [probCondIndep_count_iff_condIndep_general p hAB hAS hBS] at hci
    exact hnotci ((condIndep_congr_dec _ _).mp hci)

omit [Fintype V] in
private lemma lintegral_pi_erase {X : V → Type*} [∀ v, MeasurableSpace (X v)]
    (μ : ∀ v, Measure (X v)) [∀ v, SigmaFinite (μ v)]
    {U : Finset V} {s : V} (hs : s ∈ U) (F : (∀ v : U, X v.val) → ℝ≥0∞)
    (hF : Measurable F) :
    ∫⁻ z : (∀ v : U, X v.val), F z ∂Measure.pi (fun v : U ↦ μ v.val) =
      ∫⁻ z' : (∀ v : U.erase s, X v.val), ∫⁻ xs : X s,
        F (fun v ↦ if hv : v.val = s then Eq.mpr (congrArg X hv) xs else
          z' ⟨v.val, mem_erase.2 ⟨hv, v.property⟩⟩)
        ∂μ s ∂Measure.pi (fun v : U.erase s ↦ μ v.val) := by
  let p : U → Prop := fun v ↦ v.val = s
  have hp1 := measurePreserving_piEquivPiSubtypeProd (fun v : U ↦ μ v.val) p
  let e1 : Unit ≃ {v : U // p v} :=
    { toFun := fun _ ↦ ⟨⟨s, hs⟩, rfl⟩
      invFun := fun _ ↦ ()
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨v, _⟩, hvs⟩ ↦ by obtain rfl : v = s := hvs; rfl }
  have hmp1_a : MeasurePreserving (MeasurableEquiv.funUnique Unit (X s)).symm
      (μ s) (Measure.pi fun _ : Unit ↦ μ s) :=
    (measurePreserving_funUnique (μ s) Unit).symm
  have hmp1_b : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun v : {v : U // p v} ↦ X v.val.val) e1)
      (Measure.pi fun _ : Unit ↦ μ s) (Measure.pi fun v : {v : U // p v} ↦ μ v.val.val) :=
    measurePreserving_piCongrLeft (fun v : {v : U // p v} ↦ μ v.val.val) e1
  let Φ₁ : X s ≃ᵐ (∀ v : {v : U // p v}, X v.val.val) :=
    (MeasurableEquiv.funUnique Unit (X s)).symm.trans
      (MeasurableEquiv.piCongrLeft (fun v : {v : U // p v} ↦ X v.val.val) e1)
  have hmp₁ : MeasurePreserving Φ₁ (μ s) (Measure.pi fun v : {v : U // p v} ↦ μ v.val.val) :=
    hmp1_b.comp hmp1_a
  let e2 : U.erase s ≃ {v : U // ¬ p v} :=
    { toFun := fun v ↦ ⟨⟨v.val, (mem_erase.1 v.property).2⟩, (mem_erase.1 v.property).1⟩
      invFun := fun v ↦ ⟨v.val.val, mem_erase.2 ⟨v.property, v.val.property⟩⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  let Φ₂ : (∀ v : U.erase s, X v.val) ≃ᵐ (∀ v : {v : U // ¬ p v}, X v.val.val) :=
    MeasurableEquiv.piCongrLeft (fun v : {v : U // ¬ p v} ↦ X v.val.val) e2
  have hmp₂ : MeasurePreserving Φ₂
      (Measure.pi fun v : U.erase s ↦ μ v.val)
      (Measure.pi fun v : {v : U // ¬ p v} ↦ μ v.val.val) :=
    measurePreserving_piCongrLeft (fun v : {v : U // ¬ p v} ↦ μ v.val.val) e2
  let g : X s × (∀ v : U.erase s, X v.val) ≃ᵐ (∀ v : U, X v.val) :=
    (Φ₁.prodCongr Φ₂).trans
      (MeasurableEquiv.piEquivPiSubtypeProd (fun v : U ↦ X v.val) p).symm
  have hmp_g : MeasurePreserving g
      ((μ s).prod (Measure.pi fun v : U.erase s ↦ μ v.val))
      (Measure.pi fun v : U ↦ μ v.val) :=
    hp1.symm.comp (hmp₁.prod hmp₂)
  rw [← hmp_g.lintegral_comp_emb g.measurableEmbedding,
    lintegral_prod_symm' (fun p ↦ F (g p)) (hF.comp g.measurable)]
  refine lintegral_congr fun z' ↦ lintegral_congr fun xs ↦ ?_
  have hg_eq : g (xs, z') = fun v : U ↦
      if hv : v.val = s then Eq.mpr (congrArg X hv) xs else
        z' ⟨v.val, mem_erase.2 ⟨hv, v.property⟩⟩ := by
    ext v
    by_cases hv : v.val = s
    · have hvs : v = ⟨s, hs⟩ := Subtype.ext hv
      subst hvs
      simp only [↓reduceDIte]
      change ((MeasurableEquiv.piEquivPiSubtypeProd (fun v : U ↦ X v.val) p).symm
        (Φ₁ xs, Φ₂ z')) ⟨s, hs⟩ = xs
      have h1 : (MeasurableEquiv.piEquivPiSubtypeProd (fun v : U ↦ X v.val) p).symm
          (Φ₁ xs, Φ₂ z') ⟨s, hs⟩ = Φ₁ xs ⟨⟨s, hs⟩, rfl⟩ := by
        simp [MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, p]
      rw [h1]
      change Φ₁ xs (e1 ()) = xs
      simp only [Φ₁, MeasurableEquiv.trans_apply]
      exact Equiv.piCongrLeft_apply_apply (fun w : {w : U // p w} ↦ X w.val.val) e1 _ ()
    · have h1 : g (xs, z') v = Φ₂ z' ⟨v, hv⟩ := by
        change ((MeasurableEquiv.piEquivPiSubtypeProd (fun v : U ↦ X v.val) p).symm
          (Φ₁ xs, Φ₂ z')) v = Φ₂ z' ⟨v, hv⟩
        simp [MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, p, hv]
      have h2 : (if hv' : v.val = s then Eq.mpr (congrArg X hv') xs else
            z' ⟨v.val, mem_erase.2 ⟨hv', v.property⟩⟩) =
          z' ⟨v.val, mem_erase.2 ⟨hv, v.property⟩⟩ := by
        simp [hv]
      rw [h1, h2]
      change Φ₂ z' (e2 ⟨v.val, mem_erase.2 ⟨hv, v.property⟩⟩) =
        z' ⟨v.val, mem_erase.2 ⟨hv, v.property⟩⟩
      exact Equiv.piCongrLeft_apply_apply (fun w : {w : U // ¬ p w} ↦ X w.val.val) e2 z' _
  rw [hg_eq]

/-- Any density factoring over a DAG `G` with coordinate kernels `κ v pa y ≤ C v` satisfies the
explicit upper bound `Ch18.densityMargin μ f T x ≤ ∏ v ∈ T, (C v : ℝ≥0∞)` on every marginal. -/
theorem densityMargin_le_prod_of_bounded_kernels {X : V → Type*} [∀ v, MeasurableSpace (X v)]
    (μ : ∀ v, Measure (X v)) [∀ v, SigmaFinite (μ v)] {G : DAG V} {f : (∀ v, X v) → ℝ≥0}
    {κ : ∀ v : V, ((u : G.parents v) → X u) → X v → ℝ≥0}
    (hκ_meas : ∀ v, Measurable (Function.uncurry (κ v)))
    (hκ_int : ∀ v pa, ∫⁻ y : X v, (κ v pa y : ℝ≥0∞) ∂μ v = 1)
    (hf : ∀ x, f x = ∏ v : V, κ v (fun u ↦ x u.val) (x v))
    {C : V → ℝ≥0} (hC : ∀ v pa y, κ v pa y ≤ C v) (T : Finset V) (x : ∀ v, X v) :
    Ch18.densityMargin μ f T x ≤ ∏ v ∈ T, (C v : ℝ≥0∞) := by
  obtain ⟨rank, hrank⟩ := G.acyclic
  have hU_int : ∀ k (U : Finset V), #U = k → ∀ y : ∀ v, X v,
      ∫⁻ z : (∀ v : U, X v.val),
        ∏ v ∈ U, (κ v (fun u ↦ Ch18.mergeIn U y z u.val) (Ch18.mergeIn U y z v) : ℝ≥0∞)
        ∂Measure.pi (fun v : U ↦ μ v.val) = 1 := by
    intro k
    induction k with
    | zero =>
      intro U hcard y
      have hU : U = ∅ := card_eq_zero.1 hcard
      subst hU
      have : IsEmpty (∅ : Finset V) := ⟨fun v ↦ notMem_empty v.val v.property⟩
      rw [Measure.pi_of_empty (fun v : (∅ : Finset V) ↦ μ v.val)]
      simp
    | succ k ih =>
      intro U hcard y
      have hUne : U.Nonempty := by rw [← card_pos, hcard]; exact Nat.succ_pos k
      obtain ⟨s, hs, hsmax⟩ := U.exists_max_image rank hUne
      have hF_meas : Measurable (fun z : (∀ v : U, X v.val) ↦
          ∏ v ∈ U, (κ v (fun u ↦ Ch18.mergeIn U y z u.val) (Ch18.mergeIn U y z v) : ℝ≥0∞)) := by
        refine Finset.measurable_prod U fun v _ ↦ measurable_coe_nnreal_ennreal.comp ?_
        have hpa : Measurable (fun z : (∀ w : U, X w.val) ↦
            ((fun u : G.parents v ↦ Ch18.mergeIn U y z u.val), Ch18.mergeIn U y z v)) :=
          (Measurable.of_eval fun u ↦ (measurable_pi_apply u.val).comp
            (measurable_mergeIn U y)).prodMk
            ((measurable_pi_apply v).comp (measurable_mergeIn U y))
        exact (hκ_meas v).comp hpa
      rw [lintegral_pi_erase μ hs _ hF_meas]
      have hrew : ∀ z' : (∀ v : U.erase s, X v.val), ∀ xs : X s,
          (∏ v ∈ U, (κ v (fun u ↦ Ch18.mergeIn U y (fun w ↦
              if hw : w.val = s then Eq.mpr (congrArg X hw) xs else
                z' ⟨w.val, mem_erase.2 ⟨hw, w.property⟩⟩) u.val)
            (Ch18.mergeIn U y (fun w ↦
              if hw : w.val = s then Eq.mpr (congrArg X hw) xs else
                z' ⟨w.val, mem_erase.2 ⟨hw, w.property⟩⟩) v) : ℝ≥0∞)) =
          (κ s (fun u ↦ Ch18.mergeIn (U.erase s) y z' u.val) xs : ℝ≥0∞) *
            ∏ v ∈ U.erase s, (κ v (fun u ↦ Ch18.mergeIn (U.erase s) y z' u.val)
              (Ch18.mergeIn (U.erase s) y z' v) : ℝ≥0∞) := by
        intro z' xs
        let z : ∀ w : U, X w.val := fun w ↦
          if hw : w.val = s then Eq.mpr (congrArg X hw) xs else
            z' ⟨w.val, mem_erase.2 ⟨hw, w.property⟩⟩
        have hupd : Ch18.mergeIn U y z = Function.update (Ch18.mergeIn (U.erase s) y z') s xs := by
          ext w
          by_cases hws : w = s
          · subst hws
            simp [Ch18.mergeIn, z, hs]
          · by_cases hwU : w ∈ U
            · have hwE : w ∈ U.erase s := mem_erase.2 ⟨hws, hwU⟩
              simp [Ch18.mergeIn, z, hwU, hwE, hws]
            · have hwE : w ∉ U.erase s := fun h ↦ hwU (erase_subset _ _ h)
              simp [Ch18.mergeIn, hwU, hwE, hws]
        rw [hupd, ← Finset.mul_prod_erase U _ hs]
        have hs_pa : (fun u : G.parents s ↦
            Function.update (Ch18.mergeIn (U.erase s) y z') s xs u.val) =
            fun u : G.parents s ↦ Ch18.mergeIn (U.erase s) y z' u.val := by
          ext u
          have hus : u.val ≠ s := by
            intro heq
            have hgu : G.edge u.val s := G.mem_parents.1 u.property
            rw [heq] at hgu
            exact G.irrefl s hgu
          simp [Function.update, hus]
        have hs_eq : (κ s (fun u ↦ Function.update (Ch18.mergeIn (U.erase s) y z') s xs u.val)
            (Function.update (Ch18.mergeIn (U.erase s) y z') s xs s) : ℝ≥0∞) =
            (κ s (fun u ↦ Ch18.mergeIn (U.erase s) y z' u.val) xs : ℝ≥0∞) := by
          simp [hs_pa]
        have hrest :
            (∏ v ∈ U.erase s, (κ v (fun u ↦
                Function.update (Ch18.mergeIn (U.erase s) y z') s xs u.val)
              (Function.update (Ch18.mergeIn (U.erase s) y z') s xs v) : ℝ≥0∞)) =
            ∏ v ∈ U.erase s, (κ v (fun u ↦ Ch18.mergeIn (U.erase s) y z' u.val)
              (Ch18.mergeIn (U.erase s) y z' v) : ℝ≥0∞) := by
          refine prod_congr rfl fun v hv ↦ ?_
          have hvs : v ≠ s := (mem_erase.1 hv).1
          have hvU : v ∈ U := (mem_erase.1 hv).2
          have hpa : (fun u : G.parents v ↦
              Function.update (Ch18.mergeIn (U.erase s) y z') s xs u.val) =
              fun u : G.parents v ↦ Ch18.mergeIn (U.erase s) y z' u.val := by
            ext u
            have hus : u.val ≠ s := by
              intro heq
              have hgu : G.edge u.val v := G.mem_parents.1 u.property
              rw [heq] at hgu
              exact Nat.not_lt_of_ge (hsmax v hvU) (hrank s v hgu)
            simp [Function.update, hus]
          rw [hpa, Function.update_of_ne hvs]
        rw [hs_eq, hrest]
      have hinner : ∀ z' : (∀ v : U.erase s, X v.val),
          (∫⁻ xs : X s, ∏ v ∈ U, (κ v (fun u ↦ Ch18.mergeIn U y (fun w ↦
              if hw : w.val = s then Eq.mpr (congrArg X hw) xs else
                z' ⟨w.val, mem_erase.2 ⟨hw, w.property⟩⟩) u.val)
            (Ch18.mergeIn U y (fun w ↦
              if hw : w.val = s then Eq.mpr (congrArg X hw) xs else
                z' ⟨w.val, mem_erase.2 ⟨hw, w.property⟩⟩) v) : ℝ≥0∞) ∂μ s) =
          ∏ v ∈ U.erase s, (κ v (fun u ↦ Ch18.mergeIn (U.erase s) y z' u.val)
            (Ch18.mergeIn (U.erase s) y z' v) : ℝ≥0∞) := by
        intro z'
        simp_rw [hrew z']
        have hκs_meas : Measurable (fun xs : X s ↦
            (κ s (fun u ↦ Ch18.mergeIn (U.erase s) y z' u.val) xs : ℝ≥0∞)) :=
          measurable_coe_nnreal_ennreal.comp
            ((hκ_meas s).comp (measurable_const.prodMk measurable_id))
        rw [lintegral_mul_const _ hκs_meas, hκ_int s _, one_mul]
      simp_rw [hinner]
      have hcard' : #(U.erase s) = k := by rw [card_erase_of_mem hs, hcard]; simp
      exact ih (U.erase s) hcard' y
  let U : Finset V := univ \ T
  let e : U ≃ {v : V // v ∉ T} :=
    { toFun := fun v ↦ ⟨v.val, (mem_sdiff.1 v.property).2⟩
      invFun := fun v ↦ ⟨v.val, mem_sdiff.2 ⟨mem_univ v.val, v.property⟩⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  let Φ : (∀ v : U, X v.val) ≃ᵐ (∀ v : {v : V // v ∉ T}, X v.val) :=
    MeasurableEquiv.piCongrLeft (fun v : {v : V // v ∉ T} ↦ X v.val) e
  have hmp : MeasurePreserving Φ (Measure.pi fun v : U ↦ μ v.val)
      (Measure.pi fun v : {v : V // v ∉ T} ↦ μ v.val) :=
    measurePreserving_piCongrLeft (fun v : {v : V // v ∉ T} ↦ μ v.val) e
  rw [Ch18.densityMargin, ← hmp.lintegral_comp_emb Φ.measurableEmbedding]
  have hmerge : ∀ z : (∀ v : U, X v.val), Ch18.mergeOut T x (Φ z) = Ch18.mergeIn U x z := by
    intro z
    ext v
    by_cases hv : v ∈ T
    · have hvU : v ∉ U := fun h ↦ (mem_sdiff.1 h).2 hv
      simp [Ch18.mergeOut, Ch18.mergeIn, hv, hvU]
    · have hvU : v ∈ U := mem_sdiff.2 ⟨mem_univ v, hv⟩
      change Ch18.mergeOut T x (Φ z) v = if h : v ∈ U then z ⟨v, h⟩ else x v
      simp only [Ch18.mergeOut, hv, ↓reduceDIte, hvU]
      change Φ z (e ⟨v, hvU⟩) = z ⟨v, hvU⟩
      exact Equiv.piCongrLeft_apply_apply (fun w : {w : V // w ∉ T} ↦ X w.val) e z ⟨v, hvU⟩
  simp_rw [hmerge]
  have hbound : ∀ z : (∀ v : U, X v.val),
      (f (Ch18.mergeIn U x z) : ℝ≥0∞) ≤ (∏ v ∈ T, (C v : ℝ≥0∞)) *
        ∏ v ∈ U, (κ v (fun u ↦ Ch18.mergeIn U x z u.val) (Ch18.mergeIn U x z v) : ℝ≥0∞) := by
    intro z
    rw [hf, ENNReal.ofNNReal_finsetProd]
    have huniv : univ = T ∪ U := (union_sdiff_of_subset (subset_univ T)).symm
    rw [huniv, Finset.prod_union disjoint_sdiff_self_right]
    exact mul_le_mul' (Finset.prod_le_prod fun v _ ↦ ENNReal.coe_le_coe.2 (hC v _ _)) le_rfl
  have hU_meas : Measurable (fun z : (∀ v : U, X v.val) ↦
      ∏ v ∈ U, (κ v (fun u ↦ Ch18.mergeIn U x z u.val) (Ch18.mergeIn U x z v) : ℝ≥0∞)) := by
    refine Finset.measurable_prod U fun v _ ↦ measurable_coe_nnreal_ennreal.comp ?_
    exact (hκ_meas v).comp ((Measurable.of_eval fun u ↦ (measurable_pi_apply u.val).comp
      (measurable_mergeIn U x)).prodMk ((measurable_pi_apply v).comp (measurable_mergeIn U x)))
  calc ∫⁻ z : (∀ v : U, X v.val), (f (Ch18.mergeIn U x z) : ℝ≥0∞) ∂Measure.pi (fun v : U ↦ μ v.val)
      ≤ ∫⁻ z : (∀ v : U, X v.val), (∏ v ∈ T, (C v : ℝ≥0∞)) *
          ∏ v ∈ U, (κ v (fun u ↦ Ch18.mergeIn U x z u.val) (Ch18.mergeIn U x z v) : ℝ≥0∞)
          ∂Measure.pi (fun v : U ↦ μ v.val) := lintegral_mono hbound
    _ = (∏ v ∈ T, (C v : ℝ≥0∞)) * ∫⁻ z : (∀ v : U, X v.val),
          ∏ v ∈ U, (κ v (fun u ↦ Ch18.mergeIn U x z u.val) (Ch18.mergeIn U x z v) : ℝ≥0∞)
          ∂Measure.pi (fun v : U ↦ μ v.val) := lintegral_const_mul _ hU_meas
    _ = ∏ v ∈ T, (C v : ℝ≥0∞) := by rw [hU_int #U U rfl x, mul_one]

/-- Every density factoring over a DAG `G` with uniformly bounded coordinate kernels
`κ v pa y ≤ C v` has finite marginals `Ch18.densityMargin μ f T x ≠ ⊤` everywhere. -/
theorem densityMargin_ne_top_of_bounded_kernels {X : V → Type*} [∀ v, MeasurableSpace (X v)]
    (μ : ∀ v, Measure (X v)) [∀ v, SigmaFinite (μ v)] {G : DAG V} {f : (∀ v, X v) → ℝ≥0}
    {κ : ∀ v : V, ((u : G.parents v) → X u) → X v → ℝ≥0}
    (hκ_meas : ∀ v, Measurable (Function.uncurry (κ v)))
    (hκ_int : ∀ v pa, ∫⁻ y : X v, (κ v pa y : ℝ≥0∞) ∂μ v = 1)
    (hf : ∀ x, f x = ∏ v : V, κ v (fun u ↦ x u.val) (x v))
    {C : V → ℝ≥0} (hC : ∀ v pa y, κ v pa y ≤ C v) (T : Finset V) (x : ∀ v, X v) :
    Ch18.densityMargin μ f T x ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.prod_ne_top fun _ _ ↦ ENNReal.coe_ne_top)
    (densityMargin_le_prod_of_bounded_kernels μ hκ_meas hκ_int hf hC T x)

/-- Conditional Gaussian kernel `p(x_v | x_{pa(v)}) = 𝒩(α v + ∑ u ∈ pa(v), β v u * x u, σ² v)`
at vertex `v` of a DAG `G` (continuous `ℝ^p` structural equation DAG model). -/
noncomputable def gaussianDAGKernel (G : DAG V) (α : V → ℝ)
    (β : ∀ v : V, G.parents v → ℝ) (σsq : V → ℝ≥0)
    (v : V) (pa : G.parents v → ℝ) (y : ℝ) : ℝ≥0 :=
  Real.toNNReal (ProbabilityTheory.gaussianPDFReal
    (α v + ∑ u : G.parents v, β v u * pa u) (σsq v) y)

/-- Joint Lebesgue density on `ℝ^V` (e.g. `ℝ^p` when `V = Fin p`) of a continuous linear Gaussian
DAG structural equation model with intercepts `α`, edge weights `β`, and positive innovation
variances `σsq`. -/
noncomputable def gaussianDAGDensity (G : DAG V) (α : V → ℝ)
    (β : ∀ v : V, G.parents v → ℝ) (σsq : V → ℝ≥0) (x : V → ℝ) : ℝ≥0 :=
  ∏ v : V, gaussianDAGKernel G α β σsq v (fun u ↦ x u.val) (x v)

private lemma gaussianDAGKernel_measurable (G : DAG V) (α : V → ℝ)
    (β : ∀ v : V, G.parents v → ℝ) (σsq : V → ℝ≥0) (v : V) :
    Measurable (Function.uncurry (gaussianDAGKernel G α β σsq v)) := by
  have hmean : Measurable (fun q : (G.parents v → ℝ) × ℝ ↦
      α v + ∑ u : G.parents v, β v u * q.fst u) :=
    measurable_const.add (Finset.measurable_sum Finset.univ fun u _ ↦
      measurable_const.mul ((measurable_pi_apply u).comp measurable_fst))
  have hpdf : Measurable (fun q : (G.parents v → ℝ) × ℝ ↦
      ProbabilityTheory.gaussianPDFReal
        (α v + ∑ u : G.parents v, β v u * q.fst u) (σsq v) q.snd) :=
    ProbabilityTheory.measurable_uncurry_gaussianPDFReal.comp
      (hmean.prodMk (measurable_const.prodMk measurable_snd))
  exact measurable_real_toNNReal.comp hpdf

private lemma gaussianDAGKernel_lintegral (G : DAG V) (α : V → ℝ)
    (β : ∀ v : V, G.parents v → ℝ) {σsq : V → ℝ≥0} (hσ : ∀ v, σsq v ≠ 0)
    (v : V) (pa : G.parents v → ℝ) :
    ∫⁻ y : ℝ, (gaussianDAGKernel G α β σsq v pa y : ℝ≥0∞) ∂volume = 1 := by
  change ∫⁻ y : ℝ, ENNReal.ofReal (ProbabilityTheory.gaussianPDFReal
    (α v + ∑ u : G.parents v, β v u * pa u) (σsq v) y) ∂volume = 1
  exact ProbabilityTheory.lintegral_gaussianPDFReal_eq_one _ (hσ v)

/-- Every continuous linear Gaussian DAG density factors measurably over `G` with respect to
Lebesgue product measure `Measure.pi (fun _ ↦ volume)`. -/
theorem gaussianDAG_measurableFactorsOverDAG (G : DAG V) (α : V → ℝ)
    (β : ∀ v : V, G.parents v → ℝ) {σsq : V → ℝ≥0} (hσ : ∀ v, σsq v ≠ 0) :
    MeasurableFactorsOverDAG (fun _ : V ↦ (volume : Measure ℝ)) G
      (gaussianDAGDensity G α β σsq) :=
  ⟨gaussianDAGKernel G α β σsq, gaussianDAGKernel_measurable G α β σsq,
    gaussianDAGKernel_lintegral G α β hσ, fun _ ↦ rfl⟩

/-- Every continuous linear Gaussian DAG density with positive innovation variances is strictly
positive everywhere on `ℝ^V`. -/
theorem gaussianDAG_pos (G : DAG V) (α : V → ℝ)
    (β : ∀ v : V, G.parents v → ℝ) {σsq : V → ℝ≥0} (hσ : ∀ v, σsq v ≠ 0)
    (x : V → ℝ) : 0 < gaussianDAGDensity G α β σsq x := by
  refine Finset.prod_pos fun v _ ↦ Real.toNNReal_pos.2 ?_
  exact ProbabilityTheory.gaussianPDFReal_pos _ _ _ (hσ v)

/-- Every marginal of a continuous linear Gaussian DAG density wrt Lebesgue product measure is
everywhere finite (`≠ ⊤`). -/
theorem gaussianDAG_densityMargin_ne_top (G : DAG V) (α : V → ℝ)
    (β : ∀ v : V, G.parents v → ℝ) {σsq : V → ℝ≥0} (hσ : ∀ v, σsq v ≠ 0)
    (T : Finset V) (x : V → ℝ) :
    Ch18.densityMargin (fun _ : V ↦ (volume : Measure ℝ))
      (gaussianDAGDensity G α β σsq) T x ≠ ⊤ := by
  let C : V → ℝ≥0 := fun v ↦ Real.toNNReal (√(2 * Real.pi * σsq v))⁻¹
  refine densityMargin_ne_top_of_bounded_kernels (fun _ : V ↦ (volume : Measure ℝ))
    (gaussianDAGKernel_measurable G α β σsq) (gaussianDAGKernel_lintegral G α β hσ)
    (fun _ ↦ rfl) (C := C) ?_ T x
  intro v pa y
  dsimp only [gaussianDAGKernel, C]
  refine Real.toNNReal_le_toNNReal ?_
  rw [ProbabilityTheory.gaussianPDFReal_def]
  refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by positivity)

/-- Every continuous linear Gaussian DAG induces a genuine Borel probability measure on `ℝ^V`
via Lebesgue `withDensity`. -/
theorem gaussianDAG_isProbabilityMeasure (G : DAG V) (α : V → ℝ)
    (β : ∀ v : V, G.parents v → ℝ) {σsq : V → ℝ≥0} (hσ : ∀ v, σsq v ≠ 0) :
    IsProbabilityMeasure ((Measure.pi (fun _ : V ↦ (volume : Measure ℝ))).withDensity
      fun x ↦ (gaussianDAGDensity G α β σsq x : ℝ≥0∞)) :=
  isProbabilityMeasure_of_measurableFactorsOverDAG _ G
    (gaussianDAG_measurableFactorsOverDAG G α β hσ)

/-- **Theorem 17.10 for Continuous `ℝ^V` Linear Gaussian DAGs**: d-separation in `G` implies
`Ch18.DensityCondIndep` for the Gaussian DAG density. -/
theorem gaussianDAG_d_separation_sound (G : DAG V) (α : V → ℝ)
    (β : ∀ v : V, G.parents v → ℝ) {σsq : V → ℝ≥0} (hσ : ∀ v, σsq v ≠ 0)
    {A B S : Finset V} (hdsep : G.IsDSeparated A B S) :
    Ch18.DensityCondIndep (fun _ : V ↦ (volume : Measure ℝ))
      (gaussianDAGDensity G α β σsq) A B S :=
  density_d_separation_sound _ (gaussianDAG_measurableFactorsOverDAG G α β hσ) hdsep

/-- **Theorem 17.10 (`CondIndepFun`) for Continuous `ℝ^V` Linear Gaussian DAGs**: d-separation
in `G` implies `ProbCondIndep` (`ProbabilityTheory.CondIndepFun`) under the induced Borel
probability law on `ℝ^V`. -/
theorem gaussianDAG_probCondIndep_of_isDSeparated (G : DAG V) (α : V → ℝ)
    (β : ∀ v : V, G.parents v → ℝ) {σsq : V → ℝ≥0} (hσ : ∀ v, σsq v ≠ 0)
    {A B S : Finset V} (hAB : Disjoint A B) (hAS : Disjoint A S) (hBS : Disjoint B S)
    (hdsep : G.IsDSeparated A B S) :
    @ProbCondIndep V _ (fun _ ↦ ℝ) _ _ _
      ((Measure.pi (fun _ : V ↦ (volume : Measure ℝ))).withDensity
        fun x ↦ (gaussianDAGDensity G α β σsq x : ℝ≥0∞))
      (isFiniteMeasure_of_measurableFactorsOverDAG _ G
        (gaussianDAG_measurableFactorsOverDAG G α β hσ))
      A B S :=
  probCondIndep_of_isDSeparated _ (gaussianDAG_pos G α β hσ)
    (gaussianDAG_densityMargin_ne_top G α β hσ)
    (gaussianDAG_measurableFactorsOverDAG G α β hσ) hAB hAS hBS hdsep

end GeneralDSeparation

section GeneralMarkovEquivalence

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **General Product-Measure Markov Equivalence** (Wasserman, Definition 17.11 / Theorem 17.13):
two DAGs `G₁` and `G₂` on `V` are measurably Markov equivalent if they admit the exact same
measurable, strictly positive, finite-marginal densities across all `σ`-finite positive product
measure spaces `Measure.pi μ`. -/
def MeasurableMarkovEquivalent (G₁ G₂ : DAG V) : Prop :=
  ∀ {X : V → Type} [∀ v, MeasurableSpace (X v)]
    (μ : ∀ v, Measure (X v)) [∀ v, SigmaFinite (μ v)] [∀ v, NeZero (μ v)]
    (f : (∀ v, X v) → ℝ≥0),
    Measurable f → (∀ x, 0 < f x) → (∀ T x, Ch18.densityMargin μ f T x ≠ ⊤) →
    (MeasurableFactorsOverDAG μ G₁ f ↔ MeasurableFactorsOverDAG μ G₂ f)

/-- If `G₁` and `G₂` have the same d-separations, then they admit the exact same strictly positive
measurable, finite-marginal DAG-factoring densities across all `σ`-finite positive product-measure
spaces. -/
theorem measurableFactorsOverDAG_iff_of_sameDSeparations {G₁ G₂ : DAG V}
    (hsame : G₁.SameDSeparations G₂) {X : V → Type*} [∀ v, MeasurableSpace (X v)]
    (μ : ∀ v, Measure (X v)) [∀ v, SigmaFinite (μ v)] [∀ v, NeZero (μ v)]
    {f : (∀ v, X v) → ℝ≥0} (hpos : ∀ x, 0 < f x)
    (hfin : ∀ T x, Ch18.densityMargin μ f T x ≠ ⊤) :
    MeasurableFactorsOverDAG μ G₁ f ↔ MeasurableFactorsOverDAG μ G₂ f := by
  suffices hdir : ∀ H₁ H₂ : DAG V, H₁.SameDSeparations H₂ →
      MeasurableFactorsOverDAG μ H₁ f → MeasurableFactorsOverDAG μ H₂ f from
    ⟨hdir G₁ G₂ hsame, hdir G₂ G₁ (fun A B S ↦ (hsame A B S).symm)⟩
  intro H₁ H₂ hs hfac
  have hnorm : ∫⁻ x : ∀ v, X v, (f x : ℝ≥0∞) ∂Measure.pi μ = 1 :=
    measurableFactorsOverDAG_lintegral_eq_one μ hfac
  have hlm : DensityIsLocalMarkovDAG μ H₂ f := by
    intro v
    have hsep1 : H₁.IsDSeparated {v} (H₂.nonDescendants v) (H₂.parents v) :=
      (hs {v} (H₂.nonDescendants v) (H₂.parents v)).2 (H₂.isDSeparated_nonDescendants v)
    exact density_d_separation_sound μ hfac hsep1
  exact densityLocalMarkov_implies_measurableFactorsOverDAG hfac.measurable hpos hfin hnorm hlm

/-- If `G₁` and `G₂` have the same d-separations, then they are `MeasurableMarkovEquivalent`. -/
theorem measurableMarkovEquivalent_of_sameDSeparations {G₁ G₂ : DAG V}
    (hsame : G₁.SameDSeparations G₂) : MeasurableMarkovEquivalent G₁ G₂ :=
  fun μ _ _ _ _ hpos hfin ↦ measurableFactorsOverDAG_iff_of_sameDSeparations hsame μ hpos hfin

private lemma not_condIndep_bool_four_fibers {u v : V} {S : Finset V}
    (huv : u ≠ v) (huS : u ∉ S) (hvS : v ∉ S) {q : (V → Bool) → ℝ≥0}
    (hq : ∀ y : V → Bool, (∀ w ∈ S, y w = false) →
      q y = if y u = y v then (3 : ℝ≥0) else 1)
    (hci : CondIndep q {u} {v} S) : False := by
  let x0 : V → Bool := fun _ ↦ false
  let F : Bool → Bool → Finset (V → Bool) := fun a b ↦
    univ.filter fun y : V → Bool ↦ (∀ w ∈ S, y w = false) ∧ y u = a ∧ y v = b
  have hcard : ∀ a b : Bool, #(F a b) = #(F false false) := by
    intro a b
    refine Finset.card_bij
      (fun y _ ↦ Function.update (Function.update y u false) v false) ?_ ?_ ?_
    · intro y hy
      obtain ⟨-, hS, hyu, hyv⟩ := Finset.mem_filter.1 hy
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
      · intro w hw
        have hwu : w ≠ u := fun h ↦ huS (h ▸ hw)
        have hwv : w ≠ v := fun h ↦ hvS (h ▸ hw)
        simp [Function.update, hwv, hwu, hS w hw]
      · simp [Function.update, huv]
      · simp [Function.update]
    · intro y1 hy1 y2 hy2 heq
      obtain ⟨-, hS1, hy1u, hy1v⟩ := Finset.mem_filter.1 hy1
      obtain ⟨-, hS2, hy2u, hy2v⟩ := Finset.mem_filter.1 hy2
      ext w
      by_cases hwu : w = u
      · rw [hwu, hy1u, hy2u]
      · by_cases hwv : w = v
        · rw [hwv, hy1v, hy2v]
        · have hw := congrFun heq w
          simpa [Function.update, hwu, hwv] using hw
    · intro z hz
      obtain ⟨-, hS, hzu, hzv⟩ := Finset.mem_filter.1 hz
      refine ⟨Function.update (Function.update z u a) v b, ?_, ?_⟩
      · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
        · intro w hw
          have hwu : w ≠ u := fun h ↦ huS (h ▸ hw)
          have hwv : w ≠ v := fun h ↦ hvS (h ▸ hw)
          simp [Function.update, hwv, hwu, hS w hw]
        · simp [Function.update, huv]
        · simp [Function.update]
      · ext w
        by_cases hwu : w = u
        · subst hwu
          simp [Function.update, huv, hzu]
        · by_cases hwv : w = v
          · subst hwv
            simp [Function.update, hzv]
          · simp [Function.update, hwu, hwv]
  let c : ℝ≥0 := (#(F false false) : ℝ≥0)
  have hc_pos : 0 < #(F false false) := by
    refine Finset.card_pos.2 ⟨x0, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
    exact ⟨fun _ _ ↦ rfl, rfl, rfl⟩
  have hc_ne : c ≠ 0 := Nat.cast_ne_zero.2 hc_pos.ne'
  have hsumF : ∀ a b : Bool, ∑ y ∈ F a b, q y = (if a = b then (3 : ℝ≥0) else 1) * c := by
    intro a b
    have hcongr : ∑ y ∈ F a b, q y = ∑ _y ∈ F a b, (if a = b then (3 : ℝ≥0) else 1) := by
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      obtain ⟨-, hS, hyu, hyv⟩ := Finset.mem_filter.1 hy
      rw [hq y hS, hyu, hyv]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, hcard a b, mul_comm]
  have hdisjF : ∀ a b a' b', (a, b) ≠ (a', b') → Disjoint (F a b) (F a' b') := by
    intro a b a' b' hne
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    obtain ⟨-, -, h1u, h1v⟩ := Finset.mem_filter.1 hy1
    obtain ⟨-, -, h2u, h2v⟩ := Finset.mem_filter.1 hy2
    exact hne (by rw [← h1u, ← h2u, ← h1v, ← h2v])
  have hmUVS : margin q ({u} ∪ {v} ∪ S) x0 = 3 * c := by
    have hfilt : (univ.filter fun y : V → Bool ↦ ∀ w ∈ ({u} ∪ {v} ∪ S : Finset V), y w = x0 w) =
        F false false := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_union, mem_singleton, F, x0]
      constructor
      · intro h
        exact ⟨fun w hw ↦ h w (Or.inr hw), h u (Or.inl (Or.inl rfl)), h v (Or.inl (Or.inr rfl))⟩
      · rintro ⟨hS, hu0, hv0⟩ w ((rfl | rfl) | hw)
        exacts [hu0, hv0, hS w hw]
    rw [margin_def, hfilt, hsumF false false]
    simp
  have hmUS : margin q ({u} ∪ S) x0 = 4 * c := by
    have hfilt : (univ.filter fun y : V → Bool ↦ ∀ w ∈ ({u} ∪ S : Finset V), y w = x0 w) =
        F false false ∪ F false true := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_union, mem_singleton, F, x0]
      constructor
      · intro h
        by_cases hyv : y v = false
        · exact Or.inl ⟨fun w hw ↦ h w (Or.inr hw), h u (Or.inl rfl), hyv⟩
        · exact Or.inr ⟨fun w hw ↦ h w (Or.inr hw), h u (Or.inl rfl),
            Bool.eq_true_of_not_eq_false hyv⟩
      · rintro (⟨hS, hu0, _⟩ | ⟨hS, hu0, _⟩) w (rfl | hw)
        exacts [hu0, hS w hw, hu0, hS w hw]
    rw [margin_def, hfilt, Finset.sum_union (hdisjF false false false true (by simp)),
      hsumF false false, hsumF false true]
    simp; ring
  have hmVS : margin q ({v} ∪ S) x0 = 4 * c := by
    have hfilt : (univ.filter fun y : V → Bool ↦ ∀ w ∈ ({v} ∪ S : Finset V), y w = x0 w) =
        F false false ∪ F true false := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_union, mem_singleton, F, x0]
      constructor
      · intro h
        by_cases hyu : y u = false
        · exact Or.inl ⟨fun w hw ↦ h w (Or.inr hw), hyu, h v (Or.inl rfl)⟩
        · exact Or.inr ⟨fun w hw ↦ h w (Or.inr hw), Bool.eq_true_of_not_eq_false hyu,
            h v (Or.inl rfl)⟩
      · rintro (⟨hS, _, hv0⟩ | ⟨hS, _, hv0⟩) w (rfl | hw)
        exacts [hv0, hS w hw, hv0, hS w hw]
    rw [margin_def, hfilt, Finset.sum_union (hdisjF false false true false (by simp)),
      hsumF false false, hsumF true false]
    simp; ring
  have hmS : margin q S x0 = 8 * c := by
    have hfilt : (univ.filter fun y : V → Bool ↦ ∀ w ∈ S, y w = x0 w) =
        (F false false ∪ F false true) ∪ (F true false ∪ F true true) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_union, F, x0]
      constructor
      · intro h
        by_cases hyu : y u = false <;> by_cases hyv : y v = false
        · exact Or.inl (Or.inl ⟨h, hyu, hyv⟩)
        · exact Or.inl (Or.inr ⟨h, hyu, Bool.eq_true_of_not_eq_false hyv⟩)
        · exact Or.inr (Or.inl ⟨h, Bool.eq_true_of_not_eq_false hyu, hyv⟩)
        · exact Or.inr (Or.inr ⟨h, Bool.eq_true_of_not_eq_false hyu,
            Bool.eq_true_of_not_eq_false hyv⟩)
      · rintro ((⟨h, _, _⟩ | ⟨h, _, _⟩) | (⟨h, _, _⟩ | ⟨h, _, _⟩))
        exacts [h, h, h, h]
    have hd12 : Disjoint (F false false ∪ F false true) (F true false ∪ F true true) := by
      refine Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_right.2
          ⟨hdisjF false false true false (by simp), hdisjF false false true true (by simp)⟩,
        Finset.disjoint_union_right.2
          ⟨hdisjF false true true false (by simp), hdisjF false true true true (by simp)⟩⟩
    rw [margin_def, hfilt, Finset.sum_union hd12,
      Finset.sum_union (hdisjF false false false true (by simp)),
      Finset.sum_union (hdisjF true false true true (by simp)),
      hsumF false false, hsumF false true, hsumF true false, hsumF true true]
    simp; ring
  have heq := (TauCeti.GraphicalModel.condIndep_iff).1 hci x0
  rw [hmS, hmUVS, hmUS, hmVS] at heq
  have hcc : c * c ≠ 0 := mul_ne_zero hc_ne hc_ne
  have h24 : (24 : ℝ≥0) * (c * c) = 16 * (c * c) := by
    calc (24 : ℝ≥0) * (c * c) = 8 * c * (3 * c) := by ring
      _ = 4 * c * (4 * c) := heq
      _ = 16 * (c * c) := by ring
  have h24eq16 : (24 : ℝ≥0) = 16 := mul_right_cancel₀ hcc h24
  norm_num at h24eq16

/-- If two DAGs are `MeasurableMarkovEquivalent` (over strictly positive finite-marginal
densities on general `σ`-finite positive product measure spaces), then they have the same
skeleton and the same unshielded colliders (Theorem 17.13). -/
theorem sameSkeletonAndUnshieldedColliders_of_measurableMarkovEquivalent {G₁ G₂ : DAG V}
    (hme : MeasurableMarkovEquivalent G₁ G₂) : G₁.SameSkeletonAndUnshieldedColliders G₂ := by
  classical
  let : DiscreteMeasurableSpace Bool := ⟨fun _ ↦ trivial⟩
  have : NeZero (Measure.count : Measure Bool) :=
    ⟨fun h ↦ by have h1 := congrArg (fun m ↦ m {true}) h; simp at h1⟩
  have hskel : ∀ u v, G₁.skeleton.Adj u v ↔ G₂.skeleton.Adj u v := by
    suffices hdir : ∀ H₁ H₂ : DAG V, MeasurableMarkovEquivalent H₁ H₂ →
        ∀ u v, H₁.edge u v → H₂.skeleton.Adj u v by
      intro u v
      constructor
      · intro h
        rcases (DAG.skeleton_adj G₁).1 h with huv | hvu
        · exact hdir G₁ G₂ hme u v huv
        · exact (hdir G₁ G₂ hme v u hvu).symm
      · intro h
        have hme' : MeasurableMarkovEquivalent G₂ G₁ :=
          fun μ _ _ f hf hpos hfin ↦ (hme μ f hf hpos hfin).symm
        rcases (DAG.skeleton_adj G₂).1 h with huv | hvu
        · exact hdir G₂ G₁ hme' u v huv
        · exact (hdir G₂ G₁ hme' v u hvu).symm
    intro H₁ H₂ hme' u v huv
    by_contra hnot
    have huv_ne : u ≠ v := fun heq ↦ H₁.irrefl v (heq ▸ huv)
    obtain ⟨rank₂, hrank₂⟩ := H₂.acyclic
    have hci_not : ∃ S : Finset V, u ∉ S ∧ v ∉ S ∧ H₂.IsDSeparated {u} {v} S := by
      by_cases hle : rank₂ u ≤ rank₂ v
      · have hu_nd : u ∈ H₂.nonDescendants v := by
          rw [DAG.mem_nonDescendants]
          intro hreach
          rcases Relation.reflTransGen_iff_eq_or_transGen.1 hreach with hvu | htrans
          · exact huv_ne hvu
          · have hlt := H₂.rank_lt_of_transGen hrank₂ htrans
            omega
        have hu_not_pa : u ∉ H₂.parents v := fun h ↦
          hnot ((DAG.skeleton_adj H₂).2 (Or.inl (H₂.mem_parents.1 h)))
        have hv_not_pa : v ∉ H₂.parents v := fun h ↦ H₂.irrefl v (H₂.mem_parents.1 h)
        refine ⟨H₂.parents v, hu_not_pa, hv_not_pa, ?_⟩
        intro l hl hhead hlast hact
        have hd := H₂.isDSeparated_nonDescendants v
        rw [DAG.isDSeparated_comm] at hd
        exact hd l hl ((mem_singleton.1 hhead).symm ▸ hu_nd) hlast hact
      · have hv_nd : v ∈ H₂.nonDescendants u := by
          rw [DAG.mem_nonDescendants]
          intro hreach
          rcases Relation.reflTransGen_iff_eq_or_transGen.1 hreach with huv' | htrans
          · exact huv_ne huv'.symm
          · have hlt := H₂.rank_lt_of_transGen hrank₂ htrans
            omega
        have hu_not_pa : u ∉ H₂.parents u := fun h ↦ H₂.irrefl u (H₂.mem_parents.1 h)
        have hv_not_pa : v ∉ H₂.parents u := fun h ↦
          hnot ((DAG.skeleton_adj H₂).2 (Or.inr (H₂.mem_parents.1 h)))
        refine ⟨H₂.parents u, hu_not_pa, hv_not_pa, ?_⟩
        intro l hl hhead hlast hact
        have hd := H₂.isDSeparated_nonDescendants u
        exact hd l hl hhead ((mem_singleton.1 hlast).symm ▸ hv_nd) hact
    obtain ⟨S, huS, hvS, hdsep⟩ := hci_not
    let f : ∀ w : V, ((z : H₁.parents w) → Bool) → Bool → ℝ≥0 := fun w pa y ↦
      if h : w = v then
        if y = pa ⟨u, h ▸ H₁.mem_parents.2 huv⟩ then (3 / 4 : ℝ≥0) else (1 / 4 : ℝ≥0)
      else (2⁻¹ : ℝ≥0)
    let p : (V → Bool) → ℝ≥0 := fun x ↦ ∏ w : V, f w (fun z ↦ x z.val) (x w)
    have hfac1 : FactorsOverDAG H₁ p := by
      refine ⟨f, fun w pa ↦ ?_, fun _ ↦ rfl⟩
      dsimp only [f]
      split_ifs with hw
      · cases pa ⟨u, hw ▸ H₁.mem_parents.2 huv⟩ <;> simp <;> norm_num
      · norm_num
    have hp_pos : ∀ x, 0 < p x := fun x ↦ by
      refine Finset.prod_pos fun w _ ↦ ?_
      dsimp only [f]
      split_ifs <;> norm_num
    have hp_fin : ∀ T x,
        Ch18.densityMargin (fun _ : V ↦ (Measure.count : Measure Bool)) p T x ≠ ⊤ := fun T x ↦ by
      rw [Ch18.densityMargin_count_eq_margin]
      exact ENNReal.coe_ne_top
    have hfac1_m := (measurableFactorsOverDAG_count_iff H₁ p).2 hfac1
    have hfac2_m := (hme' (fun _ ↦ Measure.count) p (measurable_of_countable _) hp_pos hp_fin).1
      hfac1_m
    have hfac2 : FactorsOverDAG H₂ p := (measurableFactorsOverDAG_count_iff H₂ p).1 hfac2_m
    have hci_p : CondIndep p {u} {v} S := d_separation_sound hfac2 hdsep
    let q : (V → Bool) → ℝ≥0 := fun x ↦ if x v = x u then (3 : ℝ≥0) else 1
    have hpq : p = (((2⁻¹ : ℝ≥0) ^ (Fintype.card V - 1)) * (4⁻¹ : ℝ≥0)) • q := by
      ext x
      have hv_mem : v ∈ (univ : Finset V) := mem_univ v
      dsimp only [p]
      rw [← Finset.mul_prod_erase univ _ hv_mem]
      have hrest : ∏ w ∈ univ.erase v, f w (fun z ↦ x z.val) (x w) =
          (2⁻¹ : ℝ≥0) ^ (Fintype.card V - 1) := by
        have hterm : ∀ w ∈ univ.erase v, f w (fun z ↦ x z.val) (x w) = (2⁻¹ : ℝ≥0) := by
          intro w hw
          have hwv : w ≠ v := (mem_erase.1 hw).1
          simp [f, hwv]
        rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_erase_of_mem hv_mem,
          Finset.card_univ]
      rw [hrest]
      dsimp only [f, q, Pi.smul_apply, smul_eq_mul]
      by_cases hxuv : x v = x u <;> simp [hxuv] <;> ring
    have hci_q : CondIndep q {u} {v} S := by
      rw [hpq] at hci_p
      exact (condIndep_smul_iff (mul_ne_zero (pow_ne_zero _ (by norm_num)) (by norm_num))).1 hci_p
    exact not_condIndep_bool_four_fibers huv_ne huS hvS (fun y _ ↦ by
      dsimp only [q]; simp [eq_comm]) hci_q
  refine ⟨hskel, ?_⟩
  suffices huc : ∀ H₁ H₂ : DAG V, MeasurableMarkovEquivalent H₁ H₂ →
      (∀ u v, H₁.skeleton.Adj u v ↔ H₂.skeleton.Adj u v) →
      ∀ a b c, H₁.IsUnshieldedCollider a b c → H₂.IsUnshieldedCollider a b c by
    intro a b c
    exact ⟨huc G₁ G₂ hme hskel a b c,
      huc G₂ G₁ (fun μ _ _ f hf hpos hfin ↦ (hme μ f hf hpos hfin).symm)
        (fun u v ↦ (hskel u v).symm) a b c⟩
  intro H₁ H₂ hme' hskel' a b c ⟨hac, hab1, hcb1, hnot_ac⟩
  by_contra hnot_uc2
  have hadj_ab2 : H₂.skeleton.Adj a b := (hskel' a b).1 ((DAG.skeleton_adj H₁).2 (Or.inl hab1))
  have hadj_cb2 : H₂.skeleton.Adj c b := (hskel' c b).1 ((DAG.skeleton_adj H₁).2 (Or.inl hcb1))
  have hnot_ac2 : ¬ H₂.skeleton.Adj a c := fun h ↦ hnot_ac ((hskel' a c).2 h)
  have hnot_both2 : ¬ (H₂.edge a b ∧ H₂.edge c b) := fun h ↦
    hnot_uc2 ⟨hac, h.1, h.2, hnot_ac2⟩
  obtain ⟨rank₂, hrank₂⟩ := H₂.acyclic
  have hsep_ex : ∃ S : Finset V, a ∉ S ∧ b ∈ S ∧ c ∉ S ∧ H₂.IsDSeparated {a} {c} S := by
    by_cases hle : rank₂ a ≤ rank₂ c
    · have hbc2 : H₂.edge b c := by
        by_contra hnot_bc2
        have hcb2 : H₂.edge c b := ((DAG.skeleton_adj H₂).1 hadj_cb2).resolve_right hnot_bc2
        have hnot_ab2 : ¬ H₂.edge a b := fun h ↦ hnot_both2 ⟨h, hcb2⟩
        have hba2 : H₂.edge b a := ((DAG.skeleton_adj H₂).1 hadj_ab2).resolve_left hnot_ab2
        have h1 := hrank₂ _ _ hcb2
        have h2 := hrank₂ _ _ hba2
        omega
      have ha_nd : a ∈ H₂.nonDescendants c := by
        rw [DAG.mem_nonDescendants]
        intro hreach
        rcases Relation.reflTransGen_iff_eq_or_transGen.1 hreach with hca | htrans
        · exact hac hca
        · have := H₂.rank_lt_of_transGen hrank₂ htrans; omega
      have haS : a ∉ H₂.parents c := fun h ↦
        hnot_ac2 ((DAG.skeleton_adj H₂).2 (Or.inl (H₂.mem_parents.1 h)))
      have hbS : b ∈ H₂.parents c := H₂.mem_parents.2 hbc2
      have hcS : c ∉ H₂.parents c := fun h ↦ H₂.irrefl c (H₂.mem_parents.1 h)
      refine ⟨H₂.parents c, haS, hbS, hcS, ?_⟩
      intro l hl hhead hlast hact
      have hd := H₂.isDSeparated_nonDescendants c
      rw [DAG.isDSeparated_comm] at hd
      exact hd l hl ((mem_singleton.1 hhead).symm ▸ ha_nd) hlast hact
    · have hba2 : H₂.edge b a := by
        by_contra hnot_ba2
        have hab2 : H₂.edge a b := ((DAG.skeleton_adj H₂).1 hadj_ab2).resolve_right hnot_ba2
        have hnot_cb2 : ¬ H₂.edge c b := fun h ↦ hnot_both2 ⟨hab2, h⟩
        have hbc2 : H₂.edge b c := ((DAG.skeleton_adj H₂).1 hadj_cb2).resolve_left hnot_cb2
        have h1 := hrank₂ _ _ hab2
        have h2 := hrank₂ _ _ hbc2
        omega
      have hc_nd : c ∈ H₂.nonDescendants a := by
        rw [DAG.mem_nonDescendants]
        intro hreach
        rcases Relation.reflTransGen_iff_eq_or_transGen.1 hreach with hac' | htrans
        · exact hac hac'.symm
        · have := H₂.rank_lt_of_transGen hrank₂ htrans; omega
      have haS : a ∉ H₂.parents a := fun h ↦ H₂.irrefl a (H₂.mem_parents.1 h)
      have hbS : b ∈ H₂.parents a := H₂.mem_parents.2 hba2
      have hcS : c ∉ H₂.parents a := fun h ↦
        hnot_ac2 ((DAG.skeleton_adj H₂).2 (Or.inr (H₂.mem_parents.1 h)))
      refine ⟨H₂.parents a, haS, hbS, hcS, ?_⟩
      intro l hl hhead hlast hact
      have hd := H₂.isDSeparated_nonDescendants a
      exact hd l hl hhead ((mem_singleton.1 hlast).symm ▸ hc_nd) hact
  obtain ⟨S, haS, hbS, hcS, hdsep⟩ := hsep_ex
  let f : ∀ w : V, ((z : H₁.parents w) → Bool) → Bool → ℝ≥0 := fun w pa y ↦
    if h : w = b then
      if y = xor (pa ⟨a, h ▸ H₁.mem_parents.2 hab1⟩) (pa ⟨c, h ▸ H₁.mem_parents.2 hcb1⟩) then
        (3 / 4 : ℝ≥0)
      else (1 / 4 : ℝ≥0)
    else (2⁻¹ : ℝ≥0)
  let p : (V → Bool) → ℝ≥0 := fun x ↦ ∏ w : V, f w (fun z ↦ x z.val) (x w)
  have hfac1 : FactorsOverDAG H₁ p := by
    refine ⟨f, fun w pa ↦ ?_, fun _ ↦ rfl⟩
    dsimp only [f]
    split_ifs with hw
    · cases xor (pa ⟨a, hw ▸ H₁.mem_parents.2 hab1⟩) (pa ⟨c, hw ▸ H₁.mem_parents.2 hcb1⟩) <;>
        simp <;> norm_num
    · norm_num
  have hp_pos : ∀ x, 0 < p x := fun x ↦ by
    refine Finset.prod_pos fun w _ ↦ ?_
    dsimp only [f]
    split_ifs <;> norm_num
  have hp_fin : ∀ T x,
      Ch18.densityMargin (fun _ : V ↦ (Measure.count : Measure Bool)) p T x ≠ ⊤ := fun T x ↦ by
    rw [Ch18.densityMargin_count_eq_margin]
    exact ENNReal.coe_ne_top
  have hfac1_m := (measurableFactorsOverDAG_count_iff H₁ p).2 hfac1
  have hfac2_m := (hme' (fun _ ↦ Measure.count) p (measurable_of_countable _) hp_pos hp_fin).1
    hfac1_m
  have hfac2 : FactorsOverDAG H₂ p := (measurableFactorsOverDAG_count_iff H₂ p).1 hfac2_m
  have hci_p : CondIndep p {a} {c} S := d_separation_sound hfac2 hdsep
  let q : (V → Bool) → ℝ≥0 := fun x ↦ if x b = xor (x a) (x c) then (3 : ℝ≥0) else 1
  have hpq : p = (((2⁻¹ : ℝ≥0) ^ (Fintype.card V - 1)) * (4⁻¹ : ℝ≥0)) • q := by
    ext x
    have hb_mem : b ∈ (univ : Finset V) := mem_univ b
    dsimp only [p]
    rw [← Finset.mul_prod_erase univ _ hb_mem]
    have hrest : ∏ w ∈ univ.erase b, f w (fun z ↦ x z.val) (x w) =
        (2⁻¹ : ℝ≥0) ^ (Fintype.card V - 1) := by
      have hterm : ∀ w ∈ univ.erase b, f w (fun z ↦ x z.val) (x w) = (2⁻¹ : ℝ≥0) := by
        intro w hw
        have hwb : w ≠ b := (mem_erase.1 hw).1
        simp [f, hwb]
      rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_erase_of_mem hb_mem,
        Finset.card_univ]
    rw [hrest]
    dsimp only [f, q, Pi.smul_apply, smul_eq_mul]
    by_cases hxb : x b = xor (x a) (x c) <;> simp [hxb] <;> ring
  have hci_q : CondIndep q {a} {c} S := by
    rw [hpq] at hci_p
    exact (condIndep_smul_iff (mul_ne_zero (pow_ne_zero _ (by norm_num)) (by norm_num))).1 hci_p
  refine not_condIndep_bool_four_fibers hac haS hcS (fun y hyS ↦ ?_) hci_q
  have hyb : y b = false := hyS b hbS
  dsimp only [q]
  rw [hyb]
  cases y a <;> cases y c <;> simp

/-- **Theorem 17.13 (Verma–Pearl Characterization of General Product-Measure Markov Equivalence)**
(Wasserman, *All of Statistics*): two DAGs on `V` admit the exact same strictly positive
measurable, finite-marginal densities over general `σ`-finite product measure spaces if and only if
they have the same skeleton and the same unshielded colliders. -/
theorem measurableMarkovEquivalent_iff_sameSkeletonAndColliders (G₁ G₂ : DAG V) :
    MeasurableMarkovEquivalent G₁ G₂ ↔ G₁.SameSkeletonAndUnshieldedColliders G₂ :=
  ⟨sameSkeletonAndUnshieldedColliders_of_measurableMarkovEquivalent,
   fun h ↦ measurableMarkovEquivalent_of_sameDSeparations
     (DAG.sameDSeparations_of_sameSkeletonAndUnshieldedColliders h)⟩

/-- Two DAGs are measurably Markov equivalent if and only if they have the same d-separations
(Theorem 17.13). -/
theorem measurableMarkovEquivalent_iff_sameDSeparations (G₁ G₂ : DAG V) :
    MeasurableMarkovEquivalent G₁ G₂ ↔ G₁.SameDSeparations G₂ :=
  (measurableMarkovEquivalent_iff_sameSkeletonAndColliders G₁ G₂).trans
    (sameDSeparations_iff_sameSkeletonAndColliders G₁ G₂).symm

/-- General product-measure Markov equivalence (`MeasurableMarkovEquivalent`) coincides with
discrete Markov equivalence (`MarkovEquivalent`) (Theorem 17.13). -/
theorem measurableMarkovEquivalent_iff_markovEquivalent (G₁ G₂ : DAG V) :
    MeasurableMarkovEquivalent G₁ G₂ ↔ MarkovEquivalent G₁ G₂ :=
  (measurableMarkovEquivalent_iff_sameSkeletonAndColliders G₁ G₂).trans
    (markovEquivalent_iff_sameSkeletonAndColliders G₁ G₂).symm

/-- **Theorem 17.13 (General Positive-Density Transport)**: if `G₁` and `G₂` are measurably
Markov equivalent, then any strictly positive measurable density with finite marginals wrt
`Measure.pi μ` factors measurably over `G₁` if and only if it factors measurably over `G₂`. -/
theorem measurableFactorsOverDAG_iff_of_measurableMarkovEquivalent {G₁ G₂ : DAG V}
    (hme : MeasurableMarkovEquivalent G₁ G₂) {X : V → Type*} [∀ v, MeasurableSpace (X v)]
    (μ : ∀ v, Measure (X v)) [∀ v, SigmaFinite (μ v)] [∀ v, NeZero (μ v)]
    {f : (∀ v, X v) → ℝ≥0} (hpos : ∀ x, 0 < f x)
    (hfin : ∀ T x, Ch18.densityMargin μ f T x ≠ ⊤) :
    MeasurableFactorsOverDAG μ G₁ f ↔ MeasurableFactorsOverDAG μ G₂ f :=
  measurableFactorsOverDAG_iff_of_sameDSeparations
    ((measurableMarkovEquivalent_iff_sameDSeparations G₁ G₂).mp hme) μ hpos hfin

end GeneralMarkovEquivalence

end ContinuousDensityDAG

end AllOfStatistics.Ch17
