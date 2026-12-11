/-
Copyright (c) 2026 All of Statistics Formalization Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: All of Statistics Formalization Contributors
-/
module

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import TauCeti.Probability.ConditionalProbability

/-!
# Chapter 1: Probability

Formalization of foundational results from Chapter 1 of Larry Wasserman's
*All of Statistics: A Concise Course in Statistical Inference*:
- Basic probability axioms, inclusion-exclusion, and Boole's inequality (Section 1.3 & Lemma 1.6)
- Continuity of probability from below and above (Theorem 1.8)
- Independent events and conditioning on independent events (Definition 1.9 / Section 1.5)
- Multiplication rule, law of total probability (binary, finite, countable), and
  Bayes' theorem (Lemma 1.14, Theorems 1.16–1.17)
- First Borel–Cantelli lemma (`prob_limsup_eq_zero_of_tsum_lt_top`)

In Mathlib, a probability space `(Ω, ℱ, ℙ)` is represented by:
- a type `Ω` equipped with a `MeasurableSpace Ω` (the σ-algebra `ℱ`),
- a `Measure Ω` named `μ` (or `ℙ`),
- a typeclass instance `[IsProbabilityMeasure μ]` asserting `μ Set.univ = 1`.

Notice that probabilities in Mathlib take values in `ℝ≥0∞` (the extended
non-negative reals `ENNReal`). Conditional probability is written `μ[A | B]`
using `open scoped ProbabilityTheory`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory Topology

namespace AllOfStatistics.Ch01

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

section ProbabilityAxioms

omit [IsProbabilityMeasure μ] in
/-- **Probability of the Empty Event** (Wasserman, Section 1.3): `ℙ(∅) = 0`. -/
theorem prob_empty : μ ∅ = 0 :=
  measure_empty

omit [IsProbabilityMeasure μ] in
/-- **Monotonicity of Probability** (Wasserman, Section 1.3):
If `A ⊆ B`, then `ℙ(A) ≤ ℙ(B)`. -/
theorem prob_mono {A B : Set Ω} (h : A ⊆ B) : μ A ≤ μ B :=
  measure_mono h

/-- **Upper Bound on Probability** (Wasserman, Section 1.3):
For any event `A`, `ℙ(A) ≤ 1`. -/
theorem prob_le_one {A : Set Ω} : μ A ≤ 1 :=
  MeasureTheory.prob_le_one

/-- **Complement Rule** (Wasserman, Section 1.3):
For any measurable event `A`, `ℙ(Aᶜ) = 1 - ℙ(A)`. -/
theorem prob_compl {A : Set Ω} (hA : MeasurableSet A) :
    μ Aᶜ = 1 - μ A := by
  simpa using MeasureTheory.prob_compl_eq_one_sub hA

omit [IsProbabilityMeasure μ] in
/-- **Inclusion–Exclusion for Two Events in `ℝ≥0∞`** (Wasserman, Lemma 1.6):
For events `A` and `B` with `B` measurable, `ℙ(A ∪ B) + ℙ(A ∩ B) = ℙ(A) + ℙ(B)`. -/
theorem prob_union_add_inter {A B : Set Ω} (hB : MeasurableSet B) :
    μ (A ∪ B) + μ (A ∩ B) = μ A + μ B :=
  measure_union_add_inter A hB

/-- **Inclusion–Exclusion for Two Events in `ℝ`** (Wasserman, Lemma 1.6):
For events `A` and `B` with `B` measurable under a probability measure `μ`,
`ℙ(A ∪ B) = ℙ(A) + ℙ(B) - ℙ(A ∩ B)`. -/
theorem prob_union_real_eq_add_sub {A B : Set Ω} (hB : MeasurableSet B) :
    μ.real (A ∪ B) = μ.real A + μ.real B - μ.real (A ∩ B) :=
  eq_sub_of_add_eq (measureReal_union_add_inter hB)

omit [IsProbabilityMeasure μ] in
/-- **Binary Boole's Inequality (Union Bound)** (Wasserman, Section 1.3 / Exercise 1.10.6):
For any events `A` and `B`, `ℙ(A ∪ B) ≤ ℙ(A) + ℙ(B)`. -/
theorem prob_union_le {A B : Set Ω} : μ (A ∪ B) ≤ μ A + μ B :=
  measure_union_le A B

omit [IsProbabilityMeasure μ] in
/-- **Finite Boole's Inequality (Union Bound)** (Wasserman, Section 1.3 / Exercise 1.10.6):
For any finite index set `s : Finset ι` and family of events `A`,
`ℙ(⋃ i ∈ s, A i) ≤ ∑ i ∈ s, ℙ(A i)`. -/
theorem prob_biUnion_le {ι : Type*} {s : Finset ι} {A : ι → Set Ω} :
    μ (⋃ i ∈ s, A i) ≤ ∑ i ∈ s, μ (A i) :=
  measure_biUnion_finset_le s A

omit [IsProbabilityMeasure μ] in
/-- **Countable Boole's Inequality (Union Bound)** (Wasserman, Section 1.3 / Exercise 1.10.6):
For any countable family of events `A`, `ℙ(⋃ i, A i) ≤ ∑' i, ℙ(A i)`. -/
theorem prob_iUnion_le {ι : Type*} [Countable ι] {A : ι → Set Ω} :
    μ (⋃ i, A i) ≤ ∑' i, μ (A i) :=
  measure_iUnion_le A

end ProbabilityAxioms

section Continuity

omit [IsProbabilityMeasure μ] in
/-- **Continuity of Probability from Below** (Wasserman, Theorem 1.8):
For any monotone increasing sequence of events `A₀ ⊆ A₁ ⊆ ⋯`,
`ℙ(Aₙ) → ℙ(⋃ n, Aₙ)` as `n → ∞`. -/
theorem tendsto_prob_iUnion_of_monotone {A : ℕ → Set Ω} (hA : Monotone A) :
    Tendsto (fun n ↦ μ (A n)) atTop (𝓝 (μ (⋃ n, A n))) :=
  tendsto_measure_iUnion_atTop hA

/-- **Continuity of Probability from Above** (Wasserman, Theorem 1.8):
For any antitone decreasing sequence of measurable events `A₀ ⊇ A₁ ⊇ ⋯`,
`ℙ(Aₙ) → ℙ(⋂ n, Aₙ)` as `n → ∞`. -/
theorem tendsto_prob_iInter_of_antitone {A : ℕ → Set Ω}
    (hA_anti : Antitone A) (hA_meas : ∀ n, MeasurableSet (A n)) :
    Tendsto (fun n ↦ μ (A n)) atTop (𝓝 (μ (⋂ n, A n))) :=
  tendsto_measure_iInter_atTop (fun n ↦ (hA_meas n).nullMeasurableSet) hA_anti
    ⟨0, measure_ne_top μ (A 0)⟩

end Continuity

section Independence

omit [IsProbabilityMeasure μ] in
/-- **Independent Events** (Wasserman, Definition 1.9 / Section 1.5):
If `A` and `B` are independent (`IndepSet A B μ`), then `ℙ(A ∩ B) = ℙ(A) * ℙ(B)`. -/
theorem prob_inter_eq_mul_of_indepSet {A B : Set Ω} (h : IndepSet A B μ) :
    μ (A ∩ B) = μ A * μ B :=
  h.measure_inter_eq_mul

/-- **Characterization of Two Independent Events** (Wasserman, Definition 1.9):
Measurable events `A` and `B` are independent (`IndepSet A B μ`) if and only if
`ℙ(A ∩ B) = ℙ(A) * ℙ(B)`. -/
theorem indepSet_iff_prob_inter_eq_mul {A B : Set Ω} (hA : MeasurableSet A)
    (hB : MeasurableSet B) :
    IndepSet A B μ ↔ μ (A ∩ B) = μ A * μ B :=
  indepSet_iff_measure_inter_eq_mul hA hB μ

omit [IsProbabilityMeasure μ] in
/-- **Characterization of Mutually Independent Events** (Wasserman, Definition 1.9):
A family of measurable events `(A i)_{i ∈ ι}` is mutually independent (`iIndepSet A μ`)
if and only if every finite subcollection `s : Finset ι` satisfies
`ℙ(⋂ i ∈ s, A i) = ∏ i ∈ s, ℙ(A i)`. -/
theorem iIndepSet_iff_prob_biInter_eq_prod {ι : Type*} {A : ι → Set Ω}
    (hA : ∀ i, MeasurableSet (A i)) :
    iIndepSet A μ ↔ ∀ s : Finset ι, μ (⋂ i ∈ s, A i) = ∏ i ∈ s, μ (A i) :=
  iIndepSet_iff_meas_biInter hA

omit [IsProbabilityMeasure μ] in
/-- **Finite Intersection Factorization for Mutually Independent Events** (Wasserman, Def. 1.9):
If `(A i)` is mutually independent (`iIndepSet A μ`), then for any `s : Finset ι`,
`ℙ(⋂ i ∈ s, A i) = ∏ i ∈ s, ℙ(A i)`. -/
theorem prob_biInter_eq_prod_of_iIndepSet {ι : Type*} {A : ι → Set Ω}
    (h : iIndepSet A μ) (s : Finset ι) :
    μ (⋂ i ∈ s, A i) = ∏ i ∈ s, μ (A i) :=
  h.meas_biInter s

/-- **Independence Preserved under Right Complement** (Wasserman, Section 1.5):
If `A` and `B` are measurable independent events, then `A` and `Bᶜ` are independent. -/
theorem indepSet_compl_right {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (h : IndepSet A B μ) : IndepSet A Bᶜ μ := by
  rw [indepSet_iff_measure_inter_eq_mul hA hB.compl μ, ← Set.sdiff_eq, ← Set.sdiff_self_inter,
    measure_sdiff inter_subset_left (hA.inter hB).nullMeasurableSet (measure_ne_top μ _),
    h.measure_inter_eq_mul, prob_compl hB, ENNReal.mul_sub (fun _ _ ↦ measure_ne_top μ A),
    mul_one]

/-- **Independence Preserved under Left Complement** (Wasserman, Section 1.5):
If `A` and `B` are measurable independent events, then `Aᶜ` and `B` are independent. -/
theorem indepSet_compl_left {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (h : IndepSet A B μ) : IndepSet Aᶜ B μ := by
  have hBA : IndepSet B A μ :=
    (IndepSet_iff_Indep _ _ _).2 ((IndepSet_iff_Indep _ _ _).1 h).symm
  exact (IndepSet_iff_Indep _ _ _).2
    ((IndepSet_iff_Indep _ _ _).1 (indepSet_compl_right hB hA hBA)).symm

/-- **Conditional Probability of Independent Events** (Wasserman, Lemma 1.14 / Section 1.5):
If `A` and `B` are independent with `B` measurable and `ℙ(B) ≠ 0`,
then `ℙ(A | B) = ℙ(A)`. -/
theorem prob_cond_eq_of_indepSet {A B : Set Ω} (hB : MeasurableSet B) (hB0 : μ B ≠ 0)
    (h : IndepSet A B μ) : μ[A | B] = μ A := by
  rw [ProbabilityTheory.cond_apply hB, Set.inter_comm, h.measure_inter_eq_mul,
    mul_comm (μ A), ← mul_assoc, ENNReal.inv_mul_cancel hB0 (measure_ne_top μ B), one_mul]

end Independence

section ConditionalAndBayes

omit [IsProbabilityMeasure μ] in
/-- **Conditional Probability Ratio Formula (`ℝ≥0∞`)** (Wasserman, Definition 1.12):
For any event `A` and measurable event `B`, `ℙ(A | B) = ℙ(A ∩ B) / ℙ(B)` (which equals `0`
under Mathlib's `ENNReal` convention when `ℙ(B) = 0`). -/
theorem prob_cond_eq_div {A B : Set Ω} (hB : MeasurableSet B) :
    μ[A | B] = μ (A ∩ B) / μ B := by
  rw [ProbabilityTheory.cond_apply hB, Set.inter_comm, div_eq_mul_inv, mul_comm]

omit [IsProbabilityMeasure μ] in
/-- **Conditional Probability Ratio Formula (`ℝ`)** (Wasserman, Definition 1.12):
For any event `A` and measurable event `B`, `(μ[|B]).real A = μ.real (A ∩ B) / μ.real B`
(giving the classical ratio when `ℙ(B) > 0` and `0` when `ℙ(B) = 0`). -/
theorem prob_cond_real_eq_div {A B : Set Ω} (hB : MeasurableSet B) :
    (μ[|B]).real A = μ.real (A ∩ B) / μ.real B := by
  rw [measureReal_def, measureReal_def, measureReal_def, prob_cond_eq_div hB, ENNReal.toReal_div]

/-- **Multiplication Rule** (Wasserman, Lemma 1.14 / Section 1.4):
For any event `A` and measurable event `B`, `ℙ(A ∩ B) = ℙ(A | B) * ℙ(B)`. -/
theorem prob_inter_eq_cond_mul {A B : Set Ω} (hB : MeasurableSet B) :
    μ (A ∩ B) = μ[A | B] * μ B := by
  rw [Set.inter_comm, ProbabilityTheory.cond_mul_eq_inter hB]

/-- **Law of Total Probability (Binary Partition)** (Wasserman, Theorem 1.16):
For any measurable event `B` and event `A`,
`ℙ(A) = ℙ(A | B) * ℙ(B) + ℙ(A | Bᶜ) * ℙ(Bᶜ)`. -/
theorem law_of_total_probability_two {A B : Set Ω} (hB : MeasurableSet B) :
    μ A = μ[A | B] * μ B + μ[A | Bᶜ] * μ Bᶜ := by
  exact (ProbabilityTheory.cond_add_cond_compl_eq (t := A) hB μ).symm

/-- **Law of Total Probability (Countable Partition)** (Wasserman, Theorem 1.16):
If `{B i}` is a countable measurable pairwise disjoint partition of `Set.univ`,
then for any event `A`, `ℙ(A) = ∑' i, ℙ(A | B i) * ℙ(B i)`.
Bridged to `TauCeti.Probability.ConditionalProbability`'s
`ProbabilityTheory.sum_meas_smul_cond_fiber_of_countable`. -/
theorem law_of_total_probability_countable {ι : Type*} [Countable ι]
    {A : Set Ω} {B : ι → Set Ω} (hBm : ∀ i, MeasurableSet (B i))
    (hBd : Pairwise fun i j ↦ Disjoint (B i) (B j)) (hBu : (⋃ i, B i) = Set.univ) :
    μ A = ∑' i, μ[A | B i] * μ (B i) := by
  let _ : MeasurableSpace ι := ⊤
  have _ : MeasurableSingletonClass ι := ⟨fun _ ↦ trivial⟩
  let f : Ω → ι := fun ω ↦ Classical.choose (Set.mem_iUnion.1 (hBu ▸ Set.mem_univ ω))
  have hf_mem (ω : Ω) : ω ∈ B (f ω) :=
    Classical.choose_spec (Set.mem_iUnion.1 (hBu ▸ Set.mem_univ ω))
  have hfib : ∀ i, f ⁻¹' {i} = B i := by
    intro i
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    refine ⟨fun h ↦ h ▸ hf_mem ω, fun hω ↦ ?_⟩
    by_contra hne
    exact (hBd hne).le_bot ⟨hf_mem ω, hω⟩
  have hf : Measurable f := by
    intro t _
    have hpre : f ⁻¹' t = ⋃ i ∈ t, B i := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_iUnion]
      refine ⟨fun h ↦ ⟨f ω, h, hf_mem ω⟩, fun ⟨i, hi, hω⟩ ↦ ?_⟩
      have hfi : f ω = i := (hfib i).symm.subset hω
      exact hfi ▸ hi
    rw [hpre]
    exact MeasurableSet.biUnion t.to_countable fun i _ ↦ hBm i
  have hsum := ProbabilityTheory.sum_meas_smul_cond_fiber_of_countable hf μ
  calc μ A
      = (Measure.sum fun i ↦ μ (f ⁻¹' {i}) • μ[|f ⁻¹' {i}]) A :=
        congrArg (fun ν ↦ ν A) hsum.symm
    _ = ∑' i, (μ (f ⁻¹' {i}) • μ[|f ⁻¹' {i}]) A := Measure.sum_apply_of_countable _ A
    _ = ∑' i, μ[A | B i] * μ (B i) := by
        simp_rw [_root_.smul_apply, smul_eq_mul, hfib, mul_comm]

/-- **Law of Total Probability (Finite Partition)** (Wasserman, Theorem 1.16):
If `{B i | i ∈ s}` is a finite measurable pairwise disjoint partition of `Set.univ`,
then for any event `A`, `ℙ(A) = ∑ i ∈ s, ℙ(A | B i) * ℙ(B i)`. -/
theorem law_of_total_probability_finset {ι : Type*} {s : Finset ι} {A : Set Ω}
    {B : ι → Set Ω} (hBm : ∀ i ∈ s, MeasurableSet (B i))
    (hBd : (s : Set ι).PairwiseDisjoint B) (hBu : (⋃ i ∈ s, B i) = Set.univ) :
    μ A = ∑ i ∈ s, μ[A | B i] * μ (B i) := by
  have hBu' : (⋃ i : s, B i.val) = Set.univ := by
    rw [← hBu]
    ext ω
    simp
  have h := law_of_total_probability_countable (μ := μ) (A := A) (B := fun i : s ↦ B i.val)
    (fun i ↦ hBm i.val i.property)
    (fun i j hij ↦ hBd i.property j.property (Subtype.coe_ne_coe.mpr hij)) hBu'
  rw [h, tsum_fintype]
  exact Finset.sum_coe_sort s (fun i ↦ μ[A | B i] * μ (B i))

/-- **Bayes' Theorem** (Wasserman, Theorem 1.17):
For measurable events `A` and `B`,
`ℙ(B | A) = ℙ(A | B) * ℙ(B) / ℙ(A)`.

When `μ A = 0`, both `μ[B | A] = 0` and `μ[A | B] = 0` (since `μ (A ∩ B) ≤ μ A = 0`),
so both sides reduce to `0` via `0 / 0 = 0` in `ℝ≥0∞` (whereas `a / 0 = ∞` for `a ≠ 0`). -/
theorem bayes_theorem {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    μ[B | A] = μ[A | B] * μ B / μ A := by
  rw [ProbabilityTheory.cond_eq_inv_mul_cond_mul hA hB μ, ENNReal.div_eq_inv_mul, mul_assoc]

/-- **Bayes' Theorem (Finite Partition)** (Wasserman, Theorem 1.17):
If `{B i | i ∈ s}` is a finite measurable pairwise disjoint partition of `Set.univ`,
`j ∈ s`, and `A` is measurable, then
`ℙ(B j | A) = ℙ(A | B j) * ℙ(B j) / ∑ i ∈ s, ℙ(A | B i) * ℙ(B i)`.

Under Mathlib's `ℝ≥0∞` totalization, when `μ A = 0`, both sides reduce to `0`
via `0 / 0 = 0`. -/
theorem bayes_theorem_finset {ι : Type*} {s : Finset ι} {A : Set Ω} {B : ι → Set Ω}
    {j : ι} (hj : j ∈ s) (hA : MeasurableSet A)
    (hBm : ∀ i ∈ s, MeasurableSet (B i))
    (hBd : (s : Set ι).PairwiseDisjoint B) (hBu : (⋃ i ∈ s, B i) = Set.univ) :
    μ[B j | A] = μ[A | B j] * μ (B j) / ∑ i ∈ s, μ[A | B i] * μ (B i) := by
  rw [← law_of_total_probability_finset hBm hBd hBu]
  exact bayes_theorem hA (hBm j hj)

end ConditionalAndBayes

section BorelCantelli

omit [IsProbabilityMeasure μ] in
/-- **First Borel–Cantelli Lemma**:
If `∑' n, ℙ(A n) < ∞`, then `ℙ(limsup A atTop) = 0`. -/
theorem prob_limsup_eq_zero_of_tsum_lt_top {A : ℕ → Set Ω}
    (h : (∑' n, μ (A n)) < ∞) :
    μ (limsup A atTop) = 0 :=
  measure_limsup_atTop_eq_zero h.ne

end BorelCantelli

end AllOfStatistics.Ch01
