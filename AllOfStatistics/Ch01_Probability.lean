/-
Copyright (c) 2026 All of Statistics Formalization Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: All of Statistics Formalization Contributors
-/
module

public import Mathlib.Probability.ConditionalProbability

/-!
# Chapter 1: Probability

Formalization of foundational results from Chapter 1 of Larry Wasserman's
*All of Statistics: A Concise Course in Statistical Inference*.

In Mathlib, a probability space `(Ω, ℱ, ℙ)` is represented by:
- a type `Ω` equipped with a `MeasurableSpace Ω` (the σ-algebra `ℱ`),
- a `Measure Ω` named `μ` (or `ℙ`),
- a typeclass instance `[IsProbabilityMeasure μ]` asserting `μ Set.univ = 1`.

Notice that probabilities in Mathlib take values in `ℝ≥0∞` (the extended
non-negative reals `ENNReal`). Conditional probability is written `μ[A | B]`
using `open scoped ProbabilityTheory`.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal ProbabilityTheory

namespace AllOfStatistics.Ch01

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Complement Rule** (Wasserman, Lemma 1.6):
For any measurable event `A`, `ℙ(Aᶜ) = 1 - ℙ(A)`. -/
theorem prob_compl {A : Set Ω} (hA : MeasurableSet A) :
    μ Aᶜ = 1 - μ A := by
  simpa using MeasureTheory.prob_compl_eq_one_sub hA

/-- **Law of Total Probability (Binary Partition)** (Wasserman, Theorem 1.13):
For any measurable event `B` and event `A`,
`ℙ(A) = ℙ(A | B) * ℙ(B) + ℙ(A | Bᶜ) * ℙ(Bᶜ)`. -/
theorem law_of_total_probability_two {A B : Set Ω} (hB : MeasurableSet B) :
    μ A = μ[A | B] * μ B + μ[A | Bᶜ] * μ Bᶜ := by
  exact (ProbabilityTheory.cond_add_cond_compl_eq (t := A) hB μ).symm

/-- **Bayes' Theorem** (Wasserman, Theorem 1.14):
For measurable events `A` and `B`,
`ℙ(B | A) = ℙ(A | B) * ℙ(B) / ℙ(A)`.

When `μ A = 0`, both `μ[B | A] = 0` and `μ[A | B] = 0` (since `μ (A ∩ B) ≤ μ A = 0`),
so both sides reduce to `0` via `0 / 0 = 0` in `ℝ≥0∞` (whereas `a / 0 = ∞` for `a ≠ 0`). -/
theorem bayes_theorem {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    μ[B | A] = μ[A | B] * μ B / μ A := by
  rw [ProbabilityTheory.cond_eq_inv_mul_cond_mul hA hB μ, ENNReal.div_eq_inv_mul, mul_assoc]

end AllOfStatistics.Ch01
