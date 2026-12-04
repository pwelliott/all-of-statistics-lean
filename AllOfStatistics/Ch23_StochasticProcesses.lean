/-
Copyright (c) 2026 All of Statistics Formalization Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: All of Statistics Formalization Contributors
-/
module

public import AllOfStatistics.Ch05_Convergence
public import AllOfStatistics.Ch06_Models
public import TauCeti.Probability.CentralLimitTheorem.McLeish
public import TauCeti.Probability.Distributions.Poisson.Basic
public import TauCeti.Probability.Kernel.Invariance
public import TauCeti.Probability.Kernel.PMF
public import TauCeti.Probability.Kernel.Reachability
public import TauCeti.Probability.MarkovChain.Classification
public import TauCeti.Probability.MarkovChain.Convergence
public import TauCeti.Probability.MarkovChain.Equilibrium
public import TauCeti.Probability.MarkovChain.Invariant
public import TauCeti.Probability.MarkovChain.MarkovProperty
public import TauCeti.Probability.MarkovChain.Occupation
public import TauCeti.Probability.MarkovChain.Period
public import TauCeti.Probability.MarkovChain.Recurrence
public import TauCeti.Probability.MarkovChain.Stationary
public import TauCeti.Probability.Martingale.Difference.Array
public import TauCeti.Probability.PointProcess.Poisson.Basic
public import TauCeti.Probability.Process.MarkovChain
public import TauCeti.Probability.Renewal.Exponential.Basic
public import TauCeti.Probability.Renewal.Exponential.Poisson
public import TauCeti.Probability.Renewal.Exponential.Process
public import TauCeti.Probability.Renewal.Restart.Exponential

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.StrongLaw
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Poisson.SmallRate
import TauCeti.Probability.GeneratingFunction
import TauCeti.Probability.Kernel.ClosedClass.Basic
import TauCeti.Probability.MarkovChain.ClosedClass
import TauCeti.Probability.MarkovChain.EntranceLimits
import TauCeti.Probability.PointProcess.Poisson.Temporal
import TauCeti.Probability.Process.Excursion.MarkovChain
import TauCeti.Probability.Process.Poisson.Microscopic

/-!
# Chapter 23: Stochastic Processes

Core definitions and theorems for discrete-time Markov chains and Poisson processes from
Chapter 23 of Larry Wasserman's *All of Statistics*:

* Markov property, `n`-step transitions, Chapman–Kolmogorov equations, and marginal evolution
  (Wasserman, Definitions 23.5–23.6, Theorem 23.9, and Lemma 23.10).
* Accessibility, communication equivalence classes, irreducibility, recurrence vs. transience,
  state-space decomposition, finite-chain positive recurrence, and periodicity
  (Wasserman, Definitions 23.11, 23.14; Theorems 23.12, 23.15–23.17; Lemmas 23.19–23.21).
* Ergodic chains, stationary distributions, detailed balance, total-variation / pointwise limiting
  convergence, and the ergodic theorem for bounded functionals
  (Wasserman, Definitions 23.22–23.24 and Theorems 23.25–23.26).
* Transition-matrix maximum likelihood estimation: algebraic optimality, martingale difference
  arrays, strong and weak consistency, and asymptotic Normality + studentized form via McLeish's
  martingale CLT (Wasserman, Theorem 23.31).
* Homogeneous and inhomogeneous Poisson processes: independent Poisson increments, integrated
  intensity mean/variance, Gamma waiting times, and exponential sojourn times
  (Wasserman, Definitions 23.32, 23.34 and Theorems 23.33, 23.35).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace AllOfStatistics.Ch23

section MarkovChainFoundations

/-- **Markov Property for Bounded/Integrable Future Paths** (Wasserman, Definition 23.5):
conditional on the history `X 0, …, X n`, the conditional expectation of any integrable
function of the shifted future path depends only on `X n`. -/
theorem markov_property_condExp {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {ν : Measure α} [IsFiniteMeasure ν]
    {κ : Kernel α α} [IsMarkovKernel κ] (n : ℕ) {f : (ℕ → α) → E}
    (hf : Integrable f (markovChainLaw ((κ ^ n : Kernel α α) ∘ₘ ν) κ)) :
    (markovChainLaw ν κ)[fun x ↦ f ((shift α)^[n] x) | Filtration.piLE n] =ᵐ[markovChainLaw ν κ]
      fun x ↦ ∫ y, f y ∂markovChainLaw (Measure.dirac (x n)) κ :=
  Measure.condExp_shift_iterate_markovChainLaw ν κ n hf

/-- **Markov Property for Future-State Events** (Wasserman, Definition 23.5):
for any measurable history event `B` up to time `n` and measurable target set `C`,
`ℙ(B ∩ {X (n + k) ∈ C}) = ∫_B (κ ^ k) (X n) C`. -/
theorem markov_property_event {α : Type*} [MeasurableSpace α] {ν : Measure α} [SFinite ν]
    {κ : Kernel α α} [IsMarkovKernel κ] (n k : ℕ)
    {B : Set (ℕ → α)} (hB : MeasurableSet[Filtration.piLE n] B)
    {C : Set α} (hC : MeasurableSet C) :
    markovChainLaw ν κ (B ∩ (fun x ↦ x (n + k)) ⁻¹' C) =
      ∫⁻ x in B, (κ ^ k) (x n) C ∂markovChainLaw ν κ :=
  Measure.markovChainLaw_inter_preimage_eval_add ν κ n k hB hC

/-- **Markov Chain with Transition Kernel `κ`** (Wasserman, Definition 23.5):
a process `X : ℕ → Ω → α` on a probability space `(Ω, P)` is a time-homogeneous Markov chain
with transition kernel `κ` when each coordinate `X n` is measurable and, for every `n`, every
measurable history event `A` of `(X 0, …, X n)`, and every measurable future set `C`,
`P((X 0, …, X n) ∈ A, X (n + 1) ∈ C) = ∫⁻ ω in {(X 0, …, X n) ∈ A}, κ (X n ω) C ∂P`. -/
def IsMarkovChain {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (P : Measure Ω) (X : ℕ → Ω → α) (κ : Kernel α α) : Prop :=
  IsProbabilityMeasure P ∧ (∀ n : ℕ, Measurable (X n)) ∧
    ∀ (n : ℕ) {A : Set (Fin (n + 1) → α)} {C : Set α},
      MeasurableSet A → MeasurableSet C →
        P ((fun ω (i : Fin (n + 1)) ↦ X i ω) ⁻¹' A ∩ X (n + 1) ⁻¹' C) =
          ∫⁻ ω in (fun ω (i : Fin (n + 1)) ↦ X i ω) ⁻¹' A, κ (X n ω) C ∂P

/-- An arbitrary process `X : ℕ → Ω → α` on a probability space `(Ω, P)` satisfies
`IsMarkovChain P X κ` if and only if its full path has law `markovChainLaw (P.map (X 0)) κ`
(Wasserman, Definition 23.5). -/
theorem isMarkovChain_iff_hasLaw_markovChainLaw {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {P : Measure Ω} (hP : IsProbabilityMeasure P) {X : ℕ → Ω → α}
    (hX : ∀ n : ℕ, Measurable (X n)) (κ : Kernel α α) [IsMarkovKernel κ] :
    IsMarkovChain P X κ ↔
      HasLaw (fun ω n ↦ X n ω) (markovChainLaw (P.map (X 0)) κ) P := by
  have hXa : ∀ n : ℕ, AEMeasurable (X n) P := fun n ↦ (hX n).aemeasurable
  have : IsProbabilityMeasure (P.map (X 0)) :=
    ⟨by rw [Measure.map_apply (hX 0) .univ]; simp⟩
  rw [hasLaw_markovChainLaw_iff (P.map (X 0)) κ hXa]
  refine ⟨fun hmc ↦ ⟨rfl, fun n ↦ ?_⟩, fun ⟨_, hstep⟩ ↦ ⟨hP, hX, fun n {A C} hA hC ↦ ?_⟩⟩
  · have hpair : Measurable fun ω ↦ ((fun i : Fin (n + 1) ↦ X i ω), X (n + 1) ω) :=
      (measurable_pi_iff.2 fun i : Fin (n + 1) ↦ hX i.val).prodMk (hX (n + 1))
    have : IsFiniteMeasure (P.map fun ω ↦ ((fun i : Fin (n + 1) ↦ X i ω), X (n + 1) ω)) :=
      Measure.isFiniteMeasure_map _ _
    refine Measure.ext_prod fun {A C} hA hC ↦ ?_
    have hpre : (fun ω ↦ ((fun i : Fin (n + 1) ↦ X i ω), X (n + 1) ω)) ⁻¹' (A ×ˢ C) =
        (fun ω (i : Fin (n + 1)) ↦ X i ω) ⁻¹' A ∩ X (n + 1) ⁻¹' C :=
      (Set.mk_preimage_prod _ _).symm
    rw [Measure.map_apply hpair (hA.prod hC), hpre, hmc.2.2 n hA hC,
      prefixLaw_compProd_apply_prod κ hX n hA hC]
  · have hpair : Measurable fun ω ↦ ((fun i : Fin (n + 1) ↦ X i ω), X (n + 1) ω) :=
      (measurable_pi_iff.2 fun i : Fin (n + 1) ↦ hX i.val).prodMk (hX (n + 1))
    have hpre : (fun ω (i : Fin (n + 1)) ↦ X i ω) ⁻¹' A ∩ X (n + 1) ⁻¹' C =
        (fun ω ↦ ((fun i : Fin (n + 1) ↦ X i ω), X (n + 1) ω)) ⁻¹' (A ×ˢ C) :=
      Set.mk_preimage_prod _ _
    rw [hpre, ← Measure.map_apply hpair (hA.prod hC), hstep n,
      prefixLaw_compProd_apply_prod κ hX n hA hC]

/-- Any process whose path has law `markovChainLaw ν κ` on a probability space is a Markov chain
in the sense of `IsMarkovChain` (Wasserman, Definition 23.5). -/
theorem isMarkovChain_of_hasLaw {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} (hP : IsProbabilityMeasure P) {X : ℕ → Ω → α}
    (hX : ∀ n : ℕ, Measurable (X n)) {ν : Measure α} [IsFiniteMeasure ν] {κ : Kernel α α}
    [IsMarkovKernel κ] (hlaw : HasLaw (fun ω n ↦ X n ω) (markovChainLaw ν κ) P) :
    IsMarkovChain P X κ := by
  have h0 : P.map (X 0) = ν := by
    have hp : P.map (X 0) = (markovChainLaw ν κ).map (fun w : ℕ → α ↦ w 0) := by
      rw [← hlaw.map_eq, AEMeasurable.map_map_of_aemeasurable
        (measurable_pi_apply 0).aemeasurable hlaw.aemeasurable]
      rfl
    exact hp.trans (markovChainLaw_map_eval_zero ν κ)
  exact (isMarkovChain_iff_hasLaw_markovChainLaw hP hX κ).mpr (h0 ▸ hlaw)

/-- The canonical coordinate process on `markovChainLaw ν κ` satisfies `IsMarkovChain`. -/
theorem isMarkovChain_coord {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] (κ : Kernel α α) [IsMarkovKernel κ] :
    IsMarkovChain (markovChainLaw ν κ) (fun n ω ↦ ω n) κ :=
  isMarkovChain_of_hasLaw inferInstance measurable_pi_apply
    ⟨measurable_id.aemeasurable, Measure.map_id⟩

/-- **Finite-Path Product Characterization of Markov Chains** (Wasserman, Definition 23.5):
on a countable discrete state space, an arbitrary process `X` on `(Ω, P)` is a Markov chain with
kernel `κ` if and only if all finite cylinder probabilities factor as
`P(X_0 = w_0, …, X_n = w_n) = P(X_0 = w_0) * ∏_{i < n} κ(w_i, {w_{i+1}})`. -/
theorem isMarkovChain_iff_finite_path_product {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    {P : Measure Ω} (hP : IsProbabilityMeasure P) {X : ℕ → Ω → α}
    (hX : ∀ n : ℕ, Measurable (X n)) (κ : Kernel α α) [IsMarkovKernel κ] :
    IsMarkovChain P X κ ↔
      ∀ (n : ℕ) (w : Fin (n + 1) → α),
        P {ω | ∀ i : Fin (n + 1), X i.val ω = w i} =
          P (X 0 ⁻¹' {w 0}) * ∏ i : Fin n, κ (w i.castSucc) {w i.succ} := by
  have hXa : ∀ n : ℕ, AEMeasurable (X n) P := fun n ↦ (hX n).aemeasurable
  have : IsProbabilityMeasure (P.map (X 0)) :=
    ⟨by rw [Measure.map_apply (hX 0) .univ]; simp⟩
  rw [isMarkovChain_iff_hasLaw_markovChainLaw hP hX κ,
    hasLaw_markovChainLaw_iff_prefixLaw_singleton (P.map (X 0)) κ hXa]
  refine forall₂_congr fun n w ↦ ?_
  rw [prefixLaw_singleton_eq_measure (fun i ↦ hXa i.val) w,
    Measure.map_apply (hX 0) (measurableSet_singleton (w 0))]

/-- **`k`-Step Markov Property for Arbitrary Processes** (Wasserman, Definition 23.5):
for any `IsMarkovChain P X κ`, any event `B` measurable with respect to `(X 0, …, X n)`, and any
measurable target set `C`, `P(B ∩ {X (n + k) ∈ C}) = ∫⁻ ω in B, (κ ^ k) (X n ω) C ∂P`. -/
theorem IsMarkovChain.markov_property_event {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {P : Measure Ω} {X : ℕ → Ω → α} {κ : Kernel α α} [IsMarkovKernel κ]
    (hX : IsMarkovChain P X κ) (n k : ℕ)
    {B : Set Ω}
    (hB : MeasurableSet[MeasurableSpace.comap
      (fun ω (i : Fin (n + 1)) ↦ X i.val ω) inferInstance] B)
    {C : Set α} (hC : MeasurableSet C) :
    P (B ∩ X (n + k) ⁻¹' C) = ∫⁻ ω in B, (κ ^ k) (X n ω) C ∂P := by
  obtain ⟨A, hA, rfl⟩ := hB
  have hlaw : HasLaw (fun ω m ↦ X m ω) (markovChainLaw (P.map (X 0)) κ) P :=
    (isMarkovChain_iff_hasLaw_markovChainLaw hX.1 hX.2.1 κ).mp hX
  have : IsProbabilityMeasure (P.map (X 0)) :=
    ⟨by rw [Measure.map_apply (hX.2.1 0) .univ]; simp [hX.1.measure_univ]⟩
  have hpath : Measurable fun ω m ↦ X m ω := measurable_pi_iff.2 hX.2.1
  have hpre : Measurable fun x : ℕ → α ↦ fun i : Fin (n + 1) ↦ x i.val := by fun_prop
  have hB0 : MeasurableSet[Filtration.piLE n]
      ((fun x : ℕ → α ↦ fun i : Fin (n + 1) ↦ x i.val) ⁻¹' A) := by
    rw [Filtration.piLE_eq_comap_prefix]
    exact ⟨A, hA, rfl⟩
  have hset1 : (fun ω (i : Fin (n + 1)) ↦ X i.val ω) ⁻¹' A ∩ X (n + k) ⁻¹' C =
      (fun ω m ↦ X m ω) ⁻¹'
        (((fun x : ℕ → α ↦ fun i : Fin (n + 1) ↦ x i.val) ⁻¹' A) ∩
          (fun x : ℕ → α ↦ x (n + k)) ⁻¹' C) := rfl
  have hmeas_int : MeasurableSet
      (((fun x : ℕ → α ↦ fun i : Fin (n + 1) ↦ x i.val) ⁻¹' A) ∩
        (fun x : ℕ → α ↦ x (n + k)) ⁻¹' C) :=
    (hA.preimage hpre).inter (hC.preimage (measurable_pi_apply _))
  rw [hset1, ← Measure.map_apply hpath hmeas_int, hlaw.map_eq,
    MeasureTheory.Measure.markovChainLaw_inter_preimage_eval_add (P.map (X 0)) κ n k hB0 hC]
  have hkern : Measurable fun x : ℕ → α ↦ (κ ^ k) (x n) C :=
    ((κ ^ k).measurable_coe hC).comp (measurable_pi_apply n)
  rw [← hlaw.map_eq, setLIntegral_map (hA.preimage hpre) hkern hpath]
  rfl

/-- **Markov Property as Conditional Probabilities** (Wasserman, Definition 23.5):
on a countable discrete state space, conditioning `X (n + 1)` on the entire positive-probability
history `(X 0, …, X n) = w` yields `κ (w (Fin.last n)) {y}`, agreeing with conditioning solely on
`X n = w (Fin.last n)`. -/
theorem IsMarkovChain.condProb_history_eq_kernel {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    {P : Measure Ω} {X : ℕ → Ω → α} {κ : Kernel α α} [IsMarkovKernel κ]
    (hX : IsMarkovChain P X κ) (n : ℕ) (w : Fin (n + 1) → α) (y : α)
    (hpos : P {ω | ∀ i : Fin (n + 1), X i.val ω = w i} ≠ 0) :
    (P[|{ω | ∀ i : Fin (n + 1), X i.val ω = w i}]) (X (n + 1) ⁻¹' {y}) =
      κ (w (Fin.last n)) {y} := by
  have := hX.1
  let B : Set Ω := {ω | ∀ i : Fin (n + 1), X i.val ω = w i}
  have hB_eq : B = (fun ω (i : Fin (n + 1)) ↦ X i.val ω) ⁻¹' {w} := by
    ext ω; simp [B, funext_iff]
  have hBmeas : MeasurableSet B := by
    rw [hB_eq]
    exact (measurableSet_singleton w).preimage (measurable_pi_iff.2 fun i ↦ hX.2.1 i.val)
  rw [ProbabilityTheory.cond_apply hBmeas]
  have hstep := hX.2.2 n (measurableSet_singleton w) (measurableSet_singleton y)
  rw [← hB_eq] at hstep
  have hconst : ∫⁻ ω in B, κ (X n ω) {y} ∂P = P B * κ (w (Fin.last n)) {y} := by
    have hcon : Set.EqOn (fun ω ↦ κ (X n ω) {y}) (fun _ ↦ κ (w (Fin.last n)) {y}) B := by
      intro ω hω
      have hn : X n ω = w (Fin.last n) := by simpa using hω (Fin.last n)
      dsimp only
      rw [hn]
    rw [setLIntegral_congr_fun hBmeas hcon, setLIntegral_const, mul_comm]
  rw [hstep, hconst, ← mul_assoc, ENNReal.inv_mul_cancel hpos (measure_ne_top P B), one_mul]

/-- Conditioning `X (n + 1)` on the present state `X n = x` gives `κ x {y}` (matching
`IsMarkovChain.condProb_history_eq_kernel`). -/
theorem IsMarkovChain.condProb_state_eq_kernel {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    {P : Measure Ω} {X : ℕ → Ω → α} {κ : Kernel α α} [IsMarkovKernel κ]
    (hX : IsMarkovChain P X κ) (n : ℕ) (x y : α) (hpos : P (X n ⁻¹' {x}) ≠ 0) :
    (P[|X n ⁻¹' {x}]) (X (n + 1) ⁻¹' {y}) = κ x {y} := by
  have := hX.1
  let A : Set (Fin (n + 1) → α) := {u | u (Fin.last n) = x}
  have hAmeas : MeasurableSet A := (measurableSet_singleton x).preimage (measurable_pi_apply _)
  have hpre : (fun ω (i : Fin (n + 1)) ↦ X i.val ω) ⁻¹' A = X n ⁻¹' {x} := by
    ext ω; simp [A]
  have hBmeas : MeasurableSet (X n ⁻¹' {x}) := (measurableSet_singleton x).preimage (hX.2.1 n)
  rw [ProbabilityTheory.cond_apply hBmeas]
  have hstep := hX.2.2 n hAmeas (measurableSet_singleton y)
  rw [hpre] at hstep
  have hconst : ∫⁻ ω in X n ⁻¹' {x}, κ (X n ω) {y} ∂P = P (X n ⁻¹' {x}) * κ x {y} := by
    have hcon : Set.EqOn (fun ω ↦ κ (X n ω) {y}) (fun _ ↦ κ x {y}) (X n ⁻¹' {x}) := by
      intro ω hω
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hω
      dsimp only
      rw [hω]
    rw [setLIntegral_congr_fun hBmeas hcon, setLIntegral_const, mul_comm]
  rw [hstep, hconst, ← mul_assoc, ENNReal.inv_mul_cancel hpos (measure_ne_top P _), one_mul]

/-- **One-Step Transition Matrix Entry `p_{ij}`** (Wasserman, Definition 23.6):
real-valued transition probability from state `i` to state `j` under Markov kernel `κ`. -/
noncomputable def transitionProb {α : Type*} [MeasurableSpace α] (κ : Kernel α α)
    (i j : α) : ℝ :=
  (κ i).real {j}

/-- **`n`-Step Transition Probability `p_{ij}(n)`** (Wasserman, Section 23.2). -/
noncomputable def nStepTransitionProb {α : Type*} [MeasurableSpace α] (κ : Kernel α α)
    (n : ℕ) (i j : α) : ℝ :=
  ((κ ^ n) i).real {j}

/-- **General Chapman–Kolmogorov Equations** (Wasserman, Theorem 23.9):
`(κ ^ (m + n)) x s = ∫⁻ y, (κ ^ n) y s ∂((κ ^ m) x)` for every measurable set `s`. -/
theorem chapman_kolmogorov {α : Type*} [MeasurableSpace α] (κ : Kernel α α)
    (m n : ℕ) (x : α) {s : Set α} (hs : MeasurableSet s) :
    (κ ^ (m + n)) x s = ∫⁻ y, (κ ^ n) y s ∂((κ ^ m) x) := by
  rw [add_comm m n, pow_add, Kernel.mul_def, Kernel.comp_apply' _ _ _ hs]

/-- **Discrete Chapman–Kolmogorov Equations** (Wasserman, Theorem 23.9):
for countable discrete state spaces, `(κ ^ (m + n)) i {j} = ∑' k, (κ ^ m) i {k} * (κ ^ n) k {j}`. -/
theorem chapman_kolmogorov_discrete {α : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] (κ : Kernel α α) (m n : ℕ) (i j : α) :
    (κ ^ (m + n)) i {j} = ∑' k, (κ ^ m) i {k} * (κ ^ n) k {j} :=
  Kernel.pow_add_apply_singleton κ m n i j

/-- **Marginal Distribution Evolution `μ_n = μ_0 P^n`** (Wasserman, Lemma 23.10):
the time-`n` marginal of `markovChainLaw ν κ` equals `(κ ^ n) ∘ₘ ν`. -/
theorem marginal_distribution_eq {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsFiniteMeasure ν] (κ : Kernel α α) [IsMarkovKernel κ] (n : ℕ) :
    (markovChainLaw ν κ).map (fun w ↦ w n) = (κ ^ n) ∘ₘ ν :=
  Measure.markovChainLaw_map_eval ν κ n

/-- **Discrete Marginal Distribution Formula** (Wasserman, Lemma 23.10):
for countable discrete state spaces, `ℙ(X_n = j) = ∑' i, ν {i} * (κ ^ n) i {j}`. -/
theorem marginal_prob_discrete {α : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] (ν : Measure α) [IsFiniteMeasure ν] (κ : Kernel α α)
    [IsMarkovKernel κ] (n : ℕ) (j : α) :
    ((markovChainLaw ν κ).map (fun w ↦ w n)) {j} = ∑' i, ν {i} * (κ ^ n) i {j} := by
  rw [Measure.markovChainLaw_map_eval,
    Measure.bind_apply (measurableSet_singleton j) (κ ^ n).aemeasurable, lintegral_countable']
  exact tsum_congr fun i ↦ mul_comm _ _

end MarkovChainFoundations

section ClassificationAndDecomposition

/-- **Accessibility Relation `i → j`** (Wasserman, Definition 23.11). -/
abbrev Reaches {α : Type*} [MeasurableSpace α] (κ : Kernel α α) (i j : α) : Prop :=
  Kernel.Reaches κ i j

/-- **Communication Relation `i ↔ j`** (Wasserman, Definition 23.11). -/
abbrev Communicates {α : Type*} [MeasurableSpace α] (κ : Kernel α α) (i j : α) : Prop :=
  Kernel.Communicates κ i j

/-- **Communication Equivalence & Class Partition** (Wasserman, Theorem 23.12):
`↔` is an equivalence relation whose classes `{κ.communicatingClass x}` partition the state space
(either equal or disjoint), and a chain is irreducible iff all states communicate. -/
theorem communicates_equivalence {α : Type*} [MeasurableSpace α] (κ : Kernel α α) :
    Equivalence κ.Communicates :=
  Kernel.communicates_equivalence

/-- **Irreducibility Characterization via Communication** (Wasserman, Definition 23.11 &
Theorem 23.12). -/
theorem isIrreducible_iff_forall_communicates {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (κ : Kernel α α) :
    Kernel.IsIrreducible Measure.count κ ↔ ∀ x y : α, κ.Communicates x y :=
  Kernel.isIrreducible_count_iff_forall_communicates

/-- **Communicating Classes Form a Partition** (Wasserman, Theorem 23.12 (4)):
two communicating classes either coincide or are disjoint, and every state belongs to its own
class. -/
theorem communicatingClass_partition {α : Type*} [MeasurableSpace α] (κ : Kernel α α) :
    (∀ x, x ∈ κ.communicatingClass x) ∧
      (∀ x y, Disjoint (κ.communicatingClass x) (κ.communicatingClass y) ∨
        κ.communicatingClass x = κ.communicatingClass y) := by
  refine ⟨fun x ↦ Kernel.mem_communicatingClass_self x, fun x y ↦ ?_⟩
  by_cases hxy : κ.Communicates x y
  · right
    ext z
    simp only [Kernel.mem_communicatingClass_iff]
    exact ⟨fun hxz ↦ hxy.symm.trans hxz, fun hyz ↦ hxy.trans hyz⟩
  · left
    rw [Set.disjoint_left]
    intro z hxz hyz
    rw [Kernel.mem_communicatingClass_iff] at hxz hyz
    exact hxy (hxz.trans hyz.symm)

/-- **Series Criterion for Recurrence and Transience** (Wasserman, Definition 23.14 &
Theorem 23.15): on a space with measurable singletons, state `i` is recurrent iff
`∑' n, (κ ^ n) i {i} = ∞`, and transient iff `∑' n, (κ ^ n) i {i} < ∞`. -/
theorem recurrence_series_criterion {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (κ : Kernel α α) [IsMarkovKernel κ] (i : α) :
    (κ.IsRecurrent i ↔ ∑' n : ℕ, (κ ^ n) i {i} = ∞) ∧
      (κ.IsTransient i ↔ ∑' n : ℕ, (κ ^ n) i {i} < ∞) := by
  have hrec := Kernel.isRecurrent_iff_tsum_eq_top (κ := κ) (x := i)
  refine ⟨hrec, ?_⟩
  rw [Kernel.isTransient_iff, hrec, lt_top_iff_ne_top]

/-- **Facts About Recurrence** (Wasserman, Theorem 23.16):
(1) recurrence is a class property; (2) transience is a class property;
(3) every nonempty finite Markov chain has at least one recurrent state. -/
theorem recurrence_facts {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (κ : Kernel α α) [IsMarkovKernel κ] :
    (∀ {i j : α}, κ.Communicates i j → (κ.IsRecurrent i ↔ κ.IsRecurrent j)) ∧
      (∀ {i j : α}, κ.Communicates i j → (κ.IsTransient i ↔ κ.IsTransient j)) ∧
      (∀ [Finite α] [Nonempty α], ∃ y : α, κ.IsRecurrent y) :=
  ⟨fun h ↦ h.isRecurrent_iff, fun h ↦ h.isTransient_iff,
    fun {_} {_} ↦ Kernel.exists_isRecurrent⟩

/-- **Markov State-Space Decomposition Theorem** (Wasserman, Theorem 23.17):
every state is either transient or belongs to its own recurrent communicating class; distinct
communicating classes are disjoint; and every recurrent communicating class on a countable
space is closed, consists entirely of recurrent states, and has an irreducible Markov
restriction. -/
theorem decomposition_theorem {α : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] (κ : Kernel α α) [IsMarkovKernel κ] :
    (∀ x, κ.IsTransient x ∨ κ.IsRecurrent x) ∧
      (∀ x, κ.IsRecurrent x →
        κ.IsClosedSet (κ.communicatingClass x) ∧
          Kernel.IsIrreducible Measure.count
            (κ.subtype (κ.measurableSet_communicatingClass x)) ∧
          IsMarkovKernel (κ.subtype (κ.measurableSet_communicatingClass x)) ∧
          ∀ y ∈ κ.communicatingClass x, κ.IsRecurrent y) ∧
      (∀ x y, κ.IsRecurrent x → κ.IsRecurrent y →
        Disjoint (κ.communicatingClass x) (κ.communicatingClass y) ∨
          κ.communicatingClass x = κ.communicatingClass y) := by
  refine ⟨fun x ↦ ?_, fun x hx ↦ ?_, fun x y _ _ ↦ ?_⟩
  · by_cases hx : κ.IsRecurrent x
    · exact Or.inr hx
    · exact Or.inl (Kernel.isTransient_iff.mpr hx)
  · have hclosed := hx.isClosedSet_communicatingClass
    have hs := κ.measurableSet_communicatingClass x
    refine ⟨hclosed, hclosed.isIrreducible_subtype_communicatingClass hs,
      (Kernel.isMarkovKernel_subtype_iff_isClosedSet hs).mpr hclosed, fun y hy ↦ ?_⟩
    exact (Kernel.Communicates.isRecurrent_iff
      ((Kernel.mem_communicatingClass_iff x y).mp hy)).mp hx
  · exact (communicatingClass_partition κ).2 x y

/-- **Recurrence Trichotomy** (Wasserman, Section 23.2):
every state is transient, positive recurrent, or null recurrent. -/
theorem state_recurrence_trichotomy {α : Type*} [MeasurableSpace α] (κ : Kernel α α)
    [IsMarkovKernel κ] (x : α) :
    κ.IsTransient x ∨ κ.IsPositiveRecurrent x ∨ κ.IsNullRecurrent x :=
  κ.isTransient_or_isPositiveRecurrent_or_isNullRecurrent x

/-- **Null Recurrence Implies `p_{ij}(n) → 0` for Irreducible Aperiodic Chains**
(Wasserman, Lemma 23.19):
if `i` is null recurrent in an irreducible aperiodic chain, then `meanReturnTime j = ∞` and
`((κ ^ n) i).real {j} → 0` for all `j` (in particular `(κ ^ n) i {i} → 0`). -/
theorem tendsto_zero_of_isNullRecurrent {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (κ : Kernel α α) [IsMarkovKernel κ]
    [Kernel.IsIrreducible Measure.count κ] (hκ : κ.IsAperiodic)
    {i : α} (hi : κ.IsNullRecurrent i) (j : α) :
    Tendsto (fun n : ℕ ↦ ((κ ^ n) i).real {j}) atTop (𝓝 0) := by
  have hj : κ.IsNullRecurrent j := (Kernel.isNullRecurrent_iff_isNullRecurrent i j).mp hi
  have hlim := κ.tendsto_pow_comp_real_singleton_of_isAperiodic hκ (Measure.dirac i) j
  rw [hj.meanReturnTime_eq_top, ENNReal.inv_top, ENNReal.toReal_zero] at hlim
  refine hlim.congr fun n ↦ ?_
  simp [Measure.dirac_bind (κ ^ n).measurable]

/-- **Null Recurrence Implies `p_{ij}(n) → 0` Without Irreducibility or Aperiodicity**
(Wasserman, Lemma 23.19):
for any Markov chain on a countable discrete state space, if state `i` is null recurrent
(of any period `d ≥ 1`, reducible or irreducible), then `((κ ^ n) i).real {j} → 0` as `n → ∞`
for every state `j`. -/
theorem tendsto_zero_of_isNullRecurrent_general {α : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] (κ : Kernel α α) [IsMarkovKernel κ] {i : α}
    (hi : κ.IsNullRecurrent i) (j : α) :
    Tendsto (fun n : ℕ ↦ ((κ ^ n) i).real {j}) atTop (𝓝 0) := by
  classical
  let C : Set α := κ.communicatingClass i
  have hs : MeasurableSet C := κ.measurableSet_communicatingClass i
  have hclosed : κ.IsClosedSet C := hi.isRecurrent.isClosedSet_communicatingClass
  by_cases hj : j ∈ C
  · let κC : Kernel C C := κ.subtype hs
    have hκC_mk : IsMarkovKernel κC :=
      (Kernel.isMarkovKernel_subtype_iff_isClosedSet hs).mpr hclosed
    have hκC_irr : Kernel.IsIrreducible Measure.count κC :=
      hclosed.isIrreducible_subtype_communicatingClass hs
    let x₀ : C := ⟨i, κ.mem_communicatingClass_self i⟩
    let y : C := ⟨j, hj⟩
    have hx₀_null : κC.IsNullRecurrent x₀ := (Kernel.isNullRecurrent_subtype_iff hs x₀).mpr hi
    have hd_pos : 0 < κC.period x₀ := hx₀_null.isRecurrent.period_pos
    let d : ℕ := κC.period x₀
    let K : Kernel C C := κC ^ d
    let C₀ : Set C := {z : C | ∃ m : ℕ, 0 < (κC ^ (m * d)) x₀ {z}}
    have hC₀_meas : MeasurableSet C₀ := (Set.to_countable C₀).measurableSet
    have hx₀_mem : x₀ ∈ C₀ := ⟨0, by simp [Kernel.one_apply]⟩
    have hK_closed : K.IsClosedSet C₀ := by
      rw [Kernel.isClosedSet_def]
      intro z hz
      rw [measure_null_iff_singleton (Set.to_countable C₀ᶜ)]
      intro w hw
      by_contra hne
      obtain ⟨m, hm⟩ := hz
      have hwC₀ : w ∈ C₀ := ⟨m + 1, by
        rw [add_mul, one_mul]
        exact Kernel.pow_add_apply_pos hm (pos_iff_ne_zero.mpr hne)⟩
      exact hw hwC₀
    let K₀ : Kernel C₀ C₀ := K.subtype hC₀_meas
    have hK₀_mk : IsMarkovKernel K₀ :=
      (Kernel.isMarkovKernel_subtype_iff_isClosedSet hC₀_meas).mpr hK_closed
    have hK₀_pow (m : ℕ) (u v : C₀) :
        (K₀ ^ m) u {v} = (κC ^ (m * d)) u.val {v.val} := by
      rw [Kernel.subtype_pow_apply K hC₀_meas hK_closed m u {v}, Set.image_singleton]
      simp only [K, ← pow_mul, mul_comm d m]
    have hK₀_irr : Kernel.IsIrreducible Measure.count K₀ := by
      rw [Kernel.isIrreducible_count_iff_forall_reaches]
      intro u v
      obtain ⟨m₁, hm₁⟩ := u.property
      obtain ⟨m₂, hm₂⟩ := v.property
      obtain ⟨a, ha⟩ := (Kernel.reaches_def u.val x₀).mp
        ((Kernel.isIrreducible_count_iff_forall_reaches.mp hκC_irr) u.val x₀)
      have hround : 0 < (κC ^ (m₁ * d + a)) x₀ {x₀} := Kernel.pow_add_apply_pos hm₁ ha
      have hd_add : d ∣ m₁ * d + a := by
        rcases Nat.eq_zero_or_pos (m₁ * d + a) with h0 | hpos
        · simp [h0]
        · exact Kernel.period_dvd_of_mem_returnLengths (Kernel.mem_returnLengths.mpr ⟨hpos, hround⟩)
      have hd_a : d ∣ a := (Nat.dvd_add_right (dvd_mul_left d m₁)).mp hd_add
      obtain ⟨q, rfl⟩ := hd_a
      refine (Kernel.reaches_def u v).mpr ⟨q + m₂, ?_⟩
      rw [hK₀_pow, add_mul, mul_comm q d]
      exact Kernel.pow_add_apply_pos ha hm₂
    let x₀' : C₀ := ⟨x₀, hx₀_mem⟩
    have hK₀_ap : K₀.IsAperiodic := by
      rw [Kernel.isAperiodic_iff_period_eq_one x₀']
      have hev := Kernel.eventually_pos_pow_period_mul_apply_singleton κC x₀
      rw [eventually_atTop] at hev
      obtain ⟨N, hN⟩ := hev
      let k : ℕ := max N 1
      have hk1 : k ∈ K₀.returnLengths x₀' := Kernel.mem_returnLengths.mpr ⟨by omega, by
        rw [hK₀_pow, mul_comm k d]
        exact hN k (le_max_left _ _)⟩
      have hk2 : k + 1 ∈ K₀.returnLengths x₀' := Kernel.mem_returnLengths.mpr ⟨by omega, by
        rw [hK₀_pow, mul_comm (k + 1) d]
        exact hN (k + 1) (le_trans (le_max_left _ _) (Nat.le_succ _))⟩
      have h1 := Kernel.period_dvd_of_mem_returnLengths hk1
      have h2 := Kernel.period_dvd_of_mem_returnLengths hk2
      exact Nat.dvd_one.mp ((Nat.dvd_add_iff_right h1).mpr h2)
    have hno_inv : ¬ ∃ π₀ : Measure C₀, IsProbabilityMeasure π₀ ∧ K₀.Invariant π₀ := by
      rintro ⟨π₀, hprob₀, hinv₀⟩
      let μ₀ : Measure C := π₀.map Subtype.val
      have hμ₀_prob : IsProbabilityMeasure μ₀ :=
        ⟨by rw [Measure.map_apply measurable_subtypeVal .univ]; simp [hprob₀.measure_univ]⟩
      have hμ₀_inv : K.Invariant μ₀ := by
        ext s hs
        rw [Measure.bind_apply hs K.aemeasurable,
          lintegral_map (K.measurable_coe hs) measurable_subtypeVal,
          Measure.map_apply measurable_subtypeVal hs]
        have hmap := Kernel.map_subtype K hC₀_meas hK_closed
        have hcon : (fun z : C₀ ↦ K z.val s) = fun z : C₀ ↦ K₀ z (Subtype.val ⁻¹' s) := by
          funext z
          have hz := congrArg (fun η : Kernel C₀ C ↦ η z s) hmap
          simpa only [Kernel.map_apply' _ measurable_subtypeVal _ hs,
            Kernel.comap_apply] using hz.symm
        rw [hcon, ← Measure.bind_apply (hs.preimage measurable_subtypeVal) K₀.aemeasurable, hinv₀]
      let νr (r : ℕ) : Measure C := (κC ^ r : Kernel C C) ∘ₘ μ₀
      let π : Measure C := (d : ℝ≥0∞)⁻¹ • Measure.sum fun r : Fin d ↦ νr r.val
      have hπ_prob : IsProbabilityMeasure π := by
        refine ⟨?_⟩
        rw [smul_apply, Measure.sum_apply _ .univ, smul_eq_mul, tsum_fintype]
        simp only [νr, measure_univ, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
        exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hd_pos.ne') (ENNReal.natCast_ne_top d)
      have hπ_inv : κC.Invariant π := by
        ext s hs
        rw [Measure.bind_apply hs κC.aemeasurable, lintegral_smul_measure,
          smul_apply, Measure.sum_apply _ hs, smul_eq_mul, smul_eq_mul]
        congr 1
        rw [lintegral_sum_measure, tsum_fintype, tsum_fintype]
        have hstep (r : Fin d) : ∫⁻ z, κC z s ∂(νr r.val) = νr (r.val + 1) s := by
          rw [← Measure.bind_apply hs κC.aemeasurable]
          change (κC ∘ₘ ((κC ^ r.val : Kernel C C) ∘ₘ μ₀)) s =
            ((κC ^ (r.val + 1) : Kernel C C) ∘ₘ μ₀) s
          rw [Measure.comp_assoc, ← Kernel.mul_def, pow_succ']
        simp_rw [hstep]
        rw [Fin.sum_univ_eq_sum_range (fun n ↦ νr (n + 1) s),
          Fin.sum_univ_eq_sum_range (fun n ↦ νr n s)]
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hd_pos.ne'
        have hd_m : d = m + 1 := hm
        rw [hd_m, Finset.sum_range_succ, add_comm, Finset.sum_range_succ']
        have h0s : νr 0 s = μ₀ s := by
          simp only [νr, pow_zero]
          rw [Measure.bind_apply hs (Kernel.aemeasurable (1 : Kernel C C))]
          simp [Kernel.one_apply, hs]
        have hwrap : νr (m + 1) s = νr 0 s := by
          rw [← hd_m, h0s]
          exact congrArg (fun ρ : Measure C ↦ ρ s) hμ₀_inv
        rw [hwrap, add_comm]
      exact hx₀_null.not_isPositiveRecurrent (hπ_inv.isPositiveRecurrent x₀)
    have hK₀_zero : Tendsto (fun m : ℕ ↦ ((K₀ ^ m) x₀').real {x₀'}) atTop (𝓝 0) := by
      have hlim := Kernel.tendsto_pow_comp_apply_singleton_of_not_exists_invariant
        K₀ hK₀_ap hno_inv (Measure.dirac x₀') x₀'
      have hreal := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim
      rw [ENNReal.toReal_zero] at hreal
      refine hreal.congr fun m ↦ ?_
      simp [measureReal_def, Measure.dirac_bind (K₀ ^ m).measurable]
    obtain ⟨b, hb⟩ := (Kernel.reaches_def y x₀).mp
      ((Kernel.isIrreducible_count_iff_forall_reaches.mp hκC_irr) y x₀)
    let c : ℝ := ((κC ^ b) y).real {x₀}
    have hc_pos : 0 < c := ENNReal.toReal_pos hb.ne' (measure_ne_top _ _)
    have hres (r : Fin d) :
        Tendsto (fun m : ℕ ↦ ((κC ^ (m * d + r.val)) x₀).real {y}) atTop (𝓝 0) := by
      by_cases hex : ∃ m₀ : ℕ, 0 < (κC ^ (m₀ * d + r.val)) x₀ {y}
      · obtain ⟨m₀, hm₀⟩ := hex
        have hround : 0 < (κC ^ (m₀ * d + r.val + b)) x₀ {x₀} :=
          Kernel.pow_add_apply_pos hm₀ hb
        have hd_add : d ∣ m₀ * d + r.val + b := by
          rcases Nat.eq_zero_or_pos (m₀ * d + r.val + b) with h0 | hpos
          · simp [h0]
          · exact Kernel.period_dvd_of_mem_returnLengths
              (Kernel.mem_returnLengths.mpr ⟨hpos, hround⟩)
        have hd_rb : d ∣ r.val + b := by
          rw [add_assoc] at hd_add
          exact (Nat.dvd_add_right (dvd_mul_left d m₀)).mp hd_add
        obtain ⟨q, hq⟩ := hd_rb
        have hbound (m : ℕ) :
            ((κC ^ (m * d + r.val)) x₀).real {y} ≤ ((K₀ ^ (m + q)) x₀').real {x₀'} / c := by
          rw [le_div_iff₀ hc_pos]
          have hck : (κC ^ (m * d + r.val)) x₀ {y} * (κC ^ b) y {x₀} ≤
              (κC ^ ((m + q) * d)) x₀ {x₀} := by
            have hadd_eq : m * d + r.val + b = (m + q) * d := by
              calc m * d + r.val + b = m * d + (r.val + b) := by ring
                _ = m * d + d * q := by rw [hq]
                _ = (m + q) * d := by ring
            rw [← hadd_eq, Kernel.pow_add_apply_singleton κC (m * d + r.val) b x₀ x₀]
            exact le_tsum (fun z : C ↦ (κC ^ (m * d + r.val)) x₀ {z} * (κC ^ b) z {x₀}) y
          rw [← hK₀_pow (m + q) x₀' x₀'] at hck
          have hreal := ENNReal.toReal_mono (measure_ne_top _ _) hck
          simpa [measureReal_def, c, ENNReal.toReal_mul] using hreal
        have htop_lim :
            Tendsto (fun m : ℕ ↦ ((K₀ ^ (m + q)) x₀').real {x₀'} / c) atTop (𝓝 0) := by
          simpa [zero_div] using (hK₀_zero.comp (tendsto_add_atTop_nat q)).div_const c
        exact squeeze_zero (fun _ ↦ measureReal_nonneg) hbound htop_lim
      · push Not at hex
        have hzero (m : ℕ) : ((κC ^ (m * d + r.val)) x₀).real {y} = 0 := by
          simp [measureReal_def, le_antisymm (hex m) bot_le]
        simp [hzero]
    have hsub_lim : Tendsto (fun n : ℕ ↦ ((κC ^ n) x₀).real {y}) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      choose M hM using fun r : Fin d ↦ Metric.tendsto_atTop.mp (hres r) ε hε
      let N₀ : ℕ := Finset.univ.sup M
      refine ⟨N₀ * d, fun n hn ↦ ?_⟩
      let r : Fin d := ⟨n % d, Nat.mod_lt n hd_pos⟩
      have hdiv : N₀ ≤ n / d := (Nat.le_div_iff_mul_le hd_pos).mpr hn
      have hMr : M r ≤ n / d := le_trans (Finset.le_sup (Finset.mem_univ r)) hdiv
      have hspec := hM r (n / d) hMr
      have hsplit : (n / d) * d + r.val = n := by
        rw [mul_comm]; exact Nat.div_add_mod n d
      rwa [hsplit] at hspec
    refine hsub_lim.congr fun n ↦ ?_
    simp only [measureReal_def]
    have hsub : (κC ^ n) x₀ {y} = (κ ^ n) i {j} := by
      simpa only [κC, x₀, y, Set.image_singleton] using
        Kernel.subtype_pow_apply κ hs hclosed n x₀ {y}
    rw [hsub]
  · have hzero (n : ℕ) : ((κ ^ n) i).real {j} = 0 := by
      have hle : (κ ^ n) i {j} ≤ (κ ^ n) i Cᶜ := measure_mono (Set.singleton_subset_iff.mpr hj)
      have hcompl : (κ ^ n) i Cᶜ = 0 :=
        Kernel.pow_apply_compl_eq_zero κ hs hclosed n (κ.mem_communicatingClass_self i)
      simp [measureReal_def, le_antisymm (hle.trans_eq hcompl) bot_le]
    simp [hzero]

/-- **Periodic Subsequence Null-Recurrence Limit** (Wasserman, Lemma 23.19):
if `i` is null recurrent with period `d = κ.period i`, then `((κ ^ (n * d)) i).real {j} → 0`
as `n → ∞` for every state `j`. -/
theorem tendsto_zero_mul_period_of_isNullRecurrent {α : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] (κ : Kernel α α) [IsMarkovKernel κ] {i : α}
    (hi : κ.IsNullRecurrent i) (j : α) :
    Tendsto (fun n : ℕ ↦ ((κ ^ (n * κ.period i)) i).real {j}) atTop (𝓝 0) := by
  have hd : 0 < κ.period i := hi.isRecurrent.period_pos
  have hmul : Tendsto (fun n : ℕ ↦ n * κ.period i) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_mul_of_pos_right n hd) tendsto_id
  exact (tendsto_zero_of_isNullRecurrent_general κ hi j).comp hmul

/-- **Every Recurrent State in a Finite Chain is Positive Recurrent**
(Wasserman, Lemma 23.20). -/
theorem isPositiveRecurrent_of_isRecurrent_of_finite {α : Type*} [MeasurableSpace α]
    [Finite α] [MeasurableSingletonClass α] (κ : Kernel α α) [IsMarkovKernel κ]
    {i : α} (hi : κ.IsRecurrent i) :
    κ.IsPositiveRecurrent i :=
  hi.isPositiveRecurrent_of_finite

/-- **Periodicity is a Class Property** (Wasserman, Lemma 23.21):
if `i` and `j` communicate, they have the same period. -/
theorem period_eq_of_communicates {α : Type*} [MeasurableSpace α]
    (κ : Kernel α α) {i j : α} (hij : κ.Communicates i j) :
    κ.period i = κ.period j := by
  rw [Kernel.communicates_def, Kernel.reaches_def, Kernel.reaches_def] at hij
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hij
  exact κ.period_eq_period_of_pos ha hb

end ClassificationAndDecomposition

section StationarityAndErgodicTheorem

/-- **Ergodic State** (Wasserman, Definition 23.22): positive recurrent with period `1`. -/
def IsErgodicState {α : Type*} [MeasurableSpace α] (κ : Kernel α α)
    [IsMarkovKernel κ] (x : α) : Prop :=
  κ.IsPositiveRecurrent x ∧ κ.period x = 1

/-- **Ergodic Markov Chain** (Wasserman, Definition 23.22): every state is ergodic. -/
def IsErgodicChain {α : Type*} [MeasurableSpace α] (κ : Kernel α α)
    [IsMarkovKernel κ] : Prop :=
  ∀ x : α, IsErgodicState κ x

/-- For a counting-measure-irreducible chain, `IsErgodicChain κ` holds iff `κ` is aperiodic and
every state is positive recurrent. -/
theorem isErgodicChain_iff_of_isIrreducible {α : Type*} [MeasurableSpace α]
    (κ : Kernel α α) [IsMarkovKernel κ] [Kernel.IsIrreducible Measure.count κ] :
    IsErgodicChain κ ↔ (∀ x, κ.IsPositiveRecurrent x) ∧ κ.IsAperiodic := by
  simp [IsErgodicChain, IsErgodicState, Kernel.isAperiodic_iff, forall_and]

/-- **Stationary / Invariant Distribution `π = π P`** (Wasserman, Definition 23.23):
a probability distribution `π` satisfying `κ ∘ₘ π = π`. -/
def IsStationaryDistribution {α : Type*} [MeasurableSpace α] (κ : Kernel α α)
    (π : Measure α) : Prop :=
  IsProbabilityMeasure π ∧ κ.Invariant π

/-- The zero measure is never a stationary distribution. -/
theorem not_isStationaryDistribution_zero {α : Type*} [MeasurableSpace α] (κ : Kernel α α) :
    ¬ IsStationaryDistribution κ 0 :=
  fun h ↦ not_isProbabilityMeasure_zero h.1

/-- Under a stationary initial law `π`, every time coordinate `X_n` has law `π`, and the path
shift is measure-preserving iff `π` is stationary. -/
theorem stationary_iff_shift_measurePreserving {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsFiniteMeasure ν] (κ : Kernel α α) [IsMarkovKernel κ] :
    (MeasurePreserving (TauCeti.Probability.shift α)
        (markovChainLaw ν κ) (markovChainLaw ν κ) ↔ κ.Invariant ν) ∧
      (κ.Invariant ν → ∀ n : ℕ, (markovChainLaw ν κ).map (fun x ↦ x n) = ν) :=
  ⟨Measure.measurePreserving_shift_markovChainLaw_iff ν κ,
    fun hν n ↦ hν.markovChainLaw_map_eval_of_stationary n⟩

/-- Stationary probability distribution characterization in terms of `IsStationaryDistribution`:
a probability measure `π` is stationary iff the path shift preserves `markovChainLaw π κ`, and
in that case every coordinate `X_n` has law `π` (Wasserman, Definition 23.23). -/
theorem isStationaryDistribution_iff_shift_measurePreserving {α : Type*} [MeasurableSpace α]
    (π : Measure α) [IsProbabilityMeasure π] (κ : Kernel α α) [IsMarkovKernel κ] :
    (IsStationaryDistribution κ π ↔
        MeasurePreserving (TauCeti.Probability.shift α)
          (markovChainLaw π κ) (markovChainLaw π κ)) ∧
      (IsStationaryDistribution κ π → ∀ n : ℕ, (markovChainLaw π κ).map (fun x ↦ x n) = π) :=
  ⟨⟨fun h ↦ (Measure.measurePreserving_shift_markovChainLaw_iff π κ).mpr h.2,
      fun h ↦ ⟨inferInstance, (Measure.measurePreserving_shift_markovChainLaw_iff π κ).mp h⟩⟩,
    fun h n ↦ h.2.markovChainLaw_map_eval_of_stationary n⟩

/-- **Limiting Distribution of a Markov Chain** (Wasserman, Definition 23.24):
a probability distribution `π` such that `((κ ^ n) i).real {j} → π.real {j}` independently of
the starting state `i`. -/
def HasLimitingDistribution {α : Type*} [MeasurableSpace α] (κ : Kernel α α)
    (π : Measure α) : Prop :=
  IsProbabilityMeasure π ∧
    ∀ i j : α, Tendsto (fun n : ℕ ↦ ((κ ^ n) i).real {j}) atTop (𝓝 (π.real {j}))

/-- The zero measure is never a limiting distribution. -/
theorem not_hasLimitingDistribution_zero {α : Type*} [MeasurableSpace α] (κ : Kernel α α) :
    ¬ HasLimitingDistribution κ 0 :=
  fun h ↦ not_isProbabilityMeasure_zero h.1

/-- **Detailed Balance Implies Stationarity** (Wasserman, Theorem 23.26):
on countable discrete state spaces, detailed balance `∀ x y, π {x} * κ x {y} = π {y} * κ y {x}`
implies `κ.Invariant π`. -/
theorem invariant_of_detailed_balance {α : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] (κ : Kernel α α) [IsMarkovKernel κ] (π : Measure α)
    (hdb : ∀ x y : α, π {x} * κ x {y} = π {y} * κ y {x}) :
    κ.Invariant π :=
  (Kernel.isReversible_iff_singleton.mpr hdb).invariant

/-- **Detailed Balance Implies Stationary Distribution** (Wasserman, Theorem 23.26):
if `π` is a probability measure on a countable discrete state space satisfying detailed balance
`∀ x y, π {x} * κ x {y} = π {y} * κ y {x}`, then `π` is a stationary distribution of `κ`. -/
theorem isStationaryDistribution_of_detailed_balance {α : Type*} [MeasurableSpace α]
    [Countable α] [MeasurableSingletonClass α] (κ : Kernel α α) [IsMarkovKernel κ]
    (π : Measure α) (hprob : IsProbabilityMeasure π)
    (hdb : ∀ x y : α, π {x} * κ x {y} = π {y} * κ y {x}) :
    IsStationaryDistribution κ π :=
  ⟨hprob, invariant_of_detailed_balance κ π hdb⟩

/-- Real-valued discrete form of detailed balance (Wasserman, Theorem 23.26):
`π.real {x} * (κ x).real {y} = π.real {y} * (κ y).real {x}` on a probability distribution `π`
implies `IsStationaryDistribution κ π`. -/
theorem isStationaryDistribution_of_detailed_balance_real {α : Type*} [MeasurableSpace α]
    [Countable α] [MeasurableSingletonClass α] (κ : Kernel α α) [IsMarkovKernel κ]
    (π : Measure α) (hprob : IsProbabilityMeasure π)
    (hdb : ∀ x y : α, π.real {x} * (κ x).real {y} = π.real {y} * (κ y).real {x}) :
    IsStationaryDistribution κ π := by
  refine isStationaryDistribution_of_detailed_balance κ π hprob fun x y ↦ ?_
  have h1 : ENNReal.ofReal (π.real {x} * (κ x).real {y}) =
      ENNReal.ofReal (π.real {y} * (κ y).real {x}) := congrArg ENNReal.ofReal (hdb x y)
  simp only [measureReal_def] at h1
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_mul ENNReal.toReal_nonneg] at h1
  simpa only [ENNReal.ofReal_toReal (measure_ne_top _ _)] using h1

private lemma ergodic_visitCount_div_tendsto_ae {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [Nonempty α] (κ : Kernel α α) [IsMarkovKernel κ]
    [Kernel.IsIrreducible Measure.count κ] {π : Measure α} [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) (ν : Measure α) (y : α) :
    ∀ᵐ ω ∂markovChainLaw ν κ,
      Tendsto (fun n : ℕ ↦ (visitCount (fun k ↦ ω (k + 1)) y n : ℝ) / (n : ℝ))
        atTop (𝓝 (π.real {y})) := by
  have := Kernel.countable_of_isIrreducible_count (κ := κ)
  obtain ⟨x⟩ := ‹Nonempty α›
  have hx : κ.IsPositiveRecurrent x := hπ.isPositiveRecurrent x
  have hhit : ∀ᵐ ω ∂markovChainLaw ν κ,
      hittingAfter (fun n ω ↦ ω n) {y} 0 ω ≠ ⊤ :=
    hx.isRecurrent.ae_hittingAfter_ne_top_of_isIrreducible ν y
  have hfreq := Measure.ae_tendsto_visitCount_div_markovChainLaw ν κ y
  have hmass : π.real {y} = (κ.meanReturnTime y)⁻¹.toReal :=
    congrArg ENNReal.toReal (hπ.apply_singleton_eq_inv_meanReturnTime y)
  filter_upwards [hhit, hfreq] with ω hω_hit hω_freq
  split_ifs at hω_freq
  rwa [← hmass] at hω_freq

private lemma tendsto_finset_sum_real {α : Type*} (F : Finset α)
    (f : α → ℕ → ℝ) (l : α → ℝ) (hf : ∀ y ∈ F, Tendsto (f y) atTop (𝓝 (l y))) :
    Tendsto (fun N : ℕ ↦ ∑ y ∈ F, f y N) atTop (𝓝 (∑ y ∈ F, l y)) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    refine (hf a (Finset.mem_insert_self a s)).add (ih fun y hy ↦ ?_)
    exact hf y (Finset.mem_insert_of_mem hy)

private lemma integral_bounded_countable {α : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] (π : Measure α) [IsProbabilityMeasure π]
    {g : α → ℝ} {M : ℝ} (hM : ∀ x, |g x| ≤ M) :
    Integrable g π ∧
      HasSum (fun y : α ↦ g y * π.real {y}) (∫ y, g y ∂π) ∧
      HasSum (fun y : α ↦ π.real {y}) (1 : ℝ) := by
  have hmeas : Measurable g := measurable_of_countable g
  have hint : Integrable g π := by
    refine Integrable.of_bound hmeas.aestronglyMeasurable M (ae_of_all _ fun x ↦ ?_)
    simpa [Real.norm_eq_abs] using hM x
  have hsum_pi : Measure.sum (fun y : α ↦ π {y} • Measure.dirac y) = π :=
    Measure.sum_smul_dirac π
  have hsum_int : HasSum (fun y : α ↦ g y * π.real {y}) (∫ y, g y ∂π) := by
    have hs := hasSum_integral_measure (hsum_pi.symm ▸ hint)
    rw [hsum_pi] at hs
    refine hs.congr_fun fun y ↦ ?_
    rw [integral_smul_measure, integral_dirac, smul_eq_mul, mul_comm]
    rfl
  have hint_one : Integrable (fun _ : α ↦ (1 : ℝ)) π := integrable_const 1
  have hsum_mass : HasSum (fun y : α ↦ π.real {y}) (1 : ℝ) := by
    have hs := hasSum_integral_measure (hsum_pi.symm ▸ hint_one)
    rw [hsum_pi, integral_const, probReal_univ, smul_eq_mul, mul_one] at hs
    refine hs.congr_fun fun y ↦ ?_
    rw [integral_smul_measure, integral_dirac, smul_eq_mul, mul_one]
    rfl
  exact ⟨hint, hsum_int, hsum_mass⟩

/-- **Ergodic Theorem & Convergence to Stationary Distribution for Markov Chains**
(Wasserman, Theorem 23.25): an irreducible ergodic Markov chain satisfies:
1. There exists a unique invariant probability distribution `π`.
2. From every initial probability law `ν`, `(κ ^ n) ∘ₘ ν → π` in total variation distance
   and `((κ ^ n) i).real {j} → π.real {j}` for all states `i, j` (limiting distribution).
3. For every bounded function `g : α → ℝ` and every finite initial measure `ν`, almost surely
   `(1 / N) ∑_{n=1}^N g(X_n) → ∫ g dπ`. -/
theorem ergodic_markov_chain_convergence {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [Nonempty α] (κ : Kernel α α) [IsMarkovKernel κ]
    [Kernel.IsIrreducible Measure.count κ] (herg : IsErgodicChain κ) :
    ∃ π : Measure α, IsProbabilityMeasure π ∧ κ.Invariant π ∧
      (∀ π' : Measure α, IsProbabilityMeasure π' → κ.Invariant π' → π' = π) ∧
      HasLimitingDistribution κ π ∧
      (∀ (ν : Measure α) [IsProbabilityMeasure ν],
        Tendsto (fun n : ℕ ↦ tvDist ((κ ^ n) ∘ₘ ν) π) atTop (𝓝 0)) ∧
      (∀ (ν : Measure α) [IsFiniteMeasure ν] (g : α → ℝ) (M : ℝ),
        (∀ x, |g x| ≤ M) →
          ∀ᵐ ω ∂markovChainLaw ν κ,
            Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.range N, g (ω (n + 1))) / (N : ℝ))
              atTop (𝓝 (∫ x, g x ∂π))) := by
  classical
  have := Kernel.countable_of_isIrreducible_count (κ := κ)
  obtain ⟨x₀⟩ := ‹Nonempty α›
  have hap : κ.IsAperiodic :=
    (isErgodicChain_iff_of_isIrreducible κ).mp herg |>.2
  obtain ⟨π, ⟨hprob, hinv⟩, huniq⟩ := (herg x₀).1.existsUnique_invariant_probability
  refine ⟨π, hprob, hinv, fun π' hprob' hinv' ↦ huniq π' ⟨hprob', hinv'⟩, ?_, ?_, ?_⟩
  · refine ⟨hprob, fun i j ↦ ?_⟩
    have hlim := hinv.tendsto_tvDist_pow_comp hap (Measure.dirac i)
    have hdirac (n : ℕ) : (κ ^ n : Kernel α α) ∘ₘ Measure.dirac i = (κ ^ n) i :=
      Measure.dirac_bind (κ ^ n).measurable i
    have hsub : Tendsto (fun n : ℕ ↦ ((κ ^ n) i).real {j} - π.real {j}) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n ↦ ?_) hlim
      rw [Real.norm_eq_abs, hdirac n]
      exact abs_measureReal_sub_le_tvDist (measurableSet_singleton j)
    simpa only [sub_add_cancel, zero_add] using hsub.add_const (π.real {j})
  · intro ν _
    exact hinv.tendsto_tvDist_pow_comp hap ν
  · intro ν _ g M hM
    by_cases hM0 : M ≤ 0
    · have hg0 : ∀ x, g x = 0 := fun x ↦ abs_nonpos_iff.mp ((hM x).trans hM0)
      refine Eventually.of_forall fun ω ↦ ?_
      simp [hg0]
    push Not at hM0
    have hae_all : ∀ᵐ ω ∂markovChainLaw ν κ, ∀ y : α,
        Tendsto (fun n : ℕ ↦ (visitCount (fun k ↦ ω (k + 1)) y n : ℝ) / (n : ℝ))
          atTop (𝓝 (π.real {y})) :=
      ae_all_iff.mpr fun y ↦ ergodic_visitCount_div_tendsto_ae κ hinv ν y
    obtain ⟨_, hsum_int, hsum_mass⟩ := integral_bounded_countable π hM
    filter_upwards [hae_all] with ω hω
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hδ : 0 < ε / (6 * M) := by positivity
    obtain ⟨F₁, hF₁⟩ := Metric.tendsto_atTop.mp hsum_int (ε / 3) (by positivity)
    obtain ⟨F₂, hF₂⟩ := Metric.tendsto_atTop.mp hsum_mass (ε / (6 * M)) hδ
    let F : Finset α := F₁ ∪ F₂
    have hF_int : |(∑ y ∈ F, g y * π.real {y}) - ∫ y, g y ∂π| < ε / 3 := by
      simpa [Real.dist_eq] using hF₁ F Finset.subset_union_left
    have hF_mass : |(∑ y ∈ F, π.real {y}) - 1| < ε / (6 * M) := by
      simpa [Real.dist_eq] using hF₂ F Finset.subset_union_right
    let v (y : α) (N : ℕ) : ℝ := (visitCount (fun k ↦ ω (k + 1)) y N : ℝ) / (N : ℝ)
    have hlim_g : Tendsto (fun N : ℕ ↦ ∑ y ∈ F, g y * v y N) atTop
        (𝓝 (∑ y ∈ F, g y * π.real {y})) :=
      tendsto_finset_sum_real F (fun y N ↦ g y * v y N) (fun y ↦ g y * π.real {y})
        fun y _ ↦ tendsto_const_nhds.mul (hω y)
    have hlim_m : Tendsto (fun N : ℕ ↦ ∑ y ∈ F, v y N) atTop (𝓝 (∑ y ∈ F, π.real {y})) :=
      tendsto_finset_sum_real F v (fun y ↦ π.real {y}) fun y _ ↦ hω y
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hlim_g (ε / 3) (by positivity)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hlim_m (ε / (6 * M)) hδ
    refine ⟨max 1 (max N₁ N₂), fun N hN ↦ ?_⟩
    have hN_pos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_left _ _) hN)
    have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    have h1 := hN₁ N (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN))
    have h2 := hN₂ N (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN))
    rw [Real.dist_eq] at h1 h2 ⊢
    have hsplit : (∑ n ∈ Finset.range N, g (ω (n + 1))) / (N : ℝ) =
        (∑ y ∈ F, g y * v y N) +
          (∑ n ∈ (Finset.range N).filter (fun n ↦ ω (n + 1) ∉ F), g (ω (n + 1))) / (N : ℝ) := by
      have hpart : ∑ n ∈ Finset.range N, g (ω (n + 1)) =
          (∑ n ∈ (Finset.range N).filter (fun n ↦ ω (n + 1) ∈ F), g (ω (n + 1))) +
            ∑ n ∈ (Finset.range N).filter (fun n ↦ ω (n + 1) ∉ F), g (ω (n + 1)) := by
        rw [Finset.sum_filter_add_sum_filter_not]
      have hfib : (∑ n ∈ (Finset.range N).filter (fun n ↦ ω (n + 1) ∈ F), g (ω (n + 1))) =
          ∑ y ∈ F, g y * (visitCount (fun k ↦ ω (k + 1)) y N : ℝ) := by
        have hsum_f :
            ∑ n ∈ (Finset.range N).filter (fun n ↦ ω (n + 1) ∈ F), g (ω (n + 1)) =
              ∑ y ∈ F, ∑ n ∈ (Finset.range N).filter (fun n ↦ ω (n + 1) = y),
                g (ω (n + 1)) := by
          rw [← Finset.sum_fiberwise_of_maps_to (t := F) (g := fun n ↦ ω (n + 1))]
          · refine Finset.sum_congr rfl fun y hyF ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext n
            simp only [Finset.mem_filter, Finset.mem_range]
            exact ⟨fun ⟨⟨hn, _⟩, hy⟩ ↦ ⟨hn, hy⟩, fun ⟨hn, hy⟩ ↦ ⟨⟨hn, hy ▸ hyF⟩, hy⟩⟩
          · intro n hn
            exact (Finset.mem_filter.mp hn).2
        rw [hsum_f]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        have hconst : ∑ n ∈ (Finset.range N).filter (fun n ↦ ω (n + 1) = y), g (ω (n + 1)) =
            ∑ _n ∈ (Finset.range N).filter (fun n ↦ ω (n + 1) = y), g y :=
          Finset.sum_congr rfl fun n hn ↦ by rw [(Finset.mem_filter.mp hn).2]
        rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_comm,
          visitCount_eq_count, Nat.count_eq_card_filter_range]
      rw [hpart, hfib, add_div, Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun y _ ↦ by simp [v, mul_div_assoc]
    have hcard_tail :
        (((Finset.range N).filter (fun n ↦ ω (n + 1) ∉ F)).card : ℝ) / (N : ℝ) =
          1 - ∑ y ∈ F, v y N := by
      have hcard_eq : (Finset.range N).card =
          ((Finset.range N).filter (fun n ↦ ω (n + 1) ∈ F)).card +
            ((Finset.range N).filter (fun n ↦ ω (n + 1) ∉ F)).card := by
        rw [Finset.card_filter_add_card_filter_not]
      have hfib_card : ((Finset.range N).filter (fun n ↦ ω (n + 1) ∈ F)).card =
          ∑ y ∈ F, visitCount (fun k ↦ ω (k + 1)) y N := by
        have hc := Finset.card_eq_sum_card_fiberwise
          (s := (Finset.range N).filter (fun n ↦ ω (n + 1) ∈ F)) (t := F)
          (f := fun n ↦ ω (n + 1)) (fun n hn ↦ (Finset.mem_filter.mp hn).2)
        rw [hc]
        refine Finset.sum_congr rfl fun y hyF ↦ ?_
        rw [visitCount_eq_count, Nat.count_eq_card_filter_range]
        congr 1
        ext n
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨fun ⟨⟨hn, _⟩, hy⟩ ↦ ⟨hn, hy⟩, fun ⟨hn, hy⟩ ↦ ⟨⟨hn, hy ▸ hyF⟩, hy⟩⟩
      have hcardR : (N : ℝ) =
          (∑ y ∈ F, (visitCount (fun k ↦ ω (k + 1)) y N : ℝ)) +
            (((Finset.range N).filter (fun n ↦ ω (n + 1) ∉ F)).card : ℝ) := by
        have hnat := hcard_eq
        rw [Finset.card_range, hfib_card] at hnat
        exact_mod_cast hnat
      have hsum_v : ∑ y ∈ F, v y N =
          (∑ y ∈ F, (visitCount (fun k ↦ ω (k + 1)) y N : ℝ)) / (N : ℝ) := by
        simp only [v, Finset.sum_div]
      rw [hsum_v]
      field_simp [hNR_pos.ne']
      linarith
    have htail_bd :
        |(∑ n ∈ (Finset.range N).filter (fun n ↦ ω (n + 1) ∉ F), g (ω (n + 1))) / (N : ℝ)| <
          ε / 3 := by
      calc |(∑ n ∈ (Finset.range N).filter (fun n ↦ ω (n + 1) ∉ F), g (ω (n + 1))) / (N : ℝ)|
          = |∑ n ∈ (Finset.range N).filter (fun n ↦ ω (n + 1) ∉ F), g (ω (n + 1))| / (N : ℝ) := by
            rw [abs_div, abs_of_pos hNR_pos]
        _ ≤ (∑ n ∈ (Finset.range N).filter (fun n ↦ ω (n + 1) ∉ F), |g (ω (n + 1))|) / (N : ℝ) :=
            div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hNR_pos.le
        _ ≤ (∑ _n ∈ (Finset.range N).filter (fun n ↦ ω (n + 1) ∉ F), M) / (N : ℝ) :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum fun n _ ↦ hM _) hNR_pos.le
        _ = M * ((((Finset.range N).filter (fun n ↦ ω (n + 1) ∉ F)).card : ℝ) / (N : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm, mul_div_assoc]
        _ = M * (1 - ∑ y ∈ F, v y N) := by rw [hcard_tail]
        _ ≤ M * (|1 - ∑ y ∈ F, π.real {y}| + |∑ y ∈ F, v y N - ∑ y ∈ F, π.real {y}|) := by
            refine mul_le_mul_of_nonneg_left ?_ hM0.le
            calc 1 - ∑ y ∈ F, v y N
                = (1 - ∑ y ∈ F, π.real {y}) - (∑ y ∈ F, v y N - ∑ y ∈ F, π.real {y}) := by ring
              _ ≤ |1 - ∑ y ∈ F, π.real {y}| + |∑ y ∈ F, v y N - ∑ y ∈ F, π.real {y}| := by
                  linarith [le_abs_self (1 - ∑ y ∈ F, π.real {y}),
                    neg_le_abs (∑ y ∈ F, v y N - ∑ y ∈ F, π.real {y})]
        _ < M * (ε / (6 * M) + ε / (6 * M)) := by
            refine mul_lt_mul_of_pos_left (add_lt_add ?_ h2) hM0
            rwa [abs_sub_comm] at hF_mass
        _ = ε / 3 := by
            field_simp [hM0.ne']
            ring
    calc |(∑ n ∈ Finset.range N, g (ω (n + 1))) / (N : ℝ) - ∫ y, g y ∂π|
        = |((∑ y ∈ F, g y * v y N) - ∑ y ∈ F, g y * π.real {y}) +
            ((∑ y ∈ F, g y * π.real {y}) - ∫ y, g y ∂π) +
            (∑ n ∈ (Finset.range N).filter (fun n ↦ ω (n + 1) ∉ F), g (ω (n + 1))) / (N : ℝ)| := by
          rw [hsplit]
          ring_nf
      _ ≤ |(∑ y ∈ F, g y * v y N) - ∑ y ∈ F, g y * π.real {y}| +
            |(∑ y ∈ F, g y * π.real {y}) - ∫ y, g y ∂π| +
            |(∑ n ∈ (Finset.range N).filter (fun n ↦ ω (n + 1) ∉ F),
              g (ω (n + 1))) / (N : ℝ)| := by
          have ha := abs_add_le
            (((∑ y ∈ F, g y * v y N) - ∑ y ∈ F, g y * π.real {y}) +
              ((∑ y ∈ F, g y * π.real {y}) - ∫ y, g y ∂π))
            ((∑ n ∈ (Finset.range N).filter (fun n ↦ ω (n + 1) ∉ F),
              g (ω (n + 1))) / (N : ℝ))
          have hb := abs_add_le ((∑ y ∈ F, g y * v y N) - ∑ y ∈ F, g y * π.real {y})
            ((∑ y ∈ F, g y * π.real {y}) - ∫ y, g y ∂π)
          linarith
      _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add (add_lt_add h1 hF_int) htail_bd
      _ = ε := by ring

private lemma list_map_Ico_sum (h : ℕ → ℝ) (a b : ℕ) :
    ((List.Ico a b).map h).sum = ∑ i ∈ Finset.Ico a b, h i := by
  induction b with
  | zero =>
    have hlen : (List.Ico a 0).length = 0 := by
      rw [List.Ico.length]
      omega
    rw [List.eq_nil_of_length_eq_zero hlen]
    simp
  | succ b ih =>
    by_cases hab : a ≤ b
    · rw [List.Ico.succ_top hab, List.map_append, List.map_singleton, List.sum_append,
        List.sum_singleton, ih, Finset.sum_Ico_succ_top hab]
    · have hlen : (List.Ico a (b + 1)).length = 0 := by
        rw [List.Ico.length]
        omega
      rw [List.eq_nil_of_length_eq_zero hlen, List.map_nil, List.sum_nil,
        Finset.Ico_eq_empty_of_le (by omega), Finset.sum_empty]

private lemma sum_Ico_shift_one {M : Type*} [AddCommMonoid M] (f : ℕ → M) (a b : ℕ) :
    (∑ n ∈ Finset.Ico a b, f (n + 1)) = ∑ i ∈ Finset.Ico (a + 1) (b + 1), f i := by
  induction b with
  | zero => simp
  | succ b ih =>
    by_cases hab : a ≤ b
    · rw [Finset.sum_Ico_succ_top hab, ih, Finset.sum_Ico_succ_top (Nat.succ_le_succ hab)]
    · rw [Finset.Ico_eq_empty_of_le (by omega), Finset.Ico_eq_empty_of_le (by omega),
        Finset.sum_empty, Finset.sum_empty]

private lemma sum_excursion_reward_eq {α : Type*} (g : α → ℝ) (a₀ : α) {ω : ℕ → α}
    (h0 : ω 0 = a₀) (hinf : {n | ω n = a₀}.Infinite) (m : ℕ) :
    ∑ k ∈ Finset.range m, (g a₀ + ((excursion ω a₀ k).map g).sum) =
      ∑ n ∈ Finset.range (visitTime ω a₀ m), g (ω (n + 1)) := by
  have hstep (k : ℕ) :
      g a₀ + ((excursion ω a₀ k).map g).sum =
        ∑ n ∈ Finset.Ico (visitTime ω a₀ k) (visitTime ω a₀ (k + 1)), g (ω (n + 1)) := by
    have hlt : visitTime ω a₀ k < visitTime ω a₀ (k + 1) :=
      visitTime_strictMono_of_infinite hinf (Nat.lt_succ_self k)
    have hle : visitTime ω a₀ k + 1 ≤ visitTime ω a₀ (k + 1) := hlt
    have hv : ω (visitTime ω a₀ (k + 1)) = a₀ := apply_visitTime_of_infinite hinf (k + 1)
    have hg_eq : g a₀ = g (ω (visitTime ω a₀ (k + 1))) := congrArg g hv.symm
    rw [excursion_def, List.map_map]
    change g a₀ + ((List.Ico (visitTime ω a₀ k + 1) (visitTime ω a₀ (k + 1))).map
      (fun i ↦ g (ω i))).sum = _
    rw [list_map_Ico_sum (fun i ↦ g (ω i)), add_comm, hg_eq,
      ← Finset.sum_Ico_succ_top hle (f := fun i ↦ g (ω i)),
      sum_Ico_shift_one (fun i ↦ g (ω i))]
  induction m with
  | zero => simp [visitTime_zero_of_eq h0]
  | succ m ih =>
    have hm1 : visitTime ω a₀ m ≤ visitTime ω a₀ (m + 1) :=
      (visitTime_strictMono_of_infinite hinf).monotone (Nat.le_succ m)
    rw [Finset.sum_range_succ, ih, hstep m, Finset.range_eq_Ico, Finset.range_eq_Ico]
    exact Finset.sum_Ico_consecutive (fun n ↦ g (ω (n + 1))) (Nat.zero_le _) hm1

private lemma visitTime_visitCount_sandwich {α : Type*} (a₀ : α) {ω : ℕ → α}
    (h0 : ω 0 = a₀) (hinf : {n | ω n = a₀}.Infinite) (N : ℕ) :
    let m := visitCount (fun k ↦ ω (k + 1)) a₀ N
    visitTime ω a₀ m ≤ N ∧ N < visitTime ω a₀ (m + 1) := by
  classical
  intro m
  have h1 : visitCount ω a₀ 1 = 1 := by
    rw [visitCount_succ_of_eq h0, visitCount_zero]
  have hcount : visitCount ω a₀ (N + 1) = m + 1 := by
    have hs : (fun i ↦ ω (1 + i)) = fun k ↦ ω (k + 1) := funext fun k ↦ by rw [Nat.add_comm]
    rw [Nat.add_comm N 1, visitCount_add, h1, hs, Nat.add_comm 1 m]
  have hlt : visitTime ω a₀ m < N + 1 := by
    refine visitTime_lt_of_lt_visitCount ?_
    rw [hcount]
    exact Nat.lt_succ_self m
  have hle : visitTime ω a₀ m ≤ N := Nat.lt_succ_iff.mp hlt
  refine ⟨hle, ?_⟩
  by_contra hnot
  have hle1 : visitTime ω a₀ (m + 1) ≤ N := Nat.le_of_not_lt hnot
  have hv_count : visitCount ω a₀ (visitTime ω a₀ (m + 1)) = m + 1 := by
    apply (visitTime_strictMono_of_infinite hinf).injective
    exact visitTime_visitCount (apply_visitTime_of_infinite hinf (m + 1))
  have hsucc : visitCount ω a₀ (visitTime ω a₀ (m + 1) + 1) = m + 2 := by
    rw [visitCount_succ_of_eq (apply_visitTime_of_infinite hinf (m + 1)), hv_count]
  have hmono := visitCount_monotone ω a₀ (Nat.succ_le_succ hle1)
  rw [hsucc, hcount] at hmono
  omega

private lemma ergodic_average_tendsto_ae_dirac_nonneg {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [Countable α] (κ : Kernel α α) [IsMarkovKernel κ]
    [Kernel.IsIrreducible Measure.count κ] {π : Measure α} [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) (a₀ : α) {g : α → ℝ} (hg0 : ∀ x, 0 ≤ g x)
    (hg : Integrable g π) :
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac a₀) κ,
      Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.range N, g (ω (n + 1))) / (N : ℝ))
        atTop (𝓝 (∫ x, g x ∂π)) := by
  let P₀ : Measure (ℕ → α) := markovChainLaw (Measure.dirac a₀) κ
  have hpos : κ.IsPositiveRecurrent a₀ := hπ.isPositiveRecurrent a₀
  have hrec_prob : P₀ {x | hittingAfter (fun n x ↦ x n) {a₀} 1 x ≠ ⊤} = 1 :=
    Kernel.isRecurrent_iff.mp hpos.isRecurrent
  have hinf_ae : ∀ᵐ ω ∂P₀, {n | ω n = a₀}.Infinite :=
    κ.ae_infinite_setOf_eq_markovChainLaw_dirac hrec_prob
  have h0_ae : ∀ᵐ ω ∂P₀, ω 0 = a₀ := markovChainLaw_dirac_ae_apply_zero κ a₀
  let R : List α → ℝ := fun e ↦ g a₀ + (e.map g).sum
  let Y : ℕ → (ℕ → α) → ℝ := fun k ω ↦ R (excursionProcess (fun n x ↦ x n) a₀ k ω)
  have hR_nonneg (e : List α) : 0 ≤ R e :=
    add_nonneg (hg0 a₀) (List.sum_nonneg fun r hr ↦ by
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr
      exact hg0 x)
  have hY_nonneg (k : ℕ) (ω : ℕ → α) : 0 ≤ Y k ω := hR_nonneg _
  have hR_meas : Measurable R := Measurable.of_discrete
  have hY_meas (k : ℕ) : AEMeasurable (Y k) P₀ :=
    hR_meas.comp_aemeasurable
      (aemeasurable_excursionProcess (fun i ↦ (measurable_pi_apply i).aemeasurable) a₀
        (measurableSet_singleton a₀) k)
  let T₁ : (ℕ → α) → WithTop ℕ := hittingAfter (fun n w ↦ w n) {a₀} 1
  have hofReal_ae :
      (fun ω ↦ ENNReal.ofReal (Y 0 ω)) =ᵐ[P₀]
        fun ω ↦ ∑' n : ℕ, {w : ℕ → α | (n : WithTop ℕ) < T₁ w}.indicator
          (fun w ↦ ENNReal.ofReal (g (w n))) ω := by
    filter_upwards [h0_ae, hinf_ae] with ω hx0 hinf
    let v₁ : ℕ := visitTime ω a₀ 1
    have hv₁_pos : 0 < v₁ := by
      simpa only [v₁, visitTime_zero_of_eq hx0] using
        visitTime_strictMono_of_infinite hinf zero_lt_one
    have hωv₁ : ω v₁ = a₀ := apply_visitTime_of_infinite hinf 1
    have hY0_sum : Y 0 ω = ∑ n ∈ Finset.range v₁, g (ω (n + 1)) := by
      have hs := sum_excursion_reward_eq g a₀ hx0 hinf 1
      simpa only [Y, excursionProcess_apply, Finset.range_one, Finset.sum_singleton] using hs
    have hT₁_eq : T₁ ω = (v₁ : WithTop ℕ) := by
      have hex1 := exists_visitCount_of_infinite hinf 1
      dsimp only [T₁]
      rw [← successiveVisit_one_eq_hittingAfter_of_zero hx0, successiveVisit_eq_visitTime hex1]
    have hlhs : ENNReal.ofReal (Y 0 ω) = ∑ k ∈ Finset.range v₁, ENNReal.ofReal (g (ω k)) := by
      have hv_eq0 : ENNReal.ofReal (g (ω v₁)) = ENNReal.ofReal (g (ω 0)) := by rw [hωv₁, hx0]
      rw [hY0_sum, ENNReal.ofReal_sum_of_nonneg fun n _ ↦ hg0 (ω (n + 1)),
        Finset.range_eq_Ico, sum_Ico_shift_one (fun i ↦ ENNReal.ofReal (g (ω i))) 0 v₁]
      change ∑ i ∈ Finset.Ico 1 (v₁ + 1), ENNReal.ofReal (g (ω i)) = _
      rw [Finset.sum_Ico_succ_top hv₁_pos, hv_eq0, add_comm]
      exact (Finset.sum_eq_sum_Ico_succ_bot hv₁_pos fun i ↦ ENNReal.ofReal (g (ω i))).symm
    have htsum :
        (∑' n : ℕ, {w : ℕ → α | (n : WithTop ℕ) < T₁ w}.indicator
          (fun w ↦ ENNReal.ofReal (g (w n))) ω) =
          ∑ n ∈ Finset.range v₁, {w : ℕ → α | (n : WithTop ℕ) < T₁ w}.indicator
            (fun w ↦ ENNReal.ofReal (g (w n))) ω := by
      refine tsum_eq_sum fun n hn ↦ ?_
      have hge : v₁ ≤ n := by simpa [Finset.mem_range] using hn
      have hnot : ¬ (n : WithTop ℕ) < T₁ ω := by
        rw [hT₁_eq, not_lt]
        exact Nat.cast_le.mpr hge
      simp [hnot]
    rw [hlhs, htsum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hlt : n < v₁ := Finset.mem_range.mp hn
    have hlt' : (n : WithTop ℕ) < T₁ ω := by
      rw [hT₁_eq]
      exact Nat.cast_lt.mpr hlt
    simp [hlt']
  have hlhs_int :
      ∫⁻ ω, ENNReal.ofReal (Y 0 ω) ∂P₀ =
        κ.meanReturnTime a₀ * ∫⁻ y, ENNReal.ofReal (g y) ∂π := by
    have hcyc := κ.lintegral_cycleOccupation a₀
      (ENNReal.measurable_ofReal.comp (measurable_of_countable g))
    simp only [Function.comp_apply] at hcyc
    rw [lintegral_congr_ae hofReal_ae, ← hcyc]
    have hpi_eq := hπ.eq_inv_meanReturnTime_smul_cycleOccupation a₀
    have hl := congrArg (fun μ : Measure α ↦ ∫⁻ y, ENNReal.ofReal (g y) ∂μ) hpi_eq
    simp only [lintegral_smul_measure, smul_eq_mul] at hl
    have hm_ne0 : κ.meanReturnTime a₀ ≠ 0 := by
      intro hz
      have := hπ.apply_singleton_eq_inv_meanReturnTime a₀
      rw [hz, ENNReal.inv_zero] at this
      exact measure_ne_top π {a₀} this
    have hm_ne_top : κ.meanReturnTime a₀ ≠ ⊤ := hpos.meanReturnTime_lt_top.ne
    calc ∫⁻ y, ENNReal.ofReal (g y) ∂κ.cycleOccupation a₀
        = κ.meanReturnTime a₀ * ((κ.meanReturnTime a₀)⁻¹ *
            ∫⁻ y, ENNReal.ofReal (g y) ∂κ.cycleOccupation a₀) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel hm_ne0 hm_ne_top, one_mul]
      _ = κ.meanReturnTime a₀ * ∫⁻ y, ENNReal.ofReal (g y) ∂π := by rw [← hl]
  have hpi_ofReal_ne_top : ∫⁻ y, ENNReal.ofReal (g y) ∂π ≠ ⊤ := by
    have hcon : (fun y ↦ ENNReal.ofReal (g y)) = fun y ↦ ‖g y‖ₑ := by
      funext y
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hg0 y)]
    rw [hcon]
    exact hg.2.ne
  have hY0_fin : ∫⁻ ω, ENNReal.ofReal (Y 0 ω) ∂P₀ ≠ ⊤ := by
    rw [hlhs_int]
    exact ENNReal.mul_ne_top hpos.meanReturnTime_lt_top.ne hpi_ofReal_ne_top
  have hY0_int : Integrable (Y 0) P₀ := by
    refine ⟨(hY_meas 0).aestronglyMeasurable, ?_⟩
    have hcon : (fun ω ↦ ‖Y 0 ω‖ₑ) = fun ω ↦ ENNReal.ofReal (Y 0 ω) := by
      funext ω
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hY_nonneg 0 ω)]
    rw [hasFiniteIntegral_iff_eNorm]
    simpa only [hcon, lt_top_iff_ne_top] using hY0_fin
  have hY0_integral : ∫ ω, Y 0 ω ∂P₀ = (κ.meanReturnTime a₀).toReal * ∫ y, g y ∂π := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (hY_nonneg 0))
        (hY_meas 0).aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hg0) hg.aestronglyMeasurable,
      hlhs_int, ENNReal.toReal_mul]
  have hindep : Pairwise (Function.onFun (· ⟂ᵢ[P₀] ·) Y) := by
    intro k l hkl
    exact ((iIndepFun_excursionProcess (κ := κ) (a₀ := a₀) hinf_ae).indepFun hkl).comp
      hR_meas hR_meas
  have hident (k : ℕ) : IdentDistrib (Y k) (Y 0) P₀ P₀ := by
    have hk := map_excursionProcess_eq_excursionLaw (κ := κ) (a₀ := a₀) k
      (hinf_ae.mono fun _ hx ↦ exists_visitCount_of_infinite hx (k + 1))
    have h0 := map_excursionProcess_eq_excursionLaw (κ := κ) (a₀ := a₀) 0
      (hinf_ae.mono fun _ hx ↦ exists_visitCount_of_infinite hx 1)
    have hex_id : IdentDistrib (excursionProcess (fun n x ↦ x n) a₀ k)
        (excursionProcess (fun n x ↦ x n) a₀ 0) P₀ P₀ :=
      ⟨aemeasurable_excursionProcess (fun i ↦ (measurable_pi_apply i).aemeasurable) a₀
          (measurableSet_singleton a₀) k,
        aemeasurable_excursionProcess (fun i ↦ (measurable_pi_apply i).aemeasurable) a₀
          (measurableSet_singleton a₀) 0,
        hk.trans h0.symm⟩
    exact hex_id.comp hR_meas
  have hslln := ProbabilityTheory.strong_law_ae_real Y hY0_int hindep hident
  have hocc : ∀ᵐ ω ∂P₀,
      Tendsto (fun n : ℕ ↦ (visitCount (fun k ↦ ω (k + 1)) a₀ n : ℝ) / (n : ℝ))
        atTop (𝓝 (κ.meanReturnTime a₀)⁻¹.toReal) :=
    κ.ae_tendsto_visitCount_div_markovChainLaw_dirac a₀
  filter_upwards [h0_ae, hinf_ae, hslln, hocc] with ω hx0 hinf hω_slln hω_occ
  let m (N : ℕ) : ℕ := visitCount (fun k ↦ ω (k + 1)) a₀ N
  let μ : ℝ := (κ.meanReturnTime a₀).toReal
  have hpi_a0_pos : 0 < π.real {a₀} := by
    have ha0 := hπ.apply_singleton_pos a₀
    exact ENNReal.toReal_pos ha0.ne' (measure_ne_top _ _)
  have hinv_eq : (κ.meanReturnTime a₀)⁻¹.toReal = μ⁻¹ := ENNReal.toReal_inv _
  have hμinv_pos : 0 < μ⁻¹ := by
    have hm := congrArg ENNReal.toReal (hπ.apply_singleton_eq_inv_meanReturnTime a₀)
    change π.real {a₀} = (κ.meanReturnTime a₀)⁻¹.toReal at hm
    rw [hinv_eq] at hm
    linarith
  have hm_top : Tendsto m atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro K
    have hω_occ' : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 μ⁻¹) := by
      simpa [m, hinv_eq] using hω_occ
    have hgt : ∀ᶠ N in atTop, μ⁻¹ / 2 ≤ (m N : ℝ) / (N : ℝ) :=
      hω_occ'.eventually (le_mem_nhds (by linarith))
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hgt
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt ((K : ℝ) / (μ⁻¹ / 2))
    refine ⟨max 1 (max N₁ N₂), fun N hN ↦ ?_⟩
    have hN1 : 0 < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one
      (le_trans (le_max_left _ _) hN))
    have hfrac := hN₁ N (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN))
    have hN2 : ((K : ℝ) / (μ⁻¹ / 2)) < (N : ℝ) :=
      lt_of_lt_of_le hN₂ (by
        exact_mod_cast le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN))
    have hreal : (K : ℝ) < (m N : ℝ) := by
      have h1 : (K : ℝ) < (μ⁻¹ / 2) * (N : ℝ) := (div_lt_iff₀' (by positivity)).mp hN2
      have h2 : (μ⁻¹ / 2) * (N : ℝ) ≤ (m N : ℝ) := (le_div_iff₀ hN1).mp hfrac
      exact lt_of_lt_of_le h1 h2
    exact_mod_cast hreal.le
  rw [hY0_integral] at hω_slln
  have hm_occ : Tendsto (fun N : ℕ ↦ (m N : ℝ) / (N : ℝ)) atTop (𝓝 μ⁻¹) := by
    simpa [m, hinv_eq] using hω_occ
  have hm1_occ : Tendsto (fun N : ℕ ↦ ((m N + 1 : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 μ⁻¹) := by
    have h1N : Tendsto (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat 1
    simpa only [Nat.cast_add, Nat.cast_one, add_div, add_zero] using hm_occ.add h1N
  have hm_slln :
      Tendsto (fun N : ℕ ↦ (∑ k ∈ Finset.range (m N), Y k ω) / (m N : ℝ))
        atTop (𝓝 (μ * ∫ x, g x ∂π)) :=
    hω_slln.comp hm_top
  have hm1_slln :
      Tendsto (fun N : ℕ ↦ (∑ k ∈ Finset.range (m N + 1), Y k ω) / ((m N + 1 : ℕ) : ℝ))
        atTop (𝓝 (μ * ∫ x, g x ∂π)) :=
    hω_slln.comp ((tendsto_add_atTop_nat 1).comp hm_top)
  have hμ0 : μ ≠ 0 := by
    intro hz
    rw [hz, inv_zero] at hμinv_pos
    exact lt_irrefl 0 hμinv_pos
  have hlow_lim :
      Tendsto (fun N : ℕ ↦ (∑ k ∈ Finset.range (m N), Y k ω) / (N : ℝ))
        atTop (𝓝 (∫ x, g x ∂π)) := by
    have hprod := hm_slln.mul hm_occ
    have hval : (μ * ∫ x, g x ∂π) * μ⁻¹ = ∫ x, g x ∂π := by field_simp [hμ0]
    rw [hval] at hprod
    refine hprod.congr' ?_
    filter_upwards [hm_top.eventually_ge_atTop 1] with N hN
    have hmpos : (m N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hmpos]
  have hup_lim :
      Tendsto (fun N : ℕ ↦ (∑ k ∈ Finset.range (m N + 1), Y k ω) / (N : ℝ))
        atTop (𝓝 (∫ x, g x ∂π)) := by
    have hprod := hm1_slln.mul hm1_occ
    have hval : (μ * ∫ x, g x ∂π) * μ⁻¹ = ∫ x, g x ∂π := by field_simp [hμ0]
    rw [hval] at hprod
    refine hprod.congr' ?_
    filter_upwards with N
    have hmpos : ((m N + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    field_simp [hmpos]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow_lim hup_lim (fun N ↦ ?_) (fun N ↦ ?_)
  · obtain ⟨hle, _⟩ := visitTime_visitCount_sandwich a₀ hx0 hinf N
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N)
    simp_rw [Y, excursionProcess_apply, R]
    rw [sum_excursion_reward_eq g a₀ hx0 hinf (m N)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hle) fun _ _ _ ↦ hg0 _
  · obtain ⟨_, hlt⟩ := visitTime_visitCount_sandwich a₀ hx0 hinf N
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N)
    simp_rw [Y, excursionProcess_apply, R]
    rw [sum_excursion_reward_eq g a₀ hx0 hinf (m N + 1)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hlt.le) fun _ _ _ ↦ hg0 _

private lemma tendsto_cesaro_shift_iterate_iff {α : Type*} (g : α → ℝ) (ω : ℕ → α)
    (k : ℕ) (L : ℝ) :
    Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.range N,
      g (((TauCeti.Probability.shift α)^[k] ω) (n + 1))) / (N : ℝ)) atTop (𝓝 L) ↔
      Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.range N, g (ω (n + 1))) / (N : ℝ))
        atTop (𝓝 L) := by
  have hshift (n : ℕ) :
      ((TauCeti.Probability.shift α)^[k] ω) (n + 1) = ω (n + 1 + k) :=
    shift_iterate_apply k (n + 1) ω
  simp_rw [hshift]
  have hsplit (N : ℕ) (hN : k ≤ N) :
      ∑ n ∈ Finset.range N, g (ω (n + 1)) =
        (∑ n ∈ Finset.range k, g (ω (n + 1))) +
          ∑ n ∈ Finset.range (N - k), g (ω (n + 1 + k)) := by
    rw [← Nat.add_sub_of_le hN, Finset.sum_range_add]
    simp only [Nat.add_sub_cancel_left]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [show k + n + 1 = n + 1 + k by omega]
  constructor
  · intro hs
    have hconst : Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.range k, g (ω (n + 1))) / (N : ℝ))
        atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    have hscale : Tendsto (fun N : ℕ ↦ ((N - k : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
      have hkN : Tendsto (fun N : ℕ ↦ (k : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
        tendsto_const_div_atTop_nhds_zero_nat _
      have hone : Tendsto (fun N : ℕ ↦ (1 : ℝ) - (k : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hkN
      refine hone.congr' ?_
      filter_upwards [eventually_ge_atTop (max k 1)] with N hN
      have hNk : k ≤ N := le_trans (le_max_left _ _) hN
      have hN1 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Nat.cast_sub hNk]
      field_simp [hN1]
    have hsub : Tendsto (fun N : ℕ ↦ N - k) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro M
      refine ⟨M + k, fun N hN ↦ by omega⟩
    have htail := (hs.comp hsub).mul hscale
    rw [mul_one] at htail
    have htot := hconst.add htail
    rw [zero_add] at htot
    refine htot.congr' ?_
    filter_upwards [eventually_ge_atTop (max k 1)] with N hN
    have hNk : k ≤ N := le_trans (le_max_left _ _) hN
    have hN1 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [Function.comp_apply]
    rw [hsplit N hNk, add_div]
    congr 1
    by_cases hNk0 : N - k = 0
    · simp [hNk0]
    · have hNkR : ((N - k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNk0
      field_simp [hN1, hNkR]
  · intro horig
    have hconst : Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.range k, g (ω (n + 1))) / ((N + k : ℕ) : ℝ))
        atTop (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat _).comp (tendsto_add_atTop_nat k)
    have hscale : Tendsto (fun N : ℕ ↦ ((N + k : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
      have hkN : Tendsto (fun N : ℕ ↦ (k : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
        tendsto_const_div_atTop_nhds_zero_nat _
      have hone : Tendsto (fun N : ℕ ↦ (1 : ℝ) + (k : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hkN
      refine hone.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN1 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Nat.cast_add]
      field_simp [hN1]
    have hdiff := (horig.comp (tendsto_add_atTop_nat k)).sub hconst
    rw [sub_zero] at hdiff
    have hprod := hdiff.mul hscale
    rw [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN1 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hNk1 : ((N + k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hs := hsplit (N + k) (Nat.le_add_left k N)
    simp only [Nat.add_sub_cancel] at hs
    simp only [Function.comp_apply]
    rw [hs, add_div, add_sub_cancel_left]
    field_simp [hN1, hNk1]

/-- **Stationary Probability Equals Reciprocal Mean Return Time** (Wasserman, Theorem 23.25):
for an irreducible Markov chain with stationary distribution `π`, `π {j} = (κ.meanReturnTime j)⁻¹`
and `π.real {j} = (κ.meanReturnTime j)⁻¹.toReal` for every state `j`. -/
theorem stationary_prob_eq_inv_meanReturnTime {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (κ : Kernel α α) [IsMarkovKernel κ]
    [Kernel.IsIrreducible Measure.count κ] {π : Measure α}
    (hπ : IsStationaryDistribution κ π) (j : α) :
    π {j} = (κ.meanReturnTime j)⁻¹ ∧
      π.real {j} = (κ.meanReturnTime j)⁻¹.toReal := by
  have := hπ.1
  have h := hπ.2.apply_singleton_eq_inv_meanReturnTime j
  exact ⟨h, congrArg ENNReal.toReal h⟩

/-- **Markov Chain Ergodic Theorem for `L¹(π)` Functions** (Wasserman, Theorem 23.25):
for any irreducible Markov chain with stationary probability distribution `π` (`κ` need not be
aperiodic), every `π`-integrable observable `g` (`Integrable g π`), and every finite initial
measure `ν`, almost surely `(1 / N) ∑_{n=1}^N g(X_n) → ∫ g dπ`. -/
theorem ergodic_average_tendsto_ae_of_integrable {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [Nonempty α] (κ : Kernel α α) [IsMarkovKernel κ]
    [Kernel.IsIrreducible Measure.count κ] {π : Measure α} [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) (ν : Measure α) [IsFiniteMeasure ν] {g : α → ℝ}
    (hg : Integrable g π) :
    ∀ᵐ ω ∂markovChainLaw ν κ,
      Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.range N, g (ω (n + 1))) / (N : ℝ))
        atTop (𝓝 (∫ x, g x ∂π)) := by
  classical
  have := Kernel.countable_of_isIrreducible_count (κ := κ)
  obtain ⟨a₀⟩ := ‹Nonempty α›
  let pos : α → ℝ := fun x ↦ max (g x) 0
  let neg : α → ℝ := fun x ↦ max (-g x) 0
  have hpos_int : Integrable pos π := hg.pos_part
  have hneg_int : Integrable neg π := hg.neg_part
  have hpos_dirac :=
    ergodic_average_tendsto_ae_dirac_nonneg κ hπ a₀ (fun _ ↦ le_max_right _ _) hpos_int
  have hneg_dirac :=
    ergodic_average_tendsto_ae_dirac_nonneg κ hπ a₀ (fun _ ↦ le_max_right _ _) hneg_int
  have hg_dirac :
      ∀ᵐ ω ∂markovChainLaw (Measure.dirac a₀) κ,
        Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.range N, g (ω (n + 1))) / (N : ℝ))
          atTop (𝓝 (∫ x, g x ∂π)) := by
    filter_upwards [hpos_dirac, hneg_dirac] with ω hωp hωn
    have hdiff := hωp.sub hωn
    rw [← integral_sub hpos_int hneg_int] at hdiff
    have hg_eq : (fun x ↦ pos x - neg x) = g := by
      funext x
      exact max_zero_sub_max_neg_zero_eq_self (g x)
    rw [hg_eq] at hdiff
    refine hdiff.congr fun N ↦ ?_
    simp only [← sub_div, ← Finset.sum_sub_distrib, max_zero_sub_max_neg_zero_eq_self]
  let σ := successiveVisit (fun n (x : ℕ → α) ↦ x n) a₀ 0
  have hσ : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ α)) σ :=
    Filtration.adapted_piLE.isStoppingTime_successiveVisit (measurableSet_singleton a₀) 0
  have hθ : Measurable (stoppedValue (fun n ↦ (TauCeti.Probability.shift α)^[n]) σ) :=
    measurable_stoppedValue_of_countable (fun n ↦ measurable_shift_iterate n) hσ.measurable'
  let B : Set (ℕ → α) := {x |
    Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.range N, g (x (n + 1))) / (N : ℝ))
      atTop (𝓝 (∫ y, g y ∂π))}
  have hB : MeasurableSet B := by
    refine measurableSet_tendsto (𝓝 (∫ y, g y ∂π)) fun N ↦ ?_
    exact (Finset.measurable_sum (Finset.range N) fun n _ ↦
      (measurable_of_countable g).comp (measurable_pi_apply (n + 1))).div_const _
  have hlaw := Measure.markovChainLaw_restrict_map_successiveVisit_eq_smul ν κ a₀ 0
  have hfuture : ∀ᵐ x ∂(markovChainLaw ν κ).restrict {x | σ x ≠ ⊤},
      stoppedValue (fun n ↦ (TauCeti.Probability.shift α)^[n]) σ x ∈ B := by
    apply (ae_map_iff hθ.aemeasurable hB).1
    rw [hlaw]
    exact Measure.ae_smul_measure hg_dirac _
  have hS : MeasurableSet {x | σ x ≠ ⊤} :=
    measurableSet_setOf_successiveVisit_ne_top (fun n ↦ measurable_pi_apply n)
      (measurableSet_singleton a₀) 0
  have hhit_ae : ∀ᵐ ω ∂markovChainLaw ν κ,
      hittingAfter (fun n ω ↦ ω n) {a₀} 0 ω ≠ ⊤ :=
    (hπ.isPositiveRecurrent a₀).isRecurrent.ae_hittingAfter_ne_top_of_isIrreducible ν a₀
  filter_upwards [(ae_restrict_iff' hS).1 hfuture, hhit_ae] with x hx_fut hx_hit
  have hfin : σ x ≠ ⊤ := by simpa only [σ, successiveVisit_zero] using hx_hit
  obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hfin
  have hsh := hx_fut hfin
  simp only [stoppedValue, ← hk, WithTop.untopD_coe] at hsh
  exact (tendsto_cesaro_shift_iterate_iff g x k (∫ y, g y ∂π)).mp hsh

/-- **Ergodic Theorem & Convergence to Stationary Distribution for `L¹(π)` Observables**
(Wasserman, Theorem 23.25): an irreducible ergodic Markov chain admits a unique stationary
probability distribution `π` satisfying `π.real {j} = (κ.meanReturnTime j)⁻¹.toReal` for every
`j`, has limiting distribution `HasLimitingDistribution κ π`, converges in total variation from
every initial probability measure, and satisfies `(1 / N) ∑_{n=1}^N g(X_n) → ∫ g dπ` almost surely
for every `π`-integrable function `g ∈ L¹(π)` (`Integrable g π`) and every finite initial
measure `ν`. -/
theorem ergodic_markov_chain_convergence_integrable {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [Nonempty α] (κ : Kernel α α) [IsMarkovKernel κ]
    [Kernel.IsIrreducible Measure.count κ] (herg : IsErgodicChain κ) :
    ∃ π : Measure α, IsStationaryDistribution κ π ∧
      (∀ π' : Measure α, IsStationaryDistribution κ π' → π' = π) ∧
      (∀ j : α, π.real {j} = (κ.meanReturnTime j)⁻¹.toReal) ∧
      HasLimitingDistribution κ π ∧
      (∀ (ν : Measure α) [IsProbabilityMeasure ν],
        Tendsto (fun n : ℕ ↦ tvDist ((κ ^ n) ∘ₘ ν) π) atTop (𝓝 0)) ∧
      (∀ (ν : Measure α) [IsFiniteMeasure ν] {g : α → ℝ},
        Integrable g π →
          ∀ᵐ ω ∂markovChainLaw ν κ,
            Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.range N, g (ω (n + 1))) / (N : ℝ))
              atTop (𝓝 (∫ x, g x ∂π))) := by
  obtain ⟨π, hprob, hinv, huniq, hlim, htv, _⟩ := ergodic_markov_chain_convergence κ herg
  refine ⟨π, ⟨hprob, hinv⟩, fun π' hπ' ↦ huniq π' hπ'.1 hπ'.2, fun j ↦ ?_, hlim, htv, ?_⟩
  · exact (stationary_prob_eq_inv_meanReturnTime κ ⟨hprob, hinv⟩ j).2
  · intro ν _ g hg
    exact ergodic_average_tendsto_ae_of_integrable κ hinv ν hg

end StationarityAndErgodicTheorem

section PoissonProcesses

/-- **Poisson Process Increments & Moments** (Wasserman, Definition 23.32 & Theorem 23.33):
if `N` is a Poisson random measure on `ℝ` with locally finite intensity measure
`Λ = volume.withDensity λ` (for measurable `λ : ℝ → ℝ≥0∞`), then for disjoint measurable sets
`A i` with finite integrated intensity `Λ (A i) < ∞`, the integer counts `⌊(N · (A i)).toNNReal⌋₊`
are mutually independent and each follows `poissonMeasure ((Λ (A i)).toNNReal)`, with
expectation and variance both equal to `(Λ (A i)).toReal`. -/
theorem poisson_random_measure_increments_and_moments {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Measure ℝ} {Λ : Measure ℝ}
    (hN : IsPoissonRandomMeasure P N Λ) :
    (∀ (n : ℕ) (A : Fin n → Set ℝ), (∀ i, MeasurableSet (A i)) →
      (∀ i, Λ (A i) < ∞) → Pairwise (fun i j ↦ Disjoint (A i) (A j)) →
        iIndepFun (fun i ω ↦ (⌊(N ω (A i)).toNNReal⌋₊ : ℕ)) P) ∧
      (∀ {A : Set ℝ}, MeasurableSet A → Λ A < ∞ →
        HasLaw (fun ω ↦ ⌊(N ω A).toNNReal⌋₊) (poissonMeasure (Λ A).toNNReal) P ∧
          (∫ ω, (⌊(N ω A).toNNReal⌋₊ : ℝ) ∂P = (Λ A).toReal) ∧
          variance (fun ω ↦ (⌊(N ω A).toNNReal⌋₊ : ℝ)) P = (Λ A).toReal) := by
  refine ⟨fun n A hA hfin hdisj ↦ ?_, fun {A} hA hfin ↦ ?_⟩
  · have hmeas : Measurable (fun z : ℝ≥0∞ ↦ ⌊z.toNNReal⌋₊) := by fun_prop
    exact (hN.iIndepFun hA hfin hdisj).comp (fun _ z ↦ ⌊z.toNNReal⌋₊) fun _ ↦ hmeas
  · have hlaw := hN.hasLaw_natFloor hA hfin
    have hlawR : HasLaw (fun ω ↦ (⌊(N ω A).toNNReal⌋₊ : ℝ))
        ((poissonMeasure (Λ A).toNNReal).map (Nat.cast : ℕ → ℝ)) P :=
      (hasLaw_map (P := poissonMeasure (Λ A).toNNReal)
        (Measurable.of_discrete : Measurable (Nat.cast : ℕ → ℝ)).aemeasurable).comp hlaw
    refine ⟨hlaw, ?_, ?_⟩
    · rw [hlawR.integral_eq, integral_id_map_cast_poissonMeasure]
      rfl
    · rw [hlawR.variance_eq, variance_id_map_cast_poissonMeasure]
      rfl

/-- **Intensity Measure of a Poisson Process** (Wasserman, Definition 23.32):
for a nonnegative intensity rate function `lam : ℝ≥0 → ℝ≥0`, `intensityMeasure lam` is the
measure `A ↦ ∫ t in A, lam t ∂nnvolume` on `ℝ≥0`. -/
noncomputable def intensityMeasure (lam : ℝ≥0 → ℝ≥0) : Measure ℝ≥0 :=
  TauCeti.nnvolume.withDensity fun t ↦ (lam t : ℝ≥0∞)

/-- **Integrated Intensity on `(s, t]`** (Wasserman, Definition 23.32 & Theorem 23.33):
`integratedIntensity lam s t` is the finite nonnegative real mass
`(intensityMeasure lam (Ioc s t)).toNNReal`, equal to `∫_{s}^{t} lam(u) du` for continuous `lam`
and `s ≤ t`. -/
noncomputable def integratedIntensity (lam : ℝ≥0 → ℝ≥0) (s t : ℝ≥0) : ℝ≥0 :=
  (intensityMeasure lam (Ioc s t)).toNNReal

/-- `intensityMeasure lam` assigns zero mass to `{0}`. -/
theorem intensityMeasure_singleton_zero (lam : ℝ≥0 → ℝ≥0) :
    intensityMeasure lam {0} = 0 := by
  rw [intensityMeasure, withDensity_apply _ (measurableSet_singleton 0)]
  have h0 : TauCeti.nnvolume ({0} : Set ℝ≥0) = 0 := by
    have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' {0} = ({0} : Set ℝ≥0) := by
      ext x
      simp
    rw [← hpre, ← Measure.map_apply measurable_coe_nnreal_real (measurableSet_singleton 0),
      TauCeti.map_coe_nnvolume, Measure.restrict_apply (measurableSet_singleton 0)]
    exact measure_mono_null Set.inter_subset_left (measure_singleton 0)
  simp [Measure.restrict_eq_zero.mpr h0]

/-- For a continuous rate `lam : ℝ≥0 → ℝ≥0` and `s ≤ t`, the intensity measure of `Ioc s t` equals
the Lebesgue/interval integral `∫ u in (s : ℝ)..(t : ℝ), lam u.toNNReal` in `ℝ≥0∞`. -/
theorem intensityMeasure_Ioc_eq {lam : ℝ≥0 → ℝ≥0} (hlam : Continuous lam)
    {s t : ℝ≥0} (hst : s ≤ t) :
    intensityMeasure lam (Ioc s t) =
      ENNReal.ofReal (∫ u in (s : ℝ)..(t : ℝ), (lam u.toNNReal : ℝ)) := by
  let f : ℝ → ℝ := fun u ↦ (lam u.toNNReal : ℝ)
  have hf_cont : Continuous f := NNReal.continuous_coe.comp (hlam.comp continuous_real_toNNReal)
  have hf_nn : 0 ≤ᵐ[volume.restrict (Ioc (s : ℝ) (t : ℝ))] f :=
    ae_of_all _ fun u ↦ NNReal.coe_nonneg _
  have hf_int : IntegrableOn f (Ioc (s : ℝ) (t : ℝ)) volume :=
    hf_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [intervalIntegral.integral_of_le (by exact_mod_cast hst),
    ofReal_integral_eq_lintegral_ofReal hf_int hf_nn]
  have hsub : Ioc (s : ℝ) (t : ℝ) ⊆ Ici (0 : ℝ) := fun u hu ↦ le_trans s.coe_nonneg hu.1.le
  rw [← Measure.restrict_restrict_of_subset hsub, ← TauCeti.map_coe_nnvolume]
  have hf_meas : Measurable (fun u ↦ ENNReal.ofReal (f u)) :=
    ENNReal.measurable_ofReal.comp hf_cont.measurable
  rw [setLIntegral_map measurableSet_Ioc hf_meas measurable_coe_nnreal_real]
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Ioc (s : ℝ) (t : ℝ) = Ioc s t := by
    ext x
    simp
  rw [hpre, intensityMeasure, withDensity_apply _ measurableSet_Ioc]
  refine setLIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
  simp [f]

/-- For a continuous rate `lam : ℝ≥0 → ℝ≥0` and `s ≤ t`, `(integratedIntensity lam s t : ℝ)` equals
`∫ u in (s : ℝ)..(t : ℝ), (lam u.toNNReal : ℝ)`. -/
theorem integratedIntensity_coe_eq {lam : ℝ≥0 → ℝ≥0} (hlam : Continuous lam)
    {s t : ℝ≥0} (hst : s ≤ t) :
    (integratedIntensity lam s t : ℝ) = ∫ u in (s : ℝ)..(t : ℝ), (lam u.toNNReal : ℝ) := by
  have hnonneg : 0 ≤ ∫ u in (s : ℝ)..(t : ℝ), (lam u.toNNReal : ℝ) :=
    intervalIntegral.integral_nonneg (by exact_mod_cast hst) fun _ _ ↦ NNReal.coe_nonneg _
  rw [integratedIntensity, intensityMeasure_Ioc_eq hlam hst]
  exact ENNReal.toReal_ofReal hnonneg

/-- For any continuous rate `lam : ℝ≥0 → ℝ≥0`, `intensityMeasure lam` is locally finite. -/
theorem isLocallyFiniteMeasure_intensityMeasure {lam : ℝ≥0 → ℝ≥0} (hlam : Continuous lam) :
    IsLocallyFiniteMeasure (intensityMeasure lam) := by
  refine ⟨fun x ↦ ⟨Iio (x + 1), Iio_mem_nhds (lt_add_one x), ?_⟩⟩
  have hsub : Iio (x + 1) ⊆ {0} ∪ Ioc 0 (x + 1) := by
    intro y hy
    rcases eq_or_ne y 0 with rfl | hy0
    · exact Or.inl rfl
    · exact Or.inr ⟨pos_iff_ne_zero.mpr hy0, le_of_lt hy⟩
  calc
    intensityMeasure lam (Iio (x + 1))
      ≤ intensityMeasure lam ({0} ∪ Ioc 0 (x + 1)) := measure_mono hsub
    _ ≤ intensityMeasure lam {0} + intensityMeasure lam (Ioc 0 (x + 1)) := measure_union_le _ _
    _ < ∞ := by
      rw [intensityMeasure_singleton_zero, zero_add,
        intensityMeasure_Ioc_eq hlam (zero_le : (0 : ℝ≥0) ≤ x + 1)]
      exact ENNReal.ofReal_lt_top

/-- For a constant intensity `lam ≡ r`, `integratedIntensity (fun _ ↦ r) s t = r * (t - s)`. -/
theorem integratedIntensity_const (r s t : ℝ≥0) :
    integratedIntensity (fun _ ↦ r) s t = r * (t - s) := by
  have hmeas : intensityMeasure (fun _ ↦ r) = (r : ℝ≥0∞) • TauCeti.nnvolume := by
    ext A _
    simp [intensityMeasure, withDensity_const]
  rw [integratedIntensity, hmeas, TauCeti.smul_nnvolume_Ioc, ENNReal.toNNReal_coe]

/-- **Inhomogeneous Poisson Process on `ℝ≥0`** (Wasserman, Definition 23.32):
an `ℕ`-valued counting process `N : ℝ≥0 → Ω → ℕ` on a probability space `(Ω, P)` starting at `0`
a.e., with independent nondecreasing increments, right-sided infinitesimal arrival rate `lam t`
(`P(N(t+h) - N(t) = 1) / h → lam t` and `P(N(t+h) - N(t) ≥ 2) / h → 0` as `h ↓ 0`), and left
stochastic continuity (`P(N(t) - N(s) ≠ 0) → 0` as `s ↑ t`). -/
structure IsInhomogeneousPoissonProcess {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (N : ℝ≥0 → Ω → ℕ) (lam : ℝ≥0 → ℝ≥0) : Prop where
  isProb : IsProbabilityMeasure P
  aemeasurable : ∀ t : ℝ≥0, AEMeasurable (N t) P
  zero_ae : ∀ᵐ ω ∂P, N 0 ω = 0
  indepIncrements : HasIndepIncrements N P
  mono_ae : ∀ {s t : ℝ≥0}, s ≤ t → ∀ᵐ ω ∂P, N s ω ≤ N t ω
  tendsto_eq_one_div :
    ∀ t : ℝ≥0,
      Tendsto (fun h : ℝ≥0 ↦ P.real {ω | N (t + h) ω - N t ω = 1} / (h : ℝ))
        (𝓝[>] 0) (𝓝 (lam t : ℝ))
  tendsto_two_le_div :
    ∀ t : ℝ≥0,
      Tendsto (fun h : ℝ≥0 ↦ P.real {ω | 2 ≤ N (t + h) ω - N t ω} / (h : ℝ))
        (𝓝[>] 0) (𝓝 0)
  tendsto_left_ne_zero :
    ∀ t : ℝ≥0, Tendsto (fun s : ℝ≥0 ↦ P.real {ω | N t ω - N s ω ≠ 0}) (𝓝[<] t) (𝓝 0)

/-- **Poisson Distribution of Inhomogeneous Increments** (Wasserman, Theorem 23.33):
directly from the infinitesimal axioms in `IsInhomogeneousPoissonProcess`, for continuous rate
`lam : ℝ≥0 → ℝ≥0` and `s ≤ t`, the increment `N(t) - N(s)` follows
`Poisson(∫_{s}^{t} lam(u) du)` (proved via the probability generating function ODE). -/
theorem IsInhomogeneousPoissonProcess.hasLaw_sub_poissonMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℝ≥0 → Ω → ℕ} {lam : ℝ≥0 → ℝ≥0}
    (hN : IsInhomogeneousPoissonProcess P N lam) (hlam : Continuous lam)
    {s t : ℝ≥0} (hst : s ≤ t) :
    HasLaw (fun ω ↦ N t ω - N s ω) (poissonMeasure (integratedIntensity lam s t)) P := by
  have := hN.isProb
  let Δ : ℝ≥0 → ℝ≥0 → Ω → ℕ := fun a b ω ↦ N b ω - N a ω
  have hΔ_meas (a b : ℝ≥0) : AEMeasurable (Δ a b) P :=
    (hN.aemeasurable b).sub (hN.aemeasurable a)
  refine ⟨hΔ_meas s t, ?_⟩
  refine measure_eq_of_pgf_eqOn fun z hz ↦ ?_
  have hz_abs : |z| ≤ 1 := abs_le.mpr ⟨le_of_lt hz.1, le_of_lt hz.2⟩
  rw [pgf_map (hΔ_meas s t) z]
  let φ : ℝ → ℝ := fun u ↦ pgf (Δ s u.toNNReal) P z
  let L : ℝ → ℝ := fun u ↦ ∫ x in (s : ℝ)..u, (lam x.toNNReal : ℝ)
  let ψ : ℝ → ℝ := fun u ↦ φ u * Real.exp (-(z - 1) * L u)
  have hfact : ∀ {a b : ℝ≥0}, s ≤ a → a ≤ b →
      pgf (Δ s b) P z = pgf (Δ s a) P z * pgf (Δ a b) P z := by
    intro a b hsa hab
    have hsum_ae : (Δ s b) =ᵐ[P] fun ω ↦ Δ s a ω + Δ a b ω := by
      filter_upwards [hN.mono_ae hsa, hN.mono_ae hab] with ω hω₁ hω₂
      dsimp only [Δ]
      omega
    have hτ : Monotone (![s, a, b] : Fin 3 → ℝ≥0) :=
      Fin.monotone_iff_le_succ.mpr fun i ↦ by
        fin_cases i
        · exact hsa
        · exact hab
    have hind : IndepFun (Δ s a) (Δ a b) P := by
      have hi := hN.indepIncrements 2 ![s, a, b] hτ
      exact hi.indepFun (by decide : (0 : Fin 2) ≠ 1)
    rw [pgf_congr_ae hsum_ae]
    exact IndepFun.pgf_add_of_abs_le_one hind (hΔ_meas s a) (hΔ_meas a b) hz_abs
  have hbound : ∀ a b : ℝ≥0,
      |pgf (Δ a b) P z - 1 - (z - 1) * P.real {ω | Δ a b ω = 1}| ≤
        2 * P.real {ω | 2 ≤ Δ a b ω} := by
    intro a b
    let ν : Measure ℕ := P.map (Δ a b)
    have hle := Measure.abs_pgf_sub_one_sub_mul_le ν hz_abs
    have hpgf : pgf id ν z = pgf (Δ a b) P z := pgf_map (hΔ_meas a b) z
    have h1 : ν.real {1} = P.real {ω | Δ a b ω = 1} := by
      rw [Measure.real_def, Measure.real_def, Measure.map_apply_of_aemeasurable (hΔ_meas a b)
        (measurableSet_singleton 1)]
      rfl
    have h2 : ν.real (Set.Ici 2) = P.real {ω | 2 ≤ Δ a b ω} := by
      rw [Measure.real_def, Measure.real_def, Measure.map_apply_of_aemeasurable (hΔ_meas a b)
        measurableSet_Ici]
      rfl
    simpa only [hpgf, h1, h2] using hle
  have hφ_deriv_Ioi : ∀ {x : ℝ}, (s : ℝ) ≤ x →
      HasDerivWithinAt φ ((z - 1) * (lam x.toNNReal : ℝ) * φ x) (Ioi x) x := by
    intro x hx
    let x₀ : ℝ≥0 := x.toNNReal
    have hx₀_eq : (x₀ : ℝ) = x := Real.coe_toNNReal x (le_trans s.coe_nonneg hx)
    have hsx₀ : s ≤ x₀ := by
      exact_mod_cast (hx₀_eq.symm ▸ hx)
    rw [hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl x)]
    have hlim_h : Tendsto (fun u : ℝ ↦ (u - x).toNNReal) (𝓝[>] x) (𝓝[>] (0 : ℝ≥0)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hsub : Tendsto (fun u : ℝ ↦ (u - x).toNNReal) (𝓝 x) (𝓝 ((x - x).toNNReal)) :=
          (continuous_real_toNNReal.comp (continuous_id.sub continuous_const)).tendsto x
        rw [sub_self, Real.toNNReal_zero] at hsub
        exact hsub.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with u hu
        have hu' : 0 < u - x := sub_pos.mpr hu
        simpa only [Set.mem_Ioi, Real.toNNReal_pos] using hu'
    have hq1 : Tendsto
        (fun u : ℝ ↦ P.real {ω | Δ x₀ (x₀ + (u - x).toNNReal) ω = 1} /
          ((u - x).toNNReal : ℝ) - (lam x₀ : ℝ)) (𝓝[>] x) (𝓝 0) := by
      have h1 := ((hN.tendsto_eq_one_div x₀).comp hlim_h).sub_const (lam x₀ : ℝ)
      simpa only [sub_self, Function.comp_def] using h1
    have hq2 : Tendsto
        (fun u : ℝ ↦ P.real {ω | 2 ≤ Δ x₀ (x₀ + (u - x).toNNReal) ω} /
          ((u - x).toNNReal : ℝ)) (𝓝[>] x) (𝓝 0) :=
      (hN.tendsto_two_le_div x₀).comp hlim_h
    have herr_lim : Tendsto
        (fun u : ℝ ↦ (pgf (Δ x₀ (x₀ + (u - x).toNNReal)) P z - 1) / ((u - x).toNNReal : ℝ) -
          (z - 1) * (lam x₀ : ℝ)) (𝓝[>] x) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by
        simpa only [mul_zero, add_zero, norm_zero, Function.comp_def] using
          (hq2.const_mul 2).add (hq1.norm.const_mul |z - 1|))
      filter_upwards [self_mem_nhdsWithin] with u (hu : x < u)
      let h : ℝ≥0 := (u - x).toNNReal
      have hh : (h : ℝ) = u - x := Real.coe_toNNReal _ (sub_nonneg.mpr hu.le)
      have hhpos : (0 : ℝ) < (h : ℝ) := hh.symm ▸ sub_pos.mpr hu
      have hb := hbound x₀ (x₀ + h)
      have heq :
          (pgf (Δ x₀ (x₀ + h)) P z - 1) / (h : ℝ) - (z - 1) * (lam x₀ : ℝ) =
            ((pgf (Δ x₀ (x₀ + h)) P z - 1 - (z - 1) * P.real {ω | Δ x₀ (x₀ + h) ω = 1}) +
              (z - 1) * (P.real {ω | Δ x₀ (x₀ + h) ω = 1} - (h : ℝ) * (lam x₀ : ℝ))) /
              (h : ℝ) := by
        field_simp [hhpos.ne']
        ring
      rw [Real.norm_eq_abs, heq, abs_div, abs_of_pos hhpos]
      have htri :
          |(pgf (Δ x₀ (x₀ + h)) P z - 1 - (z - 1) * P.real {ω | Δ x₀ (x₀ + h) ω = 1}) +
              (z - 1) * (P.real {ω | Δ x₀ (x₀ + h) ω = 1} - (h : ℝ) * (lam x₀ : ℝ))| ≤
            2 * P.real {ω | 2 ≤ Δ x₀ (x₀ + h) ω} +
              |z - 1| * |P.real {ω | Δ x₀ (x₀ + h) ω = 1} - (h : ℝ) * (lam x₀ : ℝ)| := by
        calc
          _ ≤ |pgf (Δ x₀ (x₀ + h)) P z - 1 - (z - 1) * P.real {ω | Δ x₀ (x₀ + h) ω = 1}| +
              |(z - 1) * (P.real {ω | Δ x₀ (x₀ + h) ω = 1} - (h : ℝ) * (lam x₀ : ℝ))| :=
            abs_add_le _ _
          _ ≤ 2 * P.real {ω | 2 ≤ Δ x₀ (x₀ + h) ω} +
              |z - 1| * |P.real {ω | Δ x₀ (x₀ + h) ω = 1} - (h : ℝ) * (lam x₀ : ℝ)| := by
            rw [abs_mul]
            exact add_le_add_left hb _
      calc
        _ ≤ (2 * P.real {ω | 2 ≤ Δ x₀ (x₀ + h) ω} +
              |z - 1| * |P.real {ω | Δ x₀ (x₀ + h) ω = 1} - (h : ℝ) * (lam x₀ : ℝ)|) / (h : ℝ) :=
          div_le_div_of_nonneg_right htri hhpos.le
        _ = 2 * (P.real {ω | 2 ≤ Δ x₀ (x₀ + h) ω} / (h : ℝ)) +
              |z - 1| * ‖P.real {ω | Δ x₀ (x₀ + h) ω = 1} / (h : ℝ) - (lam x₀ : ℝ)‖ := by
          rw [Real.norm_eq_abs, show P.real {ω | Δ x₀ (x₀ + h) ω = 1} / (h : ℝ) - (lam x₀ : ℝ) =
            (P.real {ω | Δ x₀ (x₀ + h) ω = 1} - (h : ℝ) * (lam x₀ : ℝ)) / (h : ℝ) by
            field_simp [hhpos.ne'], abs_div, abs_of_pos hhpos]
          ring
    have hquot : Tendsto
        (fun u : ℝ ↦ (pgf (Δ x₀ (x₀ + (u - x).toNNReal)) P z - 1) / ((u - x).toNNReal : ℝ))
        (𝓝[>] x) (𝓝 ((z - 1) * (lam x₀ : ℝ))) := by
      simpa only [sub_add_cancel, zero_add] using herr_lim.add_const ((z - 1) * (lam x₀ : ℝ))
    have hmul := hquot.const_mul (φ x)
    rw [mul_comm] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u (hu : x < u)
    let h : ℝ≥0 := (u - x).toNNReal
    have hh : (h : ℝ) = u - x := Real.coe_toNNReal _ (sub_nonneg.mpr hu.le)
    have hu₀ : u.toNNReal = x₀ + h := by
      apply NNReal.coe_injective
      have hx_nonneg : 0 ≤ x := le_trans s.coe_nonneg hx
      rw [Real.coe_toNNReal u (le_trans hx_nonneg hu.le), NNReal.coe_add, hx₀_eq, hh]
      ring
    have hfx : φ u = φ x * pgf (Δ x₀ (x₀ + h)) P z := by
      dsimp only [φ]
      rw [hu₀]
      exact hfact hsx₀ (le_self_add)
    rw [slope_def_field, hfx, hh]
    ring
  have hφ_deriv_Ici : ∀ {x : ℝ}, (s : ℝ) ≤ x →
      HasDerivWithinAt φ ((z - 1) * (lam x.toNNReal : ℝ) * φ x) (Ici x) x :=
    fun hx ↦ (hφ_deriv_Ioi hx).Ici_of_Ioi
  have hf_cont : Continuous (fun y : ℝ ↦ (lam y.toNNReal : ℝ)) :=
    NNReal.continuous_coe.comp (hlam.comp continuous_real_toNNReal)
  have hψ_deriv : ∀ x ∈ Ico (s : ℝ) (t : ℝ), HasDerivWithinAt ψ 0 (Ici x) x := by
    intro x hx
    have hL : HasDerivWithinAt L (lam x.toNNReal : ℝ) (Ici x) x := by
      have hint : IntervalIntegrable (fun y : ℝ ↦ (lam y.toNNReal : ℝ)) volume (s : ℝ) x :=
        hf_cont.intervalIntegrable _ _
      exact (intervalIntegral.integral_hasDerivAt_right hint
        (hf_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hf_cont.continuousAt).hasDerivWithinAt
    have hexp :
        HasDerivWithinAt (fun u ↦ Real.exp (-(z - 1) * L u))
          (Real.exp (-(z - 1) * L x) * (-(z - 1) * (lam x.toNNReal : ℝ))) (Ici x) x :=
      (hL.const_mul (-(z - 1))).exp
    convert (hφ_deriv_Ici hx.1).mul hexp using 1
    ring
  have hφ_cont : ContinuousOn φ (Icc (s : ℝ) (t : ℝ)) := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hsx
    · exact (hφ_deriv_Ici hx.1).continuousWithinAt.mono Icc_subset_Ici_self
    · have hright : Tendsto φ (𝓝[≥] x) (𝓝 (φ x)) := (hφ_deriv_Ici hx.1).continuousWithinAt
      have hleft : Tendsto φ (𝓝[<] x) (𝓝 (φ x)) := by
        let x₀ : ℝ≥0 := x.toNNReal
        have hx₀_eq : (x₀ : ℝ) = x := Real.coe_toNNReal x (le_trans s.coe_nonneg hsx.le)
        have hlim_toNN : Tendsto Real.toNNReal (𝓝[<] x) (𝓝[<] x₀) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · exact (continuous_real_toNNReal.tendsto x).mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with u (hu : u < x)
            change u.toNNReal < x₀
            rw [← NNReal.coe_lt_coe, hx₀_eq]
            rcases le_or_gt 0 u with hu0 | hu0
            · rwa [Real.coe_toNNReal u hu0]
            · rw [Real.toNNReal_of_nonpos hu0.le, NNReal.coe_zero]
              exact lt_of_le_of_lt s.coe_nonneg hsx
        have hlt_zero :
            Tendsto (fun u : ℝ ↦ 4 * P.real {ω | Δ u.toNNReal x₀ ω ≠ 0}) (𝓝[<] x) (𝓝 0) := by
          have hc :
              Tendsto (fun u : ℝ ↦ 4 * ((fun s ↦ P.real {ω | Δ s x₀ ω ≠ 0}) ∘ Real.toNNReal) u)
                (𝓝[<] x) (𝓝 0) := by
            simpa only [mul_zero] using ((hN.tendsto_left_ne_zero x₀).comp hlim_toNN).const_mul 4
          simpa only [Function.comp_def] using hc
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlt_zero
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hsx), self_mem_nhdsWithin]
          with u (hsu : (s : ℝ) < u) (hux : u < x)
        let u₀ : ℝ≥0 := u.toNNReal
        have hu₀_eq : (u₀ : ℝ) = u := Real.coe_toNNReal u (le_trans s.coe_nonneg hsu.le)
        have hsu₀ : s ≤ u₀ := by
          exact_mod_cast (hu₀_eq.symm ▸ hsu.le)
        have hu₀x₀ : u₀ ≤ x₀ := by
          exact_mod_cast (hx₀_eq.symm ▸ hu₀_eq.symm ▸ hux.le)
        have hfx : φ x = φ u * pgf (Δ u₀ x₀) P z := by
          dsimp only [φ]
          exact hfact hsu₀ hu₀x₀
        have hφu_le : |φ u| ≤ 1 := by
          exact (abs_pgf_le (Δ s u₀) (μ := P) hz_abs).trans_eq probReal_univ
        have hdiff_le : |pgf (Δ u₀ x₀) P z - 1| ≤ 4 * P.real {ω | Δ u₀ x₀ ω ≠ 0} := by
          have hb := hbound u₀ x₀
          have h1s : P.real {ω | Δ u₀ x₀ ω = 1} ≤ P.real {ω | Δ u₀ x₀ ω ≠ 0} :=
            measureReal_mono fun ω hω ↦ by simp only [Set.mem_ofPred_eq] at hω ⊢; omega
          have h2s : P.real {ω | 2 ≤ Δ u₀ x₀ ω} ≤ P.real {ω | Δ u₀ x₀ ω ≠ 0} :=
            measureReal_mono fun ω hω ↦ by simp only [Set.mem_ofPred_eq] at hω ⊢; omega
          have hzm : |z - 1| ≤ 2 := by
            rw [abs_le]
            rcases abs_le.mp hz_abs with ⟨hz1, hz2⟩
            constructor <;> linarith
          calc
            |pgf (Δ u₀ x₀) P z - 1|
              ≤ |pgf (Δ u₀ x₀) P z - 1 - (z - 1) * P.real {ω | Δ u₀ x₀ ω = 1}| +
                  |(z - 1) * P.real {ω | Δ u₀ x₀ ω = 1}| := by
                have h := abs_add_le
                  (pgf (Δ u₀ x₀) P z - 1 - (z - 1) * P.real {ω | Δ u₀ x₀ ω = 1})
                  ((z - 1) * P.real {ω | Δ u₀ x₀ ω = 1})
                simpa only [sub_add_cancel] using h
            _ ≤ 2 * P.real {ω | 2 ≤ Δ u₀ x₀ ω} + |z - 1| * P.real {ω | Δ u₀ x₀ ω = 1} := by
                rw [abs_mul, abs_of_nonneg measureReal_nonneg]
                exact add_le_add_left hb _
            _ ≤ 2 * P.real {ω | Δ u₀ x₀ ω ≠ 0} + 2 * P.real {ω | Δ u₀ x₀ ω ≠ 0} := by
                refine add_le_add (mul_le_mul_of_nonneg_left h2s (by norm_num)) ?_
                exact mul_le_mul hzm h1s measureReal_nonneg (by norm_num)
            _ = 4 * P.real {ω | Δ u₀ x₀ ω ≠ 0} := by ring
        calc
          ‖φ u - φ x‖ = |φ u - φ x| := Real.norm_eq_abs _
          _ = |-(φ u * (pgf (Δ u₀ x₀) P z - 1))| := by
              congr 1
              rw [hfx]
              ring
          _ = |φ u| * |pgf (Δ u₀ x₀) P z - 1| := by rw [abs_neg, abs_mul]
          _ ≤ 1 * (4 * P.real {ω | Δ u₀ x₀ ω ≠ 0}) :=
              mul_le_mul hφu_le hdiff_le (abs_nonneg _) zero_le_one
          _ = 4 * P.real {ω | Δ u.toNNReal x₀ ω ≠ 0} := by rw [one_mul]
      have hcont_at : ContinuousAt φ x := by
        rw [ContinuousAt, ← nhdsLT_sup_nhdsGE x]
        exact hleft.sup hright
      exact hcont_at.continuousWithinAt
  have hL_cont : ContinuousOn L (Icc (s : ℝ) (t : ℝ)) := by
    intro x _
    have hint : IntervalIntegrable (fun y : ℝ ↦ (lam y.toNNReal : ℝ)) volume (s : ℝ) x :=
      hf_cont.intervalIntegrable _ _
    exact (intervalIntegral.integral_hasDerivAt_right hint
      (hf_cont.stronglyMeasurableAtFilter volume (𝓝 x))
      hf_cont.continuousAt).continuousAt.continuousWithinAt
  have hψ_cont : ContinuousOn ψ (Icc (s : ℝ) (t : ℝ)) :=
    hφ_cont.mul (Real.continuous_exp.comp_continuousOn (hL_cont.const_mul (-(z - 1))))
  have hconst := constant_of_has_deriv_right_zero hψ_cont hψ_deriv (t : ℝ)
    ⟨by exact_mod_cast hst, le_rfl⟩
  have hφ_s : φ (s : ℝ) = 1 := by
    dsimp only [φ, Δ]
    rw [Real.toNNReal_coe]
    have hz0 : (fun ω ↦ N s ω - N s ω) = fun _ ↦ (0 : ℕ) := funext fun _ ↦ Nat.sub_self _
    rw [hz0, pgf_const, probReal_univ, pow_zero, mul_one]
  have hψ_s : ψ (s : ℝ) = 1 := by
    simp only [ψ, hφ_s, L, intervalIntegral.integral_same, mul_zero, Real.exp_zero, mul_one]
  rw [hψ_s] at hconst
  have hφ_t : pgf (Δ s t) P z = Real.exp ((z - 1) * L (t : ℝ)) := by
    have ht0 : φ (t : ℝ) = pgf (Δ s t) P z := by
      dsimp only [φ]
      rw [Real.toNNReal_coe]
    have hconst' : φ (t : ℝ) * Real.exp (-(z - 1) * L (t : ℝ)) = 1 := hconst
    calc
      pgf (Δ s t) P z = φ (t : ℝ) := ht0.symm
      _ = (φ (t : ℝ) * Real.exp (-(z - 1) * L (t : ℝ))) * Real.exp ((z - 1) * L (t : ℝ)) := by
          rw [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
      _ = Real.exp ((z - 1) * L (t : ℝ)) := by rw [hconst', one_mul]
  rw [hφ_t, pgf_poissonMeasure, integratedIntensity_coe_eq hlam hst]
  dsimp only [L]
  rw [mul_comm]

/-- For a continuous rate `lam`, the count `N t` at time `t` of an inhomogeneous Poisson process
follows `Poisson(integratedIntensity lam 0 t)`. -/
theorem IsInhomogeneousPoissonProcess.hasLaw_at_poissonMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℝ≥0 → Ω → ℕ} {lam : ℝ≥0 → ℝ≥0}
    (hN : IsInhomogeneousPoissonProcess P N lam) (hlam : Continuous lam) (t : ℝ≥0) :
    HasLaw (N t) (poissonMeasure (integratedIntensity lam 0 t)) P := by
  refine (hN.hasLaw_sub_poissonMeasure hlam bot_le).congr ?_
  filter_upwards [hN.zero_ae] with ω hω
  simp [hω]

/-- **Mean and Variance of Inhomogeneous Poisson Increments** (Wasserman, Theorem 23.33):
for an inhomogeneous Poisson process with continuous rate `lam` and `s ≤ t`, `N(t) - N(s)` follows
`Poisson(∫_{s}^{t} lam(u) du)` with both expectation and variance equal to `∫_{s}^{t} lam(u) du`. -/
theorem IsInhomogeneousPoissonProcess.hasLaw_and_moments_sub {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℝ≥0 → Ω → ℕ} {lam : ℝ≥0 → ℝ≥0}
    (hN : IsInhomogeneousPoissonProcess P N lam) (hlam : Continuous lam)
    {s t : ℝ≥0} (hst : s ≤ t) :
    HasLaw (fun ω ↦ N t ω - N s ω) (poissonMeasure (integratedIntensity lam s t)) P ∧
      (∫ ω, ((N t ω - N s ω : ℕ) : ℝ) ∂P = ∫ u in (s : ℝ)..(t : ℝ), (lam u.toNNReal : ℝ)) ∧
      variance (fun ω ↦ ((N t ω - N s ω : ℕ) : ℝ)) P =
        ∫ u in (s : ℝ)..(t : ℝ), (lam u.toNNReal : ℝ) := by
  have hlaw := hN.hasLaw_sub_poissonMeasure hlam hst
  have hlawR : HasLaw (fun ω ↦ ((N t ω - N s ω : ℕ) : ℝ))
      ((poissonMeasure (integratedIntensity lam s t)).map (Nat.cast : ℕ → ℝ)) P :=
    (hasLaw_map (P := poissonMeasure (integratedIntensity lam s t))
      (Measurable.of_discrete : Measurable (Nat.cast : ℕ → ℝ)).aemeasurable).comp hlaw
  refine ⟨hlaw, ?_, ?_⟩
  · rw [hlawR.integral_eq, integral_id_map_cast_poissonMeasure, integratedIntensity_coe_eq hlam hst]
  · rw [hlawR.variance_eq, variance_id_map_cast_poissonMeasure, integratedIntensity_coe_eq hlam hst]

/-- **From Infinitesimal Counting Process to Poisson Random Measure**
(Wasserman, Definitions 23.32 & Theorem 23.33):
any random measure `M` on `ℝ≥0` whose cumulative counts `M ω (Iic t)` agree a.s. with an
inhomogeneous Poisson process `N` of continuous rate `lam` is a Poisson random measure with
intensity `intensityMeasure lam`. -/
theorem IsInhomogeneousPoissonProcess.isPoissonRandomMeasure_of_count
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℝ≥0 → Ω → ℕ}
    {M : Ω → Measure ℝ≥0} {lam : ℝ≥0 → ℝ≥0}
    (hN : IsInhomogeneousPoissonProcess P N lam) (hlam : Continuous lam)
    (hM : Measurable M) (hcount : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, M ω (Iic t) = (N t ω : ℝ≥0∞)) :
    IsPoissonRandomMeasure P M (intensityMeasure lam) := by
  have := isLocallyFiniteMeasure_intensityMeasure hlam
  exact isPoissonRandomMeasure_of_count_increments (intensityMeasure_singleton_zero lam)
    hM hcount hN.zero_ae hN.indepIncrements fun _ _ hst ↦ hN.hasLaw_sub_poissonMeasure hlam hst

/-- **From Poisson Random Measure to Infinitesimal Counting Process** (Wasserman, Theorem 23.33):
for a continuous rate `lam`, the counting process `t ↦ ⌊(M · (Ioc 0 t)).toNNReal⌋₊` of any
Poisson random measure `M` of intensity `intensityMeasure lam` is an inhomogeneous Poisson process
with rate `lam`. -/
theorem isInhomogeneousPoissonProcess_of_isPoissonRandomMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : Ω → Measure ℝ≥0} {lam : ℝ≥0 → ℝ≥0}
    (hlam : Continuous lam) (hM : IsPoissonRandomMeasure P M (intensityMeasure lam)) :
    IsInhomogeneousPoissonProcess P (fun t ω ↦ ⌊(M ω (Ioc 0 t)).toNNReal⌋₊) lam := by
  have := hM.isProbabilityMeasure
  have := isLocallyFiniteMeasure_intensityMeasure hlam
  let N : ℝ≥0 → Ω → ℕ := fun t ω ↦ ⌊(M ω (Ioc 0 t)).toNNReal⌋₊
  have hf_cont : Continuous (fun u : ℝ ↦ (lam u.toNNReal : ℝ)) :=
    NNReal.continuous_coe.comp (hlam.comp continuous_real_toNNReal)
  have hIoc_coe : ∀ {a b : ℝ≥0}, a ≤ b →
      (integratedIntensity lam a b : ℝ) = ∫ u in (a : ℝ)..(b : ℝ), (lam u.toNNReal : ℝ) :=
    fun hab ↦ integratedIntensity_coe_eq hlam hab
  have ha_tendsto_zero : ∀ t : ℝ≥0,
      Tendsto (fun h : ℝ≥0 ↦ (integratedIntensity lam t (t + h) : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    intro t
    let L : ℝ → ℝ := fun u ↦ ∫ x in (t : ℝ)..u, (lam x.toNNReal : ℝ)
    have hL : ContinuousAt L (t : ℝ) :=
      (intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable _ _)
        (hf_cont.stronglyMeasurableAtFilter volume (𝓝 (t : ℝ))) hf_cont.continuousAt).continuousAt
    have hcomp : Tendsto (fun h : ℝ≥0 ↦ L ((t : ℝ) + (h : ℝ))) (𝓝[>] 0) (𝓝 (L (t : ℝ))) := by
      have hsum : Tendsto (fun h : ℝ≥0 ↦ (t : ℝ) + (h : ℝ)) (𝓝 0) (𝓝 ((t : ℝ) + (0 : ℝ))) :=
        (tendsto_const_nhds (x := (t : ℝ))).add NNReal.continuous_coe.continuousAt
      rw [add_zero] at hsum
      exact (hL.tendsto.comp hsum).mono_left nhdsWithin_le_nhds
    simp only [L, intervalIntegral.integral_same] at hcomp
    refine hcomp.congr' ?_
    filter_upwards with h
    rw [hIoc_coe le_self_add, NNReal.coe_add]
  have ha_div : ∀ t : ℝ≥0,
      Tendsto (fun h : ℝ≥0 ↦ (integratedIntensity lam t (t + h) : ℝ) / (h : ℝ))
        (𝓝[>] 0) (𝓝 (lam t : ℝ)) := by
    intro t
    let L : ℝ → ℝ := fun u ↦ ∫ x in (t : ℝ)..u, (lam x.toNNReal : ℝ)
    have hL : HasDerivAt L (lam t : ℝ) (t : ℝ) := by
      simpa only [Real.toNNReal_coe] using intervalIntegral.integral_hasDerivAt_right
        (hf_cont.intervalIntegrable _ _)
        (hf_cont.stronglyMeasurableAtFilter volume (𝓝 (t : ℝ))) hf_cont.continuousAt
    have hslope : Tendsto (slope L (t : ℝ)) (𝓝[>] (t : ℝ)) (𝓝 (lam t : ℝ)) := by
      rw [← hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl (t : ℝ))]
      exact hL.hasDerivWithinAt
    have hshift : Tendsto (fun h : ℝ≥0 ↦ (t : ℝ) + (h : ℝ)) (𝓝[>] 0) (𝓝[>] (t : ℝ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hs := (tendsto_const_nhds (x := (t : ℝ))).add
          (NNReal.continuous_coe.continuousAt (x := (0 : ℝ≥0)))
        rw [NNReal.coe_zero, add_zero] at hs
        exact hs.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
        exact lt_add_of_pos_right (t : ℝ) (NNReal.coe_pos.mpr hh)
    refine (hslope.comp hshift).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h _
    simp only [Function.comp_def, slope_def_field, L, intervalIntegral.integral_same, sub_zero,
      add_sub_cancel_left]
    rw [hIoc_coe le_self_add, NNReal.coe_add]
  refine
    { isProb := hM.isProbabilityMeasure
      aemeasurable := fun t ↦ (hM.measurable_nat_count t).aemeasurable
      zero_ae := .of_forall fun ω ↦ by simp
      indepIncrements := hM.hasIndepIncrements_nat_count
      mono_ae := fun hst ↦ hM.ae_monotone_nat_count.mono fun _ hω ↦ hω hst
      tendsto_eq_one_div := fun t ↦ ?_
      tendsto_two_le_div := fun t ↦ ?_
      tendsto_left_ne_zero := fun t ↦ ?_ }
  · have herr : Tendsto
        (fun h : ℝ≥0 ↦ P.real {ω | N (t + h) ω - N t ω = 1} / (h : ℝ) -
          (integratedIntensity lam t (t + h) : ℝ) / (h : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by
        simpa only [mul_zero] using (ha_div t).norm.mul (ha_tendsto_zero t))
      filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      have hlaw : HasLaw (fun ω ↦ N (t + h) ω - N t ω)
          (poissonMeasure (integratedIntensity lam t (t + h))) P :=
        hM.hasLaw_nat_count_sub le_self_add
      have hpre1 : P.real {ω | N (t + h) ω - N t ω = 1} =
          (poissonMeasure (integratedIntensity lam t (t + h))).real {1} := by
        rw [Measure.real_def, Measure.real_def, ← hlaw.map_eq,
          Measure.map_apply_of_aemeasurable hlaw.aemeasurable (measurableSet_singleton 1)]
        rfl
      have hhpos : (0 : ℝ) < (h : ℝ) := NNReal.coe_pos.mpr hh
      have hdiff : P.real {ω | N (t + h) ω - N t ω = 1} / (h : ℝ) -
          (integratedIntensity lam t (t + h) : ℝ) / (h : ℝ) =
          ((poissonMeasure (integratedIntensity lam t (t + h))).real {1} -
            (integratedIntensity lam t (t + h) : ℝ)) / (h : ℝ) := by
        rw [hpre1, sub_div]
      rw [Real.norm_eq_abs, hdiff, abs_div, abs_of_pos hhpos]
      have hbound :=
        abs_poissonMeasure_real_singleton_one_sub_le (integratedIntensity lam t (t + h))
      calc
        _ ≤ (integratedIntensity lam t (t + h) : ℝ) ^ 2 / (h : ℝ) :=
          div_le_div_of_nonneg_right hbound hhpos.le
        _ = ‖(integratedIntensity lam t (t + h) : ℝ) / (h : ℝ)‖ *
              (integratedIntensity lam t (t + h) : ℝ) := by
          rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (NNReal.coe_nonneg _) hhpos.le)]
          ring
    simpa only [sub_add_cancel, zero_add] using herr.add (ha_div t)
  · refine squeeze_zero_norm' ?_ (by
      simpa only [mul_zero] using ((ha_div t).norm.const_mul (1 / 2 : ℝ)).mul (ha_tendsto_zero t))
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    have hlaw : HasLaw (fun ω ↦ N (t + h) ω - N t ω)
        (poissonMeasure (integratedIntensity lam t (t + h))) P :=
      hM.hasLaw_nat_count_sub le_self_add
    have hpre2 : P.real {ω | 2 ≤ N (t + h) ω - N t ω} =
        (poissonMeasure (integratedIntensity lam t (t + h))).real (Set.Ici 2) := by
      have hm : MeasurableSet (Set.Ici (2 : ℕ)) := .of_discrete
      rw [Measure.real_def, Measure.real_def, ← hlaw.map_eq,
        Measure.map_apply_of_aemeasurable hlaw.aemeasurable hm]
      rfl
    have hhpos : (0 : ℝ) < (h : ℝ) := NNReal.coe_pos.mpr hh
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg measureReal_nonneg hhpos.le), hpre2]
    have hbound := poissonMeasure_real_Ici_two_le (integratedIntensity lam t (t + h))
    calc
      _ ≤ ((integratedIntensity lam t (t + h) : ℝ) ^ 2 / 2) / (h : ℝ) :=
        div_le_div_of_nonneg_right hbound hhpos.le
      _ = 1 / 2 * ‖(integratedIntensity lam t (t + h) : ℝ) / (h : ℝ)‖ *
            (integratedIntensity lam t (t + h) : ℝ) := by
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (NNReal.coe_nonneg _) hhpos.le)]
        ring
  · let L : ℝ → ℝ := fun u ↦ ∫ x in u..(t : ℝ), (lam x.toNNReal : ℝ)
    have hL : ContinuousAt L (t : ℝ) := by
      have hneg : ContinuousAt (fun u ↦ -∫ x in (t : ℝ)..u, (lam x.toNNReal : ℝ)) (t : ℝ) :=
        (intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable _ _)
          (hf_cont.stronglyMeasurableAtFilter volume (𝓝 (t : ℝ)))
          hf_cont.continuousAt).continuousAt.neg
      exact hneg.congr (Eventually.of_forall fun u ↦ by
        dsimp only [L]
        rw [intervalIntegral.integral_symm, neg_neg])
    have ha_left : Tendsto (fun s : ℝ≥0 ↦ (integratedIntensity lam s t : ℝ)) (𝓝[<] t) (𝓝 0) := by
      have hcomp : Tendsto (fun s : ℝ≥0 ↦ L (s : ℝ)) (𝓝[<] t) (𝓝 (L (t : ℝ))) :=
        (hL.tendsto.comp (NNReal.continuous_coe.continuousAt (x := t))).mono_left
          nhdsWithin_le_nhds
      simp only [L, intervalIntegral.integral_same] at hcomp
      refine hcomp.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : s < t)
      exact (hIoc_coe hs.le).symm
    have hexp : Tendsto (fun s : ℝ≥0 ↦ 1 - Real.exp (-(integratedIntensity lam s t : ℝ)))
        (𝓝[<] t) (𝓝 0) := by
      have hneg' : Tendsto (fun s : ℝ≥0 ↦ -(integratedIntensity lam s t : ℝ)) (𝓝[<] t) (𝓝 0) := by
        simpa only [neg_zero] using ha_left.neg
      simpa only [Real.exp_zero, sub_self, Function.comp_def] using
        ((tendsto_const_nhds (x := (1 : ℝ))).sub ((Real.continuous_exp.tendsto 0).comp hneg'))
    refine hexp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : s < t)
    have hlaw : HasLaw (fun ω ↦ N t ω - N s ω)
        (poissonMeasure (integratedIntensity lam s t)) P :=
      hM.hasLaw_nat_count_sub hs.le
    have hne0 : P.real {ω | N t ω - N s ω ≠ 0} =
        (poissonMeasure (integratedIntensity lam s t)).real ({0} : Set ℕ)ᶜ := by
      rw [Measure.real_def, Measure.real_def, ← hlaw.map_eq,
        Measure.map_apply_of_aemeasurable hlaw.aemeasurable (measurableSet_singleton 0).compl]
      rfl
    rw [hne0, measureReal_compl (measurableSet_singleton 0), probReal_univ,
      poissonMeasure_real_singleton]
    simp

/-- **Homogeneous Poisson Process** (Wasserman, Definition 23.34):
a counting process `N : ℝ≥0 → Ω → ℕ` with positive constant rate `r : ℝ≥0` (`0 < r`) that is an
inhomogeneous Poisson process with constant intensity `fun _ ↦ r`. -/
def IsHomogeneousPoissonProcess {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (N : ℝ≥0 → Ω → ℕ) (r : ℝ≥0) : Prop :=
  0 < r ∧ IsInhomogeneousPoissonProcess P N (fun _ ↦ r)

/-- Every increment `N(t) - N(s)` (`s ≤ t`) of a homogeneous Poisson process of rate `r` follows
`Poisson(r * (t - s))`. -/
theorem IsHomogeneousPoissonProcess.hasLaw_sub_poissonMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℝ≥0 → Ω → ℕ} {r : ℝ≥0}
    (hN : IsHomogeneousPoissonProcess P N r) {s t : ℝ≥0} (hst : s ≤ t) :
    HasLaw (fun ω ↦ N t ω - N s ω) (poissonMeasure (r * (t - s))) P := by
  simpa only [integratedIntensity_const] using hN.2.hasLaw_sub_poissonMeasure continuous_const hst

/-- **Microscopic Characterization of Homogeneous Poisson Processes** (Wasserman, Definition 23.34):
given `0 < r`, independent increments, `aemeasurable` marginals, `N 0 = 0` a.e., and a.e.
monotonicity, `N` is a homogeneous Poisson process of rate `r` if and only if its increments are
stationary (`N(s+t) - N(s) =ᵈ N(t)`) and satisfy `P(N(h)=1)/h → r` and `P(N(h)≥2)/h → 0` as
`h ↓ 0`. -/
theorem isHomogeneousPoissonProcess_iff_stationary_small_time {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℝ≥0 → Ω → ℕ} {r : ℝ≥0} (hr : 0 < r)
    (hN : HasIndepIncrements N P) (hm : ∀ t : ℝ≥0, AEMeasurable (N t) P)
    (h0 : ∀ᵐ ω ∂P, N 0 ω = 0) (hmono : ∀ {s t : ℝ≥0}, s ≤ t → ∀ᵐ ω ∂P, N s ω ≤ N t ω) :
    IsHomogeneousPoissonProcess P N r ↔
      (∀ s t : ℝ≥0, IdentDistrib (fun ω ↦ N (s + t) ω - N s ω) (N t) P P) ∧
        Tendsto (fun h : ℝ≥0 ↦ P.real {ω | N h ω = 1} / (h : ℝ)) (𝓝[>] 0) (𝓝 (r : ℝ)) ∧
        Tendsto (fun h : ℝ≥0 ↦ P.real {ω | 2 ≤ N h ω} / (h : ℝ)) (𝓝[>] 0) (𝓝 0) := by
  have := hN.isProbabilityMeasure
  have hiff := hN.hasLaw_sub_poissonMeasure_iff_stationary_small_time h0 (fun s t hst ↦ hmono hst) r
  constructor
  · intro hhom
    exact hiff.mp fun s t hst ↦ hhom.hasLaw_sub_poissonMeasure hst
  · intro ⟨hstat, h1, h2⟩
    have hlaw := hiff.mpr ⟨hstat, h1, h2⟩
    refine ⟨hr,
      { isProb := hN.isProbabilityMeasure
        aemeasurable := hm
        zero_ae := h0
        indepIncrements := hN
        mono_ae := fun hst ↦ hmono hst
        tendsto_eq_one_div := fun t ↦ ?_
        tendsto_two_le_div := fun t ↦ ?_
        tendsto_left_ne_zero := fun t ↦ ?_ }⟩
    · have hid : ∀ h : ℝ≥0, P.real {ω | N (t + h) ω - N t ω = 1} = P.real {ω | N h ω = 1} := by
        intro h
        simp only [Measure.real_def]
        congr 1
        exact (hstat t h).measure_mem_eq (measurableSet_singleton 1)
      simpa only [hid] using h1
    · have hid : ∀ h : ℝ≥0, P.real {ω | 2 ≤ N (t + h) ω - N t ω} = P.real {ω | 2 ≤ N h ω} := by
        intro h
        simp only [Measure.real_def]
        congr 1
        exact (hstat t h).measure_mem_eq measurableSet_Ici
      simpa only [hid] using h2
    · have hzero : Tendsto (fun s : ℝ≥0 ↦ 1 - Real.exp (-((r : ℝ) * ((t : ℝ) - (s : ℝ)))))
          (𝓝[<] t) (𝓝 0) := by
        have hcont :
            Continuous (fun s : ℝ≥0 ↦ 1 - Real.exp (-((r : ℝ) * ((t : ℝ) - (s : ℝ))))) := by
          fun_prop
        simpa only [sub_self, mul_zero, neg_zero, Real.exp_zero] using
          (hcont.continuousAt (x := t)).tendsto.mono_left nhdsWithin_le_nhds
      refine hzero.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : s < t)
      have hs_law := hlaw s t hs.le
      have hne0 : P.real {ω | N t ω - N s ω ≠ 0} =
          (poissonMeasure (r * (t - s))).real ({0} : Set ℕ)ᶜ := by
        rw [Measure.real_def, Measure.real_def, ← hs_law.map_eq,
          Measure.map_apply_of_aemeasurable hs_law.aemeasurable (measurableSet_singleton 0).compl]
        rfl
      rw [hne0, measureReal_compl (measurableSet_singleton 0), probReal_univ,
        poissonMeasure_real_singleton]
      simp [NNReal.coe_sub hs.le]

/-- **Renewal Counting Process from `Exp(r)` Sojourn Times is a Homogeneous Poisson Process**
(Wasserman, Definition 23.34 & Theorem 23.35):
for `0 < r` and i.i.d. `Exp(r)` sojourn times `T`, `renewalCountNat T` satisfies
`IsHomogeneousPoissonProcess P (renewalCountNat T) r`. -/
theorem isHomogeneousPoissonProcess_renewalCountNat {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {T : ℕ → Ω → ℝ≥0} {r : ℝ≥0} (hr : 0 < r)
    (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T n ω : ℝ)) (expMeasure r) P) :
    IsHomogeneousPoissonProcess P (renewalCountNat T) r := by
  have := hindep.isProbabilityMeasure
  have hind := hasIndepIncrements_renewalCountNat_of_expMeasure hT hindep hlaw
  have hm : ∀ t : ℝ≥0, AEMeasurable (renewalCountNat T t) P := fun t ↦
    (measurable_renewalCountNat hT t).aemeasurable
  have h0 : ∀ᵐ ω ∂P, renewalCountNat T 0 ω = 0 := by
    have hz := hasLaw_renewalCountNat_poissonMeasure hindep hlaw 0
    rw [mul_zero, poissonMeasure_zero] at hz
    exact hz.ae_eq_of_dirac
  have hmono : ∀ {s t : ℝ≥0}, s ≤ t → ∀ᵐ ω ∂P, renewalCountNat T s ω ≤ renewalCountNat T t ω := by
    intro s t hst
    filter_upwards [ae_tendsto_arrival_atTop_of_expMeasure hindep hlaw] with ω hω
    exact (le_renewalCountNat_iff hω).2 ((arrival_renewalCountNat_le hω s).trans hst)
  refine (isHomogeneousPoissonProcess_iff_stationary_small_time hr hind hm h0 hmono).mpr ?_
  have hsub_all : ∀ s t : ℝ≥0, s ≤ t →
      HasLaw (fun ω ↦ renewalCountNat T t ω - renewalCountNat T s ω)
        (poissonMeasure (r * (t - s))) P := by
    intro s t hst
    have hlaw_s := hasLaw_renewalCountNat_sub_poissonMeasure hT hindep hlaw s (t - s)
    simpa only [add_tsub_cancel_of_le hst] using hlaw_s
  refine (hind.hasLaw_sub_poissonMeasure_iff_stationary_small_time h0 (fun s t hst ↦ hmono hst)
    r).mp hsub_all

/-- **Homogeneous Poisson Process with Rate `r` from Exponential Sojourn Times**
(Wasserman, Definition 23.34 & Theorem 23.35):
for i.i.d. `Exp(r)` sojourn times `T n : Ω → ℝ≥0`, the counting process `X(t) = renewalCountNat T t`
has independent increments, `X(t) ~ Poisson(r * t)`, `X(t + s) - X(t) ~ Poisson(r * s)`,
expected value `𝔼[X(t)] = r * t`, arrival times `arrival T n ~ Gamma(n, r)` for `n ≠ 0`, and its
arrival point process is a Poisson random measure of rate `r`. -/
theorem homogeneous_poisson_process_of_exp_sojourn {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {T : ℕ → Ω → ℝ≥0} {r : ℝ≥0}
    (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T n ω : ℝ)) (expMeasure r) P) :
    HasIndepIncrements (renewalCountNat T) P ∧
      (∀ t : ℝ≥0,
        HasLaw (renewalCountNat T t) (poissonMeasure (r * t)) P ∧
          ∫ ω, (renewalCountNat T t ω : ℝ) ∂P = r * t) ∧
      (∀ t s : ℝ≥0,
        HasLaw (fun ω ↦ renewalCountNat T (t + s) ω - renewalCountNat T t ω)
          (poissonMeasure (r * s)) P) ∧
      (∀ {n : ℕ}, n ≠ 0 →
        HasLaw (fun ω ↦ (arrival T n ω : ℝ)) (gammaMeasure n r) P) ∧
      IsPoissonRandomMeasure P (renewalArrivalMeasure T) ((r : ℝ≥0∞) • TauCeti.nnvolume) :=
  ⟨hasIndepIncrements_renewalCountNat_of_expMeasure hT hindep hlaw,
    fun t ↦ ⟨hasLaw_renewalCountNat_poissonMeasure hindep hlaw t,
      integral_renewalCountNat_of_expMeasure hindep hlaw t⟩,
    fun t s ↦ hasLaw_renewalCountNat_sub_poissonMeasure hT hindep hlaw t s,
    fun {_} hn ↦ hasLaw_arrival_gammaMeasure hindep hlaw hn,
    isPoissonRandomMeasure_renewalArrivalMeasure_of_expMeasure hT hindep hlaw⟩

/-- **Gamma Law, Mean, and Variance of Poisson Arrival Times** (Wasserman, Theorem 23.35):
for i.i.d. `Exp(r)` sojourn times with `0 < r`, the `n`-th waiting/arrival time `arrival T n`
(`n ≠ 0`) follows `gammaMeasure n r` (shape `n`, rate `r`, i.e. scale `1 / r` in Wasserman's
parameterization), with mean `n / r` and variance `n / r ^ 2`. -/
theorem arrival_mean_var_gamma {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {T : ℕ → Ω → ℝ≥0} {r : ℝ≥0} (hr : 0 < r) (hindep : iIndepFun T P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T n ω : ℝ)) (expMeasure r) P) {n : ℕ} (hn : n ≠ 0) :
    HasLaw (fun ω ↦ (arrival T n ω : ℝ)) (gammaMeasure n r) P ∧
      (∫ ω, (arrival T n ω : ℝ) ∂P = (n : ℝ) / (r : ℝ)) ∧
      variance (fun ω ↦ (arrival T n ω : ℝ)) P = (n : ℝ) / (r : ℝ) ^ 2 := by
  have ha := hasLaw_arrival_gammaMeasure hindep hlaw hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hr_pos : (0 : ℝ) < (r : ℝ) := NNReal.coe_pos.mpr hr
  exact ⟨ha, ha.integral_gammaMeasure hn_pos hr_pos, ha.variance_gammaMeasure hn_pos hr_pos⟩

/-- **Homogeneous Poisson Process with Positive Rate `0 < r` and Moments**
(Wasserman, Definition 23.34 & Theorem 23.35):
bundles `IsHomogeneousPoissonProcess P (renewalCountNat T) r`, Poisson count laws/means/variances,
`Exp(r)` sojourn means `r⁻¹` and variances `(r ^ 2)⁻¹`, `Gamma(n, r)` arrival laws with mean `n / r`
and variance `n / r ^ 2`, and the homogeneous Poisson random measure representation. -/
theorem homogeneous_poisson_process_of_exp_sojourn_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {T : ℕ → Ω → ℝ≥0} {r : ℝ≥0} (hr : 0 < r)
    (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T n ω : ℝ)) (expMeasure r) P) :
    IsHomogeneousPoissonProcess P (renewalCountNat T) r ∧
      (∀ t : ℝ≥0,
        HasLaw (renewalCountNat T t) (poissonMeasure (r * t)) P ∧
          (∫ ω, (renewalCountNat T t ω : ℝ) ∂P = r * t) ∧
          variance (fun ω ↦ (renewalCountNat T t ω : ℝ)) P = r * t) ∧
      (∀ n : ℕ,
        (∫ ω, (T n ω : ℝ) ∂P = (r : ℝ)⁻¹) ∧
          variance (fun ω ↦ (T n ω : ℝ)) P = ((r : ℝ) ^ 2)⁻¹) ∧
      (∀ {n : ℕ}, n ≠ 0 →
        HasLaw (fun ω ↦ (arrival T n ω : ℝ)) (gammaMeasure n r) P ∧
          (∫ ω, (arrival T n ω : ℝ) ∂P = (n : ℝ) / (r : ℝ)) ∧
          variance (fun ω ↦ (arrival T n ω : ℝ)) P = (n : ℝ) / (r : ℝ) ^ 2) ∧
      IsPoissonRandomMeasure P (renewalArrivalMeasure T) ((r : ℝ≥0∞) • TauCeti.nnvolume) := by
  have := hindep.isProbabilityMeasure
  have hr_pos : (0 : ℝ) < (r : ℝ) := NNReal.coe_pos.mpr hr
  refine ⟨isHomogeneousPoissonProcess_renewalCountNat hr hT hindep hlaw, fun t ↦ ?_, fun n ↦ ?_,
    fun {_} hn ↦ arrival_mean_var_gamma hr hindep hlaw hn,
    isPoissonRandomMeasure_renewalArrivalMeasure_of_expMeasure hT hindep hlaw⟩
  · have ht := hasLaw_renewalCountNat_poissonMeasure hindep hlaw t
    have htR : HasLaw (fun ω ↦ (renewalCountNat T t ω : ℝ))
        ((poissonMeasure (r * t)).map (Nat.cast : ℕ → ℝ)) P :=
      (hasLaw_map (P := poissonMeasure (r * t))
        (Measurable.of_discrete : Measurable (Nat.cast : ℕ → ℝ)).aemeasurable).comp ht
    refine ⟨ht, integral_renewalCountNat_of_expMeasure hindep hlaw t, ?_⟩
    rw [htR.variance_eq, variance_id_map_cast_poissonMeasure]
    simp
  · exact ⟨(hlaw n).integral_expMeasure hr_pos, (hlaw n).variance_expMeasure hr_pos⟩

/-- **Sojourn and Arrival Times from Any Poisson Point Process** (Wasserman, Theorem 23.35):
for any homogeneous Poisson random measure `M` of intensity `r • nnvolume`, its ordered occurrence
times and occurrence gaps match the Gamma arrival times and exponential sojourn times of a renewal
Poisson process. -/
theorem occurrence_times_and_gaps_identDistrib {Ω QΩ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace QΩ] {P : Measure Ω} {Q : Measure QΩ} {T : ℕ → Ω → ℝ≥0} {r : ℝ≥0}
    {M : QΩ → Measure ℝ≥0} (hindep : iIndepFun T P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T n ω : ℝ)) (expMeasure r) P)
    (hM : IsPoissonRandomMeasure Q M ((r : ℝ≥0∞) • TauCeti.nnvolume)) :
    IdentDistrib (fun ω n ↦ T n ω) (fun η n ↦ ((M η).occurrenceGap n).toNNReal) P Q ∧
      IdentDistrib (fun ω n ↦ (arrival T (n + 1) ω : ℝ))
        (fun η n ↦ ((M η).occurrenceTime n).toReal) P Q :=
  ⟨identDistrib_increments_toNNReal_occurrenceGap_of_isPoissonRandomMeasure hindep hlaw hM,
    identDistrib_arrival_succ_toReal_occurrenceTime_of_isPoissonRandomMeasure hindep hlaw hM⟩

/-- **Sojourn and Arrival Times with Positive Rate `0 < r`** (Wasserman, Theorem 23.35):
explicit `0 < r` specialization matching Wasserman's `λ > 0` assumption for the equivalence
between a homogeneous Poisson point process and i.i.d. exponential sojourn times / Gamma arrivals.
-/
theorem occurrence_times_and_gaps_identDistrib_pos {Ω QΩ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace QΩ] {P : Measure Ω} {Q : Measure QΩ} {T : ℕ → Ω → ℝ≥0} {r : ℝ≥0}
    (_hr : 0 < r) {M : QΩ → Measure ℝ≥0} (hindep : iIndepFun T P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T n ω : ℝ)) (expMeasure r) P)
    (hM : IsPoissonRandomMeasure Q M ((r : ℝ≥0∞) • TauCeti.nnvolume)) :
    IdentDistrib (fun ω n ↦ T n ω) (fun η n ↦ ((M η).occurrenceGap n).toNNReal) P Q ∧
      IdentDistrib (fun ω n ↦ (arrival T (n + 1) ω : ℝ))
        (fun η n ↦ ((M η).occurrenceTime n).toReal) P Q :=
  occurrence_times_and_gaps_identDistrib hindep hlaw hM

end PoissonProcesses

section TransitionMatrixMLE

/-! ### Part 1: Transition Counts, MLE Definition, and Algebraic Optimality -/

/-- **Transition Count `N_{ij}(n)`** (Wasserman, Section 23.3):
number of times `t < n` at which `x t = i` and `x (t + 1) = j`. -/
def transitionCount {α : Type*} [DecidableEq α] (x : ℕ → α) (i j : α) (n : ℕ) : ℕ :=
  ((Finset.range n).filter fun t ↦ x t = i ∧ x (t + 1) = j).card

/-- **Departure Count `N_i(n)`** (Wasserman, Section 23.3):
number of times `t < n` at which `x t = i`. -/
def departureCount {α : Type*} [DecidableEq α] (x : ℕ → α) (i : α) (n : ℕ) : ℕ :=
  ((Finset.range n).filter fun t ↦ x t = i).card

/-- **Transition-Matrix Maximum Likelihood Estimator `p̂_{ij}(n) = N_{ij}(n) / N_i(n)`**
(Wasserman, Section 23.3, Theorem 23.31). -/
noncomputable def transitionMLE {α : Type*} [DecidableEq α] (x : ℕ → α) (n : ℕ)
    (i j : α) : ℝ :=
  (transitionCount x i j n : ℝ) / (departureCount x i n : ℝ)

/-- **Conditional Log-Likelihood of a Transition Matrix `q`** along path `x` up to step `n`
(Wasserman, Section 23.3): `ℓ_n(q) = ∑_i ∑_{j : N_{ij}(n) > 0} N_{ij}(n) log q_{ij}`. -/
noncomputable def markovTransitionLogLik {α : Type*} [Fintype α] [DecidableEq α]
    (x : ℕ → α) (n : ℕ) (q : α → α → ℝ) : ℝ :=
  ∑ i : α, ∑ j ∈ Finset.univ.filter (fun j ↦ 0 < transitionCount x i j n),
    (transitionCount x i j n : ℝ) * Real.log (q i j)

/-- Every transition count `N_{ij}(n)` is bounded by the departure count `N_i(n)`. -/
theorem transitionCount_le_departureCount {α : Type*} [DecidableEq α] (x : ℕ → α) (i j : α)
    (n : ℕ) : transitionCount x i j n ≤ departureCount x i n := by
  refine Finset.card_le_card fun t ht ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_range] at ht ⊢
  exact ⟨ht.1, ht.2.1⟩

/-- Summing transition counts out of state `i` yields the departure count `N_i(n)`. -/
theorem sum_transitionCount_eq_departureCount {α : Type*} [Fintype α] [DecidableEq α]
    (x : ℕ → α) (i : α) (n : ℕ) :
    ∑ j : α, transitionCount x i j n = departureCount x i n := by
  simp only [transitionCount, departureCount, Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases hi : x t = i <;> simp [hi]

/-- Nonnegativity of `transitionMLE`. -/
theorem transitionMLE_nonneg {α : Type*} [DecidableEq α] (x : ℕ → α) (n : ℕ) (i j : α) :
    0 ≤ transitionMLE x n i j := by
  unfold transitionMLE
  positivity

/-- Upper bound `transitionMLE x n i j ≤ 1`. -/
theorem transitionMLE_le_one {α : Type*} [DecidableEq α] (x : ℕ → α) (n : ℕ) (i j : α) :
    transitionMLE x n i j ≤ 1 := by
  unfold transitionMLE
  by_cases h : departureCount x i n = 0
  · simp [h]
  · have hpos : (0 : ℝ) < (departureCount x i n : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
    rw [div_le_one hpos]
    exact_mod_cast transitionCount_le_departureCount x i j n

/-- Whenever state `i` has at least one departure, the `i`-th row of `transitionMLE` sums
to `1`. -/
theorem sum_transitionMLE_eq_one {α : Type*} [Fintype α] [DecidableEq α] (x : ℕ → α)
    (n : ℕ) {i : α} (hi : 0 < departureCount x i n) :
    ∑ j : α, transitionMLE x n i j = 1 := by
  have hpos : (departureCount x i n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hi.ne'
  simp only [transitionMLE, ← Finset.sum_div, ← Nat.cast_sum,
    sum_transitionCount_eq_departureCount, div_self hpos]

private lemma rowLogLik_sub_le {α : Type*} [Fintype α] [DecidableEq α]
    (x : ℕ → α) (n : ℕ) (q : α → α → ℝ)
    (hq_nonneg : ∀ i j, 0 ≤ q i j) (hq_sum : ∀ i, ∑ j : α, q i j = 1)
    (hq_pos : ∀ i j, 0 < transitionCount x i j n → 0 < q i j) (i : α) :
    ∑ j ∈ Finset.univ.filter (fun j ↦ 0 < transitionCount x i j n),
        (transitionCount x i j n : ℝ) * Real.log (q i j) ≤
      ∑ j ∈ Finset.univ.filter (fun j ↦ 0 < transitionCount x i j n),
        (transitionCount x i j n : ℝ) * Real.log (transitionMLE x n i j) ∧
    (∑ j ∈ Finset.univ.filter (fun j ↦ 0 < transitionCount x i j n),
        (transitionCount x i j n : ℝ) * Real.log (q i j) =
      ∑ j ∈ Finset.univ.filter (fun j ↦ 0 < transitionCount x i j n),
        (transitionCount x i j n : ℝ) * Real.log (transitionMLE x n i j) ↔
      0 < departureCount x i n → ∀ j, q i j = transitionMLE x n i j) := by
  classical
  let S : Finset α := Finset.univ.filter (fun j ↦ 0 < transitionCount x i j n)
  let T : Finset α := Finset.univ.filter (fun j ↦ ¬ 0 < transitionCount x i j n)
  by_cases hdep : departureCount x i n = 0
  · have hzero : ∀ j, transitionCount x i j n = 0 := fun j ↦
      Nat.eq_zero_of_le_zero ((transitionCount_le_departureCount x i j n).trans_eq hdep)
    have hS : S = ∅ := by
      ext j
      simp [S, hzero j]
    simp only [S] at hS
    simp [hS, hdep]
  have hdep_pos : 0 < departureCount x i n := Nat.pos_of_ne_zero hdep
  let N : ℝ := (departureCount x i n : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr hdep_pos
  have hp_pos : ∀ j ∈ S, 0 < transitionMLE x n i j := fun j hj ↦ by
    have hj_pos : 0 < transitionCount x i j n := (Finset.mem_filter.mp hj).2
    exact div_pos (Nat.cast_pos.mpr hj_pos) hN_pos
  have hp_zero : ∀ j ∈ T, transitionMLE x n i j = 0 := fun j hj ↦ by
    have hj0 : transitionCount x i j n = 0 :=
      Nat.eq_zero_of_not_pos (Finset.mem_filter.mp hj).2
    simp [transitionMLE, hj0]
  have hsum_pS : ∑ j ∈ S, transitionMLE x n i j = 1 := by
    have hpart := Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun j : α ↦ 0 < transitionCount x i j n) (f := fun j ↦ transitionMLE x n i j)
    have hsumT : ∑ j ∈ T, transitionMLE x n i j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ hp_zero j hj
    change ∑ j ∈ S, transitionMLE x n i j + ∑ j ∈ T, transitionMLE x n i j =
      ∑ j : α, transitionMLE x n i j at hpart
    rw [hsumT, add_zero, sum_transitionMLE_eq_one x n hdep_pos] at hpart
    exact hpart
  have hsum_q_compl : 1 - ∑ j ∈ S, q i j = ∑ j ∈ T, q i j := by
    have hpart := Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun j : α ↦ 0 < transitionCount x i j n) (f := fun j ↦ q i j)
    change ∑ j ∈ S, q i j + ∑ j ∈ T, q i j = ∑ j : α, q i j at hpart
    rw [hq_sum i] at hpart
    linarith
  let f : α → ℝ := fun j ↦
    transitionMLE x n i j *
      (q i j / transitionMLE x n i j - 1 - Real.log (q i j / transitionMLE x n i j))
  have hf_nonneg : ∀ j ∈ S, 0 ≤ f j := fun j hj ↦ by
    have hpj := hp_pos j hj
    have hqj := hq_pos i j (Finset.mem_filter.mp hj).2
    have hlog := Real.log_le_sub_one_of_pos (div_pos hqj hpj)
    exact mul_nonneg hpj.le (sub_nonneg.mpr hlog)
  have hdiff :
      (∑ j ∈ S, (transitionCount x i j n : ℝ) * Real.log (transitionMLE x n i j)) -
        ∑ j ∈ S, (transitionCount x i j n : ℝ) * Real.log (q i j) =
      N * (∑ j ∈ S, f j + ∑ j ∈ T, q i j) := by
    have hterm : ∀ j ∈ S,
        (transitionCount x i j n : ℝ) * Real.log (transitionMLE x n i j) -
          (transitionCount x i j n : ℝ) * Real.log (q i j) =
        N * f j + N * (transitionMLE x n i j - q i j) := fun j hj ↦ by
      have hpj := hp_pos j hj
      have hqj := hq_pos i j (Finset.mem_filter.mp hj).2
      have hc : (transitionCount x i j n : ℝ) = N * transitionMLE x n i j := by
        simp [transitionMLE, N, mul_div_cancel₀ _ hN_pos.ne']
      rw [hc]
      dsimp only [f]
      rw [Real.log_div hqj.ne' hpj.ne']
      have hmul : transitionMLE x n i j * (q i j / transitionMLE x n i j) = q i j :=
        mul_div_cancel₀ _ hpj.ne'
      calc N * transitionMLE x n i j * Real.log (transitionMLE x n i j) -
            N * transitionMLE x n i j * Real.log (q i j)
          = N * (transitionMLE x n i j * (Real.log (transitionMLE x n i j) -
              Real.log (q i j))) := by ring
        _ = N * (transitionMLE x n i j * (q i j / transitionMLE x n i j - 1 -
              (Real.log (q i j) - Real.log (transitionMLE x n i j))) +
              (transitionMLE x n i j - transitionMLE x n i j *
                (q i j / transitionMLE x n i j))) := by ring
        _ = N * (transitionMLE x n i j * (q i j / transitionMLE x n i j - 1 -
              (Real.log (q i j) - Real.log (transitionMLE x n i j)))) +
              N * (transitionMLE x n i j - q i j) := by rw [hmul]; ring
    rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, hsum_pS, hsum_q_compl,
      mul_add]
  have hnonneg : 0 ≤ N * (∑ j ∈ S, f j + ∑ j ∈ T, q i j) :=
    mul_nonneg hN_pos.le (add_nonneg (Finset.sum_nonneg hf_nonneg)
      (Finset.sum_nonneg fun j _ ↦ hq_nonneg i j))
  refine ⟨by linarith, ?_⟩
  constructor
  · intro heq _ j
    have hzero : N * (∑ k ∈ S, f k + ∑ k ∈ T, q i k) = 0 := by linarith
    have hsum_zero : ∑ k ∈ S, f k + ∑ k ∈ T, q i k = 0 :=
      (mul_eq_zero.mp hzero).resolve_left hN_pos.ne'
    have hS0 : ∑ k ∈ S, f k = 0 := by
      have ha : 0 ≤ ∑ k ∈ S, f k := Finset.sum_nonneg hf_nonneg
      have hb : 0 ≤ ∑ k ∈ T, q i k := Finset.sum_nonneg fun k _ ↦ hq_nonneg i k
      linarith
    have hT0 : ∑ k ∈ T, q i k = 0 := by linarith
    by_cases hj : j ∈ S
    · have hfj : f j = 0 := (Finset.sum_eq_zero_iff_of_nonneg hf_nonneg).mp hS0 j hj
      have hpj := hp_pos j hj
      have hqj := hq_pos i j (Finset.mem_filter.mp hj).2
      have hlog0 :
          q i j / transitionMLE x n i j - 1 - Real.log (q i j / transitionMLE x n i j) = 0 :=
        (mul_eq_zero.mp hfj).resolve_left hpj.ne'
      by_contra hne
      have hdiv_ne : q i j / transitionMLE x n i j ≠ 1 := fun h1 ↦
        hne ((div_eq_one_iff_eq hpj.ne').mp h1)
      have hlt := Real.log_lt_sub_one_of_pos (div_pos hqj hpj) hdiv_ne
      linarith
    · have hjT : j ∈ T := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
      have hqj0 : q i j = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hq_nonneg i k).mp hT0 j hjT
      rw [hqj0, hp_zero j hjT]
  · intro hq
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hq hdep_pos j]

/-- **Algebraic Optimality of the Markov Chain Transition-Matrix MLE** (Wasserman, Theorem 23.31):
the empirical transition matrix `transitionMLE x n` maximizes the conditional log-likelihood
`markovTransitionLogLik x n q` among all row-stochastic matrices `q` assigning positive probability
to observed transitions, with equality iff `q i j = transitionMLE x n i j` on all visited rows
`0 < departureCount x i n`. -/
theorem transitionMLE_maximizes_logLik {α : Type*} [Fintype α] [DecidableEq α]
    (x : ℕ → α) (n : ℕ) (q : α → α → ℝ)
    (hq_nonneg : ∀ i j, 0 ≤ q i j) (hq_sum : ∀ i, ∑ j : α, q i j = 1)
    (hq_pos : ∀ i j, 0 < transitionCount x i j n → 0 < q i j) :
    markovTransitionLogLik x n q ≤ markovTransitionLogLik x n (transitionMLE x n) ∧
      (markovTransitionLogLik x n q = markovTransitionLogLik x n (transitionMLE x n) ↔
        ∀ i, 0 < departureCount x i n → ∀ j, q i j = transitionMLE x n i j) := by
  have hrow := fun i ↦ rowLogLik_sub_le x n q hq_nonneg hq_sum hq_pos i
  refine ⟨Finset.sum_le_sum fun i _ ↦ (hrow i).1, ?_⟩
  constructor
  · intro heq i hi j
    have hdiff_zero : ∑ a : α,
        ((∑ b ∈ Finset.univ.filter (fun b ↦ 0 < transitionCount x a b n),
            (transitionCount x a b n : ℝ) * Real.log (transitionMLE x n a b)) -
          ∑ b ∈ Finset.univ.filter (fun b ↦ 0 < transitionCount x a b n),
            (transitionCount x a b n : ℝ) * Real.log (q a b)) = 0 := by
      rw [Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr heq.symm
    have hnonneg : ∀ a ∈ (Finset.univ : Finset α), 0 ≤
        (∑ b ∈ Finset.univ.filter (fun b ↦ 0 < transitionCount x a b n),
          (transitionCount x a b n : ℝ) * Real.log (transitionMLE x n a b)) -
        ∑ b ∈ Finset.univ.filter (fun b ↦ 0 < transitionCount x a b n),
          (transitionCount x a b n : ℝ) * Real.log (q a b) :=
      fun a _ ↦ sub_nonneg.mpr (hrow a).1
    have hia := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hdiff_zero i (Finset.mem_univ i)
    exact ((hrow i).2.mp (sub_eq_zero.mp hia).symm) hi j
  · intro hq
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (hrow i).2.mpr fun hi ↦ hq i hi

/-! ### Part 2: Martingale Difference Arrays for Transition Indicators -/

/-- **One-Step Centred Transition Difference** at step `t`:
`d_t(ω) = 1_{ω(t) = i} * (1_{ω(t + 1) = j} - p_{ij})`. -/
noncomputable def transitionDiff {α : Type*} [MeasurableSpace α] [DecidableEq α]
    (κ : Kernel α α) (i j : α) (t : ℕ) (ω : ℕ → α) : ℝ :=
  (if ω t = i then 1 else 0) * ((if ω (t + 1) = j then 1 else 0) - transitionProb κ i j)

/-- **Normalized Martingale Difference Array** for McLeish's CLT:
`D_{n,t}(ω) = (√n)⁻¹ * d_t(ω)` for `n ≥ 1` (`0` when `n = 0`). -/
noncomputable def transitionDiffArray {α : Type*} [MeasurableSpace α] [DecidableEq α]
    (κ : Kernel α α) (i j : α) (n t : ℕ) (ω : ℕ → α) : ℝ :=
  if n = 0 then 0 else (√(n : ℝ))⁻¹ * transitionDiff κ i j t ω

private lemma transitionProb_nonneg {α : Type*} [MeasurableSpace α] (κ : Kernel α α)
    (i j : α) : 0 ≤ transitionProb κ i j :=
  measureReal_nonneg

private lemma transitionProb_le_one {α : Type*} [MeasurableSpace α] (κ : Kernel α α)
    [IsMarkovKernel κ] (i j : α) : transitionProb κ i j ≤ 1 :=
  measureReal_le_one

private lemma abs_transitionDiff_le_one {α : Type*} [MeasurableSpace α] [DecidableEq α]
    (κ : Kernel α α) [IsMarkovKernel κ] (i j : α) (t : ℕ) (ω : ℕ → α) :
    |transitionDiff κ i j t ω| ≤ 1 := by
  have hp0 : 0 ≤ transitionProb κ i j := transitionProb_nonneg κ i j
  have hp1 : transitionProb κ i j ≤ 1 := transitionProb_le_one κ i j
  simp only [transitionDiff]
  split_ifs
  · rw [one_mul, abs_of_nonneg (sub_nonneg.mpr hp1)]
    linarith
  · rw [one_mul, zero_sub, abs_neg, abs_of_nonneg hp0]
    exact hp1
  · simp
  · simp

private lemma sum_transitionDiff_eq {α : Type*} [MeasurableSpace α] [DecidableEq α]
    (κ : Kernel α α) (i j : α) (n : ℕ) (ω : ℕ → α) :
    ∑ t ∈ Finset.range n, transitionDiff κ i j t ω =
      (transitionCount ω i j n : ℝ) - transitionProb κ i j * (departureCount ω i n : ℝ) := by
  have hterm (t : ℕ) : transitionDiff κ i j t ω =
      (if ω t = i ∧ ω (t + 1) = j then (1 : ℝ) else 0) -
        transitionProb κ i j * (if ω t = i then (1 : ℝ) else 0) := by
    simp only [transitionDiff]
    by_cases hi : ω t = i <;> by_cases hj : ω (t + 1) = j <;> simp [hi, hj]
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [transitionCount, departureCount, Finset.card_filter, Finset.card_filter]
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

private lemma sum_transitionDiff_sq_eq {α : Type*} [MeasurableSpace α] [DecidableEq α]
    (κ : Kernel α α) (i j : α) (n : ℕ) (ω : ℕ → α) :
    ∑ t ∈ Finset.range n, transitionDiff κ i j t ω ^ 2 =
      (1 - 2 * transitionProb κ i j) * (transitionCount ω i j n : ℝ) +
        transitionProb κ i j ^ 2 * (departureCount ω i n : ℝ) := by
  have hterm (t : ℕ) : transitionDiff κ i j t ω ^ 2 =
      (1 - 2 * transitionProb κ i j) * (if ω t = i ∧ ω (t + 1) = j then (1 : ℝ) else 0) +
        transitionProb κ i j ^ 2 * (if ω t = i then (1 : ℝ) else 0) := by
    simp only [transitionDiff]
    by_cases hi : ω t = i <;> by_cases hj : ω (t + 1) = j <;> simp [hi, hj]; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [transitionCount, departureCount, Finset.card_filter, Finset.card_filter]
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

private lemma stronglyMeasurable_piLE_transitionDiff {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [DecidableEq α] (κ : Kernel α α) (i j : α) (t : ℕ) :
    StronglyMeasurable[Filtration.piLE (t + 1)] (transitionDiff κ i j t) := by
  have hcoord :
      ∀ s ≤ t + 1, Measurable[Filtration.piLE (t + 1)] (fun ω : ℕ → α ↦ ω s) :=
    fun _ hs ↦ Filtration.adapted_piLE.measurable_le hs
  have hti : MeasurableSet[Filtration.piLE (t + 1)] {ω : ℕ → α | ω t = i} :=
    (measurableSet_singleton i).preimage (hcoord t t.le_succ)
  have ht1j : MeasurableSet[Filtration.piLE (t + 1)] {ω : ℕ → α | ω (t + 1) = j} :=
    (measurableSet_singleton j).preimage (hcoord (t + 1) le_rfl)
  have hi_m : Measurable[Filtration.piLE (t + 1)]
      (fun ω : ℕ → α ↦ if ω t = i then (1 : ℝ) else 0) :=
    Measurable.ite hti measurable_const measurable_const
  have hj_m :
      Measurable[Filtration.piLE (t + 1)]
        (fun ω : ℕ → α ↦ if ω (t + 1) = j then (1 : ℝ) else 0) :=
    Measurable.ite ht1j measurable_const measurable_const
  exact (hi_m.mul (hj_m.sub measurable_const)).stronglyMeasurable

/-- **Martingale Difference Property for `transitionDiff`**:
with respect to the natural path filtration `Filtration.piLE`, `transitionDiff κ i j` forms a
martingale difference array under `markovChainLaw ν κ`. -/
theorem isMartingaleDiffArray_transitionDiff {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [DecidableEq α] (ν : Measure α) [IsFiniteMeasure ν]
    (κ : Kernel α α) [IsMarkovKernel κ] (i j : α) :
    TauCeti.MeasureTheory.IsMartingaleDiffArray (markovChainLaw ν κ) (fun _ ↦ Filtration.piLE)
      (fun n ↦ n) (fun _ ↦ transitionDiff κ i j) where
  stronglyMeasurable _ t _ := stronglyMeasurable_piLE_transitionDiff κ i j t
  integrable _ t _ := by
    have hm : StronglyMeasurable (transitionDiff κ i j t) :=
      (stronglyMeasurable_piLE_transitionDiff κ i j t).mono (Filtration.piLE.le (t + 1))
    exact Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      simpa [Real.norm_eq_abs] using abs_transitionDiff_le_one κ i j t ω)
  condExp_eq_zero _ t _ := by
    set P := markovChainLaw ν κ
    have hm : Filtration.piLE (X := fun _ : ℕ ↦ α) t ≤ MeasurableSpace.pi :=
      Filtration.piLE.le t
    have hint : Integrable (transitionDiff κ i j t) P := by
      have hm' : StronglyMeasurable (transitionDiff κ i j t) :=
        (stronglyMeasurable_piLE_transitionDiff κ i j t).mono (Filtration.piLE.le (t + 1))
      exact Integrable.of_bound hm'.aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ by
          simpa [Real.norm_eq_abs] using abs_transitionDiff_le_one κ i j t ω)
    symm
    refine ae_eq_condExp_of_forall_setIntegral_eq hm hint
      (fun B _ _ ↦ integrableOn_zero) (fun B hB _ ↦ ?_)
      stronglyMeasurable_zero.aestronglyMeasurable
    simp only [Pi.zero_apply, integral_zero]
    symm
    let A : Set (ℕ → α) := {ω : ℕ → α | ω t = i}
    have hcoord : Measurable[Filtration.piLE t] (fun ω : ℕ → α ↦ ω t) :=
      Filtration.adapted_piLE.measurable_le le_rfl
    have hA_pi : MeasurableSet[Filtration.piLE t] A :=
      (measurableSet_singleton i).preimage hcoord
    have hB'_pi : MeasurableSet[Filtration.piLE t] (B ∩ A) := hB.inter hA_pi
    have hA : MeasurableSet A := hm _ hA_pi
    have hB' : MeasurableSet (B ∩ A) := hm _ hB'_pi
    have hC : MeasurableSet ({j} : Set α) := measurableSet_singleton j
    have hJ : MeasurableSet {ω : ℕ → α | ω (t + 1) = j} :=
      (measurableSet_singleton j).preimage (measurable_pi_apply (t + 1))
    have hsplit : ∫ ω in B, transitionDiff κ i j t ω ∂P =
        ∫ ω in B ∩ A,
          ((if ω (t + 1) = j then (1 : ℝ) else 0) - transitionProb κ i j) ∂P := by
      rw [← integral_add_compl hA (hint.integrableOn (s := B)), Measure.restrict_restrict hA,
        Measure.restrict_restrict hA.compl]
      have hzero_off : ∫ ω in Aᶜ ∩ B, transitionDiff κ i j t ω ∂P = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun ω hω ↦ ?_
        have hne : ω t ≠ i := hω.1
        simp [transitionDiff, hne]
      have heq_on : Set.EqOn (transitionDiff κ i j t)
          (fun ω ↦ (if ω (t + 1) = j then (1 : ℝ) else 0) - transitionProb κ i j)
          (A ∩ B) := by
        intro ω hω
        have heq : ω t = i := hω.1
        simp [transitionDiff, heq]
      rw [hzero_off, add_zero, Set.inter_comm A B] at *
      rw [setIntegral_congr_fun hB' (fun ω hω ↦ heq_on (Set.inter_comm B A ▸ hω))]
    rw [hsplit]
    have hJ_int : IntegrableOn
        (fun ω : ℕ → α ↦ if ω (t + 1) = j then (1 : ℝ) else 0) (B ∩ A) P :=
      Integrable.integrableOn (Integrable.of_bound
        (Measurable.ite hJ measurable_const measurable_const).aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ by split_ifs <;> simp))
    rw [integral_sub hJ_int integrableOn_const]
    have h_ind : (fun ω : ℕ → α ↦ if ω (t + 1) = j then (1 : ℝ) else 0) =
        {ω : ℕ → α | ω (t + 1) = j}.indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω
      simp [Set.indicator_apply]
    rw [h_ind, setIntegral_indicator hJ, setIntegral_const, smul_eq_mul, mul_one,
      setIntegral_const, smul_eq_mul]
    have hmarkov := markov_property_event (ν := ν) (κ := κ) t 1 hB'_pi hC
    have hlint : ∫⁻ ω in B ∩ A, (κ ^ 1) (ω t) {j} ∂P = κ i {j} * P (B ∩ A) := by
      rw [← setLIntegral_congr_fun hB' (fun ω hω ↦ by
        have hti : ω t = i := hω.2
        rw [pow_one, hti])]
      rw [setLIntegral_const, mul_comm]
    rw [hlint] at hmarkov
    have hreal : P.real (B ∩ A ∩ {ω | ω (t + 1) = j}) =
        transitionProb κ i j * P.real (B ∩ A) := by
      have hset : B ∩ A ∩ {ω : ℕ → α | ω (t + 1) = j} =
          B ∩ A ∩ (fun x ↦ x (t + 1)) ⁻¹' {j} := rfl
      rw [hset, measureReal_def, hmarkov, ENNReal.toReal_mul]
      rfl
    rw [hreal]
    ring

/-- **Martingale Difference Array for `transitionDiffArray`**:
with respect to `Filtration.piLE`, `transitionDiffArray κ i j` is a martingale difference array
under `markovChainLaw ν κ`. -/
theorem isMartingaleDiffArray_transitionDiffArray {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [DecidableEq α] (ν : Measure α) [IsFiniteMeasure ν]
    (κ : Kernel α α) [IsMarkovKernel κ] (i j : α) :
    TauCeti.MeasureTheory.IsMartingaleDiffArray (markovChainLaw ν κ) (fun _ ↦ Filtration.piLE)
      (fun n ↦ n) (transitionDiffArray κ i j) := by
  have hdiff := isMartingaleDiffArray_transitionDiff ν κ i j
  refine ⟨fun n t ht ↦ ?_, fun n t ht ↦ ?_, fun n t ht ↦ ?_⟩
  · by_cases hn : n = 0
    · omega
    · have hfun : transitionDiffArray κ i j n t =
          fun ω ↦ (√(n : ℝ))⁻¹ * transitionDiff κ i j t ω := by
        ext ω
        simp [transitionDiffArray, hn]
      rw [hfun]
      exact (hdiff.stronglyMeasurable ht).const_mul _
  · by_cases hn : n = 0
    · omega
    · have hfun : transitionDiffArray κ i j n t =
          fun ω ↦ (√(n : ℝ))⁻¹ * transitionDiff κ i j t ω := by
        ext ω
        simp [transitionDiffArray, hn]
      rw [hfun]
      exact (hdiff.integrable ht).const_mul _
  · by_cases hn : n = 0
    · omega
    · have hfun : transitionDiffArray κ i j n t =
          (√(n : ℝ))⁻¹ • transitionDiff κ i j t := by
        ext ω
        simp [transitionDiffArray, hn]
      rw [hfun]
      refine (condExp_smul (√(n : ℝ))⁻¹ (transitionDiff κ i j t)
        (Filtration.piLE t)).trans ?_
      filter_upwards [hdiff.condExp_eq_zero ht] with ω hω
      simp [hω]

/-! ### Part 3: Strong and Weak Consistency of the Transition-Matrix MLE -/

/-- **Almost-Sure Martingale Remainder Vanishing** (general finite initial measure, no
irreducibility needed): `(N_{ij}(n) - p_{ij} N_i(n)) / n → 0` almost surely under
`markovChainLaw ν κ`. -/
theorem transitionDiff_sum_div_tendsto_ae {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [DecidableEq α] (ν : Measure α) [IsFiniteMeasure ν]
    (κ : Kernel α α) [IsMarkovKernel κ] (i j : α) :
    ∀ᵐ ω ∂markovChainLaw ν κ,
      Tendsto (fun n : ℕ ↦
        ((transitionCount ω i j n : ℝ) - transitionProb κ i j * (departureCount ω i n : ℝ)) /
          (n : ℝ)) atTop (𝓝 0) := by
  set P := markovChainLaw ν κ
  have hmda := isMartingaleDiffArray_transitionDiff ν κ i j
  let M : ℕ → (ℕ → α) → ℝ :=
    fun n ω ↦ ∑ t ∈ Finset.range n, transitionDiff κ i j t ω
  have hL2 (t : ℕ) : MemLp (transitionDiff κ i j t) 2 P := by
    have hm : StronglyMeasurable (transitionDiff κ i j t) :=
      (stronglyMeasurable_piLE_transitionDiff κ i j t).mono (Filtration.piLE.le (t + 1))
    exact MemLp.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      simpa [Real.norm_eq_abs] using abs_transitionDiff_le_one κ i j t ω)
  have hM_sq (n : ℕ) : ∫ ω, M n ω ^ 2 ∂P ≤ (n : ℝ) * P.real Set.univ := by
    have horth := hmda.integral_sq_sum_range (n := n) (i := n) le_rfl (fun t _ ↦ hL2 t)
    change ∫ ω, M n ω ^ 2 ∂P =
      ∑ t ∈ Finset.range n, ∫ ω, transitionDiff κ i j t ω ^ 2 ∂P at horth
    rw [horth]
    have hterm (t : ℕ) : ∫ ω, transitionDiff κ i j t ω ^ 2 ∂P ≤ P.real Set.univ := by
      have hi_le :
          ∫ ω, transitionDiff κ i j t ω ^ 2 ∂P ≤ ∫ _ : ℕ → α, (1 : ℝ) ∂P := by
        refine integral_mono (hL2 t).integrable_sq (integrable_const 1) fun ω ↦ ?_
        have h1 := abs_transitionDiff_le_one κ i j t ω
        rw [← sq_abs]
        exact pow_le_one₀ (abs_nonneg _) h1
      simpa using hi_le
    calc ∑ t ∈ Finset.range n, ∫ ω, transitionDiff κ i j t ω ^ 2 ∂P
        ≤ ∑ _t ∈ Finset.range n, P.real Set.univ := Finset.sum_le_sum fun t _ ↦ hterm t
      _ = (n : ℝ) * P.real Set.univ := by simp
  have hM_mem (n : ℕ) : MemLp (M n) 2 P := memLp_finsetSum _ fun t _ ↦ hL2 t
  have hsq_ae :
      ∀ᵐ ω ∂P, Tendsto (fun k : ℕ ↦ M (k ^ 2) ω / (k ^ 2 : ℝ)) atTop (𝓝 0) := by
    have h_eps : ∀ m : ℕ, ∀ᵐ ω ∂P,
        ∀ᶠ k in atTop, |M (k ^ 2) ω / (k ^ 2 : ℝ)| < ((m : ℝ) + 1)⁻¹ := by
      intro m
      let ε : ℝ := ((m : ℝ) + 1)⁻¹
      have hε : 0 < ε := by positivity
      let A : ℕ → Set (ℕ → α) := fun k ↦ {ω | ε ≤ |M (k ^ 2) ω / (k ^ 2 : ℝ)|}
      have hA_le (k : ℕ) :
          P.real (A k) ≤ (P.real Set.univ / ε ^ 2) * ((k : ℝ) ^ 2)⁻¹ := by
        by_cases hk : k = 0
        · simp [A, hk, M, hε.not_ge]
        · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
          have h_int : Integrable (fun ω ↦ (M (k ^ 2) ω / (k ^ 2 : ℝ)) ^ 2) P := by
            have h_eq : (fun ω ↦ (M (k ^ 2) ω / (k ^ 2 : ℝ)) ^ 2) =
                fun ω ↦ M (k ^ 2) ω ^ 2 / ((k : ℝ) ^ 4) := by
              ext ω
              ring
            rw [h_eq]
            exact (hM_mem (k ^ 2)).integrable_sq.div_const _
          have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
            h_int (ε ^ 2)
          have hset : A k ⊆ {ω | ε ^ 2 ≤ (M (k ^ 2) ω / (k ^ 2 : ℝ)) ^ 2} :=
            fun ω hω ↦ by
              simp only [A, Set.mem_ofPred_eq] at hω ⊢
              rw [← sq_abs (M (k ^ 2) ω / (k ^ 2 : ℝ))]
              exact pow_le_pow_left₀ hε.le hω 2
          have h_le1 : ε ^ 2 * P.real (A k) ≤ ∫ ω, (M (k ^ 2) ω / (k ^ 2 : ℝ)) ^ 2 ∂P :=
            (mul_le_mul_of_nonneg_left (measureReal_mono hset) (sq_nonneg ε)).trans hmarkov
          have h_int_eq : ∫ ω, (M (k ^ 2) ω / (k ^ 2 : ℝ)) ^ 2 ∂P =
              (∫ ω, M (k ^ 2) ω ^ 2 ∂P) / ((k : ℝ) ^ 4) := by
            have hfun : (fun ω ↦ (M (k ^ 2) ω / (k ^ 2 : ℝ)) ^ 2) =
                fun ω ↦ M (k ^ 2) ω ^ 2 / ((k : ℝ) ^ 4) := by
              ext ω
              ring
            rw [hfun, integral_div]
          rw [h_int_eq] at h_le1
          have h_le2 : (∫ ω, M (k ^ 2) ω ^ 2 ∂P) / ((k : ℝ) ^ 4) ≤
              ((k : ℝ) ^ 2 * P.real Set.univ) / ((k : ℝ) ^ 4) := by
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            have h2 := hM_sq (k ^ 2)
            rw [Nat.cast_pow] at h2
            exact h2
          have h_le3 :
              P.real (A k) ≤ ((k : ℝ) ^ 2 * P.real Set.univ) / ((k : ℝ) ^ 4) / ε ^ 2 :=
            (le_div_iff₀' (sq_pos_of_pos hε)).2 (h_le1.trans h_le2)
          refine h_le3.trans_eq ?_
          field_simp [hk_pos.ne', hε.ne']
      have hsumm : Summable (fun k : ℕ ↦ (P.real Set.univ / ε ^ 2) * ((k : ℝ) ^ 2)⁻¹) :=
        (Real.summable_nat_pow_inv.mpr one_lt_two).mul_left _
      have htsum_ne_top : ∑' k : ℕ, P (A k) ≠ ∞ := by
        have hle : ∑' k : ℕ, P (A k) ≤
            ∑' k : ℕ, ENNReal.ofReal ((P.real Set.univ / ε ^ 2) * ((k : ℝ) ^ 2)⁻¹) := by
          refine tsum_le_tsum fun k ↦ ?_
          rw [← MeasureTheory.ofReal_measureReal (s := A k)]
          exact ENNReal.ofReal_le_ofReal (hA_le k)
        refine ne_top_of_le_ne_top ?_ hle
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsumm]
        exact ENNReal.ofReal_ne_top
      have hbc := measure_limsup_atTop_eq_zero htsum_ne_top
      have hae_not : ∀ᵐ ω ∂P, ¬ (ω ∈ Filter.limsup A atTop) :=
        compl_mem_ae_iff.mpr (by simpa using hbc)
      filter_upwards [hae_not] with ω hω
      simp only [Filter.mem_limsup_iff_frequently_mem, Filter.not_frequently,
        Set.mem_ofPred_eq, not_le, A] at hω
      exact hω
    filter_upwards [ae_all_iff.mpr h_eps] with ω hω
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
    rw [one_div] at hm
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hω m)
    refine ⟨K, fun k hk ↦ ?_⟩
    simpa only [Real.dist_eq, sub_zero, Nat.cast_pow] using (hK k hk).trans hm
  filter_upwards [hsq_ae] with ω hω
  have hbound : ∀ n : ℕ, 1 ≤ n →
      |M n ω / (n : ℝ)| ≤
        |M ((Nat.sqrt n) ^ 2) ω / ((Nat.sqrt n : ℝ) ^ 2)| + 2 / (Nat.sqrt n : ℝ) := by
    intro n hn
    set k := Nat.sqrt n
    have hk_pos : 1 ≤ k := Nat.sqrt_pos.mpr hn
    have hkR_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
    have hk_le : k ^ 2 ≤ n := by simpa only [sq] using Nat.sqrt_le n
    have hn_lt : n < (k + 1) ^ 2 := by
      simpa only [sq, Nat.succ_eq_add_one] using Nat.lt_succ_sqrt n
    have hdiff_M : |M n ω - M (k ^ 2) ω| ≤ (n - k ^ 2 : ℝ) := by
      have hsplit : M n ω - M (k ^ 2) ω =
          ∑ t ∈ Finset.Ico (k ^ 2) n, transitionDiff κ i j t ω := by
        dsimp only [M]
        have := Finset.sum_range_add_sum_Ico (fun t ↦ transitionDiff κ i j t ω) hk_le
        linarith
      rw [hsplit]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ t ∈ Finset.Ico (k ^ 2) n, |transitionDiff κ i j t ω|
          ≤ ∑ _t ∈ Finset.Ico (k ^ 2) n, (1 : ℝ) :=
            Finset.sum_le_sum fun t _ ↦ abs_transitionDiff_le_one κ i j t ω
        _ = ((n - k ^ 2 : ℕ) : ℝ) := by simp
        _ = (n : ℝ) - (k : ℝ) ^ 2 := by rw [Nat.cast_sub hk_le, Nat.cast_pow]
    have hdiff_le : (n : ℝ) - (k : ℝ) ^ 2 ≤ 2 * (k : ℝ) := by
      have h1 : n ≤ k ^ 2 + 2 * k := by
        have hpow : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
        omega
      have h1R : (n : ℝ) ≤ (k : ℝ) ^ 2 + 2 * (k : ℝ) := by exact_mod_cast h1
      linarith
    have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hk2_le_n : (k : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hk_le
    have hpart1 : |M (k ^ 2) ω / (n : ℝ)| ≤ |M (k ^ 2) ω / ((k : ℝ) ^ 2)| := by
      rw [abs_div, abs_div, abs_of_pos hnR_pos, abs_of_pos (sq_pos_of_pos hkR_pos)]
      exact div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hkR_pos) hk2_le_n
    have hpart2 : |(M n ω - M (k ^ 2) ω) / (n : ℝ)| ≤ 2 / (k : ℝ) := by
      rw [abs_div, abs_of_pos hnR_pos]
      calc |M n ω - M (k ^ 2) ω| / (n : ℝ)
          ≤ (2 * (k : ℝ)) / (n : ℝ) :=
            div_le_div_of_nonneg_right (hdiff_M.trans hdiff_le) hnR_pos.le
        _ ≤ (2 * (k : ℝ)) / ((k : ℝ) ^ 2) :=
            div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hkR_pos) hk2_le_n
        _ = 2 / (k : ℝ) := by field_simp [hkR_pos.ne']
    have htri : |M n ω / (n : ℝ)| ≤
        |M (k ^ 2) ω / (n : ℝ)| + |(M n ω - M (k ^ 2) ω) / (n : ℝ)| := by
      have heq :
          M n ω / (n : ℝ) = M (k ^ 2) ω / (n : ℝ) + (M n ω - M (k ^ 2) ω) / (n : ℝ) := by
        ring
      rw [heq]
      exact abs_add_le _ _
    linarith
  have hsqrt_tendsto : Tendsto Nat.sqrt atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦
      ⟨b ^ 2, fun n hn ↦ Nat.le_sqrt.mpr (by simpa only [sq] using hn)⟩
  have h1 : Tendsto (fun n : ℕ ↦
      |M ((Nat.sqrt n) ^ 2) ω / ((Nat.sqrt n : ℝ) ^ 2)|) atTop (𝓝 0) := by
    have hnorm := hω.abs
    simpa only [Function.comp_def, abs_zero, Nat.cast_pow] using hnorm.comp hsqrt_tendsto
  have h2 : Tendsto (fun n : ℕ ↦ (2 : ℝ) / (Nat.sqrt n : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).comp hsqrt_tendsto
  have hsum : Tendsto (fun n : ℕ ↦
      |M ((Nat.sqrt n) ^ 2) ω / ((Nat.sqrt n : ℝ) ^ 2)| + 2 / (Nat.sqrt n : ℝ))
      atTop (𝓝 0) := by
    simpa only [add_zero] using h1.add h2
  have hM_tendsto : Tendsto (fun n : ℕ ↦ M n ω / (n : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hsum
    filter_upwards [eventually_ge_atTop 1] with n hn
    simpa only [Real.norm_eq_abs] using hbound n hn
  refine hM_tendsto.congr fun n ↦ ?_
  simp only [M, sum_transitionDiff_eq]

/-- **Positivity of Stationary Probabilities for Irreducible Positive-Recurrent Chains**:
every state `i` has strictly positive stationary probability `0 < π.real {i}`. -/
theorem invariant_singleton_real_pos {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (κ : Kernel α α) [IsMarkovKernel κ] [Kernel.IsIrreducible Measure.count κ]
    {π : Measure α} [IsProbabilityMeasure π] (hπ : κ.Invariant π) (i : α) :
    0 < π.real {i} :=
  ENNReal.toReal_pos (hπ.apply_singleton_pos i).ne' (measure_ne_top π {i})

/-- **Strong Law for Departure Frequencies** (Wasserman, Section 23.3):
for an irreducible Markov chain with a stationary probability distribution `π`,
`N_i(n) / n → π {i}` almost surely under `markovChainLaw ν κ`. -/
theorem departureCount_div_tendsto_ae {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [DecidableEq α] (κ : Kernel α α) [IsMarkovKernel κ]
    [Kernel.IsIrreducible Measure.count κ] {π : Measure α} [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) (ν : Measure α) (i : α) :
    ∀ᵐ ω ∂markovChainLaw ν κ,
      Tendsto (fun n : ℕ ↦ (departureCount ω i n : ℝ) / (n : ℝ))
        atTop (𝓝 (π.real {i})) := by
  have : Nonempty α := nonempty_of_isProbabilityMeasure π
  filter_upwards [ergodic_visitCount_div_tendsto_ae κ hπ ν i] with ω hω
  have hshift : ((shift α)^[1] ω) = fun k ↦ ω (k + 1) := rfl
  have hiff := TauCeti.Probability.tendsto_visitCount_shift_iterate_div_iff ω i 1 (π.real {i})
  rw [hshift] at hiff
  have hdep :
      Tendsto (fun n : ℕ ↦ (visitCount ω i n : ℝ) / (n : ℝ)) atTop (𝓝 (π.real {i})) :=
    hiff.mp hω
  refine hdep.congr fun n ↦ ?_
  rw [visitCount_eq_count, Nat.count_eq_card_filter_range, departureCount]

/-- **Strong Law for Transition Frequencies** (Wasserman, Theorem 23.31):
`N_{ij}(n) / n → π {i} p_{ij}` almost surely under `markovChainLaw ν κ`. -/
theorem transitionCount_div_tendsto_ae {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [DecidableEq α] (ν : Measure α) [IsFiniteMeasure ν]
    (κ : Kernel α α) [IsMarkovKernel κ] [Kernel.IsIrreducible Measure.count κ]
    {π : Measure α} [IsProbabilityMeasure π] (hπ : κ.Invariant π) (i j : α) :
    ∀ᵐ ω ∂markovChainLaw ν κ,
      Tendsto (fun n : ℕ ↦ (transitionCount ω i j n : ℝ) / (n : ℝ))
        atTop (𝓝 (π.real {i} * transitionProb κ i j)) := by
  filter_upwards [transitionDiff_sum_div_tendsto_ae ν κ i j,
    departureCount_div_tendsto_ae κ hπ ν i] with ω hM hdep
  have hsum : Tendsto (fun n : ℕ ↦
      ((transitionCount ω i j n : ℝ) - transitionProb κ i j * (departureCount ω i n : ℝ)) /
        (n : ℝ) +
      transitionProb κ i j * ((departureCount ω i n : ℝ) / (n : ℝ)))
      atTop (𝓝 (0 + transitionProb κ i j * π.real {i})) :=
    hM.add (tendsto_const_nhds.mul hdep)
  rw [zero_add, mul_comm (transitionProb κ i j) (π.real {i})] at hsum
  refine hsum.congr fun n ↦ ?_
  by_cases hn : n = 0
  · simp [hn, transitionCount, departureCount]
  · have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    field_simp [hnR]
    ring

/-- **Strong Consistency of the Transition-Matrix MLE** (Wasserman, Theorem 23.31):
`p̂_{ij}(n) → p_{ij}` almost surely under `markovChainLaw ν κ`. -/
theorem transitionMLE_tendsto_ae {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [DecidableEq α] (ν : Measure α) [IsFiniteMeasure ν]
    (κ : Kernel α α) [IsMarkovKernel κ] [Kernel.IsIrreducible Measure.count κ]
    {π : Measure α} [IsProbabilityMeasure π] (hπ : κ.Invariant π) (i j : α) :
    ∀ᵐ ω ∂markovChainLaw ν κ,
      Tendsto (fun n : ℕ ↦ transitionMLE ω n i j) atTop (𝓝 (transitionProb κ i j)) := by
  have hpi_pos : 0 < π.real {i} := invariant_singleton_real_pos κ hπ i
  filter_upwards [transitionCount_div_tendsto_ae ν κ hπ i j,
    departureCount_div_tendsto_ae κ hπ ν i] with ω hnum hden
  have hdiv : Tendsto
      (fun n : ℕ ↦ ((transitionCount ω i j n : ℝ) / (n : ℝ)) /
        ((departureCount ω i n : ℝ) / (n : ℝ)))
      atTop (𝓝 ((π.real {i} * transitionProb κ i j) / π.real {i})) :=
    hnum.div hden hpi_pos.ne'
  rw [mul_div_cancel_left₀ _ hpi_pos.ne'] at hdiv
  have hev : ∀ᶠ n in atTop,
      ((transitionCount ω i j n : ℝ) / (n : ℝ)) / ((departureCount ω i n : ℝ) / (n : ℝ)) =
        transitionMLE ω n i j := by
    have hpos_ev : ∀ᶠ n in atTop, 0 < (departureCount ω i n : ℝ) / (n : ℝ) :=
      hden.eventually (Ioi_mem_nhds hpi_pos)
    filter_upwards [hpos_ev, eventually_ge_atTop 1] with n hn_pos hn1
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_ne_zero (by omega)).ne'
    have hdep_ne : (departureCount ω i n : ℝ) ≠ 0 := by
      intro h0
      rw [h0, zero_div] at hn_pos
      exact lt_irrefl 0 hn_pos
    rw [transitionMLE]
    field_simp [hnR, hdep_ne]
  exact hdiv.congr' hev

private lemma measurable_departureCount {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [DecidableEq α] (i : α) (n : ℕ) :
    Measurable fun ω : ℕ → α ↦ (departureCount ω i n : ℝ) := by
  have heq : (fun ω : ℕ → α ↦ (departureCount ω i n : ℝ)) =
      fun ω ↦ ∑ t ∈ Finset.range n, if ω t = i then (1 : ℝ) else 0 := by
    ext ω
    simp only [departureCount, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero]
  rw [heq]
  refine Finset.measurable_sum _ fun t _ ↦ ?_
  have hs : MeasurableSet {ω : ℕ → α | ω t = i} :=
    (measurableSet_singleton i).preimage (measurable_pi_apply t)
  exact Measurable.ite hs measurable_const measurable_const

private lemma measurable_transitionMLE {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [DecidableEq α] (i j : α) (n : ℕ) :
    Measurable fun ω : ℕ → α ↦ transitionMLE ω n i j := by
  have hm_num : Measurable fun ω : ℕ → α ↦ (transitionCount ω i j n : ℝ) := by
    have heq : (fun ω : ℕ → α ↦ (transitionCount ω i j n : ℝ)) = fun ω ↦
        ∑ t ∈ Finset.range n, if ω t = i ∧ ω (t + 1) = j then (1 : ℝ) else 0 := by
      ext ω
      simp only [transitionCount, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
        Nat.cast_zero]
    rw [heq]
    refine Finset.measurable_sum _ fun t _ ↦ ?_
    have hs : MeasurableSet {ω : ℕ → α | ω t = i ∧ ω (t + 1) = j} :=
      ((measurableSet_singleton i).preimage (measurable_pi_apply t)).inter
        ((measurableSet_singleton j).preimage (measurable_pi_apply (t + 1)))
    exact Measurable.ite hs measurable_const measurable_const
  exact hm_num.div (measurable_departureCount i n)

/-- **Weak Consistency of the Transition-Matrix MLE** (Wasserman, Theorem 23.31):
`p̂_{ij}(n) → p_{ij}` in probability under `markovChainLaw ν κ`. -/
theorem transitionMLE_weakly_consistent {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [DecidableEq α] (ν : Measure α) [IsFiniteMeasure ν]
    (κ : Kernel α α) [IsMarkovKernel κ] [Kernel.IsIrreducible Measure.count κ]
    {π : Measure α} [IsProbabilityMeasure π] (hπ : κ.Invariant π) (i j : α) :
    Ch06.IsWeaklyConsistent (markovChainLaw ν κ) (fun n ω ↦ transitionMLE ω n i j)
      (transitionProb κ i j) :=
  AllOfStatistics.Ch05.tendstoInMeasure_of_tendsto_ae
    (fun n ↦ (measurable_transitionMLE i j n).aestronglyMeasurable)
    (transitionMLE_tendsto_ae ν κ hπ i j)

/-! ### Part 4: Asymptotic Normality via McLeish's Martingale CLT (Theorem 23.31) -/

private lemma tendstoInDistribution_const_mul_gaussianReal {Ω Ω' Ω'' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace Ω'']
    {μ : Measure Ω} {μ' : Measure Ω'} {μ'' : Measure Ω''}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] [IsProbabilityMeasure μ'']
    {X : ℕ → Ω → ℝ} {W : Ω' → ℝ} {Z : Ω'' → ℝ} {v w : ℝ≥0} {c : ℝ}
    (hX : TendstoInDistribution X atTop (fun ω ↦ c * W ω) (fun _ ↦ μ) μ')
    (hW : HasLaw W (gaussianReal 0 v) μ') (hZ : HasLaw Z (gaussianReal 0 w) μ'')
    (hvw : c ^ 2 * (v : ℝ) = (w : ℝ)) :
    TendstoInDistribution X atTop Z (fun _ ↦ μ) μ'' := by
  have hlaw : μ'.map (fun ω ↦ c * W ω) = μ''.map Z := by
    change Measure.map ((fun x ↦ c * x) ∘ W) μ' = μ''.map Z
    rw [← AEMeasurable.map_map_of_aemeasurable (measurable_const_mul c).aemeasurable
      hW.aemeasurable, hW.map_eq, gaussianReal_map_const_mul, mul_zero, hZ.map_eq]
    congr 1
    apply NNReal.coe_injective
    simpa [NNReal.coe_mul] using hvw
  refine ⟨hX.forall_aemeasurable, hZ.aemeasurable, ?_⟩
  have heq : (⟨μ'.map (fun ω ↦ c * W ω), inferInstance⟩ : ProbabilityMeasure ℝ) =
      ⟨μ''.map Z, inferInstance⟩ := Subtype.ext hlaw
  exact heq ▸ hX.tendsto

/-- **Martingale Central Limit Theorem for Transition-Count Differences**:
`(√n)⁻¹ (N_{ij}(n) - p_{ij} N_i(n)) →ᵈ N(0, π_i p_{ij} (1 - p_{ij}))` under
`markovChainLaw ν κ` via McLeish's martingale CLT
(`IsMartingaleDiffArray.tendstoInDistribution_sum_of_sum_sq`). -/
theorem transitionDiffArray_sum_tendstoInDistribution {α Ω' : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [DecidableEq α] [MeasurableSpace Ω']
    (ν : Measure α) [IsProbabilityMeasure ν] (κ : Kernel α α) [IsMarkovKernel κ]
    [Kernel.IsIrreducible Measure.count κ] {π : Measure α} [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) (i j : α) {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {W : Ω' → ℝ}
    (hW : HasLaw W
      (gaussianReal 0 (π.real {i} * transitionProb κ i j * (1 - transitionProb κ i j)).toNNReal)
      μ') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ ∑ t ∈ Finset.range n, transitionDiffArray κ i j n t ω)
      atTop W (fun _ ↦ markovChainLaw ν κ) μ' := by
  set P := markovChainLaw ν κ
  set p := transitionProb κ i j
  have hp0 : 0 ≤ p := transitionProb_nonneg κ i j
  have hp1 : p ≤ 1 := transitionProb_le_one κ i j
  have hmda := isMartingaleDiffArray_transitionDiffArray ν κ i j
  let rmax : ℕ → (ℕ → α) → ℝ≥0 :=
    fun n ω ↦ (Finset.range n).sup fun t ↦ ‖transitionDiffArray κ i j n t ω‖₊
  have hmax_le (n : ℕ) (ω : ℕ → α) : rmax n ω ≤ 1 := by
    refine Finset.sup_le fun t _ ↦ ?_
    by_cases hn : n = 0
    · simp [transitionDiffArray, hn]
    · have hn1 : (1 : ℝ) ≤ √(n : ℝ) := by
        have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn)
        simpa using Real.sqrt_le_sqrt this
      have hbd : |transitionDiffArray κ i j n t ω| ≤ 1 := by
        simp only [transitionDiffArray, hn, ↓reduceIte, abs_mul, abs_inv,
          abs_of_nonneg (Real.sqrt_nonneg _)]
        have hinv : (√(n : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn1
        exact (mul_le_mul_of_nonneg_left (abs_transitionDiff_le_one κ i j t ω)
          (by positivity)).trans (by simpa using hinv)
      simpa [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs] using hbd
  have hmax : ∃ C : ℝ≥0, ∀ n,
      ∫⁻ ω, ((rmax n ω : ℝ≥0) : ℝ≥0∞) ^ 2 ∂P ≤ C := by
    refine ⟨1, fun n ↦ ?_⟩
    calc ∫⁻ ω, ((rmax n ω : ℝ≥0) : ℝ≥0∞) ^ 2 ∂P
        ≤ ∫⁻ _ : ℕ → α, (1 : ℝ≥0∞) ∂P := by
          refine lintegral_mono fun ω ↦ ?_
          have h1 : ((rmax n ω : ℝ≥0) : ℝ≥0∞) ≤ 1 := by exact_mod_cast hmax_le n ω
          simpa using pow_le_pow_left' h1 2
      _ = 1 := by simp
  have hmax0 : TendstoInMeasure P (fun n ω ↦ (rmax n ω : ℝ)) atTop 0 := by
    rw [tendstoInMeasure_iff_dist]
    intro ε hε
    have hsqrt_inv : Tendsto (fun n : ℕ ↦ (√(n : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hsqrt_inv.eventually (gt_mem_nhds hε), eventually_ge_atTop 1] with n hn _
    have hsup_le (ω : ℕ → α) : (rmax n ω : ℝ) ≤ (√(n : ℝ))⁻¹ := by
      rw [← NNReal.coe_mk (√(n : ℝ))⁻¹ (by positivity), NNReal.coe_le_coe]
      refine Finset.sup_le fun t _ ↦ ?_
      have hne : n ≠ 0 := by omega
      have hbd : |transitionDiffArray κ i j n t ω| ≤ (√(n : ℝ))⁻¹ := by
        simp only [transitionDiffArray, hne, ↓reduceIte, abs_mul, abs_inv,
          abs_of_nonneg (Real.sqrt_nonneg _)]
        exact mul_le_of_le_one_right (by positivity) (abs_transitionDiff_le_one κ i j t ω)
      simpa [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs] using hbd
    have hset : {ω : ℕ → α | ε ≤ dist (rmax n ω : ℝ) 0} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero,
        abs_of_nonneg (NNReal.coe_nonneg _), Set.mem_empty_iff_false, iff_false, not_le]
      exact (hsup_le ω).trans_lt hn
    have hmeas0 : P {ω : ℕ → α | ε ≤ dist (rmax n ω : ℝ) 0} = 0 := by
      rw [hset, measure_empty]
    simpa only [Pi.zero_apply] using hmeas0.symm
  let σ2 : ℝ≥0 := (π.real {i} * p * (1 - p)).toNNReal
  have hσ2_coe : (σ2 : ℝ) = π.real {i} * p * (1 - p) :=
    Real.coe_toNNReal _ (mul_nonneg (mul_nonneg measureReal_nonneg hp0) (sub_nonneg.mpr hp1))
  have hsq : TendstoInMeasure P
      (fun n ω ↦ ∑ t ∈ Finset.range n, transitionDiffArray κ i j n t ω ^ 2)
      atTop (fun _ ↦ (σ2 : ℝ)) := by
    refine AllOfStatistics.Ch05.tendstoInMeasure_of_tendsto_ae (fun n ↦ ?_) ?_
    · exact (Finset.measurable_sum _ fun t ht ↦
        (hmda.measurable (Finset.mem_range.mp ht)).pow_const 2).aestronglyMeasurable
    · filter_upwards [transitionCount_div_tendsto_ae ν κ hπ i j,
        departureCount_div_tendsto_ae κ hπ ν i] with ω htr hdep
      have hlim : Tendsto (fun n : ℕ ↦
          (1 - 2 * p) * ((transitionCount ω i j n : ℝ) / (n : ℝ)) +
            p ^ 2 * ((departureCount ω i n : ℝ) / (n : ℝ)))
          atTop (𝓝 ((1 - 2 * p) * (π.real {i} * p) + p ^ 2 * π.real {i})) :=
        (tendsto_const_nhds.mul htr).add (tendsto_const_nhds.mul hdep)
      have heq_lim : (1 - 2 * p) * (π.real {i} * p) + p ^ 2 * π.real {i} = (σ2 : ℝ) := by
        rw [hσ2_coe]
        ring
      rw [heq_lim] at hlim
      refine hlim.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn1
      have hne : n ≠ 0 := by omega
      have hsum_sq : ∑ t ∈ Finset.range n, transitionDiffArray κ i j n t ω ^ 2 =
          (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, transitionDiff κ i j t ω ^ 2 := by
        have hterm (t : ℕ) : transitionDiffArray κ i j n t ω ^ 2 =
            (n : ℝ)⁻¹ * transitionDiff κ i j t ω ^ 2 := by
          simp only [transitionDiffArray, hne, ↓reduceIte, mul_pow, inv_pow,
            Real.sq_sqrt (Nat.cast_nonneg n)]
        simp_rw [hterm, ← Finset.mul_sum]
      rw [hsum_sq, sum_transitionDiff_sq_eq]
      ring
  exact hmda.tendstoInDistribution_sum_of_sum_sq hmax hmax0 σ2 hsq hW

/-- **Asymptotic Normality of the Transition-Matrix MLE (`√n` scaling)**
(Wasserman, Theorem 23.31):
`√n * (p̂_{ij}(n) - p_{ij}) →ᵈ N(0, p_{ij} (1 - p_{ij}) / π_i)` under
`markovChainLaw ν κ`. -/
theorem transitionMLE_asymptotically_normal {α Ω' : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [DecidableEq α] [MeasurableSpace Ω']
    (ν : Measure α) [IsProbabilityMeasure ν] (κ : Kernel α α) [IsMarkovKernel κ]
    [Kernel.IsIrreducible Measure.count κ] {π : Measure α} [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) (i j : α) {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {W : Ω' → ℝ}
    (hW : HasLaw W
      (gaussianReal 0 (transitionProb κ i j * (1 - transitionProb κ i j) / π.real {i}).toNNReal)
      μ') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) * (transitionMLE ω n i j - transitionProb κ i j))
      atTop W (fun _ ↦ markovChainLaw ν κ) μ' := by
  set P := markovChainLaw ν κ
  set p := transitionProb κ i j
  have hpi_pos : 0 < π.real {i} := invariant_singleton_real_pos κ hπ i
  have hp0 : 0 ≤ p := transitionProb_nonneg κ i j
  have hp1 : p ≤ 1 := transitionProb_le_one κ i j
  let σ2 : ℝ≥0 := (π.real {i} * p * (1 - p)).toNNReal
  let v : ℝ≥0 := (p * (1 - p) / π.real {i}).toNNReal
  have hσ2_coe : (σ2 : ℝ) = π.real {i} * p * (1 - p) :=
    Real.coe_toNNReal _ (mul_nonneg (mul_nonneg hpi_pos.le hp0) (sub_nonneg.mpr hp1))
  have hv_coe : (v : ℝ) = p * (1 - p) / π.real {i} :=
    Real.coe_toNNReal _ (div_nonneg (mul_nonneg hp0 (sub_nonneg.mpr hp1)) hpi_pos.le)
  have hMcl := transitionDiffArray_sum_tendstoInDistribution ν κ hπ i j (Ω' := ℝ)
    (μ' := gaussianReal 0 σ2) (W := (id : ℝ → ℝ)) ⟨aemeasurable_id, Measure.map_id⟩
  let D : ℕ → (ℕ → α) → ℝ := fun n ω ↦ (departureCount ω i n : ℝ) / (n : ℝ)
  have hD_meas : ∀ n, AEMeasurable (D n) P := fun n ↦
    ((measurable_departureCount i n).div_const (n : ℝ)).aemeasurable
  have hD_prob : TendstoInMeasure P D atTop (fun _ ↦ π.real {i}) :=
    AllOfStatistics.Ch05.tendstoInMeasure_of_tendsto_ae (fun n ↦ (hD_meas n).aestronglyMeasurable)
      (departureCount_div_tendsto_ae κ hπ ν i)
  have hdiv := AllOfStatistics.Ch05.slutsky_div hMcl hD_prob hpi_pos.ne' hD_meas
  have hdiv_W : TendstoInDistribution
      (fun n ω ↦ (∑ t ∈ Finset.range n, transitionDiffArray κ i j n t ω) / D n ω)
      atTop W (fun _ ↦ P) μ' := by
    refine tendstoInDistribution_const_mul_gaussianReal (c := (π.real {i})⁻¹)
      (v := σ2) (w := v) ?_ ⟨aemeasurable_id, Measure.map_id⟩ hW ?_
    · simpa only [div_eq_inv_mul] using hdiv
    · rw [hσ2_coe, hv_coe]
      field_simp [hpi_pos.ne']
  let Y : ℕ → (ℕ → α) → ℝ := fun n ω ↦ √(n : ℝ) * (transitionMLE ω n i j - p)
  have hY_meas : ∀ n, AEMeasurable (Y n) P := fun n ↦
    (((measurable_transitionMLE i j n).sub_const p).const_mul _).aemeasurable
  have hdiff_zero : TendstoInMeasure P
      (Y - fun n ω ↦ (∑ t ∈ Finset.range n, transitionDiffArray κ i j n t ω) / D n ω)
      atTop 0 := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    have hD_ball := tendstoInMeasure_iff_dist.mp hD_prob (π.real {i} / 2) (half_pos hpi_pos)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hD_ball
      (fun _ ↦ bot_le) fun n ↦ ?_
    by_cases hn : n = 0
    · have h_empty : {ω : ℕ → α | ε ≤ ‖(Y - fun n ω ↦
          (∑ t ∈ Finset.range n, transitionDiffArray κ i j n t ω) / D n ω) n ω -
          (0 : (ℕ → α) → ℝ) ω‖} = ∅ := by
        ext ω
        simp [Y, hn, hε.not_ge]
      rw [h_empty, measure_empty]
      exact bot_le
    · refine measure_mono fun ω hω ↦ ?_
      simp only [Set.mem_ofPred_eq, Pi.sub_apply, Pi.zero_apply, sub_zero, Real.norm_eq_abs,
        Real.dist_eq] at hω ⊢
      by_contra hlt
      push Not at hlt
      have hD_pos : 0 < D n ω := by
        have hsub : -(π.real {i} / 2) < D n ω - π.real {i} := (abs_lt.mp hlt).1
        linarith
      have hdep_ne : (departureCount ω i n : ℝ) ≠ 0 := by
        intro h0
        simp [D, h0] at hD_pos
      have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hsq_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hnR_pos
      have heq :
          Y n ω = (∑ t ∈ Finset.range n, transitionDiffArray κ i j n t ω) / D n ω := by
        have hsum_arr : ∑ t ∈ Finset.range n, transitionDiffArray κ i j n t ω =
            (√(n : ℝ))⁻¹ *
              ((transitionCount ω i j n : ℝ) - p * (departureCount ω i n : ℝ)) := by
          simp only [transitionDiffArray, hn, ↓reduceIte, ← Finset.mul_sum,
            sum_transitionDiff_eq]
          rfl
        rw [hsum_arr]
        dsimp only [Y, D, transitionMLE]
        field_simp [hnR_pos.ne', hdep_ne, hsq_pos.ne']
        rw [Real.sq_sqrt hnR_pos.le]
        ring
      rw [heq, sub_self, abs_zero] at hω
      exact hε.not_ge hω
  exact tendstoInDistribution_of_tendstoInMeasure_sub Y W hdiv_W hdiff_zero hY_meas

/-- **Asymptotic Normality of the Transition-Matrix MLE (`√N_i` scaling)**
(Wasserman, Theorem 23.31):
`√(N_i(n)) * (p̂_{ij}(n) - p_{ij}) →ᵈ N(0, p_{ij} (1 - p_{ij}))` under
`markovChainLaw ν κ`. -/
theorem transitionMLE_sqrt_departure_asymptotically_normal {α Ω' : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [DecidableEq α] [MeasurableSpace Ω']
    (ν : Measure α) [IsProbabilityMeasure ν] (κ : Kernel α α) [IsMarkovKernel κ]
    [Kernel.IsIrreducible Measure.count κ] {π : Measure α} [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) (i j : α) {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {W : Ω' → ℝ}
    (hW : HasLaw W
      (gaussianReal 0 (transitionProb κ i j * (1 - transitionProb κ i j)).toNNReal) μ') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦
        √(departureCount ω i n : ℝ) * (transitionMLE ω n i j - transitionProb κ i j))
      atTop W (fun _ ↦ markovChainLaw ν κ) μ' := by
  set P := markovChainLaw ν κ
  set p := transitionProb κ i j
  have hpi_pos : 0 < π.real {i} := invariant_singleton_real_pos κ hπ i
  have hp0 : 0 ≤ p := transitionProb_nonneg κ i j
  have hp1 : p ≤ 1 := transitionProb_le_one κ i j
  let v : ℝ≥0 := (p * (1 - p) / π.real {i}).toNNReal
  let w : ℝ≥0 := (p * (1 - p)).toNNReal
  have hv_coe : (v : ℝ) = p * (1 - p) / π.real {i} :=
    Real.coe_toNNReal _ (div_nonneg (mul_nonneg hp0 (sub_nonneg.mpr hp1)) hpi_pos.le)
  have hw_coe : (w : ℝ) = p * (1 - p) :=
    Real.coe_toNNReal _ (mul_nonneg hp0 (sub_nonneg.mpr hp1))
  have hnorm := transitionMLE_asymptotically_normal ν κ hπ i j (Ω' := ℝ)
    (μ' := gaussianReal 0 v) (W := (id : ℝ → ℝ)) ⟨aemeasurable_id, Measure.map_id⟩
  let R : ℕ → (ℕ → α) → ℝ :=
    fun n ω ↦ √((departureCount ω i n : ℝ) / (n : ℝ))
  have hD_meas :
      ∀ n, AEStronglyMeasurable (fun ω ↦ (departureCount ω i n : ℝ) / (n : ℝ)) P :=
    fun n ↦ ((measurable_departureCount i n).div_const (n : ℝ)).aestronglyMeasurable
  have hD_prob : TendstoInMeasure P (fun n ω ↦ (departureCount ω i n : ℝ) / (n : ℝ))
      atTop (fun _ ↦ π.real {i}) :=
    AllOfStatistics.Ch05.tendstoInMeasure_of_tendsto_ae hD_meas
      (departureCount_div_tendsto_ae κ hπ ν i)
  have hR_prob : TendstoInMeasure P R atTop (fun _ ↦ √(π.real {i})) :=
    AllOfStatistics.Ch05.continuous_mapping_prob Real.continuous_sqrt hD_meas hD_prob
  have hR_meas : ∀ n, AEMeasurable (R n) P := fun n ↦
    (Real.continuous_sqrt.measurable.comp
      ((measurable_departureCount i n).div_const _)).aemeasurable
  have hmul := AllOfStatistics.Ch05.slutsky_mul hnorm hR_prob hR_meas
  have hmul_W : TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) * (transitionMLE ω n i j - p) * R n ω)
      atTop W (fun _ ↦ P) μ' := by
    refine tendstoInDistribution_const_mul_gaussianReal (c := √(π.real {i}))
      (v := v) (w := w) hmul ⟨aemeasurable_id, Measure.map_id⟩ hW ?_
    rw [hv_coe, hw_coe, Real.sq_sqrt hpi_pos.le]
    field_simp [hpi_pos.ne']
  refine hmul_W.congr (fun n ↦ Eventually.of_forall fun ω ↦ ?_) EventuallyEq.rfl
  by_cases hn : n = 0
  · simp [hn, R, departureCount]
  · have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    dsimp only [R]
    calc √(n : ℝ) * (transitionMLE ω n i j - p) *
          √((departureCount ω i n : ℝ) / (n : ℝ))
        = (√(n : ℝ) * √((departureCount ω i n : ℝ) / (n : ℝ))) *
            (transitionMLE ω n i j - p) := by ring
      _ = √((n : ℝ) * ((departureCount ω i n : ℝ) / (n : ℝ))) *
            (transitionMLE ω n i j - p) := by
          rw [← Real.sqrt_mul hnR_pos.le]
      _ = √(departureCount ω i n : ℝ) * (transitionMLE ω n i j - p) := by
          rw [mul_div_cancel₀ _ hnR_pos.ne']

/-- **Studentized Asymptotic Normality of the Transition-Matrix MLE** (Wasserman, Theorem 23.31):
when `0 < p_{ij} < 1`, with estimated standard error
`sê_n = √(p̂_{ij}(n) (1 - p̂_{ij}(n)) / N_i(n))`,
`(p̂_{ij}(n) - p_{ij}) / sê_n →ᵈ N(0, 1)` under `markovChainLaw ν κ`. -/
theorem transitionMLE_studentized_asymptotically_normal {α Ω' : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [DecidableEq α] [MeasurableSpace Ω']
    (ν : Measure α) [IsProbabilityMeasure ν] (κ : Kernel α α) [IsMarkovKernel κ]
    [Kernel.IsIrreducible Measure.count κ] {π : Measure α} [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) (i j : α) (hp0 : 0 < transitionProb κ i j)
    (hp1 : transitionProb κ i j < 1) {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) μ') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦
        (transitionMLE ω n i j - transitionProb κ i j) /
          √(transitionMLE ω n i j * (1 - transitionMLE ω n i j) /
            (departureCount ω i n : ℝ)))
      atTop Z (fun _ ↦ markovChainLaw ν κ) μ' := by
  set P := markovChainLaw ν κ
  set p := transitionProb κ i j
  have hp_var_pos : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.mpr hp1)
  let w : ℝ≥0 := (p * (1 - p)).toNNReal
  have hw_coe : (w : ℝ) = p * (1 - p) := Real.coe_toNNReal _ hp_var_pos.le
  have hsqrt_dep := transitionMLE_sqrt_departure_asymptotically_normal ν κ hπ i j (Ω' := ℝ)
    (μ' := gaussianReal 0 w) (W := (id : ℝ → ℝ)) ⟨aemeasurable_id, Measure.map_id⟩
  let S : ℕ → (ℕ → α) → ℝ :=
    fun n ω ↦ √(transitionMLE ω n i j * (1 - transitionMLE ω n i j))
  have hS_meas : ∀ n, AEMeasurable (S n) P := fun n ↦
    (Real.continuous_sqrt.measurable.comp
      ((measurable_transitionMLE i j n).mul
        (measurable_const.sub (measurable_transitionMLE i j n)))).aemeasurable
  have hMLE_prob : TendstoInMeasure P (fun n ω ↦ transitionMLE ω n i j) atTop (fun _ ↦ p) :=
    transitionMLE_weakly_consistent ν κ hπ i j
  have hS_prob : TendstoInMeasure P S atTop (fun _ ↦ √(p * (1 - p))) := by
    have hcont : Continuous fun x : ℝ ↦ √(x * (1 - x)) := by fun_prop
    exact AllOfStatistics.Ch05.continuous_mapping_prob (X := fun n ω ↦ transitionMLE ω n i j)
      hcont (fun n ↦ (measurable_transitionMLE i j n).aestronglyMeasurable) hMLE_prob
  have hs_ne : √(p * (1 - p)) ≠ 0 := (Real.sqrt_pos.mpr hp_var_pos).ne'
  have hdiv := AllOfStatistics.Ch05.slutsky_div hsqrt_dep hS_prob hs_ne hS_meas
  have hdiv_Z : TendstoInDistribution
      (fun (n : ℕ) ω ↦
        (√(departureCount ω i n : ℝ) * (transitionMLE ω n i j - p)) / S n ω)
      atTop Z (fun _ ↦ P) μ' := by
    refine tendstoInDistribution_const_mul_gaussianReal (c := (√(p * (1 - p)))⁻¹)
      (v := w) (w := 1) ?_ ⟨aemeasurable_id, Measure.map_id⟩ hZ ?_
    · simpa only [div_eq_inv_mul] using hdiv
    · rw [hw_coe, inv_pow, Real.sq_sqrt hp_var_pos.le, NNReal.coe_one]
      exact inv_mul_cancel₀ hp_var_pos.ne'
  refine hdiv_Z.congr (fun n ↦ Eventually.of_forall fun ω ↦ ?_) EventuallyEq.rfl
  have hprod_nonneg : 0 ≤ transitionMLE ω n i j * (1 - transitionMLE ω n i j) :=
    mul_nonneg (transitionMLE_nonneg ω n i j) (sub_nonneg.mpr (transitionMLE_le_one ω n i j))
  dsimp only [S]
  rw [Real.sqrt_div hprod_nonneg]
  by_cases ha : √(transitionMLE ω n i j * (1 - transitionMLE ω n i j)) = 0
  · simp [ha]
  · by_cases hb : √(departureCount ω i n : ℝ) = 0
    · simp [hb]
    · field_simp [ha, hb]

/-- **Studentized Asymptotic Normality (`Ch06.IsAsymptoticallyNormal` form)**
(Wasserman, Theorem 23.31):
`transitionMLE · · i j` satisfies `Ch06.IsAsymptoticallyNormal` with estimated standard error
`√(p̂_{ij}(n) (1 - p̂_{ij}(n)) / N_i(n))` under `markovChainLaw ν κ`. -/
theorem transitionMLE_isAsymptoticallyNormal {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [DecidableEq α] (ν : Measure α) [IsProbabilityMeasure ν]
    (κ : Kernel α α) [IsMarkovKernel κ] [Kernel.IsIrreducible Measure.count κ]
    {π : Measure α} [IsProbabilityMeasure π] (hπ : κ.Invariant π) (i j : α)
    (hp0 : 0 < transitionProb κ i j) (hp1 : transitionProb κ i j < 1) :
    Ch06.IsAsymptoticallyNormal (markovChainLaw ν κ)
      (fun n ω ↦ transitionMLE ω n i j)
      (fun n ω ↦
        √(transitionMLE ω n i j * (1 - transitionMLE ω n i j) / (departureCount ω i n : ℝ)))
      (transitionProb κ i j) :=
  transitionMLE_studentized_asymptotically_normal ν κ hπ i j hp0 hp1
    ⟨aemeasurable_id, Measure.map_id⟩

/-- **Full Wasserman Theorem 23.31 for Irreducible Ergodic Markov Chains**:
given an irreducible ergodic Markov kernel `κ` on a nonempty space with measurable singletons and
decidable equality, there exists a unique invariant probability distribution `π` (with `0 < π {i}`
for every state `i`) such that for any initial probability law `ν` and states `i, j`:
1. `p̂_{ij}(n) → p_{ij}` almost surely and in probability (`IsWeaklyConsistent`),
2. `√n * (p̂_{ij}(n) - p_{ij}) →ᵈ N(0, p_{ij} (1 - p_{ij}) / π_i)`,
3. `√N_i(n) * (p̂_{ij}(n) - p_{ij}) →ᵈ N(0, p_{ij} (1 - p_{ij}))`, and
4. when `0 < p_{ij} < 1`, the studentized statistic
   `(p̂_{ij}(n) - p_{ij}) / sê_n →ᵈ N(0, 1)`. -/
theorem transitionMLE_ergodic_asymptotics {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [DecidableEq α] [Nonempty α]
    (κ : Kernel α α) [IsMarkovKernel κ] [Kernel.IsIrreducible Measure.count κ]
    (herg : IsErgodicChain κ) :
    ∃ π : Measure α, IsProbabilityMeasure π ∧ κ.Invariant π ∧
      (∀ π' : Measure α, IsProbabilityMeasure π' → κ.Invariant π' → π' = π) ∧
      (∀ i, 0 < π.real {i}) ∧
      ∀ (ν : Measure α) [IsProbabilityMeasure ν] (i j : α),
        (∀ᵐ ω ∂markovChainLaw ν κ,
          Tendsto (fun n : ℕ ↦ transitionMLE ω n i j) atTop (𝓝 (transitionProb κ i j))) ∧
        Ch06.IsWeaklyConsistent (markovChainLaw ν κ) (fun n ω ↦ transitionMLE ω n i j)
          (transitionProb κ i j) ∧
        TendstoInDistribution
          (fun (n : ℕ) ω ↦ √(n : ℝ) * (transitionMLE ω n i j - transitionProb κ i j))
          atTop (id : ℝ → ℝ) (fun _ ↦ markovChainLaw ν κ)
          (gaussianReal 0
            (transitionProb κ i j * (1 - transitionProb κ i j) / π.real {i}).toNNReal) ∧
        TendstoInDistribution
          (fun (n : ℕ) ω ↦
            √(departureCount ω i n : ℝ) * (transitionMLE ω n i j - transitionProb κ i j))
          atTop (id : ℝ → ℝ) (fun _ ↦ markovChainLaw ν κ)
          (gaussianReal 0 (transitionProb κ i j * (1 - transitionProb κ i j)).toNNReal) ∧
        (0 < transitionProb κ i j → transitionProb κ i j < 1 →
          Ch06.IsAsymptoticallyNormal (markovChainLaw ν κ)
            (fun n ω ↦ transitionMLE ω n i j)
            (fun n ω ↦ √(transitionMLE ω n i j * (1 - transitionMLE ω n i j) /
              (departureCount ω i n : ℝ)))
            (transitionProb κ i j)) := by
  obtain ⟨x₀⟩ := ‹Nonempty α›
  obtain ⟨π, ⟨hprob, hinv⟩, huniq⟩ := (herg x₀).1.existsUnique_invariant_probability
  refine ⟨π, hprob, hinv, fun π' hprob' hinv' ↦ huniq π' ⟨hprob', hinv'⟩,
    invariant_singleton_real_pos κ hinv, fun ν _ i j ↦ ?_⟩
  exact ⟨transitionMLE_tendsto_ae ν κ hinv i j,
    transitionMLE_weakly_consistent ν κ hinv i j,
    transitionMLE_asymptotically_normal ν κ hinv i j ⟨aemeasurable_id, Measure.map_id⟩,
    transitionMLE_sqrt_departure_asymptotically_normal ν κ hinv i j
      ⟨aemeasurable_id, Measure.map_id⟩,
    fun hp0 hp1 ↦ transitionMLE_isAsymptoticallyNormal ν κ hinv i j hp0 hp1⟩

end TransitionMatrixMLE

end AllOfStatistics.Ch23
