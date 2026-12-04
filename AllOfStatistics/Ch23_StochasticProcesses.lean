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

import Mathlib.Analysis.PSeries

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

/-- **Stationary / Invariant Distribution `π = π P`** (Wasserman, Definition 23.23). -/
abbrev IsStationaryDistribution {α : Type*} [MeasurableSpace α] (κ : Kernel α α)
    (π : Measure α) : Prop :=
  κ.Invariant π

/-- Under a stationary initial law `π`, every time coordinate `X_n` has law `π`, and the path
shift is measure-preserving iff `π` is stationary. -/
theorem stationary_iff_shift_measurePreserving {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsFiniteMeasure ν] (κ : Kernel α α) [IsMarkovKernel κ] :
    (MeasurePreserving (TauCeti.Probability.shift α)
        (markovChainLaw ν κ) (markovChainLaw ν κ) ↔ κ.Invariant ν) ∧
      (κ.Invariant ν → ∀ n : ℕ, (markovChainLaw ν κ).map (fun x ↦ x n) = ν) :=
  ⟨Measure.measurePreserving_shift_markovChainLaw_iff ν κ,
    fun hν n ↦ hν.markovChainLaw_map_eval_of_stationary n⟩

/-- **Limiting Distribution of a Markov Chain** (Wasserman, Definition 23.24):
`((κ ^ n) i).real {j} → π.real {j}` independently of the starting state `i`. -/
def HasLimitingDistribution {α : Type*} [MeasurableSpace α] (κ : Kernel α α)
    (π : Measure α) : Prop :=
  ∀ i j : α, Tendsto (fun n : ℕ ↦ ((κ ^ n) i).real {j}) atTop (𝓝 (π.real {j}))

/-- **Detailed Balance Implies Stationarity** (Wasserman, Theorem 23.26):
on countable discrete state spaces, detailed balance `∀ x y, π {x} * κ x {y} = π {y} * κ y {x}`
implies `κ.Invariant π`. -/
theorem invariant_of_detailed_balance {α : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] (κ : Kernel α α) [IsMarkovKernel κ] (π : Measure α)
    (hdb : ∀ x y : α, π {x} * κ x {y} = π {y} * κ y {x}) :
    κ.Invariant π :=
  (Kernel.isReversible_iff_singleton.mpr hdb).invariant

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
  · intro i j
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
