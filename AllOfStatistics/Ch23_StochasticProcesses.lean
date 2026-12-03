/-
Copyright (c) 2026 All of Statistics Formalization Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: All of Statistics Formalization Contributors
-/
module

public import AllOfStatistics.Ch05_Convergence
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
public import TauCeti.Probability.PointProcess.Poisson.Basic
public import TauCeti.Probability.Process.MarkovChain
public import TauCeti.Probability.Renewal.Exponential.Basic
public import TauCeti.Probability.Renewal.Exponential.Poisson
public import TauCeti.Probability.Renewal.Exponential.Process
public import TauCeti.Probability.Renewal.Restart.Exponential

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

end AllOfStatistics.Ch23
