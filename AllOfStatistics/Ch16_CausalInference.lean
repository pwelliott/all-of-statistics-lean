/-
Copyright (c) 2026 All of Statistics Formalization Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: All of Statistics Formalization Contributors
-/
module

public import AllOfStatistics.Ch05_Convergence
public import TauCeti.Statistics.MissingData.AugmentedIPW
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Kernel.Condexp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Independence.Conditional

/-!
# Chapter 16: Causal Inference

Formalization of potential outcomes, causal consistency, randomization identifying the average
treatment effect (ATE) and causal regression, consistent difference-in-means and backdoor
plug-in estimators, general backdoor adjustment, doubly robust two-arm AIPW, and Simpson's
paradox from Chapter 16 of Larry Wasserman's *All of Statistics*.

## Main definitions

* `AllOfStatistics.Ch16.obsOutcome` and `AllOfStatistics.Ch16.obsOutcomeGen`: observed
  outcomes under causal consistency for binary and general treatments.
* `AllOfStatistics.Ch16.ate` and `AllOfStatistics.Ch16.cate`: the average treatment effect
  and conditional average treatment effect.
* `AllOfStatistics.Ch16.causalRegression`: the causal regression `θ(x) = 𝔼[Y | do(X = x)]`.
* `AllOfStatistics.Ch16.diffInMeansEst` and `AllOfStatistics.Ch16.backdoorPlugInEst`:
  sample difference-in-means and backdoor plug-in estimators.

## Main results

* `AllOfStatistics.Ch16.ate_eq_diff_cond_exp_of_indep` and
  `AllOfStatistics.Ch16.diffInMeansEst_weakly_consistent`: Theorem 16.3 and consistent
  estimation of the ATE under randomization.
* `AllOfStatistics.Ch16.randomization_causalRegression_eq_condExp` and
  `AllOfStatistics.Ch16.causalRegression_ne_obsRegression_without_randomization`:
  Theorem 16.4 (identifiability of `𝔼[Y | do(X = x)]` vs observational regression).
* `AllOfStatistics.Ch16.backdoor_adjustment_general` and
  `AllOfStatistics.Ch16.backdoor_plugIn_consistent`: Theorem 16.6 (general backdoor
  adjustment and consistent plug-in estimation).
* `AllOfStatistics.Ch16.aipw_ate_double_robustness` and `AllOfStatistics.Ch16.simpsons_paradox`:
  doubly robust two-arm ATE AIPW and Simpson's paradox (§16.4).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory

namespace AllOfStatistics.Ch16

/-- **Causal Consistency**: the observed outcome `Y = if A then Y₁ else Y₀` induced by a
binary treatment indicator `A : Ω → Bool` and potential outcomes `Y₀, Y₁ : Ω → ℝ`. -/
def obsOutcome {Ω : Type*} (A : Ω → Bool) (Y₀ Y₁ : Ω → ℝ) (ω : Ω) : ℝ :=
  if A ω then Y₁ ω else Y₀ ω

/-- The **Average Treatment Effect (ATE)** `θ = 𝔼[Y₁] - 𝔼[Y₀]` under a measure `μ`. -/
noncomputable def ate {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Y₀ Y₁ : Ω → ℝ) : ℝ :=
  μ[Y₁] - μ[Y₀]

/-- Under a probability measure `μ`, if `Y` is independent of a measurable treatment indicator
`A : Ω → Bool` and `μ (A ⁻¹' {b}) ≠ 0`, then the conditional expectation of `Y` given `A = b`
equals the unconditional expectation `𝔼[Y]`. -/
theorem cond_exp_eq_exp_of_indep {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A : Ω → Bool} (hA : Measurable A) {Y : Ω → ℝ}
    (hY : Integrable Y μ) {b : Bool} (hb : μ (A ⁻¹' {b}) ≠ 0) (hAY : IndepFun A Y μ) :
    (μ[|A ← b])[Y] = μ[Y] := by
  have hS : MeasurableSet (A ⁻¹' {b}) := hA (measurableSet_singleton b)
  let ind : Bool → ℝ := fun b' ↦ if b' = b then 1 else 0
  have h_ind_meas : Measurable ind :=
    Measurable.ite (measurableSet_singleton b) measurable_const measurable_const
  have h_indep : IndepFun (ind ∘ A) Y μ := hAY.comp h_ind_meas measurable_id
  have h_eq_mul : (A ⁻¹' {b}).indicator Y = fun ω ↦ (ind ∘ A) ω * Y ω := by
    ext ω
    by_cases hω : A ω = b <;> simp [ind, Set.indicator, hω]
  have h_eq_one : ind ∘ A = (A ⁻¹' {b}).indicator 1 := by
    ext ω
    by_cases hω : A ω = b <;> simp [ind, Set.indicator, hω]
  have h_mul := h_indep.integral_fun_mul_eq_mul_integral
    (h_ind_meas.comp hA).aestronglyMeasurable hY.aestronglyMeasurable
  rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
    ← integral_indicator hS, h_eq_mul, h_mul, h_eq_one, integral_indicator_one hS,
    measureReal_def]
  have htoReal : (μ (A ⁻¹' {b})).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.mpr ⟨hb, measure_ne_top μ _⟩
  exact inv_mul_cancel_left₀ htoReal μ[Y]

/-- **Randomization Eliminates Confounding** (Wasserman, Theorem 16.3):
In a randomized experiment where treatment `A : Ω → Bool` is independent of each potential
outcome `Y₀, Y₁` and both treatment arms have positive probability, the difference in
conditional mean observed outcomes identifies the average treatment effect `ate μ Y₀ Y₁`. -/
theorem ate_eq_diff_cond_exp_of_indep {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A : Ω → Bool} (hA : Measurable A) {Y₀ Y₁ : Ω → ℝ}
    (hY₀ : Integrable Y₀ μ) (hY₁ : Integrable Y₁ μ)
    (h_pos_true : μ (A ⁻¹' {true}) ≠ 0) (h_pos_false : μ (A ⁻¹' {false}) ≠ 0)
    (h_indep₀ : IndepFun A Y₀ μ) (h_indep₁ : IndepFun A Y₁ μ) :
    (μ[|A ← true])[obsOutcome A Y₀ Y₁] - (μ[|A ← false])[obsOutcome A Y₀ Y₁] =
      ate μ Y₀ Y₁ := by
  have h_ae_true : obsOutcome A Y₀ Y₁ =ᵐ[μ[|A ← true]] Y₁ := by
    filter_upwards [ae_cond_mem (hA (measurableSet_singleton true))] with ω hω
    have hAt : A ω = true := Set.mem_singleton_iff.mp hω
    simp [obsOutcome, hAt]
  have h_ae_false : obsOutcome A Y₀ Y₁ =ᵐ[μ[|A ← false]] Y₀ := by
    filter_upwards [ae_cond_mem (hA (measurableSet_singleton false))] with ω hω
    have hAf : A ω = false := Set.mem_singleton_iff.mp hω
    simp [obsOutcome, hAf]
  rw [integral_congr_ae h_ae_true, integral_congr_ae h_ae_false,
    cond_exp_eq_exp_of_indep hA hY₁ h_pos_true h_indep₁,
    cond_exp_eq_exp_of_indep hA hY₀ h_pos_false h_indep₀, ate]

/-- **AIPW Double Robustness Bridge**:
Under strong ignorability (`hprop`, matching `TauCeti.IsMissingAtRandom` on the pushed-forward
law of `(A, X, Y)`) and outcome regression `m₀` (`hreg`), `TauCeti.aipwScore m π` evaluated on
observed data `TauCeti.observe (A ω, X ω, Y ω)` is unbiased for `𝔼[Y]` whenever either:
1. the propensity model is correctly specified (`π = π₀`) and uniformly bounded away from `0`,
   for any measurable integrable regression model `m(X)`; or
2. the regression model is correctly specified (`m = m₀`), for any measurable propensity `π`
   uniformly bounded away from `0`. -/
theorem aipw_double_robustness_bridge {Ω 𝓧 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓧]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {A : Ω → Bool} (hA : Measurable A)
    {X : Ω → 𝓧} (hX : Measurable X) {Y : Ω → ℝ} (hYm : Measurable Y) (hYi : Integrable Y μ)
    (π₀ m₀ : 𝓧 → ℝ) (hπ₀m : Measurable π₀) (hπ₀01 : ∀ x, π₀ x ∈ Icc (0 : ℝ) 1)
    (hprop : ∀ B : Set (𝓧 × ℝ), MeasurableSet B →
      μ.real {ω | A ω = true ∧ (X ω, Y ω) ∈ B} =
        ∫ ω in {ω | (X ω, Y ω) ∈ B}, π₀ (X ω) ∂μ)
    (hm₀m : Measurable m₀) (hm₀i : Integrable (m₀ ∘ X) μ)
    (hreg : ∀ S : Set 𝓧, MeasurableSet S →
      ∫ ω in {ω | X ω ∈ S}, Y ω ∂μ = ∫ ω in {ω | X ω ∈ S}, m₀ (X ω) ∂μ) :
    (∀ δ > 0, (∀ x, δ ≤ π₀ x) → ∀ m : 𝓧 → ℝ, Measurable m → Integrable (m ∘ X) μ →
      ∫ ω, TauCeti.aipwScore m π₀ (TauCeti.observe (A ω, X ω, Y ω)) ∂μ = μ[Y]) ∧
    ∀ π : 𝓧 → ℝ, Measurable π → ∀ δ' > 0, (∀ x, δ' ≤ π x) →
      ∫ ω, TauCeti.aipwScore m₀ π (TauCeti.observe (A ω, X ω, Y ω)) ∂μ = μ[Y] := by
  let φ : Ω → Bool × 𝓧 × ℝ := fun ω ↦ (A ω, X ω, Y ω)
  have hφ : Measurable φ := hA.prodMk (hX.prodMk hYm)
  let Q : Measure (Bool × 𝓧 × ℝ) := μ.map φ
  have : IsFiniteMeasure Q := Measure.isFiniteMeasure_map μ φ
  have hmar : TauCeti.IsMissingAtRandom Q π₀ := by
    refine .of_measureReal_eq hπ₀m hπ₀01 fun B hB ↦ ?_
    have hS₁ : MeasurableSet {w : Bool × 𝓧 × ℝ | w.1 = true ∧ w.2 ∈ B} :=
      (measurable_fst (measurableSet_singleton true)).inter (measurable_snd hB)
    have hS₂ : MeasurableSet {w : Bool × 𝓧 × ℝ | w.2 ∈ B} := measurable_snd hB
    have h_map := setIntegral_map (μ := μ) (g := φ) (f := fun w : Bool × 𝓧 × ℝ ↦ π₀ w.2.1)
      hS₂ ((hπ₀m.comp (measurable_fst.comp measurable_snd)).aestronglyMeasurable) hφ.aemeasurable
    dsimp only [Q]
    rw [map_measureReal_apply hφ hS₁, h_map]
    exact hprop B hB
  have hYQ : Integrable (fun w : Bool × 𝓧 × ℝ ↦ w.2.2) Q :=
    (integrable_map_measure (measurable_snd.comp measurable_snd).aestronglyMeasurable
      hφ.aemeasurable).mpr hYi
  have hm₀Q : Integrable (fun w : Bool × 𝓧 × ℝ ↦ m₀ w.2.1) Q :=
    (integrable_map_measure ((hm₀m.comp measurable_fst).comp measurable_snd).aestronglyMeasurable
      hφ.aemeasurable).mpr hm₀i
  have hregQ : ∀ S : Set 𝓧, MeasurableSet S →
      ∫ w in {w : Bool × 𝓧 × ℝ | w.2.1 ∈ S}, w.2.2 ∂Q =
        ∫ w in {w : Bool × 𝓧 × ℝ | w.2.1 ∈ S}, m₀ w.2.1 ∂Q := by
    intro S hS
    have hSX : MeasurableSet {w : Bool × 𝓧 × ℝ | w.2.1 ∈ S} :=
      (measurable_fst.comp measurable_snd) hS
    have h_map1 := setIntegral_map (μ := μ) (g := φ) (f := fun w : Bool × 𝓧 × ℝ ↦ w.2.2)
      hSX (measurable_snd.comp measurable_snd).aestronglyMeasurable hφ.aemeasurable
    have h_map2 := setIntegral_map (μ := μ) (g := φ) (f := fun w : Bool × 𝓧 × ℝ ↦ m₀ w.2.1)
      hSX (hm₀m.comp (measurable_fst.comp measurable_snd)).aestronglyMeasurable hφ.aemeasurable
    dsimp only [Q]
    rw [h_map1, h_map2]
    exact hreg S hS
  have h_main := TauCeti.integral_aipwScore_eq Q π₀ m₀ hmar hYQ hm₀m hregQ hm₀Q
  have h_intY : ∫ w : Bool × 𝓧 × ℝ, w.2.2 ∂Q = μ[Y] :=
    integral_map hφ.aemeasurable (measurable_snd.comp measurable_snd).aestronglyMeasurable
  have h_score_map : ∀ (m π : 𝓧 → ℝ), Measurable m → Measurable π →
      ∫ w, TauCeti.aipwScore m π (TauCeti.observe w) ∂Q =
        ∫ ω, TauCeti.aipwScore m π (TauCeti.observe (A ω, X ω, Y ω)) ∂μ := by
    intro m π hmm hπm
    have h_meas : Measurable fun w : Bool × 𝓧 × ℝ ↦ TauCeti.aipwScore m π (TauCeti.observe w) := by
      have heq : (fun w : Bool × 𝓧 × ℝ ↦ TauCeti.aipwScore m π (TauCeti.observe w)) =
          fun w ↦ m w.2.1 + if w.1 then (w.2.2 - m w.2.1) / π w.2.1 else 0 := by
        ext w
        exact TauCeti.aipwScore_observe m π w
      rw [heq]
      refine (hmm.comp (measurable_fst.comp measurable_snd)).add ?_
      exact Measurable.ite (measurable_fst (measurableSet_singleton true))
        (((measurable_snd.comp measurable_snd).sub
          (hmm.comp (measurable_fst.comp measurable_snd))).div
          (hπm.comp (measurable_fst.comp measurable_snd)))
        measurable_const
    exact integral_map hφ.aemeasurable h_meas.aestronglyMeasurable
  refine ⟨fun δ hδ hπ₀ m hmm hmX ↦ ?_, fun π hπm δ' hδ' hπ ↦ ?_⟩
  · have hmQ : Integrable (fun w : Bool × 𝓧 × ℝ ↦ m w.2.1) Q :=
      (integrable_map_measure ((hmm.comp measurable_fst).comp measurable_snd).aestronglyMeasurable
        hφ.aemeasurable).mpr hmX
    rw [← h_score_map m π₀ hmm hπ₀m, ← h_intY]
    exact h_main.1 δ hδ hπ₀ m hmm hmQ
  · rw [← h_score_map m₀ π hm₀m hπm, ← h_intY]
    exact h_main.2 π hπm δ' hδ' hπ

/-- **Causal AIPW Mean Identification via Observed Outcomes**:
Under causal consistency `obsOutcome A Y₀ Y₁`,
`TauCeti.aipwScore m π (A ω, X ω, obsOutcome A Y₀ Y₁ ω)` equals
`TauCeti.aipwScore m π (TauCeti.observe (A ω, X ω, Y₁ ω))` pointwise, so it inherits the
double robustness property of `aipw_double_robustness_bridge` for identifying `𝔼[Y₁]`. -/
theorem aipw_causal_mean_eq {Ω 𝓧 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓧]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {A : Ω → Bool} (hA : Measurable A)
    {X : Ω → 𝓧} (hX : Measurable X) (Y₀ : Ω → ℝ) {Y₁ : Ω → ℝ}
    (hY₁m : Measurable Y₁) (hY₁i : Integrable Y₁ μ)
    (π₀ m₀ : 𝓧 → ℝ) (hπ₀m : Measurable π₀) (hπ₀01 : ∀ x, π₀ x ∈ Icc (0 : ℝ) 1)
    (hprop : ∀ B : Set (𝓧 × ℝ), MeasurableSet B →
      μ.real {ω | A ω = true ∧ (X ω, Y₁ ω) ∈ B} =
        ∫ ω in {ω | (X ω, Y₁ ω) ∈ B}, π₀ (X ω) ∂μ)
    (hm₀m : Measurable m₀) (hm₀i : Integrable (m₀ ∘ X) μ)
    (hreg : ∀ S : Set 𝓧, MeasurableSet S →
      ∫ ω in {ω | X ω ∈ S}, Y₁ ω ∂μ = ∫ ω in {ω | X ω ∈ S}, m₀ (X ω) ∂μ) :
    (∀ δ > 0, (∀ x, δ ≤ π₀ x) → ∀ m : 𝓧 → ℝ, Measurable m → Integrable (m ∘ X) μ →
      ∫ ω, TauCeti.aipwScore m π₀ (A ω, X ω, obsOutcome A Y₀ Y₁ ω) ∂μ = μ[Y₁]) ∧
    ∀ π : 𝓧 → ℝ, Measurable π → ∀ δ' > 0, (∀ x, δ' ≤ π x) →
      ∫ ω, TauCeti.aipwScore m₀ π (A ω, X ω, obsOutcome A Y₀ Y₁ ω) ∂μ = μ[Y₁] := by
  have hbridge := aipw_double_robustness_bridge μ hA hX hY₁m hY₁i π₀ m₀ hπ₀m hπ₀01 hprop hm₀m
    hm₀i hreg
  have hcongr : ∀ (m π : 𝓧 → ℝ) (ω : Ω),
      TauCeti.aipwScore m π (A ω, X ω, obsOutcome A Y₀ Y₁ ω) =
        TauCeti.aipwScore m π (TauCeti.observe (A ω, X ω, Y₁ ω)) := by
    intro m π ω
    rw [TauCeti.aipwScore_observe, TauCeti.aipwScore_def]
    cases hω : A ω <;> simp [obsOutcome, hω]
  refine ⟨fun δ hδ hπ₀ m hmm hmX ↦ ?_, fun π hπm δ' hδ' hπ ↦ ?_⟩
  · simp_rw [hcongr m π₀]
    exact hbridge.1 δ hδ hπ₀ m hmm hmX
  · simp_rw [hcongr m₀ π]
    exact hbridge.2 π hπm δ' hδ' hπ

section CausationAndAdjustment

open scoped ENNReal

/-- The observational **conditional mean difference (association)**
`𝔼[Y | A = true] - 𝔼[Y | A = false]` for `Y = obsOutcome A Y₀ Y₁` under `μ`. -/
noncomputable def condMeanDiff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : Ω → Bool) (Y₀ Y₁ : Ω → ℝ) : ℝ :=
  (μ[|A ← true])[obsOutcome A Y₀ Y₁] - (μ[|A ← false])[obsOutcome A Y₀ Y₁]

/-- Restates `ate_eq_diff_cond_exp_of_indep` using `condMeanDiff`. -/
theorem ate_eq_condMeanDiff_of_indep {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A : Ω → Bool} (hA : Measurable A) {Y₀ Y₁ : Ω → ℝ}
    (hY₀ : Integrable Y₀ μ) (hY₁ : Integrable Y₁ μ)
    (h_pos_true : μ (A ⁻¹' {true}) ≠ 0) (h_pos_false : μ (A ⁻¹' {false}) ≠ 0)
    (h_indep₀ : IndepFun A Y₀ μ) (h_indep₁ : IndepFun A Y₁ μ) :
    condMeanDiff μ A Y₀ Y₁ = ate μ Y₀ Y₁ :=
  ate_eq_diff_cond_exp_of_indep hA hY₀ hY₁ h_pos_true h_pos_false h_indep₀ h_indep₁

private noncomputable def uniformFin4 : Measure (Fin 4) :=
  (4 : ℝ≥0∞)⁻¹ • Measure.count

private lemma isProbabilityMeasure_uniformFin4 : IsProbabilityMeasure uniformFin4 := by
  refine ⟨?_⟩
  rw [uniformFin4, smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card,
    Fintype.card_fin]
  simp [ENNReal.inv_mul_cancel]

private lemma uniformFin4_apply_set (s : Set (Fin 4)) :
    uniformFin4 s = ∑ i : Fin 4, s.indicator (fun _ ↦ (4 : ℝ≥0∞)⁻¹) i := by
  classical
  have hs : s = ↑(Finset.univ.filter (· ∈ s)) := by
    ext i
    simp
  conv_lhs => rw [uniformFin4, smul_apply, smul_eq_mul, hs, Measure.count_apply_finset]
  rw [Finset.card_filter]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ s <;> simp [hi]

private lemma integral_uniformFin4 (f : Fin 4 → ℝ) :
    ∫ i, f i ∂uniformFin4 = (1 / 4 : ℝ) * (f 0 + f 1 + f 2 + f 3) := by
  rw [uniformFin4, integral_smul_measure, smul_eq_mul, integral_fintype Integrable.of_finite,
    Fin.sum_univ_four]
  simp only [measureReal_def, Measure.count_singleton, ENNReal.toReal_one,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  ring

private lemma cond_uniformFin4_integral (S : Set (Fin 4)) (f : Fin 4 → ℝ) :
    (uniformFin4[|S])[f] =
      ((uniformFin4.real S)⁻¹ * (1 / 4 : ℝ)) *
        (S.indicator f 0 + S.indicator f 1 + S.indicator f 2 + S.indicator f 3) := by
  have hS : MeasurableSet S := MeasurableSet.of_discrete
  rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
    ← measureReal_def, ← integral_indicator hS, integral_uniformFin4]
  ring

/-- **Association Is Not Causation** (Wasserman, Theorem 16.1):
There exists a finite probability space `(Ω, μ)` with positive treatment and control
probabilities where treatment strictly increases every unit's outcome (`Y₀ ω < Y₁ ω`,
so `ate = 1 > 0`), yet confounding reverses the observational association (`condMeanDiff = -9`),
so `ate μ Y₀ Y₁ ≠ condMeanDiff μ A Y₀ Y₁`. -/
theorem association_not_causation :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (A : Ω → Bool) (_ : Measurable A) (Y₀ Y₁ : Ω → ℝ)
      (_ : Integrable Y₀ μ) (_ : Integrable Y₁ μ),
      μ (A ⁻¹' {true}) ≠ 0 ∧ μ (A ⁻¹' {false}) ≠ 0 ∧
      (∀ ω, Y₀ ω < Y₁ ω) ∧ ate μ Y₀ Y₁ ≠ condMeanDiff μ A Y₀ Y₁ := by
  have _ : IsProbabilityMeasure uniformFin4 := isProbabilityMeasure_uniformFin4
  let A : Fin 4 → Bool := fun i ↦ decide (2 ≤ i.val)
  let Y₀ : Fin 4 → ℝ := fun i ↦ if i.val < 2 then 10 else 0
  let Y₁ : Fin 4 → ℝ := fun i ↦ Y₀ i + 1
  have h0T : (0 : Fin 4) ∉ A ⁻¹' {true} := by simp [A]
  have h1T : (1 : Fin 4) ∉ A ⁻¹' {true} := by simp [A]
  have h2T : (2 : Fin 4) ∈ A ⁻¹' {true} := by simp [A]
  have h3T : (3 : Fin 4) ∈ A ⁻¹' {true} := by simp [A]
  have h0F : (0 : Fin 4) ∈ A ⁻¹' {false} := by simp [A]
  have h1F : (1 : Fin 4) ∈ A ⁻¹' {false} := by simp [A]
  have h2F : (2 : Fin 4) ∉ A ⁻¹' {false} := by simp [A]
  have h3F : (3 : Fin 4) ∉ A ⁻¹' {false} := by simp [A]
  have hposT : uniformFin4 (A ⁻¹' {true}) ≠ 0 := by
    rw [uniformFin4_apply_set, Fin.sum_univ_four, Set.indicator_of_notMem h0T,
      Set.indicator_of_notMem h1T, Set.indicator_of_mem h2T, Set.indicator_of_mem h3T]
    simp
  have hposF : uniformFin4 (A ⁻¹' {false}) ≠ 0 := by
    rw [uniformFin4_apply_set, Fin.sum_univ_four, Set.indicator_of_mem h0F,
      Set.indicator_of_mem h1F, Set.indicator_of_notMem h2F, Set.indicator_of_notMem h3F]
    simp
  have hrealT : uniformFin4.real (A ⁻¹' {true}) = 1 / 2 := by
    rw [measureReal_def, uniformFin4_apply_set, Fin.sum_univ_four, Set.indicator_of_notMem h0T,
      Set.indicator_of_notMem h1T, Set.indicator_of_mem h2T, Set.indicator_of_mem h3T,
      zero_add, zero_add, ENNReal.toReal_add (by simp) (by simp), ENNReal.toReal_inv,
      ENNReal.toReal_ofNat]
    norm_num
  have hrealF : uniformFin4.real (A ⁻¹' {false}) = 1 / 2 := by
    rw [measureReal_def, uniformFin4_apply_set, Fin.sum_univ_four, Set.indicator_of_mem h0F,
      Set.indicator_of_mem h1F, Set.indicator_of_notMem h2F, Set.indicator_of_notMem h3F,
      add_zero, add_zero, ENNReal.toReal_add (by simp) (by simp), ENNReal.toReal_inv,
      ENNReal.toReal_ofNat]
    norm_num
  have hate : ate uniformFin4 Y₀ Y₁ = 1 := by
    rw [ate, integral_uniformFin4, integral_uniformFin4]
    simp only [Y₁, Y₀]
    norm_num
  have hcond : condMeanDiff uniformFin4 A Y₀ Y₁ = -9 := by
    rw [condMeanDiff, cond_uniformFin4_integral, cond_uniformFin4_integral, hrealT, hrealF,
      Set.indicator_of_notMem h0T, Set.indicator_of_notMem h1T, Set.indicator_of_mem h2T,
      Set.indicator_of_mem h3T, Set.indicator_of_mem h0F, Set.indicator_of_mem h1F,
      Set.indicator_of_notMem h2F, Set.indicator_of_notMem h3F]
    simp only [obsOutcome, A, Y₁, Y₀]
    norm_num
  refine ⟨Fin 4, inferInstance, uniformFin4, isProbabilityMeasure_uniformFin4, A,
    Measurable.of_discrete, Y₀, Y₁, Integrable.of_finite, Integrable.of_finite,
    hposT, hposF, fun i ↦ by simp [Y₁], ?_⟩
  rw [hate, hcond]
  norm_num

/-- The **Conditional Average Treatment Effect (CATE)** given `X = x` (Wasserman, §16.2 /
Theorem 16.4): `θ(x) = 𝔼[Y₁ - Y₀ | X = x]`. -/
noncomputable def cate {Ω 𝓧 : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Y₀ Y₁ : Ω → ℝ) (X : Ω → 𝓧) (x : 𝓧) : ℝ :=
  (μ[|X ⁻¹' {x}])[fun ω ↦ Y₁ ω - Y₀ ω]

/-- The observational **conditional mean difference given `X = x`**:
`𝔼[Y | A = true, X = x] - 𝔼[Y | A = false, X = x]` for `Y = obsOutcome A Y₀ Y₁`. -/
noncomputable def condMeanDiffGiven {Ω 𝓧 : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : Ω → Bool) (Y₀ Y₁ : Ω → ℝ) (X : Ω → 𝓧) (x : 𝓧) : ℝ :=
  (μ[|A ⁻¹' {true} ∩ X ⁻¹' {x}])[obsOutcome A Y₀ Y₁] -
    (μ[|A ⁻¹' {false} ∩ X ⁻¹' {x}])[obsOutcome A Y₀ Y₁]

private lemma cond_inter_exp_eq_cond_exp_of_indep {Ω 𝓧 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝓧] [MeasurableSingletonClass 𝓧]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : Ω → Bool} (hA : Measurable A) {Y : Ω → ℝ} (hY : Integrable Y μ)
    {X : Ω → 𝓧} (hX : Measurable X) {b : Bool} {x : 𝓧}
    (hb : μ (A ⁻¹' {b}) ≠ 0)
    (h_indep : IndepFun A (fun ω ↦ (Y ω, X ω)) μ) :
    (μ[|A ⁻¹' {b} ∩ X ⁻¹' {x}])[Y] = (μ[|X ⁻¹' {x}])[Y] := by
  have hSb : MeasurableSet (A ⁻¹' {b}) := hA (measurableSet_singleton b)
  have hSx : MeasurableSet (X ⁻¹' {x}) := hX (measurableSet_singleton x)
  have hAX : IndepFun A X μ := h_indep.comp measurable_id measurable_snd
  have hinter : μ (A ⁻¹' {b} ∩ X ⁻¹' {x}) = μ (A ⁻¹' {b}) * μ (X ⁻¹' {x}) :=
    hAX.measure_inter_preimage_eq_mul {b} {x} (measurableSet_singleton b)
      (measurableSet_singleton x)
  let indA : Bool → ℝ := fun b' ↦ if b' = b then 1 else 0
  let indX : ℝ × 𝓧 → ℝ := ({p : ℝ × 𝓧 | p.2 = x}).indicator Prod.fst
  have hindA_meas : Measurable indA :=
    Measurable.ite (measurableSet_singleton b) measurable_const measurable_const
  have hindX_meas : Measurable indX :=
    measurable_fst.indicator (measurable_snd (measurableSet_singleton x))
  have h_indep_prod : IndepFun (indA ∘ A) (indX ∘ fun ω ↦ (Y ω, X ω)) μ :=
    h_indep.comp hindA_meas hindX_meas
  have h_eq_mul : (A ⁻¹' {b} ∩ X ⁻¹' {x}).indicator Y =
      fun ω ↦ (indA ∘ A) ω * (indX ∘ fun ω ↦ (Y ω, X ω)) ω := by
    ext ω
    by_cases hωb : A ω = b <;> by_cases hωx : X ω = x <;>
      simp [indA, indX, Set.indicator, hωb, hωx]
  have h_eq_one : indA ∘ A = (A ⁻¹' {b}).indicator 1 := by
    ext ω
    by_cases hωb : A ω = b <;> simp [indA, Set.indicator, hωb]
  have h_eq_Y : indX ∘ (fun ω ↦ (Y ω, X ω)) = (X ⁻¹' {x}).indicator Y := by
    ext ω
    by_cases hωx : X ω = x <;> simp [indX, Set.indicator, hωx]
  have h_indX_aesm : AEStronglyMeasurable (indX ∘ fun ω ↦ (Y ω, X ω)) μ := by
    rw [h_eq_Y]
    exact hY.aestronglyMeasurable.indicator hSx
  have h_mul := h_indep_prod.integral_fun_mul_eq_mul_integral
    (hindA_meas.comp hA).aestronglyMeasurable h_indX_aesm
  rw [ProbabilityTheory.cond, ProbabilityTheory.cond, integral_smul_measure,
    integral_smul_measure, smul_eq_mul, smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_inv,
    hinter, ENNReal.toReal_mul, ← integral_indicator (hSb.inter hSx), ← integral_indicator hSx,
    h_eq_mul, h_mul, h_eq_one, h_eq_Y, integral_indicator_one hSb, measureReal_def]
  have htoRealb : (μ (A ⁻¹' {b})).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.mpr ⟨hb, measure_ne_top μ _⟩
  rw [mul_inv, mul_assoc ((μ (A ⁻¹' {b})).toReal)⁻¹ ((μ (X ⁻¹' {x})).toReal)⁻¹,
    mul_left_comm ((μ (X ⁻¹' {x})).toReal)⁻¹ ((μ (A ⁻¹' {b})).toReal),
    ← mul_assoc ((μ (A ⁻¹' {b})).toReal)⁻¹, inv_mul_cancel₀ htoRealb, one_mul]

/-- **Randomization Identifies Conditional Causal Effects** (Wasserman, Theorem 16.4):
If treatment `A` is independent of `(Y₀, Y₁, X)` and `P(A = true) > 0`, `P(A = false) > 0`,
`P(X = x) > 0`, then the conditional observational difference equals `cate μ Y₀ Y₁ X x`. -/
theorem randomization_cond_causal_effect {Ω 𝓧 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝓧] [MeasurableSingletonClass 𝓧]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : Ω → Bool} (hA : Measurable A) {Y₀ Y₁ : Ω → ℝ}
    (hY₀ : Integrable Y₀ μ) (hY₁ : Integrable Y₁ μ)
    {X : Ω → 𝓧} (hX : Measurable X) (x : 𝓧)
    (h_pos_true : μ (A ⁻¹' {true}) ≠ 0) (h_pos_false : μ (A ⁻¹' {false}) ≠ 0)
    (h_pos_x : μ (X ⁻¹' {x}) ≠ 0)
    (h_indep : IndepFun A (fun ω ↦ (Y₀ ω, Y₁ ω, X ω)) μ) :
    condMeanDiffGiven μ A Y₀ Y₁ X x = cate μ Y₀ Y₁ X x := by
  have hSb_t : MeasurableSet (A ⁻¹' {true}) := hA (measurableSet_singleton true)
  have hSb_f : MeasurableSet (A ⁻¹' {false}) := hA (measurableSet_singleton false)
  have hSx : MeasurableSet (X ⁻¹' {x}) := hX (measurableSet_singleton x)
  have h_ae_true : obsOutcome A Y₀ Y₁ =ᵐ[μ[|A ⁻¹' {true} ∩ X ⁻¹' {x}]] Y₁ := by
    filter_upwards [ae_cond_mem (hSb_t.inter hSx)] with ω hω
    have hAt : A ω = true := Set.mem_singleton_iff.mp hω.1
    simp [obsOutcome, hAt]
  have h_ae_false : obsOutcome A Y₀ Y₁ =ᵐ[μ[|A ⁻¹' {false} ∩ X ⁻¹' {x}]] Y₀ := by
    filter_upwards [ae_cond_mem (hSb_f.inter hSx)] with ω hω
    have hAf : A ω = false := Set.mem_singleton_iff.mp hω.1
    simp [obsOutcome, hAf]
  have h_indep₁ : IndepFun A (fun ω ↦ (Y₁ ω, X ω)) μ :=
    h_indep.comp measurable_id (measurable_fst.comp measurable_snd |>.prodMk
      (measurable_snd.comp measurable_snd))
  have h_indep₀ : IndepFun A (fun ω ↦ (Y₀ ω, X ω)) μ :=
    h_indep.comp measurable_id (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  rw [condMeanDiffGiven, integral_congr_ae h_ae_true, integral_congr_ae h_ae_false,
    cond_inter_exp_eq_cond_exp_of_indep hA hY₁ hX h_pos_true h_indep₁,
    cond_inter_exp_eq_cond_exp_of_indep hA hY₀ hX h_pos_false h_indep₀, cate]
  have hI₀ : Integrable Y₀ (μ[|X ⁻¹' {x}]) :=
    (hY₀.integrableOn).smul_measure (ENNReal.inv_ne_top.mpr h_pos_x)
  have hI₁ : Integrable Y₁ (μ[|X ⁻¹' {x}]) :=
    (hY₁.integrableOn).smul_measure (ENNReal.inv_ne_top.mpr h_pos_x)
  exact (integral_sub hI₁ hI₀).symm

/-- **Confounded Counterexample for CATE Without Randomization** (Wasserman, Theorem 16.4):
When `A` is not independent of `(Y₀, Y₁, X)`, conditional observational association within
every covariate stratum `X = x` can strictly disagree with `cate μ Y₀ Y₁ X x`. -/
theorem cond_causal_effect_not_identifiable_without_randomization :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (A : Ω → Bool) (_ : Measurable A) (Y₀ Y₁ : Ω → ℝ)
      (_ : Integrable Y₀ μ) (_ : Integrable Y₁ μ)
      (X : Ω → Bool) (_ : Measurable X),
      (∀ x b, μ (A ⁻¹' {b} ∩ X ⁻¹' {x}) ≠ 0) ∧
      ∀ x, cate μ Y₀ Y₁ X x = 0 ∧ condMeanDiffGiven μ A Y₀ Y₁ X x = 10 ∧
        condMeanDiffGiven μ A Y₀ Y₁ X x ≠ cate μ Y₀ Y₁ X x := by
  have _ : IsProbabilityMeasure uniformFin4 := isProbabilityMeasure_uniformFin4
  let X : Fin 4 → Bool := fun i ↦ decide (2 ≤ i.val)
  let A : Fin 4 → Bool := fun i ↦ decide (i.val % 2 = 1)
  let Y₀ : Fin 4 → ℝ := fun i ↦ if i.val % 2 = 1 then 10 else 0
  let Y₁ : Fin 4 → ℝ := Y₀
  have h_mem (x b : Bool) (i : Fin 4) :
      i ∈ A ⁻¹' {b} ∩ X ⁻¹' {x} ↔ A i = b ∧ X i = x := by
    simp
  have hpos : ∀ x b, uniformFin4 (A ⁻¹' {b} ∩ X ⁻¹' {x}) ≠ 0 := by
    intro x b
    rw [uniformFin4_apply_set, Fin.sum_univ_four]
    cases x <;> cases b
    · have h0 : (0 : Fin 4) ∈ A ⁻¹' {false} ∩ X ⁻¹' {false} := by simp [A, X]
      have h1 : (1 : Fin 4) ∉ A ⁻¹' {false} ∩ X ⁻¹' {false} := by simp [A, X]
      have h2 : (2 : Fin 4) ∉ A ⁻¹' {false} ∩ X ⁻¹' {false} := by simp [A, X]
      have h3 : (3 : Fin 4) ∉ A ⁻¹' {false} ∩ X ⁻¹' {false} := by simp [A, X]
      rw [Set.indicator_of_mem h0, Set.indicator_of_notMem h1, Set.indicator_of_notMem h2,
        Set.indicator_of_notMem h3]; simp
    · have h0 : (0 : Fin 4) ∉ A ⁻¹' {true} ∩ X ⁻¹' {false} := by simp [A, X]
      have h1 : (1 : Fin 4) ∈ A ⁻¹' {true} ∩ X ⁻¹' {false} := by simp [A, X]
      have h2 : (2 : Fin 4) ∉ A ⁻¹' {true} ∩ X ⁻¹' {false} := by simp [A, X]
      have h3 : (3 : Fin 4) ∉ A ⁻¹' {true} ∩ X ⁻¹' {false} := by simp [A, X]
      rw [Set.indicator_of_notMem h0, Set.indicator_of_mem h1, Set.indicator_of_notMem h2,
        Set.indicator_of_notMem h3]; simp
    · have h0 : (0 : Fin 4) ∉ A ⁻¹' {false} ∩ X ⁻¹' {true} := by simp [A, X]
      have h1 : (1 : Fin 4) ∉ A ⁻¹' {false} ∩ X ⁻¹' {true} := by simp [A, X]
      have h2 : (2 : Fin 4) ∈ A ⁻¹' {false} ∩ X ⁻¹' {true} := by simp [A, X]
      have h3 : (3 : Fin 4) ∉ A ⁻¹' {false} ∩ X ⁻¹' {true} := by simp [A, X]
      rw [Set.indicator_of_notMem h0, Set.indicator_of_notMem h1, Set.indicator_of_mem h2,
        Set.indicator_of_notMem h3]; simp
    · have h0 : (0 : Fin 4) ∉ A ⁻¹' {true} ∩ X ⁻¹' {true} := by simp [A, X]
      have h1 : (1 : Fin 4) ∉ A ⁻¹' {true} ∩ X ⁻¹' {true} := by simp [A, X]
      have h2 : (2 : Fin 4) ∉ A ⁻¹' {true} ∩ X ⁻¹' {true} := by simp [A, X]
      have h3 : (3 : Fin 4) ∈ A ⁻¹' {true} ∩ X ⁻¹' {true} := by simp [A, X]
      rw [Set.indicator_of_notMem h0, Set.indicator_of_notMem h1, Set.indicator_of_notMem h2,
        Set.indicator_of_mem h3]; simp
  have hreal_inter : ∀ x b, uniformFin4.real (A ⁻¹' {b} ∩ X ⁻¹' {x}) = 1 / 4 := by
    intro x b
    rw [measureReal_def, uniformFin4_apply_set, Fin.sum_univ_four]
    cases x <;> cases b
    · have h0 : (0 : Fin 4) ∈ A ⁻¹' {false} ∩ X ⁻¹' {false} := by simp [A, X]
      have h1 : (1 : Fin 4) ∉ A ⁻¹' {false} ∩ X ⁻¹' {false} := by simp [A, X]
      have h2 : (2 : Fin 4) ∉ A ⁻¹' {false} ∩ X ⁻¹' {false} := by simp [A, X]
      have h3 : (3 : Fin 4) ∉ A ⁻¹' {false} ∩ X ⁻¹' {false} := by simp [A, X]
      rw [Set.indicator_of_mem h0, Set.indicator_of_notMem h1, Set.indicator_of_notMem h2,
        Set.indicator_of_notMem h3]; simp [ENNReal.toReal_inv]
    · have h0 : (0 : Fin 4) ∉ A ⁻¹' {true} ∩ X ⁻¹' {false} := by simp [A, X]
      have h1 : (1 : Fin 4) ∈ A ⁻¹' {true} ∩ X ⁻¹' {false} := by simp [A, X]
      have h2 : (2 : Fin 4) ∉ A ⁻¹' {true} ∩ X ⁻¹' {false} := by simp [A, X]
      have h3 : (3 : Fin 4) ∉ A ⁻¹' {true} ∩ X ⁻¹' {false} := by simp [A, X]
      rw [Set.indicator_of_notMem h0, Set.indicator_of_mem h1, Set.indicator_of_notMem h2,
        Set.indicator_of_notMem h3]; simp [ENNReal.toReal_inv]
    · have h0 : (0 : Fin 4) ∉ A ⁻¹' {false} ∩ X ⁻¹' {true} := by simp [A, X]
      have h1 : (1 : Fin 4) ∉ A ⁻¹' {false} ∩ X ⁻¹' {true} := by simp [A, X]
      have h2 : (2 : Fin 4) ∈ A ⁻¹' {false} ∩ X ⁻¹' {true} := by simp [A, X]
      have h3 : (3 : Fin 4) ∉ A ⁻¹' {false} ∩ X ⁻¹' {true} := by simp [A, X]
      rw [Set.indicator_of_notMem h0, Set.indicator_of_notMem h1, Set.indicator_of_mem h2,
        Set.indicator_of_notMem h3]; simp [ENNReal.toReal_inv]
    · have h0 : (0 : Fin 4) ∉ A ⁻¹' {true} ∩ X ⁻¹' {true} := by simp [A, X]
      have h1 : (1 : Fin 4) ∉ A ⁻¹' {true} ∩ X ⁻¹' {true} := by simp [A, X]
      have h2 : (2 : Fin 4) ∉ A ⁻¹' {true} ∩ X ⁻¹' {true} := by simp [A, X]
      have h3 : (3 : Fin 4) ∈ A ⁻¹' {true} ∩ X ⁻¹' {true} := by simp [A, X]
      rw [Set.indicator_of_notMem h0, Set.indicator_of_notMem h1, Set.indicator_of_notMem h2,
        Set.indicator_of_mem h3]; simp [ENNReal.toReal_inv]
  refine ⟨Fin 4, inferInstance, uniformFin4, isProbabilityMeasure_uniformFin4, A,
    Measurable.of_discrete, Y₀, Y₁, Integrable.of_finite, Integrable.of_finite, X,
    Measurable.of_discrete, hpos, fun x ↦ ?_⟩
  have hcate : cate uniformFin4 Y₀ Y₁ X x = 0 := by
    simp [cate, Y₁]
  have hdiff : condMeanDiffGiven uniformFin4 A Y₀ Y₁ X x = 10 := by
    rw [condMeanDiffGiven, cond_uniformFin4_integral, cond_uniformFin4_integral,
      hreal_inter x true, hreal_inter x false]
    cases x
    · have h0T : (0 : Fin 4) ∉ A ⁻¹' {true} ∩ X ⁻¹' {false} := by simp [A, X]
      have h1T : (1 : Fin 4) ∈ A ⁻¹' {true} ∩ X ⁻¹' {false} := by simp [A, X]
      have h2T : (2 : Fin 4) ∉ A ⁻¹' {true} ∩ X ⁻¹' {false} := by simp [A, X]
      have h3T : (3 : Fin 4) ∉ A ⁻¹' {true} ∩ X ⁻¹' {false} := by simp [A, X]
      have h0F : (0 : Fin 4) ∈ A ⁻¹' {false} ∩ X ⁻¹' {false} := by simp [A, X]
      have h1F : (1 : Fin 4) ∉ A ⁻¹' {false} ∩ X ⁻¹' {false} := by simp [A, X]
      have h2F : (2 : Fin 4) ∉ A ⁻¹' {false} ∩ X ⁻¹' {false} := by simp [A, X]
      have h3F : (3 : Fin 4) ∉ A ⁻¹' {false} ∩ X ⁻¹' {false} := by simp [A, X]
      rw [Set.indicator_of_notMem h0T, Set.indicator_of_mem h1T, Set.indicator_of_notMem h2T,
        Set.indicator_of_notMem h3T, Set.indicator_of_mem h0F, Set.indicator_of_notMem h1F,
        Set.indicator_of_notMem h2F, Set.indicator_of_notMem h3F]
      simp only [obsOutcome, A, Y₀, Y₁]
      norm_num
    · have h0T : (0 : Fin 4) ∉ A ⁻¹' {true} ∩ X ⁻¹' {true} := by simp [A, X]
      have h1T : (1 : Fin 4) ∉ A ⁻¹' {true} ∩ X ⁻¹' {true} := by simp [A, X]
      have h2T : (2 : Fin 4) ∉ A ⁻¹' {true} ∩ X ⁻¹' {true} := by simp [A, X]
      have h3T : (3 : Fin 4) ∈ A ⁻¹' {true} ∩ X ⁻¹' {true} := by simp [A, X]
      have h0F : (0 : Fin 4) ∉ A ⁻¹' {false} ∩ X ⁻¹' {true} := by simp [A, X]
      have h1F : (1 : Fin 4) ∉ A ⁻¹' {false} ∩ X ⁻¹' {true} := by simp [A, X]
      have h2F : (2 : Fin 4) ∈ A ⁻¹' {false} ∩ X ⁻¹' {true} := by simp [A, X]
      have h3F : (3 : Fin 4) ∉ A ⁻¹' {false} ∩ X ⁻¹' {true} := by simp [A, X]
      rw [Set.indicator_of_notMem h0T, Set.indicator_of_notMem h1T, Set.indicator_of_notMem h2T,
        Set.indicator_of_mem h3T, Set.indicator_of_notMem h0F, Set.indicator_of_notMem h1F,
        Set.indicator_of_mem h2F, Set.indicator_of_notMem h3F]
      simp only [obsOutcome, A, Y₀, Y₁]
      norm_num
  exact ⟨hcate, hdiff, by rw [hcate, hdiff]; norm_num⟩

private lemma condExp_indicator_eq_cond_real_on_fiber {Ω 𝓩 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝓩] [MeasurableSingletonClass 𝓩]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Ω → 𝓩} (hZ : Measurable Z)
    (z : 𝓩) (hz : μ (Z ⁻¹' {z}) ≠ 0) {E : Set Ω} (hE : MeasurableSet E)
    {ω : Ω} (hω : ω ∈ Z ⁻¹' {z}) :
    (μ⟦E | MeasurableSpace.comap Z inferInstance⟧) ω = (μ[|Z ⁻¹' {z}]).real E := by
  have hSz : MeasurableSet (Z ⁻¹' {z}) := hZ (measurableSet_singleton z)
  let mZ : MeasurableSpace Ω := MeasurableSpace.comap Z inferInstance
  have hmZ : mZ ≤ _ := hZ.comap_le
  have hSz_mZ : MeasurableSet[mZ] (Z ⁻¹' {z}) := ⟨{z}, measurableSet_singleton z, rfl⟩
  let g : Ω → ℝ := μ⟦E | mZ⟧
  have hconst : ∀ ω₁ ∈ Z ⁻¹' {z}, ∀ ω₂ ∈ Z ⁻¹' {z}, g ω₁ = g ω₂ := by
    intro ω₁ hω₁ ω₂ hω₂
    have hpre : MeasurableSet[mZ] (g ⁻¹' {g ω₁}) :=
      stronglyMeasurable_condExp.measurable (measurableSet_singleton (g ω₁))
    obtain ⟨U, _, hU⟩ := hpre
    have h1 : ω₁ ∈ g ⁻¹' {g ω₁} := rfl
    rw [← hU] at h1
    have hzU : z ∈ U := by
      have : Z ω₁ = z := hω₁
      rwa [Set.mem_preimage, this] at h1
    have h2 : ω₂ ∈ Z ⁻¹' U := by
      have : Z ω₂ = z := hω₂
      rwa [Set.mem_preimage, this]
    rw [hU] at h2
    exact h2.symm
  have hint_eq : ∫ ω' in Z ⁻¹' {z}, g ω' ∂μ = ∫ _ in Z ⁻¹' {z}, g ω ∂μ :=
    setIntegral_congr_fun hSz fun ω' hω' ↦ hconst ω' hω' ω hω
  have hset := setIntegral_condExp (μ := μ) hmZ ((integrable_const (1 : ℝ)).indicator hE) hSz_mZ
  have h_lhs : ∫ ω' in Z ⁻¹' {z}, g ω' ∂μ = μ.real (Z ⁻¹' {z} ∩ E) := by
    rw [hset, setIntegral_indicator hE, setIntegral_const, smul_eq_mul, mul_one,
      Set.inter_comm]
  have h_rhs : ∫ _ in Z ⁻¹' {z}, g ω ∂μ = μ.real (Z ⁻¹' {z}) * g ω := by
    rw [setIntegral_const, smul_eq_mul]
  have hz_real : μ.real (Z ⁻¹' {z}) ≠ 0 := by
    rw [measureReal_def]
    exact ENNReal.toReal_ne_zero.mpr ⟨hz, measure_ne_top μ _⟩
  have h_mul : μ.real (Z ⁻¹' {z}) * g ω = μ.real (Z ⁻¹' {z} ∩ E) := by
    rw [← h_rhs, ← hint_eq, h_lhs]
  have h_cond_real : (μ[|Z ⁻¹' {z}]).real E =
      (μ.real (Z ⁻¹' {z}))⁻¹ * μ.real (Z ⁻¹' {z} ∩ E) := by
    rw [measureReal_def, ProbabilityTheory.cond_apply hSz, ENNReal.toReal_mul,
      ENNReal.toReal_inv, measureReal_def, measureReal_def]
  change g ω = (μ[|Z ⁻¹' {z}]).real E
  rw [h_cond_real, ← h_mul, ← mul_assoc, inv_mul_cancel₀ hz_real, one_mul]

/-- **Conditioning Converts Conditional Independence to Independence**:
Under conditional independence `Y ⟂ᵢ[Z, hZ; μ] A`, for every value `z` with `P(Z = z) ≠ 0`,
`Y` and `A` are unconditionally independent under the conditional probability measure
`μ[|Z ⁻¹' {z}]`. -/
theorem indepFun_cond_of_condIndepFun {Ω α β 𝓩 : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace 𝓩]
    [MeasurableSingletonClass 𝓩] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → α} {A : Ω → β} {Z : Ω → 𝓩}
    (hY : Measurable Y) (hA : Measurable A) (hZ : Measurable Z)
    (hCI : Y ⟂ᵢ[Z, hZ; μ] A) {z : 𝓩} (hz : μ (Z ⁻¹' {z}) ≠ 0) :
    IndepFun Y A (μ[|Z ⁻¹' {z}]) := by
  have _ : IsProbabilityMeasure (μ[|Z ⁻¹' {z}]) := cond_isProbabilityMeasure hz
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro S T hS hT
  have hfac := (condIndepFun_iff_condExp_inter_preimage_eq_mul hY hA).mp hCI S T hS hT
  have h_not_ae : ¬ (∀ ω ∈ Z ⁻¹' {z},
      (μ⟦Y ⁻¹' S ∩ A ⁻¹' T | MeasurableSpace.comap Z inferInstance⟧) ω ≠
        (μ⟦Y ⁻¹' S | MeasurableSpace.comap Z inferInstance⟧) ω *
          (μ⟦A ⁻¹' T | MeasurableSpace.comap Z inferInstance⟧) ω) := by
    intro hbad
    have hsub : Z ⁻¹' {z} ⊆
        {ω | (μ⟦Y ⁻¹' S ∩ A ⁻¹' T | MeasurableSpace.comap Z inferInstance⟧) ω ≠
          (μ⟦Y ⁻¹' S | MeasurableSpace.comap Z inferInstance⟧) ω *
            (μ⟦A ⁻¹' T | MeasurableSpace.comap Z inferInstance⟧) ω} :=
      fun ω hω ↦ hbad ω hω
    have hzero : μ (Z ⁻¹' {z}) = 0 :=
      measure_mono_null hsub (ae_iff.mp hfac)
    exact hz hzero
  push Not at h_not_ae
  obtain ⟨ω, hω, h_eq⟩ := h_not_ae
  have h1 := condExp_indicator_eq_cond_real_on_fiber hZ z hz ((hY hS).inter (hA hT)) hω
  have h2 := condExp_indicator_eq_cond_real_on_fiber hZ z hz (hY hS) hω
  have h3 := condExp_indicator_eq_cond_real_on_fiber hZ z hz (hA hT) hω
  rw [h1, h2, h3] at h_eq
  rw [measureReal_def, measureReal_def, measureReal_def, ← ENNReal.toReal_mul] at h_eq
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top (μ[|Z ⁻¹' {z}]) _)
    (ENNReal.mul_ne_top (measure_ne_top (μ[|Z ⁻¹' {z}]) _)
      (measure_ne_top (μ[|Z ⁻¹' {z}]) _))).mp h_eq

/-- **Bridge from Causal Conditional Ignorability to `TauCeti.IsMissingAtRandom`**:
If potential outcome `Y₁` satisfies conditional ignorability `Y₁ ⟂ᵢ[Z, hZ; μ] A` for a
finite discrete confounder `Z : Ω → 𝓩`, then the pushed-forward full-data law
`μ.map (fun ω ↦ (A ω, Z ω, Y₁ ω))` satisfies `TauCeti.IsMissingAtRandom` with propensity
`π z = P(A = true | Z = z)`. -/
theorem condIndep_isMissingAtRandom_of_finite {Ω 𝓩 : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [Finite 𝓩] [MeasurableSpace 𝓩] [DiscreteMeasurableSpace 𝓩]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {A : Ω → Bool} (hA : Measurable A)
    {Y₁ : Ω → ℝ} (hY₁ : Measurable Y₁) {Z : Ω → 𝓩} (hZ : Measurable Z)
    (hCI : Y₁ ⟂ᵢ[Z, hZ; μ] A) :
    TauCeti.IsMissingAtRandom (μ.map fun ω ↦ (A ω, Z ω, Y₁ ω))
      (fun z ↦ (μ[|Z ⁻¹' {z}]).real (A ⁻¹' {true})) := by
  let _ : Fintype 𝓩 := Fintype.ofFinite 𝓩
  let π : 𝓩 → ℝ := fun z ↦ (μ[|Z ⁻¹' {z}]).real (A ⁻¹' {true})
  let φ : Ω → Bool × 𝓩 × ℝ := fun ω ↦ (A ω, Z ω, Y₁ ω)
  have hφ : Measurable φ := hA.prodMk (hZ.prodMk hY₁)
  refine TauCeti.IsMissingAtRandom.of_measureReal_eq Measurable.of_discrete
    (fun z ↦ ⟨measureReal_nonneg, ?_⟩) fun B hB ↦ ?_
  · rw [measureReal_def]
    refine ENNReal.toReal_le_of_le_ofReal zero_le_one ?_
    rw [ENNReal.ofReal_one]
    by_cases hz : μ (Z ⁻¹' {z}) = 0
    · rw [ProbabilityTheory.cond_eq_zero_of_meas_eq_zero hz]
      simp
    · have _ : IsProbabilityMeasure (μ[|Z ⁻¹' {z}]) := cond_isProbabilityMeasure hz
      exact MeasureTheory.prob_le_one
  · have hS₁ : MeasurableSet {w : Bool × 𝓩 × ℝ | w.1 = true ∧ w.2 ∈ B} :=
      (measurable_fst (measurableSet_singleton true)).inter (measurable_snd hB)
    have hS₂ : MeasurableSet {w : Bool × 𝓩 × ℝ | w.2 ∈ B} := measurable_snd hB
    have hf_aesm : AEStronglyMeasurable (fun w : Bool × 𝓩 × ℝ ↦ π w.2.1) (μ.map φ) :=
      (by fun_prop : Measurable fun w : Bool × 𝓩 × ℝ ↦ π w.2.1).aestronglyMeasurable
    have h_map_int := setIntegral_map (μ := μ) (g := φ)
      (f := fun w : Bool × 𝓩 × ℝ ↦ π w.2.1) hS₂ hf_aesm hφ.aemeasurable
    rw [map_measureReal_apply hφ hS₁, h_map_int]
    have hpre₁ : φ ⁻¹' {w : Bool × 𝓩 × ℝ | w.1 = true ∧ w.2 ∈ B} =
        {ω | A ω = true ∧ (Z ω, Y₁ ω) ∈ B} := rfl
    have hpre₂ : φ ⁻¹' {w : Bool × 𝓩 × ℝ | w.2 ∈ B} =
        {ω | (Z ω, Y₁ ω) ∈ B} := rfl
    rw [hpre₁, hpre₂]
    have h_sum_lhs : μ.real {ω | A ω = true ∧ (Z ω, Y₁ ω) ∈ B} =
        ∑ z : 𝓩,
          μ.real {ω | Z ω = z ∧ A ω = true ∧ Y₁ ω ∈ {y | (z, y) ∈ B}} := by
      have hunion : {ω | A ω = true ∧ (Z ω, Y₁ ω) ∈ B} =
          ⋃ z ∈ (Finset.univ : Finset 𝓩),
            {ω | Z ω = z ∧ A ω = true ∧ Y₁ ω ∈ {y | (z, y) ∈ B}} := by
        ext ω
        simp
      rw [hunion, measureReal_biUnion_finset]
      · intro z₁ _ z₂ _ hne
        dsimp only [Function.onFun]
        rw [Set.disjoint_left]
        intro ω h1 h2
        exact hne (h1.1.symm.trans h2.1)
      · intro z _
        have hBz : MeasurableSet {y : ℝ | (z, y) ∈ B} :=
          (measurable_const.prodMk measurable_id) hB
        exact (hZ (measurableSet_singleton z)).inter
          ((hA (measurableSet_singleton true)).inter (hY₁ hBz))
    have h_sum_rhs : ∫ ω in {ω | (Z ω, Y₁ ω) ∈ B}, π (Z ω) ∂μ =
        ∑ z : 𝓩, π z * μ.real {ω | Z ω = z ∧ Y₁ ω ∈ {y | (z, y) ∈ B}} := by
      have h_part : μ = ∑ z : 𝓩, μ (Z ⁻¹' {z}) • μ[|Z ⁻¹' {z}] :=
        (ProbabilityTheory.sum_meas_smul_cond_fiber hZ μ).symm
      have h_setB : MeasurableSet {ω | (Z ω, Y₁ ω) ∈ B} := (hZ.prodMk hY₁) hB
      have hint_ind : Integrable
          ({ω | (Z ω, Y₁ ω) ∈ B}.indicator (fun ω ↦ π (Z ω))) μ := by
        refine (Integrable.of_bound
          (by fun_prop : Measurable fun ω ↦ π (Z ω)).aestronglyMeasurable
          (∑ z : 𝓩, |π z|) (ae_of_all _ fun ω ↦ ?_)).indicator h_setB
        rw [Real.norm_eq_abs]
        exact Finset.single_le_sum (fun z _ ↦ abs_nonneg (π z)) (Finset.mem_univ (Z ω))
      rw [← integral_indicator h_setB]
      conv_lhs => rw [h_part]
      rw [integral_finsetSum_measure fun z _ ↦ ?_]
      · refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [integral_smul_measure, smul_eq_mul]
        by_cases hz : μ (Z ⁻¹' {z}) = 0
        · have hsub : {ω | Z ω = z ∧ Y₁ ω ∈ {y | (z, y) ∈ B}} ⊆ Z ⁻¹' {z} :=
            fun ω hω ↦ hω.1
          have hz_sub : μ.real {ω | Z ω = z ∧ Y₁ ω ∈ {y | (z, y) ∈ B}} = 0 := by
            rw [measureReal_def, measure_mono_null hsub hz, ENNReal.toReal_zero]
          rw [hz, hz_sub, ENNReal.toReal_zero, zero_mul, mul_zero]
        · have hSz : MeasurableSet (Z ⁻¹' {z}) := hZ (measurableSet_singleton z)
          have hBz : MeasurableSet {y : ℝ | (z, y) ∈ B} :=
            (measurable_const.prodMk measurable_id) hB
          have h_congr :
              {ω | (Z ω, Y₁ ω) ∈ B}.indicator (fun ω ↦ π (Z ω)) =ᵐ[μ[|Z ⁻¹' {z}]]
                (Y₁ ⁻¹' {y | (z, y) ∈ B}).indicator (fun _ ↦ π z) := by
            filter_upwards [ae_cond_mem hSz] with ω hω
            have hZω : Z ω = z := Set.mem_singleton_iff.mp hω
            by_cases hy : (z, Y₁ ω) ∈ B <;> simp [Set.indicator, hZω, hy]
          have hz_toReal : (μ (Z ⁻¹' {z})).toReal ≠ 0 :=
            ENNReal.toReal_ne_zero.mpr ⟨hz, measure_ne_top μ _⟩
          have hset_eq : Z ⁻¹' {z} ∩ Y₁ ⁻¹' {y | (z, y) ∈ B} =
              {ω | Z ω = z ∧ Y₁ ω ∈ {y | (z, y) ∈ B}} := rfl
          rw [integral_congr_ae h_congr, integral_indicator_const (π z) (hY₁ hBz),
            smul_eq_mul, measureReal_def, measureReal_def, ProbabilityTheory.cond_apply hSz,
            ENNReal.toReal_mul, ENNReal.toReal_inv, hset_eq]
          field_simp [hz_toReal]
      · refine Integrable.smul_measure ?_ (measure_ne_top _ _)
        by_cases hz : μ (Z ⁻¹' {z}) = 0
        · simp [ProbabilityTheory.cond_eq_zero_of_meas_eq_zero hz]
        · exact hint_ind.integrableOn.smul_measure (ENNReal.inv_ne_top.mpr hz)
    rw [h_sum_lhs, h_sum_rhs]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    by_cases hz : μ (Z ⁻¹' {z}) = 0
    · have hsub1 :
          {ω | Z ω = z ∧ A ω = true ∧ Y₁ ω ∈ {y | (z, y) ∈ B}} ⊆ Z ⁻¹' {z} :=
        fun ω hω ↦ hω.1
      have hsub2 : {ω | Z ω = z ∧ Y₁ ω ∈ {y | (z, y) ∈ B}} ⊆ Z ⁻¹' {z} :=
        fun ω hω ↦ hω.1
      have h1 : μ.real {ω | Z ω = z ∧ A ω = true ∧ Y₁ ω ∈ {y | (z, y) ∈ B}} = 0 := by
        rw [measureReal_def, measure_mono_null hsub1 hz, ENNReal.toReal_zero]
      have h2 : μ.real {ω | Z ω = z ∧ Y₁ ω ∈ {y | (z, y) ∈ B}} = 0 := by
        rw [measureReal_def, measure_mono_null hsub2 hz, ENNReal.toReal_zero]
      rw [h1, h2, mul_zero]
    · have hSz : MeasurableSet (Z ⁻¹' {z}) := hZ (measurableSet_singleton z)
      have hind := indepFun_cond_of_condIndepFun hY₁ hA hZ hCI hz
      have hBz : MeasurableSet {y : ℝ | (z, y) ∈ B} :=
        (measurable_const.prodMk measurable_id) hB
      have hfac := hind.measure_inter_preimage_eq_mul {y | (z, y) ∈ B} {true} hBz
        (measurableSet_singleton true)
      have h_mul_real :
          (μ[|Z ⁻¹' {z}]).real (Y₁ ⁻¹' {y | (z, y) ∈ B} ∩ A ⁻¹' {true}) =
            π z * (μ[|Z ⁻¹' {z}]).real (Y₁ ⁻¹' {y | (z, y) ∈ B}) := by
        rw [measureReal_def, hfac, ENNReal.toReal_mul, mul_comm, ← measureReal_def,
          ← measureReal_def]
      have h_scale := congrArg (fun r : ℝ ↦ μ.real (Z ⁻¹' {z}) * r) h_mul_real
      have hz_toReal : (μ (Z ⁻¹' {z})).toReal ≠ 0 :=
        ENNReal.toReal_ne_zero.mpr ⟨hz, measure_ne_top μ _⟩
      have h_lhs_eq : μ.real (Z ⁻¹' {z}) *
          (μ[|Z ⁻¹' {z}]).real (Y₁ ⁻¹' {y | (z, y) ∈ B} ∩ A ⁻¹' {true}) =
          μ.real {ω | Z ω = z ∧ A ω = true ∧ Y₁ ω ∈ {y | (z, y) ∈ B}} := by
        rw [measureReal_def, measureReal_def, ProbabilityTheory.cond_apply hSz, ENNReal.toReal_mul,
          ENNReal.toReal_inv, ← mul_assoc, mul_inv_cancel₀ hz_toReal, one_mul, measureReal_def]
        congr 2
        ext ω
        simp [and_comm]
      have h_rhs_eq : μ.real (Z ⁻¹' {z}) *
          (π z * (μ[|Z ⁻¹' {z}]).real (Y₁ ⁻¹' {y | (z, y) ∈ B})) =
          π z * μ.real {ω | Z ω = z ∧ Y₁ ω ∈ {y | (z, y) ∈ B}} := by
        rw [mul_left_comm, measureReal_def, measureReal_def, ProbabilityTheory.cond_apply hSz,
          ENNReal.toReal_mul, ENNReal.toReal_inv, ← mul_assoc (μ (Z ⁻¹' {z})).toReal,
          mul_inv_cancel₀ hz_toReal, one_mul, measureReal_def]
        rfl
      rw [← h_lhs_eq, ← h_rhs_eq, h_scale]

private lemma cond_fiber_exp_eq_of_condIndep {Ω 𝓩 : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MeasurableSpace 𝓩] [MeasurableSingletonClass 𝓩]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {A : Ω → Bool} (hA : Measurable A)
    {Y : Ω → ℝ} (hYm : Measurable Y) (hYi : Integrable Y μ)
    {Z : Ω → 𝓩} (hZ : Measurable Z) (hCI : Y ⟂ᵢ[Z, hZ; μ] A)
    {z : 𝓩} {b : Bool} (hbz : μ (A ⁻¹' {b} ∩ Z ⁻¹' {z}) ≠ 0) :
    (μ[|A ⁻¹' {b} ∩ Z ⁻¹' {z}])[Y] = (μ[|Z ⁻¹' {z}])[Y] := by
  have hz : μ (Z ⁻¹' {z}) ≠ 0 :=
    fun h0 ↦ hbz (measure_mono_null Set.inter_subset_right h0)
  have _ : IsProbabilityMeasure (μ[|Z ⁻¹' {z}]) := cond_isProbabilityMeasure hz
  have hSb : MeasurableSet (A ⁻¹' {b}) := hA (measurableSet_singleton b)
  have hSz : MeasurableSet (Z ⁻¹' {z}) := hZ (measurableSet_singleton z)
  have h_indep := indepFun_cond_of_condIndepFun hYm hA hZ hCI hz
  have h_pos_b : (μ[|Z ⁻¹' {z}]) (A ⁻¹' {b}) ≠ 0 := by
    rw [ProbabilityTheory.cond_apply hSz, Set.inter_comm]
    simp [hbz, measure_ne_top μ _]
  have hY_cond : Integrable Y (μ[|Z ⁻¹' {z}]) :=
    (hYi.integrableOn).smul_measure (ENNReal.inv_ne_top.mpr hz)
  have hcond := cond_exp_eq_exp_of_indep hA hY_cond h_pos_b h_indep.symm
  rwa [ProbabilityTheory.cond_cond_eq_cond_inter hSz hSb, Set.inter_comm] at hcond

/-- **Backdoor Adjustment Formula (Marginal ATE)** (Wasserman, Theorem 16.6):
Under conditional ignorability `(Y₀, Y₁) ⫫ A | Z` for a finite discrete confounder
`Z : Ω → 𝓩` and positivity `∀ z a, P(A = a, Z = z) ≠ 0`, the average treatment effect is
identified by the backdoor adjustment sum:
`ate μ Y₀ Y₁ = ∑ z, (𝔼[Y | A = true, Z = z] - 𝔼[Y | A = false, Z = z]) * P(Z = z)`. -/
theorem backdoor_adjustment_formula {Ω 𝓩 : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [Fintype 𝓩] [MeasurableSpace 𝓩] [DiscreteMeasurableSpace 𝓩]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {A : Ω → Bool} (hA : Measurable A)
    {Y₀ Y₁ : Ω → ℝ} (hY₀m : Measurable Y₀) (hY₁m : Measurable Y₁)
    (hY₀ : Integrable Y₀ μ) (hY₁ : Integrable Y₁ μ)
    {Z : Ω → 𝓩} (hZ : Measurable Z)
    (hCI : (fun ω ↦ (Y₀ ω, Y₁ ω)) ⟂ᵢ[Z, hZ; μ] A)
    (hpos : ∀ z : 𝓩, ∀ b : Bool, μ (A ⁻¹' {b} ∩ Z ⁻¹' {z}) ≠ 0) :
    ate μ Y₀ Y₁ =
      ∑ z : 𝓩, ((μ[|A ⁻¹' {true} ∩ Z ⁻¹' {z}])[obsOutcome A Y₀ Y₁] -
        (μ[|A ⁻¹' {false} ∩ Z ⁻¹' {z}])[obsOutcome A Y₀ Y₁]) *
        μ.real (Z ⁻¹' {z}) := by
  have hCI₀ : Y₀ ⟂ᵢ[Z, hZ; μ] A := hCI.comp measurable_fst measurable_id
  have hCI₁ : Y₁ ⟂ᵢ[Z, hZ; μ] A := hCI.comp measurable_snd measurable_id
  have hSb_t : MeasurableSet (A ⁻¹' {true}) := hA (measurableSet_singleton true)
  have hSb_f : MeasurableSet (A ⁻¹' {false}) := hA (measurableSet_singleton false)
  have hterm (z : 𝓩) :
      ((μ[|A ⁻¹' {true} ∩ Z ⁻¹' {z}])[obsOutcome A Y₀ Y₁] -
        (μ[|A ⁻¹' {false} ∩ Z ⁻¹' {z}])[obsOutcome A Y₀ Y₁]) * μ.real (Z ⁻¹' {z}) =
      ((μ[|Z ⁻¹' {z}])[Y₁] - (μ[|Z ⁻¹' {z}])[Y₀]) * μ.real (Z ⁻¹' {z}) := by
    have hSz : MeasurableSet (Z ⁻¹' {z}) := hZ (measurableSet_singleton z)
    have h_ae_t : obsOutcome A Y₀ Y₁ =ᵐ[μ[|A ⁻¹' {true} ∩ Z ⁻¹' {z}]] Y₁ := by
      filter_upwards [ae_cond_mem (hSb_t.inter hSz)] with ω hω
      simp [obsOutcome, Set.mem_singleton_iff.mp hω.1]
    have h_ae_f : obsOutcome A Y₀ Y₁ =ᵐ[μ[|A ⁻¹' {false} ∩ Z ⁻¹' {z}]] Y₀ := by
      filter_upwards [ae_cond_mem (hSb_f.inter hSz)] with ω hω
      simp [obsOutcome, Set.mem_singleton_iff.mp hω.1]
    rw [integral_congr_ae h_ae_t, integral_congr_ae h_ae_f,
      cond_fiber_exp_eq_of_condIndep hA hY₁m hY₁ hZ hCI₁ (hpos z true),
      cond_fiber_exp_eq_of_condIndep hA hY₀m hY₀ hZ hCI₀ (hpos z false)]
  simp_rw [hterm]
  have h_part : μ = ∑ z : 𝓩, μ (Z ⁻¹' {z}) • μ[|Z ⁻¹' {z}] :=
    (ProbabilityTheory.sum_meas_smul_cond_fiber hZ μ).symm
  have h_int_sum (Y : Ω → ℝ) (hYi : Integrable Y μ) :
      μ[Y] = ∑ z : 𝓩, (μ[|Z ⁻¹' {z}])[Y] * μ.real (Z ⁻¹' {z}) := by
    have hint_z : ∀ z ∈ (Finset.univ : Finset 𝓩),
        Integrable Y (μ (Z ⁻¹' {z}) • μ[|Z ⁻¹' {z}]) := by
      intro z _
      by_cases hz : μ (Z ⁻¹' {z}) = 0
      · simp [hz]
      · exact ((hYi.integrableOn).smul_measure (ENNReal.inv_ne_top.mpr hz)).smul_measure
          (measure_ne_top _ _)
    conv_lhs => rw [h_part]
    rw [integral_finsetSum_measure hint_z]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [integral_smul_measure, smul_eq_mul, measureReal_def, mul_comm]
  rw [ate, h_int_sum Y₁ hY₁, h_int_sum Y₀ hY₀, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  ring

/-- **Backdoor Adjustment Formula (Conditional CATE Form)** (Wasserman, Theorem 16.6):
Under conditional ignorability `(Y₀, Y₁) ⫫ A | (X, Z)` for finite discrete `(X, Z)` and
positivity `∀ z a, P(A = a, X = x, Z = z) ≠ 0` (with `P(X = x) ≠ 0`),
`cate μ Y₀ Y₁ X x` equals
`∑ z, (𝔼[Y | A = true, X = x, Z = z] - 𝔼[Y | A = false, X = x, Z = z]) * P(Z = z | X = x)`.
-/
theorem backdoor_adjustment_cate {Ω 𝓧 𝓩 : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace 𝓧] [MeasurableSingletonClass 𝓧]
    [Fintype 𝓩] [MeasurableSpace 𝓩] [DiscreteMeasurableSpace 𝓩]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {A : Ω → Bool} (hA : Measurable A)
    {Y₀ Y₁ : Ω → ℝ} (hY₀m : Measurable Y₀) (hY₁m : Measurable Y₁)
    (hY₀ : Integrable Y₀ μ) (hY₁ : Integrable Y₁ μ)
    {X : Ω → 𝓧} (hX : Measurable X) {Z : Ω → 𝓩} (hZ : Measurable Z) (x : 𝓧)
    (h_pos_x : μ (X ⁻¹' {x}) ≠ 0)
    (hCI : (fun ω ↦ (Y₀ ω, Y₁ ω)) ⟂ᵢ[(fun ω ↦ (X ω, Z ω)), hX.prodMk hZ; μ] A)
    (hpos : ∀ z : 𝓩, ∀ b : Bool,
      μ (A ⁻¹' {b} ∩ (X ⁻¹' {x} ∩ Z ⁻¹' {z})) ≠ 0) :
    cate μ Y₀ Y₁ X x =
      ∑ z : 𝓩,
        ((μ[|A ⁻¹' {true} ∩ (X ⁻¹' {x} ∩ Z ⁻¹' {z})])[obsOutcome A Y₀ Y₁] -
          (μ[|A ⁻¹' {false} ∩ (X ⁻¹' {x} ∩ Z ⁻¹' {z})])[obsOutcome A Y₀ Y₁]) *
        (μ[|X ⁻¹' {x}]).real (Z ⁻¹' {z}) := by
  let W : Ω → 𝓧 × 𝓩 := fun ω ↦ (X ω, Z ω)
  have hW : Measurable W := hX.prodMk hZ
  have hCI₀ : Y₀ ⟂ᵢ[W, hW; μ] A := hCI.comp measurable_fst measurable_id
  have hCI₁ : Y₁ ⟂ᵢ[W, hW; μ] A := hCI.comp measurable_snd measurable_id
  have hSb_t : MeasurableSet (A ⁻¹' {true}) := hA (measurableSet_singleton true)
  have hSb_f : MeasurableSet (A ⁻¹' {false}) := hA (measurableSet_singleton false)
  have hSx : MeasurableSet (X ⁻¹' {x}) := hX (measurableSet_singleton x)
  have hpreW (z : 𝓩) : W ⁻¹' {(x, z)} = X ⁻¹' {x} ∩ Z ⁻¹' {z} := by
    ext ω
    simp [W, Prod.ext_iff]
  have hterm (z : 𝓩) :
      ((μ[|A ⁻¹' {true} ∩ (X ⁻¹' {x} ∩ Z ⁻¹' {z})])[obsOutcome A Y₀ Y₁] -
        (μ[|A ⁻¹' {false} ∩ (X ⁻¹' {x} ∩ Z ⁻¹' {z})])[obsOutcome A Y₀ Y₁]) *
        (μ[|X ⁻¹' {x}]).real (Z ⁻¹' {z}) =
      ((μ[|X ⁻¹' {x} ∩ Z ⁻¹' {z}])[Y₁] - (μ[|X ⁻¹' {x} ∩ Z ⁻¹' {z}])[Y₀]) *
        (μ[|X ⁻¹' {x}]).real (Z ⁻¹' {z}) := by
    have hSz : MeasurableSet (Z ⁻¹' {z}) := hZ (measurableSet_singleton z)
    have h_ae_t :
        obsOutcome A Y₀ Y₁ =ᵐ[μ[|A ⁻¹' {true} ∩ (X ⁻¹' {x} ∩ Z ⁻¹' {z})]]
          Y₁ := by
      filter_upwards [ae_cond_mem (hSb_t.inter (hSx.inter hSz))] with ω hω
      simp [obsOutcome, Set.mem_singleton_iff.mp hω.1]
    have h_ae_f :
        obsOutcome A Y₀ Y₁ =ᵐ[μ[|A ⁻¹' {false} ∩ (X ⁻¹' {x} ∩ Z ⁻¹' {z})]]
          Y₀ := by
      filter_upwards [ae_cond_mem (hSb_f.inter (hSx.inter hSz))] with ω hω
      simp [obsOutcome, Set.mem_singleton_iff.mp hω.1]
    have ht1 : (μ[|A ⁻¹' {true} ∩ W ⁻¹' {(x, z)}])[Y₁] =
        (μ[|W ⁻¹' {(x, z)}])[Y₁] :=
      cond_fiber_exp_eq_of_condIndep hA hY₁m hY₁ hW hCI₁
        (by simpa [hpreW z] using hpos z true)
    have ht0 : (μ[|A ⁻¹' {false} ∩ W ⁻¹' {(x, z)}])[Y₀] =
        (μ[|W ⁻¹' {(x, z)}])[Y₀] :=
      cond_fiber_exp_eq_of_condIndep hA hY₀m hY₀ hW hCI₀
        (by simpa [hpreW z] using hpos z false)
    rw [integral_congr_ae h_ae_t, integral_congr_ae h_ae_f, ← hpreW z, ht1, ht0]
  simp_rw [hterm]
  let ν := μ[|X ⁻¹' {x}]
  have _ : IsProbabilityMeasure ν := cond_isProbabilityMeasure h_pos_x
  have h_part : ν = ∑ z : 𝓩, ν (Z ⁻¹' {z}) • ν[|Z ⁻¹' {z}] :=
    (ProbabilityTheory.sum_meas_smul_cond_fiber hZ ν).symm
  have hY₀_ν : Integrable Y₀ ν :=
    (hY₀.integrableOn).smul_measure (ENNReal.inv_ne_top.mpr h_pos_x)
  have hY₁_ν : Integrable Y₁ ν :=
    (hY₁.integrableOn).smul_measure (ENNReal.inv_ne_top.mpr h_pos_x)
  have h_int_sum (Y : Ω → ℝ) (hYi : Integrable Y ν) :
      ν[Y] = ∑ z : 𝓩, (ν[|Z ⁻¹' {z}])[Y] * ν.real (Z ⁻¹' {z}) := by
    have hint_z : ∀ z ∈ (Finset.univ : Finset 𝓩),
        Integrable Y (ν (Z ⁻¹' {z}) • ν[|Z ⁻¹' {z}]) := by
      intro z _
      by_cases hz : ν (Z ⁻¹' {z}) = 0
      · simp [hz]
      · exact ((hYi.integrableOn).smul_measure (ENNReal.inv_ne_top.mpr hz)).smul_measure
          (measure_ne_top _ _)
    conv_lhs => rw [h_part]
    rw [integral_finsetSum_measure hint_z]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [integral_smul_measure, smul_eq_mul, measureReal_def, mul_comm]
  have h_cond_eq (z : 𝓩) : ν[|Z ⁻¹' {z}] = μ[|X ⁻¹' {x} ∩ Z ⁻¹' {z}] :=
    ProbabilityTheory.cond_cond_eq_cond_inter hSx (hZ (measurableSet_singleton z)) μ
  rw [cate, integral_sub hY₁_ν hY₀_ν]
  change ν[Y₁] - ν[Y₀] = _
  rw [h_int_sum Y₁ hY₁_ν, h_int_sum Y₀ hY₀_ν, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [h_cond_eq z]
  ring

end CausationAndAdjustment

section EstimatorConsistencyAndGeneralTreatments

open Filter
open scoped Topology ENNReal

/-- **Sample Difference-in-Means Estimator** for a binary treatment (Wasserman, Theorem 16.3):
`θ̂ₙ = Ȳ₁ - Ȳ₀`, the difference between the empirical sample means in the treated and
control groups. -/
noncomputable def diffInMeansEst {Ω : Type*} (A : ℕ → Ω → Bool) (Y : ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) : ℝ :=
  (∑ i ∈ Finset.range n, if A i ω then Y i ω else 0) /
      (∑ i ∈ Finset.range n, if A i ω then (1 : ℝ) else 0) -
    (∑ i ∈ Finset.range n, if A i ω then 0 else Y i ω) /
      (∑ i ∈ Finset.range n, if A i ω then (0 : ℝ) else 1)

private lemma cond_indep_expectation_indicator {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A : Ω → Bool} (hA : Measurable A) {Y : Ω → ℝ}
    (hY : Integrable Y μ) (hAY : IndepFun A Y μ) (b : Bool) :
    μ[fun ω ↦ if A ω = b then Y ω else 0] = μ.real (A ⁻¹' {b}) * μ[Y] := by
  let ind : Bool → ℝ := fun b' ↦ if b' = b then 1 else 0
  have hind_m : Measurable ind :=
    Measurable.ite (measurableSet_singleton b) measurable_const measurable_const
  have h_eq : (fun ω ↦ if A ω = b then Y ω else 0) = fun ω ↦ (ind ∘ A) ω * Y ω := by
    ext ω
    by_cases hω : A ω = b <;> simp [ind, hω]
  have h_eq_ind : (ind ∘ A) = (A ⁻¹' {b}).indicator (1 : Ω → ℝ) := by
    ext ω
    by_cases hω : A ω = b <;> simp [ind, Set.indicator, hω]
  have hmul := (hAY.comp hind_m measurable_id).integral_fun_mul_eq_mul_integral
    (hind_m.comp hA).aestronglyMeasurable hY.aestronglyMeasurable
  simp only [Function.id_comp] at hmul
  rw [h_eq, hmul, h_eq_ind, integral_indicator_one (hA (measurableSet_singleton b))]

/-- **Strong Consistency of Difference-in-Means Under Randomization** (Wasserman, Theorem 16.3):
for i.i.d. observations `(Aᵢ, Y₀ᵢ, Y₁ᵢ)` where `A₀` is independent of `Y₀₀` and `Y₁₀` and
both arm probabilities are nonzero, `θ̂ₙ = Ȳ₁ - Ȳ₀ → ate μ (Y₀ 0) (Y₁ 0)` almost surely. -/
theorem diffInMeansEst_tendsto_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A : ℕ → Ω → Bool} {Y₀ Y₁ : ℕ → Ω → ℝ}
    (hA0 : Measurable (A 0)) (_hY₀m : Measurable (Y₀ 0)) (_hY₁m : Measurable (Y₁ 0))
    (hY₀ : Integrable (Y₀ 0) μ) (hY₁ : Integrable (Y₁ 0) μ)
    (h_pos_true : μ (A 0 ⁻¹' {true}) ≠ 0) (h_pos_false : μ (A 0 ⁻¹' {false}) ≠ 0)
    (h_indep₀ : IndepFun (A 0) (Y₀ 0) μ) (h_indep₁ : IndepFun (A 0) (Y₁ 0) μ)
    (hiid_indep : iIndepFun (fun i ω ↦ (A i ω, Y₀ i ω, Y₁ i ω)) μ)
    (hiid_ident : ∀ i,
      IdentDistrib (fun ω ↦ (A i ω, Y₀ i ω, Y₁ i ω)) (fun ω ↦ (A 0 ω, Y₀ 0 ω, Y₁ 0 ω)) μ μ) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun n ↦ diffInMeansEst A (fun i ↦ obsOutcome (A i) (Y₀ i) (Y₁ i)) n ω)
        atTop (𝓝 (ate μ (Y₀ 0) (Y₁ 0))) := by
  let g1N : Bool × ℝ × ℝ → ℝ := fun p ↦ if p.1 then p.2.2 else 0
  let g1D : Bool × ℝ × ℝ → ℝ := fun p ↦ if p.1 then 1 else 0
  let g0N : Bool × ℝ × ℝ → ℝ := fun p ↦ if p.1 then 0 else p.2.1
  let g0D : Bool × ℝ × ℝ → ℝ := fun p ↦ if p.1 then 0 else 1
  have hg1N_m : Measurable g1N := Measurable.ite
    (measurable_fst (measurableSet_singleton true)) (measurable_snd.comp measurable_snd)
    measurable_const
  have hg1D_m : Measurable g1D := Measurable.ite
    (measurable_fst (measurableSet_singleton true)) measurable_const measurable_const
  have hg0N_m : Measurable g0N := Measurable.ite
    (measurable_fst (measurableSet_singleton true)) measurable_const
    (measurable_fst.comp measurable_snd)
  have hg0D_m : Measurable g0D := Measurable.ite
    (measurable_fst (measurableSet_singleton true)) measurable_const measurable_const
  let X1N : ℕ → Ω → ℝ := fun i ω ↦ g1N (A i ω, Y₀ i ω, Y₁ i ω)
  let X1D : ℕ → Ω → ℝ := fun i ω ↦ g1D (A i ω, Y₀ i ω, Y₁ i ω)
  let X0N : ℕ → Ω → ℝ := fun i ω ↦ g0N (A i ω, Y₀ i ω, Y₁ i ω)
  let X0D : ℕ → Ω → ℝ := fun i ω ↦ g0D (A i ω, Y₀ i ω, Y₁ i ω)
  have slln_comp {g : Bool × ℝ × ℝ → ℝ} (hg : Measurable g)
      (hint : Integrable (fun ω ↦ g (A 0 ω, Y₀ 0 ω, Y₁ 0 ω)) μ) :
      ∀ᵐ ω ∂μ, Tendsto (fun n ↦ (∑ i ∈ Finset.range n, g (A i ω, Y₀ i ω, Y₁ i ω)) / (n : ℝ))
        atTop (𝓝 μ[fun ω ↦ g (A 0 ω, Y₀ 0 ω, Y₁ 0 ω)]) :=
    Ch05.strong_law_of_large_numbers hint
      (fun _ _ hij ↦ (hiid_indep.comp (fun _ ↦ g) (fun _ ↦ hg)).indepFun hij)
      fun i ↦ (hiid_ident i).comp hg
  have h1N_int : Integrable (X1N 0) μ := by
    have heq : X1N 0 = (A 0 ⁻¹' {true}).indicator (Y₁ 0) := by
      ext ω
      by_cases hω : A 0 ω = true <;> simp [X1N, g1N, Set.indicator, hω]
    rw [heq]
    exact hY₁.indicator (hA0 (measurableSet_singleton true))
  have h1D_int : Integrable (X1D 0) μ := by
    have heq : X1D 0 = (A 0 ⁻¹' {true}).indicator (1 : Ω → ℝ) := by
      ext ω
      by_cases hω : A 0 ω = true <;> simp [X1D, g1D, Set.indicator, hω]
    rw [heq]
    exact (integrable_const (1 : ℝ)).indicator (hA0 (measurableSet_singleton true))
  have h0N_int : Integrable (X0N 0) μ := by
    have heq : X0N 0 = (A 0 ⁻¹' {false}).indicator (Y₀ 0) := by
      ext ω
      by_cases hω : A 0 ω = true <;> simp [X0N, g0N, Set.indicator, hω]
    rw [heq]
    exact hY₀.indicator (hA0 (measurableSet_singleton false))
  have h0D_int : Integrable (X0D 0) μ := by
    have heq : X0D 0 = (A 0 ⁻¹' {false}).indicator (1 : Ω → ℝ) := by
      ext ω
      by_cases hω : A 0 ω = true <;> simp [X0D, g0D, Set.indicator, hω]
    rw [heq]
    exact (integrable_const (1 : ℝ)).indicator (hA0 (measurableSet_singleton false))
  have hp1_pos : 0 < μ.real (A 0 ⁻¹' {true}) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos h_pos_true (measure_ne_top μ _)
  have hp0_pos : 0 < μ.real (A 0 ⁻¹' {false}) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos h_pos_false (measure_ne_top μ _)
  have hE1N : μ[X1N 0] = μ.real (A 0 ⁻¹' {true}) * μ[Y₁ 0] := by
    simpa [X1N, g1N] using cond_indep_expectation_indicator hA0 hY₁ h_indep₁ true
  have hE1D : μ[X1D 0] = μ.real (A 0 ⁻¹' {true}) := by
    have heq : X1D 0 = (A 0 ⁻¹' {true}).indicator (1 : Ω → ℝ) := by
      ext ω
      by_cases hω : A 0 ω = true <;> simp [X1D, g1D, Set.indicator, hω]
    rw [heq, integral_indicator_one (hA0 (measurableSet_singleton true))]
  have hE0N : μ[X0N 0] = μ.real (A 0 ⁻¹' {false}) * μ[Y₀ 0] := by
    have heq : (fun ω ↦ if A 0 ω = false then Y₀ 0 ω else 0) = X0N 0 := by
      ext ω
      cases h : A 0 ω <;> simp [X0N, g0N, h]
    rw [← heq]
    exact cond_indep_expectation_indicator hA0 hY₀ h_indep₀ false
  have hE0D : μ[X0D 0] = μ.real (A 0 ⁻¹' {false}) := by
    have heq : X0D 0 = (A 0 ⁻¹' {false}).indicator (1 : Ω → ℝ) := by
      ext ω
      by_cases hω : A 0 ω = true <;> simp [X0D, g0D, Set.indicator, hω]
    rw [heq, integral_indicator_one (hA0 (measurableSet_singleton false))]
  filter_upwards [slln_comp hg1N_m h1N_int, slln_comp hg1D_m h1D_int,
    slln_comp hg0N_m h0N_int, slln_comp hg0D_m h0D_int] with ω h1N h1D h0N h0D
  rw [hE1N] at h1N
  rw [hE1D] at h1D
  rw [hE0N] at h0N
  rw [hE0D] at h0D
  have hratio1 := h1N.div h1D hp1_pos.ne'
  have hratio0 := h0N.div h0D hp0_pos.ne'
  have hsub := hratio1.sub hratio0
  have hlim_eq :
      μ.real (A 0 ⁻¹' {true}) * μ[Y₁ 0] / μ.real (A 0 ⁻¹' {true}) -
        μ.real (A 0 ⁻¹' {false}) * μ[Y₀ 0] / μ.real (A 0 ⁻¹' {false}) =
        ate μ (Y₀ 0) (Y₁ 0) := by
    rw [mul_div_cancel_left₀ _ hp1_pos.ne', mul_div_cancel_left₀ _ hp0_pos.ne', ate]
  rw [hlim_eq] at hsub
  refine hsub.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnum1 : ∑ i ∈ Finset.range n, (if A i ω then obsOutcome (A i) (Y₀ i) (Y₁ i) ω else 0) =
      ∑ i ∈ Finset.range n, X1N i ω := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    cases h : A i ω <;> simp [obsOutcome, X1N, g1N, h]
  have hnum0 : ∑ i ∈ Finset.range n, (if A i ω then 0 else obsOutcome (A i) (Y₀ i) (Y₁ i) ω) =
      ∑ i ∈ Finset.range n, X0N i ω := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    cases h : A i ω <;> simp [obsOutcome, X0N, g0N, h]
  simp only [diffInMeansEst, hnum1, hnum0, X1N, X0N, g1D, g0D, Pi.div_apply]
  rw [div_div_div_cancel_right₀ hn0, div_div_div_cancel_right₀ hn0]

/-- **Weak Consistency of Difference-in-Means Estimator** (Wasserman, Theorem 16.3):
under the hypotheses of `diffInMeansEst_tendsto_ae`, `θ̂ₙ → ate μ (Y₀ 0) (Y₁ 0)` in probability.
-/
theorem diffInMeansEst_weakly_consistent {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A : ℕ → Ω → Bool} {Y₀ Y₁ : ℕ → Ω → ℝ}
    (hA : ∀ i, Measurable (A i)) (hY₀m : ∀ i, Measurable (Y₀ i)) (hY₁m : ∀ i, Measurable (Y₁ i))
    (hY₀ : Integrable (Y₀ 0) μ) (hY₁ : Integrable (Y₁ 0) μ)
    (h_pos_true : μ (A 0 ⁻¹' {true}) ≠ 0) (h_pos_false : μ (A 0 ⁻¹' {false}) ≠ 0)
    (h_indep₀ : IndepFun (A 0) (Y₀ 0) μ) (h_indep₁ : IndepFun (A 0) (Y₁ 0) μ)
    (hiid_indep : iIndepFun (fun i ω ↦ (A i ω, Y₀ i ω, Y₁ i ω)) μ)
    (hiid_ident : ∀ i,
      IdentDistrib (fun ω ↦ (A i ω, Y₀ i ω, Y₁ i ω)) (fun ω ↦ (A 0 ω, Y₀ 0 ω, Y₁ 0 ω)) μ μ) :
    TendstoInMeasure μ
      (diffInMeansEst A (fun i ↦ obsOutcome (A i) (Y₀ i) (Y₁ i))) atTop
      (fun _ ↦ ate μ (Y₀ 0) (Y₁ 0)) := by
  have hae := diffInMeansEst_tendsto_ae (hA 0) (hY₀m 0) (hY₁m 0) hY₀ hY₁
    h_pos_true h_pos_false h_indep₀ h_indep₁ hiid_indep hiid_ident
  refine tendstoInMeasure_of_tendsto_ae (fun n ↦ ?_) hae
  have hobs_m : ∀ i, Measurable fun ω ↦ obsOutcome (A i) (Y₀ i) (Y₁ i) ω := fun i ↦
    Measurable.ite (hA i (measurableSet_singleton true)) (hY₁m i) (hY₀m i)
  have hnum1 : Measurable fun ω ↦
      ∑ i ∈ Finset.range n, if A i ω then obsOutcome (A i) (Y₀ i) (Y₁ i) ω else 0 :=
    Finset.measurable_fun_sum _ fun i _ ↦
      Measurable.ite (hA i (measurableSet_singleton true)) (hobs_m i) measurable_const
  have hden1 : Measurable fun ω ↦ ∑ i ∈ Finset.range n, if A i ω then (1 : ℝ) else 0 :=
    Finset.measurable_fun_sum _ fun i _ ↦
      Measurable.ite (hA i (measurableSet_singleton true)) measurable_const measurable_const
  have hnum0 : Measurable fun ω ↦
      ∑ i ∈ Finset.range n, if A i ω then 0 else obsOutcome (A i) (Y₀ i) (Y₁ i) ω :=
    Finset.measurable_fun_sum _ fun i _ ↦
      Measurable.ite (hA i (measurableSet_singleton true)) measurable_const (hobs_m i)
  have hden0 : Measurable fun ω ↦ ∑ i ∈ Finset.range n, if A i ω then (0 : ℝ) else 1 :=
    Finset.measurable_fun_sum _ fun i _ ↦
      Measurable.ite (hA i (measurableSet_singleton true)) measurable_const measurable_const
  exact ((hnum1.div hden1).sub (hnum0.div hden0)).aestronglyMeasurable

/-- **Causal Regression Function** for a general (possibly non-binary) treatment `X` and
counterfactual outcome process `C : Ω → 𝓧 → ℝ` (Wasserman, §16.2 & Theorem 16.4):
`θ(x) = 𝔼[C(x)]`. -/
noncomputable def causalRegression {Ω 𝓧 : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (C : Ω → 𝓧 → ℝ) (x : 𝓧) : ℝ :=
  μ[fun ω ↦ C ω x]

/-- **Observed Outcome for a General Treatment `X`** (Wasserman, §16.2): `Y = C(X)`. -/
def obsOutcomeGen {Ω 𝓧 : Type*} (X : Ω → 𝓧) (C : Ω → 𝓧 → ℝ) (ω : Ω) : ℝ :=
  C ω (X ω)

/-- **Observational Regression on a Discrete Atom** `X = x`: `r(x) = 𝔼[Y | X = x]`. -/
noncomputable def obsRegressionAtom {Ω 𝓧 : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → 𝓧) (Y : Ω → ℝ) (x : 𝓧) : ℝ :=
  (μ[|X ⁻¹' {x}])[Y]

/-- **Randomization Identifies General Causal Regression** (Wasserman, Theorem 16.4):
for any treatment `X : Ω → 𝓧` (discrete or continuous) independent of latent counterfactual
state `U : Ω → 𝒰` with counterfactual map `C : 𝒰 → 𝓧 → ℝ`, the observational conditional
expectation `𝔼[Y | X]` equals the causal regression `θ(X) = 𝔼[C(X)]` almost surely. -/
theorem randomization_causalRegression_eq_condExp {Ω 𝓧 𝒰 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝓧] [MeasurableSpace 𝒰]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → 𝓧} (hX : Measurable X) {U : Ω → 𝒰} (hU : Measurable U)
    {C : 𝒰 → 𝓧 → ℝ} (hC : Measurable (Function.uncurry C))
    (h_indep : IndepFun X U μ)
    (hY_int : Integrable (fun ω ↦ C (U ω) (X ω)) μ) :
    μ[fun ω ↦ C (U ω) (X ω) | MeasurableSpace.comap X inferInstance] =ᵐ[μ]
      fun ω ↦ causalRegression μ (fun ω' x ↦ C (U ω') x) (X ω) := by
  let θ : 𝓧 → ℝ := fun x ↦ ∫ u, C u x ∂(μ.map U)
  have hθ_eq (x : 𝓧) : θ x = causalRegression μ (fun ω' x' ↦ C (U ω') x') x := by
    have hCx : Measurable fun u ↦ C u x := hC.comp (measurable_id.prodMk measurable_const)
    exact integral_map hU.aemeasurable hCx.aestronglyMeasurable
  have hmap_prod : μ.map (fun ω ↦ (X ω, U ω)) = (μ.map X).prod (μ.map U) :=
    h_indep.map_prod_eq_prod_map_map hX.aemeasurable hU.aemeasurable
  let F : 𝓧 × 𝒰 → ℝ := fun p ↦ C p.2 p.1
  have hF_m : Measurable F := hC.comp measurable_swap
  have hF_int : Integrable F ((μ.map X).prod (μ.map U)) := by
    rw [← hmap_prod]
    exact (integrable_map_measure hF_m.aestronglyMeasurable
      (hX.prodMk hU).aemeasurable).mpr hY_int
  have hθ_int_map : Integrable θ (μ.map X) := hF_int.integral_prod_left
  have hθ_sm : StronglyMeasurable θ := hF_m.stronglyMeasurable.integral_prod_right'
  have hθX_int : Integrable (fun ω ↦ θ (X ω)) μ :=
    (integrable_map_measure hθ_sm.aestronglyMeasurable hX.aemeasurable).mp hθ_int_map
  have hθX_sm : StronglyMeasurable[MeasurableSpace.comap X inferInstance] (fun ω ↦ θ (X ω)) :=
    hθ_sm.comp_measurable (comap_measurable X)
  have hae : (fun ω ↦ θ (X ω)) =ᵐ[μ]
      μ[fun ω ↦ C (U ω) (X ω) | MeasurableSpace.comap X inferInstance] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hX.comap_le hY_int
      (fun s _ _ ↦ hθX_int.integrableOn) ?_ hθX_sm.aestronglyMeasurable
    intro s hs _
    rcases hs with ⟨S, hS, rfl⟩
    have h1 : ∫ ω in X ⁻¹' S, θ (X ω) ∂μ = ∫ x in S, θ x ∂(μ.map X) :=
      (setIntegral_map hS hθ_sm.aestronglyMeasurable hX.aemeasurable).symm
    have h2 : ∫ ω in X ⁻¹' S, C (U ω) (X ω) ∂μ =
        ∫ p in S ×ˢ Set.univ, F p ∂((μ.map X).prod (μ.map U)) := by
      have hXU : (fun ω ↦ (X ω, U ω)) ⁻¹' (S ×ˢ Set.univ) = X ⁻¹' S := by
        ext ω
        simp
      rw [← hmap_prod, setIntegral_map (hS.prod MeasurableSet.univ) hF_m.aestronglyMeasurable
        (hX.prodMk hU).aemeasurable, hXU]
    have h3 : ∫ p in S ×ˢ Set.univ, F p ∂((μ.map X).prod (μ.map U)) =
        ∫ x in S, θ x ∂(μ.map X) := by
      rw [setIntegral_prod F hF_int.integrableOn]
      simp only [F, θ, Measure.restrict_univ]
    rw [h1, h2, h3]
  filter_upwards [hae] with ω hω
  rw [← hω, hθ_eq (X ω)]

/-- **Randomization Identifies Causal Regression at Discrete Treatment Atoms**
(Wasserman, Theorem 16.4): when `X ⊥ C(x)` and `P(X = x) ≠ 0`, `r(x) = 𝔼[Y | X = x] = 𝔼[C(x)]`.
-/
theorem randomization_causalRegression_eq_atom {Ω 𝓧 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝓧] [MeasurableSingletonClass 𝓧] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → 𝓧} (hX : Measurable X) {C : Ω → 𝓧 → ℝ} (x : 𝓧)
    (hCx : Integrable (fun ω ↦ C ω x) μ) (hx : μ (X ⁻¹' {x}) ≠ 0)
    (h_indep : IndepFun X (fun ω ↦ C ω x) μ) :
    obsRegressionAtom μ X (obsOutcomeGen X C) x = causalRegression μ C x := by
  classical
  have hSx : MeasurableSet (X ⁻¹' {x}) := hX (measurableSet_singleton x)
  have hae_x : obsOutcomeGen X C =ᵐ[μ[|X ⁻¹' {x}]] fun ω ↦ C ω x := by
    filter_upwards [ae_cond_mem hSx] with ω hω
    have hXx : X ω = x := Set.mem_singleton_iff.mp hω
    simp [obsOutcomeGen, hXx]
  let ind : 𝓧 → ℝ := fun x' ↦ if x' = x then 1 else 0
  have hind_m : Measurable ind :=
    Measurable.ite (measurableSet_singleton x) measurable_const measurable_const
  have h_eq_mul : (X ⁻¹' {x}).indicator (fun ω ↦ C ω x) =
      fun ω ↦ (ind ∘ X) ω * C ω x := by
    ext ω
    by_cases hω : X ω = x <;> simp [ind, Set.indicator, hω]
  have h_eq_one : ind ∘ X = (X ⁻¹' {x}).indicator (1 : Ω → ℝ) := by
    ext ω
    by_cases hω : X ω = x <;> simp [ind, Set.indicator, hω]
  have h_mul := (h_indep.comp hind_m measurable_id).integral_fun_mul_eq_mul_integral
    (hind_m.comp hX).aestronglyMeasurable hCx.aestronglyMeasurable
  simp only [Function.id_comp] at h_mul
  rw [obsRegressionAtom, integral_congr_ae hae_x, ProbabilityTheory.cond,
    integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv, ← integral_indicator hSx, h_eq_mul,
    h_mul, h_eq_one, integral_indicator_one hSx, measureReal_def]
  have htoReal : (μ (X ⁻¹' {x})).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.mpr ⟨hx, measure_ne_top μ _⟩
  exact inv_mul_cancel_left₀ htoReal (causalRegression μ C x)

/-- **Observational Regression ≠ Causal Regression for Non-Binary Treatments Without Randomization**
(Wasserman, Theorem 16.4): a 3-dose counterexample `(𝓧 = Fin 3)` where every treatment level has
positive probability, `θ(x) = 0` everywhere, yet `r(x) = 𝔼[Y | X = x] ≠ θ(x)` at every `x`. -/
theorem causalRegression_ne_obsRegression_without_randomization :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (X : Ω → Fin 3) (_ : Measurable X) (C : Ω → Fin 3 → ℝ),
      (∀ x, Integrable (fun ω ↦ C ω x) μ) ∧
      (∀ x, μ (X ⁻¹' {x}) ≠ 0) ∧
      ∀ x, causalRegression μ C x = 0 ∧
        obsRegressionAtom μ X (obsOutcomeGen X C) x ≠ causalRegression μ C x := by
  let μ₃ : Measure (Fin 3) := (3 : ℝ≥0∞)⁻¹ • Measure.count
  have hprob : IsProbabilityMeasure μ₃ := by
    refine ⟨?_⟩
    rw [smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card,
      Fintype.card_fin]
    simp [ENNReal.inv_mul_cancel]
  let X : Fin 3 → Fin 3 := id
  let C : Fin 3 → Fin 3 → ℝ := fun i _ ↦ if i = 0 then (2 : ℝ) else -1
  have hint : ∀ x, Integrable (fun ω ↦ C ω x) μ₃ := fun _ ↦ Integrable.of_finite
  have hpos : ∀ x : Fin 3, μ₃ (X ⁻¹' {x}) ≠ 0 := by
    intro x
    simp [μ₃, X]
  have hθ : ∀ x : Fin 3, causalRegression μ₃ C x = 0 := by
    intro x
    rw [causalRegression, integral_smul_measure, smul_eq_mul,
      integral_fintype Integrable.of_finite, Fin.sum_univ_three]
    simp [C]
    norm_num
  have hμ₃_atom : ∀ y : Fin 3, μ₃ {y} = (3 : ℝ≥0∞)⁻¹ := by
    intro y
    simp [μ₃, smul_apply, smul_eq_mul]
  have hr : ∀ x : Fin 3, obsRegressionAtom μ₃ X (obsOutcomeGen X C) x ≠ 0 := by
    intro x
    have hpre : X ⁻¹' {x} = ({x} : Set (Fin 3)) := rfl
    have hcond_eq : μ₃[|({x} : Set (Fin 3))] = Measure.dirac x := by
      ext s hs
      rw [ProbabilityTheory.cond_apply (measurableSet_singleton x), hμ₃_atom x, inv_inv]
      by_cases hx_s : x ∈ s
      · have hsx : {x} ∩ s = {x} := Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr hx_s)
        rw [hsx, hμ₃_atom x, ENNReal.mul_inv_cancel (by norm_num) (by norm_num),
          Measure.dirac_apply' _ hs, Set.indicator_of_mem hx_s, Pi.one_apply]
      · have hsx : {x} ∩ s = ∅ := Set.disjoint_iff_inter_eq_empty.mp
          (Set.disjoint_singleton_left.mpr hx_s)
        rw [hsx, measure_empty, mul_zero, Measure.dirac_apply' _ hs,
          Set.indicator_of_notMem hx_s]
    rw [obsRegressionAtom, hpre, hcond_eq, integral_dirac]
    fin_cases x <;> simp [C, obsOutcomeGen, X]
  exact ⟨Fin 3, inferInstance, μ₃, hprob, X, Measurable.of_discrete, C, hint, hpos,
    fun x ↦ ⟨hθ x, by rw [hθ x]; exact hr x⟩⟩

private lemma condExp_indicator_mul_of_condIndepFun {Ω 𝓧 𝓩 : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Ω → 𝓩} (hZ : Measurable Z)
    {X : Ω → 𝓧} (hX : Measurable X) {Y : Ω → ℝ} (hY : Measurable Y) (hYi : Integrable Y μ)
    (hCI : Y ⟂ᵢ[Z, hZ; μ] X) {S : Set 𝓧} (hS : MeasurableSet S) :
    μ[(X ⁻¹' S).indicator Y | MeasurableSpace.comap Z inferInstance] =ᵐ[μ]
      fun ω ↦ (μ⟦X ⁻¹' S | MeasurableSpace.comap Z inferInstance⟧) ω *
        (μ[Y | MeasurableSpace.comap Z inferInstance]) ω := by
  have hmZ : MeasurableSpace.comap Z inferInstance ≤ _ := hZ.comap_le
  let indX : 𝓧 → ℝ := S.indicator (1 : 𝓧 → ℝ)
  have hindX_m : Measurable indX := measurable_const.indicator hS
  let ind : Ω → ℝ := indX ∘ X
  have hind_m : Measurable ind := hindX_m.comp hX
  have hCI' : CondIndepFun (MeasurableSpace.comap Z inferInstance) hZ.comap_le Y ind μ := by
    simpa only [Function.id_comp] using hCI.comp measurable_id hindX_m
  have hprod_map :=
    (condIndepFun_iff_map_prod_eq_prod_map_map hY hind_m).mp hCI'
  have hae_map :
      ∀ᵐ ω ∂μ,
        (condExpKernel μ (MeasurableSpace.comap Z inferInstance) ω).map
            (fun ω' ↦ (Y ω', ind ω')) =
          ((condExpKernel μ (MeasurableSpace.comap Z inferInstance) ω).map Y).prod
            ((condExpKernel μ (MeasurableSpace.comap Z inferInstance) ω).map ind) := by
    refine ae_of_ae_trim hmZ ?_
    filter_upwards [hprod_map] with ω hω
    simpa only [Kernel.map_apply _ (hY.prodMk hind_m), Kernel.prod_apply,
      Kernel.map_apply _ hY, Kernel.map_apply _ hind_m] using hω
  have hae_indep :
      ∀ᵐ ω ∂μ,
        IndepFun Y ind (condExpKernel μ (MeasurableSpace.comap Z inferInstance) ω) := by
    filter_upwards [hae_map] with ω hω
    exact (indepFun_iff_map_prod_eq_prod_map_map hY.aemeasurable hind_m.aemeasurable).mpr hω
  have hae_Y_cond :
      μ[Y | MeasurableSpace.comap Z inferInstance] =ᵐ[μ]
        fun ω ↦ ∫ ω', Y ω' ∂condExpKernel μ (MeasurableSpace.comap Z inferInstance) ω :=
    condExp_ae_eq_integral_condExpKernel hmZ hYi
  have h_ind_eq : (X ⁻¹' S).indicator Y = fun ω ↦ Y ω * ind ω := by
    ext ω
    by_cases hω : X ω ∈ S <;> simp [ind, indX, Set.indicator, hω]
  have hae_indY_cond :
      μ[(X ⁻¹' S).indicator Y | MeasurableSpace.comap Z inferInstance] =ᵐ[μ]
        fun ω ↦ ∫ ω', Y ω' * ind ω'
          ∂condExpKernel μ (MeasurableSpace.comap Z inferInstance) ω := by
    rw [h_ind_eq]
    exact condExp_ae_eq_integral_condExpKernel hmZ
      (by simpa [← h_ind_eq] using hYi.indicator (hX hS))
  have hae_prob :
      (fun ω ↦ (condExpKernel μ (MeasurableSpace.comap Z inferInstance) ω).real (X ⁻¹' S)) =ᵐ[μ]
        μ⟦X ⁻¹' S | MeasurableSpace.comap Z inferInstance⟧ :=
    condExpKernel_ae_eq_condExp hmZ (hX hS)
  filter_upwards [hae_indep, hae_Y_cond, hae_indY_cond, hae_prob] with ω hω_ind hωY hωindY hωp
  rw [hωindY]
  have hmul := hω_ind.integral_fun_mul_eq_mul_integral hY.aestronglyMeasurable
    hind_m.aestronglyMeasurable
  have hind_set : ind = (X ⁻¹' S).indicator (1 : Ω → ℝ) := by
    ext ω'
    by_cases hω' : X ω' ∈ S <;> simp [ind, indX, Set.indicator, hω']
  have hind_int :
      ∫ ω', ind ω' ∂condExpKernel μ (MeasurableSpace.comap Z inferInstance) ω =
        (condExpKernel μ (MeasurableSpace.comap Z inferInstance) ω).real (X ⁻¹' S) := by
    rw [hind_set, integral_indicator_one (hX hS)]
  rw [hmul, hind_int, ← hωY, hωp, mul_comm]

/-- **General Back-Door / Conditional Ignorability Adjustment Formula** (Wasserman, Theorem 16.6):
on arbitrary measurable treatment spaces `𝓧` and arbitrary measurable confounder spaces `𝓩`
(no finiteness required), if `C(x) ⫫ X | Z`, `𝔼[Y | X = x, Z = z] = r(x, z)`, and positivity
`P(X = x | Z) > 0` holds almost surely, then `θ(x) = ∫ r(x, z) dF_Z(z)`. -/
theorem backdoor_adjustment_general {Ω 𝓧 𝓩 : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace 𝓧] [MeasurableSingletonClass 𝓧] [MeasurableSpace 𝓩]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → 𝓧} (hX : Measurable X)
    {Z : Ω → 𝓩} (hZ : Measurable Z) {C : Ω → 𝓧 → ℝ} (x : 𝓧) {r : 𝓧 → 𝓩 → ℝ}
    (hCx_m : Measurable (fun ω ↦ C ω x)) (hCx_i : Integrable (fun ω ↦ C ω x) μ)
    (hr_m : Measurable (r x)) (hr_i : Integrable (fun ω ↦ r x (Z ω)) μ)
    (hobs : ∀ T : Set 𝓩, MeasurableSet T →
      ∫ ω in X ⁻¹' {x} ∩ Z ⁻¹' T, obsOutcomeGen X C ω ∂μ =
        ∫ ω in X ⁻¹' {x} ∩ Z ⁻¹' T, r x (Z ω) ∂μ)
    (hCI : (fun ω ↦ C ω x) ⟂ᵢ[Z, hZ; μ] X)
    (hpos : ∀ᵐ ω ∂μ, 0 < (μ⟦X ⁻¹' {x} | MeasurableSpace.comap Z inferInstance⟧) ω) :
    causalRegression μ C x = ∫ z, r x z ∂(μ.map Z) := by
  have hmZ : MeasurableSpace.comap Z inferInstance ≤ _ := hZ.comap_le
  have hSx : MeasurableSet (X ⁻¹' {x}) := hX (measurableSet_singleton x)
  have hCx_ind : Integrable ((X ⁻¹' {x}).indicator fun ω ↦ C ω x) μ := hCx_i.indicator hSx
  have hr_ind : Integrable ((X ⁻¹' {x}).indicator fun ω ↦ r x (Z ω)) μ := hr_i.indicator hSx
  have h_cond_eq :
      μ[(X ⁻¹' {x}).indicator (fun ω ↦ C ω x) | MeasurableSpace.comap Z inferInstance] =ᵐ[μ]
        μ[(X ⁻¹' {x}).indicator (fun ω ↦ r x (Z ω)) |
          MeasurableSpace.comap Z inferInstance] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hmZ hr_ind
      (fun s _ _ ↦ integrable_condExp.integrableOn) (fun s hs _ ↦ ?_)
      stronglyMeasurable_condExp.aestronglyMeasurable
    rcases hs with ⟨T, hT, rfl⟩
    have hind_comm : ∀ f : Ω → ℝ,
        ∫ ω in Z ⁻¹' T, (X ⁻¹' {x}).indicator f ω ∂μ =
          ∫ ω in X ⁻¹' {x} ∩ Z ⁻¹' T, f ω ∂μ := by
      intro f
      rw [← integral_indicator (hZ hT), Set.indicator_indicator,
        Set.inter_comm (Z ⁻¹' T) (X ⁻¹' {x}), integral_indicator (hSx.inter (hZ hT))]
    rw [setIntegral_condExp hmZ hCx_ind ⟨T, hT, rfl⟩, hind_comm, hind_comm]
    have hset : ∫ ω in X ⁻¹' {x} ∩ Z ⁻¹' T, C ω x ∂μ =
        ∫ ω in X ⁻¹' {x} ∩ Z ⁻¹' T, obsOutcomeGen X C ω ∂μ := by
      refine setIntegral_congr_fun (hSx.inter (hZ hT)) fun ω hω ↦ ?_
      have hXx : X ω = x := Set.mem_singleton_iff.mp hω.1
      simp [obsOutcomeGen, hXx]
    exact hset.trans (hobs T hT)
  have hlhs := condExp_indicator_mul_of_condIndepFun hZ hX hCx_m hCx_i hCI
    (measurableSet_singleton x)
  have h_ind_mul : (X ⁻¹' {x}).indicator (fun ω ↦ r x (Z ω)) =
      (X ⁻¹' {x}).indicator (1 : Ω → ℝ) * (fun ω ↦ r x (Z ω)) := by
    ext ω
    by_cases hω : X ω = x <;> simp [Set.indicator, hω]
  have hrhs :
      μ[(X ⁻¹' {x}).indicator (fun ω ↦ r x (Z ω)) | MeasurableSpace.comap Z inferInstance] =ᵐ[μ]
        fun ω ↦ (μ⟦X ⁻¹' {x} | MeasurableSpace.comap Z inferInstance⟧) ω * r x (Z ω) := by
    rw [h_ind_mul]
    exact condExp_mul_of_stronglyMeasurable_right
      (hr_m.stronglyMeasurable.comp_measurable (comap_measurable Z))
      (by simpa [← h_ind_mul] using hr_ind) ((integrable_const (1 : ℝ)).indicator hSx)
  have h_cancel :
      μ[fun ω ↦ C ω x | MeasurableSpace.comap Z inferInstance] =ᵐ[μ] fun ω ↦ r x (Z ω) := by
    filter_upwards [h_cond_eq, hlhs, hrhs, hpos] with ω h1 h2 h3 h4
    have hmul :
        (μ⟦X ⁻¹' {x} | MeasurableSpace.comap Z inferInstance⟧) ω *
            (μ[fun ω' ↦ C ω' x | MeasurableSpace.comap Z inferInstance]) ω =
          (μ⟦X ⁻¹' {x} | MeasurableSpace.comap Z inferInstance⟧) ω * r x (Z ω) :=
      h2.symm.trans (h1.trans h3)
    exact mul_left_cancel₀ h4.ne' hmul
  calc causalRegression μ C x
      = μ[fun ω ↦ C ω x] := rfl
    _ = μ[μ[fun ω ↦ C ω x | MeasurableSpace.comap Z inferInstance]] := (integral_condExp hmZ).symm
    _ = μ[fun ω ↦ r x (Z ω)] := integral_congr_ae h_cancel
    _ = ∫ z, r x z ∂(μ.map Z) := (integral_map hZ.aemeasurable hr_m.aestronglyMeasurable).symm

/-- **Back-Door Plug-In Estimator** `θ̂(x) = n⁻¹ ∑_{i < n} r̂ₙ(ω)(x, Zᵢ(ω))` allowing
sample-dependent outcome regression estimates `r̂ₙ : Ω → 𝓧 → 𝓩 → ℝ`
(Wasserman, Theorem 16.6). -/
noncomputable def backdoorPlugInEst {Ω 𝓧 𝓩 : Type*} (rHat : ℕ → Ω → 𝓧 → 𝓩 → ℝ)
    (Z : ℕ → Ω → 𝓩) (x : 𝓧) (n : ℕ) (ω : Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, rHat n ω x (Z i ω)

/-- **Weak Consistency of the Back-Door Plug-In Estimator** (Wasserman, Theorem 16.6):
for i.i.d. confounders `Zᵢ` and random regression estimators `r̂ₙ(ω)(x, ·)` whose empirical error
`n⁻¹ ∑_{i < n} |r̂ₙ(ω)(x, Zᵢ(ω)) - r(x, Zᵢ(ω))| → 0` in probability,
`θ̂(x) → ∫ r(x, z) dF_Z(z)` in probability. -/
theorem backdoor_plugIn_consistent {Ω 𝓧 𝓩 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓩]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {rHat : ℕ → Ω → 𝓧 → 𝓩 → ℝ}
    {Z : ℕ → Ω → 𝓩} (hZ : ∀ i, Measurable (Z i))
    (hZ_indep : Pairwise fun i j ↦ IndepFun (Z i) (Z j) μ)
    (hZ_ident : ∀ i, IdentDistrib (Z i) (Z 0) μ μ)
    {r : 𝓧 → 𝓩 → ℝ} (x : 𝓧) (hr_m : Measurable (r x))
    (hr_i : Integrable (fun ω ↦ r x (Z 0 ω)) μ)
    (h_err : TendstoInMeasure μ
      (fun (n : ℕ) ω ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, |rHat n ω x (Z i ω) - r x (Z i ω)|)
      atTop (fun _ ↦ 0)) :
    TendstoInMeasure μ (backdoorPlugInEst rHat Z x) atTop
      (fun _ ↦ ∫ z, r x z ∂(μ.map (Z 0))) := by
  let θ := ∫ z, r x z ∂(μ.map (Z 0))
  have hE : μ[fun ω ↦ r x (Z 0 ω)] = θ :=
    (integral_map (hZ 0).aemeasurable hr_m.aestronglyMeasurable).symm
  have hslln := Ch05.strong_law_of_large_numbers hr_i
    (fun i j hij ↦ (hZ_indep hij).comp hr_m hr_m)
    fun i ↦ (hZ_ident i).comp hr_m
  have hslln_prob : TendstoInMeasure μ
      (fun (n : ℕ) ω ↦ (∑ i ∈ Finset.range n, r x (Z i ω)) / (n : ℝ)) atTop (fun _ ↦ θ) := by
    refine tendstoInMeasure_of_tendsto_ae (fun n ↦ ?_)
      (by simpa only [Function.comp_apply, hE] using hslln)
    exact Measurable.aestronglyMeasurable
      ((Finset.measurable_fun_sum _ fun i _ ↦ hr_m.comp (hZ i)).div_const _)
  rw [tendstoInMeasure_iff_measureReal_dist] at h_err hslln_prob ⊢
  intro ε hε
  have hle_tend : Tendsto (fun (n : ℕ) ↦
      μ.real {ω | ε / 2 ≤ dist ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        |rHat n ω x (Z i ω) - r x (Z i ω)|) 0} +
      μ.real {ω | ε / 2 ≤ dist ((∑ i ∈ Finset.range n, r x (Z i ω)) / (n : ℝ)) θ})
      atTop (𝓝 (0 + 0)) :=
    (h_err (ε / 2) (half_pos hε)).add (hslln_prob (ε / 2) (half_pos hε))
  rw [add_zero] at hle_tend
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hle_tend
  have hsub : {ω | ε ≤ dist (backdoorPlugInEst rHat Z x n ω) θ} ⊆
      {ω | ε / 2 ≤ dist ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        |rHat n ω x (Z i ω) - r x (Z i ω)|) 0} ∪
      {ω | ε / 2 ≤ dist ((∑ i ∈ Finset.range n, r x (Z i ω)) / (n : ℝ)) θ} := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le, Real.dist_eq,
      sub_zero] at hω hnot
    have htri : |backdoorPlugInEst rHat Z x n ω - θ| ≤
        |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (|rHat n ω x (Z i ω) - r x (Z i ω)|)| +
        |(∑ i ∈ Finset.range n, r x (Z i ω)) / (n : ℝ) - θ| := by
      have hsplit : backdoorPlugInEst rHat Z x n ω - θ =
          ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (rHat n ω x (Z i ω) - r x (Z i ω))) +
          ((∑ i ∈ Finset.range n, r x (Z i ω)) / (n : ℝ) - θ) := by
        simp only [backdoorPlugInEst, Finset.sum_sub_distrib, div_eq_inv_mul]
        ring
      have hbd1 : |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (rHat n ω x (Z i ω) - r x (Z i ω))| ≤
          |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (|rHat n ω x (Z i ω) - r x (Z i ω)|)| := by
        have hsum_nn : 0 ≤ ∑ i ∈ Finset.range n, |rHat n ω x (Z i ω) - r x (Z i ω)| :=
          Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        rw [abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)),
          abs_of_nonneg hsum_nn]
        exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
          (inv_nonneg.mpr (Nat.cast_nonneg n))
      calc |backdoorPlugInEst rHat Z x n ω - θ|
          ≤ |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (rHat n ω x (Z i ω) - r x (Z i ω))| +
              |(∑ i ∈ Finset.range n, r x (Z i ω)) / (n : ℝ) - θ| := by
            rw [hsplit]
            exact abs_add_le _ _
        _ ≤ _ := add_le_add hbd1 le_rfl
    linarith [hω, hnot.1, hnot.2, htri]
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

/-- **Uniform-Error Corollary for Back-Door Plug-In Consistency** (Wasserman, Theorem 16.6):
if `sup_z |r̂ₙ(ω)(x, z) - r(x, z)| ≤ eₙ(ω) → 0` in probability, then
`θ̂(x) → ∫ r(x, z) dF_Z(z)` in probability. -/
theorem backdoor_plugIn_consistent_of_uniform {Ω 𝓧 𝓩 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝓩] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {rHat : ℕ → Ω → 𝓧 → 𝓩 → ℝ} {Z : ℕ → Ω → 𝓩} (hZ : ∀ i, Measurable (Z i))
    (hZ_indep : Pairwise fun i j ↦ IndepFun (Z i) (Z j) μ)
    (hZ_ident : ∀ i, IdentDistrib (Z i) (Z 0) μ μ)
    {r : 𝓧 → 𝓩 → ℝ} (x : 𝓧) (hr_m : Measurable (r x))
    (hr_i : Integrable (fun ω ↦ r x (Z 0 ω)) μ)
    {e : ℕ → Ω → ℝ} (he_bd : ∀ n ω z, |rHat n ω x z - r x z| ≤ e n ω)
    (he_tend : TendstoInMeasure μ e atTop (fun _ ↦ 0)) :
    TendstoInMeasure μ (backdoorPlugInEst rHat Z x) atTop
      (fun _ ↦ ∫ z, r x z ∂(μ.map (Z 0))) := by
  refine backdoor_plugIn_consistent hZ hZ_indep hZ_ident x hr_m hr_i ?_
  rw [tendstoInMeasure_iff_measureReal_dist] at he_tend ⊢
  intro ε hε
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) (he_tend ε hε)
  refine measureReal_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero] at hω ⊢
  have hle : |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (|rHat n ω x (Z i ω) - r x (Z i ω)|)| ≤
      |e n ω| := by
    by_cases hn0 : n = 0
    · subst hn0
      simp [abs_nonneg]
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      have hsum_le : ∑ i ∈ Finset.range n, |rHat n ω x (Z i ω) - r x (Z i ω)| ≤
          (n : ℝ) * e n ω := by
        simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
          Finset.sum_le_sum fun i (_ : i ∈ Finset.range n) ↦ he_bd n ω (Z i ω)
      have hnn : 0 ≤ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, |rHat n ω x (Z i ω) - r x (Z i ω)| :=
        mul_nonneg (inv_nonneg.mpr hn_pos.le) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      rw [abs_of_nonneg hnn]
      calc (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, |rHat n ω x (Z i ω) - r x (Z i ω)|
          ≤ (n : ℝ)⁻¹ * ((n : ℝ) * e n ω) :=
            mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hn_pos.le)
        _ = e n ω := inv_mul_cancel_left₀ hn_pos.ne' _
        _ ≤ |e n ω| := le_abs_self _
  exact hω.trans hle

end EstimatorConsistencyAndGeneralTreatments

section TwoArmAIPWAndSimpsonsParadox

/-- **Two-Arm ATE AIPW Double Robustness** (Ch. 16 supplemental):
combining `aipw_causal_mean_eq` on both treatment arms gives an unbiased estimator of `ate μ Y₀ Y₁`
under `obsOutcome A Y₀ Y₁` whenever either:
1. the propensity model `π₀` is correctly specified and bounded inside `[δ, 1 - δ]` (`δ > 0`), for
   any measurable integrable outcome regressions `(m₀, m₁)`; or
2. both outcome regressions `(m₀, m₁)` are correctly specified, for any measurable propensity `π`
   bounded inside `[δ', 1 - δ']` (`δ' > 0`). -/
theorem aipw_ate_double_robustness {Ω 𝓧 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓧]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {A : Ω → Bool} (hA : Measurable A)
    {X : Ω → 𝓧} (hX : Measurable X) {Y₀ Y₁ : Ω → ℝ}
    (hY₀m : Measurable Y₀) (hY₀i : Integrable Y₀ μ)
    (hY₁m : Measurable Y₁) (hY₁i : Integrable Y₁ μ)
    (π₀ m₀ m₁ : 𝓧 → ℝ) (hπ₀m : Measurable π₀) (hπ₀01 : ∀ x, π₀ x ∈ Icc (0 : ℝ) 1)
    (hprop1 : ∀ B : Set (𝓧 × ℝ), MeasurableSet B →
      μ.real {ω | A ω = true ∧ (X ω, Y₁ ω) ∈ B} =
        ∫ ω in {ω | (X ω, Y₁ ω) ∈ B}, π₀ (X ω) ∂μ)
    (hprop0 : ∀ B : Set (𝓧 × ℝ), MeasurableSet B →
      μ.real {ω | A ω = false ∧ (X ω, Y₀ ω) ∈ B} =
        ∫ ω in {ω | (X ω, Y₀ ω) ∈ B}, (1 - π₀ (X ω)) ∂μ)
    (hm₀m : Measurable m₀) (hm₀i : Integrable (m₀ ∘ X) μ)
    (hm₁m : Measurable m₁) (hm₁i : Integrable (m₁ ∘ X) μ)
    (hreg0 : ∀ S : Set 𝓧, MeasurableSet S →
      ∫ ω in {ω | X ω ∈ S}, Y₀ ω ∂μ = ∫ ω in {ω | X ω ∈ S}, m₀ (X ω) ∂μ)
    (hreg1 : ∀ S : Set 𝓧, MeasurableSet S →
      ∫ ω in {ω | X ω ∈ S}, Y₁ ω ∂μ = ∫ ω in {ω | X ω ∈ S}, m₁ (X ω) ∂μ) :
    (∀ δ > 0, (∀ x, π₀ x ∈ Icc δ (1 - δ)) →
      ∀ m₀' m₁' : 𝓧 → ℝ, Measurable m₀' → Integrable (m₀' ∘ X) μ →
        Measurable m₁' → Integrable (m₁' ∘ X) μ →
      ∫ ω, (TauCeti.aipwScore m₁' π₀ (A ω, X ω, obsOutcome A Y₀ Y₁ ω) -
        TauCeti.aipwScore m₀' (fun x ↦ 1 - π₀ x)
          (!(A ω), X ω, obsOutcome A Y₀ Y₁ ω)) ∂μ = ate μ Y₀ Y₁) ∧
    (∀ π : 𝓧 → ℝ, Measurable π → ∀ δ' > 0, (∀ x, π x ∈ Icc δ' (1 - δ')) →
      ∫ ω, (TauCeti.aipwScore m₁ π (A ω, X ω, obsOutcome A Y₀ Y₁ ω) -
        TauCeti.aipwScore m₀ (fun x ↦ 1 - π x)
          (!(A ω), X ω, obsOutcome A Y₀ Y₁ ω)) ∂μ = ate μ Y₀ Y₁) := by
  have h1 := aipw_causal_mean_eq μ hA hX Y₀ hY₁m hY₁i π₀ m₁ hπ₀m hπ₀01 hprop1 hm₁m hm₁i hreg1
  have hNotA : Measurable fun ω ↦ !(A ω) := Measurable.of_discrete.comp hA
  have h1_pi0_m : Measurable fun x ↦ 1 - π₀ x := measurable_const.sub hπ₀m
  have h1_pi0_01 : ∀ x, (1 - π₀ x) ∈ Icc (0 : ℝ) 1 := fun x ↦
    ⟨by linarith [(hπ₀01 x).2], by linarith [(hπ₀01 x).1]⟩
  have hprop0' : ∀ B : Set (𝓧 × ℝ), MeasurableSet B →
      μ.real {ω | (!(A ω)) = true ∧ (X ω, Y₀ ω) ∈ B} =
        ∫ ω in {ω | (X ω, Y₀ ω) ∈ B}, (1 - π₀ (X ω)) ∂μ := by
    intro B hB
    simpa [Bool.not_eq_true] using hprop0 B hB
  have h0 := aipw_causal_mean_eq μ hNotA hX Y₁ hY₀m hY₀i (fun x ↦ 1 - π₀ x) m₀ h1_pi0_m
    h1_pi0_01 hprop0' hm₀m hm₀i hreg0
  have hobs_swap : ∀ ω, obsOutcome (fun ω' ↦ !(A ω')) Y₁ Y₀ ω = obsOutcome A Y₀ Y₁ ω := by
    intro ω
    cases h : A ω <;> simp [obsOutcome, h]
  have hint_score : ∀ (m π : 𝓧 → ℝ) (A' : Ω → Bool) (Y₀' Y₁' : Ω → ℝ),
      Measurable A' → Measurable m → Integrable (m ∘ X) μ → Measurable π →
      (∃ δ > 0, ∀ x, δ ≤ π x) → Integrable Y₁' μ →
      Integrable (fun ω ↦ TauCeti.aipwScore m π (A' ω, X ω, obsOutcome A' Y₀' Y₁' ω)) μ := by
    intro m π A' Y₀' Y₁' hA' hmm hmX hπm ⟨δ, hδ, hπδ⟩ hY₁'i
    have hEq : (fun ω ↦ TauCeti.aipwScore m π (A' ω, X ω, obsOutcome A' Y₀' Y₁' ω)) =
        fun ω ↦ m (X ω) +
          (A' ⁻¹' {true}).indicator (fun ω ↦ (Y₁' ω - m (X ω)) / π (X ω)) ω := by
      ext ω
      cases h : A' ω <;> simp [TauCeti.aipwScore_def, obsOutcome, h]
    rw [hEq]
    refine hmX.add (((hY₁'i.sub hmX).norm.const_mul δ⁻¹).mono' ?_ (ae_of_all _ fun ω ↦ ?_))
    · refine AEStronglyMeasurable.indicator ?_ (hA' (measurableSet_singleton true))
      have hdiv_eq : (fun ω ↦ (Y₁' ω - m (X ω)) / π (X ω)) =
          (Y₁' - m ∘ X) * (π ∘ X)⁻¹ := by
        ext ω
        simp [div_eq_mul_inv]
      rw [hdiv_eq]
      exact (hY₁'i.aestronglyMeasurable.sub hmX.aestronglyMeasurable).mul
        (hπm.comp hX).inv.aestronglyMeasurable
    · by_cases h : A' ω = true
      · have hπpos : 0 < π (X ω) := hδ.trans_le (hπδ (X ω))
        rw [Set.indicator_of_mem h, Real.norm_eq_abs, abs_div, abs_of_pos hπpos, div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_right (inv_anti₀ hδ (hπδ (X ω))) (abs_nonneg _)
      · rw [Set.indicator_of_notMem h, norm_zero]
        exact mul_nonneg (inv_nonneg.2 hδ.le) (norm_nonneg _)
  refine ⟨fun δ hδ hπ₀_bnd m₀' m₁' hm₀'m hm₀'i hm₁'m hm₁'i ↦ ?_,
      fun π hπm δ' hδ' hπ_bnd ↦ ?_⟩
  · have h1_eq := h1.1 δ hδ (fun x ↦ (hπ₀_bnd x).1) m₁' hm₁'m hm₁'i
    have h0_eq := h0.1 δ hδ (fun x ↦ by linarith [(hπ₀_bnd x).2]) m₀' hm₀'m hm₀'i
    have hi1 : Integrable
        (fun ω ↦ TauCeti.aipwScore m₁' π₀ (A ω, X ω, obsOutcome A Y₀ Y₁ ω)) μ :=
      hint_score m₁' π₀ A Y₀ Y₁ hA hm₁'m hm₁'i hπ₀m ⟨δ, hδ, fun x ↦ (hπ₀_bnd x).1⟩ hY₁i
    have hi0 : Integrable
        (fun ω ↦ TauCeti.aipwScore m₀' (fun x ↦ 1 - π₀ x)
          (!(A ω), X ω, obsOutcome A Y₀ Y₁ ω)) μ := by
      simpa only [hobs_swap] using
        hint_score m₀' (fun x ↦ 1 - π₀ x) (fun ω ↦ !(A ω)) Y₁ Y₀ hNotA hm₀'m hm₀'i
          h1_pi0_m ⟨δ, hδ, fun x ↦ by linarith [(hπ₀_bnd x).2]⟩ hY₀i
    have h0_eq' :
        ∫ ω, TauCeti.aipwScore m₀' (fun x ↦ 1 - π₀ x)
          (!(A ω), X ω, obsOutcome A Y₀ Y₁ ω) ∂μ = μ[Y₀] := by
      simpa only [hobs_swap] using h0_eq
    rw [integral_sub hi1 hi0, h1_eq, h0_eq', ate]
  · have h1_pi_m : Measurable fun x ↦ 1 - π x := measurable_const.sub hπm
    have h1_eq := h1.2 π hπm δ' hδ' (fun x ↦ (hπ_bnd x).1)
    have h0_eq := h0.2 (fun x ↦ 1 - π x) h1_pi_m δ' hδ' (fun x ↦ by linarith [(hπ_bnd x).2])
    have hi1 : Integrable
        (fun ω ↦ TauCeti.aipwScore m₁ π (A ω, X ω, obsOutcome A Y₀ Y₁ ω)) μ :=
      hint_score m₁ π A Y₀ Y₁ hA hm₁m hm₁i hπm ⟨δ', hδ', fun x ↦ (hπ_bnd x).1⟩ hY₁i
    have hi0 : Integrable
        (fun ω ↦ TauCeti.aipwScore m₀ (fun x ↦ 1 - π x)
          (!(A ω), X ω, obsOutcome A Y₀ Y₁ ω)) μ := by
      simpa only [hobs_swap] using
        hint_score m₀ (fun x ↦ 1 - π x) (fun ω ↦ !(A ω)) Y₁ Y₀ hNotA hm₀m hm₀i
          h1_pi_m ⟨δ', hδ', fun x ↦ by linarith [(hπ_bnd x).2]⟩ hY₀i
    have h0_eq' :
        ∫ ω, TauCeti.aipwScore m₀ (fun x ↦ 1 - π x)
          (!(A ω), X ω, obsOutcome A Y₀ Y₁ ω) ∂μ = μ[Y₀] := by
      simpa only [hobs_swap] using h0_eq
    rw [integral_sub hi1 hi0, h1_eq, h0_eq', ate]

/-- **Simpson's Paradox** (Wasserman, Section 16.4):
there exists a finite probability space with treatment `A`, confounder `Z`, and binary outcome
`Y` where every stratum `Z = z` strictly favors treatment (`P(Y = 1 | A = 1, Z = z) >
P(Y = 1 | A = 0, Z = z)` for both `z = false` and `z = true`), yet marginally treatment has strictly
lower success rate (`P(Y = 1 | A = 1) < P(Y = 1 | A = 0)`). -/
theorem simpsons_paradox :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (A Z Y : Ω → Bool) (_ : Measurable A) (_ : Measurable Z) (_ : Measurable Y),
      (∀ z : Bool, μ (A ⁻¹' {true} ∩ Z ⁻¹' {z}) ≠ 0 ∧ μ (A ⁻¹' {false} ∩ Z ⁻¹' {z}) ≠ 0) ∧
      μ (A ⁻¹' {true}) ≠ 0 ∧ μ (A ⁻¹' {false}) ≠ 0 ∧
      (∀ z : Bool, (μ[|A ⁻¹' {false} ∩ Z ⁻¹' {z}]).real (Y ⁻¹' {true}) <
        (μ[|A ⁻¹' {true} ∩ Z ⁻¹' {z}]).real (Y ⁻¹' {true})) ∧
      (μ[|A ⁻¹' {true}]).real (Y ⁻¹' {true}) < (μ[|A ⁻¹' {false}]).real (Y ⁻¹' {true}) := by
  classical
  let w : Bool × Bool × Bool → ℕ := fun p ↦ match p with
    | (true, false, true) => 9
    | (true, false, false) => 1
    | (false, false, true) => 80
    | (false, false, false) => 20
    | (true, true, true) => 20
    | (true, true, false) => 80
    | (false, true, true) => 1
    | (false, true, false) => 9
  let pMass : Bool × Bool × Bool → ℝ := fun p ↦ (w p : ℝ) / 220
  have hpMass_nn : ∀ p, 0 ≤ pMass p := fun p ↦ by positivity
  let μ : Measure (Bool × Bool × Bool) :=
    ∑ p : Bool × Bool × Bool, (ENNReal.ofReal (pMass p)) • Measure.dirac p
  have hsum_one : ∑ p : Bool × Bool × Bool, pMass p = 1 := by
    simp [pMass, Fintype.sum_prod_type, w]
    norm_num
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    change (∑ p : Bool × Bool × Bool, (ENNReal.ofReal (pMass p)) • Measure.dirac p) univ = 1
    rw [_root_.sum_apply]
    simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ ↦ hpMass_nn p), hsum_one, ENNReal.ofReal_one]
  let A : Bool × Bool × Bool → Bool := fun p ↦ p.1
  let Z : Bool × Bool × Bool → Bool := fun p ↦ p.2.1
  let Y : Bool × Bool × Bool → Bool := fun p ↦ p.2.2
  have hmeas_sum (s : Set (Bool × Bool × Bool)) :
      μ s = ENNReal.ofReal (∑ p : Bool × Bool × Bool, if p ∈ s then pMass p else 0) := by
    change (∑ p : Bool × Bool × Bool, (ENNReal.ofReal (pMass p)) • Measure.dirac p) s = _
    rw [_root_.sum_apply]
    have hnn : ∀ p ∈ (Finset.univ : Finset (Bool × Bool × Bool)),
        0 ≤ if p ∈ s then pMass p else 0 := fun p _ ↦ by
      split_ifs <;> [exact hpMass_nn p; exact le_rfl]
    rw [ENNReal.ofReal_sum_of_nonneg hnn]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hp : p ∈ s <;> simp [Measure.dirac_apply' _ MeasurableSet.of_discrete, hp]
  have hreal_sum (s : Set (Bool × Bool × Bool)) :
      μ.real s = ∑ p : Bool × Bool × Bool, if p ∈ s then pMass p else 0 := by
    rw [measureReal_def, hmeas_sum s, ENNReal.toReal_ofReal]
    exact Finset.sum_nonneg fun p _ ↦ by split_ifs <;> [exact hpMass_nn p; exact le_rfl]
  have hcond_real (s t : Set (Bool × Bool × Bool)) :
      μ[|s].real t = (μ.real s)⁻¹ * μ.real (s ∩ t) := by
    rw [measureReal_def, ProbabilityTheory.cond_apply MeasurableSet.of_discrete,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def]
  have hstratum_pos : ∀ z : Bool,
      μ (A ⁻¹' {true} ∩ Z ⁻¹' {z}) ≠ 0 ∧ μ (A ⁻¹' {false} ∩ Z ⁻¹' {z}) ≠ 0 := by
    intro z
    cases z <;> refine ⟨?_, ?_⟩ <;>
      · intro h0
        have h0' := congr_arg ENNReal.toReal h0
        rw [← measureReal_def, hreal_sum, ENNReal.toReal_zero] at h0'
        simp [pMass, Fintype.sum_prod_type, w, A, Z] at h0'
        norm_num at h0'
  have harm_pos : μ (A ⁻¹' {true}) ≠ 0 ∧ μ (A ⁻¹' {false}) ≠ 0 := by
    refine ⟨?_, ?_⟩ <;>
      · intro h0
        have h0' := congr_arg ENNReal.toReal h0
        rw [← measureReal_def, hreal_sum, ENNReal.toReal_zero] at h0'
        simp [pMass, Fintype.sum_prod_type, w, A] at h0'
        norm_num at h0'
  have hstratum_lt : ∀ z : Bool,
      (μ[|A ⁻¹' {false} ∩ Z ⁻¹' {z}]).real (Y ⁻¹' {true}) <
        (μ[|A ⁻¹' {true} ∩ Z ⁻¹' {z}]).real (Y ⁻¹' {true}) := by
    intro z
    rw [hcond_real, hcond_real, hreal_sum, hreal_sum, hreal_sum, hreal_sum]
    cases z <;>
      · simp [pMass, Fintype.sum_prod_type, w, A, Z, Y]
        norm_num
  have hmarg_lt :
      (μ[|A ⁻¹' {true}]).real (Y ⁻¹' {true}) < (μ[|A ⁻¹' {false}]).real (Y ⁻¹' {true}) := by
    rw [hcond_real, hcond_real, hreal_sum, hreal_sum, hreal_sum, hreal_sum]
    simp [pMass, Fintype.sum_prod_type, w, A, Y]
    norm_num
  exact ⟨Bool × Bool × Bool, inferInstance, μ, hprob, A, Z, Y, Measurable.of_discrete,
    Measurable.of_discrete, Measurable.of_discrete, hstratum_pos, harm_pos.1, harm_pos.2,
    hstratum_lt, hmarg_lt⟩

end TwoArmAIPWAndSimpsonsParadox

section ContinuousTreatmentBackdoor

open scoped ENNReal

/-- **Conditional Outcome Regression** `r(x, z) = 𝔼[Y | X = x, Z = z]` defined via the
regular conditional distribution `ProbabilityTheory.condDistrib Y_obs (fun ω ↦ (Z ω, X ω)) μ`,
valid for arbitrary (including continuous / atomless) treatments `X` and confounders `Z`
(Wasserman, Theorem 16.6). -/
noncomputable def condCausalRegression {Ω 𝓧 𝓩 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]
    (Y_obs : Ω → ℝ) (X : Ω → 𝓧) (Z : Ω → 𝓩) (μ : Measure Ω) [IsFiniteMeasure μ]
    (x : 𝓧) (z : 𝓩) : ℝ :=
  ∫ y, y ∂(ProbabilityTheory.condDistrib Y_obs (fun ω ↦ (Z ω, X ω)) μ (z, x))

/-- Joint strong measurability of `(z, x) ↦ condCausalRegression Y_obs X Z μ x z`. -/
theorem stronglyMeasurable_condCausalRegression {Ω 𝓧 𝓩 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]
    (Y_obs : Ω → ℝ) (X : Ω → 𝓧) (Z : Ω → 𝓩) (μ : Measure Ω) [IsFiniteMeasure μ] :
    StronglyMeasurable fun p : 𝓩 × 𝓧 ↦ condCausalRegression Y_obs X Z μ p.2 p.1 := by
  exact (measurable_snd (α := 𝓩 × 𝓧) (β := ℝ)).stronglyMeasurable.integral_kernel_prod_right'
    (κ := ProbabilityTheory.condDistrib Y_obs (fun ω ↦ (Z ω, X ω)) μ)

private theorem integrable_condCausalRegression_map {Ω 𝓧 𝓩 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝓧] [MeasurableSpace 𝓩] {μ : Measure Ω} [IsFiniteMeasure μ]
    {Y_obs : Ω → ℝ} {X : Ω → 𝓧} {Z : Ω → 𝓩} (hY : Integrable Y_obs μ)
    (hX : Measurable X) (hZ : Measurable Z) :
    Integrable (fun p : 𝓩 × 𝓧 ↦ condCausalRegression Y_obs X Z μ p.2 p.1)
      (μ.map fun ω ↦ (Z ω, X ω)) := by
  let ZX : Ω → 𝓩 × 𝓧 := fun ω ↦ (Z ω, X ω)
  have hZX : Measurable ZX := hZ.prodMk hX
  have hf_int : Integrable (fun q : (𝓩 × 𝓧) × ℝ ↦ q.2) (μ.map fun ω ↦ (ZX ω, Y_obs ω)) :=
    (integrable_map_measure measurable_snd.aestronglyMeasurable
      (hZX.aemeasurable.prodMk hY.aemeasurable)).2 hY
  exact hf_int.integral_condDistrib_map hZX.aemeasurable hY.aemeasurable

/-- Disintegration set-integral identity for `condCausalRegression`. -/
theorem setIntegral_obsOutcome_eq_condCausalRegression {Ω 𝓧 𝓩 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝓧] [MeasurableSpace 𝓩] {μ : Measure Ω} [IsFiniteMeasure μ]
    {Y_obs : Ω → ℝ} {X : Ω → 𝓧} {Z : Ω → 𝓩} (hY : Integrable Y_obs μ)
    (hX : Measurable X) (hZ : Measurable Z) {s : Set (𝓩 × 𝓧)} (hs : MeasurableSet s) :
    ∫ ω in (fun ω ↦ (Z ω, X ω)) ⁻¹' s, Y_obs ω ∂μ =
      ∫ p in s, condCausalRegression Y_obs X Z μ p.2 p.1 ∂(μ.map fun ω ↦ (Z ω, X ω)) := by
  let ZX : Ω → 𝓩 × 𝓧 := fun ω ↦ (Z ω, X ω)
  have hZX : Measurable ZX := hZ.prodMk hX
  let κ := ProbabilityTheory.condDistrib Y_obs ZX μ
  have hcomp : (μ.map ZX).compProd κ = μ.map fun ω ↦ (ZX ω, Y_obs ω) :=
    ProbabilityTheory.compProd_map_condDistrib hZX.aemeasurable hY.aemeasurable
  have hg : Integrable (fun q : (𝓩 × 𝓧) × ℝ ↦ q.2) ((μ.map ZX).compProd κ) := by
    rw [hcomp]
    exact (integrable_map_measure measurable_snd.aestronglyMeasurable
      (hZX.aemeasurable.prodMk hY.aemeasurable)).2 hY
  have hpre : (fun ω ↦ (ZX ω, Y_obs ω)) ⁻¹' (s ×ˢ Set.univ) = ZX ⁻¹' s := by
    ext ω
    simp
  calc ∫ ω in ZX ⁻¹' s, Y_obs ω ∂μ
      = ∫ ω in (fun ω ↦ (ZX ω, Y_obs ω)) ⁻¹' (s ×ˢ Set.univ), Y_obs ω ∂μ := by rw [hpre]
    _ = ∫ q in s ×ˢ Set.univ, q.2 ∂(μ.map fun ω ↦ (ZX ω, Y_obs ω)) :=
        (setIntegral_map (hs.prod MeasurableSet.univ) measurable_snd.aestronglyMeasurable
          (hZX.aemeasurable.prodMk hY.aemeasurable)).symm
    _ = ∫ q in s ×ˢ Set.univ, q.2 ∂((μ.map ZX).compProd κ) := by rw [← hcomp]
    _ = ∫ p in s, ∫ y in Set.univ, y ∂(κ p) ∂(μ.map ZX) :=
        Measure.setIntegral_compProd hs MeasurableSet.univ hg.integrableOn
    _ = ∫ p in s, condCausalRegression Y_obs X Z μ p.2 p.1 ∂(μ.map ZX) := by
        simp only [Measure.restrict_univ]
        rfl

/-- **`condCausalRegression` Represents the Conditional Expectation `𝔼[Y | X, Z]`**
(Wasserman, Theorem 16.6, general measure-theoretic conditional expectation version). -/
theorem condExp_obsOutcome_eq_condCausalRegression {Ω 𝓧 𝓩 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝓧] [MeasurableSpace 𝓩] {μ : Measure Ω} [IsFiniteMeasure μ]
    {Y_obs : Ω → ℝ} {X : Ω → 𝓧} {Z : Ω → 𝓩} (hY : Integrable Y_obs μ)
    (hX : Measurable X) (hZ : Measurable Z) :
    μ[Y_obs | MeasurableSpace.comap (fun ω ↦ (Z ω, X ω)) inferInstance] =ᵐ[μ]
      fun ω ↦ condCausalRegression Y_obs X Z μ (X ω) (Z ω) :=
  ProbabilityTheory.condExp_ae_eq_integral_condDistrib' (hZ.prodMk hX) hY

/-- **Continuous / General-Treatment Back-Door Adjustment Formula** (Wasserman, Theorem 16.6):
without requiring atomic treatment events `0 < μ(X ⁻¹' {x})`, for an arbitrary (possibly
continuous) treatment `X : Ω → 𝓧` and potential-outcome process `U : Ω → 𝓤` with jointly
measurable `Φ : 𝓧 → 𝓤 → ℝ` satisfying:
1. causal consistency `Y_obs ω = Φ (X ω) (U ω)`,
2. conditional ignorability `(X ⟂ᵢ[Z] U) μ` via `CondIndepFun`, and
3. positivity `(μ.map Z).prod ν ≪ μ.map (fun ω ↦ (Z ω, X ω))`,
the causal regression satisfies
`𝔼[Y(x)] = ∫ r(x, z) dF_Z(z)` for `ν`-almost every treatment level `x`, where
`r(x, z) = 𝔼[Y_obs | Z = z, X = x]` is `condCausalRegression Y_obs X Z μ x z`. -/
theorem backdoor_adjustment_continuous {Ω 𝓧 𝓩 𝓤 : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace 𝓧] [StandardBorelSpace 𝓧] [Nonempty 𝓧]
    [MeasurableSpace 𝓩]
    [MeasurableSpace 𝓤] [StandardBorelSpace 𝓤] [Nonempty 𝓤]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure 𝓧} [SFinite ν]
    {Y_obs : Ω → ℝ} {X : Ω → 𝓧} {Z : Ω → 𝓩} {U : Ω → 𝓤} {Φ : 𝓧 → 𝓤 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hU : Measurable U)
    (hΦ : Measurable (Function.uncurry Φ))
    (hcons : ∀ ω, Y_obs ω = Φ (X ω) (U ω))
    (hY_int : Integrable Y_obs μ)
    (hpot_int : ∀ x, Integrable (fun ω ↦ Φ x (U ω)) μ)
    (hign : ProbabilityTheory.CondIndepFun (MeasurableSpace.comap Z inferInstance)
      hZ.comap_le X U μ)
    (hpos : (μ.map Z).prod ν ≪ μ.map fun ω ↦ (Z ω, X ω)) :
    ∀ᵐ x ∂ν, causalRegression μ (fun ω x' ↦ Φ x' (U ω)) x =
      ∫ z, condCausalRegression Y_obs X Z μ x z ∂(μ.map Z) := by
  let ZX : Ω → 𝓩 × 𝓧 := fun ω ↦ (Z ω, X ω)
  have hZX : Measurable ZX := hZ.prodMk hX
  let κZX := ProbabilityTheory.condDistrib U ZX μ
  let κZ := ProbabilityTheory.condDistrib U Z μ
  have hign_ae : (fun p ↦ κZX p) =ᵐ[μ.map ZX] fun p ↦ κZ p.1 := by
    have hcd := (ProbabilityTheory.condIndepFun_iff_condDistrib_prod_ae_eq_prodMkRight
      hU hX hZ).1 hign
    filter_upwards [hcd] with p hp
    simpa [κZX, κZ, ZX, ProbabilityTheory.Kernel.prodMkRight_apply] using hp
  have hign_prod : ∀ᵐ p ∂((μ.map Z).prod ν), κZX p = κZ p.1 := hpos hign_ae
  have hcomp_ZXU : (μ.map ZX).compProd κZX = μ.map fun ω ↦ (ZX ω, U ω) :=
    ProbabilityTheory.compProd_map_condDistrib hZX.aemeasurable hU.aemeasurable
  let ΦZX : (𝓩 × 𝓧) × 𝓤 → ℝ := fun q ↦ Φ q.1.2 q.2
  have hΦZX_m : Measurable ΦZX :=
    hΦ.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hΦZX_int : Integrable ΦZX ((μ.map ZX).compProd κZX) := by
    rw [hcomp_ZXU, integrable_map_measure hΦZX_m.aestronglyMeasurable
      (hZX.aemeasurable.prodMk hU.aemeasurable)]
    simpa only [Function.comp_def, ΦZX, ZX, ← hcons] using hY_int
  let rU : 𝓩 × 𝓧 → ℝ := fun p ↦ ∫ u, Φ p.2 u ∂(κZX p)
  have hrU_sm : StronglyMeasurable rU := by
    have h1 : StronglyMeasurable fun q : (𝓩 × 𝓧) × 𝓤 ↦ Φ q.1.2 q.2 := hΦZX_m.stronglyMeasurable
    exact h1.integral_kernel_prod_right' (κ := κZX)
  have hrU_int : Integrable rU (μ.map ZX) := by
    have hnorm := ((Measure.integrable_compProd_iff hΦZX_m.aestronglyMeasurable).1 hΦZX_int).2
    exact hnorm.mono' hrU_sm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ ↦ norm_integral_le_integral_norm _)
  have hobs_int : Integrable (fun p : 𝓩 × 𝓧 ↦ condCausalRegression Y_obs X Z μ p.2 p.1)
      (μ.map ZX) := integrable_condCausalRegression_map hY_int hX hZ
  have hset_eq : ∀ s : Set (𝓩 × 𝓧), MeasurableSet s → μ.map ZX s < ⊤ →
      ∫ p in s, condCausalRegression Y_obs X Z μ p.2 p.1 ∂(μ.map ZX) =
        ∫ p in s, rU p ∂(μ.map ZX) := by
    intro s hs _
    rw [← setIntegral_obsOutcome_eq_condCausalRegression hY_int hX hZ hs]
    have hpre : (fun ω ↦ (ZX ω, U ω)) ⁻¹' (s ×ˢ Set.univ) = ZX ⁻¹' s := by
      ext ω
      simp
    calc ∫ ω in ZX ⁻¹' s, Y_obs ω ∂μ
        = ∫ ω in (fun ω ↦ (ZX ω, U ω)) ⁻¹' (s ×ˢ Set.univ), Φ (X ω) (U ω) ∂μ := by
          simp_rw [hcons, hpre]
      _ = ∫ q in s ×ˢ Set.univ, Φ q.1.2 q.2 ∂(μ.map fun ω ↦ (ZX ω, U ω)) :=
          (setIntegral_map (hs.prod MeasurableSet.univ) hΦZX_m.aestronglyMeasurable
            (hZX.aemeasurable.prodMk hU.aemeasurable)).symm
      _ = ∫ q in s ×ˢ Set.univ, Φ q.1.2 q.2 ∂((μ.map ZX).compProd κZX) := by rw [← hcomp_ZXU]
      _ = ∫ p in s, ∫ u in Set.univ, Φ p.2 u ∂(κZX p) ∂(μ.map ZX) :=
          Measure.setIntegral_compProd hs MeasurableSet.univ hΦZX_int.integrableOn
      _ = ∫ p in s, rU p ∂(μ.map ZX) := by
          simp only [Measure.restrict_univ]
          rfl
  have hr_eq_ae :
      (fun p : 𝓩 × 𝓧 ↦ condCausalRegression Y_obs X Z μ p.2 p.1) =ᵐ[μ.map ZX] rU :=
    MeasureTheory.ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
      (fun _ _ _ ↦ hobs_int.integrableOn) (fun _ _ _ ↦ hrU_int.integrableOn) hset_eq
  have hr_eq_prod : ∀ᵐ p ∂((μ.map Z).prod ν),
      condCausalRegression Y_obs X Z μ p.2 p.1 = ∫ u, Φ p.2 u ∂(κZ p.1) := by
    filter_upwards [hpos hr_eq_ae, hign_prod] with p hp1 hp2
    rw [hp1]
    dsimp only [rU]
    rw [hp2]
  have h_prod_sm :
      StronglyMeasurable fun p : 𝓩 × 𝓧 ↦ ∫ u, Φ p.2 u ∂(κZ p.1) := by
    have h1 : StronglyMeasurable fun q : (𝓩 × 𝓧) × 𝓤 ↦ Φ q.1.2 q.2 := hΦZX_m.stronglyMeasurable
    have h2 := h1.integral_kernel_prod_right' (κ := κZ.prodMkRight 𝓧)
    simpa [ProbabilityTheory.Kernel.prodMkRight_apply] using h2
  have hmeas_set : MeasurableSet {p : 𝓩 × 𝓧 |
      condCausalRegression Y_obs X Z μ p.2 p.1 = ∫ u, Φ p.2 u ∂(κZ p.1)} :=
    measurableSet_eq_fun (stronglyMeasurable_condCausalRegression Y_obs X Z μ).measurable
      h_prod_sm.measurable
  have h_ae_ae : ∀ᵐ x ∂ν, ∀ᵐ z ∂(μ.map Z),
      condCausalRegression Y_obs X Z μ x z = ∫ u, Φ x u ∂(κZ z) :=
    (Measure.ae_ae_comm hmeas_set).1 (Measure.ae_ae_of_ae_prod hr_eq_prod)
  have hcomp_ZU : (μ.map Z).compProd κZ = μ.map fun ω ↦ (Z ω, U ω) :=
    ProbabilityTheory.compProd_map_condDistrib hZ.aemeasurable hU.aemeasurable
  filter_upwards [h_ae_ae] with x hx_ae
  have h_pot_prod : Integrable (fun q : 𝓩 × 𝓤 ↦ Φ x q.2) ((μ.map Z).compProd κZ) := by
    have hΦx_m : Measurable fun q : 𝓩 × 𝓤 ↦ Φ x q.2 :=
      hΦ.comp (measurable_const.prodMk measurable_snd)
    rw [hcomp_ZU, integrable_map_measure hΦx_m.aestronglyMeasurable
      (hZ.aemeasurable.prodMk hU.aemeasurable)]
    exact hpot_int x
  have h_causal_id : causalRegression μ (fun ω x' ↦ Φ x' (U ω)) x =
      ∫ z, ∫ u, Φ x u ∂(κZ z) ∂(μ.map Z) := by
    have hΦx_m : Measurable fun q : 𝓩 × 𝓤 ↦ Φ x q.2 :=
      hΦ.comp (measurable_const.prodMk measurable_snd)
    calc causalRegression μ (fun ω x' ↦ Φ x' (U ω)) x
        = ∫ ω, Φ x (U ω) ∂μ := rfl
      _ = ∫ q, Φ x q.2 ∂(μ.map fun ω ↦ (Z ω, U ω)) :=
          (integral_map (hZ.aemeasurable.prodMk hU.aemeasurable)
            hΦx_m.aestronglyMeasurable).symm
      _ = ∫ q, Φ x q.2 ∂((μ.map Z).compProd κZ) := by rw [← hcomp_ZU]
      _ = ∫ z, ∫ u, Φ x u ∂(κZ z) ∂(μ.map Z) := Measure.integral_compProd h_pot_prod
  rw [h_causal_id]
  exact (integral_congr_ae hx_ae).symm

/-- **Back-Door Adjustment Formula via Arbitrary Measurable Conditional-Expectation Version**
(Wasserman, Theorem 16.6): if `r : 𝓧 → 𝓩 → ℝ` is jointly measurable and satisfies
`𝔼[Y_obs | X, Z] =ᵐ[μ] fun ω ↦ r (X ω) (Z ω)`, then
`𝔼[Y(x)] = ∫ r(x, z) dF_Z(z)` for `ν`-almost every `x`. -/
theorem backdoor_adjustment_continuous_of_condExp {Ω 𝓧 𝓩 𝓤 : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace 𝓧] [StandardBorelSpace 𝓧] [Nonempty 𝓧]
    [MeasurableSpace 𝓩]
    [MeasurableSpace 𝓤] [StandardBorelSpace 𝓤] [Nonempty 𝓤]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure 𝓧} [SFinite ν]
    {Y_obs : Ω → ℝ} {X : Ω → 𝓧} {Z : Ω → 𝓩} {U : Ω → 𝓤} {Φ : 𝓧 → 𝓤 → ℝ}
    {r : 𝓧 → 𝓩 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hU : Measurable U)
    (hΦ : Measurable (Function.uncurry Φ)) (hr_m : Measurable (Function.uncurry r))
    (hcons : ∀ ω, Y_obs ω = Φ (X ω) (U ω))
    (hY_int : Integrable Y_obs μ)
    (hpot_int : ∀ x, Integrable (fun ω ↦ Φ x (U ω)) μ)
    (hr_cond : μ[Y_obs | MeasurableSpace.comap (fun ω ↦ (Z ω, X ω)) inferInstance] =ᵐ[μ]
      fun ω ↦ r (X ω) (Z ω))
    (hign : ProbabilityTheory.CondIndepFun (MeasurableSpace.comap Z inferInstance)
      hZ.comap_le X U μ)
    (hpos : (μ.map Z).prod ν ≪ μ.map fun ω ↦ (Z ω, X ω)) :
    ∀ᵐ x ∂ν, causalRegression μ (fun ω x' ↦ Φ x' (U ω)) x =
      ∫ z, r x z ∂(μ.map Z) := by
  have hce := (condExp_obsOutcome_eq_condCausalRegression hY_int hX hZ).symm.trans hr_cond
  have hr_sw_m : Measurable fun p : 𝓩 × 𝓧 ↦ r p.2 p.1 :=
    hr_m.comp (measurable_snd.prodMk measurable_fst)
  have h_ae_ZX : (fun p : 𝓩 × 𝓧 ↦ condCausalRegression Y_obs X Z μ p.2 p.1) =ᵐ[
      μ.map fun ω ↦ (Z ω, X ω)] fun p : 𝓩 × 𝓧 ↦ r p.2 p.1 := by
    have hm_set : MeasurableSet {p : 𝓩 × 𝓧 |
        condCausalRegression Y_obs X Z μ p.2 p.1 = r p.2 p.1} :=
      measurableSet_eq_fun (stronglyMeasurable_condCausalRegression Y_obs X Z μ).measurable
        hr_sw_m
    exact (ae_map_iff (hZ.prodMk hX).aemeasurable hm_set).2 hce
  have hmeas_eq : MeasurableSet {p : 𝓩 × 𝓧 |
      condCausalRegression Y_obs X Z μ p.2 p.1 = r p.2 p.1} :=
    measurableSet_eq_fun (stronglyMeasurable_condCausalRegression Y_obs X Z μ).measurable hr_sw_m
  have h_ae_ae : ∀ᵐ x ∂ν, ∀ᵐ z ∂(μ.map Z),
      condCausalRegression Y_obs X Z μ x z = r x z :=
    (Measure.ae_ae_comm hmeas_eq).1 (Measure.ae_ae_of_ae_prod (hpos h_ae_ZX))
  have hbase := backdoor_adjustment_continuous hX hZ hU hΦ hcons hY_int hpot_int hign hpos
  filter_upwards [hbase, h_ae_ae] with x hx_base hx_r
  rw [hx_base]
  exact integral_congr_ae hx_r

/-- **Positive-Density Specialization of Continuous Back-Door Adjustment**
(Wasserman, Theorem 16.6): when the joint law of `(Z, X)` has a strictly positive density `p`
with respect to `(μ.map Z).prod ν`, positivity `(μ.map Z).prod ν ≪ μ.map (Z, X)` holds
automatically, yielding `𝔼[Y(x)] = ∫ condCausalRegression Y_obs X Z μ x z dF_Z(z)` for `ν`-a.e.
`x`. -/
theorem backdoor_adjustment_continuous_of_pos_density {Ω 𝓧 𝓩 𝓤 : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace 𝓧] [StandardBorelSpace 𝓧] [Nonempty 𝓧]
    [MeasurableSpace 𝓩]
    [MeasurableSpace 𝓤] [StandardBorelSpace 𝓤] [Nonempty 𝓤]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure 𝓧} [SFinite ν]
    {Y_obs : Ω → ℝ} {X : Ω → 𝓧} {Z : Ω → 𝓩} {U : Ω → 𝓤} {Φ : 𝓧 → 𝓤 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hU : Measurable U)
    (hΦ : Measurable (Function.uncurry Φ))
    (hcons : ∀ ω, Y_obs ω = Φ (X ω) (U ω))
    (hY_int : Integrable Y_obs μ)
    (hpot_int : ∀ x, Integrable (fun ω ↦ Φ x (U ω)) μ)
    (hign : ProbabilityTheory.CondIndepFun (MeasurableSpace.comap Z inferInstance)
      hZ.comap_le X U μ)
    {p : 𝓩 × 𝓧 → ℝ≥0∞} (hp_m : Measurable p)
    (hdens : μ.map (fun ω ↦ (Z ω, X ω)) = ((μ.map Z).prod ν).withDensity p)
    (hp_pos : ∀ᵐ q ∂((μ.map Z).prod ν), 0 < p q) :
    ∀ᵐ x ∂ν, causalRegression μ (fun ω x' ↦ Φ x' (U ω)) x =
      ∫ z, condCausalRegression Y_obs X Z μ x z ∂(μ.map Z) := by
  have hpos : (μ.map Z).prod ν ≪ μ.map fun ω ↦ (Z ω, X ω) := by
    refine Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_
    rw [hdens, MeasureTheory.withDensity_apply _ hs] at h0
    have hzero := (MeasureTheory.setLIntegral_eq_zero_iff hs hp_m).1 h0
    have hsub : s ⊆ {q | ¬ (0 < p q ∧ (q ∈ s → p q = 0))} :=
      fun q hqs ⟨h1, h2⟩ ↦ h1.ne' (h2 hqs)
    exact measure_mono_null hsub (ae_iff.1 (hp_pos.and hzero))
  exact backdoor_adjustment_continuous hX hZ hU hΦ hcons hY_int hpot_int hign hpos

/-- **Pointwise Everywhere Continuous Back-Door Adjustment** (Wasserman, Theorem 16.6):
when `𝓧` is a topological space, `ν.IsOpenPosMeasure`, and both `causalRegression` and
`x ↦ ∫ z, condCausalRegression Y_obs X Z μ x z ∂(μ.map Z)` are continuous, the back-door
formula holds for every `x : 𝓧`. -/
theorem backdoor_adjustment_continuous_everywhere {Ω 𝓧 𝓩 𝓤 : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [TopologicalSpace 𝓧] [MeasurableSpace 𝓧] [StandardBorelSpace 𝓧] [Nonempty 𝓧]
    [MeasurableSpace 𝓩]
    [MeasurableSpace 𝓤] [StandardBorelSpace 𝓤] [Nonempty 𝓤]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure 𝓧} [SFinite ν]
    [ν.IsOpenPosMeasure]
    {Y_obs : Ω → ℝ} {X : Ω → 𝓧} {Z : Ω → 𝓩} {U : Ω → 𝓤} {Φ : 𝓧 → 𝓤 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hU : Measurable U)
    (hΦ : Measurable (Function.uncurry Φ))
    (hcons : ∀ ω, Y_obs ω = Φ (X ω) (U ω))
    (hY_int : Integrable Y_obs μ)
    (hpot_int : ∀ x, Integrable (fun ω ↦ Φ x (U ω)) μ)
    (hign : ProbabilityTheory.CondIndepFun (MeasurableSpace.comap Z inferInstance)
      hZ.comap_le X U μ)
    (hpos : (μ.map Z).prod ν ≪ μ.map fun ω ↦ (Z ω, X ω))
    (hc1 : Continuous fun x ↦ causalRegression μ (fun ω x' ↦ Φ x' (U ω)) x)
    (hc2 : Continuous fun x ↦ ∫ z, condCausalRegression Y_obs X Z μ x z ∂(μ.map Z)) :
    ∀ x : 𝓧, causalRegression μ (fun ω x' ↦ Φ x' (U ω)) x =
      ∫ z, condCausalRegression Y_obs X Z μ x z ∂(μ.map Z) := by
  have hae := backdoor_adjustment_continuous hX hZ hU hΦ hcons hY_int hpot_int hign hpos
  exact congrFun ((Continuous.ae_eq_iff_eq ν hc1 hc2).1 hae)

end ContinuousTreatmentBackdoor

end AllOfStatistics.Ch16
