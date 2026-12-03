/-
Copyright (c) 2026 All of Statistics Formalization Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: All of Statistics Formalization Contributors
-/
module

public import TauCeti.Statistics.MissingData.AugmentedIPW
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Independence.Integration

/-!
# Chapter 16: Causal Inference

Formalization of potential outcomes, causal consistency, randomization identifying the
average treatment effect (ATE), and doubly robust augmented inverse probability weighting
(AIPW) from Chapter 16 of Larry Wasserman's *All of Statistics*.

## Main definitions

* `AllOfStatistics.Ch16.obsOutcome`: the observed outcome under causal consistency,
  `Y_obs = A Y₁ + (1 - A) Y₀`.
* `AllOfStatistics.Ch16.ate`: the average treatment effect `𝔼[Y₁] - 𝔼[Y₀]`.

## Main results

* `AllOfStatistics.Ch16.cond_exp_eq_exp_of_indep`: conditioning on an independent Boolean
  treatment indicator preserves expectations.
* `AllOfStatistics.Ch16.ate_eq_diff_cond_exp_of_indep`: **Randomization Eliminates
  Confounding** (Wasserman, Theorem 16.3) — when `A` is independent of `(Y₀, Y₁)`,
  `𝔼[Y | A = 1] - 𝔼[Y | A = 0] = 𝔼[Y₁] - 𝔼[Y₀]`.
* `AllOfStatistics.Ch16.aipw_double_robustness_bridge` and
  `AllOfStatistics.Ch16.aipw_causal_mean_eq`: bridges `TauCeti.integral_aipwScore_eq` to
  observational causal inference on `(Ω, μ)`.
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

end AllOfStatistics.Ch16
