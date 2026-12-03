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

end AllOfStatistics.Ch16
