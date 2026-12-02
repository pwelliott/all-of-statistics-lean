/-
Copyright (c) 2026 All of Statistics Formalization Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: All of Statistics Formalization Contributors
-/
module

public import TauCeti.Statistics.Learning.Risk.RegressionFunction
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Chapter 22: Classification

Formalization of binary classification risk and Bayes classifier optimality from Chapter 22
of Larry Wasserman's *All of Statistics*.

## Main definitions

* `AllOfStatistics.Ch22.classRisk`: the 0–1 classification risk `P(h(X) ≠ Y)`.
* `AllOfStatistics.Ch22.bayesClassifier`: the Bayes classifier `1{η(x) ≥ 1/2}`.

## Main results

* `AllOfStatistics.Ch22.measurable_bayesClassifier`: measurability of the Bayes classifier
  induced by a regression function.
* `AllOfStatistics.Ch22.classRisk_eq_integral`: evaluation of classification risk via the
  feature marginal and regression function `η`.
* `AllOfStatistics.Ch22.classRisk_bayesClassifier_le`: **Bayes Classifier Optimality**
  (Wasserman, Theorem 22.1) — the Bayes classifier minimizes 0–1 classification risk among
  all measurable classifiers.
-/

@[expose] public section

open MeasureTheory Set

namespace AllOfStatistics.Ch22

/-- The **0–1 classification risk** `P(h(X) ≠ Y)` of a classifier `h : X → Bool` under a
joint measure `P : Measure (X × Bool)` (Wasserman, Chapter 22). -/
noncomputable def classRisk {X : Type*} [MeasurableSpace X] (P : Measure (X × Bool))
    (h : X → Bool) : ℝ :=
  P.real {p : X × Bool | h p.1 ≠ p.2}

/-- The **Bayes classifier** `h*(x) = 1{η(x) ≥ 1/2}` associated with a regression function
`η : X → ℝ` (Wasserman, Definition 22.2 / Theorem 22.1). -/
noncomputable def bayesClassifier {X : Type*} (η : X → ℝ) (x : X) : Bool :=
  decide (1 / 2 ≤ η x)

/-- The Bayes classifier associated with a measurable regression function is measurable. -/
theorem measurable_bayesClassifier {X : Type*} [MeasurableSpace X] {η : X → ℝ}
    (hη : Measurable η) : Measurable (bayesClassifier η) := by
  have heq : bayesClassifier η = fun x ↦ if (1 / 2 : ℝ) ≤ η x then true else false := by
    ext x
    simp [bayesClassifier]
  rw [heq]
  exact Measurable.ite (hη measurableSet_Ici) measurable_const measurable_const

private theorem integrable_riskIntegrand {X : Type*} [MeasurableSpace X]
    (P : Measure (X × Bool)) [IsFiniteMeasure P] {η : X → ℝ}
    (hη : TauCeti.IsRegressionFunction P η) {h : X → Bool} (hm : Measurable h) :
    Integrable (fun x ↦ if h x then 1 - η x else η x) (P.map Prod.fst) := by
  have hm_ite : Measurable (fun x ↦ if h x then 1 - η x else η x) :=
    Measurable.ite (hm (measurableSet_singleton true)) (measurable_const.sub hη.measurable)
      hη.measurable
  refine (integrable_const (1 : ℝ)).mono' hm_ite.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  have h01 := hη.mem_Icc x
  rw [Real.norm_eq_abs, abs_le]
  split_ifs <;> constructor <;> linarith [h01.1, h01.2]

/-- Evaluation of the 0–1 classification risk on the feature marginal `P.map Prod.fst` via
a regression function `η` (Wasserman, Chapter 22). -/
theorem classRisk_eq_integral {X : Type*} [MeasurableSpace X] (P : Measure (X × Bool))
    [IsFiniteMeasure P] {η : X → ℝ} (hη : TauCeti.IsRegressionFunction P η)
    {h : X → Bool} (hm : Measurable h) :
    classRisk P h = ∫ x, (if h x then 1 - η x else η x) ∂(P.map Prod.fst) := by
  have hfalse : MeasurableSet {x : X | h x = false} := hm (measurableSet_singleton false)
  have htrue : MeasurableSet {x : X | h x = true} := hm (measurableSet_singleton true)
  have hcompl : {x : X | h x = false} = {x : X | h x = true}ᶜ := by
    ext x
    cases h x <;> simp
  have hdecomp : {p : X × Bool | h p.1 ≠ p.2} =
      ({x : X | h x = false} ×ˢ {true}) ∪ ({x : X | h x = true} ×ˢ {false}) := by
    ext ⟨x, b⟩
    cases b <;> cases h x <;> simp
  have hdisj : Disjoint ({x : X | h x = false} ×ˢ ({true} : Set Bool))
      ({x : X | h x = true} ×ˢ {false}) :=
    Set.disjoint_left.mpr fun ⟨x, b⟩ h1 h2 ↦ by simp_all
  have h_int := integrable_riskIntegrand P hη hm
  have h_eq1 : ∫ x in {x : X | h x = false}, η x ∂(P.map Prod.fst) =
      ∫ x in {x : X | h x = true}ᶜ, (if h x then 1 - η x else η x) ∂(P.map Prod.fst) := by
    rw [← hcompl]
    refine setIntegral_congr_fun hfalse fun x hx ↦ ?_
    simp [Set.mem_ofPred_eq.mp hx]
  have h_eq2 : ∫ x in {x : X | h x = true}, (1 - η x) ∂(P.map Prod.fst) =
      ∫ x in {x : X | h x = true}, (if h x then 1 - η x else η x) ∂(P.map Prod.fst) := by
    refine setIntegral_congr_fun htrue fun x hx ↦ ?_
    simp [Set.mem_ofPred_eq.mp hx]
  rw [classRisk, hdecomp,
    measureReal_union hdisj (htrue.prod (measurableSet_singleton false)),
    hη.measureReal_prod_true hfalse, hη.measureReal_prod_false htrue,
    h_eq1, h_eq2, add_comm, integral_add_compl htrue h_int]

/-- The Bayes risk equals `∫ min(η(x), 1 - η(x)) dP_X`. -/
theorem classRisk_bayesClassifier_eq_integral_min {X : Type*} [MeasurableSpace X]
    (P : Measure (X × Bool)) [IsFiniteMeasure P] {η : X → ℝ}
    (hη : TauCeti.IsRegressionFunction P η) :
    classRisk P (bayesClassifier η) = ∫ x, min (η x) (1 - η x) ∂(P.map Prod.fst) := by
  rw [classRisk_eq_integral P hη (measurable_bayesClassifier hη.measurable)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [bayesClassifier, decide_eq_true_eq, min_def]
  split_ifs <;> linarith

/-- **Bayes Classifier Optimality** (Wasserman, Theorem 22.1):
For any finite joint measure `P` on `X × Bool`, regression function `η` for `P`, and measurable
classifier `h : X → Bool`, the Bayes classifier `bayesClassifier η` achieves minimal 0–1
classification risk: `classRisk P (bayesClassifier η) ≤ classRisk P h`. -/
theorem classRisk_bayesClassifier_le {X : Type*} [MeasurableSpace X]
    (P : Measure (X × Bool)) [IsFiniteMeasure P] {η : X → ℝ}
    (hη : TauCeti.IsRegressionFunction P η) {h : X → Bool} (hm : Measurable h) :
    classRisk P (bayesClassifier η) ≤ classRisk P h := by
  have hb_meas := measurable_bayesClassifier hη.measurable
  rw [classRisk_eq_integral P hη hb_meas, classRisk_eq_integral P hη hm]
  refine integral_mono (integrable_riskIntegrand P hη hb_meas)
    (integrable_riskIntegrand P hη hm) fun x ↦ ?_
  simp only [bayesClassifier, decide_eq_true_eq]
  split_ifs <;> linarith

end AllOfStatistics.Ch22
