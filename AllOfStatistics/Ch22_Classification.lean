/-
Copyright (c) 2026 All of Statistics Formalization Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: All of Statistics Formalization Contributors
-/
module

public import TauCeti.Statistics.Learning.Risk.RegressionFunction
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Distributions.Gaussian.Multivariate
public import AllOfStatistics.Ch04_Inequalities
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SetFamily.Shatter
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.HasLaw
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Convex.Radon
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Geometry.Convex.Cone.Farkas

/-!
# Chapter 22: Classification

Formalization of binary and multiclass classification risk, Bayes classifier optimality, QDA/LDA,
VC generalization theory (countable, outer-measure symmetrization, sample-separable classes, set
systems, and `ℝ^d` affine halfspaces), and hard-margin SVM duality from Chapter 22 of Larry
Wasserman's *All of Statistics*.

## Main definitions

* `AllOfStatistics.Ch22.classRisk`: the 0–1 classification risk `P(h(X) ≠ Y)`.
* `AllOfStatistics.Ch22.bayesClassifier`: the Bayes classifier `1{η(x) ≥ 1/2}`.
* `AllOfStatistics.Ch22.HasCountableSampleApproximant`: sample-separability condition allowing
  VC uniform convergence beyond countable classes.
* `AllOfStatistics.Ch22.empiricalSetProb`, `AllOfStatistics.Ch22.HasCountableSetApproximant`:
  empirical event frequencies and set-system sample-separability.
* `AllOfStatistics.Ch22.linearHalfspaceClassifier`,
  `AllOfStatistics.Ch22.linearHalfspaceClassifiers`,
  `AllOfStatistics.Ch22.euclideanHalfspaceClassifier`,
  `AllOfStatistics.Ch22.euclideanHalfspaceClassifiers`:
  the uncountable classes of affine halfspace classifiers in `ℝ^d` and
  `EuclideanSpace ℝ (Fin d)`.
* `AllOfStatistics.Ch22.svmHyperplane`, `AllOfStatistics.Ch22.StrictlySeparates`,
  `AllOfStatistics.Ch22.svmGeometricMargin`: hyperplane set, strict separation, and geometric
  margin for hard-margin support vector machines.

## Main results

* `AllOfStatistics.Ch22.measurable_bayesClassifier`: measurability of the Bayes classifier
  induced by a regression function.
* `AllOfStatistics.Ch22.classRisk_eq_integral`: evaluation of classification risk via the
  feature marginal and regression function `η`.
* `AllOfStatistics.Ch22.classRisk_bayesClassifier_le`: **Bayes Classifier Optimality**
  (Wasserman, Theorem 22.5) — the Bayes classifier minimizes 0–1 classification risk among
  all measurable classifiers.
* `AllOfStatistics.Ch22.vc_symmetrization_outer`,
  `AllOfStatistics.Ch22.vc_inequality_of_measurable_ghost`: outer-measure symmetrization without
  single-sample or ghost measurability assumptions.
* `AllOfStatistics.Ch22.vc_inequality_of_separable`,
  `AllOfStatistics.Ch22.vc_inequality_iSup_of_separable`,
  `AllOfStatistics.Ch22.vc_inequality_setSystem_of_separable`,
  `AllOfStatistics.Ch22.vc_inequality_setSystem_iSup_of_separable`,
  `AllOfStatistics.Ch22.vc_inequality_setSystem_of_vcDim`,
  `AllOfStatistics.Ch22.linearHalfspaces_vc_inequality_setSystem`: **VC Inequality**
  (Wasserman, Theorem 22.18) for sample-separable classifier classes, set systems, and
  `linearHalfspaces d`.
* `AllOfStatistics.Ch22.vc_generalization_bound_of_separable`,
  `AllOfStatistics.Ch22.linearHalfspaceClassifiers_vc_generalization_bound`,
  `AllOfStatistics.Ch22.euclideanHalfspaceClassifiers_vc_generalization_bound`: **VC
  Generalization Bound** (Wasserman, Theorem 22.19) for sample-separable classes and all
  halfspaces in `ℝ^d` and `EuclideanSpace ℝ (Fin d)`.
* `AllOfStatistics.Ch22.exists_unique_maxGeometricMargin_hyperplane`: **Maximum-Margin
  Separating Hyperplane** (Wasserman, Theorem 22.28) — point-to-hyperplane distance formula,
  bidirectional equivalence between maximizing geometric margin and solving the margin-1 QP, and
  existence/uniqueness up to positive scaling.
* `AllOfStatistics.Ch22.svm_dual_maximizer_recovers_maxGeometricMargin`: **SVM Dual Expansion**
  (Wasserman, Theorem 22.29) — universal primal weight, support-vector bias, and geometric
  max-margin recovery from *any* dual-feasible maximizer.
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
`η : X → ℝ` (Wasserman, Definition 22.4 / Theorem 22.5). -/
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

/-- **Bayes Classifier Optimality** (Wasserman, Theorem 22.5):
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

section EmpiricalRisk

open MeasureTheory ProbabilityTheory

/-- Zero-one classification loss `𝟙(h(x) ≠ y)` on `X × Bool`. -/
def classLoss {X : Type*} (h : X → Bool) (p : X × Bool) : ℝ :=
  if h p.1 ≠ p.2 then 1 else 0

@[fun_prop]
lemma measurable_classLoss {X : Type*} [MeasurableSpace X] {h : X → Bool}
    (hh : Measurable h) : Measurable (classLoss h) := by
  have heq : classLoss h =
      fun p : X × Bool ↦ if (h p.1 = true ↔ p.2 = true) then (0 : ℝ) else 1 := by
    ext ⟨x, y⟩
    by_cases hx : h x <;> by_cases hy : y <;> simp [classLoss, hx, hy]
  rw [heq]
  have hm : MeasurableSet {p : X × Bool | h p.1 = true ↔ p.2 = true} := by
    have h1 : MeasurableSet {p : X × Bool | h p.1 = true} :=
      (hh (MeasurableSet.singleton true)).preimage measurable_fst
    have h2 : MeasurableSet {p : X × Bool | p.2 = true} :=
      (MeasurableSet.singleton true).preimage measurable_snd
    have hset : {p : X × Bool | h p.1 = true ↔ p.2 = true} =
        ({p | h p.1 = true} ∩ {p | p.2 = true}) ∪
          ({p | h p.1 = true}ᶜ ∩ {p | p.2 = true}ᶜ) := by
      ext p
      simp [iff_iff_and_or_not_and_not]
    rw [hset]
    exact (h1.inter h2).union (h1.compl.inter h2.compl)
  exact Measurable.ite hm measurable_const measurable_const

/-- Expected zero-one loss equals classification risk `classRisk P h` (Theorem 22.3 setup). -/
lemma integral_classLoss_eq_classRisk {X : Type*} [MeasurableSpace X]
    (P : Measure (X × Bool)) [IsFiniteMeasure P] {h : X → Bool} (hh : Measurable h) :
    ∫ p, classLoss h p ∂P = classRisk P h := by
  have heq : classLoss h = Set.indicator {p : X × Bool | h p.1 ≠ p.2} (fun _ ↦ (1 : ℝ)) := by
    ext p
    by_cases hp : h p.1 ≠ p.2
    · simp [classLoss, hp]
    · simp [classLoss, hp]
  have hm : MeasurableSet {p : X × Bool | h p.1 ≠ p.2} := by
    have hset : {p : X × Bool | h p.1 ≠ p.2} =
        (({p : X × Bool | h p.1 = true} ∩ {p : X × Bool | p.2 = false}) ∪
          ({p : X × Bool | h p.1 = false} ∩ {p : X × Bool | p.2 = true})) := by
      ext ⟨x, y⟩
      cases h x <;> cases y <;> simp
    rw [hset]
    exact (((hh (MeasurableSet.singleton true)).preimage measurable_fst).inter
      ((MeasurableSet.singleton false).preimage measurable_snd)).union
      (((hh (MeasurableSet.singleton false)).preimage measurable_fst).inter
      ((MeasurableSet.singleton true).preimage measurable_snd))
  rw [heq, integral_indicator hm, setIntegral_const, smul_eq_mul, mul_one, classRisk]

/-- **Empirical Classification Error Rate** (Wasserman, eq. 22.3):
`L̂ₙ(h) = n⁻¹ ∑_{i=1}^n 𝟙(h(Xᵢ) ≠ Yᵢ)`. -/
noncomputable def empiricalClassRisk {Ω X : Type*} {n : ℕ}
    (S : Fin n → Ω → X × Bool) (h : X → Bool) (ω : Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, classLoss h (S i ω)

/-- **Unbiasedness of Empirical Classification Risk** (Wasserman, eq. 22.3):
For i.i.d. (or identically distributed) sample points `Sᵢ ~ P` with `0 < n` and any
measurable classifier `h : X → Bool`, `𝔼[L̂ₙ(h)] = L(h)`. -/
theorem integral_empiricalClassRisk_eq_classRisk {Ω X : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] {μ : Measure Ω} {P : Measure (X × Bool)}
    [IsFiniteMeasure P] {n : ℕ} (hn : 0 < n) {S : Fin n → Ω → X × Bool}
    (hS : ∀ i, HasLaw (S i) P μ) {h : X → Bool} (hh : Measurable h) :
    ∫ ω, empiricalClassRisk S h ω ∂μ = classRisk P h := by
  have hint_i (i : Fin n) : Integrable (fun ω ↦ classLoss h (S i ω)) μ := by
    have hintP : Integrable (classLoss h) P := by
      refine Integrable.of_bound (measurable_classLoss hh).aestronglyMeasurable 1 ?_
      refine ae_of_all _ fun p ↦ ?_
      by_cases hp : h p.1 ≠ p.2 <;> simp [classLoss, hp]
    rw [← (hS i).map_eq] at hintP
    exact (integrable_map_measure (measurable_classLoss hh).aestronglyMeasurable
      (hS i).aemeasurable).mp hintP
  have hsum :
      ∫ ω, (∑ i : Fin n, classLoss h (S i ω)) ∂μ =
        ∑ i : Fin n, ∫ ω, classLoss h (S i ω) ∂μ :=
    integral_finsetSum Finset.univ fun i _ ↦ hint_i i
  unfold empiricalClassRisk
  rw [integral_const_mul, hsum]
  have hterm (i : Fin n) : ∫ ω, classLoss h (S i ω) ∂μ = classRisk P h := by
    calc ∫ ω, classLoss h (S i ω) ∂μ
        = ∫ p, classLoss h p ∂(μ.map (S i)) :=
          (integral_map (hS i).aemeasurable
            (measurable_classLoss hh).aestronglyMeasurable).symm
      _ = ∫ p, classLoss h p ∂P := by rw [(hS i).map_eq]
      _ = classRisk P h := integral_classLoss_eq_classRisk P hh
  simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [← mul_assoc, inv_mul_cancel₀ hn', one_mul]

/-- Product-measure form of unbiasedness of empirical classification risk (eq. 22.3). -/
theorem integral_empiricalClassRisk_pi {X : Type*} [MeasurableSpace X]
    (P : Measure (X × Bool)) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {h : X → Bool} (hh : Measurable h) :
    ∫ z : Fin n → X × Bool, empiricalClassRisk (fun i z ↦ z i) h z
      ∂(Measure.pi fun _ ↦ P) = classRisk P h :=
  integral_empiricalClassRisk_eq_classRisk hn
    (fun i ↦ ⟨measurable_pi_apply i |>.aemeasurable,
      (measurePreserving_eval (fun _ : Fin n ↦ P) i).map_eq⟩)
    hh

end EmpiricalRisk

section MulticlassBayes

open MeasureTheory

/-- **Multiclass Classification Risk** (Wasserman, Section 22.2 / Theorem 22.6):
`L(h) = P(h(X) ≠ Y)` for finitely many classes `κ`. -/
noncomputable def multiclassRisk {X κ : Type*} [MeasurableSpace X] [MeasurableSpace κ]
    (P : Measure (X × κ)) (h : X → κ) : ℝ :=
  P.real {p : X × κ | h p.1 ≠ p.2}

/-- Regular conditional class probability family `η x k = P(Y = k | X = x)` on `X × κ`. -/
structure IsMulticlassCondProb {X κ : Type*} [MeasurableSpace X] [MeasurableSpace κ]
    [Fintype κ] (P : Measure (X × κ)) (η : X → κ → ℝ) : Prop where
  measurable : ∀ k, Measurable (fun x ↦ η x k)
  nonneg : ∀ x k, 0 ≤ η x k
  sum_one : ∀ x, ∑ k : κ, η x k = 1
  disintegrate : ∀ {A : Set X} (k : κ), MeasurableSet A →
    P.real (A ×ˢ ({k} : Set κ)) = ∫ x in A, η x k ∂(P.map Prod.fst)

noncomputable def argMaxFin : ∀ {m : ℕ}, 0 < m → (Fin m → ℝ) → Fin m
  | 1, _, _ => 0
  | m + 2, _, f =>
    let j := argMaxFin (Nat.succ_pos m) (fun i ↦ f i.castSucc)
    if f j.castSucc < f (Fin.last (m + 1)) then Fin.last (m + 1) else j.castSucc

private lemma le_argMaxFin :
    ∀ {m : ℕ} (hm : 0 < m) (f : Fin m → ℝ) (i : Fin m), f i ≤ f (argMaxFin hm f)
  | 0, hm, _, _ => absurd hm (Nat.lt_irrefl 0)
  | 1, _, f, i => by
    rw [Fin.eq_zero i]
    simp [argMaxFin]
  | m + 2, _, f, i => by
    dsimp only [argMaxFin]
    refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
    · split_ifs with hlt
      · exact le_rfl
      · exact not_lt.mp hlt
    · have ih := le_argMaxFin (Nat.succ_pos m) (fun j ↦ f j.castSucc) i₀
      split_ifs with hlt
      · exact ih.trans hlt.le
      · exact ih

private lemma measurable_argMaxFin {X : Type*} [MeasurableSpace X] :
    ∀ {m : ℕ} (hm : 0 < m) {f : X → Fin m → ℝ},
      (∀ i, Measurable (fun x ↦ f x i)) → Measurable (fun x ↦ argMaxFin hm (f x))
  | 0, hm, _, _ => absurd hm (Nat.lt_irrefl 0)
  | 1, _, _, _ => by
    simp only [argMaxFin]
    exact measurable_const
  | m + 2, _, f, hf => by
    let g : X → Fin (m + 1) :=
      fun x ↦ argMaxFin (Nat.succ_pos m) (fun i ↦ f x i.castSucc)
    have hg : Measurable g := measurable_argMaxFin (Nat.succ_pos m) (fun i ↦ hf i.castSucc)
    have hval : Measurable (fun x ↦ f x (g x).castSucc) := by
      have heq : (fun x ↦ f x (g x).castSucc) =
          fun x ↦ ∑ i : Fin (m + 1), if g x = i then f x i.castSucc else 0 := by
        ext x
        simp
      rw [heq]
      refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
      refine Measurable.ite (hg (MeasurableSet.singleton (i : Fin (m + 1)))) (hf i.castSucc)
        measurable_const
    refine Measurable.ite (measurableSet_lt hval (hf (Fin.last (m + 1)))) measurable_const ?_
    exact (measurable_of_countable (Fin.castSucc : Fin (m + 1) → Fin (m + 2))).comp hg

/-- **Multiclass Bayes Classifier** (Wasserman, Theorem 22.6):
`h*(x) = argmax_{k ∈ κ} η(x, k)` (breaking ties deterministically by enumeration index). -/
noncomputable def multiclassBayesClassifier {X κ : Type*} [Fintype κ] [Nonempty κ]
    (η : X → κ → ℝ) (x : X) : κ :=
  let e := Fintype.equivFin κ
  e.symm (argMaxFin Fintype.card_pos (fun i ↦ η x (e.symm i)))

lemma le_multiclassBayesClassifier {X κ : Type*} [Fintype κ] [Nonempty κ]
    (η : X → κ → ℝ) (x : X) (k : κ) :
    η x k ≤ η x (multiclassBayesClassifier η x) := by
  let e := Fintype.equivFin κ
  simpa [multiclassBayesClassifier] using
    le_argMaxFin Fintype.card_pos (fun i ↦ η x (e.symm i)) (e k)

@[fun_prop]
lemma measurable_multiclassBayesClassifier {X κ : Type*}
    [MeasurableSpace X] [MeasurableSpace κ] [Fintype κ] [Nonempty κ]
    [DiscreteMeasurableSpace κ] {η : X → κ → ℝ}
    (hη : ∀ k, Measurable (fun x ↦ η x k)) :
    Measurable (multiclassBayesClassifier η) := by
  let e := Fintype.equivFin κ
  exact (measurable_of_countable e.symm).comp
    (measurable_argMaxFin Fintype.card_pos (fun i ↦ hη (e.symm i)))

/-- Multiclass risk representation via conditional class probabilities (Theorem 22.6). -/
theorem multiclassRisk_eq_integral {X κ : Type*}
    [MeasurableSpace X] [MeasurableSpace κ] [Fintype κ] [DiscreteMeasurableSpace κ]
    (P : Measure (X × κ)) [IsProbabilityMeasure P] {η : X → κ → ℝ}
    (hη : IsMulticlassCondProb P η) {h : X → κ} (hh : Measurable h) :
    multiclassRisk P h = ∫ x, (1 - η x (h x)) ∂(P.map Prod.fst) := by
  classical
  let Px := P.map Prod.fst
  have hpart : {p : X × κ | h p.1 ≠ p.2} =
      ⋃ k ∈ (Finset.univ : Finset κ), ({x : X | h x ≠ k} ×ˢ ({k} : Set κ)) := by
    ext ⟨x, y⟩
    simp [Set.mem_prod, eq_comm]
  have hdisj : ((Finset.univ : Finset κ) : Set κ).PairwiseDisjoint
      (fun k ↦ {x : X | h x ≠ k} ×ˢ ({k} : Set κ)) := by
    intro k _ j _ hkj
    rw [Function.onFun, Set.disjoint_left]
    rintro ⟨x, y⟩ ⟨_, hyk⟩ ⟨_, hyj⟩
    exact hkj (hyk.symm.trans hyj)
  have hmeas_ne (k : κ) : MeasurableSet {x : X | h x ≠ k} :=
    (hh (MeasurableSet.singleton k)).compl
  have hmeas_set (k : κ) : MeasurableSet ({x : X | h x ≠ k} ×ˢ ({k} : Set κ)) :=
    (hmeas_ne k).prod (MeasurableSet.singleton k)
  have hunion : P.real {p : X × κ | h p.1 ≠ p.2} =
      ∑ k : κ, P.real ({x : X | h x ≠ k} ×ˢ ({k} : Set κ)) := by
    rw [hpart]
    exact measureReal_biUnion_finset hdisj (fun k _ ↦ hmeas_set k)
  have hterm (k : κ) : P.real ({x : X | h x ≠ k} ×ˢ ({k} : Set κ)) =
      ∫ x, ({x : X | h x ≠ k}.indicator (fun x ↦ η x k) x) ∂Px := by
    rw [hη.disintegrate k (hmeas_ne k), ← integral_indicator (hmeas_ne k)]
  have hint (k : κ) :
      Integrable ({x : X | h x ≠ k}.indicator (fun x ↦ η x k)) Px := by
    have hη_int : Integrable (fun x ↦ η x k) Px := by
      refine Integrable.of_bound (hη.measurable k).aestronglyMeasurable 1 ?_
      refine ae_of_all _ fun x ↦ ?_
      rw [Real.norm_of_nonneg (hη.nonneg x k), ← hη.sum_one x]
      exact Finset.single_le_sum (fun j _ ↦ hη.nonneg x j) (Finset.mem_univ k)
    exact hη_int.indicator (hmeas_ne k)
  rw [multiclassRisk, hunion]
  simp_rw [hterm]
  rw [← integral_finsetSum Finset.univ fun k _ ↦ hint k]
  congr 1
  ext x
  have hsum_split :
      (∑ k : κ, {x : X | h x ≠ k}.indicator (fun x ↦ η x k) x) + η x (h x) =
        ∑ k : κ, η x k := by
    have heq : (fun k ↦ {x : X | h x ≠ k}.indicator (fun x ↦ η x k) x) =
        fun k ↦ if h x = k then 0 else η x k := by
      ext k
      by_cases hkx : h x = k
      · simp [Set.indicator, hkx]
      · simp [Set.indicator, hkx]
    have hsingle : η x (h x) = ∑ k : κ, if h x = k then η x k else 0 := by simp
    rw [heq, hsingle, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hkx : h x = k <;> simp [hkx]
  have h1 := hη.sum_one x
  linarith

/-- **Multiclass Bayes Optimality** (Wasserman, Theorem 22.6):
For `K` classes, `h*(x) = argmax_k P(Y = k | X = x)` minimizes `P(h(X) ≠ Y)` over all
measurable classifiers `h : X → κ`. -/
theorem multiclassBayesRisk_le {X κ : Type*}
    [MeasurableSpace X] [MeasurableSpace κ] [Fintype κ] [Nonempty κ]
    [DiscreteMeasurableSpace κ] (P : Measure (X × κ)) [IsProbabilityMeasure P]
    {η : X → κ → ℝ} (hη : IsMulticlassCondProb P η) {h : X → κ} (hh : Measurable h) :
    multiclassRisk P (multiclassBayesClassifier η) ≤ multiclassRisk P h := by
  classical
  have hh_star : Measurable (multiclassBayesClassifier η) :=
    measurable_multiclassBayesClassifier hη.measurable
  rw [multiclassRisk_eq_integral P hη hh_star, multiclassRisk_eq_integral P hη hh]
  have hint (g : X → κ) (hg : Measurable g) :
      Integrable (fun x ↦ 1 - η x (g x)) (P.map Prod.fst) := by
    have hm : Measurable (fun x ↦ η x (g x)) := by
      have heq : (fun x ↦ η x (g x)) =
          fun x ↦ ∑ k : κ, if g x = k then η x k else 0 := by
        ext x
        simp
      rw [heq]
      refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
      exact Measurable.ite (hg (MeasurableSet.singleton k)) (hη.measurable k)
        measurable_const
    refine Integrable.of_bound (measurable_const.sub hm).aestronglyMeasurable 1 ?_
    refine ae_of_all _ fun x ↦ ?_
    have h0 : 0 ≤ η x (g x) := hη.nonneg x (g x)
    have h1 : η x (g x) ≤ 1 := by
      rw [← hη.sum_one x]
      exact Finset.single_le_sum (fun j _ ↦ hη.nonneg x j) (Finset.mem_univ _)
    rw [Real.norm_of_nonneg (sub_nonneg.mpr h1)]
    linarith
  refine integral_mono (hint _ hh_star) (hint h hh) fun x ↦ ?_
  linarith [le_multiclassBayesClassifier η x (h x)]

end MulticlassBayes

section QDAAndLDA

open MeasureTheory ProbabilityTheory Real

open scoped RealInnerProductSpace ENNReal NNReal

private lemma inner_toEuclideanLin_comm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (u v : EuclideanSpace ℝ ι) :
    ⟪u, M.toEuclideanLin v⟫ = ⟪v, M.toEuclideanLin u⟫ := by
  rw [(Matrix.isSymmetric_toEuclideanLin_iff.mpr hM v u).symm, real_inner_comm]

/-- **Quadratic Discriminant Analysis (QDA) Score** (Wasserman, eq. 22.7):
`δₖ(x) = log πₖ - ½ log |Sₖ| - ½ ⟪x - μₖ, Sₖ⁻¹ (x - μₖ)⟫`. -/
noncomputable def qdaScore {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (π_prior : κ → ℝ) (μ : κ → EuclideanSpace ℝ ι) (S_mat : κ → Matrix ι ι ℝ)
    (k : κ) (x : EuclideanSpace ℝ ι) : ℝ :=
  Real.log (π_prior k) - (1 / 2 : ℝ) * Real.log (S_mat k).det -
    (1 / 2 : ℝ) * ⟪x - μ k, (S_mat k)⁻¹.toEuclideanLin (x - μ k)⟫

/-- **Linear Discriminant Analysis (LDA) Score** (Wasserman, eq. 22.9):
`δₖ(x) = ⟪x, S⁻¹ μₖ⟫ - ½ ⟪μₖ, S⁻¹ μₖ⟫ + log πₖ`. -/
noncomputable def ldaScore {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (π_prior : κ → ℝ) (μ : κ → EuclideanSpace ℝ ι) (S_mat : Matrix ι ι ℝ)
    (k : κ) (x : EuclideanSpace ℝ ι) : ℝ :=
  ⟪x, S_mat⁻¹.toEuclideanLin (μ k)⟫ -
    (1 / 2 : ℝ) * ⟪μ k, S_mat⁻¹.toEuclideanLin (μ k)⟫ + Real.log (π_prior k)

/-- QDA classifier picking the class maximizing `qdaScore`. -/
noncomputable def qdaClassifier {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [Nonempty κ] (π_prior : κ → ℝ) (μ : κ → EuclideanSpace ℝ ι)
    (S_mat : κ → Matrix ι ι ℝ) : EuclideanSpace ℝ ι → κ :=
  multiclassBayesClassifier (fun x k ↦ qdaScore π_prior μ S_mat k x)

/-- LDA classifier picking the class maximizing `ldaScore`. -/
noncomputable def ldaClassifier {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [Nonempty κ] (π_prior : κ → ℝ) (μ : κ → EuclideanSpace ℝ ι)
    (S_mat : Matrix ι ι ℝ) : EuclideanSpace ℝ ι → κ :=
  multiclassBayesClassifier (fun x k ↦ ldaScore π_prior μ S_mat k x)

/-- Exponentiated QDA score matches `πₖ fₖ(x)` up to the class-independent normalizing factor
`(2π)^(-d/2)` (Wasserman, Section 22.4 / eq. 22.7). -/
lemma exp_qdaScore_eq_weightedGaussianPDF {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    {π_prior : κ → ℝ} {μ : κ → EuclideanSpace ℝ ι} {S_mat : κ → Matrix ι ι ℝ}
    {k : κ} (hπ : 0 < π_prior k) (hS : (S_mat k).PosDef) (x : EuclideanSpace ℝ ι) :
    (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
        Real.exp (qdaScore π_prior μ S_mat k x) =
      π_prior k * TauCeti.Probability.multivariateGaussianPDFReal (μ k) (S_mat k) x := by
  have hdet : 0 < (S_mat k).det := hS.det_pos
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only
  have hsplit : qdaScore π_prior μ S_mat k x =
      Real.log (π_prior k) + (-(1 / 2 : ℝ) * Real.log (S_mat k).det +
        -(1 / 2 : ℝ) * ⟪x - μ k, (S_mat k)⁻¹.toEuclideanLin (x - μ k)⟫) := by
    rw [qdaScore]
    ring
  rw [hsplit, Real.exp_add, Real.exp_add, Real.exp_log hπ]
  have hdet_eq :
      Real.exp (-(1 / 2 : ℝ) * Real.log (S_mat k).det) =
        (S_mat k).det ^ (-(1 : ℝ) / 2) := by
    rw [Real.rpow_def_of_pos hdet]
    congr 1
    ring
  have hquad_eq :
      Real.exp (-(1 / 2 : ℝ) * ⟪x - μ k, (S_mat k)⁻¹.toEuclideanLin (x - μ k)⟫) =
        Real.exp (-⟪x - μ k, (S_mat k)⁻¹.toEuclideanLin (x - μ k)⟫ / 2) := by
    congr 1
    ring
  rw [hdet_eq, hquad_eq]
  ring

lemma qdaScore_le_iff_weightedGaussianPDF_le {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    {π_prior : κ → ℝ} {μ : κ → EuclideanSpace ℝ ι} {S_mat : κ → Matrix ι ι ℝ}
    {j k : κ} (hπj : 0 < π_prior j) (hπk : 0 < π_prior k)
    (hSj : (S_mat j).PosDef) (hSk : (S_mat k).PosDef) (x : EuclideanSpace ℝ ι) :
    qdaScore π_prior μ S_mat j x ≤ qdaScore π_prior μ S_mat k x ↔
      π_prior j * TauCeti.Probability.multivariateGaussianPDFReal (μ j) (S_mat j) x ≤
        π_prior k * TauCeti.Probability.multivariateGaussianPDFReal (μ k) (S_mat k) x := by
  have hc : (0 : ℝ) < (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) := by positivity
  rw [← exp_qdaScore_eq_weightedGaussianPDF hπj hSj x,
    ← exp_qdaScore_eq_weightedGaussianPDF hπk hSk x, mul_le_mul_iff_right₀ hc,
    Real.exp_le_exp]

/-- Joint Gaussian mixture distribution on `ℝᵈ × κ` for QDA/LDA optimality:
`P(X ∈ A, Y = k) = πₖ · N(μₖ, Sₖ)(A)`. -/
noncomputable def gaussianMixJointMeasure {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [MeasurableSpace κ] (π_prior : κ → ℝ) (μ : κ → EuclideanSpace ℝ ι)
    (S_mat : κ → Matrix ι ι ℝ) : Measure (EuclideanSpace ℝ ι × κ) :=
  ∑ k : κ, ENNReal.ofReal (π_prior k) •
    (multivariateGaussian (μ k) (S_mat k)).map (fun x ↦ (x, k))

/-- Exact posterior class probabilities `P(Y = k | X = x) = πₖ fₖ(x) / ∑ⱼ πⱼ fⱼ(x)`
under the Gaussian class-conditional model (eq. 22.7). -/
noncomputable def gaussianPosteriorProb {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (π_prior : κ → ℝ) (μ : κ → EuclideanSpace ℝ ι)
    (S_mat : κ → Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) (k : κ) : ℝ :=
  (π_prior k * TauCeti.Probability.multivariateGaussianPDFReal (μ k) (S_mat k) x) /
    ∑ j : κ, π_prior j * TauCeti.Probability.multivariateGaussianPDFReal (μ j) (S_mat j) x

private lemma measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (ν : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, ν i) A = ∑ i ∈ s, ν i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

lemma isProbabilityMeasure_gaussianMixJointMeasure {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {π_prior : κ → ℝ} (hπ_pos : ∀ k, 0 ≤ π_prior k)
    (hπ_sum : ∑ k : κ, π_prior k = 1) (μ : κ → EuclideanSpace ℝ ι)
    (S_mat : κ → Matrix ι ι ℝ) :
    IsProbabilityMeasure (gaussianMixJointMeasure π_prior μ S_mat) := by
  refine ⟨?_⟩
  rw [gaussianMixJointMeasure, measure_finset_sum_apply]
  have hterm (k : κ) :
      (ENNReal.ofReal (π_prior k) •
        (multivariateGaussian (μ k) (S_mat k)).map (fun x ↦ (x, k))) Set.univ =
        ENNReal.ofReal (π_prior k) := by
    rw [smul_apply, smul_eq_mul,
      Measure.map_apply (by fun_prop : Measurable fun x : EuclideanSpace ℝ ι ↦ (x, k))
        MeasurableSet.univ,
      Set.preimage_univ, measure_univ, mul_one]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ hπ_pos k), hπ_sum, ENNReal.ofReal_one]

lemma isMulticlassCondProb_gaussianMix {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [Nonempty κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {π_prior : κ → ℝ} (hπ_pos : ∀ k, 0 < π_prior k)
    (_hπ_sum : ∑ k : κ, π_prior k = 1)
    (μ : κ → EuclideanSpace ℝ ι) {S_mat : κ → Matrix ι ι ℝ}
    (hS : ∀ k, (S_mat k).PosDef) :
    IsMulticlassCondProb (gaussianMixJointMeasure π_prior μ S_mat)
      (gaussianPosteriorProb π_prior μ S_mat) := by
  classical
  let P := gaussianMixJointMeasure π_prior μ S_mat
  have hden_pos (x : EuclideanSpace ℝ ι) :
      0 < ∑ j : κ, π_prior j *
        TauCeti.Probability.multivariateGaussianPDFReal (μ j) (S_mat j) x := by
    refine Finset.sum_pos (fun j _ ↦ mul_pos (hπ_pos j) ?_) Finset.univ_nonempty
    exact TauCeti.Probability.multivariateGaussianPDFReal_pos (hS j).det_pos (μ j) x
  have hmeas_k (k : κ) :
      Measurable (fun x ↦ π_prior k *
        TauCeti.Probability.multivariateGaussianPDFReal (μ k) (S_mat k) x) :=
    measurable_const.mul (TauCeti.Probability.measurable_multivariateGaussianPDFReal _ _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    exact (hmeas_k k).div (Finset.measurable_sum Finset.univ fun j _ ↦ hmeas_k j)
  · intro x k
    refine div_nonneg (mul_nonneg (hπ_pos k).le ?_) (hden_pos x).le
    exact TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _
  · intro x
    simp only [gaussianPosteriorProb, ← Finset.sum_div]
    exact div_self (hden_pos x).ne'
  · intro A k hA
    have hP_comp (j : κ) :
        ((multivariateGaussian (μ j) (S_mat j)).map (fun x ↦ (x, j)))
          (A ×ˢ ({k} : Set κ)) =
          if j = k then multivariateGaussian (μ j) (S_mat j) A else 0 := by
      rw [Measure.map_apply (by fun_prop : Measurable fun x : EuclideanSpace ℝ ι ↦ (x, j))
        (hA.prod (MeasurableSet.singleton k))]
      by_cases hjk : j = k
      · subst hjk
        have hpre :
            (fun x : EuclideanSpace ℝ ι ↦ (x, j)) ⁻¹' (A ×ˢ ({j} : Set κ)) = A := by
          ext x
          simp
        simp [hpre]
      · have hpre :
            (fun x : EuclideanSpace ℝ ι ↦ (x, j)) ⁻¹' (A ×ˢ ({k} : Set κ)) = ∅ := by
          ext x
          simp [hjk]
        simp [hpre, hjk]
    have hPk :
        P (A ×ˢ ({k} : Set κ)) =
          ENNReal.ofReal (π_prior k) * multivariateGaussian (μ k) (S_mat k) A := by
      rw [show P = gaussianMixJointMeasure π_prior μ S_mat from rfl,
        gaussianMixJointMeasure, measure_finset_sum_apply]
      simp [smul_apply, smul_eq_mul, hP_comp]
    have hPx :
        P.map Prod.fst =
          volume.withDensity (fun x ↦ ENNReal.ofReal (∑ j : κ,
            π_prior j * TauCeti.Probability.multivariateGaussianPDFReal (μ j) (S_mat j) x)) := by
      ext s hs
      have hmap_j (j : κ) :
          ((multivariateGaussian (μ j) (S_mat j)).map (fun x ↦ (x, j))).map Prod.fst =
            multivariateGaussian (μ j) (S_mat j) := by
        rw [Measure.map_map measurable_fst
          (by fun_prop : Measurable fun x : EuclideanSpace ℝ ι ↦ (x, j)),
          show Prod.fst ∘ (fun x : EuclideanSpace ℝ ι ↦ (x, j)) = id from rfl,
          Measure.map_id]
      have hsum_dens :
          (fun x ↦ ENNReal.ofReal (∑ j : κ,
            π_prior j * TauCeti.Probability.multivariateGaussianPDFReal (μ j) (S_mat j) x)) =
            ∑ j : κ, ENNReal.ofReal (π_prior j) •
              TauCeti.Probability.multivariateGaussianPDF (μ j) (S_mat j) := by
        ext x
        rw [ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ mul_nonneg (hπ_pos j).le
          (TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _))]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          TauCeti.Probability.multivariateGaussianPDF_def,
          ← ENNReal.ofReal_mul (hπ_pos _).le]
      rw [Measure.map_apply measurable_fst hs,
        show P = gaussianMixJointMeasure π_prior μ S_mat from rfl,
        gaussianMixJointMeasure, measure_finset_sum_apply]
      have hpre_j (j : κ) :
          (ENNReal.ofReal (π_prior j) •
            (multivariateGaussian (μ j) (S_mat j)).map (fun x ↦ (x, j))) (Prod.fst ⁻¹' s) =
            ENNReal.ofReal (π_prior j) * multivariateGaussian (μ j) (S_mat j) s := by
        rw [smul_apply, smul_eq_mul, ← Measure.map_apply measurable_fst hs, hmap_j j]
      simp_rw [hpre_j, TauCeti.Probability.multivariateGaussian_eq_withDensity (hS _),
        withDensity_apply _ hs]
      have hlin :
          (∑ j : κ, ENNReal.ofReal (π_prior j) *
            ∫⁻ x in s, TauCeti.Probability.multivariateGaussianPDF (μ j) (S_mat j) x) =
            ∫⁻ x in s, ∑ j : κ, ENNReal.ofReal (π_prior j) *
              TauCeti.Probability.multivariateGaussianPDF (μ j) (S_mat j) x := by
        simp_rw [← lintegral_const_mul _
          (TauCeti.Probability.measurable_multivariateGaussianPDF _ _)]
        exact (lintegral_finsetSum Finset.univ
          (f := fun j x ↦ ENNReal.ofReal (π_prior j) *
            TauCeti.Probability.multivariateGaussianPDF (μ j) (S_mat j) x)
          fun j _ ↦ measurable_const.mul
            (TauCeti.Probability.measurable_multivariateGaussianPDF _ _)).symm
      rw [hlin]
      congr 1
      ext x
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
        (congrFun hsum_dens x).symm
    have hint_rhs :
        ∫ x in A, gaussianPosteriorProb π_prior μ S_mat x k ∂(P.map Prod.fst) =
          (ENNReal.ofReal (π_prior k) *
            ∫⁻ x in A,
              TauCeti.Probability.multivariateGaussianPDF (μ k) (S_mat k) x).toReal := by
      let densNN : EuclideanSpace ℝ ι → ℝ≥0 := fun x ↦
        Real.toNNReal (∑ j : κ, π_prior j *
          TauCeti.Probability.multivariateGaussianPDFReal (μ j) (S_mat j) x)
      have hdens_meas : Measurable densNN :=
        continuous_real_toNNReal.measurable.comp
          (Finset.measurable_sum Finset.univ fun j _ ↦ hmeas_k j)
      have hdens_coe (x : EuclideanSpace ℝ ι) :
          (densNN x : ℝ) = ∑ j : κ, π_prior j *
            TauCeti.Probability.multivariateGaussianPDFReal (μ j) (S_mat j) x :=
        Real.coe_toNNReal _ (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hπ_pos j).le
          (TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _))
      have hdensity_eq :
          P.map Prod.fst = volume.withDensity (fun x ↦ (densNN x : ℝ≥0∞)) := hPx
      rw [hdensity_eq, setIntegral_withDensity_eq_setIntegral_smul₀
        hdens_meas.aemeasurable _ hA]
      have hpt :
          (fun x ↦ densNN x • gaussianPosteriorProb π_prior μ S_mat x k) =
            fun x ↦ π_prior k *
              TauCeti.Probability.multivariateGaussianPDFReal (μ k) (S_mat k) x := by
        ext x
        rw [NNReal.smul_def, smul_eq_mul, hdens_coe x, gaussianPosteriorProb]
        exact mul_div_cancel₀ _ (hden_pos x).ne'
      rw [hpt, integral_const_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hπ_pos k).le]
      congr 1
      have hnn : ∀ᵐ x ∂volume.restrict A, 0 ≤
          TauCeti.Probability.multivariateGaussianPDFReal (μ k) (S_mat k) x :=
        ae_of_all _ fun _ ↦ TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _
      have hint_f : Integrable
          (TauCeti.Probability.multivariateGaussianPDFReal (μ k) (S_mat k)) volume := by
        have h1 : (multivariateGaussian (μ k) (S_mat k)) Set.univ < ⊤ := measure_lt_top _ _
        rw [TauCeti.Probability.multivariateGaussian_eq_withDensity (hS k),
          withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
        have hm :=
          TauCeti.Probability.measurable_multivariateGaussianPDFReal (μ k) (S_mat k)
        refine ⟨hm.aestronglyMeasurable, ?_⟩
        rw [HasFiniteIntegral]
        simpa [Real.eNorm_of_nonneg
          (TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _),
          TauCeti.Probability.multivariateGaussianPDF_def] using h1
      simp_rw [TauCeti.Probability.multivariateGaussianPDF_def]
      rw [← ofReal_integral_eq_lintegral_ofReal hint_f.integrableOn hnn,
        ENNReal.toReal_ofReal (setIntegral_nonneg hA fun x _ ↦
          TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _)]
    dsimp only [P] at hPk hint_rhs
    rw [measureReal_def, hPk, TauCeti.Probability.multivariateGaussian_eq_withDensity (hS k),
      withDensity_apply _ hA, hint_rhs]

/-- **QDA Optimality** (Wasserman, Theorem 22.7):
Under multivariate Gaussian class conditionals `X | Y = k ~ N(μₖ, Sₖ)` (`Sₖ > 0`) and
priors `πₖ > 0`, `qdaClassifier π_prior μ S_mat` equals the Bayes classifier and achieves
minimal classification risk among all measurable classifiers. -/
theorem qda_optimal_of_gaussian {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [Nonempty κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {π_prior : κ → ℝ} (hπ_pos : ∀ k, 0 < π_prior k) (hπ_sum : ∑ k : κ, π_prior k = 1)
    (μ : κ → EuclideanSpace ℝ ι) {S_mat : κ → Matrix ι ι ℝ}
    (hS : ∀ k, (S_mat k).PosDef)
    {h : EuclideanSpace ℝ ι → κ} (hh : Measurable h) :
    let P := gaussianMixJointMeasure π_prior μ S_mat
    qdaClassifier π_prior μ S_mat =
        multiclassBayesClassifier (gaussianPosteriorProb π_prior μ S_mat) ∧
      multiclassRisk P (qdaClassifier π_prior μ S_mat) ≤ multiclassRisk P h := by
  have : IsProbabilityMeasure (gaussianMixJointMeasure π_prior μ S_mat) :=
    isProbabilityMeasure_gaussianMixJointMeasure (fun k ↦ (hπ_pos k).le) hπ_sum μ S_mat
  have hcond := isMulticlassCondProb_gaussianMix hπ_pos hπ_sum μ hS
  have hcls :
      qdaClassifier π_prior μ S_mat =
        multiclassBayesClassifier (gaussianPosteriorProb π_prior μ S_mat) := by
    have hden_pos (x : EuclideanSpace ℝ ι) :
        0 < ∑ j : κ, π_prior j *
          TauCeti.Probability.multivariateGaussianPDFReal (μ j) (S_mat j) x := by
      refine Finset.sum_pos (fun j _ ↦ mul_pos (hπ_pos j) ?_) Finset.univ_nonempty
      exact TauCeti.Probability.multivariateGaussianPDFReal_pos (hS j).det_pos (μ j) x
    have hlt_iff (x : EuclideanSpace ℝ ι) (j k : κ) :
        qdaScore π_prior μ S_mat j x < qdaScore π_prior μ S_mat k x ↔
          gaussianPosteriorProb π_prior μ S_mat x j <
            gaussianPosteriorProb π_prior μ S_mat x k := by
      simp only [gaussianPosteriorProb, div_lt_div_iff_of_pos_right (hden_pos x)]
      have hle2 := qdaScore_le_iff_weightedGaussianPDF_le
        (μ := μ) (hπ_pos k) (hπ_pos j) (hS k) (hS j) x
      constructor <;> intro h <;> contrapose! h <;> first | exact hle2.mpr h | exact hle2.mp h
    have heq_arg :
        ∀ {m : ℕ} (hm : 0 < m) (f g : Fin m → ℝ),
          (∀ i j, f i < f j ↔ g i < g j) → argMaxFin hm f = argMaxFin hm g := by
      intro m hm
      induction m with
      | zero => exact absurd hm (Nat.lt_irrefl 0)
      | succ m ih =>
        cases m with
        | zero => intro f g _; rfl
        | succ m' =>
          intro f g hiff
          dsimp only [argMaxFin]
          have hrec : argMaxFin (Nat.succ_pos m') (fun i ↦ f i.castSucc) =
              argMaxFin (Nat.succ_pos m') (fun i ↦ g i.castSucc) :=
            ih (Nat.succ_pos m') _ _ fun i j ↦ hiff i.castSucc j.castSucc
          rw [hrec]
          simp only [hiff _ (Fin.last (m' + 1))]
    ext x
    simp only [qdaClassifier, multiclassBayesClassifier]
    rw [heq_arg Fintype.card_pos _ _ fun i j ↦ hlt_iff x _ _]
  refine ⟨hcls, ?_⟩
  rw [hcls]
  exact multiclassBayesRisk_le _ hcond hh

/-- **LDA vs QDA Shared-Covariance Identity** (Wasserman, eq. 22.9):
When all classes share the same positive definite covariance matrix `S`, QDA scores differ from
LDA scores by a class-independent term `-(1/2) (log |S| + ⟪x, S⁻¹ x⟫)`. -/
theorem lda_eq_qda_of_shared_cov {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (π_prior : κ → ℝ) (μ : κ → EuclideanSpace ℝ ι) {S_mat : Matrix ι ι ℝ}
    (hS : S_mat.PosDef) (k : κ) (x : EuclideanSpace ℝ ι) :
    qdaScore π_prior μ (fun _ ↦ S_mat) k x =
      ldaScore π_prior μ S_mat k x -
        (1 / 2 : ℝ) * (Real.log S_mat.det + ⟪x, S_mat⁻¹.toEuclideanLin x⟫) := by
  have hsym :
      ⟪μ k, S_mat⁻¹.toEuclideanLin x⟫ = ⟪x, S_mat⁻¹.toEuclideanLin (μ k)⟫ :=
    inner_toEuclideanLin_comm hS.inv.isHermitian (μ k) x
  have hquad :
      ⟪x - μ k, S_mat⁻¹.toEuclideanLin (x - μ k)⟫ =
        ⟪x, S_mat⁻¹.toEuclideanLin x⟫ - 2 * ⟪x, S_mat⁻¹.toEuclideanLin (μ k)⟫ +
          ⟪μ k, S_mat⁻¹.toEuclideanLin (μ k)⟫ := by
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hsym]
    ring
  simp only [qdaScore, ldaScore, hquad]
  ring

/-- Under a shared positive-definite covariance matrix `S`, LDA and QDA produce the exact same
classifier, hence LDA is Bayes-optimal for shared-covariance Gaussian classes (eq. 22.9). -/
theorem ldaClassifier_eq_qdaClassifier {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [Nonempty κ] (π_prior : κ → ℝ) (μ : κ → EuclideanSpace ℝ ι)
    {S_mat : Matrix ι ι ℝ} (hS : S_mat.PosDef) :
    ldaClassifier π_prior μ S_mat = qdaClassifier π_prior μ (fun _ ↦ S_mat) := by
  have heq_arg :
      ∀ {m : ℕ} (hm : 0 < m) (f : Fin m → ℝ) (c : ℝ),
        argMaxFin hm (fun i ↦ f i - c) = argMaxFin hm f := by
    intro m hm
    induction m with
    | zero => exact absurd hm (Nat.lt_irrefl 0)
    | succ m ih =>
      cases m with
      | zero => intro f c; rfl
      | succ m' =>
        intro f c
        dsimp only [argMaxFin]
        rw [ih (Nat.succ_pos m') (fun i ↦ f i.castSucc) c]
        simp only [sub_lt_sub_iff_right]
  ext x
  simp only [ldaClassifier, qdaClassifier, multiclassBayesClassifier]
  have heq :
      argMaxFin Fintype.card_pos
          (fun i ↦ ldaScore π_prior μ S_mat ((Fintype.equivFin κ).symm i) x) =
        argMaxFin Fintype.card_pos
          (fun i ↦ qdaScore π_prior μ (fun _ ↦ S_mat) ((Fintype.equivFin κ).symm i) x) := by
    simp_rw [lda_eq_qda_of_shared_cov π_prior μ hS]
    exact (heq_arg Fintype.card_pos
      (fun i ↦ ldaScore π_prior μ S_mat ((Fintype.equivFin κ).symm i) x)
      ((1 / 2 : ℝ) * (Real.log S_mat.det + ⟪x, S_mat⁻¹.toEuclideanLin x⟫))).symm
  rw [heq]

/-- Under a shared positive-definite covariance matrix `S`, `ldaClassifier` equals the Bayes
classifier for `gaussianMixJointMeasure` and achieves minimal classification risk among all
measurable classifiers (Wasserman, Theorem 22.9). -/
theorem lda_optimal_of_gaussian {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [Nonempty κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {π_prior : κ → ℝ} (hπ_pos : ∀ k, 0 < π_prior k) (hπ_sum : ∑ k : κ, π_prior k = 1)
    (μ : κ → EuclideanSpace ℝ ι) {S_mat : Matrix ι ι ℝ} (hS : S_mat.PosDef)
    {h : EuclideanSpace ℝ ι → κ} (hh : Measurable h) :
    let P := gaussianMixJointMeasure π_prior μ (fun _ ↦ S_mat)
    ldaClassifier π_prior μ S_mat =
        multiclassBayesClassifier (gaussianPosteriorProb π_prior μ (fun _ ↦ S_mat)) ∧
      multiclassRisk P (ldaClassifier π_prior μ S_mat) ≤ multiclassRisk P h := by
  rw [ldaClassifier_eq_qdaClassifier π_prior μ hS]
  exact qda_optimal_of_gaussian hπ_pos hπ_sum μ (fun _ ↦ hS) hh

/-- Two-class LDA decision boundary is affine-linear in `x`:
`ldaScore π μ S true x ≥ ldaScore π μ S false x` holds iff
`⟪x, S⁻¹ (μ true - μ false)⟫ + b ≥ 0` (Wasserman, eq. 22.9). -/
theorem binaryLdaLinear {ι : Type*} [Fintype ι] [DecidableEq ι]
    (π_prior : Bool → ℝ) (μ : Bool → EuclideanSpace ℝ ι) (S_mat : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) :
    ldaScore π_prior μ S_mat false x ≤ ldaScore π_prior μ S_mat true x ↔
      0 ≤ ⟪x, S_mat⁻¹.toEuclideanLin (μ true - μ false)⟫ +
        ((1 / 2 : ℝ) * (⟪μ false, S_mat⁻¹.toEuclideanLin (μ false)⟫ -
          ⟪μ true, S_mat⁻¹.toEuclideanLin (μ true)⟫) +
          (Real.log (π_prior true) - Real.log (π_prior false))) := by
  simp only [ldaScore, map_sub, inner_sub_right]
  constructor <;> intro h <;> linarith

/-- **Fisher's Linear Discriminant Analysis Rayleigh Quotient** (Wasserman, Section 22.5):
`J(w) = ⟪w, δ⟫² / ⟪w, S_W w⟫`, where `δ = μ₀ - μ₁` is the class mean difference and
`S_W` is the within-class scatter matrix. -/
noncomputable def fisherRayleighQuotient {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S_W : Matrix ι ι ℝ) (δ w : EuclideanSpace ℝ ι) : ℝ :=
  ⟪w, δ⟫ ^ 2 / ⟪w, S_W.toEuclideanLin w⟫

/-- **Fisher's LDA Optimality Theorem** (Wasserman, eq. 22.10):
For positive definite within-class scatter `S_W` and nonzero `δ = μ₀ - μ₁`, the vector
`w_* = S_W⁻¹ δ` attains positive denominator and maximizes
`J(w) = ⟪w, δ⟫² / ⟪w, S_W w⟫` over all `w` (`J(w) ≤ J(w_*) = ⟪w_*, δ⟫`). -/
theorem fisher_lda_maximizer {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S_W : Matrix ι ι ℝ} (hS : S_W.PosDef) {δ : EuclideanSpace ℝ ι} (hδ : δ ≠ 0) :
    let w_star := S_W⁻¹.toEuclideanLin δ
    0 < ⟪w_star, S_W.toEuclideanLin w_star⟫ ∧
      (∀ w : EuclideanSpace ℝ ι,
        fisherRayleighQuotient S_W δ w ≤ fisherRayleighQuotient S_W δ w_star) ∧
      fisherRayleighQuotient S_W δ w_star = ⟪w_star, δ⟫ := by
  intro w_star
  have hSSinv : S_W * S_W⁻¹ = 1 := by
    let _ := hS.isUnit.invertible
    exact Matrix.mul_inv_of_invertible S_W
  have hSw_star : S_W.toEuclideanLin w_star = δ := by
    have hcomp :
        (S_W.toEuclideanLin).comp (S_W⁻¹.toEuclideanLin) = LinearMap.id := by
      rw [Matrix.toEuclideanLin, ← Matrix.toLpLin_mul_same, hSSinv, Matrix.toLpLin_one]
    simpa [LinearMap.comp_apply] using LinearMap.congr_fun hcomp δ
  have hw_star_ne : w_star ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hSw_star
    exact hδ hSw_star.symm
  have hden_pos (w : EuclideanSpace ℝ ι) (hw : w ≠ 0) :
      0 < ⟪w, S_W.toEuclideanLin w⟫ := by
    have hof : w.ofLp ≠ 0 := fun h0 ↦ hw (by ext i; exact congrFun h0 i)
    have hdot := hS.dotProduct_mulVec_pos hof
    simpa [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct,
      Matrix.toLpLin_apply, mul_comm] using hdot
  have hstar_den_pos : 0 < ⟪w_star, S_W.toEuclideanLin w_star⟫ :=
    hden_pos w_star hw_star_ne
  have hstar_val : ⟪w_star, δ⟫ = ⟪w_star, S_W.toEuclideanLin w_star⟫ := by
    rw [hSw_star]
  have hstar_inner_pos : 0 < ⟪w_star, δ⟫ := hstar_val ▸ hstar_den_pos
  have hq_star : fisherRayleighQuotient S_W δ w_star = ⟪w_star, δ⟫ := by
    rw [fisherRayleighQuotient, ← hstar_val, sq, mul_div_cancel_right₀ _ hstar_inner_pos.ne']
  refine ⟨hstar_den_pos, ?_, hq_star⟩
  intro w
  by_cases hw : w = 0
  · subst hw
    rw [hq_star]
    simp only [fisherRayleighQuotient, inner_zero_left, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_div]
    exact hstar_inner_pos.le
  · have hden_w : 0 < ⟪w, S_W.toEuclideanLin w⟫ := hden_pos w hw
    let t : ℝ := ⟪w, δ⟫ / ⟪w_star, δ⟫
    have hnn : 0 ≤ ⟪w - t • w_star, S_W.toEuclideanLin (w - t • w_star)⟫ := by
      by_cases h0 : w - t • w_star = 0
      · simp [h0]
      · exact (hden_pos _ h0).le
    have hsym_w : ⟪w_star, S_W.toEuclideanLin w⟫ = ⟪w, S_W.toEuclideanLin w_star⟫ :=
      inner_toEuclideanLin_comm hS.isHermitian w_star w
    have hexp :
        ⟪w - t • w_star, S_W.toEuclideanLin (w - t • w_star)⟫ =
          ⟪w, S_W.toEuclideanLin w⟫ - ⟪w, δ⟫ ^ 2 / ⟪w_star, δ⟫ := by
      rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, hsym_w,
        hSw_star]
      dsimp only [t, starRingEnd_apply, star_trivial]
      field_simp [hstar_inner_pos.ne']
      ring
    rw [hexp, sub_nonneg] at hnn
    rw [fisherRayleighQuotient, hq_star, div_le_iff₀ hden_w]
    exact (div_le_iff₀ hstar_inner_pos).mp hnn |>.trans_eq (mul_comm _ _)

/-- **Empirical Class Mean** `X̄_c = |κ|⁻¹ ∑_{k : κ} x_k` (Wasserman, Section 22.5). -/
noncomputable def empiricalClassMean {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x : κ → EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  ((Fintype.card κ : ℝ)⁻¹) • ∑ k : κ, x k

/-- Inner product against `empiricalClassMean` equals the sample average of inner products. -/
theorem inner_empiricalClassMean {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x : κ → EuclideanSpace ℝ ι) (w : EuclideanSpace ℝ ι) :
    ⟪w, empiricalClassMean x⟫ = (Fintype.card κ : ℝ)⁻¹ * ∑ k : κ, ⟪w, x k⟫ := by
  simp only [empiricalClassMean, inner_smul_right, inner_sum]

/-- **Empirical Class Scatter Matrix** `S_c = ∑_{k : κ} (x_k - X̄_c)(x_k - X̄_c)ᵀ`
(Wasserman, Section 22.5). -/
noncomputable def empiricalScatterMatrix {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x : κ → EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  let μ := empiricalClassMean x
  Matrix.of fun i j ↦ ∑ k : κ, (x k i - μ i) * (x k j - μ j)

/-- **Fisher Within-Class Scatter Matrix** `S_W = S_0 + S_1` (Wasserman, Section 22.5 &
eq. 22.10). -/
noncomputable def withinClassScatter {ι κ₀ κ₁ : Type*} [Fintype ι] [Fintype κ₀] [Fintype κ₁]
    (x₀ : κ₀ → EuclideanSpace ℝ ι) (x₁ : κ₁ → EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  empiricalScatterMatrix x₀ + empiricalScatterMatrix x₁

/-- Quadratic form of the empirical class scatter matrix:
`wᵀ S_c w = ∑_{k : κ} ⟪w, x_k - X̄_c⟫²` (Wasserman, Section 22.5). -/
theorem inner_empiricalScatterMatrix_eq {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (x : κ → EuclideanSpace ℝ ι) (w : EuclideanSpace ℝ ι) :
    ⟪w, (empiricalScatterMatrix x).toEuclideanLin w⟫ =
      ∑ k : κ, ⟪w, x k - empiricalClassMean x⟫ ^ 2 := by
  let μ := empiricalClassMean x
  have hinner (z : EuclideanSpace ℝ ι) : ⟪w, z⟫ = ∑ i : ι, w i * z i := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]
  calc ⟪w, (empiricalScatterMatrix x).toEuclideanLin w⟫
      = ∑ i : ι, w i * ∑ j : ι, (∑ k : κ, (x k i - μ i) * (x k j - μ j)) * w j := by
        simp only [hinner, Matrix.toEuclideanLin, Matrix.toLpLin_apply, empiricalScatterMatrix]
        rfl
    _ = ∑ i : ι, ∑ k : κ, ∑ j : ι,
          w i * (((x k i - μ i) * (x k j - μ j)) * w j) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_comm
    _ = ∑ k : κ, ∑ i : ι, ∑ j : ι,
          (w i * (x k i - μ i)) * (w j * (x k j - μ j)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
          Finset.sum_congr rfl fun j _ ↦ ?_
        ring
    _ = ∑ k : κ, (∑ i : ι, w i * (x k i - μ i)) * (∑ j : ι, w j * (x k j - μ j)) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp_rw [Finset.sum_mul, Finset.mul_sum]
    _ = ∑ k : κ, ⟪w, x k - μ⟫ ^ 2 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [sq, hinner]
        simp only [PiLp.sub_apply]

/-- Every empirical class scatter matrix `S_c` is symmetric positive semidefinite. -/
theorem empiricalScatterMatrix_posSemidef {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x : κ → EuclideanSpace ℝ ι) : (empiricalScatterMatrix x).PosSemidef := by
  classical
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun z ↦ ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, empiricalScatterMatrix, Matrix.of_apply, star_trivial]
    refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  · let w : EuclideanSpace ℝ ι := (EuclideanSpace.equiv ι ℝ).symm z
    have hquad : star z ⬝ᵥ (empiricalScatterMatrix x).mulVec z =
        ⟪w, (empiricalScatterMatrix x).toEuclideanLin w⟫ := by
      simp only [dotProduct, star_trivial, Matrix.mulVec, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change z i * ∑ j : ι, empiricalScatterMatrix x i j * z j =
        (∑ j : ι, empiricalScatterMatrix x i j * w.ofLp j) * w.ofLp i
      rw [mul_comm]
      rfl
    rw [hquad, inner_empiricalScatterMatrix_eq]
    exact Finset.sum_nonneg fun k _ ↦ sq_nonneg _

/-- The Fisher within-class scatter matrix `S_W = S_0 + S_1` is symmetric positive semidefinite. -/
theorem withinClassScatter_posSemidef {ι κ₀ κ₁ : Type*}
    [Fintype ι] [Fintype κ₀] [Fintype κ₁]
    (x₀ : κ₀ → EuclideanSpace ℝ ι) (x₁ : κ₁ → EuclideanSpace ℝ ι) :
    (withinClassScatter x₀ x₁).PosSemidef :=
  (empiricalScatterMatrix_posSemidef x₀).add (empiricalScatterMatrix_posSemidef x₁)

/-- Explicit sample-projection formula for Fisher's Rayleigh quotient with empirical within-class
scatter `S_W = S_0 + S_1` and class mean difference `δ = X̄_0 - X̄_1` (Wasserman, Section 22.5
& eq. 22.10). -/
theorem fisherRayleighQuotient_withinClassScatter_eq {ι κ₀ κ₁ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ₀] [Fintype κ₁]
    (x₀ : κ₀ → EuclideanSpace ℝ ι) (x₁ : κ₁ → EuclideanSpace ℝ ι) (w : EuclideanSpace ℝ ι) :
    fisherRayleighQuotient (withinClassScatter x₀ x₁)
        (empiricalClassMean x₀ - empiricalClassMean x₁) w =
      (⟪w, empiricalClassMean x₀⟫ - ⟪w, empiricalClassMean x₁⟫) ^ 2 /
        (∑ k : κ₀, (⟪w, x₀ k⟫ - ⟪w, empiricalClassMean x₀⟫) ^ 2 +
          ∑ k : κ₁, (⟪w, x₁ k⟫ - ⟪w, empiricalClassMean x₁⟫) ^ 2) := by
  simp only [fisherRayleighQuotient, withinClassScatter, map_add, LinearMap.add_apply,
    inner_add_right, inner_sub_right, inner_empiricalScatterMatrix_eq]

/-- **Uniqueness up to Nonzero Scalar Multiples in Fisher's LDA** (Wasserman, eq. 22.10):
when `S_W` is positive definite and `δ ≠ 0`, `w` maximizes Fisher's Rayleigh quotient
`J(w) = ⟪w, δ⟫² / ⟪w, S_W w⟫` if and only if `w = c • S_W⁻¹ δ` for some `c ≠ 0`. -/
theorem fisher_lda_maximizer_eq_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S_W : Matrix ι ι ℝ} (hS : S_W.PosDef) {δ : EuclideanSpace ℝ ι} (hδ : δ ≠ 0)
    (w : EuclideanSpace ℝ ι) :
    fisherRayleighQuotient S_W δ w =
        fisherRayleighQuotient S_W δ (S_W⁻¹.toEuclideanLin δ) ↔
      ∃ c : ℝ, c ≠ 0 ∧ w = c • S_W⁻¹.toEuclideanLin δ := by
  let w_star := S_W⁻¹.toEuclideanLin δ
  have hSSinv : S_W * S_W⁻¹ = 1 := by
    let _ := hS.isUnit.invertible
    exact Matrix.mul_inv_of_invertible S_W
  have hSw_star : S_W.toEuclideanLin w_star = δ := by
    have hcomp :
        (S_W.toEuclideanLin).comp (S_W⁻¹.toEuclideanLin) = LinearMap.id := by
      rw [Matrix.toEuclideanLin, ← Matrix.toLpLin_mul_same, hSSinv, Matrix.toLpLin_one]
    simpa [LinearMap.comp_apply] using LinearMap.congr_fun hcomp δ
  have hw_star_ne : w_star ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hSw_star
    exact hδ hSw_star.symm
  have hden_pos (u : EuclideanSpace ℝ ι) (hu : u ≠ 0) :
      0 < ⟪u, S_W.toEuclideanLin u⟫ := by
    have hof : u.ofLp ≠ 0 := fun h0 ↦ hu (by ext i; exact congrFun h0 i)
    have hdot := hS.dotProduct_mulVec_pos hof
    simpa [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct,
      Matrix.toLpLin_apply, mul_comm] using hdot
  have hstar_val : ⟪w_star, δ⟫ = ⟪w_star, S_W.toEuclideanLin w_star⟫ := by
    rw [hSw_star]
  have hstar_inner_pos : 0 < ⟪w_star, δ⟫ :=
    hstar_val ▸ hden_pos w_star hw_star_ne
  have hq_star : fisherRayleighQuotient S_W δ w_star = ⟪w_star, δ⟫ := by
    rw [fisherRayleighQuotient, ← hstar_val, sq, mul_div_cancel_right₀ _ hstar_inner_pos.ne']
  constructor
  · intro heq
    change fisherRayleighQuotient S_W δ w = fisherRayleighQuotient S_W δ w_star at heq
    have hw : w ≠ 0 := by
      intro h0
      rw [h0, hq_star] at heq
      simp only [fisherRayleighQuotient, inner_zero_left, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, zero_div] at heq
      linarith [hstar_inner_pos]
    have hden_w : 0 < ⟪w, S_W.toEuclideanLin w⟫ := hden_pos w hw
    let c : ℝ := ⟪w, δ⟫ / ⟪w_star, δ⟫
    have hsym_w : ⟪w_star, S_W.toEuclideanLin w⟫ = ⟪w, S_W.toEuclideanLin w_star⟫ :=
      inner_toEuclideanLin_comm hS.isHermitian w_star w
    have hexp :
        ⟪w - c • w_star, S_W.toEuclideanLin (w - c • w_star)⟫ =
          ⟪w, S_W.toEuclideanLin w⟫ - ⟪w, δ⟫ ^ 2 / ⟪w_star, δ⟫ := by
      rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, hsym_w,
        hSw_star]
      dsimp only [c, starRingEnd_apply, star_trivial]
      field_simp [hstar_inner_pos.ne']
      ring
    have hsq_eq : ⟪w, δ⟫ ^ 2 = ⟪w_star, δ⟫ * ⟪w, S_W.toEuclideanLin w⟫ := by
      rw [hq_star, fisherRayleighQuotient, div_eq_iff hden_w.ne'] at heq
      linarith
    have hzero : ⟪w - c • w_star, S_W.toEuclideanLin (w - c • w_star)⟫ = 0 := by
      rw [hexp, hsq_eq, mul_div_cancel_left₀ _ hstar_inner_pos.ne', sub_self]
    have hdiff0 : w - c • w_star = 0 := by
      by_contra hne
      exact (hden_pos _ hne).ne' hzero
    have hw_eq : w = c • w_star := sub_eq_zero.mp hdiff0
    have hc_ne : c ≠ 0 := by
      intro hc0
      rw [hc0, zero_smul] at hw_eq
      exact hw hw_eq
    exact ⟨c, hc_ne, hw_eq⟩
  · rintro ⟨c, hc, rfl⟩
    change fisherRayleighQuotient S_W δ (c • w_star) = fisherRayleighQuotient S_W δ w_star
    simp only [fisherRayleighQuotient, map_smul, inner_smul_left, inner_smul_right,
      starRingEnd_apply, star_trivial, mul_pow]
    have hcc : c * (c * ⟪w_star, S_W.toEuclideanLin w_star⟫) =
        c ^ 2 * ⟪w_star, S_W.toEuclideanLin w_star⟫ := by ring
    rw [hcc, mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

/-- **Fisher's Empirical Linear Discriminant Direction** (Wasserman, eq. 22.10):
for sample classes `x₀, x₁` with positive definite within-class scatter `S_W = S_0 + S_1` and
distinct class means `δ = X̄_0 - X̄_1 ≠ 0`, `w_* = S_W⁻¹(X̄_0 - X̄_1)` maximizes Fisher's
Rayleigh quotient over all `w`, uniquely up to nonzero scalar multiples. -/
theorem fisher_lda_empirical_maximizer {ι κ₀ κ₁ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ₀] [Fintype κ₁] [Nonempty κ₀] [Nonempty κ₁]
    {x₀ : κ₀ → EuclideanSpace ℝ ι} {x₁ : κ₁ → EuclideanSpace ℝ ι}
    (hS : (withinClassScatter x₀ x₁).PosDef)
    (hδ : empiricalClassMean x₀ ≠ empiricalClassMean x₁) :
    let S_W := withinClassScatter x₀ x₁
    let δ := empiricalClassMean x₀ - empiricalClassMean x₁
    let w_star := S_W⁻¹.toEuclideanLin δ
    0 < ⟪w_star, S_W.toEuclideanLin w_star⟫ ∧
      (∀ w : EuclideanSpace ℝ ι,
        fisherRayleighQuotient S_W δ w ≤ fisherRayleighQuotient S_W δ w_star) ∧
      fisherRayleighQuotient S_W δ w_star = ⟪w_star, δ⟫ ∧
      (∀ w : EuclideanSpace ℝ ι,
        fisherRayleighQuotient S_W δ w = fisherRayleighQuotient S_W δ w_star ↔
          ∃ c : ℝ, c ≠ 0 ∧ w = c • w_star) := by
  intro S_W δ w_star
  have hδ_ne : δ ≠ 0 := sub_ne_zero.mpr hδ
  obtain ⟨hpos, hle, hval⟩ := fisher_lda_maximizer hS hδ_ne
  exact ⟨hpos, hle, hval, fisher_lda_maximizer_eq_iff hS hδ_ne⟩

end QDAAndLDA

section FiniteClassPAC

open MeasureTheory ProbabilityTheory Real

private lemma hoeffding_empiricalClassRisk {Ω X : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : Measure (X × Bool)} [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {S : Fin n → Ω → X × Bool} (hS : ∀ i, HasLaw (S i) P μ) (h_indep : iIndepFun S μ)
    {h : X → Bool} (hh : Measurable h) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ |empiricalClassRisk S h ω - classRisk P h|} ≤
      2 * Real.exp (-2 * (n : ℝ) * ε ^ 2) := by
  let Z : Fin n → Ω → ℝ := fun i ω ↦ classLoss h (S i ω)
  have hZ_meas : ∀ i, AEMeasurable (Z i) μ := fun i ↦
    (measurable_classLoss hh).comp_aemeasurable (hS i).aemeasurable
  have hZ_indep : iIndepFun Z μ :=
    h_indep.comp (fun _ ↦ classLoss h) (fun _ ↦ measurable_classLoss hh)
  have hZ_bd : ∀ i, ∀ᵐ ω ∂μ, Z i ω ∈ Set.Icc (0 : ℝ) 1 := by
    intro i
    refine ae_of_all _ fun ω ↦ ?_
    simp only [Z, classLoss, Set.mem_Icc]
    split_ifs <;> norm_num
  have hZ_mean (i : Fin n) : μ[Z i] = classRisk P h := by
    change ∫ ω, classLoss h (S i ω) ∂μ = classRisk P h
    calc ∫ ω, classLoss h (S i ω) ∂μ
        = ∫ p, classLoss h p ∂(μ.map (S i)) :=
          (integral_map (hS i).aemeasurable
            (measurable_classLoss hh).aestronglyMeasurable).symm
      _ = ∫ p, classLoss h p ∂P := by rw [(hS i).map_eq]
      _ = classRisk P h := integral_classLoss_eq_classRisk P hh
  have hhoeff := AllOfStatistics.Ch04.hoeffding_inequality_mean_const_mean hn hZ_indep hZ_meas
    hZ_bd hZ_mean hε
  simpa [empiricalClassRisk, Z, sub_zero, one_pow, div_one, neg_mul] using hhoeff

/-- **Finite Hypothesis Class Uniform Hoeffding Inequality** (Wasserman, Theorem 22.16):
For a finite class `H` of measurable binary classifiers and `n > 0` i.i.d. observations
`Sᵢ ~ P`, `P(∃ h ∈ H, |L̂ₙ(h) - L(h)| ≥ ε) ≤ 2 |H| exp(-2 n ε²)`. -/
theorem finite_class_uniform_hoeffding {Ω X : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : Measure (X × Bool)} [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {S : Fin n → Ω → X × Bool} (hS : ∀ i, HasLaw (S i) P μ) (h_indep : iIndepFun S μ)
    (H : Finset (X → Bool)) (hH : ∀ h ∈ H, Measurable h) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ∃ h ∈ H, ε ≤ |empiricalClassRisk S h ω - classRisk P h|} ≤
      2 * (H.card : ℝ) * Real.exp (-2 * (n : ℝ) * ε ^ 2) := by
  have hunion :
      {ω | ∃ h ∈ H, ε ≤ |empiricalClassRisk S h ω - classRisk P h|} =
        ⋃ h ∈ H, {ω | ε ≤ |empiricalClassRisk S h ω - classRisk P h|} := by
    ext ω
    simp
  rw [hunion]
  calc μ.real (⋃ h ∈ H, {ω | ε ≤ |empiricalClassRisk S h ω - classRisk P h|})
      ≤ ∑ h ∈ H, μ.real {ω | ε ≤ |empiricalClassRisk S h ω - classRisk P h|} :=
        measureReal_biUnion_finset_le H _
    _ ≤ ∑ _h ∈ H, (2 * Real.exp (-2 * (n : ℝ) * ε ^ 2)) :=
        Finset.sum_le_sum fun h hh ↦
          hoeffding_empiricalClassRisk hn hS h_indep (hH h hh) hε
    _ = 2 * (H.card : ℝ) * Real.exp (-2 * (n : ℝ) * ε ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring

/-- **Finite Hypothesis Class PAC Excess Risk Bound** (Wasserman, Theorem 22.17):
With `ε = √(log(2 |H| / δ) / (2 n))`, empirical risk minimization `ĥₙ` satisfies
`P(∃ h ∈ H, L(ĥₙ) - L(h) > 2 ε) ≤ δ` (and
`1 - δ ≤ P(∀ h ∈ H, L(ĥₙ) ≤ L(h) + 2 ε)` when the good event is measurable). -/
theorem finite_class_pac_bound {Ω X : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : Measure (X × Bool)} [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {S : Fin n → Ω → X × Bool} (hS : ∀ i, HasLaw (S i) P μ) (h_indep : iIndepFun S μ)
    (H : Finset (X → Bool)) (hH_ne : H.Nonempty) (hH_meas : ∀ h ∈ H, Measurable h)
    (h_hat : Ω → X → Bool) (h_hat_mem : ∀ ω, h_hat ω ∈ H)
    (h_erm : ∀ ω, ∀ h ∈ H, empiricalClassRisk S (h_hat ω) ω ≤ empiricalClassRisk S h ω)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    let ε : ℝ := Real.sqrt (Real.log (2 * (H.card : ℝ) / δ) / (2 * (n : ℝ)))
    μ.real {ω | ∃ h ∈ H, 2 * ε < classRisk P (h_hat ω) - classRisk P h} ≤ δ ∧
      (MeasurableSet {ω | ∀ h ∈ H, classRisk P (h_hat ω) ≤ classRisk P h + 2 * ε} →
        1 - δ ≤
          μ.real {ω | ∀ h ∈ H, classRisk P (h_hat ω) ≤ classRisk P h + 2 * ε}) := by
  intro ε
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hH_pos : (1 : ℝ) ≤ (H.card : ℝ) := by exact_mod_cast hH_ne.card_pos
  have harg_gt_one : 1 < 2 * (H.card : ℝ) / δ := by
    rw [one_lt_div hδ.1]
    linarith [hδ.2]
  have hlog_pos : 0 < Real.log (2 * (H.card : ℝ) / δ) := Real.log_pos harg_gt_one
  have hε_nonneg : 0 ≤ ε := Real.sqrt_nonneg _
  have hε_sq : ε ^ 2 = Real.log (2 * (H.card : ℝ) / δ) / (2 * (n : ℝ)) :=
    Real.sq_sqrt (div_nonneg hlog_pos.le (by positivity))
  have hexp_eq : 2 * (H.card : ℝ) * Real.exp (-2 * (n : ℝ) * ε ^ 2) = δ := by
    have hneg : -2 * (n : ℝ) * ε ^ 2 = -Real.log (2 * (H.card : ℝ) / δ) := by
      rw [hε_sq]
      field_simp [hn_pos.ne']
    rw [hneg, Real.exp_neg, Real.exp_log (by positivity)]
    field_simp [hδ.1.ne']
  have hunif := finite_class_uniform_hoeffding hn hS h_indep H hH_meas hε_nonneg
  rw [hexp_eq] at hunif
  have hsub :
      {ω | ∃ h ∈ H, 2 * ε < classRisk P (h_hat ω) - classRisk P h} ⊆
        {ω | ∃ h ∈ H, ε ≤ |empiricalClassRisk S h ω - classRisk P h|} := by
    intro ω ⟨h, hh, hlt⟩
    by_contra hnot
    simp only [Set.mem_ofPred_eq, not_exists, not_and, not_le] at hnot
    have h1 : |empiricalClassRisk S (h_hat ω) ω - classRisk P (h_hat ω)| < ε :=
      hnot (h_hat ω) (h_hat_mem ω)
    have h2 : |empiricalClassRisk S h ω - classRisk P h| < ε := hnot h hh
    have h1' : classRisk P (h_hat ω) < empiricalClassRisk S (h_hat ω) ω + ε := by
      linarith [(abs_lt.mp h1).1]
    have h2' : empiricalClassRisk S h ω < classRisk P h + ε := by
      linarith [(abs_lt.mp h2).2]
    have herm := h_erm ω h hh
    linarith
  have hfail : μ.real {ω | ∃ h ∈ H, 2 * ε < classRisk P (h_hat ω) - classRisk P h} ≤ δ :=
    (measureReal_mono hsub).trans hunif
  refine ⟨hfail, fun hgood_meas ↦ ?_⟩
  have hcompl_eq :
      {ω | ∀ h ∈ H, classRisk P (h_hat ω) ≤ classRisk P h + 2 * ε}ᶜ =
        {ω | ∃ h ∈ H, 2 * ε < classRisk P (h_hat ω) - classRisk P h} := by
    ext ω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le]
    constructor
    · rintro ⟨h, hh, hlt⟩
      exact ⟨h, hh, by linarith⟩
    · rintro ⟨h, hh, hlt⟩
      exact ⟨h, hh, by linarith⟩
  have hprob_sum := measureReal_add_measureReal_compl hgood_meas (μ := μ)
  rw [probReal_univ, hcompl_eq] at hprob_sum
  linarith

end FiniteClassPAC

section VCDimensionAndSauerShelah

/-- A concept class `𝒜` **shatters** a finite set `F` if every subset `T ⊆ F` can be
realized as `A ∩ F` for some `A ∈ 𝒜` (Wasserman, Definition 22.20). -/
def Shatters {α : Type*} (𝒜 : Set (Set α)) (F : Finset α) : Prop :=
  ∀ T ⊆ F, ∃ A ∈ 𝒜, ∀ x ∈ F, x ∈ A ↔ x ∈ T

/-- Trace (projection) of `𝒜` onto a finite set `F`: all subsets of `F` realized by `𝒜`. -/
noncomputable def traceFamily {α : Type*} (𝒜 : Set (Set α)) (F : Finset α) :
    Finset (Finset α) :=
  open Classical in
  F.powerset.filter (fun T ↦ ∃ A ∈ 𝒜, ∀ x ∈ F, x ∈ A ↔ x ∈ T)

/-- **Shattering Coefficient** `s(𝒜, n)` (Wasserman, Definition 22.19):
maximum trace cardinality over subsets of size `≤ n` (equals `max_{|F| = n} |𝒜_F|` whenever
`|α| ≥ n`). -/
noncomputable def shatterCoeff {α : Type*} (𝒜 : Set (Set α)) (n : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ F : Finset α, F.card ≤ n ∧ (traceFamily 𝒜 F).card = m}

/-- **Vapnik–Chervonenkis (VC) Dimension** (Wasserman, Definition 22.20):
`vcDim 𝒜 = sup { |F| : F finite and 𝒜 shatters F }` in `ℕ∞`. -/
noncomputable def vcDim {α : Type*} (𝒜 : Set (Set α)) : ℕ∞ :=
  ⨆ (F : Finset α) (_ : Shatters 𝒜 F), (F.card : ℕ∞)

lemma shatters_iff_traceFamily_eq_powerset {α : Type*} (𝒜 : Set (Set α)) (F : Finset α) :
    Shatters 𝒜 F ↔ traceFamily 𝒜 F = F.powerset := by
  classical
  constructor
  · intro h
    ext T
    simp only [traceFamily, Finset.mem_filter, Finset.mem_powerset, and_iff_left_iff_imp]
    exact h T
  · intro h T hT
    have hmem : T ∈ traceFamily 𝒜 F := h ▸ Finset.mem_powerset.mpr hT
    simp only [traceFamily, Finset.mem_filter] at hmem
    exact hmem.2

lemma card_traceFamily_le_two_pow {α : Type*} (𝒜 : Set (Set α)) (F : Finset α) :
    (traceFamily 𝒜 F).card ≤ 2 ^ F.card := by
  classical
  have hsub : traceFamily 𝒜 F ⊆ F.powerset := by
    unfold traceFamily
    exact Finset.filter_subset _ _
  exact (Finset.card_le_card hsub).trans_eq (Finset.card_powerset F)

lemma bddAbove_shatterCoeff_set {α : Type*} (𝒜 : Set (Set α)) (n : ℕ) :
    BddAbove {m : ℕ | ∃ F : Finset α, F.card ≤ n ∧ (traceFamily 𝒜 F).card = m} := by
  refine ⟨2 ^ n, ?_⟩
  rintro m ⟨F, hFn, rfl⟩
  exact (card_traceFamily_le_two_pow 𝒜 F).trans (Nat.pow_le_pow_right (by norm_num) hFn)

lemma card_traceFamily_le_shatterCoeff {α : Type*} (𝒜 : Set (Set α)) {F : Finset α}
    {n : ℕ} (hFn : F.card ≤ n) :
    (traceFamily 𝒜 F).card ≤ shatterCoeff 𝒜 n :=
  le_csSup (bddAbove_shatterCoeff_set 𝒜 n) ⟨F, hFn, rfl⟩

lemma card_le_vcDim_of_shatters {α : Type*} {𝒜 : Set (Set α)} {F : Finset α}
    (hF : Shatters 𝒜 F) : (F.card : ℕ∞) ≤ vcDim 𝒜 := by
  refine le_iSup₂ (f := fun (G : Finset α) (_ : Shatters 𝒜 G) ↦ (G.card : ℕ∞)) F hF

lemma card_le_of_shatters_of_vcDim_le {α : Type*} {𝒜 : Set (Set α)} {F : Finset α}
    {v : ℕ} (hF : Shatters 𝒜 F) (hv : vcDim 𝒜 ≤ v) : F.card ≤ v := by
  have hle : (F.card : ℕ∞) ≤ (v : ℕ∞) := (card_le_vcDim_of_shatters hF).trans hv
  exact Nat.cast_le.mp hle

private lemma sum_Iic_choose_le_add_one_pow (n v : ℕ) :
    ∑ k ∈ Finset.Iic v, n.choose k ≤ (n + 1) ^ v := by
  have hterm (k : ℕ) (hk : k ∈ Finset.Iic v) :
      n.choose k ≤ v.choose k * n ^ k := by
    have hk_le : k ≤ v := Finset.mem_Iic.mp hk
    have hch : 1 ≤ v.choose k := Nat.choose_pos hk_le
    calc n.choose k ≤ n ^ k := Nat.choose_le_pow n k
      _ = 1 * n ^ k := (one_mul _).symm
      _ ≤ v.choose k * n ^ k := Nat.mul_le_mul_right _ hch
  have hIic : Finset.Iic v = Finset.range (v + 1) := by
    ext k
    simp
  calc ∑ k ∈ Finset.Iic v, n.choose k
      ≤ ∑ k ∈ Finset.Iic v, v.choose k * n ^ k := Finset.sum_le_sum hterm
    _ = ∑ k ∈ Finset.range (v + 1), n ^ k * 1 ^ (v - k) * v.choose k := by
        rw [hIic]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp [mul_comm]
    _ = (n + 1) ^ v := (add_pow n 1 v).symm

private lemma fact_ge_two_pow_pred :
    ∀ k : ℕ, 1 ≤ k → (2 : ℝ) ^ (k - 1) ≤ (Nat.factorial k : ℝ)
  | 0, h => absurd h (by omega)
  | 1, _ => by norm_num
  | k + 2, _ => by
    have ih := fact_ge_two_pow_pred (k + 1) (by omega)
    have h1 : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 2)
    rw [Nat.factorial_succ, Nat.cast_mul]
    calc (2 : ℝ) ^ (k + 2 - 1) = 2 * 2 ^ (k + 1 - 1) := by
          rw [show k + 2 - 1 = (k + 1 - 1) + 1 by omega, pow_succ']
      _ ≤ ((k + 2 : ℕ) : ℝ) * (Nat.factorial (k + 1) : ℝ) :=
          mul_le_mul h1 ih (by positivity) (by positivity)

private lemma nat_le_two_pow_pred : ∀ v : ℕ, 1 ≤ v → (v : ℝ) ≤ (2 : ℝ) ^ (v - 1)
  | 0, h => absurd h (by omega)
  | 1, _ => by norm_num
  | v + 2, _ => by
    have ih := nat_le_two_pow_pred (v + 1) (by omega)
    have h1 : ((v + 2 : ℕ) : ℝ) ≤ 2 * ((v + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : v + 2 ≤ 2 * (v + 1))
    calc ((v + 2 : ℕ) : ℝ) ≤ 2 * ((v + 1 : ℕ) : ℝ) := h1
      _ ≤ 2 * (2 : ℝ) ^ (v + 1 - 1) := by linarith
      _ = (2 : ℝ) ^ (v + 2 - 1) := by
          rw [show v + 2 - 1 = (v + 1 - 1) + 1 by omega, pow_succ']

private lemma sum_Iic_choose_le_pow_add_one {n v : ℕ} (hn : 1 ≤ n) (hv : 1 ≤ v) :
    ∑ k ∈ Finset.Iic v, n.choose k ≤ n ^ v + 1 := by
  have hsplit : ∑ k ∈ Finset.Iic v, n.choose k = 1 + ∑ k ∈ Finset.Icc 1 v, n.choose k := by
    have hIic : Finset.Iic v = insert 0 (Finset.Icc 1 v) := by
      ext k
      simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hIic, Finset.sum_insert (by simp), Nat.choose_zero_right]
  rw [hsplit, Nat.add_comm 1]
  refine Nat.add_le_add_right ?_ 1
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hsum1 : ∑ k ∈ Finset.Icc 1 v, (1 : ℕ).choose k = 1 := by
      have hsub : Finset.Icc 1 v = insert 1 (Finset.Icc 2 v) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hsub, Finset.sum_insert (by simp), Nat.choose_self]
      have hzero : ∑ k ∈ Finset.Icc 2 v, (1 : ℕ).choose k = 0 :=
        Finset.sum_eq_zero fun k hk ↦ Nat.choose_eq_zero_of_lt ((Finset.mem_Icc.mp hk).1)
      rw [hzero, add_zero]
    rw [hsum1, one_pow]
  · rw [← Nat.cast_le (α := ℝ), Nat.cast_sum, Nat.cast_pow]
    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hterm (k : ℕ) (hk : k ∈ Finset.Icc 1 v) :
        (n.choose k : ℝ) ≤ (n : ℝ) ^ v / (2 : ℝ) ^ (v - 1) := by
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkv : k ≤ v := (Finset.mem_Icc.mp hk).2
      have hch : (n.choose k : ℝ) ≤ (n : ℝ) ^ k / (Nat.factorial k : ℝ) :=
        Nat.choose_le_pow_div k n
      have hfact : (2 : ℝ) ^ (k - 1) ≤ (Nat.factorial k : ℝ) := fact_ge_two_pow_pred k hk1
      have hpow : (2 : ℝ) ^ (v - k) ≤ (n : ℝ) ^ (v - k) :=
        pow_le_pow_left₀ (by norm_num) hnR (v - k)
      have hn_eq : (n : ℝ) ^ k * (n : ℝ) ^ (v - k) = (n : ℝ) ^ v := by
        rw [← pow_add, Nat.add_sub_of_le hkv]
      have h2_eq : (2 : ℝ) ^ (k - 1) * (2 : ℝ) ^ (v - k) = (2 : ℝ) ^ (v - 1) := by
        rw [← pow_add, show (k - 1) + (v - k) = v - 1 by omega]
      calc (n.choose k : ℝ)
          ≤ (n : ℝ) ^ k / (Nat.factorial k : ℝ) := hch
        _ = ((n : ℝ) ^ k * (n : ℝ) ^ (v - k)) /
              ((Nat.factorial k : ℝ) * (n : ℝ) ^ (v - k)) := by
            have hne : (n : ℝ) ^ (v - k) ≠ 0 := by positivity
            field_simp [hne]
        _ = (n : ℝ) ^ v / ((Nat.factorial k : ℝ) * (n : ℝ) ^ (v - k)) := by rw [hn_eq]
        _ ≤ (n : ℝ) ^ v / ((2 : ℝ) ^ (k - 1) * (2 : ℝ) ^ (v - k)) := by
            refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
            exact mul_le_mul hfact hpow (by positivity) (by positivity)
        _ = (n : ℝ) ^ v / (2 : ℝ) ^ (v - 1) := by rw [h2_eq]
    calc ∑ k ∈ Finset.Icc 1 v, (n.choose k : ℝ)
        ≤ ∑ _k ∈ Finset.Icc 1 v, (n : ℝ) ^ v / (2 : ℝ) ^ (v - 1) :=
          Finset.sum_le_sum hterm
      _ = ((v : ℝ) / (2 : ℝ) ^ (v - 1)) * (n : ℝ) ^ v := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          simp only [Nat.add_sub_cancel]
          ring
      _ ≤ 1 * (n : ℝ) ^ v := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [div_le_one (by positivity)]
          exact nat_le_two_pow_pred v hv
      _ = (n : ℝ) ^ v := one_mul _

/-- **Sauer–Shelah Lemma** (Wasserman, Theorem 22.21):
If `vcDim 𝒜 ≤ v`, then for every finite set `F` with `F.card ≤ n` (and hence for
`shatterCoeff 𝒜 n`):
1. `s(𝒜, n) ≤ ∑_{k=0}^v C(n, k)`,
2. `s(𝒜, n) ≤ (n + 1)^v`, and
3. if `1 ≤ n` and `1 ≤ v`, `s(𝒜, n) ≤ n^v + 1`. -/
theorem sauer_shelah_bound {α : Type*} {𝒜 : Set (Set α)} {v : ℕ} (hv : vcDim 𝒜 ≤ v)
    (n : ℕ) :
    shatterCoeff 𝒜 n ≤ ∑ k ∈ Finset.Iic v, n.choose k ∧
      shatterCoeff 𝒜 n ≤ (n + 1) ^ v ∧
      (1 ≤ n → 1 ≤ v → shatterCoeff 𝒜 n ≤ n ^ v + 1) := by
  classical
  have htrace (F : Finset α) (hFn : F.card ≤ n) :
      (traceFamily 𝒜 F).card ≤ ∑ k ∈ Finset.Iic v, n.choose k := by
    let toSub : Finset α → Finset F := fun T ↦ T.subtype (fun x ↦ x ∈ F)
    let subFam : Finset (Finset F) := (traceFamily 𝒜 F).image toSub
    have hinj : Set.InjOn toSub (traceFamily 𝒜 F : Set (Finset α)) := by
      intro T₁ hT₁ T₂ hT₂ heq
      have h1 : T₁ ⊆ F := (Finset.mem_filter.mp (Finset.mem_coe.mp hT₁)).1 |>
        Finset.mem_powerset.mp
      have h2 : T₂ ⊆ F := (Finset.mem_filter.mp (Finset.mem_coe.mp hT₂)).1 |>
        Finset.mem_powerset.mp
      ext x
      constructor <;> intro hx
      · have hxF : x ∈ F := h1 hx
        have hmem : (⟨x, hxF⟩ : F) ∈ toSub T₁ := Finset.mem_subtype.mpr hx
        rw [heq] at hmem
        exact Finset.mem_subtype.mp hmem
      · have hxF : x ∈ F := h2 hx
        have hmem : (⟨x, hxF⟩ : F) ∈ toSub T₂ := Finset.mem_subtype.mpr hx
        rw [← heq] at hmem
        exact Finset.mem_subtype.mp hmem
    have hcard_eq : (traceFamily 𝒜 F).card = subFam.card :=
      (Finset.card_image_of_injOn hinj).symm
    have hvc : subFam.vcDim ≤ v := by
      rw [Finset.vcDim]
      refine Finset.sup_le fun s hs ↦ ?_
      rw [Finset.mem_shatterer] at hs
      have hs_sh : Shatters 𝒜 (s.image Subtype.val) := by
        intro T hT
        let sT : Finset F := s.filter (fun x ↦ x.val ∈ T)
        have hsT_sub : sT ⊆ s := Finset.filter_subset _ _
        obtain ⟨u, hu_mem, hu_inter⟩ := hs hsT_sub
        rw [Finset.mem_image] at hu_mem
        rcases hu_mem with ⟨U, hU_trace, rfl⟩
        rw [traceFamily, Finset.mem_filter] at hU_trace
        rcases hU_trace.2 with ⟨A, hA_mem, hA_eq⟩
        refine ⟨A, hA_mem, fun x hx ↦ ?_⟩
        rw [Finset.mem_image] at hx
        rcases hx with ⟨y, hy_s, rfl⟩
        have hy_F : y.val ∈ F := y.property
        rw [hA_eq y.val hy_F]
        have hy_inter : y ∈ s ∩ toSub U ↔ y ∈ sT := by rw [hu_inter]
        simp only [toSub, Finset.mem_inter, Finset.mem_subtype, hy_s, true_and, sT,
          Finset.mem_filter] at hy_inter
        exact hy_inter
      have hcard_im : (s.image Subtype.val).card = s.card :=
        Finset.card_image_of_injective s Subtype.val_injective
      simpa [hcard_im] using card_le_of_shatters_of_vcDim_le hs_sh hv
    have hmath := Finset.card_le_card_shatterer subFam |>.trans
      (Finset.card_shatterer_le_sum_vcDim (𝒜 := subFam))
    rw [Fintype.card_coe] at hmath
    calc (traceFamily 𝒜 F).card = subFam.card := hcard_eq
      _ ≤ ∑ k ∈ Finset.Iic subFam.vcDim, F.card.choose k := hmath
      _ ≤ ∑ k ∈ Finset.Iic v, F.card.choose k :=
          Finset.sum_le_sum_of_subset (Finset.Iic_subset_Iic.mpr hvc)
      _ ≤ ∑ k ∈ Finset.Iic v, n.choose k :=
          Finset.sum_le_sum fun k _ ↦ Nat.choose_le_choose k hFn
  have h1 : shatterCoeff 𝒜 n ≤ ∑ k ∈ Finset.Iic v, n.choose k := by
    refine csSup_le ?_ ?_
    · exact ⟨(traceFamily 𝒜 ∅).card, ∅, Nat.zero_le n, rfl⟩
    · rintro m ⟨F, hFn, rfl⟩
      exact htrace F hFn
  exact ⟨h1, h1.trans (sum_Iic_choose_le_add_one_pow n v),
    fun hn1 hv1 ↦ h1.trans (sum_Iic_choose_le_pow_add_one hn1 hv1)⟩

/-- Classification error sets `{p : X × Bool | h p.1 ≠ p.2}` for a hypothesis class `H`. -/
def classErrorSets {X : Type*} (H : Set (X → Bool)) : Set (Set (X × Bool)) :=
  {E | ∃ h ∈ H, E = {p : X × Bool | h p.1 ≠ p.2}}

/-- Positive prediction sets `{x : X | h x = true}` for a hypothesis class `H`. -/
def classGraphSets {X : Type*} (H : Set (X → Bool)) : Set (Set X) :=
  {A | ∃ h ∈ H, A = {x : X | h x = true}}

lemma shatterCoeff_classErrorSets_le {X : Type*} (H : Set (X → Bool)) (n : ℕ) :
    shatterCoeff (classErrorSets H) n ≤ shatterCoeff (classGraphSets H) n := by
  classical
  refine csSup_le ⟨(traceFamily (classErrorSets H) ∅).card, ∅, Nat.zero_le n, rfl⟩ ?_
  rintro m ⟨F, hFn, rfl⟩
  let Fx : Finset X := F.image Prod.fst
  have hFx_le : Fx.card ≤ n := (Finset.card_image_le (f := Prod.fst)).trans hFn
  let mapSet : Finset X → Finset (X × Bool) :=
    fun U ↦ F.filter (fun p ↦ (p.1 ∈ U) ≠ (p.2 = true))
  have hsub :
      traceFamily (classErrorSets H) F ⊆ (traceFamily (classGraphSets H) Fx).image mapSet := by
    intro T hT
    rw [traceFamily, Finset.mem_filter] at hT
    rcases hT.2 with ⟨E, ⟨h, hh, rfl⟩, hT_eq⟩
    let U : Finset X := Fx.filter (fun x ↦ h x = true)
    have hU : U ∈ traceFamily (classGraphSets H) Fx := by
      rw [traceFamily, Finset.mem_filter]
      refine ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩
      refine ⟨{x | h x = true}, ⟨h, hh, rfl⟩, fun x hx ↦ ?_⟩
      simp [U, hx]
    rw [Finset.mem_image]
    refine ⟨U, hU, ?_⟩
    ext p
    simp only [mapSet, Finset.mem_filter]
    constructor
    · rintro ⟨hpF, hne⟩
      have h1 : h p.1 ≠ p.2 ↔ p ∈ T := hT_eq p hpF
      have hpx : p.1 ∈ Fx := Finset.mem_image_of_mem Prod.fst hpF
      have h2 : p.1 ∈ U ↔ h p.1 = true := by simp [U, hpx]
      cases hb : p.2 <;> cases hhx : h p.1 <;> simp_all
    · intro hpT
      have hpF : p ∈ F := (Finset.mem_powerset.mp hT.1) hpT
      have h1 : h p.1 ≠ p.2 ↔ p ∈ T := hT_eq p hpF
      have hpx : p.1 ∈ Fx := Finset.mem_image_of_mem Prod.fst hpF
      have h2 : p.1 ∈ U ↔ h p.1 = true := by simp [U, hpx]
      refine ⟨hpF, ?_⟩
      cases hb : p.2 <;> cases hhx : h p.1 <;> simp_all
  calc (traceFamily (classErrorSets H) F).card
      ≤ ((traceFamily (classGraphSets H) Fx).image mapSet).card := Finset.card_le_card hsub
    _ ≤ (traceFamily (classGraphSets H) Fx).card := Finset.card_image_le
    _ ≤ shatterCoeff (classGraphSets H) n :=
        card_traceFamily_le_shatterCoeff (classGraphSets H) hFx_le

end VCDimensionAndSauerShelah

section VCInequality

open scoped ENNReal
open ProbabilityTheory

/-- Empirical 0–1 classification risk evaluated directly on an `n`-sample tuple
`z : Fin n → X × Bool`. -/
noncomputable def empRiskSample {X : Type*} {n : ℕ} (z : Fin n → X × Bool) (h : X → Bool) :
    ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, classLoss h (z i)

lemma measurable_empRiskSample {X : Type*} [MeasurableSpace X] {n : ℕ} {h : X → Bool}
    (hh : Measurable h) : Measurable (fun z : Fin n → X × Bool ↦ empRiskSample z h) :=
  measurable_const.mul
    (Finset.measurable_sum _ fun i _ ↦ (measurable_classLoss hh).comp (measurable_pi_apply i))

private lemma classLoss_mem_Icc {X : Type*} (h : X → Bool) (p : X × Bool) :
    classLoss h p ∈ Set.Icc (0 : ℝ) 1 := by
  simp only [classLoss, Set.mem_Icc]
  split_ifs <;> norm_num

private lemma integral_empRiskSample {X : Type*} [MeasurableSpace X]
    (P : Measure (X × Bool)) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {h : X → Bool} (hh : Measurable h) :
    (Measure.pi (fun _ : Fin n ↦ P))[fun z ↦ empRiskSample z h] = classRisk P h := by
  let μn : Measure (Fin n → X × Bool) := Measure.pi (fun _ : Fin n ↦ P)
  have hintP : Integrable (classLoss h) P :=
    (memLp_of_bounded (ae_of_all _ (classLoss_mem_Icc h))
      (measurable_classLoss hh).aestronglyMeasurable 2).integrable one_le_two
  have hint_i (i : Fin n) : Integrable (fun z : Fin n → X × Bool ↦ classLoss h (z i)) μn :=
    (measurePreserving_eval (fun _ : Fin n ↦ P) i).integrable_comp_of_integrable hintP
  have hsum :
      ∫ z, empRiskSample z h ∂μn =
        (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ z, classLoss h (z i) ∂μn := by
    simp only [empRiskSample]
    rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hint_i i]
  have heach (i : Fin n) : ∫ z, classLoss h (z i) ∂μn = classRisk P h := by
    have hmp := measurePreserving_eval (fun _ : Fin n ↦ P) i
    calc ∫ z, classLoss h (z i) ∂μn
        = ∫ p, classLoss h p ∂(μn.map (fun z : Fin n → X × Bool ↦ z i)) :=
          (integral_map hmp.measurable.aemeasurable
            (measurable_classLoss hh).aestronglyMeasurable).symm
      _ = ∫ p, classLoss h p ∂P := by rw [hmp.map_eq]
      _ = classRisk P h := integral_classLoss_eq_classRisk P hh
  change ∫ z, empRiskSample z h ∂μn = classRisk P h
  rw [hsum]
  simp only [heach, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  field_simp [hn_ne]

private lemma variance_empRiskSample_le {X : Type*} [MeasurableSpace X]
    (P : Measure (X × Bool)) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {h : X → Bool} (hh : Measurable h) :
    variance (fun z : Fin n → X × Bool ↦ empRiskSample z h)
        (Measure.pi (fun _ : Fin n ↦ P)) ≤
      1 / (4 * (n : ℝ)) := by
  let μn : Measure (Fin n → X × Bool) := Measure.pi (fun _ : Fin n ↦ P)
  have hmemP : MemLp (classLoss h) 2 P :=
    memLp_of_bounded (ae_of_all _ (classLoss_mem_Icc h))
      (measurable_classLoss hh).aestronglyMeasurable 2
  have hvarP : variance (classLoss h) P ≤ 1 / 4 := by
    have hv := variance_le_sq_of_bounded (μ := P) (a := 0) (b := 1)
      (ae_of_all _ (classLoss_mem_Icc h)) (measurable_classLoss hh).aemeasurable
    norm_num at hv
    exact hv
  have hsum_pi :=
    @variance_sum_pi (Fin n) inferInstance (fun _ ↦ X × Bool) (fun _ ↦ inferInstance)
      (fun _ ↦ P) (fun _ ↦ inferInstance) (fun _ ↦ classLoss h) (fun _ ↦ hmemP)
  have hfun_eq :
      (∑ i : Fin n, fun z : Fin n → X × Bool ↦ classLoss h (z i)) =
        fun z ↦ ∑ i : Fin n, classLoss h (z i) := by
    ext z
    simp
  have hvar_sum :
      variance (fun z : Fin n → X × Bool ↦ ∑ i, classLoss h (z i)) μn =
        ∑ _i : Fin n, variance (classLoss h) P := by
    rw [← hfun_eq]
    exact hsum_pi
  have hscale :
      variance (fun z ↦ empRiskSample z h) μn =
        ((n : ℝ)⁻¹) ^ 2 *
          variance (fun z : Fin n → X × Bool ↦ ∑ i, classLoss h (z i)) μn := by
    simpa [empRiskSample] using
      variance_const_mul (n : ℝ)⁻¹
        (fun z : Fin n → X × Bool ↦ ∑ i, classLoss h (z i)) μn
  rw [hscale, hvar_sum]
  have hsum_le : ∑ _i : Fin n, variance (classLoss h) P ≤ (n : ℝ) * (1 / 4) := by
    calc ∑ _i : Fin n, variance (classLoss h) P
        ≤ ∑ _i : Fin n, (1 / 4 : ℝ) := Finset.sum_le_sum fun _ _ ↦ hvarP
      _ = (n : ℝ) * (1 / 4) := by simp
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  calc ((n : ℝ)⁻¹) ^ 2 * ∑ _i : Fin n, variance (classLoss h) P
      ≤ ((n : ℝ)⁻¹) ^ 2 * ((n : ℝ) * (1 / 4)) := by gcongr
    _ = 1 / (4 * (n : ℝ)) := by field_simp [hn_pos.ne']

private lemma chebyshev_empRiskSample {X : Type*} [MeasurableSpace X]
    (P : Measure (X × Bool)) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {h : X → Bool} (hh : Measurable h) {ε : ℝ} (hε : 0 < ε)
    (hbig : 2 ≤ (n : ℝ) * ε ^ 2) :
    let μn : Measure (Fin n → X × Bool) := Measure.pi (fun _ : Fin n ↦ P)
    (2⁻¹ : ℝ≥0∞) ≤ μn {z | |empRiskSample z h - classRisk P h| < ε / 2} := by
  intro μn
  have hmem : MemLp (fun z : Fin n → X × Bool ↦ empRiskSample z h) 2 μn := by
    refine memLp_of_bounded (a := 0) (b := 1) (ae_of_all _ fun z ↦ ?_)
      (measurable_empRiskSample hh).aestronglyMeasurable 2
    have h0 : 0 ≤ empRiskSample z h := by
      simp only [empRiskSample]
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ?_)
      exact (classLoss_mem_Icc h (z i)).1
    have h1 : empRiskSample z h ≤ 1 := by
      simp only [empRiskSample]
      calc (n : ℝ)⁻¹ * ∑ i : Fin n, classLoss h (z i)
          ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, (1 : ℝ) := by
            gcongr with i _
            exact (classLoss_mem_Icc h (z i)).2
        _ = (n : ℝ)⁻¹ * (n : ℝ) := by simp
        _ = 1 := inv_mul_cancel₀ (Nat.cast_pos.mpr hn).ne'
    exact ⟨h0, h1⟩
  have hcheb := AllOfStatistics.Ch04.chebyshev_inequality (μ := μn) hmem (half_pos hε)
  rw [integral_empRiskSample P hn hh] at hcheb
  have hvar := variance_empRiskSample_le P hn hh
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hdiv :
      variance (fun z : Fin n → X × Bool ↦ empRiskSample z h) μn / (ε / 2) ^ 2 ≤
        1 / 2 := by
    calc variance (fun z : Fin n → X × Bool ↦ empRiskSample z h) μn / (ε / 2) ^ 2
        ≤ (1 / (4 * (n : ℝ))) / (ε / 2) ^ 2 := by gcongr
      _ = 1 / ((n : ℝ) * ε ^ 2) := by
          field_simp [hn_pos.ne', hε.ne']
          norm_num
      _ ≤ 1 / 2 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hbig
  have hbad_le : μn.real {z | ε / 2 ≤ |empRiskSample z h - classRisk P h|} ≤ 1 / 2 :=
    hcheb.trans hdiv
  have hgood_meas :
      MeasurableSet {z : Fin n → X × Bool | |empRiskSample z h - classRisk P h| < ε / 2} :=
    measurableSet_lt (continuous_abs.measurable.comp ((measurable_empRiskSample hh).sub_const _))
      measurable_const
  have hcompl :
      {z : Fin n → X × Bool | |empRiskSample z h - classRisk P h| < ε / 2}ᶜ =
        {z : Fin n → X × Bool | ε / 2 ≤ |empRiskSample z h - classRisk P h|} := by
    ext z
    simp
  have hsum := measureReal_add_measureReal_compl hgood_meas (μ := μn)
  rw [probReal_univ, hcompl] at hsum
  have hgood_real : 1 / 2 ≤ μn.real {z | |empRiskSample z h - classRisk P h| < ε / 2} := by
    linarith
  have hle :
      ENNReal.ofReal (1 / 2 : ℝ) ≤ μn {z | |empRiskSample z h - classRisk P h| < ε / 2} := by
    calc ENNReal.ofReal (1 / 2 : ℝ)
        ≤ ENNReal.ofReal (μn.real {z | |empRiskSample z h - classRisk P h| < ε / 2}) :=
          ENNReal.ofReal_le_ofReal hgood_real
      _ = μn {z | |empRiskSample z h - classRisk P h| < ε / 2} := by
          rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hhalf_eq : ENNReal.ofReal (1 / 2 : ℝ) = (2⁻¹ : ℝ≥0∞) := by
    rw [show (1 / 2 : ℝ) = ((2 : ℕ) : ℝ)⁻¹ by norm_num,
      ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  exact hhalf_eq ▸ hle

private lemma vc_symmetrization {X : Type*} [MeasurableSpace X]
    (P : Measure (X × Bool)) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    (H : Set (X → Bool)) (hH : ∀ h ∈ H, Measurable h) {ε : ℝ} (hε : 0 < ε)
    (hbig : 2 ≤ (n : ℝ) * ε ^ 2)
    (hBad1 :
      MeasurableSet {z : Fin n → X × Bool |
        ∃ h ∈ H, ε ≤ |empRiskSample z h - classRisk P h|})
    (hBad2 : MeasurableSet
      {p : (Fin n → X × Bool) × (Fin n → X × Bool) |
        ∃ h ∈ H, ε / 2 ≤ |empRiskSample p.1 h - empRiskSample p.2 h|}) :
    let μn : Measure (Fin n → X × Bool) := Measure.pi (fun _ : Fin n ↦ P)
    μn.real {z | ∃ h ∈ H, ε ≤ |empRiskSample z h - classRisk P h|} ≤
      2 * (μn.prod μn).real
        {p | ∃ h ∈ H, ε / 2 ≤ |empRiskSample p.1 h - empRiskSample p.2 h|} := by
  intro μn
  let Bad1 : Set (Fin n → X × Bool) :=
    {z | ∃ h ∈ H, ε ≤ |empRiskSample z h - classRisk P h|}
  let Bad2 : Set ((Fin n → X × Bool) × (Fin n → X × Bool)) :=
    {p | ∃ h ∈ H, ε / 2 ≤ |empRiskSample p.1 h - empRiskSample p.2 h|}
  have hprod : (μn.prod μn) Bad2 = ∫⁻ z, μn (Prod.mk z ⁻¹' Bad2) ∂μn :=
    Measure.prod_apply hBad2
  have hpt (z : Fin n → X × Bool) :
      Bad1.indicator (fun _ ↦ (2⁻¹ : ℝ≥0∞)) z ≤ μn (Prod.mk z ⁻¹' Bad2) := by
    by_cases hz : z ∈ Bad1
    · rw [Set.indicator_of_mem hz]
      rcases hz with ⟨h, hh, hge⟩
      let Good : Set (Fin n → X × Bool) := {z' | |empRiskSample z' h - classRisk P h| < ε / 2}
      have hsub : Good ⊆ Prod.mk z ⁻¹' Bad2 := by
        intro z' hz'
        have hz_lt : |empRiskSample z' h - classRisk P h| < ε / 2 := hz'
        refine ⟨h, hh, ?_⟩
        have htri :
            |empRiskSample z h - classRisk P h| ≤
              |empRiskSample z h - empRiskSample z' h| +
                |empRiskSample z' h - classRisk P h| :=
          abs_sub_le (empRiskSample z h) (empRiskSample z' h) (classRisk P h)
        linarith
      exact (chebyshev_empRiskSample P hn (hH h hh) hε hbig).trans (measure_mono hsub)
    · rw [Set.indicator_of_notMem hz]
      exact bot_le
  have hlint : (2⁻¹ : ℝ≥0∞) * μn Bad1 ≤ (μn.prod μn) Bad2 := by
    calc (2⁻¹ : ℝ≥0∞) * μn Bad1
        = ∫⁻ z, Bad1.indicator (fun _ ↦ (2⁻¹ : ℝ≥0∞)) z ∂μn :=
          (lintegral_indicator_const hBad1 (2⁻¹ : ℝ≥0∞)).symm
      _ ≤ ∫⁻ z, μn (Prod.mk z ⁻¹' Bad2) ∂μn := lintegral_mono hpt
      _ = (μn.prod μn) Bad2 := hprod.symm
  have hle_enn : μn Bad1 ≤ 2 * (μn.prod μn) Bad2 := by
    have hmul : (2 : ℝ≥0∞) * ((2⁻¹ : ℝ≥0∞) * μn Bad1) ≤ 2 * (μn.prod μn) Bad2 :=
      mul_le_mul_right hlint (2 : ℝ≥0∞)
    have h2 : (2 : ℝ≥0∞) * 2⁻¹ = 1 := ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
    simpa [← mul_assoc, h2] using hmul
  calc μn.real Bad1
      = (μn Bad1).toReal := rfl
    _ ≤ (2 * (μn.prod μn) Bad2).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) (measure_ne_top _ _)) hle_enn
    _ = 2 * (μn.prod μn).real Bad2 := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat]
        rfl

private def swapPair {X : Type*} {n : ℕ} (σ : Fin n → Bool)
    (p : (Fin n → X × Bool) × (Fin n → X × Bool)) :
    (Fin n → X × Bool) × (Fin n → X × Bool) :=
  (fun i ↦ if σ i then p.2 i else p.1 i, fun i ↦ if σ i then p.1 i else p.2 i)

private def swapSum {n : ℕ} (σ : Fin n → Bool) : Fin n ⊕ Fin n ≃ Fin n ⊕ Fin n where
  toFun
    | .inl i => if σ i then .inr i else .inl i
    | .inr i => if σ i then .inl i else .inr i
  invFun
    | .inl i => if σ i then .inr i else .inl i
    | .inr i => if σ i then .inl i else .inr i
  left_inv x := by rcases x with i | i <;> cases h : σ i <;> simp [h]
  right_inv x := by rcases x with i | i <;> cases h : σ i <;> simp [h]

private def swapPairEquiv {X : Type*} [MeasurableSpace X] {n : ℕ} (σ : Fin n → Bool) :
    ((Fin n → X × Bool) × (Fin n → X × Bool)) ≃ᵐ
      ((Fin n → X × Bool) × (Fin n → X × Bool)) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin n ↦ X × Bool)).symm.trans
    ((MeasurableEquiv.piCongrLeft (fun _ : Fin n ⊕ Fin n ↦ X × Bool) (swapSum σ)).trans
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin n ↦ X × Bool)))

private lemma swapPairEquiv_eq {X : Type*} [MeasurableSpace X] {n : ℕ} (σ : Fin n → Bool)
    (p : (Fin n → X × Bool) × (Fin n → X × Bool)) :
    swapPairEquiv σ p = swapPair σ p := by
  refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;>
    · simp only [swapPairEquiv, MeasurableEquiv.trans_apply,
        MeasurableEquiv.coe_sumPiEquivProdPi, MeasurableEquiv.coe_piCongrLeft,
        MeasurableEquiv.coe_sumPiEquivProdPi_symm, Equiv.sumPiEquivProdPi_apply,
        Equiv.piCongrLeft_apply_eq_cast, Equiv.sumPiEquivProdPi_symm_apply]
      cases h : σ i <;> simp [swapPair, swapSum, h]

private lemma measurePreserving_swapPair {X : Type*} [MeasurableSpace X]
    (P : Measure (X × Bool)) [IsProbabilityMeasure P] {n : ℕ} (σ : Fin n → Bool) :
    let μn : Measure (Fin n → X × Bool) := Measure.pi (fun _ : Fin n ↦ P)
    MeasurePreserving (swapPair σ) (μn.prod μn) (μn.prod μn) := by
  intro μn
  have h1 := measurePreserving_sumPiEquivProdPi_symm
    (X := fun _ : Fin n ⊕ Fin n ↦ X × Bool) (fun _ ↦ P)
  have h2 := measurePreserving_piCongrLeft
    (α := fun _ : Fin n ⊕ Fin n ↦ X × Bool) (fun _ ↦ P) (swapSum σ)
  have h3 := measurePreserving_sumPiEquivProdPi
    (X := fun _ : Fin n ⊕ Fin n ↦ X × Bool) (fun _ ↦ P)
  have hcomp : MeasurePreserving (swapPairEquiv σ) (μn.prod μn) (μn.prod μn) :=
    h3.comp (h2.comp h1)
  have heq : swapPair (X := X) σ = ⇑(swapPairEquiv (X := X) σ) :=
    (funext (swapPairEquiv_eq σ)).symm
  rw [heq]
  exact hcomp

private noncomputable def bernHalf : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.count

private lemma isProbabilityMeasure_bernHalf : IsProbabilityMeasure bernHalf := by
  refine ⟨?_⟩
  rw [bernHalf, smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_natCard,
    Nat.card_eq_fintype_card, Fintype.card_bool]
  norm_num
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private lemma radProb_bound_on_sample {X : Type*} {n : ℕ} (hn : 0 < n)
    (H : Set (X → Bool)) {ε : ℝ} (hε : 0 < ε) (z z' : Fin n → X × Bool) :
    let radProb : Measure (Fin n → Bool) := Measure.pi (fun _ : Fin n ↦ bernHalf)
    radProb.real
        {σ | ∃ h ∈ H, ε / 2 ≤ |empRiskSample (swapPair σ (z, z')).1 h -
          empRiskSample (swapPair σ (z, z')).2 h|} ≤
      (shatterCoeff (classErrorSets H) (2 * n) : ℝ) *
        (2 * Real.exp (-(n : ℝ) * ε ^ 2 / 8)) := by
  classical
  intro radProb
  have _ : IsProbabilityMeasure bernHalf := isProbabilityMeasure_bernHalf
  let Fp : Finset (X × Bool) := Finset.univ.image z ∪ Finset.univ.image z'
  have hFp_card : Fp.card ≤ 2 * n := by
    calc Fp.card ≤ (Finset.univ.image z).card + (Finset.univ.image z').card :=
          Finset.card_union_le _ _
      _ ≤ (Finset.univ : Finset (Fin n)).card + (Finset.univ : Finset (Fin n)).card :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * n := by simp [two_mul]
  let radTerm (T : Finset (X × Bool)) (i : Fin n) (σ : Fin n → Bool) : ℝ :=
    (if σ i then (-1 : ℝ) else 1) *
      ((if z i ∈ T then (1 : ℝ) else 0) - (if z' i ∈ T then (1 : ℝ) else 0))
  have hsub :
      {σ : Fin n → Bool | ∃ h ∈ H, ε / 2 ≤ |empRiskSample (swapPair σ (z, z')).1 h -
          empRiskSample (swapPair σ (z, z')).2 h|} ⊆
        ⋃ T ∈ traceFamily (classErrorSets H) Fp,
          {σ : Fin n → Bool | ε / 2 ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, radTerm T i σ|} := by
    rintro σ ⟨h, hh, hge⟩
    let T : Finset (X × Bool) := Fp.filter (fun p ↦ h p.1 ≠ p.2)
    have hT_mem : T ∈ traceFamily (classErrorSets H) Fp := by
      rw [traceFamily, Finset.mem_filter]
      refine ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩
      refine ⟨{p : X × Bool | h p.1 ≠ p.2}, ⟨h, hh, rfl⟩, fun p hp ↦ ?_⟩
      simp [T, hp]
    refine Set.mem_iUnion₂.mpr ⟨T, hT_mem, ?_⟩
    have heq_diff :
        empRiskSample (swapPair σ (z, z')).1 h - empRiskSample (swapPair σ (z, z')).2 h =
          (n : ℝ)⁻¹ * ∑ i : Fin n, radTerm T i σ := by
      simp only [empRiskSample, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hzi : z i ∈ Fp :=
        Finset.mem_union_left _ (Finset.mem_image_of_mem z (Finset.mem_univ i))
      have hz'i : z' i ∈ Fp :=
        Finset.mem_union_right _ (Finset.mem_image_of_mem z' (Finset.mem_univ i))
      have hT1 : classLoss h (z i) = if z i ∈ T then 1 else 0 := by
        simp [classLoss, T, hzi]
      have hT2 : classLoss h (z' i) = if z' i ∈ T then 1 else 0 := by
        simp [classLoss, T, hz'i]
      cases hσ : σ i <;> simp [swapPair, radTerm, hσ, hT1, hT2]
    simpa [heq_diff] using hge
  have hT_bound (T : Finset (X × Bool)) :
      radProb.real {σ | ε / 2 ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, radTerm T i σ|} ≤
        2 * Real.exp (-(n : ℝ) * ε ^ 2 / 8) := by
    have hcoord_indep : iIndepFun (fun i (σ : Fin n → Bool) ↦ σ i) radProb :=
      iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)
    have hR_indep : iIndepFun (radTerm T) radProb :=
      hcoord_indep.comp
        (fun i b ↦ (if b then (-1 : ℝ) else 1) *
          ((if z i ∈ T then (1 : ℝ) else 0) - (if z' i ∈ T then (1 : ℝ) else 0)))
        (fun _ ↦ measurable_of_countable _)
    have hR_meas (i : Fin n) : AEMeasurable (radTerm T i) radProb :=
      (measurable_of_countable _).aemeasurable
    have hR_bd (i : Fin n) : ∀ᵐ σ ∂radProb, radTerm T i σ ∈ Set.Icc (-1 : ℝ) 1 := by
      refine ae_of_all _ fun σ ↦ ?_
      simp only [radTerm, Set.mem_Icc]
      split_ifs <;> norm_num
    have hR_mean (i : Fin n) : radProb[radTerm T i] = 0 := by
      let c : ℝ := (if z i ∈ T then (1 : ℝ) else 0) - (if z' i ∈ T then (1 : ℝ) else 0)
      let g : Bool → ℝ := fun b ↦ (if b then (-1 : ℝ) else 1) * c
      have hmp := measurePreserving_eval (fun _ : Fin n ↦ bernHalf) i
      change ∫ σ, g (σ i) ∂radProb = 0
      calc ∫ σ, g (σ i) ∂radProb
          = ∫ b, g b ∂(radProb.map (fun σ : Fin n → Bool ↦ σ i)) :=
            (integral_map hmp.measurable.aemeasurable
              (measurable_of_countable g).aestronglyMeasurable).symm
        _ = ∫ b, g b ∂bernHalf := by rw [hmp.map_eq]
        _ = 0 := by
            rw [bernHalf, integral_smul_measure, integral_fintype Integrable.of_finite]
            simp [g]
    have hhoeff := AllOfStatistics.Ch04.hoeffding_inequality_mean_const_mean hn hR_indep hR_meas
      hR_bd hR_mean (by positivity : 0 ≤ ε / 2)
    have hhoeff' :
        radProb.real {σ | ε / 2 ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, radTerm T i σ|} ≤
          2 * Real.exp (-2 * (n : ℝ) * (ε / 2) ^ 2 / (1 - -1) ^ 2) := by
      simpa [sub_zero] using hhoeff
    have hexp :
        2 * Real.exp (-2 * (n : ℝ) * (ε / 2) ^ 2 / (1 - -1) ^ 2) =
          2 * Real.exp (-(n : ℝ) * ε ^ 2 / 8) := by
      congr 2
      ring
    exact hhoeff'.trans_eq hexp
  calc radProb.real
        {σ | ∃ h ∈ H, ε / 2 ≤ |empRiskSample (swapPair σ (z, z')).1 h -
          empRiskSample (swapPair σ (z, z')).2 h|}
      ≤ radProb.real
          (⋃ T ∈ traceFamily (classErrorSets H) Fp,
            {σ | ε / 2 ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, radTerm T i σ|}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ T ∈ traceFamily (classErrorSets H) Fp,
          radProb.real {σ | ε / 2 ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, radTerm T i σ|} :=
        measureReal_biUnion_finset_le (traceFamily (classErrorSets H) Fp) _
    _ ≤ ∑ _T ∈ traceFamily (classErrorSets H) Fp,
          (2 * Real.exp (-(n : ℝ) * ε ^ 2 / 8)) :=
        Finset.sum_le_sum fun T _ ↦ hT_bound T
    _ = ((traceFamily (classErrorSets H) Fp).card : ℝ) *
          (2 * Real.exp (-(n : ℝ) * ε ^ 2 / 8)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (shatterCoeff (classErrorSets H) (2 * n) : ℝ) *
          (2 * Real.exp (-(n : ℝ) * ε ^ 2 / 8)) := by
        gcongr
        exact Nat.cast_le.mpr (card_traceFamily_le_shatterCoeff (classErrorSets H) hFp_card)

private lemma radProb_finset_eq_card_div {n : ℕ} (F : Finset (Fin n → Bool)) :
    let radProb : Measure (Fin n → Bool) := Measure.pi (fun _ : Fin n ↦ bernHalf)
    ((2 ^ n : ℕ) : ℝ≥0∞) * radProb (F : Set (Fin n → Bool)) = (F.card : ℝ≥0∞) := by
  intro radProb
  have _ : IsProbabilityMeasure bernHalf := isProbabilityMeasure_bernHalf
  have hsingle (σ : Fin n → Bool) : radProb {σ} = (2⁻¹ : ℝ≥0∞) ^ n := by
    have hpi : ({σ} : Set (Fin n → Bool)) = Set.univ.pi (fun i ↦ ({σ i} : Set Bool)) := by
      ext τ
      simp [funext_iff]
    rw [hpi, Measure.pi_pi]
    simp [bernHalf, smul_apply, smul_eq_mul]
  have hsum : radProb (F : Set (Fin n → Bool)) = ∑ σ ∈ F, radProb {σ} := by
    rw [← measure_biUnion_finset]
    · congr 1
      ext σ
      simp
    · intro σ _ τ _ hne
      exact Set.disjoint_singleton.mpr hne
    · intro σ _
      exact measurableSet_singleton σ
  rw [hsum]
  simp only [hsingle, Finset.sum_const, nsmul_eq_mul]
  have hmul_one : ((2 ^ n : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ n = 1 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]
    rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]
  calc ((2 ^ n : ℕ) : ℝ≥0∞) * ((F.card : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ n)
      = (F.card : ℝ≥0∞) *
          (((2 ^ n : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ n) := by ring
    _ = (F.card : ℝ≥0∞) := by rw [hmul_one, mul_one]

/-- **VC Inequality (Measurable Supremum Version)** (Wasserman, Theorem 22.18):
For `n > 0` i.i.d. observations `Sᵢ ~ P`, any hypothesis class `H` of measurable binary
classifiers whose single-sample and ghost-sample supremum deviation events are measurable, and
any `ε > 0`,
`P(∃ h ∈ H, |L̂ₙ(h) - L(h)| ≥ ε) ≤ 4 s(𝒜_err, 2n) exp(-n ε² / 8)`. -/
theorem vc_inequality_of_measurable {Ω X : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : Measure (X × Bool)} [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {S : Fin n → Ω → X × Bool} (hS : ∀ i, HasLaw (S i) P μ) (h_indep : iIndepFun S μ)
    (H : Set (X → Bool)) (hH : ∀ h ∈ H, Measurable h) {ε : ℝ} (hε : 0 < ε)
    (hBad1 :
      MeasurableSet {z : Fin n → X × Bool |
        ∃ h ∈ H, ε ≤ |empRiskSample z h - classRisk P h|})
    (hBad2 : MeasurableSet
      {p : (Fin n → X × Bool) × (Fin n → X × Bool) |
        ∃ h ∈ H, ε / 2 ≤ |empRiskSample p.1 h - empRiskSample p.2 h|}) :
    μ.real {ω | ∃ h ∈ H, ε ≤ |empiricalClassRisk S h ω - classRisk P h|} ≤
      4 * (shatterCoeff (classErrorSets H) (2 * n) : ℝ) * Real.exp (-(n : ℝ) * ε ^ 2 / 8) := by
  let μn : Measure (Fin n → X × Bool) := Measure.pi (fun _ : Fin n ↦ P)
  let Bad1 : Set (Fin n → X × Bool) :=
    {z | ∃ h ∈ H, ε ≤ |empRiskSample z h - classRisk P h|}
  have hlaw : HasLaw (fun ω i ↦ S i ω) μn μ := h_indep.hasLaw_pi hS
  have hpre :
      {ω | ∃ h ∈ H, ε ≤ |empiricalClassRisk S h ω - classRisk P h|} =
        (fun ω i ↦ S i ω) ⁻¹' Bad1 :=
    rfl
  have hmeas_eq : μ.real ((fun ω i ↦ S i ω) ⁻¹' Bad1) = μn.real Bad1 := by
    rw [measureReal_def, measureReal_def,
      ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable hBad1, hlaw.map_eq]
  rw [hpre, hmeas_eq]
  by_cases hH_ne : H.Nonempty
  · by_cases hbig : 2 ≤ (n : ℝ) * ε ^ 2
    · let Bad2 : Set ((Fin n → X × Bool) × (Fin n → X × Bool)) :=
        {p | ∃ h ∈ H, ε / 2 ≤ |empRiskSample p.1 h - empRiskSample p.2 h|}
      have hsymm := vc_symmetrization P hn H hH hε hbig hBad1 hBad2
      let C : ℝ :=
        (shatterCoeff (classErrorSets H) (2 * n) : ℝ) * (2 * Real.exp (-(n : ℝ) * ε ^ 2 / 8))
      have hC_nonneg : 0 ≤ C := by positivity
      let radProb : Measure (Fin n → Bool) := Measure.pi (fun _ : Fin n ↦ bernHalf)
      have _ : IsProbabilityMeasure bernHalf := isProbabilityMeasure_bernHalf
      have hsum_mp :
          ((2 ^ n : ℕ) : ℝ≥0∞) * (μn.prod μn) Bad2 =
            ∑ σ : Fin n → Bool, (μn.prod μn) (swapPair σ ⁻¹' Bad2) := by
        have hconst (σ : Fin n → Bool) :
            (μn.prod μn) (swapPair σ ⁻¹' Bad2) = (μn.prod μn) Bad2 :=
          (measurePreserving_swapPair P σ).measure_preimage hBad2.nullMeasurableSet
        simp [hconst]
      have hsum_lint :
          ∑ σ : Fin n → Bool, (μn.prod μn) (swapPair σ ⁻¹' Bad2) =
            ∫⁻ p, ∑ σ : Fin n → Bool,
                (swapPair σ ⁻¹' Bad2).indicator (fun _ ↦ (1 : ℝ≥0∞)) p
              ∂(μn.prod μn) := by
        have hind (σ : Fin n → Bool) :
            (μn.prod μn) (swapPair σ ⁻¹' Bad2) =
              ∫⁻ p, (swapPair σ ⁻¹' Bad2).indicator (fun _ ↦ (1 : ℝ≥0∞)) p
                ∂(μn.prod μn) :=
          (lintegral_indicator_one
            ((measurePreserving_swapPair P σ).measurable hBad2)).symm
        simp_rw [hind]
        rw [← lintegral_finsetSum]
        intro σ _
        exact measurable_one.indicator ((measurePreserving_swapPair P σ).measurable hBad2)
      have hpt (p : (Fin n → X × Bool) × (Fin n → X × Bool)) :
          (∑ σ : Fin n → Bool,
              (swapPair σ ⁻¹' Bad2).indicator (fun _ ↦ (1 : ℝ≥0∞)) p) ≤
            ((2 ^ n : ℕ) : ℝ≥0∞) * ENNReal.ofReal C := by
        classical
        let Fp : Finset (Fin n → Bool) := Finset.univ.filter (fun σ ↦ swapPair σ p ∈ Bad2)
        have hsum_card :
            (∑ σ : Fin n → Bool,
                (swapPair σ ⁻¹' Bad2).indicator (fun _ ↦ (1 : ℝ≥0∞)) p) =
              (Fp.card : ℝ≥0∞) := by
          have hcond (σ : Fin n → Bool) :
              (swapPair σ ⁻¹' Bad2).indicator (fun _ ↦ (1 : ℝ≥0∞)) p =
                if σ ∈ Fp then (1 : ℝ≥0∞) else 0 := by
            by_cases hσ : σ ∈ Fp
            · have hσ' : p ∈ swapPair σ ⁻¹' Bad2 := (Finset.mem_filter.mp hσ).2
              simp [hσ', hσ]
            · have hσ' : p ∉ swapPair σ ⁻¹' Bad2 :=
                fun hp ↦ hσ (Finset.mem_filter.mpr ⟨by simp, hp⟩)
              simp [hσ', hσ]
          simp_rw [hcond, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
        rw [hsum_card, ← radProb_finset_eq_card_div Fp]
        have hrad_le : radProb (Fp : Set (Fin n → Bool)) ≤ ENNReal.ofReal C := by
          have hbd := radProb_bound_on_sample hn H hε p.1 p.2
          have hset_eq :
              (Fp : Set (Fin n → Bool)) =
                {σ | ∃ h ∈ H, ε / 2 ≤ |empRiskSample (swapPair σ (p.1, p.2)).1 h -
                  empRiskSample (swapPair σ (p.1, p.2)).2 h|} := by
            ext σ
            simp [Fp, Bad2]
          have hrad_real : radProb.real (Fp : Set (Fin n → Bool)) ≤ C := hset_eq ▸ hbd
          calc radProb (Fp : Set (Fin n → Bool))
              = ENNReal.ofReal (radProb.real (Fp : Set (Fin n → Bool))) := by
                rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
            _ ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal hrad_real
        exact mul_le_mul_right hrad_le ((2 ^ n : ℕ) : ℝ≥0∞)
      have hprod_le_enn :
          ((2 ^ n : ℕ) : ℝ≥0∞) * (μn.prod μn) Bad2 ≤
            ((2 ^ n : ℕ) : ℝ≥0∞) * ENNReal.ofReal C := by
        rw [hsum_mp, hsum_lint]
        calc ∫⁻ p, ∑ σ : Fin n → Bool,
              (swapPair σ ⁻¹' Bad2).indicator (fun _ ↦ (1 : ℝ≥0∞)) p ∂(μn.prod μn)
            ≤ ∫⁻ _p, ((2 ^ n : ℕ) : ℝ≥0∞) * ENNReal.ofReal C ∂(μn.prod μn) :=
              lintegral_mono hpt
          _ = ((2 ^ n : ℕ) : ℝ≥0∞) * ENNReal.ofReal C := by
              rw [lintegral_const, measure_univ, mul_one]
      have hpow_ne0 : ((2 ^ n : ℕ) : ℝ≥0∞) ≠ 0 := by positivity
      have hpow_netop : ((2 ^ n : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
      have hbad2_enn : (μn.prod μn) Bad2 ≤ ENNReal.ofReal C :=
        (ENNReal.mul_le_mul_iff_right hpow_ne0 hpow_netop).mp hprod_le_enn
      have hbad2_real : (μn.prod μn).real Bad2 ≤ C :=
        ENNReal.toReal_le_of_le_ofReal hC_nonneg hbad2_enn
      calc μn.real Bad1
          ≤ 2 * (μn.prod μn).real Bad2 := hsymm
        _ ≤ 2 * C := by gcongr
        _ = 4 * (shatterCoeff (classErrorSets H) (2 * n) : ℝ) *
              Real.exp (-(n : ℝ) * ε ^ 2 / 8) := by
            simp only [C]
            ring
    · push Not at hbig
      rcases hH_ne with ⟨h0, hh0⟩
      have hs_ge1 : (1 : ℝ) ≤ (shatterCoeff (classErrorSets H) (2 * n) : ℝ) := by
        have hmem0 : ∅ ∈ traceFamily (classErrorSets H) ∅ := by
          classical
          rw [traceFamily, Finset.mem_filter]
          refine ⟨Finset.mem_powerset.mpr Subset.rfl, ?_⟩
          refine ⟨{p : X × Bool | h0 p.1 ≠ p.2}, ⟨h0, hh0, rfl⟩, ?_⟩
          intro _ hx
          exact absurd hx (by simp)
        have h1 : 1 ≤ (traceFamily (classErrorSets H) ∅).card :=
          Finset.card_pos.mpr ⟨∅, hmem0⟩
        have hle :=
          h1.trans (card_traceFamily_le_shatterCoeff (classErrorSets H) (Nat.zero_le (2 * n)))
        exact_mod_cast hle
      have hexp_ge : (3 / 4 : ℝ) ≤ Real.exp (-(n : ℝ) * ε ^ 2 / 8) := by
        have h1 : (3 / 4 : ℝ) ≤ Real.exp (-1 / 4 : ℝ) := by
          linarith [Real.add_one_le_exp (-1 / 4 : ℝ)]
        have h2 : (-1 / 4 : ℝ) ≤ -(n : ℝ) * ε ^ 2 / 8 := by linarith
        exact h1.trans (Real.exp_le_exp.mpr h2)
      have hprob1 : μn.real Bad1 ≤ 1 := measureReal_le_one
      calc μn.real Bad1 ≤ 1 := hprob1
        _ ≤ 3 := by norm_num
        _ = 4 * 1 * (3 / 4) := by norm_num
        _ ≤ 4 * (shatterCoeff (classErrorSets H) (2 * n) : ℝ) *
              Real.exp (-(n : ℝ) * ε ^ 2 / 8) := by
            gcongr
  · have hempty : Bad1 = ∅ := by
      ext z
      simp only [Bad1, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro h hh
      exact absurd ⟨h, hh⟩ hH_ne
    rw [hempty, measureReal_empty]
    positivity

/-- **VC Inequality (Countable Class, Graph Shattering Coefficient)** (Wasserman, Theorem 22.18):
When `H` is countable (requiring no extra supremum measurability hypotheses),
`P(∃ h ∈ H, |L̂ₙ(h) - L(h)| ≥ ε) ≤ 4 s(𝒜_H, 2n) exp(-n ε² / 8)`. -/
theorem vc_inequality_countable {Ω X : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : Measure (X × Bool)} [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {S : Fin n → Ω → X × Bool} (hS : ∀ i, HasLaw (S i) P μ) (h_indep : iIndepFun S μ)
    (H : Set (X → Bool)) (hH_cnt : H.Countable) (hH : ∀ h ∈ H, Measurable h)
    {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ∃ h ∈ H, ε ≤ |empiricalClassRisk S h ω - classRisk P h|} ≤
      4 * (shatterCoeff (classGraphSets H) (2 * n) : ℝ) * Real.exp (-(n : ℝ) * ε ^ 2 / 8) := by
  have hBad1 :
      MeasurableSet
        {z : Fin n → X × Bool | ∃ h ∈ H, ε ≤ |empRiskSample z h - classRisk P h|} := by
    have heq :
        {z : Fin n → X × Bool | ∃ h ∈ H, ε ≤ |empRiskSample z h - classRisk P h|} =
          ⋃ h ∈ H, {z : Fin n → X × Bool | ε ≤ |empRiskSample z h - classRisk P h|} := by
      ext z
      simp
    rw [heq]
    exact MeasurableSet.biUnion hH_cnt fun h hh ↦
      measurableSet_le measurable_const
        (continuous_abs.measurable.comp ((measurable_empRiskSample (hH h hh)).sub_const _))
  have hBad2 :
      MeasurableSet
        {p : (Fin n → X × Bool) × (Fin n → X × Bool) |
          ∃ h ∈ H, ε / 2 ≤ |empRiskSample p.1 h - empRiskSample p.2 h|} := by
    have heq :
        {p : (Fin n → X × Bool) × (Fin n → X × Bool) |
            ∃ h ∈ H, ε / 2 ≤ |empRiskSample p.1 h - empRiskSample p.2 h|} =
          ⋃ h ∈ H, {p : (Fin n → X × Bool) × (Fin n → X × Bool) |
            ε / 2 ≤ |empRiskSample p.1 h - empRiskSample p.2 h|} := by
      ext p
      simp
    rw [heq]
    exact MeasurableSet.biUnion hH_cnt fun h hh ↦
      measurableSet_le measurable_const
        (continuous_abs.measurable.comp
          (((measurable_empRiskSample (hH h hh)).comp measurable_fst).sub
            ((measurable_empRiskSample (hH h hh)).comp measurable_snd)))
  refine (vc_inequality_of_measurable hn hS h_indep H hH hε hBad1 hBad2).trans ?_
  gcongr
  exact Nat.cast_le.mpr (shatterCoeff_classErrorSets_le H (2 * n))

/-- **VC Generalization & Excess Risk Bound** (Wasserman, Theorem 22.19):
If `vcDim (classGraphSets H) ≤ v` and `H` is countable of measurable classifiers, then for
every `ε > 0`:
1. `P(∃ h ∈ H, |L̂ₙ(h) - L(h)| ≥ ε) ≤ 4 (2n + 1)^v exp(-n ε² / 8)`, and
2. for `δ ∈ (0, 1)` and `η = √(8 log(4 (2n + 1)^v / δ) / n)`, any ERM classifier `ĥₙ`
   satisfies `P(∃ h ∈ H, 2 η < L(ĥₙ) - L(h)) ≤ δ`. -/
theorem vc_generalization_bound {Ω X : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : Measure (X × Bool)} [IsProbabilityMeasure P] {n v : ℕ} (hn : 0 < n)
    {S : Fin n → Ω → X × Bool} (hS : ∀ i, HasLaw (S i) P μ) (h_indep : iIndepFun S μ)
    (H : Set (X → Bool)) (hH_cnt : H.Countable) (hH : ∀ h ∈ H, Measurable h)
    (hvc : vcDim (classGraphSets H) ≤ v) :
    (∀ {ε : ℝ}, 0 < ε →
      μ.real {ω | ∃ h ∈ H, ε ≤ |empiricalClassRisk S h ω - classRisk P h|} ≤
        4 * ((2 * n + 1 : ℕ) ^ v : ℝ) * Real.exp (-(n : ℝ) * ε ^ 2 / 8)) ∧
    (∀ (h_hat : Ω → X → Bool), (∀ ω, h_hat ω ∈ H) →
      (∀ ω, ∀ h ∈ H, empiricalClassRisk S (h_hat ω) ω ≤ empiricalClassRisk S h ω) →
      ∀ {δ : ℝ}, δ ∈ Set.Ioo (0 : ℝ) 1 →
        let η : ℝ :=
          Real.sqrt (8 * Real.log (4 * ((2 * n + 1 : ℕ) ^ v : ℝ) / δ) / (n : ℝ))
        μ.real {ω | ∃ h ∈ H, 2 * η < classRisk P (h_hat ω) - classRisk P h} ≤ δ) := by
  have hunif {ε : ℝ} (hε : 0 < ε) :
      μ.real {ω | ∃ h ∈ H, ε ≤ |empiricalClassRisk S h ω - classRisk P h|} ≤
        4 * ((2 * n + 1 : ℕ) ^ v : ℝ) * Real.exp (-(n : ℝ) * ε ^ 2 / 8) := by
    have hvc_b := vc_inequality_countable hn hS h_indep H hH_cnt hH hε
    have hss : shatterCoeff (classGraphSets H) (2 * n) ≤ (2 * n + 1) ^ v :=
      (sauer_shelah_bound hvc (2 * n)).2.1
    refine hvc_b.trans ?_
    gcongr
    have hss_r : (shatterCoeff (classGraphSets H) (2 * n) : ℝ) ≤
        ((2 * n + 1 : ℕ) ^ v : ℝ) := by
      exact_mod_cast hss
    exact hss_r
  refine ⟨fun {ε} hε ↦ hunif hε, fun h_hat h_hat_mem h_erm {δ} hδ ↦ ?_⟩
  intro η
  have hpow_ge1 : (1 : ℝ) ≤ ((2 * n + 1 : ℕ) ^ v : ℝ) := by
    have h1 : 1 ≤ (2 * n + 1) ^ v := Nat.one_le_pow v (2 * n + 1) (Nat.succ_pos _)
    exact_mod_cast h1
  have harg_gt1 : 1 < 4 * ((2 * n + 1 : ℕ) ^ v : ℝ) / δ := by
    rw [one_lt_div hδ.1]
    linarith [hδ.2]
  have hlog_pos : 0 < Real.log (4 * ((2 * n + 1 : ℕ) ^ v : ℝ) / δ) := Real.log_pos harg_gt1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hη_pos : 0 < η := Real.sqrt_pos.mpr (by positivity)
  have hη_sq : η ^ 2 = 8 * Real.log (4 * ((2 * n + 1 : ℕ) ^ v : ℝ) / δ) / (n : ℝ) :=
    Real.sq_sqrt (by positivity)
  have hexp_eq :
      4 * ((2 * n + 1 : ℕ) ^ v : ℝ) * Real.exp (-(n : ℝ) * η ^ 2 / 8) = δ := by
    have hneg : -(n : ℝ) * η ^ 2 / 8 = -Real.log (4 * ((2 * n + 1 : ℕ) ^ v : ℝ) / δ) := by
      rw [hη_sq]
      field_simp [hn_pos.ne']
    rw [hneg, Real.exp_neg, Real.exp_log (by positivity)]
    field_simp [hδ.1.ne']
  have hsub :
      {ω | ∃ h ∈ H, 2 * η < classRisk P (h_hat ω) - classRisk P h} ⊆
        {ω | ∃ h ∈ H, η ≤ |empiricalClassRisk S h ω - classRisk P h|} := by
    intro ω ⟨h, hh, hlt⟩
    by_contra hnot
    simp only [Set.mem_ofPred_eq, not_exists, not_and, not_le] at hnot
    have h1 := hnot (h_hat ω) (h_hat_mem ω)
    have h2 := hnot h hh
    have h1' : classRisk P (h_hat ω) < empiricalClassRisk S (h_hat ω) ω + η := by
      linarith [(abs_lt.mp h1).1]
    have h2' : empiricalClassRisk S h ω < classRisk P h + η := by
      linarith [(abs_lt.mp h2).2]
    have herm := h_erm ω h hh
    linarith
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans ((hunif hη_pos).trans_eq hexp_eq)

end VCInequality

section LinearClassifierVC

/-- Affine halfspace `{x : Fin d → ℝ | 0 ≤ w ⬝ᵥ x + b}` in `ℝ^d`. -/
def halfspaceSet {d : ℕ} (w : Fin d → ℝ) (b : ℝ) : Set (Fin d → ℝ) :=
  {x | 0 ≤ w ⬝ᵥ x + b}

/-- Concept class of all affine halfspaces in `ℝ^d` (`Fin d → ℝ`). -/
def linearHalfspaces (d : ℕ) : Set (Set (Fin d → ℝ)) :=
  {A | ∃ w : Fin d → ℝ, ∃ b : ℝ, A = halfspaceSet w b}

/-- Concept class of all affine halfspaces in `EuclideanSpace ℝ (Fin d)`. -/
def euclideanHalfspaces (d : ℕ) : Set (Set (EuclideanSpace ℝ (Fin d))) :=
  {A | ∃ w : EuclideanSpace ℝ (Fin d), ∃ b : ℝ,
    A = {x | 0 ≤ inner ℝ w x + b}}

private lemma shatters_linearHalfspaces_canonical (d : ℕ) :
    ∃ F : Finset (Fin d → ℝ), F.card = d + 1 ∧ Shatters (linearHalfspaces d) F := by
  classical
  let pts : Option (Fin d) → (Fin d → ℝ)
    | none => 0
    | some i => Pi.single i 1
  have hinj : Function.Injective pts := by
    intro a b hab
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some j =>
        have h0 : pts none j = pts (some j) j := congrFun hab j
        simp [pts] at h0
    | some i =>
      cases b with
      | none =>
        have h0 : pts (some i) i = pts none i := congrFun hab i
        simp [pts] at h0
      | some j =>
        congr 1
        by_contra hne
        have h0 : pts (some i) i = pts (some j) i := congrFun hab i
        simp [pts, Ne.symm hne] at h0
  let F : Finset (Fin d → ℝ) := Finset.univ.image pts
  refine ⟨F, ?_, fun T hT ↦ ?_⟩
  · calc F.card = (Finset.univ : Finset (Option (Fin d))).card :=
          Finset.card_image_of_injective Finset.univ hinj
      _ = Fintype.card (Option (Fin d)) := Finset.card_univ
      _ = d + 1 := by simp
  · by_cases h0 : (0 : Fin d → ℝ) ∈ T
    · let w : Fin d → ℝ := fun i ↦ if Pi.single i (1 : ℝ) ∈ T then 0 else -2
      refine ⟨halfspaceSet w 1, ⟨w, 1, rfl⟩, fun x hx ↦ ?_⟩
      simp only [F, Finset.mem_image, Finset.mem_univ, true_and] at hx
      rcases hx with ⟨a, rfl⟩
      cases a with
      | none =>
        simp [pts, halfspaceSet, h0]
      | some i =>
        have hdot : w ⬝ᵥ Pi.single i (1 : ℝ) = w i := by simp [dotProduct_single]
        simp only [pts, halfspaceSet, Set.mem_ofPred_eq, hdot]
        by_cases hi : (Pi.single i (1 : ℝ) : Fin d → ℝ) ∈ T <;> simp [w, hi]
    · let w : Fin d → ℝ := fun i ↦ if Pi.single i (1 : ℝ) ∈ T then 2 else 0
      refine ⟨halfspaceSet w (-1), ⟨w, -1, rfl⟩, fun x hx ↦ ?_⟩
      simp only [F, Finset.mem_image, Finset.mem_univ, true_and] at hx
      rcases hx with ⟨a, rfl⟩
      cases a with
      | none =>
        simp [pts, halfspaceSet, h0]
      | some i =>
        have hdot : w ⬝ᵥ Pi.single i (1 : ℝ) = w i := by simp [dotProduct_single]
        simp only [pts, halfspaceSet, Set.mem_ofPred_eq, hdot]
        by_cases hi : (Pi.single i (1 : ℝ) : Fin d → ℝ) ∈ T <;> simp [w, hi]

private lemma card_le_of_shatters_linearHalfspaces {d : ℕ} {F : Finset (Fin d → ℝ)}
    (hF : Shatters (linearHalfspaces d) F) : F.card ≤ d + 1 := by
  by_contra hgt
  have hge : d + 2 ≤ F.card := by omega
  have hcard_eq : Fintype.card F = (F.card - 2) + 2 := by
    rw [Fintype.card_coe]
    omega
  have hrank :
      Module.finrank ℝ (vectorSpan ℝ (Set.range (Subtype.val : F → Fin d → ℝ))) ≤
        F.card - 2 := by
    have h1 := Submodule.finrank_le (vectorSpan ℝ (Set.range (Subtype.val : F → Fin d → ℝ)))
    have h2 : Module.finrank ℝ (Fin d → ℝ) = d := Module.finrank_fin_fun ℝ
    omega
  have hnot_indep : ¬ AffineIndependent ℝ (Subtype.val : F → Fin d → ℝ) :=
    (finrank_vectorSpan_le_iff_not_affineIndependent ℝ
      (Subtype.val : F → Fin d → ℝ) hcard_eq).mp hrank
  obtain ⟨I, p, hp_I, hp_Ic⟩ := Convex.radon_partition hnot_indep
  classical
  let T : Finset (Fin d → ℝ) := F.filter (fun x ↦ ∃ a : F, a ∈ I ∧ a.val = x)
  have hT_sub : T ⊆ F := Finset.filter_subset _ _
  obtain ⟨A, ⟨w, b, rfl⟩, hA_eq⟩ := hF T hT_sub
  let L : (Fin d → ℝ) → ℝ := fun x ↦ w ⬝ᵥ x
  have hL : IsLinearMap ℝ L :=
    ⟨fun x y ↦ dotProduct_add w x y, fun c x ↦ dotProduct_smul c w x⟩
  have him_I : (Subtype.val : F → Fin d → ℝ) '' I ⊆ {x | -b ≤ L x} := by
    rintro _ ⟨a, haI, rfl⟩
    have haT : a.val ∈ T := Finset.mem_filter.mpr ⟨a.property, a, haI, rfl⟩
    have haA : a.val ∈ halfspaceSet w b := (hA_eq a.val a.property).mpr haT
    simp only [halfspaceSet, Set.mem_ofPred_eq] at haA
    simp only [Set.mem_ofPred_eq, L]
    linarith
  have him_Ic : (Subtype.val : F → Fin d → ℝ) '' Iᶜ ⊆ {x | L x < -b} := by
    rintro _ ⟨a, haIc, rfl⟩
    have ha_notT : a.val ∉ T := by
      intro haT
      rw [Finset.mem_filter] at haT
      rcases haT.2 with ⟨a', ha'I, ha'_eq⟩
      have ha_eq : a' = a := Subtype.ext ha'_eq
      exact haIc (ha_eq ▸ ha'I)
    have ha_notA : a.val ∉ halfspaceSet w b := fun haA ↦
      ha_notT ((hA_eq a.val a.property).mp haA)
    simp only [halfspaceSet, Set.mem_ofPred_eq, not_le] at ha_notA
    simp only [Set.mem_ofPred_eq, L]
    linarith
  have hp_ge : -b ≤ L p := convexHull_min him_I (convex_halfSpace_ge hL (-b)) hp_I
  have hp_lt : L p < -b := convexHull_min him_Ic (convex_halfSpace_lt hL (-b)) hp_Ic
  linarith

/-- **VC Dimension of Linear Classifiers (Halfspaces)** (Wasserman, Theorem 22.26):
The class of affine halfspaces `{x ↦ (0 ≤ w ⬝ᵥ x + b)}` in `ℝ^d`
has VC dimension `d + 1`. -/
theorem vcDim_linearClassifiers (d : ℕ) : vcDim (linearHalfspaces d) = d + 1 := by
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun F hF ↦ ?_
    exact_mod_cast card_le_of_shatters_linearHalfspaces hF
  · obtain ⟨F, hF_card, hF_sh⟩ := shatters_linearHalfspaces_canonical d
    have hle := card_le_vcDim_of_shatters hF_sh
    simpa [hF_card] using hle

private lemma vcDim_comap_equiv {α β : Type*} (e : α ≃ β) (ℬ : Set (Set β)) :
    vcDim {A : Set α | ∃ B ∈ ℬ, A = e ⁻¹' B} = vcDim ℬ := by
  classical
  let 𝒜 : Set (Set α) := {A | ∃ B ∈ ℬ, A = e ⁻¹' B}
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun F hF ↦ ?_
    let G : Finset β := F.image e
    have hG_sh : Shatters ℬ G := by
      intro U hU
      let T : Finset α := F.filter (fun x ↦ e x ∈ U)
      obtain ⟨A, ⟨B, hB, rfl⟩, hA⟩ := hF T (Finset.filter_subset _ _)
      refine ⟨B, hB, fun y hy ↦ ?_⟩
      rw [Finset.mem_image] at hy
      rcases hy with ⟨x, hxF, rfl⟩
      simpa [T, hxF] using hA x hxF
    have hG_card : G.card = F.card := Finset.card_image_of_injective F e.injective
    simpa [hG_card] using card_le_vcDim_of_shatters hG_sh
  · refine iSup₂_le fun G hG ↦ ?_
    let F : Finset α := G.image e.symm
    have hF_sh : Shatters 𝒜 F := by
      intro T hT
      let U : Finset β := G.filter (fun y ↦ e.symm y ∈ T)
      obtain ⟨B, hB, hB_eq⟩ := hG U (Finset.filter_subset _ _)
      refine ⟨e ⁻¹' B, ⟨B, hB, rfl⟩, fun x hx ↦ ?_⟩
      rw [Finset.mem_image] at hx
      rcases hx with ⟨y, hyG, rfl⟩
      simpa [U, hyG] using hB_eq y hyG
    have hF_card : F.card = G.card := Finset.card_image_of_injective G e.symm.injective
    simpa [hF_card] using card_le_vcDim_of_shatters hF_sh

/-- VC dimension of affine halfspaces in `EuclideanSpace ℝ (Fin d)` equals `d + 1`. -/
theorem vcDim_euclideanHalfspaces (d : ℕ) : vcDim (euclideanHalfspaces d) = d + 1 := by
  let e : (Fin d → ℝ) ≃ EuclideanSpace ℝ (Fin d) := (WithLp.equiv 2 (Fin d → ℝ)).symm
  have hset : linearHalfspaces d = {A | ∃ B ∈ euclideanHalfspaces d, A = e ⁻¹' B} := by
    have hinner (w : EuclideanSpace ℝ (Fin d)) (x : Fin d → ℝ) :
        inner ℝ w (e x) = w.ofLp ⬝ᵥ x := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_comm]
      rfl
    ext A
    constructor
    · rintro ⟨w, b, rfl⟩
      refine ⟨{x | 0 ≤ inner ℝ (e w) x + b}, ⟨e w, b, rfl⟩, ?_⟩
      ext x
      have hw : (e w).ofLp = w := rfl
      simp only [halfspaceSet, Set.mem_preimage, Set.mem_ofPred_eq, hinner, hw]
    · rintro ⟨B, ⟨w, b, rfl⟩, rfl⟩
      refine ⟨w.ofLp, b, ?_⟩
      ext x
      simp only [halfspaceSet, Set.mem_preimage, Set.mem_ofPred_eq, hinner]
  rw [← vcDim_comap_equiv e (euclideanHalfspaces d), ← hset, vcDim_linearClassifiers]

end LinearClassifierVC

section VCInequalityGeneral

open scoped ENNReal
open ProbabilityTheory

/-- **Outer-Measure VC Symmetrization** (Wasserman, Theorem 22.18, first step):
Unconditional symmetrization inequality for any hypothesis class `H` of measurable binary
classifiers without requiring measurability of either the single-sample supremum event or
the double-sample ghost supremum event. -/
theorem vc_symmetrization_outer {X : Type*} [MeasurableSpace X]
    (P : Measure (X × Bool)) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    (H : Set (X → Bool)) (hH : ∀ h ∈ H, Measurable h) {ε : ℝ} (hε : 0 < ε)
    (hbig : 2 ≤ (n : ℝ) * ε ^ 2) :
    let μn : Measure (Fin n → X × Bool) := Measure.pi (fun _ : Fin n ↦ P)
    μn.real {z | ∃ h ∈ H, ε ≤ |empRiskSample z h - classRisk P h|} ≤
      2 * (μn.prod μn).real
        {p | ∃ h ∈ H, ε / 2 ≤ |empRiskSample p.1 h - empRiskSample p.2 h|} := by
  intro μn
  let Bad1 : Set (Fin n → X × Bool) :=
    {z | ∃ h ∈ H, ε ≤ |empRiskSample z h - classRisk P h|}
  let Bad2 : Set ((Fin n → X × Bool) × (Fin n → X × Bool)) :=
    {p | ∃ h ∈ H, ε / 2 ≤ |empRiskSample p.1 h - empRiskSample p.2 h|}
  let B₂ : Set ((Fin n → X × Bool) × (Fin n → X × Bool)) :=
    toMeasurable (μn.prod μn) Bad2
  have hB₂_meas : MeasurableSet B₂ := measurableSet_toMeasurable (μn.prod μn) Bad2
  have hB₂_sub : Bad2 ⊆ B₂ := subset_toMeasurable (μn.prod μn) Bad2
  have hB₂_eq : (μn.prod μn) B₂ = (μn.prod μn) Bad2 := measure_toMeasurable Bad2
  have hprod : (μn.prod μn) B₂ = ∫⁻ z, μn (Prod.mk z ⁻¹' B₂) ∂μn :=
    Measure.prod_apply hB₂_meas
  let E : Set (Fin n → X × Bool) := {z | (2⁻¹ : ℝ≥0∞) ≤ μn (Prod.mk z ⁻¹' B₂)}
  have hE_meas : MeasurableSet E :=
    measurableSet_le measurable_const (measurable_measure_prodMk_left hB₂_meas)
  have hBad1_sub : Bad1 ⊆ E := by
    intro z ⟨h, hh, hge⟩
    let Good : Set (Fin n → X × Bool) :=
      {z' | |empRiskSample z' h - classRisk P h| < ε / 2}
    have hsub : Good ⊆ Prod.mk z ⁻¹' B₂ := by
      intro z' hz'
      have hz_lt : |empRiskSample z' h - classRisk P h| < ε / 2 := hz'
      refine hB₂_sub ⟨h, hh, ?_⟩
      have htri :
          |empRiskSample z h - classRisk P h| ≤
            |empRiskSample z h - empRiskSample z' h| +
              |empRiskSample z' h - classRisk P h| :=
        abs_sub_le (empRiskSample z h) (empRiskSample z' h) (classRisk P h)
      linarith
    exact (chebyshev_empRiskSample P hn (hH h hh) hε hbig).trans (measure_mono hsub)
  have hpt (z : Fin n → X × Bool) :
      E.indicator (fun _ ↦ (2⁻¹ : ℝ≥0∞)) z ≤ μn (Prod.mk z ⁻¹' B₂) := by
    by_cases hz : z ∈ E
    · rw [Set.indicator_of_mem hz]
      exact hz
    · rw [Set.indicator_of_notMem hz]
      exact bot_le
  have hlint : (2⁻¹ : ℝ≥0∞) * μn Bad1 ≤ (μn.prod μn) Bad2 := by
    calc (2⁻¹ : ℝ≥0∞) * μn Bad1
        ≤ (2⁻¹ : ℝ≥0∞) * μn E := by gcongr
      _ = ∫⁻ z, E.indicator (fun _ ↦ (2⁻¹ : ℝ≥0∞)) z ∂μn :=
          (lintegral_indicator_const hE_meas (2⁻¹ : ℝ≥0∞)).symm
      _ ≤ ∫⁻ z, μn (Prod.mk z ⁻¹' B₂) ∂μn := lintegral_mono hpt
      _ = (μn.prod μn) B₂ := hprod.symm
      _ = (μn.prod μn) Bad2 := hB₂_eq
  have hle_enn : μn Bad1 ≤ 2 * (μn.prod μn) Bad2 := by
    have hmul : (2 : ℝ≥0∞) * ((2⁻¹ : ℝ≥0∞) * μn Bad1) ≤ 2 * (μn.prod μn) Bad2 :=
      mul_le_mul_right hlint (2 : ℝ≥0∞)
    have h2 : (2 : ℝ≥0∞) * 2⁻¹ = 1 := ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
    simpa [← mul_assoc, h2] using hmul
  calc μn.real Bad1
      = (μn Bad1).toReal := rfl
    _ ≤ (2 * (μn.prod μn) Bad2).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) (measure_ne_top _ _)) hle_enn
    _ = 2 * (μn.prod μn).real Bad2 := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat]
        rfl

private lemma ghost_bad2_bound {X : Type*} [MeasurableSpace X]
    (P : Measure (X × Bool)) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    (H : Set (X → Bool)) {ε : ℝ} (hε : 0 < ε)
    (hBad2 : MeasurableSet
      {p : (Fin n → X × Bool) × (Fin n → X × Bool) |
        ∃ h ∈ H, ε / 2 ≤ |empRiskSample p.1 h - empRiskSample p.2 h|}) :
    let μn : Measure (Fin n → X × Bool) := Measure.pi (fun _ : Fin n ↦ P)
    (μn.prod μn).real
        {p | ∃ h ∈ H, ε / 2 ≤ |empRiskSample p.1 h - empRiskSample p.2 h|} ≤
      (shatterCoeff (classErrorSets H) (2 * n) : ℝ) *
        (2 * Real.exp (-(n : ℝ) * ε ^ 2 / 8)) := by
  intro μn
  let Bad2 : Set ((Fin n → X × Bool) × (Fin n → X × Bool)) :=
    {p | ∃ h ∈ H, ε / 2 ≤ |empRiskSample p.1 h - empRiskSample p.2 h|}
  let C : ℝ :=
    (shatterCoeff (classErrorSets H) (2 * n) : ℝ) * (2 * Real.exp (-(n : ℝ) * ε ^ 2 / 8))
  have hC_nonneg : 0 ≤ C := by positivity
  let radProb : Measure (Fin n → Bool) := Measure.pi (fun _ : Fin n ↦ bernHalf)
  have _ : IsProbabilityMeasure bernHalf := isProbabilityMeasure_bernHalf
  have hsum_mp :
      ((2 ^ n : ℕ) : ℝ≥0∞) * (μn.prod μn) Bad2 =
        ∑ σ : Fin n → Bool, (μn.prod μn) (swapPair σ ⁻¹' Bad2) := by
    have hconst (σ : Fin n → Bool) :
        (μn.prod μn) (swapPair σ ⁻¹' Bad2) = (μn.prod μn) Bad2 :=
      (measurePreserving_swapPair P σ).measure_preimage hBad2.nullMeasurableSet
    simp [hconst]
  have hsum_lint :
      ∑ σ : Fin n → Bool, (μn.prod μn) (swapPair σ ⁻¹' Bad2) =
        ∫⁻ p, ∑ σ : Fin n → Bool,
            (swapPair σ ⁻¹' Bad2).indicator (fun _ ↦ (1 : ℝ≥0∞)) p
          ∂(μn.prod μn) := by
    have hind (σ : Fin n → Bool) :
        (μn.prod μn) (swapPair σ ⁻¹' Bad2) =
          ∫⁻ p, (swapPair σ ⁻¹' Bad2).indicator (fun _ ↦ (1 : ℝ≥0∞)) p
            ∂(μn.prod μn) :=
      (lintegral_indicator_one ((measurePreserving_swapPair P σ).measurable hBad2)).symm
    simp_rw [hind]
    rw [← lintegral_finsetSum]
    intro σ _
    exact measurable_one.indicator ((measurePreserving_swapPair P σ).measurable hBad2)
  have hpt (p : (Fin n → X × Bool) × (Fin n → X × Bool)) :
      (∑ σ : Fin n → Bool,
          (swapPair σ ⁻¹' Bad2).indicator (fun _ ↦ (1 : ℝ≥0∞)) p) ≤
        ((2 ^ n : ℕ) : ℝ≥0∞) * ENNReal.ofReal C := by
    classical
    let Fp : Finset (Fin n → Bool) := Finset.univ.filter (fun σ ↦ swapPair σ p ∈ Bad2)
    have hsum_card :
        (∑ σ : Fin n → Bool,
            (swapPair σ ⁻¹' Bad2).indicator (fun _ ↦ (1 : ℝ≥0∞)) p) =
          (Fp.card : ℝ≥0∞) := by
      have hcond (σ : Fin n → Bool) :
          (swapPair σ ⁻¹' Bad2).indicator (fun _ ↦ (1 : ℝ≥0∞)) p =
            if σ ∈ Fp then (1 : ℝ≥0∞) else 0 := by
        by_cases hσ : σ ∈ Fp
        · have hσ' : p ∈ swapPair σ ⁻¹' Bad2 := (Finset.mem_filter.mp hσ).2
          simp [hσ', hσ]
        · have hσ' : p ∉ swapPair σ ⁻¹' Bad2 :=
            fun hp ↦ hσ (Finset.mem_filter.mpr ⟨by simp, hp⟩)
          simp [hσ', hσ]
      simp_rw [hcond, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [hsum_card, ← radProb_finset_eq_card_div Fp]
    have hrad_le : radProb (Fp : Set (Fin n → Bool)) ≤ ENNReal.ofReal C := by
      have hbd := radProb_bound_on_sample hn H hε p.1 p.2
      have hset_eq :
          (Fp : Set (Fin n → Bool)) =
            {σ | ∃ h ∈ H, ε / 2 ≤ |empRiskSample (swapPair σ (p.1, p.2)).1 h -
              empRiskSample (swapPair σ (p.1, p.2)).2 h|} := by
        ext σ
        simp [Fp, Bad2]
      have hrad_real : radProb.real (Fp : Set (Fin n → Bool)) ≤ C := hset_eq ▸ hbd
      calc radProb (Fp : Set (Fin n → Bool))
          = ENNReal.ofReal (radProb.real (Fp : Set (Fin n → Bool))) := by
            rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
        _ ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal hrad_real
    exact mul_le_mul_right hrad_le ((2 ^ n : ℕ) : ℝ≥0∞)
  have hprod_le_enn :
      ((2 ^ n : ℕ) : ℝ≥0∞) * (μn.prod μn) Bad2 ≤
        ((2 ^ n : ℕ) : ℝ≥0∞) * ENNReal.ofReal C := by
    rw [hsum_mp, hsum_lint]
    calc ∫⁻ p, ∑ σ : Fin n → Bool,
          (swapPair σ ⁻¹' Bad2).indicator (fun _ ↦ (1 : ℝ≥0∞)) p ∂(μn.prod μn)
        ≤ ∫⁻ _p, ((2 ^ n : ℕ) : ℝ≥0∞) * ENNReal.ofReal C ∂(μn.prod μn) :=
          lintegral_mono hpt
      _ = ((2 ^ n : ℕ) : ℝ≥0∞) * ENNReal.ofReal C := by
          rw [lintegral_const, measure_univ, mul_one]
  have hpow_ne0 : ((2 ^ n : ℕ) : ℝ≥0∞) ≠ 0 := by positivity
  have hpow_netop : ((2 ^ n : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hbad2_enn : (μn.prod μn) Bad2 ≤ ENNReal.ofReal C :=
    (ENNReal.mul_le_mul_iff_right hpow_ne0 hpow_netop).mp hprod_le_enn
  exact ENNReal.toReal_le_of_le_ofReal hC_nonneg hbad2_enn

/-- **VC Inequality (Ghost-Sample Measurable Version)** (Wasserman, Theorem 22.18):
Drops the single-sample supremum measurability hypothesis `hBad1`, requiring only
measurability of the ghost-sample deviation event `hBad2`. -/
theorem vc_inequality_of_measurable_ghost {Ω X : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : Measure (X × Bool)} [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {S : Fin n → Ω → X × Bool} (hS : ∀ i, HasLaw (S i) P μ) (h_indep : iIndepFun S μ)
    (H : Set (X → Bool)) (hH : ∀ h ∈ H, Measurable h) {ε : ℝ} (hε : 0 < ε)
    (hBad2 : MeasurableSet
      {p : (Fin n → X × Bool) × (Fin n → X × Bool) |
        ∃ h ∈ H, ε / 2 ≤ |empRiskSample p.1 h - empRiskSample p.2 h|}) :
    μ.real {ω | ∃ h ∈ H, ε ≤ |empiricalClassRisk S h ω - classRisk P h|} ≤
      4 * (shatterCoeff (classErrorSets H) (2 * n) : ℝ) * Real.exp (-(n : ℝ) * ε ^ 2 / 8) := by
  let μn : Measure (Fin n → X × Bool) := Measure.pi (fun _ : Fin n ↦ P)
  let Bad1 : Set (Fin n → X × Bool) :=
    {z | ∃ h ∈ H, ε ≤ |empRiskSample z h - classRisk P h|}
  have hlaw : HasLaw (fun ω i ↦ S i ω) μn μ := h_indep.hasLaw_pi hS
  let T : Set (Fin n → X × Bool) := toMeasurable μn Bad1
  have hpre :
      {ω | ∃ h ∈ H, ε ≤ |empiricalClassRisk S h ω - classRisk P h|} =
        (fun ω i ↦ S i ω) ⁻¹' Bad1 :=
    rfl
  have hmeas_le : μ.real ((fun ω i ↦ S i ω) ⁻¹' Bad1) ≤ μn.real Bad1 := by
    have hsub : (fun ω i ↦ S i ω) ⁻¹' Bad1 ⊆ (fun ω i ↦ S i ω) ⁻¹' T :=
      Set.preimage_mono (subset_toMeasurable μn Bad1)
    have hT_eq : μ.real ((fun ω i ↦ S i ω) ⁻¹' T) = μn.real Bad1 := by
      rw [measureReal_def, measureReal_def,
        ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable
          (measurableSet_toMeasurable μn Bad1),
        hlaw.map_eq, measure_toMeasurable Bad1]
    exact (measureReal_mono hsub (measure_ne_top _ _)).trans_eq hT_eq
  refine (hpre ▸ hmeas_le).trans ?_
  by_cases hH_ne : H.Nonempty
  · by_cases hbig : 2 ≤ (n : ℝ) * ε ^ 2
    · have hsymm := vc_symmetrization_outer P hn H hH hε hbig
      have hbad2 := ghost_bad2_bound P hn H hε hBad2
      calc μn.real Bad1
          ≤ 2 * (μn.prod μn).real
              {p | ∃ h ∈ H, ε / 2 ≤ |empRiskSample p.1 h - empRiskSample p.2 h|} := hsymm
        _ ≤ 2 * ((shatterCoeff (classErrorSets H) (2 * n) : ℝ) *
              (2 * Real.exp (-(n : ℝ) * ε ^ 2 / 8))) := by gcongr
        _ = 4 * (shatterCoeff (classErrorSets H) (2 * n) : ℝ) *
              Real.exp (-(n : ℝ) * ε ^ 2 / 8) := by ring
    · push Not at hbig
      rcases hH_ne with ⟨h0, hh0⟩
      have hs_ge1 : (1 : ℝ) ≤ (shatterCoeff (classErrorSets H) (2 * n) : ℝ) := by
        have hmem0 : ∅ ∈ traceFamily (classErrorSets H) ∅ := by
          classical
          rw [traceFamily, Finset.mem_filter]
          refine ⟨Finset.mem_powerset.mpr Subset.rfl, ?_⟩
          refine ⟨{p : X × Bool | h0 p.1 ≠ p.2}, ⟨h0, hh0, rfl⟩, ?_⟩
          intro _ hx
          exact absurd hx (by simp)
        have h1 : 1 ≤ (traceFamily (classErrorSets H) ∅).card :=
          Finset.card_pos.mpr ⟨∅, hmem0⟩
        have hle :=
          h1.trans (card_traceFamily_le_shatterCoeff (classErrorSets H) (Nat.zero_le (2 * n)))
        exact_mod_cast hle
      have hexp_ge : (3 / 4 : ℝ) ≤ Real.exp (-(n : ℝ) * ε ^ 2 / 8) := by
        have h1 : (3 / 4 : ℝ) ≤ Real.exp (-1 / 4 : ℝ) := by
          linarith [Real.add_one_le_exp (-1 / 4 : ℝ)]
        have h2 : (-1 / 4 : ℝ) ≤ -(n : ℝ) * ε ^ 2 / 8 := by linarith
        exact h1.trans (Real.exp_le_exp.mpr h2)
      have hprob1 : μn.real Bad1 ≤ 1 := measureReal_le_one
      calc μn.real Bad1 ≤ 1 := hprob1
        _ ≤ 3 := by norm_num
        _ = 4 * 1 * (3 / 4) := by norm_num
        _ ≤ 4 * (shatterCoeff (classErrorSets H) (2 * n) : ℝ) *
              Real.exp (-(n : ℝ) * ε ^ 2 / 8) := by gcongr
  · have hempty : Bad1 = ∅ := by
      ext z
      simp only [Bad1, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro h hh
      exact absurd ⟨h, hh⟩ hH_ne
    rw [hempty, measureReal_empty]
    positivity

/-- Sample-separability condition for a hypothesis class `H` under joint distribution `P`:
there exists a countable subclass `H₀ ⊆ H` that simultaneously matches `empRiskSample` on any
finite sample and approximates `classRisk P` arbitrarily closely. -/
def HasCountableSampleApproximant {X : Type*} [MeasurableSpace X]
    (P : Measure (X × Bool)) (H : Set (X → Bool)) : Prop :=
  ∃ H₀ ⊆ H, H₀.Countable ∧
    ∀ (n : ℕ) (z : Fin n → X × Bool) (h : X → Bool), h ∈ H → ∀ η > 0,
      ∃ h₀ ∈ H₀, empRiskSample z h₀ = empRiskSample z h ∧
        |classRisk P h₀ - classRisk P h| < η

/-- Every countable hypothesis class trivially has a countable sample approximant. -/
theorem HasCountableSampleApproximant.of_countable {X : Type*} [MeasurableSpace X]
    (P : Measure (X × Bool)) {H : Set (X → Bool)} (hH : H.Countable) :
    HasCountableSampleApproximant P H :=
  ⟨H, Subset.rfl, hH, fun _ _ h hh _ hη ↦ ⟨h, hh, rfl, by simpa using hη⟩⟩

/-- If every classifier in `H` is a pointwise limit on `X` of a sequence in a countable
subclass `H₀ ⊆ H`, then `H` has a countable sample approximant under any finite measure `P`. -/
theorem HasCountableSampleApproximant.of_pointwise_tendsto {X : Type*} [MeasurableSpace X]
    (P : Measure (X × Bool)) [IsFiniteMeasure P] {H H₀ : Set (X → Bool)}
    (hH₀_sub : H₀ ⊆ H) (hH₀_cnt : H₀.Countable) (hH : ∀ h ∈ H, Measurable h)
    (hlim : ∀ h ∈ H, ∃ seq : ℕ → X → Bool, (∀ k, seq k ∈ H₀) ∧
      ∀ x : X, Filter.Tendsto (fun k ↦ seq k x) Filter.atTop (nhds (h x))) :
    HasCountableSampleApproximant P H := by
  refine ⟨H₀, hH₀_sub, hH₀_cnt, fun n z h hh η hη ↦ ?_⟩
  obtain ⟨seq, hseq_mem, hseq_lim⟩ := hlim h hh
  have hpt_ev (x : X) : ∀ᶠ k in Filter.atTop, seq k x = h x := by
    have hpt := hseq_lim x
    rwa [nhds_discrete Bool, Filter.tendsto_pure] at hpt
  have hsample_ev : ∀ᶠ k in Filter.atTop, ∀ i : Fin n, seq k (z i).1 = h (z i).1 :=
    Filter.eventually_all.mpr fun i ↦ hpt_ev (z i).1
  have hloss_lim : ∀ᵐ p ∂P,
      Filter.Tendsto (fun k ↦ classLoss (seq k) p) Filter.atTop (nhds (classLoss h p)) := by
    refine ae_of_all _ fun p ↦ ?_
    have hev : ∀ᶠ k in Filter.atTop, classLoss h p = classLoss (seq k) p :=
      (hpt_ev p.1).mono fun k hk ↦ by simp [classLoss, hk]
    exact tendsto_const_nhds.congr' hev
  have hdom := tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (fun k ↦ (measurable_classLoss (hH _ (hH₀_sub (hseq_mem k)))).aestronglyMeasurable)
    (integrable_const (1 : ℝ))
    (fun k ↦ ae_of_all _ fun p ↦ by
      rw [Real.norm_of_nonneg (classLoss_mem_Icc (seq k) p).1]
      exact (classLoss_mem_Icc (seq k) p).2)
    hloss_lim
  have hrisk_lim :
      Filter.Tendsto (fun k ↦ classRisk P (seq k)) Filter.atTop (nhds (classRisk P h)) := by
    have hmeas_seq (k : ℕ) :
        ∫ p, classLoss (seq k) p ∂P = classRisk P (seq k) :=
      integral_classLoss_eq_classRisk P (hH _ (hH₀_sub (hseq_mem k)))
    have hmeas_h : ∫ p, classLoss h p ∂P = classRisk P h :=
      integral_classLoss_eq_classRisk P (hH h hh)
    simpa only [hmeas_seq, hmeas_h] using hdom
  have hrisk_ev : ∀ᶠ k in Filter.atTop, |classRisk P (seq k) - classRisk P h| < η := by
    have hdist := Metric.tendsto_atTop.mp hrisk_lim η hη
    rcases hdist with ⟨N, hN⟩
    refine Filter.eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
    simpa [Real.dist_eq] using hN k hk
  obtain ⟨k, hk_samp, hk_risk⟩ := (hsample_ev.and hrisk_ev).exists
  refine ⟨seq k, hseq_mem k, ?_, hk_risk⟩
  simp only [empRiskSample]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [classLoss, hk_samp i]

private lemma shatterCoeff_mono {α : Type*} {𝒜 ℬ : Set (Set α)} (hsub : 𝒜 ⊆ ℬ) (n : ℕ) :
    shatterCoeff 𝒜 n ≤ shatterCoeff ℬ n := by
  classical
  refine csSup_le ⟨(traceFamily 𝒜 ∅).card, ∅, Nat.zero_le n, rfl⟩ ?_
  rintro m ⟨F, hFn, rfl⟩
  have htrace : traceFamily 𝒜 F ⊆ traceFamily ℬ F := by
    intro T hT
    rw [traceFamily, Finset.mem_filter] at hT ⊢
    rcases hT.2 with ⟨A, hA, hTA⟩
    exact ⟨hT.1, A, hsub hA, hTA⟩
  exact (Finset.card_le_card htrace).trans (card_traceFamily_le_shatterCoeff ℬ hFn)

/-- **VC Inequality (Sample-Separable Class)** (Wasserman, Theorem 22.18):
For `n > 0` i.i.d. observations `Sᵢ ~ P`, any sample-separable hypothesis class `H` of
measurable binary classifiers (with zero measurability assumptions on the supremum events)
satisfies `P(∃ h ∈ H, |L̂ₙ(h) - L(h)| ≥ ε) ≤ 4 s(𝒜_H, 2n) exp(-n ε² / 8)`. -/
theorem vc_inequality_of_separable {Ω X : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : Measure (X × Bool)} [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {S : Fin n → Ω → X × Bool} (hS : ∀ i, HasLaw (S i) P μ) (h_indep : iIndepFun S μ)
    (H : Set (X → Bool)) (hH_sep : HasCountableSampleApproximant P H)
    (hH : ∀ h ∈ H, Measurable h) {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ∃ h ∈ H, ε ≤ |empiricalClassRisk S h ω - classRisk P h|} ≤
      4 * (shatterCoeff (classGraphSets H) (2 * n) : ℝ) *
        Real.exp (-(n : ℝ) * ε ^ 2 / 8) := by
  rcases hH_sep with ⟨H₀, hH₀_sub, hH₀_cnt, happrox⟩
  have hH₀_meas : ∀ h ∈ H₀, Measurable h := fun h hh ↦ hH h (hH₀_sub hh)
  have hsh_le :
      (shatterCoeff (classGraphSets H₀) (2 * n) : ℝ) ≤
        (shatterCoeff (classGraphSets H) (2 * n) : ℝ) := by
    refine Nat.cast_le.mpr (shatterCoeff_mono ?_ (2 * n))
    rintro A ⟨h, hh, rfl⟩
    exact ⟨h, hH₀_sub hh, rfl⟩
  let εSeq : ℕ → ℝ := fun m ↦ ε * ((m : ℝ) + 1) / ((m : ℝ) + 2)
  have hbound (m : ℕ) :
      μ.real {ω | ∃ h ∈ H, ε ≤ |empiricalClassRisk S h ω - classRisk P h|} ≤
        4 * (shatterCoeff (classGraphSets H) (2 * n) : ℝ) *
          Real.exp (-(n : ℝ) * (εSeq m) ^ 2 / 8) := by
    have hεm_pos : 0 < εSeq m := by positivity
    have hη_pos : 0 < ε / ((m : ℝ) + 2) := by positivity
    have hsub :
        {ω | ∃ h ∈ H, ε ≤ |empiricalClassRisk S h ω - classRisk P h|} ⊆
          {ω | ∃ h ∈ H₀, εSeq m ≤ |empiricalClassRisk S h ω - classRisk P h|} := by
      intro ω ⟨h, hh, hge⟩
      let z : Fin n → X × Bool := fun i ↦ S i ω
      obtain ⟨h₀, hh₀, hemp_eq, hrisk_lt⟩ :=
        happrox n z h hh (ε / ((m : ℝ) + 2)) hη_pos
      have hemp_ω : empiricalClassRisk S h₀ ω = empiricalClassRisk S h ω := hemp_eq
      have htri :
          |empiricalClassRisk S h ω - classRisk P h| ≤
            |empiricalClassRisk S h₀ ω - classRisk P h₀| +
              |classRisk P h₀ - classRisk P h| := by
        rw [← hemp_ω]
        exact abs_sub_le (empiricalClassRisk S h₀ ω) (classRisk P h₀) (classRisk P h)
      have hεm_eq : εSeq m = ε - ε / ((m : ℝ) + 2) := by
        dsimp only [εSeq]
        have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
        field_simp [hm2]
        ring
      refine ⟨h₀, hh₀, ?_⟩
      linarith
    have hcnt := vc_inequality_countable hn hS h_indep H₀ hH₀_cnt hH₀_meas hεm_pos
    calc μ.real {ω | ∃ h ∈ H, ε ≤ |empiricalClassRisk S h ω - classRisk P h|}
        ≤ μ.real {ω | ∃ h ∈ H₀, εSeq m ≤ |empiricalClassRisk S h ω - classRisk P h|} :=
          measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ 4 * (shatterCoeff (classGraphSets H₀) (2 * n) : ℝ) *
            Real.exp (-(n : ℝ) * (εSeq m) ^ 2 / 8) := hcnt
      _ ≤ 4 * (shatterCoeff (classGraphSets H) (2 * n) : ℝ) *
            Real.exp (-(n : ℝ) * (εSeq m) ^ 2 / 8) := by gcongr
  have hε_tend : Filter.Tendsto εSeq Filter.atTop (nhds ε) := by
    have heq : εSeq = fun m : ℕ ↦ ε - ε * ((m : ℝ) + 2)⁻¹ := by
      ext m
      dsimp only [εSeq]
      have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
      field_simp [hm2]
      ring
    rw [heq]
    have hinv :
        Filter.Tendsto (fun m : ℕ ↦ ((m : ℝ) + 2)⁻¹) Filter.atTop (nhds (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hinv)
  let g : ℝ → ℝ := fun x ↦
    4 * (shatterCoeff (classGraphSets H) (2 * n) : ℝ) * Real.exp (-(n : ℝ) * x ^ 2 / 8)
  have hg_cont : Continuous g := by fun_prop
  have hg_tend : Filter.Tendsto (g ∘ εSeq) Filter.atTop (nhds (g ε)) :=
    (hg_cont.tendsto ε).comp hε_tend
  exact ge_of_tendsto hg_tend (Filter.Eventually.of_forall hbound)

/-- Empirical probability `Q̂ₙ(A) = n⁻¹ ∑_{i=1}^n 𝟙(Xᵢ ∈ A)` of a set `A` on an `n`-sample. -/
noncomputable def empiricalSetProb {Ω α : Type*} {n : ℕ} (X : Fin n → Ω → α)
    (A : Set α) (ω : Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, A.indicator (fun _ ↦ (1 : ℝ)) (X i ω)

/-- Sample-separability condition for a set system `𝒜` under probability measure `Q`:
there exists a countable subfamily `𝒜₀ ⊆ 𝒜` matching set membership on any finite sample
and approximating `Q.real A` arbitrarily closely. -/
def HasCountableSetApproximant {X : Type*} [MeasurableSpace X]
    (Q : Measure X) (𝒜 : Set (Set X)) : Prop :=
  ∃ 𝒜₀ ⊆ 𝒜, 𝒜₀.Countable ∧
    ∀ (n : ℕ) (x : Fin n → X) (A : Set X), A ∈ 𝒜 → ∀ η > 0,
      ∃ A₀ ∈ 𝒜₀, (∀ i, x i ∈ A₀ ↔ x i ∈ A) ∧ |Q.real A₀ - Q.real A| < η

/-- Every countable set system trivially has a countable set approximant. -/
theorem HasCountableSetApproximant.of_countable {X : Type*} [MeasurableSpace X]
    (Q : Measure X) {𝒜 : Set (Set X)} (h𝒜 : 𝒜.Countable) :
    HasCountableSetApproximant Q 𝒜 :=
  ⟨𝒜, Subset.rfl, h𝒜, fun _ _ A hA _ hη ↦ ⟨A, hA, fun _ ↦ Iff.rfl, by simpa using hη⟩⟩

/-- **VC Inequality for Set Systems (Sample-Separable Version)** (Wasserman, Theorem 22.18):
For `n > 0` i.i.d. observations `Xᵢ ~ Q` and a sample-separable collection `𝒜` of measurable
sets, `P(∃ A ∈ 𝒜, |Q̂ₙ(A) - Q(A)| ≥ ε) ≤ 4 s(𝒜, 2n) exp(-n ε² / 8)`. -/
theorem vc_inequality_setSystem_of_separable {Ω α : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Q : Measure α} [IsProbabilityMeasure Q] {n : ℕ} (hn : 0 < n)
    {X : Fin n → Ω → α} (hX : ∀ i, HasLaw (X i) Q μ) (h_indep : iIndepFun X μ)
    (𝒜 : Set (Set α)) (h𝒜_sep : HasCountableSetApproximant Q 𝒜)
    (h𝒜_meas : ∀ A ∈ 𝒜, MeasurableSet A) {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ∃ A ∈ 𝒜, ε ≤ |empiricalSetProb X A ω - Q.real A|} ≤
      4 * (shatterCoeff 𝒜 (2 * n) : ℝ) * Real.exp (-(n : ℝ) * ε ^ 2 / 8) := by
  classical
  let g : α → α × Bool := fun x ↦ (x, false)
  have hg : Measurable g := measurable_id.prodMk measurable_const
  let P : Measure (α × Bool) := Q.map g
  have _ : IsProbabilityMeasure P :=
    ⟨by rw [Measure.map_apply hg MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  let S : Fin n → Ω → α × Bool := fun i ω ↦ g (X i ω)
  have hS : ∀ i, HasLaw (S i) P μ := fun i ↦ HasLaw.fun_comp ⟨hg.aemeasurable, rfl⟩ (hX i)
  have hS_indep : iIndepFun S μ := h_indep.comp (fun _ ↦ g) (fun _ ↦ hg)
  let toClf : Set α → α → Bool := fun A x ↦ decide (x ∈ A)
  let H : Set (α → Bool) := toClf '' 𝒜
  have htoClf_meas {A : Set α} (hA : MeasurableSet A) : Measurable (toClf A) := by
    have heq : toClf A = fun x ↦ if x ∈ A then true else false := by
      ext x
      simp [toClf]
    rw [heq]
    exact Measurable.ite hA measurable_const measurable_const
  have hH_meas : ∀ h ∈ H, Measurable h := by
    rintro h ⟨A, hA, rfl⟩
    exact htoClf_meas (h𝒜_meas A hA)
  have hrisk_eq {A : Set α} (hA : MeasurableSet A) : classRisk P (toClf A) = Q.real A := by
    have hm_err : MeasurableSet {p : α × Bool | toClf A p.1 ≠ p.2} := by
      have hset :
          {p : α × Bool | toClf A p.1 ≠ p.2} =
            (A ×ˢ ({false} : Set Bool)) ∪ (Aᶜ ×ˢ ({true} : Set Bool)) := by
        ext ⟨x, b⟩
        cases b <;> simp [toClf]
      rw [hset]
      exact (hA.prod (MeasurableSet.singleton false)).union
        (hA.compl.prod (MeasurableSet.singleton true))
    have hpre : g ⁻¹' {p : α × Bool | toClf A p.1 ≠ p.2} = A := by
      ext x
      simp [g, toClf]
    rw [classRisk, measureReal_def, measureReal_def, Measure.map_apply hg hm_err, hpre]
  have hemp_eq (A : Set α) (ω : Ω) :
      empiricalClassRisk S (toClf A) ω = empiricalSetProb X A ω := by
    simp only [empiricalClassRisk, empiricalSetProb]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hx : X i ω ∈ A <;> simp [S, g, classLoss, toClf, hx]
  have hH_sep : HasCountableSampleApproximant P H := by
    rcases h𝒜_sep with ⟨𝒜₀, h𝒜₀_sub, h𝒜₀_cnt, happrox⟩
    refine ⟨toClf '' 𝒜₀, Set.image_mono h𝒜₀_sub, h𝒜₀_cnt.image toClf, ?_⟩
    rintro m z _ ⟨A, hA, rfl⟩ η hη
    obtain ⟨A₀, hA₀, hmem_eq, hQ_lt⟩ := happrox m (fun i ↦ (z i).1) A hA η hη
    refine ⟨toClf A₀, ⟨A₀, hA₀, rfl⟩, ?_, ?_⟩
    · simp only [empRiskSample]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [classLoss, toClf, hmem_eq i]
    · rw [hrisk_eq (h𝒜_meas A₀ (h𝒜₀_sub hA₀)), hrisk_eq (h𝒜_meas A hA)]
      exact hQ_lt
  have hgraph : classGraphSets H = 𝒜 := by
    ext B
    constructor
    · rintro ⟨_, ⟨A, hA, rfl⟩, rfl⟩
      convert hA using 1
      ext x
      simp [toClf]
    · intro hB
      exact ⟨toClf B, ⟨B, hB, rfl⟩, by ext x; simp [toClf]⟩
  have hset_eq :
      {ω | ∃ A ∈ 𝒜, ε ≤ |empiricalSetProb X A ω - Q.real A|} =
        {ω | ∃ h ∈ H, ε ≤ |empiricalClassRisk S h ω - classRisk P h|} := by
    ext ω
    constructor
    · rintro ⟨A, hA, hge⟩
      refine ⟨toClf A, ⟨A, hA, rfl⟩, ?_⟩
      rwa [hemp_eq A ω, hrisk_eq (h𝒜_meas A hA)]
    · rintro ⟨_, ⟨A, hA, rfl⟩, hge⟩
      refine ⟨A, hA, ?_⟩
      rwa [← hemp_eq A ω, ← hrisk_eq (h𝒜_meas A hA)]
  rw [hset_eq, ← hgraph]
  exact vc_inequality_of_separable hn hS hS_indep H hH_sep hH_meas hε

/-- **VC Inequality for Set Systems (Countable Version)** (Wasserman, Theorem 22.18). -/
theorem vc_inequality_setSystem_countable {Ω α : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Q : Measure α} [IsProbabilityMeasure Q] {n : ℕ} (hn : 0 < n)
    {X : Fin n → Ω → α} (hX : ∀ i, HasLaw (X i) Q μ) (h_indep : iIndepFun X μ)
    (𝒜 : Set (Set α)) (h𝒜_cnt : 𝒜.Countable)
    (h𝒜_meas : ∀ A ∈ 𝒜, MeasurableSet A) {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ∃ A ∈ 𝒜, ε ≤ |empiricalSetProb X A ω - Q.real A|} ≤
      4 * (shatterCoeff 𝒜 (2 * n) : ℝ) * Real.exp (-(n : ℝ) * ε ^ 2 / 8) :=
  vc_inequality_setSystem_of_separable hn hX h_indep 𝒜
    (HasCountableSetApproximant.of_countable Q h𝒜_cnt) h𝒜_meas hε

/-- **VC Inequality for Set Systems with Bounded VC Dimension** (Wasserman, Theorem 22.18):
Combines `vc_inequality_setSystem_of_separable` with Sauer–Shelah (`sauer_shelah_bound`) to
bound `P(∃ A ∈ 𝒜, |Q̂ₙ(A) - Q(A)| ≥ ε) ≤ 4 (2n + 1)^v exp(-n ε² / 8)`. -/
theorem vc_inequality_setSystem_of_vcDim {Ω α : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Q : Measure α} [IsProbabilityMeasure Q] {n v : ℕ} (hn : 0 < n)
    {X : Fin n → Ω → α} (hX : ∀ i, HasLaw (X i) Q μ) (h_indep : iIndepFun X μ)
    (𝒜 : Set (Set α)) (h𝒜_sep : HasCountableSetApproximant Q 𝒜)
    (h𝒜_meas : ∀ A ∈ 𝒜, MeasurableSet A) (hvc : vcDim 𝒜 ≤ v) {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ∃ A ∈ 𝒜, ε ≤ |empiricalSetProb X A ω - Q.real A|} ≤
      4 * ((2 * n + 1 : ℕ) ^ v : ℝ) * Real.exp (-(n : ℝ) * ε ^ 2 / 8) := by
  have hbound := vc_inequality_setSystem_of_separable hn hX h_indep 𝒜 h𝒜_sep h𝒜_meas hε
  have hss : shatterCoeff 𝒜 (2 * n) ≤ (2 * n + 1) ^ v :=
    (sauer_shelah_bound hvc (2 * n)).2.1
  refine hbound.trans ?_
  gcongr
  exact_mod_cast hss

/-- **VC Generalization & Excess Risk Bound (Sample-Separable Version)**
(Wasserman, Theorem 22.19):
For any sample-separable class `H` of measurable binary classifiers with
`vcDim (classGraphSets H) ≤ v` (with NO countability assumption on `H` and NO measurability
assumption on `ĥₙ` or the supremum events), establishes:
1. the polynomial uniform deviation bound `4 (2n + 1)^v exp(-n ε² / 8)`,
2. the explicit `(1 - δ)` generalization confidence interval `P(|L̂ₙ(ĥₙ) - L(ĥₙ)| ≥ η) ≤ δ`, and
3. the ERM excess risk bound `P(∃ h ∈ H, 2 η < L(ĥₙ) - L(h)) ≤ δ`. -/
theorem vc_generalization_bound_of_separable {Ω X : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : Measure (X × Bool)} [IsProbabilityMeasure P] {n v : ℕ} (hn : 0 < n)
    {S : Fin n → Ω → X × Bool} (hS : ∀ i, HasLaw (S i) P μ) (h_indep : iIndepFun S μ)
    (H : Set (X → Bool)) (hH_sep : HasCountableSampleApproximant P H)
    (hH : ∀ h ∈ H, Measurable h) (hvc : vcDim (classGraphSets H) ≤ v) :
    (∀ {ε : ℝ}, 0 < ε →
      μ.real {ω | ∃ h ∈ H, ε ≤ |empiricalClassRisk S h ω - classRisk P h|} ≤
        4 * ((2 * n + 1 : ℕ) ^ v : ℝ) * Real.exp (-(n : ℝ) * ε ^ 2 / 8)) ∧
    (∀ (h_hat : Ω → X → Bool), (∀ ω, h_hat ω ∈ H) →
      ∀ {δ : ℝ}, δ ∈ Set.Ioo (0 : ℝ) 1 →
        let η : ℝ :=
          Real.sqrt (8 * Real.log (4 * ((2 * n + 1 : ℕ) ^ v : ℝ) / δ) / (n : ℝ))
        μ.real {ω | η ≤ |empiricalClassRisk S (h_hat ω) ω - classRisk P (h_hat ω)|} ≤ δ) ∧
    (∀ (h_hat : Ω → X → Bool), (∀ ω, h_hat ω ∈ H) →
      (∀ ω, ∀ h ∈ H, empiricalClassRisk S (h_hat ω) ω ≤ empiricalClassRisk S h ω) →
      ∀ {δ : ℝ}, δ ∈ Set.Ioo (0 : ℝ) 1 →
        let η : ℝ :=
          Real.sqrt (8 * Real.log (4 * ((2 * n + 1 : ℕ) ^ v : ℝ) / δ) / (n : ℝ))
        μ.real {ω | ∃ h ∈ H, 2 * η < classRisk P (h_hat ω) - classRisk P h} ≤ δ) := by
  have hunif {ε : ℝ} (hε : 0 < ε) :
      μ.real {ω | ∃ h ∈ H, ε ≤ |empiricalClassRisk S h ω - classRisk P h|} ≤
        4 * ((2 * n + 1 : ℕ) ^ v : ℝ) * Real.exp (-(n : ℝ) * ε ^ 2 / 8) := by
    have hvc_b := vc_inequality_of_separable hn hS h_indep H hH_sep hH hε
    have hss : shatterCoeff (classGraphSets H) (2 * n) ≤ (2 * n + 1) ^ v :=
      (sauer_shelah_bound hvc (2 * n)).2.1
    refine hvc_b.trans ?_
    gcongr
    exact_mod_cast hss
  have heta_props {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
      let η : ℝ :=
        Real.sqrt (8 * Real.log (4 * ((2 * n + 1 : ℕ) ^ v : ℝ) / δ) / (n : ℝ))
      0 < η ∧ 4 * ((2 * n + 1 : ℕ) ^ v : ℝ) * Real.exp (-(n : ℝ) * η ^ 2 / 8) = δ := by
    intro η
    have hpow_ge1 : (1 : ℝ) ≤ ((2 * n + 1 : ℕ) ^ v : ℝ) := by
      have h1 : 1 ≤ (2 * n + 1) ^ v := Nat.one_le_pow v (2 * n + 1) (Nat.succ_pos _)
      exact_mod_cast h1
    have harg_gt1 : 1 < 4 * ((2 * n + 1 : ℕ) ^ v : ℝ) / δ := by
      rw [one_lt_div hδ.1]
      linarith [hδ.2]
    have hlog_pos : 0 < Real.log (4 * ((2 * n + 1 : ℕ) ^ v : ℝ) / δ) :=
      Real.log_pos harg_gt1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hη_pos : 0 < η := Real.sqrt_pos.mpr (by positivity)
    have hη_sq : η ^ 2 = 8 * Real.log (4 * ((2 * n + 1 : ℕ) ^ v : ℝ) / δ) / (n : ℝ) :=
      Real.sq_sqrt (by positivity)
    have hexp_eq :
        4 * ((2 * n + 1 : ℕ) ^ v : ℝ) * Real.exp (-(n : ℝ) * η ^ 2 / 8) = δ := by
      have hneg : -(n : ℝ) * η ^ 2 / 8 = -Real.log (4 * ((2 * n + 1 : ℕ) ^ v : ℝ) / δ) := by
        rw [hη_sq]
        field_simp [hn_pos.ne']
      rw [hneg, Real.exp_neg, Real.exp_log (by positivity)]
      field_simp [hδ.1.ne']
    exact ⟨hη_pos, hexp_eq⟩
  refine ⟨fun {ε} hε ↦ hunif hε, ?_, ?_⟩
  · intro h_hat h_hat_mem δ hδ η
    obtain ⟨hη_pos, hexp_eq⟩ := heta_props hδ
    have hsub :
        {ω | η ≤ |empiricalClassRisk S (h_hat ω) ω - classRisk P (h_hat ω)|} ⊆
          {ω | ∃ h ∈ H, η ≤ |empiricalClassRisk S h ω - classRisk P h|} :=
      fun ω hω ↦ ⟨h_hat ω, h_hat_mem ω, hω⟩
    exact (measureReal_mono hsub (measure_ne_top _ _)).trans
      ((hunif hη_pos).trans_eq hexp_eq)
  · intro h_hat h_hat_mem h_erm δ hδ η
    obtain ⟨hη_pos, hexp_eq⟩ := heta_props hδ
    have hsub :
        {ω | ∃ h ∈ H, 2 * η < classRisk P (h_hat ω) - classRisk P h} ⊆
          {ω | ∃ h ∈ H, η ≤ |empiricalClassRisk S h ω - classRisk P h|} := by
      intro ω ⟨h, hh, hlt⟩
      by_contra hnot
      simp only [Set.mem_ofPred_eq, not_exists, not_and, not_le] at hnot
      have h1 := hnot (h_hat ω) (h_hat_mem ω)
      have h2 := hnot h hh
      have h1' : classRisk P (h_hat ω) < empiricalClassRisk S (h_hat ω) ω + η := by
        linarith [(abs_lt.mp h1).1]
      have h2' : empiricalClassRisk S h ω < classRisk P h + η := by
        linarith [(abs_lt.mp h2).2]
      have herm := h_erm ω h hh
      linarith
    exact (measureReal_mono hsub (measure_ne_top _ _)).trans
      ((hunif hη_pos).trans_eq hexp_eq)

/-- Affine halfspace binary classifier `x ↦ 1{w ⬝ x + b ≥ 0}` in `ℝ^d`. -/
noncomputable def linearHalfspaceClassifier {d : ℕ} (w : Fin d → ℝ) (b : ℝ)
    (x : Fin d → ℝ) : Bool :=
  decide (0 ≤ w ⬝ᵥ x + b)

/-- The uncountable hypothesis class of all affine halfspace classifiers in `ℝ^d`. -/
def linearHalfspaceClassifiers (d : ℕ) : Set ((Fin d → ℝ) → Bool) :=
  {h | ∃ w b, h = linearHalfspaceClassifier w b}

/-- Every affine halfspace classifier in `ℝ^d` is measurable. -/
lemma measurable_linearHalfspaceClassifier {d : ℕ} (w : Fin d → ℝ) (b : ℝ) :
    Measurable (linearHalfspaceClassifier w b) := by
  have hscore : Measurable (fun x : Fin d → ℝ ↦ w ⬝ᵥ x + b) :=
    (Finset.measurable_sum Finset.univ fun j _ ↦
      measurable_const.mul (measurable_pi_apply j)).add measurable_const
  have heq :
      linearHalfspaceClassifier w b = fun x ↦ if (0 : ℝ) ≤ w ⬝ᵥ x + b then true else false := by
    ext x
    simp [linearHalfspaceClassifier]
  rw [heq]
  exact Measurable.ite (hscore measurableSet_Ici) measurable_const measurable_const

/-- Positive prediction sets of `linearHalfspaceClassifiers d` equal `linearHalfspaces d`. -/
lemma classGraphSets_linearHalfspaceClassifiers (d : ℕ) :
    classGraphSets (linearHalfspaceClassifiers d) = linearHalfspaces d := by
  ext A
  constructor
  · rintro ⟨_, ⟨w, b, rfl⟩, rfl⟩
    exact ⟨w, b, by ext x; simp [halfspaceSet, linearHalfspaceClassifier]⟩
  · rintro ⟨w, b, rfl⟩
    exact ⟨linearHalfspaceClassifier w b, ⟨w, b, rfl⟩,
      by ext x; simp [halfspaceSet, linearHalfspaceClassifier]⟩

/-- The uncountable class `linearHalfspaceClassifiers d` admits a countable sample approximant
(via rational parameters `(q, r) ∈ ℚ^d × ℚ`) under every probability measure `P` on `ℝ^d × Bool`. -/
theorem hasCountableSampleApproximant_linearHalfspaceClassifiers (d : ℕ)
    (P : Measure ((Fin d → ℝ) × Bool)) [IsProbabilityMeasure P] :
    HasCountableSampleApproximant P (linearHalfspaceClassifiers d) := by
  let ratClf : (Fin d → ℚ) × ℚ → (Fin d → ℝ) → Bool :=
    fun p ↦ linearHalfspaceClassifier (fun j ↦ (p.1 j : ℝ)) (p.2 : ℝ)
  let H₀ : Set ((Fin d → ℝ) → Bool) := Set.range ratClf
  refine ⟨H₀, ?_, Set.countable_range ratClf, fun n z h hh η hη ↦ ?_⟩
  · rintro _ ⟨⟨q, r⟩, rfl⟩
    exact ⟨fun j ↦ (q j : ℝ), (r : ℝ), rfl⟩
  · rcases hh with ⟨w, b, rfl⟩
    have hdot_meas : Measurable (fun p : (Fin d → ℝ) × Bool ↦ w ⬝ᵥ p.1 + b) :=
      (Finset.measurable_sum Finset.univ fun j _ ↦
        measurable_const.mul ((measurable_pi_apply j).comp measurable_fst)).add measurable_const
    let S : ℕ → Set ((Fin d → ℝ) × Bool) :=
      fun k ↦ {p | w ⬝ᵥ p.1 + b ∈ Set.Ico (-(1 / ((k : ℝ) + 1))) 0}
    have hS_meas (k : ℕ) : MeasurableSet (S k) := hdot_meas measurableSet_Ico
    have hS_anti : Antitone S := by
      intro k₁ k₂ hk p ⟨hp1, hp2⟩
      have hk' : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hk 1
      have hinv : 1 / ((k₂ : ℝ) + 1) ≤ 1 / ((k₁ : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) hk'
      exact ⟨by linarith, hp2⟩
    have hS_inter : ⋂ k : ℕ, S k = ∅ := by
      ext p
      simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_Ico, Set.mem_empty_iff_false,
        iff_false, not_forall, S]
      by_cases hneg : w ⬝ᵥ p.1 + b < 0
      · obtain ⟨k, hk⟩ := exists_nat_gt (1 / (-(w ⬝ᵥ p.1 + b)))
        have hk1 : 1 / (-(w ⬝ᵥ p.1 + b)) < (k : ℝ) + 1 := hk.trans (lt_add_one _)
        have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have hpos_neg : 0 < -(w ⬝ᵥ p.1 + b) := by linarith
        have hdiv : 1 / ((k : ℝ) + 1) < -(w ⬝ᵥ p.1 + b) :=
          (div_lt_comm₀ hk_pos hpos_neg).mpr (by simpa [one_div] using hk1)
        exact ⟨k, fun h ↦ by linarith [h.1]⟩
      · exact ⟨0, fun h ↦ hneg h.2⟩
    have hS_tend : Filter.Tendsto (fun k ↦ P.real (S k)) Filter.atTop (nhds (0 : ℝ)) := by
      have h1 := tendsto_measure_iInter_atTop
        (fun k ↦ (hS_meas k).nullMeasurableSet) hS_anti ⟨0, measure_ne_top P (S 0)⟩
      rw [hS_inter, measure_empty] at h1
      simpa [measureReal_def, Function.comp_def] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
    have hη2 : 0 < η / 2 := half_pos hη
    obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp hS_tend (η / 2) hη2
    have hSk_lt : P.real (S k) < η / 2 := by
      have hdk := hk k le_rfl
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hdk
    let t₀ : ℝ := 1 / ((k : ℝ) + 1)
    have ht₀_pos : 0 < t₀ := by positivity
    let negIdx : Finset (Fin n) := Finset.univ.filter (fun i ↦ w ⬝ᵥ (z i).1 + b < 0)
    let negVals : Finset ℝ := negIdx.image (fun i ↦ -(w ⬝ᵥ (z i).1 + b))
    let t : ℝ := if hne : negVals.Nonempty then min t₀ (negVals.min' hne) else t₀
    have ht_pos : 0 < t := by
      dsimp only [t]
      split_ifs with hne
      · refine lt_min ht₀_pos ?_
        have hmem := negVals.min'_mem hne
        simp only [negVals, Finset.mem_image] at hmem
        rcases hmem with ⟨i, hi, hi_eq⟩
        have hi' : w ⬝ᵥ (z i).1 + b < 0 := (Finset.mem_filter.mp hi).2
        rw [← hi_eq]
        linarith
      · exact ht₀_pos
    have ht_le_t₀ : t ≤ t₀ := by
      dsimp only [t]
      split_ifs
      · exact min_le_left _ _
      · exact le_rfl
    have ht_neg (i : Fin n) (hi : w ⬝ᵥ (z i).1 + b < 0) :
        w ⬝ᵥ (z i).1 + b + t ≤ 0 := by
      have hi_mem : -(w ⬝ᵥ (z i).1 + b) ∈ negVals :=
        Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
      have hne : negVals.Nonempty := ⟨_, hi_mem⟩
      have ht_le : t ≤ -(w ⬝ᵥ (z i).1 + b) := by
        dsimp only [t]
        split_ifs
        exact (min_le_right _ _).trans (Finset.min'_le _ _ hi_mem)
      linarith
    let T : ℕ → Set ((Fin d → ℝ) × Bool) := fun m ↦ ⋃ j : Fin d, {p | (m : ℝ) < |p.1 j|}
    have hT_meas (m : ℕ) : MeasurableSet (T m) :=
      MeasurableSet.iUnion fun j ↦
        measurableSet_lt measurable_const
          (continuous_abs.measurable.comp ((measurable_pi_apply j).comp measurable_fst))
    have hT_anti : Antitone T := by
      intro m₁ m₂ hm p hp
      rw [Set.mem_iUnion] at hp ⊢
      rcases hp with ⟨j, hj⟩
      have hm' : (m₁ : ℝ) ≤ (m₂ : ℝ) := Nat.cast_le.mpr hm
      exact ⟨j, lt_of_le_of_lt hm' hj⟩
    have hT_inter : ⋂ m : ℕ, T m = ∅ := by
      ext p
      simp only [Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
        iff_false, not_forall, not_exists, not_lt, T]
      obtain ⟨m, hm⟩ := exists_nat_gt (∑ j : Fin d, |p.1 j|)
      refine ⟨m, fun j ↦ ?_⟩
      have hj : |p.1 j| ≤ ∑ j' : Fin d, |p.1 j'| :=
        Finset.single_le_sum (fun j' _ ↦ abs_nonneg (p.1 j')) (Finset.mem_univ j)
      exact hj.trans hm.le
    have hT_tend : Filter.Tendsto (fun m ↦ P.real (T m)) Filter.atTop (nhds (0 : ℝ)) := by
      have h1 := tendsto_measure_iInter_atTop
        (fun m ↦ (hT_meas m).nullMeasurableSet) hT_anti ⟨0, measure_ne_top P (T 0)⟩
      rw [hT_inter, measure_empty] at h1
      simpa [measureReal_def, Function.comp_def] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
    obtain ⟨m₀, hm₀⟩ := Metric.tendsto_atTop.mp hT_tend (η / 2) hη2
    have hTm₀_lt : P.real (T m₀) < η / 2 := by
      have hdm := hm₀ m₀ le_rfl
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hdm
    obtain ⟨m₁, hm₁⟩ := exists_nat_gt (∑ i : Fin n, ∑ j : Fin d, |(z i).1 j|)
    let m : ℕ := max m₀ m₁ + 1
    let R : ℝ := (m : ℝ)
    have hR_ge1 : (1 : ℝ) ≤ R := by
      dsimp only [R]
      exact_mod_cast (by omega : 1 ≤ m)
    have hz_bd (i : Fin n) (j : Fin d) : |(z i).1 j| ≤ R := by
      have h1 : |(z i).1 j| ≤ ∑ j' : Fin d, |(z i).1 j'| :=
        Finset.single_le_sum (fun j' _ ↦ abs_nonneg ((z i).1 j')) (Finset.mem_univ j)
      have h2 : ∑ j' : Fin d, |(z i).1 j'| ≤ ∑ i' : Fin n, ∑ j' : Fin d, |(z i').1 j'| :=
        Finset.single_le_sum
          (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ abs_nonneg ((z i').1 j'))
          (Finset.mem_univ i)
      have h3 : (m₁ : ℝ) ≤ R := by
        dsimp only [R]
        exact_mod_cast (le_trans (le_max_right m₀ m₁) (Nat.le_succ _))
      linarith [hm₁]
    let δq : ℝ := t / (4 * ((d : ℝ) + 1) * R)
    have hδq_pos : 0 < δq := by positivity
    let δr : ℝ := t / 4
    have hδr_pos : 0 < δr := by positivity
    have hrat_approx (a δ : ℝ) (hδ : 0 < δ) : ∃ q : ℚ, |(q : ℝ) - a| < δ := by
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show a - δ < a + δ by linarith)
      exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
    have hq_ex (j : Fin d) : ∃ qj : ℚ, |(qj : ℝ) - w j| < δq := hrat_approx (w j) δq hδq_pos
    choose q hq using hq_ex
    obtain ⟨r, hr⟩ := hrat_approx (b + t / 2) δr hδr_pos
    let wq : Fin d → ℝ := fun j ↦ (q j : ℝ)
    let h₀ := linearHalfspaceClassifier wq (r : ℝ)
    have happrox_ball (x : Fin d → ℝ) (hx : ∀ j : Fin d, |x j| ≤ R) :
        w ⬝ᵥ x + b < wq ⬝ᵥ x + (r : ℝ) ∧ wq ⬝ᵥ x + (r : ℝ) < w ⬝ᵥ x + b + t := by
      have hdiff : |(wq ⬝ᵥ x + (r : ℝ)) - (w ⬝ᵥ x + b + t / 2)| < t / 2 := by
        have hid :
            (wq ⬝ᵥ x + (r : ℝ)) - (w ⬝ᵥ x + b + t / 2) =
              (∑ j : Fin d, (wq j - w j) * x j) + ((r : ℝ) - (b + t / 2)) := by
          simp only [dotProduct]
          have hsub :
              (∑ j : Fin d, wq j * x j) - (∑ j : Fin d, w j * x j) =
                ∑ j : Fin d, (wq j - w j) * x j := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
          linarith
        have hsum_bd : |∑ j : Fin d, (wq j - w j) * x j| < t / 4 := by
          have h1 :
              |∑ j : Fin d, (wq j - w j) * x j| ≤
                ∑ j : Fin d, |(wq j - w j) * x j| :=
            Finset.abs_sum_le_sum_abs _ _
          have h2 : ∑ j : Fin d, |(wq j - w j) * x j| ≤ ∑ _j : Fin d, δq * R := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [abs_mul]
            exact mul_le_mul (hq j).le (hx j) (abs_nonneg _) hδq_pos.le
          have h3 : (d : ℝ) * (δq * R) < t / 4 := by
            dsimp only [δq]
            have hR0 : R ≠ 0 := by linarith
            have hd0 : (d : ℝ) + 1 ≠ 0 := by positivity
            have hmul : (d : ℝ) * (t / (4 * ((d : ℝ) + 1) * R) * R) =
                t / 4 * ((d : ℝ) / ((d : ℝ) + 1)) := by
              field_simp [hR0, hd0]
            rw [hmul]
            have hfrac : (d : ℝ) / ((d : ℝ) + 1) < 1 := by
              rw [div_lt_one (by positivity)]
              linarith
            nlinarith
          have h2' : ∑ _j : Fin d, δq * R = (d : ℝ) * (δq * R) := by simp
          linarith
        rw [hid]
        calc |(∑ j : Fin d, (wq j - w j) * x j) + ((r : ℝ) - (b + t / 2))|
            ≤ |∑ j : Fin d, (wq j - w j) * x j| + |(r : ℝ) - (b + t / 2)| :=
              abs_add_le _ _
          _ < t / 4 + t / 4 := add_lt_add hsum_bd hr
          _ = t / 2 := by ring
      have hlt := abs_lt.mp hdiff
      exact ⟨by linarith, by linarith⟩
    refine ⟨h₀, ⟨⟨q, r⟩, rfl⟩, ?_, ?_⟩
    · have hpt (i : Fin n) : h₀ (z i).1 = linearHalfspaceClassifier w b (z i).1 := by
        obtain ⟨hb1, hb2⟩ := happrox_ball (z i).1 (hz_bd i)
        by_cases hpos : 0 ≤ w ⬝ᵥ (z i).1 + b
        · have hpos' : 0 ≤ wq ⬝ᵥ (z i).1 + (r : ℝ) := by linarith
          simp [h₀, linearHalfspaceClassifier, hpos, hpos']
        · have hneg : w ⬝ᵥ (z i).1 + b < 0 := not_le.mp hpos
          have hneg' : ¬ 0 ≤ wq ⬝ᵥ (z i).1 + (r : ℝ) := by
            linarith [ht_neg i hneg]
          simp [h₀, linearHalfspaceClassifier, hpos, hneg']
      simp only [empRiskSample]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [classLoss, hpt i]
    · let h := linearHalfspaceClassifier w b
      let D : Set ((Fin d → ℝ) × Bool) := {p | h₀ p.1 ≠ h p.1}
      let E₀ : Set ((Fin d → ℝ) × Bool) := {p | h₀ p.1 ≠ p.2}
      let E : Set ((Fin d → ℝ) × Bool) := {p | h p.1 ≠ p.2}
      have hrisk_diff : |classRisk P h₀ - classRisk P h| ≤ P.real D := by
        have h1 : E₀ ⊆ E ∪ D := by
          intro p hp
          by_cases hpE : p ∈ E
          · exact Or.inl hpE
          · refine Or.inr ?_
            simp only [E₀, E, D, Set.mem_ofPred_eq, ne_eq, not_not] at hp hpE ⊢
            exact fun heq ↦ hp (heq.trans hpE)
        have h2 : E ⊆ E₀ ∪ D := by
          intro p hp
          by_cases hpE₀ : p ∈ E₀
          · exact Or.inl hpE₀
          · refine Or.inr ?_
            simp only [E₀, E, D, Set.mem_ofPred_eq, ne_eq, not_not] at hp hpE₀ ⊢
            exact fun heq ↦ hp (heq.symm.trans hpE₀)
        have hle1 : P.real E₀ ≤ P.real E + P.real D :=
          (measureReal_mono h1 (measure_ne_top _ _)).trans (measureReal_union_le E D)
        have hle2 : P.real E ≤ P.real E₀ + P.real D :=
          (measureReal_mono h2 (measure_ne_top _ _)).trans (measureReal_union_le E₀ D)
        change |P.real E₀ - P.real E| ≤ P.real D
        exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
      have hD_sub : D ⊆ T m₀ ∪ S k := by
        intro p hp
        by_cases hpT : p ∈ T m₀
        · exact Or.inl hpT
        · refine Or.inr ?_
          have hp_ball : ∀ j : Fin d, |p.1 j| ≤ R := by
            intro j
            have hnot : ¬ (m₀ : ℝ) < |p.1 j| := fun hlt ↦ hpT (Set.mem_iUnion.mpr ⟨j, hlt⟩)
            have hm0_le : (m₀ : ℝ) ≤ R := by
              dsimp only [R]
              exact_mod_cast (le_trans (le_max_left m₀ m₁) (Nat.le_succ _))
            exact (not_lt.mp hnot).trans hm0_le
          obtain ⟨hb1, hb2⟩ := happrox_ball p.1 hp_ball
          have hneg : w ⬝ᵥ p.1 + b < 0 := by
            by_contra hge
            have hpos : 0 ≤ w ⬝ᵥ p.1 + b := not_lt.mp hge
            have hpos' : 0 ≤ wq ⬝ᵥ p.1 + (r : ℝ) := by linarith
            apply hp
            simp [h₀, h, linearHalfspaceClassifier, hpos, hpos']
          have hge_neg_t : -t ≤ w ⬝ᵥ p.1 + b := by
            by_contra hlt
            have hlt' : w ⬝ᵥ p.1 + b + t < 0 := by linarith
            have hneg' : ¬ 0 ≤ wq ⬝ᵥ p.1 + (r : ℝ) := by linarith
            apply hp
            have hpos_not : ¬ 0 ≤ w ⬝ᵥ p.1 + b := not_le.mpr hneg
            simp [h₀, h, linearHalfspaceClassifier, hpos_not, hneg']
          exact ⟨by linarith, hneg⟩
      have hD_lt : P.real D < η := by
        calc P.real D
            ≤ P.real (T m₀ ∪ S k) := measureReal_mono hD_sub (measure_ne_top _ _)
          _ ≤ P.real (T m₀) + P.real (S k) := measureReal_union_le (T m₀) (S k)
          _ < η / 2 + η / 2 := add_lt_add hTm₀_lt hSk_lt
          _ = η := add_halves η
      exact hrisk_diff.trans_lt hD_lt

/-- **VC Generalization & Excess Risk Bound for Affine Halfspaces in `ℝ^d`**
(Wasserman, Theorems 22.19 & 22.26):
For the uncountable class `H = linearHalfspaceClassifiers d` in `ℝ^d` (`vcDim = d + 1`),
with ZERO countability or measurability assumptions on `ĥₙ` or supremum events:
1. `P(∃ h ∈ H, |L̂ₙ(h) - L(h)| ≥ ε) ≤ 4 (2n + 1)^(d + 1) exp(-n ε² / 8)`,
2. for `δ ∈ (0, 1)`, `P(|L̂ₙ(ĥₙ) - L(ĥₙ)| ≥ η) ≤ δ`, and
3. for any ERM classifier `ĥₙ`, `P(∃ h ∈ H, 2 η < L(ĥₙ) - L(h)) ≤ δ`. -/
theorem linearHalfspaceClassifiers_vc_generalization_bound {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d : ℕ} {P : Measure ((Fin d → ℝ) × Bool)} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) {S : Fin n → Ω → (Fin d → ℝ) × Bool}
    (hS : ∀ i, HasLaw (S i) P μ) (h_indep : iIndepFun S μ) :
    let H := linearHalfspaceClassifiers d
    (∀ {ε : ℝ}, 0 < ε →
      μ.real {ω | ∃ h ∈ H, ε ≤ |empiricalClassRisk S h ω - classRisk P h|} ≤
        4 * ((2 * n + 1 : ℕ) ^ (d + 1) : ℝ) * Real.exp (-(n : ℝ) * ε ^ 2 / 8)) ∧
    (∀ (h_hat : Ω → (Fin d → ℝ) → Bool), (∀ ω, h_hat ω ∈ H) →
      ∀ {δ : ℝ}, δ ∈ Set.Ioo (0 : ℝ) 1 →
        let η : ℝ :=
          Real.sqrt (8 * Real.log (4 * ((2 * n + 1 : ℕ) ^ (d + 1) : ℝ) / δ) / (n : ℝ))
        μ.real {ω | η ≤ |empiricalClassRisk S (h_hat ω) ω - classRisk P (h_hat ω)|} ≤ δ) ∧
    (∀ (h_hat : Ω → (Fin d → ℝ) → Bool), (∀ ω, h_hat ω ∈ H) →
      (∀ ω, ∀ h ∈ H, empiricalClassRisk S (h_hat ω) ω ≤ empiricalClassRisk S h ω) →
      ∀ {δ : ℝ}, δ ∈ Set.Ioo (0 : ℝ) 1 →
        let η : ℝ :=
          Real.sqrt (8 * Real.log (4 * ((2 * n + 1 : ℕ) ^ (d + 1) : ℝ) / δ) / (n : ℝ))
        μ.real {ω | ∃ h ∈ H, 2 * η < classRisk P (h_hat ω) - classRisk P h} ≤ δ) := by
  have hvc : vcDim (classGraphSets (linearHalfspaceClassifiers d)) ≤ ((d + 1 : ℕ) : ℕ∞) := by
    rw [classGraphSets_linearHalfspaceClassifiers, vcDim_linearClassifiers]
    norm_cast
  have hmeas : ∀ h ∈ linearHalfspaceClassifiers d, Measurable h := by
    rintro h ⟨w, b, rfl⟩
    exact measurable_linearHalfspaceClassifier w b
  exact vc_generalization_bound_of_separable hn hS h_indep
    (linearHalfspaceClassifiers d)
    (hasCountableSampleApproximant_linearHalfspaceClassifiers d P) hmeas hvc

private lemma measureReal_iSup_ge_le {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : ι → Ω → ℝ}
    (hf_bd : ∀ i ω, |f i ω| ≤ 1) {C : ℝ → ℝ} (hC_cont : Continuous C)
    (hC_nonneg : ∀ r, 0 ≤ C r)
    (hbound : ∀ r : ℝ, 0 < r → μ.real {ω | ∃ i : ι, r ≤ f i ω} ≤ C r)
    {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ε ≤ ⨆ i : ι, f i ω} ≤ C ε := by
  by_cases hne : Nonempty ι
  · let εSeq : ℕ → ℝ := fun m ↦ ε * ((m : ℝ) + 1) / ((m : ℝ) + 2)
    have hstep (m : ℕ) : μ.real {ω | ε ≤ ⨆ i : ι, f i ω} ≤ C (εSeq m) := by
      have hεm_pos : 0 < εSeq m := by positivity
      have hεm_lt : εSeq m < ε := by
        dsimp only [εSeq]
        rw [div_lt_iff₀ (by positivity)]
        nlinarith
      have hsub : {ω | ε ≤ ⨆ i : ι, f i ω} ⊆ {ω | ∃ i : ι, εSeq m ≤ f i ω} := by
        intro ω hω
        have hlt : εSeq m < ⨆ i : ι, f i ω := hεm_lt.trans_le hω
        have hbdd : BddAbove (Set.range (fun i : ι ↦ f i ω)) := by
          refine ⟨1, ?_⟩
          rintro _ ⟨i, rfl⟩
          exact (abs_le.mp (hf_bd i ω)).2
        obtain ⟨i, hi⟩ := (lt_ciSup_iff hbdd).mp hlt
        exact ⟨i, hi.le⟩
      exact (measureReal_mono hsub (measure_ne_top _ _)).trans (hbound (εSeq m) hεm_pos)
    have hε_tend : Filter.Tendsto εSeq Filter.atTop (nhds ε) := by
      have heq : εSeq = fun m : ℕ ↦ ε - ε * ((m : ℝ) + 2)⁻¹ := by
        ext m
        dsimp only [εSeq]
        have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
        field_simp [hm2]
        ring
      rw [heq]
      have hinv :
          Filter.Tendsto (fun m : ℕ ↦ ((m : ℝ) + 2)⁻¹) Filter.atTop (nhds (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hinv)
    exact ge_of_tendsto ((hC_cont.tendsto ε).comp hε_tend) (Filter.Eventually.of_forall hstep)
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    have hempty : {ω | ε ≤ ⨆ i : ι, f i ω} = ∅ := by
      ext ω
      simp [hε]
    rw [hempty, measureReal_empty]
    exact hC_nonneg ε

/-- **VC Inequality (Literal Supremum Version)** (Wasserman, Theorem 22.18):
Bounds the literal supremum event `P(⨆ h : H, |L̂ₙ(h) - L(h)| ≥ ε)` for any sample-separable
hypothesis class `H` of measurable binary classifiers. -/
theorem vc_inequality_iSup_of_separable {Ω X : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : Measure (X × Bool)} [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {S : Fin n → Ω → X × Bool} (hS : ∀ i, HasLaw (S i) P μ) (h_indep : iIndepFun S μ)
    (H : Set (X → Bool)) (hH_sep : HasCountableSampleApproximant P H)
    (hH : ∀ h ∈ H, Measurable h) {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ε ≤ ⨆ h : H, |empiricalClassRisk S h.val ω - classRisk P h.val|} ≤
      4 * (shatterCoeff (classGraphSets H) (2 * n) : ℝ) *
        Real.exp (-(n : ℝ) * ε ^ 2 / 8) := by
  let C : ℝ → ℝ := fun r ↦
    4 * (shatterCoeff (classGraphSets H) (2 * n) : ℝ) * Real.exp (-(n : ℝ) * r ^ 2 / 8)
  have hf_bd (h : H) (ω : Ω) :
      |(|empiricalClassRisk S h.val ω - classRisk P h.val|)| ≤ 1 := by
    rw [abs_abs]
    have hemp0 : 0 ≤ empiricalClassRisk S h.val ω := by
      simp only [empiricalClassRisk]
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ?_)
      exact (classLoss_mem_Icc h.val (S i ω)).1
    have hemp1 : empiricalClassRisk S h.val ω ≤ 1 := by
      simp only [empiricalClassRisk]
      calc (n : ℝ)⁻¹ * ∑ i : Fin n, classLoss h.val (S i ω)
          ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, (1 : ℝ) := by
            gcongr with i _
            exact (classLoss_mem_Icc h.val (S i ω)).2
        _ = (n : ℝ)⁻¹ * (n : ℝ) := by simp
        _ = 1 := inv_mul_cancel₀ (Nat.cast_pos.mpr hn).ne'
    have hrisk0 : 0 ≤ classRisk P h.val := measureReal_nonneg
    have hrisk1 : classRisk P h.val ≤ 1 := measureReal_le_one
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  refine measureReal_iSup_ge_le (C := C) hf_bd (by fun_prop) (fun r ↦ by positivity)
    (fun r hr ↦ ?_) hε
  have heq :
      {ω | ∃ h : H, r ≤ |empiricalClassRisk S h.val ω - classRisk P h.val|} =
        {ω | ∃ h ∈ H, r ≤ |empiricalClassRisk S h ω - classRisk P h|} := by
    ext ω
    simp [Subtype.exists]
  rw [heq]
  exact vc_inequality_of_separable hn hS h_indep H hH_sep hH hr

/-- **VC Inequality for Set Systems (Literal Supremum Version)** (Wasserman, Theorem 22.18):
Bounds the literal supremum event `P(⨆ A : 𝒜, |Q̂ₙ(A) - Q(A)| ≥ ε)` for any sample-separable
collection `𝒜` of measurable sets. -/
theorem vc_inequality_setSystem_iSup_of_separable {Ω α : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Q : Measure α} [IsProbabilityMeasure Q] {n : ℕ} (hn : 0 < n)
    {X : Fin n → Ω → α} (hX : ∀ i, HasLaw (X i) Q μ) (h_indep : iIndepFun X μ)
    (𝒜 : Set (Set α)) (h𝒜_sep : HasCountableSetApproximant Q 𝒜)
    (h𝒜_meas : ∀ A ∈ 𝒜, MeasurableSet A) {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ε ≤ ⨆ A : 𝒜, |empiricalSetProb X A.val ω - Q.real A.val|} ≤
      4 * (shatterCoeff 𝒜 (2 * n) : ℝ) * Real.exp (-(n : ℝ) * ε ^ 2 / 8) := by
  let C : ℝ → ℝ := fun r ↦
    4 * (shatterCoeff 𝒜 (2 * n) : ℝ) * Real.exp (-(n : ℝ) * r ^ 2 / 8)
  have hf_bd (A : 𝒜) (ω : Ω) : |(|empiricalSetProb X A.val ω - Q.real A.val|)| ≤ 1 := by
    rw [abs_abs]
    have hemp0 : 0 ≤ empiricalSetProb X A.val ω := by
      simp only [empiricalSetProb]
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ?_)
      exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
    have hemp1 : empiricalSetProb X A.val ω ≤ 1 := by
      simp only [empiricalSetProb]
      calc (n : ℝ)⁻¹ * ∑ i : Fin n, A.val.indicator (fun _ ↦ (1 : ℝ)) (X i ω)
          ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, (1 : ℝ) := by
            gcongr with i _
            exact Set.indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ zero_le_one) _
        _ = (n : ℝ)⁻¹ * (n : ℝ) := by simp
        _ = 1 := inv_mul_cancel₀ (Nat.cast_pos.mpr hn).ne'
    have hq0 : 0 ≤ Q.real A.val := measureReal_nonneg
    have hq1 : Q.real A.val ≤ 1 := measureReal_le_one
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  refine measureReal_iSup_ge_le (C := C) hf_bd (by fun_prop) (fun r ↦ by positivity)
    (fun r hr ↦ ?_) hε
  have heq :
      {ω | ∃ A : 𝒜, r ≤ |empiricalSetProb X A.val ω - Q.real A.val|} =
        {ω | ∃ A ∈ 𝒜, r ≤ |empiricalSetProb X A ω - Q.real A|} := by
    ext ω
    simp [Subtype.exists]
  rw [heq]
  exact vc_inequality_setSystem_of_separable hn hX h_indep 𝒜 h𝒜_sep h𝒜_meas hr

private lemma sum_two_pow_lt (m : ℕ) : ∑ i : Fin m, 2 ^ i.val < 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, Fin.val_last, pow_succ']
    have hsum : (∑ i : Fin m, 2 ^ i.castSucc.val) = ∑ i : Fin m, 2 ^ i.val := rfl
    omega

private lemma binary_weights_eq_imp :
    ∀ {n : ℕ} (a b : Fin n → Bool),
      (∑ i : Fin n, (if a i then 2 ^ i.val else 0)) =
        (∑ i : Fin n, (if b i then 2 ^ i.val else 0)) →
      ∀ i : Fin n, a i = b i
  | 0, _, _, _, i => Fin.elim0 i
  | m + 1, a, b, hsum, i => by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.val_last] at hsum
    have hle (c : Fin (m + 1) → Bool) :
        ∑ j : Fin m, (if c j.castSucc then 2 ^ j.val else 0) < 2 ^ m := by
      have h1 :
          ∑ j : Fin m, (if c j.castSucc then 2 ^ j.val else 0) ≤
            ∑ j : Fin m, 2 ^ j.val :=
        Finset.sum_le_sum fun j _ ↦ by
          split_ifs <;> [exact le_rfl; exact Nat.zero_le _]
      exact h1.trans_lt (sum_two_pow_lt m)
    have ha := hle a
    have hb := hle b
    have hlast : a (Fin.last m) = b (Fin.last m) := by
      cases ha_l : a (Fin.last m) <;> cases hb_l : b (Fin.last m)
      · rfl
      · simp [ha_l, hb_l] at hsum
        omega
      · simp [ha_l, hb_l] at hsum
        omega
      · rfl
    have hrest :
        (∑ j : Fin m, (if a j.castSucc then 2 ^ j.castSucc.val else 0)) =
          (∑ j : Fin m, (if b j.castSucc then 2 ^ j.castSucc.val else 0)) := by
      rw [hlast] at hsum
      exact Nat.add_right_cancel hsum
    have ih := binary_weights_eq_imp (fun j ↦ a j.castSucc) (fun j ↦ b j.castSucc) hrest
    exact Fin.lastCases hlast ih i

/-- The set system `linearHalfspaces d` admits a countable set approximant under every
probability measure `Q` on `ℝ^d`, obtained by pushing `Q` forward along `x ↦ (x, false)` into
`hasCountableSampleApproximant_linearHalfspaceClassifiers`. -/
theorem hasCountableSetApproximant_linearHalfspaces (d : ℕ)
    (Q : Measure (Fin d → ℝ)) [IsProbabilityMeasure Q] :
    HasCountableSetApproximant Q (linearHalfspaces d) := by
  let g : (Fin d → ℝ) → (Fin d → ℝ) × Bool := fun x ↦ (x, false)
  have hg : Measurable g := measurable_id.prodMk measurable_const
  let P : Measure ((Fin d → ℝ) × Bool) := Q.map g
  have _ : IsProbabilityMeasure P :=
    ⟨by rw [Measure.map_apply hg MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  obtain ⟨H₀, hH₀_sub, hH₀_cnt, happrox⟩ :=
    hasCountableSampleApproximant_linearHalfspaceClassifiers d P
  let toSet : ((Fin d → ℝ) → Bool) → Set (Fin d → ℝ) := fun h ↦ {x | h x = true}
  have hrisk_eq {h : (Fin d → ℝ) → Bool} (hh : Measurable h) :
      classRisk P h = Q.real (toSet h) := by
    have hm_err : MeasurableSet {p : (Fin d → ℝ) × Bool | h p.1 ≠ p.2} := by
      have hset :
          {p : (Fin d → ℝ) × Bool | h p.1 ≠ p.2} =
            ({x | h x = true} ×ˢ ({false} : Set Bool)) ∪
              ({x | h x = false} ×ˢ ({true} : Set Bool)) := by
        ext ⟨x, b⟩
        cases b <;> cases h x <;> simp
      rw [hset]
      exact ((hh (MeasurableSet.singleton true)).prod (MeasurableSet.singleton false)).union
        ((hh (MeasurableSet.singleton false)).prod (MeasurableSet.singleton true))
    have hpre : g ⁻¹' {p : (Fin d → ℝ) × Bool | h p.1 ≠ p.2} = toSet h := by
      ext x
      simp [g, toSet]
    rw [classRisk, measureReal_def, measureReal_def, Measure.map_apply hg hm_err, hpre]
  have hmeas_of_mem {h : (Fin d → ℝ) → Bool} (hh : h ∈ linearHalfspaceClassifiers d) :
      Measurable h := by
    rcases hh with ⟨w, b, rfl⟩
    exact measurable_linearHalfspaceClassifier w b
  refine ⟨toSet '' H₀, ?_, hH₀_cnt.image toSet, fun n x A hA η hη ↦ ?_⟩
  · rintro _ ⟨h, hh, rfl⟩
    rw [← classGraphSets_linearHalfspaceClassifiers d]
    exact ⟨h, hH₀_sub hh, rfl⟩
  · rcases hA with ⟨w, b, rfl⟩
    let h := linearHalfspaceClassifier w b
    have hh_mem : h ∈ linearHalfspaceClassifiers d := ⟨w, b, rfl⟩
    have htoSet_h : toSet h = halfspaceSet w b := by
      ext y
      simp [toSet, h, linearHalfspaceClassifier, halfspaceSet]
    by_cases hn0 : n = 0
    · subst hn0
      obtain ⟨h₀, hh₀, _, hrisk_lt⟩ := happrox 0 Fin.elim0 h hh_mem η hη
      refine ⟨toSet h₀, ⟨h₀, hh₀, rfl⟩, fun i ↦ Fin.elim0 i, ?_⟩
      rw [← htoSet_h, ← hrisk_eq (hmeas_of_mem (hH₀_sub hh₀)), ← hrisk_eq (hmeas_of_mem hh_mem)]
      exact hrisk_lt
    · let K := Σ i : Fin n, Fin (2 ^ i.val)
      have hK_pos : 0 < Fintype.card K :=
        Fintype.card_pos_iff.mpr ⟨⟨⟨0, Nat.pos_of_ne_zero hn0⟩, ⟨0, by positivity⟩⟩⟩
      let e : Fin (Fintype.card K) ≃ K := (Fintype.equivFin K).symm
      let z : Fin (Fintype.card K) → (Fin d → ℝ) × Bool := fun m ↦ (x (e m).fst, false)
      obtain ⟨h₀, hh₀, hemp_eq, hrisk_lt⟩ := happrox (Fintype.card K) z h hh_mem η hη
      have hsum_eq :
          (∑ m : Fin (Fintype.card K), classLoss h₀ (z m)) =
            ∑ m : Fin (Fintype.card K), classLoss h (z m) := by
        simp only [empRiskSample] at hemp_eq
        have hcard_ne : ((Fintype.card K : ℕ) : ℝ)⁻¹ ≠ 0 := by positivity
        exact mul_left_cancel₀ hcard_ne hemp_eq
      have hsum_K :
          (∑ p : K, classLoss h₀ (x p.fst, false)) =
            ∑ p : K, classLoss h (x p.fst, false) := by
        calc ∑ p : K, classLoss h₀ (x p.fst, false)
            = ∑ m : Fin (Fintype.card K), classLoss h₀ (z m) :=
              (Fintype.sum_equiv e _ (fun p ↦ classLoss h₀ (x p.fst, false)) fun _ ↦ rfl).symm
          _ = ∑ m : Fin (Fintype.card K), classLoss h (z m) := hsum_eq
          _ = ∑ p : K, classLoss h (x p.fst, false) :=
              Fintype.sum_equiv e _ (fun p ↦ classLoss h (x p.fst, false)) fun _ ↦ rfl
      have hsum_nat :
          (∑ i : Fin n, (if h₀ (x i) then 2 ^ i.val else 0)) =
            ∑ i : Fin n, (if h (x i) then 2 ^ i.val else 0) := by
        have hcast :
            ((∑ i : Fin n, (if h₀ (x i) then 2 ^ i.val else 0) : ℕ) : ℝ) =
              ((∑ i : Fin n, (if h (x i) then 2 ^ i.val else 0) : ℕ) : ℝ) := by
          have hreal (f : (Fin d → ℝ) → Bool) :
              ((∑ i : Fin n, (if f (x i) then 2 ^ i.val else 0) : ℕ) : ℝ) =
                ∑ p : K, classLoss f (x p.fst, false) := by
            rw [Fintype.sum_sigma]
            push_cast
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, classLoss]
            by_cases hfx : f (x i) = true
            · simp [hfx]
            · simp [hfx]
          rw [hreal h₀, hreal h, hsum_K]
        exact Nat.cast_injective hcast
      have hpt := binary_weights_eq_imp (fun i ↦ h₀ (x i)) (fun i ↦ h (x i)) hsum_nat
      refine ⟨toSet h₀, ⟨h₀, hh₀, rfl⟩, fun i ↦ ?_, ?_⟩
      · simp [toSet, ← htoSet_h, hpt i]
      · rw [← htoSet_h, ← hrisk_eq (hmeas_of_mem (hH₀_sub hh₀)), ← hrisk_eq (hmeas_of_mem hh_mem)]
        exact hrisk_lt

/-- **Set-System VC Inequality for Affine Halfspaces in `ℝ^d`**
(Wasserman, Theorems 22.18 & 22.26):
For i.i.d. `Xᵢ ~ Q` on `ℝ^d` (`vcDim = d + 1`),
`P(∃ A ∈ linearHalfspaces d, |Q̂ₙ(A) - Q(A)| ≥ ε) ≤ 4 (2n + 1)^(d + 1) exp(-n ε² / 8)`. -/
theorem linearHalfspaces_vc_inequality_setSystem {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
    {Q : Measure (Fin d → ℝ)} [IsProbabilityMeasure Q] {n : ℕ} (hn : 0 < n)
    {X : Fin n → Ω → (Fin d → ℝ)} (hX : ∀ i, HasLaw (X i) Q μ)
    (h_indep : iIndepFun X μ) {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ∃ A ∈ linearHalfspaces d, ε ≤ |empiricalSetProb X A ω - Q.real A|} ≤
      4 * ((2 * n + 1 : ℕ) ^ (d + 1) : ℝ) * Real.exp (-(n : ℝ) * ε ^ 2 / 8) := by
  have hmeas : ∀ A ∈ linearHalfspaces d, MeasurableSet A := by
    rintro A ⟨w, b, rfl⟩
    have heq : halfspaceSet w b = {x | linearHalfspaceClassifier w b x = true} := by
      ext x
      simp [halfspaceSet, linearHalfspaceClassifier]
    rw [heq]
    exact (measurable_linearHalfspaceClassifier w b) (MeasurableSet.singleton true)
  have hvc : vcDim (linearHalfspaces d) ≤ ((d + 1 : ℕ) : ℕ∞) := by
    rw [vcDim_linearClassifiers]
    norm_cast
  exact vc_inequality_setSystem_of_vcDim hn hX h_indep (linearHalfspaces d)
    (hasCountableSetApproximant_linearHalfspaces d Q) hmeas hvc hε

/-- Affine halfspace binary classifier `x ↦ 1{⟪w, x⟫ + b ≥ 0}` in
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def euclideanHalfspaceClassifier {d : ℕ} (w : EuclideanSpace ℝ (Fin d))
    (b : ℝ) (x : EuclideanSpace ℝ (Fin d)) : Bool :=
  decide (0 ≤ inner ℝ w x + b)

/-- The uncountable hypothesis class of all affine halfspace classifiers in
`EuclideanSpace ℝ (Fin d)`. -/
def euclideanHalfspaceClassifiers (d : ℕ) : Set (EuclideanSpace ℝ (Fin d) → Bool) :=
  {h | ∃ w b, h = euclideanHalfspaceClassifier w b}

/-- Every affine halfspace classifier in `EuclideanSpace ℝ (Fin d)` is measurable. -/
lemma measurable_euclideanHalfspaceClassifier {d : ℕ} (w : EuclideanSpace ℝ (Fin d))
    (b : ℝ) : Measurable (euclideanHalfspaceClassifier w b) := by
  have hscore : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ inner ℝ w x + b) :=
    ((continuous_const.inner continuous_id).add continuous_const).measurable
  have heq :
      euclideanHalfspaceClassifier w b =
        fun x ↦ if (0 : ℝ) ≤ inner ℝ w x + b then true else false := by
    ext x
    simp [euclideanHalfspaceClassifier]
  rw [heq]
  exact Measurable.ite (hscore measurableSet_Ici) measurable_const measurable_const

/-- Positive prediction sets of `euclideanHalfspaceClassifiers d` equal
`euclideanHalfspaces d`. -/
lemma classGraphSets_euclideanHalfspaceClassifiers (d : ℕ) :
    classGraphSets (euclideanHalfspaceClassifiers d) = euclideanHalfspaces d := by
  ext A
  constructor
  · rintro ⟨_, ⟨w, b, rfl⟩, rfl⟩
    exact ⟨w, b, by ext x; simp [euclideanHalfspaceClassifier]⟩
  · rintro ⟨w, b, rfl⟩
    exact ⟨euclideanHalfspaceClassifier w b, ⟨w, b, rfl⟩,
      by ext x; simp [euclideanHalfspaceClassifier]⟩

/-- The uncountable class `euclideanHalfspaceClassifiers d` admits a countable sample
approximant under every probability measure `P` on `EuclideanSpace ℝ (Fin d) × Bool`. -/
theorem hasCountableSampleApproximant_euclideanHalfspaceClassifiers (d : ℕ)
    (P : Measure (EuclideanSpace ℝ (Fin d) × Bool)) [IsProbabilityMeasure P] :
    HasCountableSampleApproximant P (euclideanHalfspaceClassifiers d) := by
  let φ_inv : (EuclideanSpace ℝ (Fin d) × Bool) → (Fin d → ℝ) × Bool :=
    fun p ↦ (WithLp.ofLp p.1, p.2)
  have hφ_inv : Measurable φ_inv :=
    ((WithLp.measurable_ofLp 2 (Fin d → ℝ)).comp measurable_fst).prodMk measurable_snd
  let P' : Measure ((Fin d → ℝ) × Bool) := P.map φ_inv
  have _ : IsProbabilityMeasure P' :=
    ⟨by rw [Measure.map_apply hφ_inv MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  obtain ⟨H₀', hH₀'_sub, hH₀'_cnt, happrox'⟩ :=
    hasCountableSampleApproximant_linearHalfspaceClassifiers d P'
  let lift : ((Fin d → ℝ) → Bool) → EuclideanSpace ℝ (Fin d) → Bool :=
    fun h' x ↦ h' (WithLp.ofLp x)
  have hinner (w : EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
      inner ℝ w x = w.ofLp ⬝ᵥ x.ofLp := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comm]
  have hrisk_eq {h' : (Fin d → ℝ) → Bool} (hh' : Measurable h') :
      classRisk P (lift h') = classRisk P' h' := by
    have hm_err : MeasurableSet {q : (Fin d → ℝ) × Bool | h' q.1 ≠ q.2} := by
      have hset :
          {q : (Fin d → ℝ) × Bool | h' q.1 ≠ q.2} =
            ({x | h' x = true} ×ˢ ({false} : Set Bool)) ∪
              ({x | h' x = false} ×ˢ ({true} : Set Bool)) := by
        ext ⟨x, b⟩
        cases b <;> cases h' x <;> simp
      rw [hset]
      exact ((hh' (MeasurableSet.singleton true)).prod (MeasurableSet.singleton false)).union
        ((hh' (MeasurableSet.singleton false)).prod (MeasurableSet.singleton true))
    have hpre : φ_inv ⁻¹' {q : (Fin d → ℝ) × Bool | h' q.1 ≠ q.2} =
        {p : EuclideanSpace ℝ (Fin d) × Bool | lift h' p.1 ≠ p.2} := by
      ext p
      simp [φ_inv, lift]
    rw [classRisk, classRisk, measureReal_def, measureReal_def,
      Measure.map_apply hφ_inv hm_err, hpre]
  have hmeas_of_mem {h' : (Fin d → ℝ) → Bool} (hh' : h' ∈ linearHalfspaceClassifiers d) :
      Measurable h' := by
    rcases hh' with ⟨w, b, rfl⟩
    exact measurable_linearHalfspaceClassifier w b
  refine ⟨lift '' H₀', ?_, hH₀'_cnt.image lift, fun n z h hh η hη ↦ ?_⟩
  · rintro _ ⟨h', hh', rfl⟩
    rcases hH₀'_sub hh' with ⟨w', b', rfl⟩
    refine ⟨WithLp.toLp 2 w', b', ?_⟩
    ext x
    simp only [lift, linearHalfspaceClassifier, euclideanHalfspaceClassifier, hinner]
  · rcases hh with ⟨w, b, rfl⟩
    let h' := linearHalfspaceClassifier w.ofLp b
    have hh'_mem : h' ∈ linearHalfspaceClassifiers d := ⟨w.ofLp, b, rfl⟩
    have hlift_eq : lift h' = euclideanHalfspaceClassifier w b := by
      ext x
      simp only [lift, h', linearHalfspaceClassifier, euclideanHalfspaceClassifier, hinner]
    let z' : Fin n → (Fin d → ℝ) × Bool := fun i ↦ φ_inv (z i)
    obtain ⟨h₀', hh₀', hemp_eq, hrisk_lt⟩ := happrox' n z' h' hh'_mem η hη
    refine ⟨lift h₀', ⟨h₀', hh₀', rfl⟩, ?_, ?_⟩
    · have hrisk_samp : empRiskSample z (lift h₀') = empRiskSample z' h₀' := rfl
      have hrisk_orig :
          empRiskSample z (euclideanHalfspaceClassifier w b) = empRiskSample z' h' := by
        rw [← hlift_eq]
        rfl
      rw [hrisk_samp, hrisk_orig, hemp_eq]
    · rw [← hlift_eq, hrisk_eq (hmeas_of_mem (hH₀'_sub hh₀')), hrisk_eq (hmeas_of_mem hh'_mem)]
      exact hrisk_lt

/-- **VC Generalization & Excess Risk Bound for Euclidean Halfspaces**
(Wasserman, Theorems 22.19 & 22.26):
For the uncountable class `H = euclideanHalfspaceClassifiers d` in `EuclideanSpace ℝ (Fin d)`
(`vcDim = d + 1`), with ZERO countability or measurability assumptions on `ĥₙ` or supremum
events:
1. `P(∃ h ∈ H, |L̂ₙ(h) - L(h)| ≥ ε) ≤ 4 (2n + 1)^(d + 1) exp(-n ε² / 8)`,
2. for `δ ∈ (0, 1)`, `P(|L̂ₙ(ĥₙ) - L(ĥₙ)| ≥ η) ≤ δ`, and
3. for any ERM classifier `ĥₙ`, `P(∃ h ∈ H, 2 η < L(ĥₙ) - L(h)) ≤ δ`. -/
theorem euclideanHalfspaceClassifiers_vc_generalization_bound {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d : ℕ} {P : Measure (EuclideanSpace ℝ (Fin d) × Bool)} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) {S : Fin n → Ω → EuclideanSpace ℝ (Fin d) × Bool}
    (hS : ∀ i, HasLaw (S i) P μ) (h_indep : iIndepFun S μ) :
    let H := euclideanHalfspaceClassifiers d
    (∀ {ε : ℝ}, 0 < ε →
      μ.real {ω | ∃ h ∈ H, ε ≤ |empiricalClassRisk S h ω - classRisk P h|} ≤
        4 * ((2 * n + 1 : ℕ) ^ (d + 1) : ℝ) * Real.exp (-(n : ℝ) * ε ^ 2 / 8)) ∧
    (∀ (h_hat : Ω → EuclideanSpace ℝ (Fin d) → Bool), (∀ ω, h_hat ω ∈ H) →
      ∀ {δ : ℝ}, δ ∈ Set.Ioo (0 : ℝ) 1 →
        let η : ℝ :=
          Real.sqrt (8 * Real.log (4 * ((2 * n + 1 : ℕ) ^ (d + 1) : ℝ) / δ) / (n : ℝ))
        μ.real {ω | η ≤ |empiricalClassRisk S (h_hat ω) ω - classRisk P (h_hat ω)|} ≤ δ) ∧
    (∀ (h_hat : Ω → EuclideanSpace ℝ (Fin d) → Bool), (∀ ω, h_hat ω ∈ H) →
      (∀ ω, ∀ h ∈ H, empiricalClassRisk S (h_hat ω) ω ≤ empiricalClassRisk S h ω) →
      ∀ {δ : ℝ}, δ ∈ Set.Ioo (0 : ℝ) 1 →
        let η : ℝ :=
          Real.sqrt (8 * Real.log (4 * ((2 * n + 1 : ℕ) ^ (d + 1) : ℝ) / δ) / (n : ℝ))
        μ.real {ω | ∃ h ∈ H, 2 * η < classRisk P (h_hat ω) - classRisk P h} ≤ δ) := by
  have hvc :
      vcDim (classGraphSets (euclideanHalfspaceClassifiers d)) ≤ ((d + 1 : ℕ) : ℕ∞) := by
    rw [classGraphSets_euclideanHalfspaceClassifiers, vcDim_euclideanHalfspaces]
    norm_cast
  have hmeas : ∀ h ∈ euclideanHalfspaceClassifiers d, Measurable h := by
    rintro h ⟨w, b, rfl⟩
    exact measurable_euclideanHalfspaceClassifier w b
  exact vc_generalization_bound_of_separable hn hS h_indep
    (euclideanHalfspaceClassifiers d)
    (hasCountableSampleApproximant_euclideanHalfspaceClassifiers d P) hmeas hvc

end VCInequalityGeneral

section MaxMarginSVM

open scoped RealInnerProductSpace Matrix

/-- A labeled finite dataset `(xᵢ, yᵢ)` is **strictly linearly separable** if there exist
`w, b` such that `yᵢ (⟪w, xᵢ⟫ + b) > 0` for all `i`. -/
def LinearlySeparable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}
    (x : Fin m → E) (y : Fin m → ℝ) : Prop :=
  ∃ (w : E) (b : ℝ), ∀ i : Fin m, 0 < y i * (⟪w, x i⟫ + b)

/-- Feasible set for canonical margin-1 SVM constraints:
`{ (w, b) | ∀ i, 1 ≤ yᵢ (⟪w, xᵢ⟫ + b) }`. -/
def SvmFeasible {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}
    (x : Fin m → E) (y : Fin m → ℝ) : Set (E × ℝ) :=
  {p | ∀ i : Fin m, 1 ≤ y i * (⟪p.1, x i⟫ + p.2)}

/-- Margin-1 separability predicate: `∃ (w, b), (w, b) ∈ SvmFeasible x y`. -/
def MarginSeparable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}
    (x : Fin m → E) (y : Fin m → ℝ) : Prop :=
  (SvmFeasible x y).Nonempty

/-- **Margin-Rescaling Equivalence & Geometric Margin** (Wasserman, Theorem 22.27):
Strict linear separability is equivalent to margin-1 feasibility `SvmFeasible x y`, and for
binary labels `yᵢ ∈ {1, -1}` any `(w, b) ∈ SvmFeasible x y` separating both classes satisfies
`w ≠ 0` and geometric margin `1 / ‖w‖` separating points by
`2 ≤ ‖w‖ * ‖x i - x j‖`. -/
theorem linearlySeparable_iff_margin_ge_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ} (x : Fin m → E) (y : Fin m → ℝ) :
    LinearlySeparable x y ↔ MarginSeparable x y := by
  constructor
  · rintro ⟨w, b, hw⟩
    by_cases hm : 0 < m
    · have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
      let vals : Finset ℝ := Finset.univ.image (fun i ↦ y i * (⟪w, x i⟫ + b))
      let γ : ℝ := vals.min' (Finset.univ_nonempty.image _)
      have hγ_pos : 0 < γ := by
        have hmem := vals.min'_mem (Finset.univ_nonempty.image _)
        simp only [vals, Finset.mem_image, Finset.mem_univ, true_and] at hmem
        rcases hmem with ⟨i, hi⟩
        dsimp only [γ, vals]
        rw [← hi]
        exact hw i
      refine ⟨(γ⁻¹ • w, γ⁻¹ * b), fun i ↦ ?_⟩
      have hi_ge : γ ≤ y i * (⟪w, x i⟫ + b) :=
        Finset.min'_le vals _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      have heq :
          y i * (⟪γ⁻¹ • w, x i⟫ + γ⁻¹ * b) =
            γ⁻¹ * (y i * (⟪w, x i⟫ + b)) := by
        rw [real_inner_smul_left]
        ring
      rw [heq]
      calc (1 : ℝ) = γ⁻¹ * γ := (inv_mul_cancel₀ hγ_pos.ne').symm
        _ ≤ γ⁻¹ * (y i * (⟪w, x i⟫ + b)) :=
            mul_le_mul_of_nonneg_left hi_ge (inv_nonneg.mpr hγ_pos.le)
    · refine ⟨(0, 0), fun i ↦ absurd i.isLt (by omega)⟩
  · rintro ⟨⟨w, b⟩, hwb⟩
    exact ⟨w, b, fun i ↦ lt_of_lt_of_le zero_lt_one (hwb i)⟩

theorem svm_geometric_margin_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} {x : Fin m → E} {y : Fin m → ℝ} {w : E} {b : ℝ}
    (hwb : (w, b) ∈ SvmFeasible x y) {i j : Fin m} (hi : y i = 1) (hj : y j = -1) :
    w ≠ 0 ∧ 2 ≤ ‖w‖ * ‖x i - x j‖ ∧
      2 / ‖w‖ ≤ (⟪(‖w‖⁻¹) • w, x i⟫ + ‖w‖⁻¹ * b) -
        (⟪(‖w‖⁻¹) • w, x j⟫ + ‖w‖⁻¹ * b) := by
  have hi' : 1 ≤ ⟪w, x i⟫ + b := by simpa [SvmFeasible, hi] using hwb i
  have hj' : ⟪w, x j⟫ + b ≤ -1 := by
    have h := hwb j
    simp only [hj] at h
    linarith
  have hdiff : 2 ≤ ⟪w, x i - x j⟫ := by
    rw [inner_sub_right]
    linarith
  have hcs : ⟪w, x i - x j⟫ ≤ ‖w‖ * ‖x i - x j‖ :=
    real_inner_le_norm w (x i - x j)
  have h2_norm : 2 ≤ ‖w‖ * ‖x i - x j‖ := hdiff.trans hcs
  have hw_ne : w ≠ 0 := by
    intro hzero
    simp [hzero] at h2_norm
    linarith
  have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  refine ⟨hw_ne, h2_norm, ?_⟩
  rw [real_inner_smul_left, real_inner_smul_left]
  calc 2 / ‖w‖ = ‖w‖⁻¹ * 2 := by ring
    _ ≤ ‖w‖⁻¹ * ((⟪w, x i⟫ + b) - (⟪w, x j⟫ + b)) := by
        refine mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hnorm_pos.le)
    _ = (‖w‖⁻¹ * ⟪w, x i⟫ + ‖w‖⁻¹ * b) -
          (‖w‖⁻¹ * ⟪w, x j⟫ + ‖w‖⁻¹ * b) := by ring

/-- **Maximal-Margin Hyperplane Uniqueness** (Wasserman, Theorem 22.28, Part I):
By strict convexity of `‖w‖²`, any two minimizers `(w₁, b₁)` and `(w₂, b₂)` of
`‖w‖²` over `SvmFeasible x y` share the exact same weight vector `w₁ = w₂`. -/
theorem maxMargin_unique {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} {x : Fin m → E} {y : Fin m → ℝ} {p₁ p₂ : E × ℝ}
    (hp₁ : p₁ ∈ SvmFeasible x y) (hp₂ : p₂ ∈ SvmFeasible x y)
    (hmin₁ : ∀ q ∈ SvmFeasible x y, ‖p₁.1‖ ^ 2 ≤ ‖q.1‖ ^ 2)
    (hmin₂ : ∀ q ∈ SvmFeasible x y, ‖p₂.1‖ ^ 2 ≤ ‖q.1‖ ^ 2) :
    p₁.1 = p₂.1 := by
  let pmid : E × ℝ := ((1 / 2 : ℝ) • (p₁.1 + p₂.1), (p₁.2 + p₂.2) / 2)
  have hpmid : pmid ∈ SvmFeasible x y := by
    intro i
    simp only [pmid, inner_add_left, real_inner_smul_left]
    have h1 := hp₁ i
    have h2 := hp₂ i
    linarith
  have hnorm_eq : ‖p₁.1‖ ^ 2 = ‖p₂.1‖ ^ 2 :=
    le_antisymm (hmin₁ p₂ hp₂) (hmin₂ p₁ hp₁)
  have hmid_ge : ‖p₁.1‖ ^ 2 ≤ ‖(1 / 2 : ℝ) • (p₁.1 + p₂.1)‖ ^ 2 :=
    hmin₁ pmid hpmid
  have hadd_ge : 4 * ‖p₁.1‖ ^ 2 ≤ ‖p₁.1 + p₂.1‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow] at hmid_ge
    linarith
  have hpar :
      ‖p₁.1 + p₂.1‖ ^ 2 + ‖p₁.1 - p₂.1‖ ^ 2 =
        2 * ‖p₁.1‖ ^ 2 + 2 * ‖p₂.1‖ ^ 2 := by
    rw [parallelogram_law_with_norm ℝ p₁.1 p₂.1]
    ring
  have hsub_sq : ‖p₁.1 - p₂.1‖ ^ 2 ≤ 0 := by linarith
  have hsub_zero : ‖p₁.1 - p₂.1‖ = 0 := by nlinarith [norm_nonneg (p₁.1 - p₂.1)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hsub_zero)

theorem maxMargin_bias_unique {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} {x : Fin m → E} {y : Fin m → ℝ} (hy : ∀ i : Fin m, y i = 1 ∨ y i = -1)
    {w : E} (hw : w ≠ 0) {b₁ b₂ : ℝ}
    (hb₁ : (w, b₁) ∈ SvmFeasible x y) (hb₂ : (w, b₂) ∈ SvmFeasible x y)
    (hmin : ∀ q ∈ SvmFeasible x y, ‖w‖ ^ 2 ≤ ‖q.1‖ ^ 2) :
    b₁ = b₂ := by
  by_contra hne
  let c : ℝ := 1 + |b₁ - b₂| / 2
  have hc_gt1 : 1 < c := by
    have hpos : 0 < |b₁ - b₂| := abs_pos.mpr (sub_ne_zero.mpr hne)
    dsimp only [c]
    linarith
  have hc_pos : 0 < c := by positivity
  let bmid : ℝ := (b₁ + b₂) / 2
  have hfeas : (c⁻¹ • w, c⁻¹ * bmid) ∈ SvmFeasible x y := by
    intro i
    have h1 := hb₁ i
    have h2 := hb₂ i
    have hc_margin : c ≤ y i * (⟪w, x i⟫ + bmid) := by
      rcases hy i with hyi | hyi
      · simp only [hyi, one_mul] at h1 h2
        rw [hyi, one_mul]
        dsimp only [c, bmid]
        rcases le_total 0 (b₁ - b₂) with h0 | h0
        · rw [abs_of_nonneg h0]
          linarith
        · rw [abs_of_nonpos h0, neg_sub]
          linarith
      · simp only [hyi] at h1 h2
        rw [hyi]
        dsimp only [c, bmid]
        rcases le_total 0 (b₁ - b₂) with h0 | h0
        · rw [abs_of_nonneg h0]
          linarith
        · rw [abs_of_nonpos h0, neg_sub]
          linarith
    have heq :
        y i * (⟪c⁻¹ • w, x i⟫ + c⁻¹ * bmid) =
          c⁻¹ * (y i * (⟪w, x i⟫ + bmid)) := by
      rw [real_inner_smul_left]
      ring
    rw [heq]
    calc (1 : ℝ) = c⁻¹ * c := (inv_mul_cancel₀ hc_pos.ne').symm
      _ ≤ c⁻¹ * (y i * (⟪w, x i⟫ + bmid)) :=
          mul_le_mul_of_nonneg_left hc_margin (inv_nonneg.mpr hc_pos.le)
  have hle := hmin (c⁻¹ • w, c⁻¹ * bmid) hfeas
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le), mul_pow] at hle
  have hw_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw)
  have hcinv_lt1 : (c⁻¹) ^ 2 < 1 := by
    have h1 : c⁻¹ < 1 := inv_lt_one_of_one_lt₀ hc_gt1
    nlinarith [inv_nonneg.mpr hc_pos.le]
  nlinarith

/-- **Existence of Maximal-Margin Hyperplane Minimizer** (Wasserman, Theorem 22.28, Part II):
In a finite-dimensional inner product space, whenever `MarginSeparable x y` holds, there
exists `(w_star, b_star) ∈ SvmFeasible x y` minimizing `‖w‖²` over `SvmFeasible x y`. -/
theorem exists_maxMargin_minimizer {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {m : ℕ} {x : Fin m → E} {y : Fin m → ℝ}
    (hsep : MarginSeparable x y) :
    ∃ p ∈ SvmFeasible x y, ∀ q ∈ SvmFeasible x y, ‖p.1‖ ^ 2 ≤ ‖q.1‖ ^ 2 := by
  classical
  by_cases hpos_only : ∀ i : Fin m, 0 < y i
  · by_cases hm : 0 < m
    · have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
      let b0 : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (y i)⁻¹)
      refine ⟨(0, b0), fun i ↦ ?_, fun q _ ↦ by simp⟩
      have hbi : (y i)⁻¹ ≤ b0 := Finset.le_sup' (fun j ↦ (y j)⁻¹) (Finset.mem_univ i)
      dsimp only
      rw [inner_zero_left, zero_add]
      calc (1 : ℝ) = y i * (y i)⁻¹ := (mul_inv_cancel₀ (hpos_only i).ne').symm
        _ ≤ y i * b0 := mul_le_mul_of_nonneg_left hbi (hpos_only i).le
    · refine ⟨(0, 0), fun i ↦ absurd i.isLt (Nat.not_lt.mpr (by omega)),
        fun q _ ↦ by simp⟩
  · by_cases hneg_only : ∀ i : Fin m, y i < 0
    · by_cases hm : 0 < m
      · have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
        let b0 : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (y i)⁻¹)
        refine ⟨(0, b0), fun i ↦ ?_, fun q _ ↦ by simp⟩
        have hbi : b0 ≤ (y i)⁻¹ := Finset.inf'_le (fun j ↦ (y j)⁻¹) (Finset.mem_univ i)
        dsimp only
        rw [inner_zero_left, zero_add]
        calc (1 : ℝ) = y i * (y i)⁻¹ := (mul_inv_cancel₀ (hneg_only i).ne).symm
          _ ≤ y i * b0 := mul_le_mul_of_nonpos_left hbi (hneg_only i).le
      · refine ⟨(0, 0), fun i ↦ absurd i.isLt (Nat.not_lt.mpr (by omega)),
          fun q _ ↦ by simp⟩
    · rcases hsep with ⟨⟨w0, b0⟩, hw0b0⟩
      have hne_zero (i : Fin m) : y i ≠ 0 := by
        intro hzi
        have h := hw0b0 i
        simp [hzi] at h
        linarith
      obtain ⟨ip, hip⟩ : ∃ i : Fin m, 0 < y i := by
        by_contra hno
        push Not at hno
        exact hneg_only fun i ↦ lt_of_le_of_ne (hno i) (hne_zero i)
      obtain ⟨im, him⟩ : ∃ i : Fin m, y i < 0 := by
        by_contra hno
        push Not at hno
        exact hpos_only fun i ↦ lt_of_le_of_ne (hno i) (hne_zero i).symm
      let Rb : ℝ :=
        max (|(y ip)⁻¹| + ‖w0‖ * ‖x ip‖) (|(y im)⁻¹| + ‖w0‖ * ‖x im‖)
      let K : Set (E × ℝ) :=
        SvmFeasible x y ∩ {p : E × ℝ | ‖p.1‖ ≤ ‖w0‖ ∧ |p.2| ≤ Rb}
      have hK_mem : (w0, b0) ∈ K := by
        refine ⟨hw0b0, le_rfl, ?_⟩
        have h1 := hw0b0 ip
        have h2 := hw0b0 im
        have hb_low : (y ip)⁻¹ - ⟪w0, x ip⟫ ≤ b0 := by
          have hdiv := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hip.le)
          rw [← mul_assoc, inv_mul_cancel₀ hip.ne', one_mul, mul_one] at hdiv
          linarith
        have hb_high : b0 ≤ (y im)⁻¹ - ⟪w0, x im⟫ := by
          have hdiv := mul_le_mul_of_nonpos_left h2 (inv_nonpos.mpr him.le)
          rw [← mul_assoc, inv_mul_cancel₀ him.ne, one_mul, mul_one] at hdiv
          linarith
        have hcs_p : |⟪w0, x ip⟫| ≤ ‖w0‖ * ‖x ip‖ :=
          abs_real_inner_le_norm w0 (x ip)
        have hcs_m : |⟪w0, x im⟫| ≤ ‖w0‖ * ‖x im‖ :=
          abs_real_inner_le_norm w0 (x im)
        rw [abs_le]
        dsimp only
        constructor
        · have hmax : |(y ip)⁻¹| + ‖w0‖ * ‖x ip‖ ≤ Rb := le_max_left _ _
          linarith [neg_abs_le (y ip)⁻¹, le_abs_self ⟪w0, x ip⟫, hcs_p]
        · have hmax : |(y im)⁻¹| + ‖w0‖ * ‖x im‖ ≤ Rb := le_max_right _ _
          linarith [le_abs_self (y im)⁻¹, le_abs_self (-⟪w0, x im⟫),
            abs_neg ⟪w0, x im⟫, hcs_m]
      have hK_closed : IsClosed K := by
        refine IsClosed.inter ?_ ?_
        · have heq : SvmFeasible x y =
              ⋂ i : Fin m, {p : E × ℝ | 1 ≤ y i * (⟪p.1, x i⟫ + p.2)} := by
            ext p
            simp [SvmFeasible]
          rw [heq]
          exact isClosed_iInter fun i ↦
            isClosed_le continuous_const
              (continuous_const.mul
                ((Continuous.inner continuous_fst continuous_const).add continuous_snd))
        · exact IsClosed.inter (isClosed_le continuous_fst.norm continuous_const)
            (isClosed_le continuous_snd.abs continuous_const)
      have hK_sub : K ⊆ Metric.closedBall (0 : E) ‖w0‖ ×ˢ Set.Icc (-Rb) Rb := by
        intro p hp
        refine ⟨?_, abs_le.mp hp.2.2⟩
        simpa [Metric.mem_closedBall, dist_zero_right] using hp.2.1
      have hcomp : IsCompact (Metric.closedBall (0 : E) ‖w0‖ ×ˢ Set.Icc (-Rb) Rb) :=
        (isCompact_closedBall (0 : E) ‖w0‖).prod isCompact_Icc
      have hK_compact : IsCompact K := hcomp.of_isClosed_subset hK_closed hK_sub
      obtain ⟨p_star, hp_star_mem, hp_star_min⟩ :=
        hK_compact.exists_isMinOn ⟨(w0, b0), hK_mem⟩
          ((continuous_fst.norm.pow 2).continuousOn)
      refine ⟨p_star, hp_star_mem.1, fun q hq ↦ ?_⟩
      by_cases hq_le : ‖q.1‖ ≤ ‖w0‖
      · have hq_b : |q.2| ≤ Rb := by
          have h1 := hq ip
          have h2 := hq im
          have hb_low : (y ip)⁻¹ - ⟪q.1, x ip⟫ ≤ q.2 := by
            have hdiv := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hip.le)
            rw [← mul_assoc, inv_mul_cancel₀ hip.ne', one_mul, mul_one] at hdiv
            linarith
          have hb_high : q.2 ≤ (y im)⁻¹ - ⟪q.1, x im⟫ := by
            have hdiv := mul_le_mul_of_nonpos_left h2 (inv_nonpos.mpr him.le)
            rw [← mul_assoc, inv_mul_cancel₀ him.ne, one_mul, mul_one] at hdiv
            linarith
          have hcs_p : |⟪q.1, x ip⟫| ≤ ‖q.1‖ * ‖x ip‖ :=
            abs_real_inner_le_norm q.1 (x ip)
          have hcs_m : |⟪q.1, x im⟫| ≤ ‖q.1‖ * ‖x im‖ :=
            abs_real_inner_le_norm q.1 (x im)
          have hqp : ‖q.1‖ * ‖x ip‖ ≤ ‖w0‖ * ‖x ip‖ :=
            mul_le_mul_of_nonneg_right hq_le (norm_nonneg _)
          have hqm : ‖q.1‖ * ‖x im‖ ≤ ‖w0‖ * ‖x im‖ :=
            mul_le_mul_of_nonneg_right hq_le (norm_nonneg _)
          rw [abs_le]
          constructor
          · have hmax : |(y ip)⁻¹| + ‖w0‖ * ‖x ip‖ ≤ Rb := le_max_left _ _
            linarith [neg_abs_le (y ip)⁻¹, le_abs_self ⟪q.1, x ip⟫, hcs_p]
          · have hmax : |(y im)⁻¹| + ‖w0‖ * ‖x im‖ ≤ Rb := le_max_right _ _
            linarith [le_abs_self (y im)⁻¹, le_abs_self (-⟪q.1, x im⟫),
              abs_neg ⟪q.1, x im⟫, hcs_m]
        exact hp_star_min ⟨hq, hq_le, hq_b⟩
      · have hq_gt : ‖w0‖ < ‖q.1‖ := lt_of_not_ge hq_le
        have h1 : ‖p_star.1‖ ^ 2 ≤ ‖w0‖ ^ 2 := hp_star_min hK_mem
        have h2 : ‖w0‖ ^ 2 ≤ ‖q.1‖ ^ 2 := by nlinarith [norm_nonneg w0, norm_nonneg q.1]
        exact h1.trans h2

/-- The quadratic **SVM Dual Objective**
`W(α) = ∑ i, αᵢ - (1/2) ‖∑ i, αᵢ yᵢ xᵢ‖²` (Wasserman, Theorem 22.29). -/
noncomputable def svmDualObj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} (x : Fin m → E) (y : Fin m → ℝ) (α : Fin m → ℝ) : ℝ :=
  (∑ i : Fin m, α i) - (1 / 2 : ℝ) * ‖∑ i : Fin m, (α i * y i) • x i‖ ^ 2

/-- Expansion of `svmDualObj` in terms of the Gram matrix `⟪xᵢ, xⱼ⟫`:
`W(α) = ∑ i, αᵢ - (1/2) ∑ i, ∑ j, αᵢ αⱼ yᵢ yⱼ ⟪xᵢ, xⱼ⟫`. -/
theorem svmDualObj_eq_gram {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} (x : Fin m → E) (y : Fin m → ℝ) (α : Fin m → ℝ) :
    svmDualObj x y α =
      (∑ i : Fin m, α i) -
        (1 / 2 : ℝ) *
          ∑ i : Fin m, ∑ j : Fin m, α i * α j * y i * y j * ⟪x i, x j⟫ := by
  simp only [svmDualObj]
  congr 2
  rw [← real_inner_self_eq_norm_sq, inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sum_inner]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm (x j) (x i)]
  ring

/-- **SVM Weak Duality** (Wasserman, Theorem 22.29):
For any dual-feasible multipliers `α ≥ 0` with `∑ i, αᵢ yᵢ = 0` and any primal-feasible
`(w, b) ∈ SvmFeasible x y`, `W(α) ≤ (1/2) ‖w‖²`. -/
theorem svm_weak_duality {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} {x : Fin m → E} {y : Fin m → ℝ} {α : Fin m → ℝ}
    (hα_nonneg : ∀ i, 0 ≤ α i) (hα_bal : ∑ i : Fin m, α i * y i = 0)
    {w : E} {b : ℝ} (hwb : (w, b) ∈ SvmFeasible x y) :
    svmDualObj x y α ≤ (1 / 2 : ℝ) * ‖w‖ ^ 2 := by
  let u : E := ∑ i : Fin m, (α i * y i) • x i
  have hsum_le : ∑ i : Fin m, α i ≤ ⟪w, u⟫ := by
    calc ∑ i : Fin m, α i
        = ∑ i : Fin m, α i * 1 := by simp
      _ ≤ ∑ i : Fin m, α i * (y i * (⟪w, x i⟫ + b)) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hwb i) (hα_nonneg i)
      _ = ∑ i : Fin m, (α i * y i) * ⟪w, x i⟫ + b * ∑ i : Fin m, α i * y i := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ⟪w, u⟫ := by
          rw [hα_bal, mul_zero, add_zero]
          simp only [u, inner_sum, real_inner_smul_right]
  have hsq : 0 ≤ (1 / 2 : ℝ) * ‖w - u‖ ^ 2 := by positivity
  have hexpand :
      ‖w - u‖ ^ 2 = ‖w‖ ^ 2 - 2 * ⟪w, u⟫ + ‖u‖ ^ 2 := norm_sub_sq_real w u
  have hdiff :
      ⟪w, u⟫ - (1 / 2 : ℝ) * ‖u‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖w‖ ^ 2 := by linarith
  change (∑ i : Fin m, α i) - (1 / 2 : ℝ) * ‖u‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖w‖ ^ 2
  linarith

/-- **SVM KKT Dual Optimality & Zero Duality Gap** (Wasserman, Theorem 22.29):
If `(w*, b*)` is primal-feasible, `α*` is dual-feasible (`α* ≥ 0`, `∑ i, α*ᵢ yᵢ = 0`),
stationarity `w* = ∑ i, (α*ᵢ yᵢ) xᵢ` holds, and complementary slackness
`α*ᵢ (yᵢ (⟪w*, xᵢ⟫ + b*) - 1) = 0` holds for every `i`, then:
1. `svmDualObj x y α* = (1 / 2) ‖w*‖²` (zero duality gap),
2. `(w*, b*)` globally minimizes `(1 / 2) ‖w‖²` over `SvmFeasible x y`, and
3. `α*` globally maximizes `svmDualObj x y α` over all dual-feasible `α`. -/
theorem svm_kkt_dual_optimal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} {x : Fin m → E} {y : Fin m → ℝ}
    {w_star : E} {b_star : ℝ} {α_star : Fin m → ℝ}
    (hprimal : (w_star, b_star) ∈ SvmFeasible x y)
    (hα_nonneg : ∀ i, 0 ≤ α_star i)
    (hα_bal : ∑ i : Fin m, α_star i * y i = 0)
    (hstat : w_star = ∑ i : Fin m, (α_star i * y i) • x i)
    (hcs : ∀ i, α_star i * (y i * (⟪w_star, x i⟫ + b_star) - 1) = 0) :
    svmDualObj x y α_star = (1 / 2 : ℝ) * ‖w_star‖ ^ 2 ∧
      (∀ p ∈ SvmFeasible x y,
        (1 / 2 : ℝ) * ‖w_star‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖p.1‖ ^ 2) ∧
      (∀ α : Fin m → ℝ, (∀ i, 0 ≤ α i) → ∑ i : Fin m, α i * y i = 0 →
        svmDualObj x y α ≤ svmDualObj x y α_star) := by
  have hsum_eq : ∑ i : Fin m, α_star i = ‖w_star‖ ^ 2 := by
    calc ∑ i : Fin m, α_star i
        = ∑ i : Fin m, α_star i * (y i * (⟪w_star, x i⟫ + b_star)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          linarith [hcs i]
      _ = ∑ i : Fin m, (α_star i * y i) * ⟪w_star, x i⟫ +
            b_star * ∑ i : Fin m, α_star i * y i := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ⟪w_star, ∑ i : Fin m, (α_star i * y i) • x i⟫ := by
          rw [hα_bal, mul_zero, add_zero]
          simp only [inner_sum, real_inner_smul_right]
      _ = ⟪w_star, w_star⟫ := by rw [← hstat]
      _ = ‖w_star‖ ^ 2 := real_inner_self_eq_norm_sq w_star
  have hgap : svmDualObj x y α_star = (1 / 2 : ℝ) * ‖w_star‖ ^ 2 := by
    simp only [svmDualObj, ← hstat, hsum_eq]
    ring
  refine ⟨hgap, ?_, ?_⟩
  · intro p hp
    rw [← hgap]
    exact svm_weak_duality hα_nonneg hα_bal hp
  · intro α hα1 hα2
    rw [hgap]
    exact svm_weak_duality hα1 hα2 hprimal

/-- **Existence of SVM KKT Multipliers (Farkas' Lemma)** (Wasserman, Theorems 22.28–22.29):
In a finite-dimensional inner product space, any primal minimizer `(w*, b*)` of `‖w‖²` over
`SvmFeasible x y` admits dual multipliers `α* ≥ 0` satisfying balance `∑ i, α*ᵢ yᵢ = 0`,
stationarity `w* = ∑ i, (α*ᵢ yᵢ) xᵢ`, and complementary slackness. -/
theorem exists_svm_kkt_multipliers {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {m : ℕ} {x : Fin m → E} {y : Fin m → ℝ}
    {w_star : E} {b_star : ℝ}
    (hprimal : (w_star, b_star) ∈ SvmFeasible x y)
    (hmin : ∀ q ∈ SvmFeasible x y, ‖w_star‖ ^ 2 ≤ ‖q.1‖ ^ 2) :
    ∃ α_star : Fin m → ℝ,
      (∀ i, 0 ≤ α_star i) ∧
      (∑ i : Fin m, α_star i * y i = 0) ∧
      (w_star = ∑ i : Fin m, (α_star i * y i) • x i) ∧
      (∀ i, α_star i * (y i * (⟪w_star, x i⟫ + b_star) - 1) = 0) := by
  classical
  let d : ℕ := Module.finrank ℝ E
  let e : OrthonormalBasis (Fin d) ℝ E := stdOrthonormalBasis ℝ E
  let active : Finset (Fin m) := Finset.univ.filter fun i ↦ y i * (⟪w_star, x i⟫ + b_star) = 1
  let inactive : Finset (Fin m) := Finset.univ.filter fun i ↦ i ∉ active
  let fromVec (v : Fin d ⊕ Unit → ℝ) : E × ℝ := (∑ k : Fin d, v (.inl k) • e k, v (.inr ()))
  have hinner_fromVec (u : E) (v : Fin d ⊕ Unit → ℝ) :
      ⟪(fromVec v).1, u⟫ = ∑ k : Fin d, v (.inl k) * ⟪e k, u⟫ := by
    simp only [fromVec, sum_inner, real_inner_smul_left]
  let A : Matrix {i : Fin m // i ∈ active} (Fin d ⊕ Unit) ℝ :=
    fun i col ↦ Sum.elim (fun k ↦ -(y i.val * ⟪e k, x i.val⟫)) (fun _ ↦ -y i.val) col
  let c : Fin d ⊕ Unit → ℝ := Sum.elim (fun k ↦ -⟪e k, w_star⟫) (fun _ ↦ 0)
  have hA_mulVec (v : Fin d ⊕ Unit → ℝ) (i : {i : Fin m // i ∈ active}) :
      (A *ᵥ v) i = -(y i.val * (⟪(fromVec v).1, x i.val⟫ + (fromVec v).2)) := by
    change A i ⬝ᵥ v = _
    simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, A, Sum.elim_inl,
      Sum.elim_inr, hinner_fromVec, fromVec]
    rw [show (default : Unit) = () from rfl, mul_add, Finset.mul_sum, neg_add,
      ← Finset.sum_neg_distrib]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ by ring) (by ring)
  have hc_dot (v : Fin d ⊕ Unit → ℝ) : c ⬝ᵥ v = -⟪w_star, (fromVec v).1⟫ := by
    simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, c, Sum.elim_inl,
      Sum.elim_inr, zero_mul, add_zero]
    rw [real_inner_comm, hinner_fromVec, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have himp : ∀ v : Fin d ⊕ Unit → ℝ, A *ᵥ v ≤ 0 → c ⬝ᵥ v ≤ 0 := by
    intro v hv
    let d_dir : E := (fromVec v).1
    let δ : ℝ := (fromVec v).2
    have hact : ∀ i ∈ active, 0 ≤ y i * (⟪d_dir, x i⟫ + δ) := fun i hi ↦ by
      have hvi : (A *ᵥ v) ⟨i, hi⟩ ≤ 0 := hv ⟨i, hi⟩
      rw [hA_mulVec v ⟨i, hi⟩] at hvi
      exact neg_nonpos.mp hvi
    have hinact_step :
        ∀ s : Finset (Fin m), (∀ j ∈ s, j ∉ active) →
          ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
            ∀ j ∈ s, 1 ≤ y j * (⟪w_star + t • d_dir, x j⟫ + (b_star + t * δ)) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
          intro _
          exact ⟨1, zero_lt_one, fun _ _ _ j hj ↦ absurd hj (Finset.notMem_empty j)⟩
      | @insert a s ha ih =>
          intro hs
          obtain ⟨t₁, ht₁_pos, ht₁⟩ := ih fun j hj ↦ hs j (Finset.mem_insert_of_mem hj)
          have ha_not : a ∉ active := hs a (Finset.mem_insert_self a s)
          have ha_gt : 1 < y a * (⟪w_star, x a⟫ + b_star) := by
            have hle : 1 ≤ y a * (⟪w_star, x a⟫ + b_star) := hprimal a
            have hne : y a * (⟪w_star, x a⟫ + b_star) ≠ 1 := by
              intro heq
              exact ha_not (Finset.mem_filter.mpr ⟨Finset.mem_univ a, heq⟩)
            exact lt_of_le_of_ne hle hne.symm
          let gap : ℝ := y a * (⟪w_star, x a⟫ + b_star) - 1
          have hgap_pos : 0 < gap := sub_pos.mpr ha_gt
          let slope : ℝ := y a * (⟪d_dir, x a⟫ + δ)
          have ha_bound (t : ℝ) (ht_pos : 0 < t)
              (ht_le : slope < 0 → t ≤ gap / (-slope)) :
              1 ≤ y a * (⟪w_star + t • d_dir, x a⟫ + (b_star + t * δ)) := by
            have hexp :
                y a * (⟪w_star + t • d_dir, x a⟫ + (b_star + t * δ)) =
                  y a * (⟪w_star, x a⟫ + b_star) + t * slope := by
              rw [inner_add_left, real_inner_smul_left]
              dsimp only [slope]
              ring
            rw [hexp]
            by_cases hsn : 0 ≤ slope
            · have : 0 ≤ t * slope := mul_nonneg ht_pos.le hsn
              linarith
            · push Not at hsn
              have hneg_pos : 0 < -slope := neg_pos.mpr hsn
              have hts : t * (-slope) ≤ gap := (le_div_iff₀ hneg_pos).mp (ht_le hsn)
              dsimp only [gap] at hts
              linarith
          by_cases hsn : 0 ≤ slope
          · refine ⟨t₁, ht₁_pos, fun t ht_pos ht_le j hj ↦ ?_⟩
            rcases Finset.mem_insert.mp hj with rfl | hjs
            · exact ha_bound t ht_pos fun hs' ↦ absurd hsn (not_le.mpr hs')
            · exact ht₁ t ht_pos ht_le j hjs
          · push Not at hsn
            have hneg_pos : 0 < -slope := neg_pos.mpr hsn
            let t₀ : ℝ := min t₁ (gap / (-slope))
            have ht₀_pos : 0 < t₀ := lt_min ht₁_pos (div_pos hgap_pos hneg_pos)
            refine ⟨t₀, ht₀_pos, fun t ht_pos ht_le j hj ↦ ?_⟩
            rcases Finset.mem_insert.mp hj with rfl | hjs
            · exact ha_bound t ht_pos fun _ ↦ ht_le.trans (min_le_right _ _)
            · exact ht₁ t ht_pos (ht_le.trans (min_le_left _ _)) j hjs
    obtain ⟨t₀, ht₀_pos, ht₀⟩ := hinact_step inactive fun j hj ↦ (Finset.mem_filter.mp hj).2
    have hfeas (t : ℝ) (ht_pos : 0 < t) (ht_le : t ≤ t₀) :
        (w_star + t • d_dir, b_star + t * δ) ∈ SvmFeasible x y := by
      intro i
      by_cases hi : i ∈ active
      · have hi_eq : y i * (⟪w_star, x i⟫ + b_star) = 1 := (Finset.mem_filter.mp hi).2
        have hexp :
            y i * (⟪w_star + t • d_dir, x i⟫ + (b_star + t * δ)) =
              y i * (⟪w_star, x i⟫ + b_star) + t * (y i * (⟪d_dir, x i⟫ + δ)) := by
          rw [inner_add_left, real_inner_smul_left]
          ring
        rw [hexp, hi_eq]
        have hnn : 0 ≤ t * (y i * (⟪d_dir, x i⟫ + δ)) := mul_nonneg ht_pos.le (hact i hi)
        linarith
      · exact ht₀ t ht_pos ht_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
    have hinner_nn : 0 ≤ ⟪w_star, d_dir⟫ := by
      by_contra hneg
      push Not at hneg
      have hnum_pos : 0 < -⟪w_star, d_dir⟫ := neg_pos.mpr hneg
      have hden_pos : 0 < ‖d_dir‖ ^ 2 + 1 := by positivity
      let t : ℝ := min t₀ (-⟪w_star, d_dir⟫ / (‖d_dir‖ ^ 2 + 1))
      have ht_pos : 0 < t := lt_min ht₀_pos (div_pos hnum_pos hden_pos)
      have ht_le_t₀ : t ≤ t₀ := min_le_left _ _
      have ht_le_frac : t ≤ -⟪w_star, d_dir⟫ / (‖d_dir‖ ^ 2 + 1) := min_le_right _ _
      have hmin_t : ‖w_star‖ ^ 2 ≤ ‖w_star + t • d_dir‖ ^ 2 :=
        hmin (w_star + t • d_dir, b_star + t * δ) (hfeas t ht_pos ht_le_t₀)
      have hnorm_exp :
          ‖w_star + t • d_dir‖ ^ 2 =
            ‖w_star‖ ^ 2 + 2 * t * ⟪w_star, d_dir⟫ + t ^ 2 * ‖d_dir‖ ^ 2 := by
        rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht_pos.le,
          mul_pow]
        ring
      have ht_mul : t * (‖d_dir‖ ^ 2 + 1) ≤ -⟪w_star, d_dir⟫ :=
        (le_div_iff₀ hden_pos).mp ht_le_frac
      have hquad_lt : 2 * ⟪w_star, d_dir⟫ + t * ‖d_dir‖ ^ 2 < 0 := by linarith
      have hlt_sq : ‖w_star + t • d_dir‖ ^ 2 < ‖w_star‖ ^ 2 := by
        have hmul_lt : t * (2 * ⟪w_star, d_dir⟫ + t * ‖d_dir‖ ^ 2) < 0 :=
          mul_neg_of_pos_of_neg ht_pos hquad_lt
        rw [hnorm_exp]
        linarith
      linarith
    rw [hc_dot]
    exact neg_nonpos.mpr hinner_nn
  obtain ⟨lam, hlam_nn, hlam_eq⟩ :=
    (Matrix.forall_dotProduct_nonpos_iff_exists_vecMul_eq A c).mp himp
  let α_star : Fin m → ℝ := fun i ↦ if hi : i ∈ active then lam ⟨i, hi⟩ else 0
  have hsum_α (g : Fin m → ℝ) :
      (∑ i : Fin m, α_star i * g i) =
        ∑ i : {i : Fin m // i ∈ active}, lam i * g i.val := by
    rw [← Finset.sum_subset (Finset.subset_univ active) (fun i _ hi ↦ by simp [α_star, hi]),
      ← Finset.sum_coe_sort active (fun i ↦ α_star i * g i)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [α_star, i.property]
  refine ⟨α_star, ?_, ?_, ?_, ?_⟩
  · intro i
    dsimp only [α_star]
    split_ifs with hi
    · exact hlam_nn ⟨i, hi⟩
    · exact le_rfl
  · have hbal_raw : (lam ᵥ* A) (.inr ()) = c (.inr ()) := congrFun hlam_eq (.inr ())
    change (∑ i : {i : Fin m // i ∈ active}, lam i * A i (.inr ())) = c (.inr ()) at hbal_raw
    simp only [A, c, Sum.elim_inr] at hbal_raw
    rw [hsum_α y]
    have hneg : -(∑ i : {i : Fin m // i ∈ active}, lam i * y i.val) = 0 := by
      rw [← hbal_raw, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    linarith
  · refine e.repr.injective ?_
    ext k
    rw [e.repr_apply_apply, e.repr_apply_apply]
    have hk_raw : (lam ᵥ* A) (.inl k) = c (.inl k) := congrFun hlam_eq (.inl k)
    change (∑ i : {i : Fin m // i ∈ active}, lam i * A i (.inl k)) = c (.inl k) at hk_raw
    simp only [A, c, Sum.elim_inl] at hk_raw
    have hinner_rhs :
        ⟪e k, ∑ i : Fin m, (α_star i * y i) • x i⟫ =
          ∑ i : {i : Fin m // i ∈ active}, lam i * (y i.val * ⟪e k, x i.val⟫) := by
      rw [inner_sum]
      have heq : (∑ i : Fin m, ⟪e k, (α_star i * y i) • x i⟫) =
          ∑ i : Fin m, α_star i * (y i * ⟪e k, x i⟫) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [real_inner_smul_right, mul_assoc]
      rw [heq, hsum_α (fun i ↦ y i * ⟪e k, x i⟫)]
    rw [hinner_rhs]
    have hneg_sum :
        -(∑ i : {i : Fin m // i ∈ active}, lam i * (y i.val * ⟪e k, x i.val⟫)) =
          -⟪e k, w_star⟫ := by
      rw [← hk_raw, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    linarith
  · intro i
    dsimp only [α_star]
    by_cases hi : i ∈ active
    · have hi_eq : y i * (⟪w_star, x i⟫ + b_star) = 1 := (Finset.mem_filter.mp hi).2
      simp [hi, hi_eq]
    · simp [hi]

/-- **SVM Strong Duality & Primal-Dual Existence** (Wasserman, Theorems 22.28 & 22.29):
Whenever a finite dataset `(x, y)` in a finite-dimensional inner product space is
margin-separable (`MarginSeparable x y`), there exist a primal max-margin minimizer
`(w*, b*)` and dual multipliers `α* ≥ 0` attaining zero duality gap `W(α*) = (1/2) ‖w*‖²`,
global primal/dual optimality, and the support-vector representation `w* = ∑ i, α*ᵢ yᵢ xᵢ`. -/
theorem svm_strong_duality {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {m : ℕ} {x : Fin m → E} {y : Fin m → ℝ}
    (hsep : MarginSeparable x y) :
    ∃ (w_star : E) (b_star : ℝ) (α_star : Fin m → ℝ),
      (w_star, b_star) ∈ SvmFeasible x y ∧
      (∀ p ∈ SvmFeasible x y, (1 / 2 : ℝ) * ‖w_star‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖p.1‖ ^ 2) ∧
      (∀ i, 0 ≤ α_star i) ∧
      (∑ i : Fin m, α_star i * y i = 0) ∧
      (w_star = ∑ i : Fin m, (α_star i * y i) • x i) ∧
      (∀ i, α_star i * (y i * (⟪w_star, x i⟫ + b_star) - 1) = 0) ∧
      svmDualObj x y α_star = (1 / 2 : ℝ) * ‖w_star‖ ^ 2 ∧
      (∀ α : Fin m → ℝ, (∀ i, 0 ≤ α i) → ∑ i : Fin m, α i * y i = 0 →
        svmDualObj x y α ≤ svmDualObj x y α_star) := by
  obtain ⟨⟨w_star, b_star⟩, hprimal, hmin⟩ := exists_maxMargin_minimizer hsep
  obtain ⟨α_star, hα_nonneg, hα_bal, hstat, hcs⟩ :=
    exists_svm_kkt_multipliers hprimal hmin
  obtain ⟨hgap, hprimal_opt, hdual_opt⟩ :=
    svm_kkt_dual_optimal hprimal hα_nonneg hα_bal hstat hcs
  exact ⟨w_star, b_star, α_star, hprimal, hprimal_opt, hα_nonneg, hα_bal, hstat, hcs,
    hgap, hdual_opt⟩

/-- **SVM Support-Vector Intercept Recovery** (Wasserman, Theorem 22.29):
For any support vector `j` (`α*ⱼ > 0`) with binary label `yⱼ ∈ {1, -1}`, complementary
slackness forces `b* = yⱼ - ⟪w*, xⱼ⟫`. -/
theorem svm_support_vector_bias {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} {x : Fin m → E} {y : Fin m → ℝ}
    {w_star : E} {b_star : ℝ} {α_star : Fin m → ℝ} {j : Fin m}
    (hyj : y j = 1 ∨ y j = -1) (hαj : 0 < α_star j)
    (hcs : α_star j * (y j * (⟪w_star, x j⟫ + b_star) - 1) = 0) :
    b_star = y j - ⟪w_star, x j⟫ := by
  have hmargin : y j * (⟪w_star, x j⟫ + b_star) = 1 := by
    have h0 := (mul_eq_zero.mp hcs).resolve_left hαj.ne'
    linarith
  rcases hyj with hy1 | hy1
  · rw [hy1, one_mul] at hmargin
    linarith
  · rw [hy1] at hmargin
    linarith

/-- Whenever both binary classes (`y i = 1` and `y j = -1`) appear in a primal-feasible
dataset, any KKT solution has at least one strictly positive support-vector multiplier
`α* k > 0` (since `w* ≠ 0`). -/
theorem svm_exists_support_vector {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} {x : Fin m → E} {y : Fin m → ℝ}
    {w_star : E} {b_star : ℝ} {α_star : Fin m → ℝ}
    (hprimal : (w_star, b_star) ∈ SvmFeasible x y) {i j : Fin m}
    (hi : y i = 1) (hj : y j = -1)
    (hα_nonneg : ∀ k, 0 ≤ α_star k)
    (hstat : w_star = ∑ k : Fin m, (α_star k * y k) • x k) :
    ∃ k : Fin m, 0 < α_star k := by
  have hw_ne : w_star ≠ 0 := (svm_geometric_margin_bound hprimal hi hj).1
  by_contra hno
  push Not at hno
  have hzero : ∀ k : Fin m, α_star k = 0 := fun k ↦ le_antisymm (hno k) (hα_nonneg k)
  apply hw_ne
  rw [hstat]
  simp [hzero]

/-- **Dual Classifier Score Expansion** (Wasserman, Theorem 22.29):
Under stationarity `w* = ∑ i, (α*ᵢ yᵢ) xᵢ`, the separating hyperplane score evaluates purely
via inner products `⟪xᵢ, x_new⟫`. -/
theorem svm_dual_classifier_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} {x : Fin m → E} {y : Fin m → ℝ}
    {w_star : E} {b_star : ℝ} {α_star : Fin m → ℝ}
    (hstat : w_star = ∑ i : Fin m, (α_star i * y i) • x i) (x_new : E) :
    ⟪w_star, x_new⟫ + b_star = (∑ i : Fin m, α_star i * y i * ⟪x i, x_new⟫) + b_star := by
  rw [hstat, sum_inner]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_left, mul_assoc]

/-- The **separating hyperplane** `{z | ⟪w, z⟫ + b = 0}` parameterized by weight vector `w`
and bias `b` (Wasserman, Theorem 22.28). -/
def svmHyperplane {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w : E) (b : ℝ) : Set E :=
  {z : E | ⟪w, z⟫ + b = 0}

/-- Every hyperplane with a nonzero normal vector `w ≠ 0` is nonempty. -/
lemma svmHyperplane_nonempty {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {w : E} (hw : w ≠ 0) (b : ℝ) : (svmHyperplane w b).Nonempty := by
  refine ⟨(-b / ‖w‖ ^ 2) • w, ?_⟩
  have hnorm : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
  rw [svmHyperplane, Set.mem_ofPred_eq, real_inner_smul_right, real_inner_self_eq_norm_sq,
    div_mul_cancel₀ _ hnorm, neg_add_cancel]

/-- **Point-to-Hyperplane Euclidean Distance** (Wasserman, Theorem 22.28):
For any nonzero normal vector `w ≠ 0`, the Euclidean distance from `z` to the hyperplane
`H = {u | ⟪w, u⟫ + b = 0}` equals `|⟪w, z⟫ + b| / ‖w‖`. -/
theorem infDist_svmHyperplane {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {w : E} (hw : w ≠ 0) (b : ℝ) (z : E) :
    Metric.infDist z (svmHyperplane w b) = |⟪w, z⟫ + b| / ‖w‖ := by
  have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hnorm_sq_ne : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 hnorm_pos.ne'
  let t : ℝ := (⟪w, z⟫ + b) / ‖w‖ ^ 2
  let u0 : E := z - t • w
  have hu0_mem : u0 ∈ svmHyperplane w b := by
    change ⟪w, z - t • w⟫ + b = 0
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    dsimp only [t]
    rw [div_mul_cancel₀ _ hnorm_sq_ne]
    ring
  refine le_antisymm ?_ ?_
  · calc Metric.infDist z (svmHyperplane w b)
        ≤ dist z u0 := Metric.infDist_le_dist_of_mem hu0_mem
      _ = ‖t • w‖ := by
          rw [dist_eq_norm]
          congr 1
          dsimp only [u0]
          abel
      _ = |t| * ‖w‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ = |⟪w, z⟫ + b| / ‖w‖ := by
          dsimp only [t]
          rw [abs_div, abs_of_pos (pow_pos hnorm_pos 2), sq, div_mul_eq_mul_div,
            mul_div_mul_right _ _ hnorm_pos.ne']
  · refine (Metric.le_infDist (svmHyperplane_nonempty hw b)).mpr fun u hu ↦ ?_
    have hu_eq : ⟪w, u⟫ + b = 0 := hu
    have hinner : ⟪w, z⟫ + b = ⟪w, z - u⟫ := by
      rw [inner_sub_right]
      linarith
    have hcs : |⟪w, z⟫ + b| ≤ dist z u * ‖w‖ := by
      rw [hinner, dist_eq_norm, mul_comm]
      exact abs_real_inner_le_norm w (z - u)
    exact (div_le_iff₀ hnorm_pos).mpr hcs

/-- A hyperplane `(w, b)` **strictly separates** `(x, y)` if `w ≠ 0` and every training point
has strictly positive functional margin `yᵢ (⟪w, xᵢ⟫ + b) > 0` (Wasserman, Theorem 22.28). -/
def StrictlySeparates {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}
    (x : Fin m → E) (y : Fin m → ℝ) (w : E) (b : ℝ) : Prop :=
  w ≠ 0 ∧ ∀ i : Fin m, 0 < y i * (⟪w, x i⟫ + b)

lemma strictlySeparates_of_both_classes {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ} {x : Fin m → E} {y : Fin m → ℝ} {w : E} {b : ℝ}
    {ip im : Fin m} (hip : y ip = 1) (him : y im = -1)
    (hpos : ∀ i : Fin m, 0 < y i * (⟪w, x i⟫ + b)) :
    StrictlySeparates x y w b := by
  refine ⟨?_, hpos⟩
  intro hw0
  have h1 := hpos ip
  have h2 := hpos im
  simp only [hw0, inner_zero_left, zero_add, hip, him] at h1 h2
  linarith

lemma strictlySeparates_of_svmFeasible {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ} {x : Fin m → E} {y : Fin m → ℝ} {w : E} {b : ℝ}
    (hwb : (w, b) ∈ SvmFeasible x y) {ip im : Fin m} (hip : y ip = 1) (him : y im = -1) :
    StrictlySeparates x y w b :=
  ⟨(svm_geometric_margin_bound hwb hip him).1,
    fun i ↦ lt_of_lt_of_le zero_lt_one (hwb i)⟩

/-- The **geometric margin** `minᵢ yᵢ (⟪w, xᵢ⟫ + b) / ‖w‖` of a hyperplane `(w, b)` on `(x, y)`
(Wasserman, Theorem 22.28). Equals `0` on an empty sample (`m = 0`). -/
noncomputable def svmGeometricMargin {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ} (x : Fin m → E) (y : Fin m → ℝ)
    (w : E) (b : ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Fin m)).Nonempty then
    Finset.univ.inf' h (fun i ↦ y i * (⟪w, x i⟫ + b) / ‖w‖)
  else 0

lemma svmGeometricMargin_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} {x : Fin m → E} {y : Fin m → ℝ} {w : E} {b : ℝ} (i : Fin m) :
    svmGeometricMargin x y w b ≤ y i * (⟪w, x i⟫ + b) / ‖w‖ := by
  rw [svmGeometricMargin]
  split_ifs with hne
  · exact Finset.inf'_le (fun j ↦ y j * (⟪w, x j⟫ + b) / ‖w‖) (Finset.mem_univ i)
  · exact False.elim (hne ⟨i, Finset.mem_univ i⟩)

lemma le_svmGeometricMargin {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} {x : Fin m → E} {y : Fin m → ℝ} {w : E} {b : ℝ} (hm : 0 < m) {r : ℝ}
    (hr : ∀ i : Fin m, r ≤ y i * (⟪w, x i⟫ + b) / ‖w‖) :
    r ≤ svmGeometricMargin x y w b := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  rw [svmGeometricMargin]
  split_ifs
  exact (Finset.le_inf'_iff hne _).mpr fun i _ ↦ hr i

lemma svmGeometricMargin_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} {x : Fin m → E} {y : Fin m → ℝ} {w : E} {b : ℝ} (hm : 0 < m)
    (hsep : StrictlySeparates x y w b) :
    0 < svmGeometricMargin x y w b := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  rw [svmGeometricMargin]
  split_ifs
  rw [Finset.lt_inf'_iff]
  exact fun i _ ↦ div_pos (hsep.2 i) (norm_pos_iff.mpr hsep.1)

lemma svmGeometricMargin_smul_pos {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ} (x : Fin m → E) (y : Fin m → ℝ)
    {w : E} {b c : ℝ} (hc : 0 < c) :
    svmGeometricMargin x y (c • w) (c * b) = svmGeometricMargin x y w b := by
  rw [svmGeometricMargin, svmGeometricMargin]
  split_ifs with hne
  · congr 1
    funext i
    rw [real_inner_smul_left, norm_smul, Real.norm_of_nonneg hc.le]
    calc y i * (c * ⟪w, x i⟫ + c * b) / (c * ‖w‖)
        = (c * (y i * (⟪w, x i⟫ + b))) / (c * ‖w‖) := by ring
      _ = y i * (⟪w, x i⟫ + b) / ‖w‖ := mul_div_mul_left _ _ hc.ne'
  · rfl

/-- For binary labels `yᵢ ∈ {1, -1}` and any strictly separating hyperplane `(w, b)`,
`svmGeometricMargin` equals the minimum Euclidean distance from the training points `xᵢ` to
the hyperplane `H = {z | ⟪w, z⟫ + b = 0}` (Wasserman, Theorem 22.28). -/
theorem svmGeometricMargin_eq_iInf_infDist {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ} {x : Fin m → E} {y : Fin m → ℝ}
    (hm : 0 < m) (hy : ∀ i : Fin m, y i = 1 ∨ y i = -1)
    {w : E} {b : ℝ} (hsep : StrictlySeparates x y w b) :
    svmGeometricMargin x y w b =
      ⨅ i : Fin m, Metric.infDist (x i) (svmHyperplane w b) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hterm (i : Fin m) :
      y i * (⟪w, x i⟫ + b) / ‖w‖ = Metric.infDist (x i) (svmHyperplane w b) := by
    rw [infDist_svmHyperplane hsep.1 b (x i)]
    have hy_abs : |y i| = 1 := by rcases hy i with hi | hi <;> simp [hi]
    have hnum : y i * (⟪w, x i⟫ + b) = |⟪w, x i⟫ + b| := by
      calc y i * (⟪w, x i⟫ + b)
          = |y i * (⟪w, x i⟫ + b)| := (abs_of_pos (hsep.2 i)).symm
        _ = |y i| * |⟪w, x i⟫ + b| := abs_mul _ _
        _ = |⟪w, x i⟫ + b| := by rw [hy_abs, one_mul]
    rw [hnum]
  rw [svmGeometricMargin]
  split_ifs with hne
  · refine le_antisymm ?_ ?_
    · refine le_ciInf fun i ↦ ?_
      rw [← hterm i]
      exact Finset.inf'_le (fun j ↦ y j * (⟪w, x j⟫ + b) / ‖w‖) (Finset.mem_univ i)
    · obtain ⟨i0, _, hi0⟩ :=
        Finset.exists_mem_eq_inf' hne (fun j ↦ y j * (⟪w, x j⟫ + b) / ‖w‖)
      rw [hi0, hterm i0]
      exact ciInf_le (Set.Finite.bddBelow (Set.finite_range _)) i0
  · exact False.elim (hne Finset.univ_nonempty)

lemma svm_rescale_of_strictlySeparates {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ} {x : Fin m → E} {y : Fin m → ℝ}
    (hm : 0 < m) {w : E} {b : ℝ} (hsep : StrictlySeparates x y w b) :
    let c : ℝ := (svmGeometricMargin x y w b * ‖w‖)⁻¹
    0 < c ∧ (c • w, c * b) ∈ SvmFeasible x y ∧
      ‖c • w‖ = (svmGeometricMargin x y w b)⁻¹ := by
  let M : ℝ := svmGeometricMargin x y w b
  have hM_pos : 0 < M := svmGeometricMargin_pos hm hsep
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hsep.1
  let c : ℝ := (M * ‖w‖)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (mul_pos hM_pos hw_pos)
  refine ⟨hc_pos, fun i ↦ ?_, ?_⟩
  · have hi := svmGeometricMargin_le (x := x) (y := y) (w := w) (b := b) i
    have hi' : M * ‖w‖ ≤ y i * (⟪w, x i⟫ + b) := by
      calc M * ‖w‖ ≤ (y i * (⟪w, x i⟫ + b) / ‖w‖) * ‖w‖ :=
            mul_le_mul_of_nonneg_right hi hw_pos.le
        _ = y i * (⟪w, x i⟫ + b) := div_mul_cancel₀ _ hw_pos.ne'
    have heq : y i * (⟪c • w, x i⟫ + c * b) = c * (y i * (⟪w, x i⟫ + b)) := by
      rw [real_inner_smul_left]
      ring
    rw [heq]
    calc (1 : ℝ) = c * (M * ‖w‖) := (inv_mul_cancel₀ (mul_pos hM_pos hw_pos).ne').symm
      _ ≤ c * (y i * (⟪w, x i⟫ + b)) := mul_le_mul_of_nonneg_left hi' hc_pos.le
  · rw [norm_smul, Real.norm_of_nonneg hc_pos.le]
    dsimp only [c]
    rw [mul_inv, mul_assoc, inv_mul_cancel₀ hw_pos.ne', mul_one]

lemma svmGeometricMargin_eq_inv_norm_of_isMin {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ} {x : Fin m → E} {y : Fin m → ℝ}
    (hm : 0 < m) {w_star : E} {b_star : ℝ}
    (hprimal : (w_star, b_star) ∈ SvmFeasible x y) (hw : w_star ≠ 0)
    (hmin : ∀ q ∈ SvmFeasible x y, (1 / 2 : ℝ) * ‖w_star‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖q.1‖ ^ 2) :
    svmGeometricMargin x y w_star b_star = 1 / ‖w_star‖ := by
  have hsep : StrictlySeparates x y w_star b_star :=
    ⟨hw, fun i ↦ lt_of_lt_of_le zero_lt_one (hprimal i)⟩
  have hM_pos : 0 < svmGeometricMargin x y w_star b_star := svmGeometricMargin_pos hm hsep
  have hnorm_pos : 0 < ‖w_star‖ := norm_pos_iff.mpr hw
  obtain ⟨_, hfeas, hnorm_c⟩ := svm_rescale_of_strictlySeparates hm hsep
  have hle := hmin _ hfeas
  rw [hnorm_c] at hle
  have hnorm_le : ‖w_star‖ ≤ (svmGeometricMargin x y w_star b_star)⁻¹ := by
    have hsq : ‖w_star‖ ^ 2 ≤ ((svmGeometricMargin x y w_star b_star)⁻¹) ^ 2 := by linarith
    nlinarith [norm_nonneg w_star, inv_nonneg.mpr hM_pos.le]
  refine le_antisymm ?_ ?_
  · rw [one_div]
    calc svmGeometricMargin x y w_star b_star
        = (svmGeometricMargin x y w_star b_star * ‖w_star‖) * ‖w_star‖⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ hnorm_pos.ne', mul_one]
      _ ≤ (svmGeometricMargin x y w_star b_star *
            (svmGeometricMargin x y w_star b_star)⁻¹) * ‖w_star‖⁻¹ := by
          gcongr
      _ = ‖w_star‖⁻¹ := by rw [mul_inv_cancel₀ hM_pos.ne', one_mul]
  · refine le_svmGeometricMargin hm fun i ↦ ?_
    exact div_le_div_of_nonneg_right (hprimal i) hnorm_pos.le

/-- **Max-Margin QP Solution Maximizes Geometric Margin**
(Wasserman, Theorem 22.28, Direction 1):
Whenever both binary classes (`y ip = 1` and `y im = -1`) are present, any minimizer `(w*, b*)` of
`(1/2) ‖w‖²` over `SvmFeasible x y` strictly separates `(x, y)` with `w* ≠ 0`, attains geometric
margin `1 / ‖w*‖`, and maximizes `svmGeometricMargin` over all strictly separating hyperplanes. -/
theorem maxMargin_qp_implies_maxGeometricMargin {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ} {x : Fin m → E} {y : Fin m → ℝ}
    {w_star : E} {b_star : ℝ}
    (hprimal : (w_star, b_star) ∈ SvmFeasible x y)
    (hmin : ∀ q ∈ SvmFeasible x y, (1 / 2 : ℝ) * ‖w_star‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖q.1‖ ^ 2)
    {ip im : Fin m} (hip : y ip = 1) (him : y im = -1) :
    StrictlySeparates x y w_star b_star ∧
      svmGeometricMargin x y w_star b_star = 1 / ‖w_star‖ ∧
      (∀ (w : E) (b : ℝ), StrictlySeparates x y w b →
        svmGeometricMargin x y w b ≤ svmGeometricMargin x y w_star b_star) := by
  have hm : 0 < m := Nat.zero_lt_of_lt ip.isLt
  have hstar_sep : StrictlySeparates x y w_star b_star :=
    strictlySeparates_of_svmFeasible hprimal hip him
  have hstar_margin : svmGeometricMargin x y w_star b_star = 1 / ‖w_star‖ :=
    svmGeometricMargin_eq_inv_norm_of_isMin hm hprimal hstar_sep.1 hmin
  refine ⟨hstar_sep, hstar_margin, fun w b hsep ↦ ?_⟩
  let M : ℝ := svmGeometricMargin x y w b
  have hM_pos : 0 < M := svmGeometricMargin_pos hm hsep
  obtain ⟨_, hfeas, hnorm_c⟩ := svm_rescale_of_strictlySeparates hm hsep
  have hle := hmin _ hfeas
  rw [hnorm_c] at hle
  have hnorm_le : ‖w_star‖ ≤ M⁻¹ := by
    have hsq : ‖w_star‖ ^ 2 ≤ (M⁻¹) ^ 2 := by linarith
    nlinarith [norm_nonneg w_star, inv_nonneg.mpr hM_pos.le]
  rw [hstar_margin]
  refine (le_div_iff₀ (norm_pos_iff.mpr hstar_sep.1)).mpr ?_
  calc M * ‖w_star‖ ≤ M * M⁻¹ := mul_le_mul_of_nonneg_left hnorm_le hM_pos.le
    _ = 1 := mul_inv_cancel₀ hM_pos.ne'

/-- **Geometric-Margin Maximizer Solves Margin-1 QP**
(Wasserman, Theorem 22.28, Direction 2):
Whenever both binary classes (`y ip = 1` and `y im = -1`) are present, rescaling any strictly
separating geometric-margin maximizer `(w, b)` by `(svmGeometricMargin x y w b * ‖w‖)⁻¹` produces
a primal-feasible minimizer `(c • w, c * b)` of `(1/2) ‖w'‖²` over `SvmFeasible x y`. -/
theorem maxGeometricMargin_implies_qp_minimizer {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ} {x : Fin m → E} {y : Fin m → ℝ}
    {ip im : Fin m} (hip : y ip = 1) (him : y im = -1)
    {w : E} {b : ℝ} (hsep : StrictlySeparates x y w b)
    (hmax : ∀ (w' : E) (b' : ℝ), StrictlySeparates x y w' b' →
      svmGeometricMargin x y w' b' ≤ svmGeometricMargin x y w b) :
    let c : ℝ := (svmGeometricMargin x y w b * ‖w‖)⁻¹
    0 < c ∧ (c • w, c * b) ∈ SvmFeasible x y ∧
      ‖c • w‖ = (svmGeometricMargin x y w b)⁻¹ ∧
      (∀ q ∈ SvmFeasible x y, (1 / 2 : ℝ) * ‖c • w‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖q.1‖ ^ 2) := by
  have hm : 0 < m := Nat.zero_lt_of_lt ip.isLt
  obtain ⟨hc_pos, hfeas, hnorm_c⟩ := svm_rescale_of_strictlySeparates hm hsep
  refine ⟨hc_pos, hfeas, hnorm_c, fun q hq ↦ ?_⟩
  have hq_sep : StrictlySeparates x y q.1 q.2 :=
    strictlySeparates_of_svmFeasible hq hip him
  have hq_norm_pos : 0 < ‖q.1‖ := norm_pos_iff.mpr hq_sep.1
  have hq_ge : 1 / ‖q.1‖ ≤ svmGeometricMargin x y q.1 q.2 :=
    le_svmGeometricMargin hm fun i ↦ div_le_div_of_nonneg_right (hq i) hq_norm_pos.le
  have hM_ge : 1 / ‖q.1‖ ≤ svmGeometricMargin x y w b := hq_ge.trans (hmax q.1 q.2 hq_sep)
  have hM_pos : 0 < svmGeometricMargin x y w b := svmGeometricMargin_pos hm hsep
  have hinv_le : (svmGeometricMargin x y w b)⁻¹ ≤ ‖q.1‖ := by
    have h1 : 1 ≤ svmGeometricMargin x y w b * ‖q.1‖ := by
      calc (1 : ℝ) = (1 / ‖q.1‖) * ‖q.1‖ := (one_div_mul_cancel hq_norm_pos.ne').symm
        _ ≤ svmGeometricMargin x y w b * ‖q.1‖ :=
            mul_le_mul_of_nonneg_right hM_ge hq_norm_pos.le
    calc (svmGeometricMargin x y w b)⁻¹
        = (svmGeometricMargin x y w b)⁻¹ * 1 := (mul_one _).symm
      _ ≤ (svmGeometricMargin x y w b)⁻¹ * (svmGeometricMargin x y w b * ‖q.1‖) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hM_pos.le)
      _ = ‖q.1‖ := by rw [← mul_assoc, inv_mul_cancel₀ hM_pos.ne', one_mul]
  rw [hnorm_c]
  have hsq : ((svmGeometricMargin x y w b)⁻¹) ^ 2 ≤ ‖q.1‖ ^ 2 :=
    pow_le_pow_left₀ (inv_nonneg.mpr hM_pos.le) hinv_le 2
  linarith

/-- **Bidirectional Equivalence: Geometric Margin vs. Margin-1 QP** (Wasserman, Theorem 22.28):
When both binary classes appear in `(x, y)`, a strictly separating hyperplane `(w, b)` maximizes
`svmGeometricMargin` if and only if some positive rescaling `(c • w, c * b)` (`c > 0`) minimizes
`(1/2) ‖w'‖²` over `SvmFeasible x y`. -/
theorem svm_maxGeometricMargin_iff_qp_minimizer {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ} {x : Fin m → E} {y : Fin m → ℝ}
    {ip im : Fin m} (hip : y ip = 1) (him : y im = -1)
    {w : E} {b : ℝ} (hsep : StrictlySeparates x y w b) :
    (∀ (w' : E) (b' : ℝ), StrictlySeparates x y w' b' →
        svmGeometricMargin x y w' b' ≤ svmGeometricMargin x y w b) ↔
      ∃ c : ℝ, 0 < c ∧ (c • w, c * b) ∈ SvmFeasible x y ∧
        ∀ q ∈ SvmFeasible x y, (1 / 2 : ℝ) * ‖c • w‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖q.1‖ ^ 2 := by
  constructor
  · intro hmax
    obtain ⟨hc, hfeas, _, hmin⟩ := maxGeometricMargin_implies_qp_minimizer hip him hsep hmax
    exact ⟨_, hc, hfeas, hmin⟩
  · rintro ⟨c, hc, hfeas, hmin⟩ w' b' hsep'
    have hmax_c := (maxMargin_qp_implies_maxGeometricMargin hfeas hmin hip him).2.2
    calc svmGeometricMargin x y w' b'
        ≤ svmGeometricMargin x y (c • w) (c * b) := hmax_c w' b' hsep'
      _ = svmGeometricMargin x y w b := svmGeometricMargin_smul_pos x y hc

/-- **Existence & Uniqueness of the Maximum-Margin Separating Hyperplane**
(Wasserman, Theorem 22.28):
In a finite-dimensional inner product space, for binary labels `yᵢ ∈ {1, -1}` with both classes
present (`y ip = 1`, `y im = -1`), if `(x, y)` is strictly linearly separable, there exists a
canonical hyperplane `(w*, b*) ∈ SvmFeasible x y` (with `w* ≠ 0`) that:
1. solves the margin-1 quadratic program minimizing `(1/2) ‖w‖²` over `SvmFeasible x y`,
2. maximizes `svmGeometricMargin x y w b = ⨅ i, Metric.infDist (x i) (svmHyperplane w b)`
   over all strictly separating hyperplanes, attaining value `1 / ‖w*‖`, and
3. is unique up to positive scalar multiplication (`w = c • w*, b = c * b*`, `c > 0`), hence
   defines a unique maximum-margin separating hyperplane `svmHyperplane w b`. -/
theorem exists_unique_maxGeometricMargin_hyperplane {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {m : ℕ} {x : Fin m → E} {y : Fin m → ℝ}
    (hy : ∀ i : Fin m, y i = 1 ∨ y i = -1)
    {ip im : Fin m} (hip : y ip = 1) (him : y im = -1)
    (hsep : LinearlySeparable x y) :
    ∃ (w_star : E) (b_star : ℝ),
      (w_star, b_star) ∈ SvmFeasible x y ∧
      StrictlySeparates x y w_star b_star ∧
      (∀ q ∈ SvmFeasible x y, (1 / 2 : ℝ) * ‖w_star‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖q.1‖ ^ 2) ∧
      svmGeometricMargin x y w_star b_star = 1 / ‖w_star‖ ∧
      svmGeometricMargin x y w_star b_star =
        ⨅ i : Fin m, Metric.infDist (x i) (svmHyperplane w_star b_star) ∧
      (∀ (w : E) (b : ℝ), StrictlySeparates x y w b →
        svmGeometricMargin x y w b ≤ svmGeometricMargin x y w_star b_star) ∧
      (∀ (w : E) (b : ℝ), StrictlySeparates x y w b →
        (∀ (w' : E) (b' : ℝ), StrictlySeparates x y w' b' →
          svmGeometricMargin x y w' b' ≤ svmGeometricMargin x y w b) →
        ∃ c : ℝ, 0 < c ∧ w = c • w_star ∧ b = c * b_star ∧
          svmHyperplane w b = svmHyperplane w_star b_star) := by
  have hm : 0 < m := Nat.zero_lt_of_lt ip.isLt
  obtain ⟨⟨w_star, b_star⟩, hprimal, hmin_sq⟩ :=
    exists_maxMargin_minimizer ((linearlySeparable_iff_margin_ge_one x y).mp hsep)
  have hmin :
      ∀ q ∈ SvmFeasible x y, (1 / 2 : ℝ) * ‖w_star‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖q.1‖ ^ 2 :=
    fun q hq ↦ mul_le_mul_of_nonneg_left (hmin_sq q hq) (by norm_num)
  obtain ⟨hstar_sep, hstar_margin, hstar_max⟩ :=
    maxMargin_qp_implies_maxGeometricMargin hprimal hmin hip him
  have hstar_dist :
      svmGeometricMargin x y w_star b_star =
        ⨅ i : Fin m, Metric.infDist (x i) (svmHyperplane w_star b_star) :=
    svmGeometricMargin_eq_iInf_infDist hm hy hstar_sep
  refine ⟨w_star, b_star, hprimal, hstar_sep, hmin, hstar_margin, hstar_dist, hstar_max, ?_⟩
  intro w b hw_sep hw_max
  obtain ⟨hc0, hfeas0, _, hmin0⟩ :=
    maxGeometricMargin_implies_qp_minimizer hip him hw_sep hw_max
  let c0 : ℝ := (svmGeometricMargin x y w b * ‖w‖)⁻¹
  have hmin0_sq : ∀ q ∈ SvmFeasible x y, ‖c0 • w‖ ^ 2 ≤ ‖q.1‖ ^ 2 :=
    fun q hq ↦ by linarith [hmin0 q hq]
  have hw_eq : c0 • w = w_star := maxMargin_unique hfeas0 hprimal hmin0_sq hmin_sq
  have hfeas0' : (w_star, c0 * b) ∈ SvmFeasible x y := by
    change (c0 • w, c0 * b) ∈ SvmFeasible x y at hfeas0
    rwa [hw_eq] at hfeas0
  have hb_eq : c0 * b = b_star := maxMargin_bias_unique hy hstar_sep.1 hfeas0' hprimal hmin_sq
  let c : ℝ := c0⁻¹
  have hc_pos : 0 < c := inv_pos.mpr hc0
  have hw_rel : w = c • w_star := by
    rw [← hw_eq, smul_smul]
    dsimp only [c]
    rw [inv_mul_cancel₀ hc0.ne', one_smul]
  have hb_rel : b = c * b_star := by
    rw [← hb_eq]
    dsimp only [c]
    rw [← mul_assoc, inv_mul_cancel₀ hc0.ne', one_mul]
  refine ⟨c, hc_pos, hw_rel, hb_rel, ?_⟩
  ext z
  simp only [svmHyperplane, Set.mem_ofPred_eq, hw_rel, hb_rel, real_inner_smul_left]
  have hfac : c * ⟪w_star, z⟫ + c * b_star = c * (⟪w_star, z⟫ + b_star) := by ring
  rw [hfac, mul_eq_zero]
  exact ⟨fun h ↦ h.resolve_left hc_pos.ne', fun h ↦ Or.inr h⟩

/-- **Exact SVM Duality-Gap Decomposition** (Wasserman, Theorem 22.29):
For any `(w, b)` and any balanced multiplier vector `α` (`∑ i, αᵢ yᵢ = 0`),
`(1/2) ‖w‖² - W(α) = (1/2) ‖w - ∑ i, (αᵢ yᵢ) xᵢ‖² + ∑ i, αᵢ (yᵢ (⟪w, xᵢ⟫ + b) - 1)`. -/
theorem svm_duality_gap_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} (x : Fin m → E) (y : Fin m → ℝ) (w : E) (b : ℝ) {α : Fin m → ℝ}
    (hα_bal : ∑ i : Fin m, α i * y i = 0) :
    (1 / 2 : ℝ) * ‖w‖ ^ 2 - svmDualObj x y α =
      (1 / 2 : ℝ) * ‖w - ∑ i : Fin m, (α i * y i) • x i‖ ^ 2 +
        ∑ i : Fin m, α i * (y i * (⟪w, x i⟫ + b) - 1) := by
  let u : E := ∑ i : Fin m, (α i * y i) • x i
  have hsum :
      ∑ i : Fin m, α i * (y i * (⟪w, x i⟫ + b) - 1) =
        ⟪w, u⟫ - ∑ i : Fin m, α i := by
    calc ∑ i : Fin m, α i * (y i * (⟪w, x i⟫ + b) - 1)
        = (∑ i : Fin m, (α i * y i) * ⟪w, x i⟫ + b * ∑ i : Fin m, α i * y i) -
            ∑ i : Fin m, α i := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
      _ = ⟪w, u⟫ - ∑ i : Fin m, α i := by
          rw [hα_bal, mul_zero, add_zero]
          simp only [u, inner_sum, real_inner_smul_right]
  have hexpand : ‖w - u‖ ^ 2 = ‖w‖ ^ 2 - 2 * ⟪w, u⟫ + ‖u‖ ^ 2 := norm_sub_sq_real w u
  change (1 / 2 : ℝ) * ‖w‖ ^ 2 - ((∑ i : Fin m, α i) - (1 / 2 : ℝ) * ‖u‖ ^ 2) =
    (1 / 2 : ℝ) * ‖w - u‖ ^ 2 + ∑ i : Fin m, α i * (y i * (⟪w, x i⟫ + b) - 1)
  linarith

/-- **Universal Dual-Maximizer Primal Recovery** (Wasserman, Theorem 22.29):
Even when the support vectors are linearly dependent and dual maximizers are non-unique,
*every* dual-feasible maximizer `α_hat` of `svmDualObj` attains zero duality gap with any primal
QP minimizer `(w*, b*)`, recovers the unique weight vector `w* = ∑ i, (α_hatᵢ yᵢ) xᵢ`, satisfies
complementary slackness, vanishes off support vectors, and yields the inner-product classifier. -/
theorem svm_dual_maximizer_recovers_primal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {m : ℕ} {x : Fin m → E} {y : Fin m → ℝ}
    {w_star : E} {b_star : ℝ} {α_hat : Fin m → ℝ}
    (hprimal : (w_star, b_star) ∈ SvmFeasible x y)
    (hmin : ∀ q ∈ SvmFeasible x y, (1 / 2 : ℝ) * ‖w_star‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖q.1‖ ^ 2)
    (hα_nonneg : ∀ i : Fin m, 0 ≤ α_hat i)
    (hα_bal : ∑ i : Fin m, α_hat i * y i = 0)
    (hα_max : ∀ α : Fin m → ℝ, (∀ i, 0 ≤ α i) → ∑ i : Fin m, α i * y i = 0 →
      svmDualObj x y α ≤ svmDualObj x y α_hat) :
    svmDualObj x y α_hat = (1 / 2 : ℝ) * ‖w_star‖ ^ 2 ∧
      w_star = ∑ i : Fin m, (α_hat i * y i) • x i ∧
      (∀ i : Fin m, α_hat i * (y i * (⟪w_star, x i⟫ + b_star) - 1) = 0) ∧
      (∀ i : Fin m, 1 < y i * (⟪w_star, x i⟫ + b_star) → α_hat i = 0) ∧
      (∀ x_new : E,
        ⟪w_star, x_new⟫ + b_star =
          (∑ i : Fin m, α_hat i * y i * ⟪x i, x_new⟫) + b_star) := by
  have hmin_sq : ∀ q ∈ SvmFeasible x y, ‖w_star‖ ^ 2 ≤ ‖q.1‖ ^ 2 :=
    fun q hq ↦ by linarith [hmin q hq]
  obtain ⟨α_star, hαs_nn, hαs_bal, hstat_s, hcs_s⟩ :=
    exists_svm_kkt_multipliers hprimal hmin_sq
  have hgap_s : svmDualObj x y α_star = (1 / 2 : ℝ) * ‖w_star‖ ^ 2 :=
    (svm_kkt_dual_optimal hprimal hαs_nn hαs_bal hstat_s hcs_s).1
  have hgap_hat : svmDualObj x y α_hat = (1 / 2 : ℝ) * ‖w_star‖ ^ 2 :=
    le_antisymm (svm_weak_duality hα_nonneg hα_bal hprimal)
      (by linarith [hα_max α_star hαs_nn hαs_bal])
  have hdecomp := svm_duality_gap_eq x y w_star b_star hα_bal
  rw [hgap_hat, sub_self] at hdecomp
  have hterm_nn : ∀ i : Fin m, 0 ≤ α_hat i * (y i * (⟪w_star, x i⟫ + b_star) - 1) :=
    fun i ↦ mul_nonneg (hα_nonneg i) (sub_nonneg.mpr (hprimal i))
  have hsum_nn : 0 ≤ ∑ i : Fin m, α_hat i * (y i * (⟪w_star, x i⟫ + b_star) - 1) :=
    Finset.sum_nonneg fun i _ ↦ hterm_nn i
  have hnorm_nn : 0 ≤ (1 / 2 : ℝ) * ‖w_star - ∑ i : Fin m, (α_hat i * y i) • x i‖ ^ 2 := by
    positivity
  have hnorm_zero_sq :
      (1 / 2 : ℝ) * ‖w_star - ∑ i : Fin m, (α_hat i * y i) • x i‖ ^ 2 = 0 := by linarith
  have hsum_zero : ∑ i : Fin m, α_hat i * (y i * (⟪w_star, x i⟫ + b_star) - 1) = 0 := by
    linarith
  have hstat_hat : w_star = ∑ i : Fin m, (α_hat i * y i) • x i := by
    have hnorm0 : ‖w_star - ∑ i : Fin m, (α_hat i * y i) • x i‖ = 0 := by
      nlinarith [norm_nonneg (w_star - ∑ i : Fin m, (α_hat i * y i) • x i)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  have hcs_hat : ∀ i : Fin m, α_hat i * (y i * (⟪w_star, x i⟫ + b_star) - 1) = 0 := fun i ↦
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hterm_nn j)).mp
      hsum_zero i (Finset.mem_univ i)
  have hsupp_hat : ∀ i : Fin m, 1 < y i * (⟪w_star, x i⟫ + b_star) → α_hat i = 0 :=
    fun i hi ↦ (mul_eq_zero.mp (hcs_hat i)).resolve_right (sub_ne_zero.mpr hi.ne')
  refine ⟨hgap_hat, hstat_hat, hcs_hat, hsupp_hat, fun x_new ↦ ?_⟩
  exact svm_dual_classifier_eq hstat_hat x_new

/-- **End-to-End Dual-to-Geometric-Margin Optimality** (Wasserman, Theorems 22.28 & 22.29):
Under linear separability and binary labels `yᵢ ∈ {1, -1}` with both classes present, *every*
dual-feasible maximizer `α_hat` of `svmDualObj` produces a positive support vector `α_hat j > 0`,
reconstructs `w_hat = ∑ i, (α_hatᵢ yᵢ) xᵢ` and a unique bias `b* = y j - ⟪w_hat, x j⟫` (for any
`α_hat j > 0`), vanishes off support vectors, solves the primal margin-1 QP with zero duality gap,
and maximizes `svmGeometricMargin` (attaining optimal margin `1 / ‖w_hat‖`). -/
theorem svm_dual_maximizer_recovers_maxGeometricMargin {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {m : ℕ} {x : Fin m → E} {y : Fin m → ℝ}
    (hy : ∀ i : Fin m, y i = 1 ∨ y i = -1)
    {ip im : Fin m} (hip : y ip = 1) (him : y im = -1)
    (hsep : LinearlySeparable x y)
    {α_hat : Fin m → ℝ}
    (hα_nonneg : ∀ i : Fin m, 0 ≤ α_hat i)
    (hα_bal : ∑ i : Fin m, α_hat i * y i = 0)
    (hα_max : ∀ α : Fin m → ℝ, (∀ i, 0 ≤ α i) → ∑ i : Fin m, α i * y i = 0 →
      svmDualObj x y α ≤ svmDualObj x y α_hat) :
    let w_hat : E := ∑ i : Fin m, (α_hat i * y i) • x i
    (∃ j : Fin m, 0 < α_hat j) ∧
      ∃ b_star : ℝ,
        (∀ j : Fin m, 0 < α_hat j → b_star = y j - ⟪w_hat, x j⟫) ∧
        (w_hat, b_star) ∈ SvmFeasible x y ∧
        StrictlySeparates x y w_hat b_star ∧
        (∀ i : Fin m, α_hat i * (y i * (⟪w_hat, x i⟫ + b_star) - 1) = 0) ∧
        (∀ i : Fin m, 1 < y i * (⟪w_hat, x i⟫ + b_star) → α_hat i = 0) ∧
        svmDualObj x y α_hat = (1 / 2 : ℝ) * ‖w_hat‖ ^ 2 ∧
        (∀ q ∈ SvmFeasible x y, (1 / 2 : ℝ) * ‖w_hat‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖q.1‖ ^ 2) ∧
        svmGeometricMargin x y w_hat b_star = 1 / ‖w_hat‖ ∧
        (∀ (w : E) (b : ℝ), StrictlySeparates x y w b →
          svmGeometricMargin x y w b ≤ svmGeometricMargin x y w_hat b_star) ∧
        (∀ x_new : E,
          ⟪w_hat, x_new⟫ + b_star =
            (∑ i : Fin m, α_hat i * y i * ⟪x i, x_new⟫) + b_star) := by
  dsimp only
  obtain ⟨w_star, b_star, hprimal, _, hmin, _, _, _, _⟩ :=
    exists_unique_maxGeometricMargin_hyperplane hy hip him hsep
  obtain ⟨hgap, hstat, hcs, hsupp, hscore⟩ :=
    svm_dual_maximizer_recovers_primal hprimal hmin hα_nonneg hα_bal hα_max
  have hw_eq : (∑ i : Fin m, (α_hat i * y i) • x i) = w_star := hstat.symm
  have hprimal_hat : (∑ i : Fin m, (α_hat i * y i) • x i, b_star) ∈ SvmFeasible x y := by
    simpa [hw_eq] using hprimal
  have hmin_hat :
      ∀ q ∈ SvmFeasible x y,
        (1 / 2 : ℝ) * ‖∑ i : Fin m, (α_hat i * y i) • x i‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖q.1‖ ^ 2 := by
    simpa [hw_eq] using hmin
  obtain ⟨hsep_hat, hmargin_hat, hmax_hat⟩ :=
    maxMargin_qp_implies_maxGeometricMargin hprimal_hat hmin_hat hip him
  have hex_sv : ∃ j : Fin m, 0 < α_hat j :=
    svm_exists_support_vector hprimal hip him hα_nonneg hstat
  refine ⟨hex_sv, b_star, ?_, hprimal_hat, hsep_hat, ?_, ?_, ?_, hmin_hat,
    hmargin_hat, hmax_hat, ?_⟩
  · intro j hj
    rw [hw_eq]
    exact svm_support_vector_bias (hy j) hj (hcs j)
  · simpa [hw_eq] using hcs
  · simpa [hw_eq] using hsupp
  · simpa [hw_eq] using hgap
  · simpa [hw_eq] using hscore

end MaxMarginSVM

end AllOfStatistics.Ch22
