/-
Copyright (c) 2026 All of Statistics Formalization Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: All of Statistics Formalization Contributors
-/
module

public import AllOfStatistics.Ch04_Inequalities
public import AllOfStatistics.Ch06_Models
public import TauCeti.Statistics.Estimation.Information
public import TauCeti.Statistics.Estimation.Unbiased
public import TauCeti.Statistics.ExponentialFamily.Basic
public import TauCeti.Statistics.ExponentialFamily.Moments
public import TauCeti.Statistics.Sufficiency.Basic
public import TauCeti.Statistics.Sufficiency.Factorization
public import TauCeti.Statistics.Asymptotic.LimitsOfExperiments.Anderson
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
import AllOfStatistics.Ch03_Expectation
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Kernel.Disintegration.Map
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Chapter 9: Parametric Inference

Core definitions and theorems for parametric inference from Chapter 9 of Larry Wasserman's
*All of Statistics*:

* `AllOfStatistics.Ch09.RegularDensityModel`: local regularity conditions for a one-parameter
  density family in a neighborhood `𝓝 θ` of `θ`.
* `AllOfStatistics.Ch09.cramer_rao_unbiased`: Cramér–Rao lower bound `(I(θ))⁻¹ ≤ Var(W)`
  for locally unbiased estimators (classical Fisher information bound; §9.7–9.8 / Thm. 9.23).
* `AllOfStatistics.Ch09.IsMLE` and `AllOfStatistics.Ch09.isMLE_comp_of_equiv`: maximum
  likelihood estimators and equivariance/invariance of the MLE under bijective
  reparameterization (Wasserman, Theorem 9.14).
* **Method of moments** (`sampleMoment`, `IsMethodOfMoments`, consistency and asymptotic
  normality; Theorems 9.3 & 9.6).
* **Likelihood & MLE consistency** (`likelihoodProd`, `logLikelihoodSum`, KL separation and
  `mle_weakly_consistent`; Definitions 9.7–9.8 & Theorem 9.13).
* **Score & Fisher information** (`scoreFunction`, `sampleFisherInfo`, zero-mean score,
  additivity `I_n(θ) = n I(θ)`, second-derivative identity; Theorems 9.16–9.17 & 9.31).
* **MLE asymptotics, CIs, efficiency & delta method** (`mle_asymptotically_normal`,
  `mle_studentized_asymptotically_normal`, `mle_asymptotic_ci_coverage`,
  `are_le_one_of_cramer_rao`, `mle_delta_method`, `mle_multiparameter_asymptotically_normal`,
  `mle_multiparameter_delta_method`; Theorems 9.18–9.19, 9.23–9.24, 9.27–9.28).
* **Sufficiency, factorization, Rao–Blackwell & exponential families**
  (`minimalSufficient_likelihoodRatio`, `neyman_fisher_factorization`, `rao_blackwell`,
  mean and covariance identities via log-partition derivatives; Theorems 9.32, 9.35–9.36,
  9.40, 9.42, 9.47).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace AllOfStatistics.Ch09

section CramerRao

/-- Local regularity conditions on a one-parameter family of laws `P : ℝ → Measure X` with
densities `f t` with respect to a reference measure `μ` in a neighborhood `𝓝 θ` of `θ`,
extending `TauCeti.sq_deriv_le_variance_mul_fisherInformation` to restricted-domain models. -/
structure RegularDensityModel {X : Type*} [MeasurableSpace X]
    (P : ℝ → Measure X) (μ : Measure X) (f : ℝ → X → ℝ) (θ : ℝ) : Prop where
  /-- `P t` is a probability measure for `t` in a neighborhood of `θ`. -/
  prob : ∀ᶠ t in 𝓝 θ, IsProbabilityMeasure (P t)
  /-- `P t` has real density `f t` with respect to `μ` in a neighborhood of `θ`. -/
  hasDensity : ∀ᶠ t in 𝓝 θ, TauCeti.HasDensity (P t) μ (f t)
  /-- `t ↦ f t x` is differentiable at `θ` for `μ`-almost every `x`. -/
  ae_differentiableAt : ∀ᵐ x ∂μ, DifferentiableAt ℝ (fun t ↦ f t x) θ
  /-- Differentiation under the integral sign holds for `∫ f t dμ` at `θ`. -/
  hasDerivAt_integral :
    HasDerivAt (fun t ↦ ∫ x, f t x ∂μ) (∫ x, deriv (fun t ↦ f t x) θ ∂μ) θ
  /-- The Fisher information at `θ` is strictly positive. -/
  fisherInformation_pos : 0 < TauCeti.fisherInformation P f θ

/-- **Cramér–Rao Lower Bound (General Differentiable Expectation)** (§9.7–9.8 optimality bound):
Under a `RegularDensityModel`, for any square-integrable statistic `W` whose expectation
`t ↦ ∫ W dP t` has derivative `d` at `θ` and satisfies differentiation under the integral sign,
`d ^ 2 / I(θ) ≤ Var[W; P θ]`. -/
theorem cramer_rao_of_hasDerivAt {X : Type*} [MeasurableSpace X]
    {P : ℝ → Measure X} {μ : Measure X} {f : ℝ → X → ℝ} {θ d : ℝ}
    (hreg : RegularDensityModel P μ f θ) {W : X → ℝ} (hW : MemLp W 2 (P θ))
    (hderiv : HasDerivAt (fun t ↦ ∫ x, W x ∂P t) d θ)
    (hW' : HasDerivAt (fun t ↦ ∫ x, W x * f t x ∂μ)
      (∫ x, W x * deriv (fun t ↦ f t x) θ ∂μ) θ) :
    d ^ 2 / TauCeti.fisherInformation P f θ ≤ Var[W; P θ] := by
  classical
  let s : Set ℝ := {t | IsProbabilityMeasure (P t) ∧ TauCeti.HasDensity (P t) μ (f t)}
  have hs_nhds : ∀ᶠ t in 𝓝 θ, t ∈ s := hreg.prob.and hreg.hasDensity
  have hθ_mem : θ ∈ s := hs_nhds.self_of_nhds
  let P' : ℝ → Measure X := fun t ↦ if t ∈ s then P t else P θ
  let f' : ℝ → X → ℝ := fun t x ↦ if t ∈ s then f t x else f θ x
  have : ∀ t, IsProbabilityMeasure (P' t) := fun t ↦ by
    by_cases ht : t ∈ s
    · simpa [P', ht] using ht.1
    · simpa [P', ht] using hθ_mem.1
  have hdens' : ∀ t, TauCeti.HasDensity (P' t) μ (f' t) := fun t ↦ by
    by_cases ht : t ∈ s
    · simpa [P', f', ht] using ht.2
    · simpa [P', f', ht] using hθ_mem.2
  have hP_theta : P' θ = P θ := by simp [P']
  have hf_ev : ∀ x, (fun t ↦ f' t x) =ᶠ[𝓝 θ] (fun t ↦ f t x) := by
    intro x
    filter_upwards [hs_nhds] with t ht
    simp [f', ht]
  have hP_ev : P' =ᶠ[𝓝 θ] P := by
    filter_upwards [hs_nhds] with t ht
    simp [P', ht]
  have hae_diff' : ∀ᵐ x ∂μ, DifferentiableAt ℝ (fun t ↦ f' t x) θ := by
    filter_upwards [hreg.ae_differentiableAt] with x hx
    exact hx.congr_of_eventuallyEq (hf_ev x)
  have hderiv_f_eq : ∀ x, deriv (fun t ↦ f' t x) θ = deriv (fun t ↦ f t x) θ :=
    fun x ↦ (hf_ev x).deriv_eq
  have h1' : HasDerivAt (fun t ↦ ∫ x, f' t x ∂μ)
      (∫ x, deriv (fun t ↦ f' t x) θ ∂μ) θ := by
    have hcongr_int : (fun t ↦ ∫ x, f' t x ∂μ) =ᶠ[𝓝 θ] (fun t ↦ ∫ x, f t x ∂μ) := by
      filter_upwards [hs_nhds] with t ht
      simp [f', ht]
    simpa only [hderiv_f_eq] using hreg.hasDerivAt_integral.congr_of_eventuallyEq hcongr_int
  have hW'_eq : HasDerivAt (fun t ↦ ∫ x, W x * f' t x ∂μ)
      (∫ x, W x * deriv (fun t ↦ f' t x) θ ∂μ) θ := by
    have hcongr_int :
        (fun t ↦ ∫ x, W x * f' t x ∂μ) =ᶠ[𝓝 θ] (fun t ↦ ∫ x, W x * f t x ∂μ) := by
      filter_upwards [hs_nhds] with t ht
      simp [f', ht]
    simpa only [hderiv_f_eq] using hW'.congr_of_eventuallyEq hcongr_int
  have hscore_eq : ∀ x, TauCeti.likelihoodScore f' θ x = TauCeti.likelihoodScore f θ x := by
    intro x
    simp only [TauCeti.likelihoodScore_def]
    exact ((hf_ev x).fun_comp Real.log).deriv_eq
  have hI_eq : TauCeti.fisherInformation P' f' θ = TauCeti.fisherInformation P f θ := by
    simp only [TauCeti.fisherInformation_def, hP_theta, hscore_eq]
  have hI_pos' : 0 < TauCeti.fisherInformation P' f' θ :=
    hI_eq ▸ hreg.fisherInformation_pos
  have hW'2 : MemLp W 2 (P' θ) := hP_theta ▸ hW
  have hderiv' : HasDerivAt (fun t ↦ ∫ x, W x ∂P' t) d θ := by
    refine hderiv.congr_of_eventuallyEq ?_
    filter_upwards [hP_ev] with t ht
    rw [ht]
  have hsq := TauCeti.sq_deriv_le_variance_mul_fisherInformation
    hdens' hW'2 hae_diff' h1' hW'_eq hI_pos'
  rw [hderiv'.deriv, hI_eq, hP_theta] at hsq
  exact (div_le_iff₀ hreg.fisherInformation_pos).2 hsq

/-- **Cramér–Rao Lower Bound for Locally Unbiased Estimators** (§9.7–9.8 optimality bound):
Under a `RegularDensityModel`, any square-integrable estimator `W` that is locally unbiased
(`𝔼_t[W] = t` for `t` in a neighborhood of `θ`) and satisfies differentiation under the integral
sign has variance at least `(I(θ))⁻¹`. -/
theorem cramer_rao_unbiased {X : Type*} [MeasurableSpace X]
    {P : ℝ → Measure X} {μ : Measure X} {f : ℝ → X → ℝ} {θ : ℝ}
    (hreg : RegularDensityModel P μ f θ) {W : X → ℝ} (hW : MemLp W 2 (P θ))
    (hunbiased : ∀ᶠ t in 𝓝 θ, ∫ x, W x ∂P t = t)
    (hW' : HasDerivAt (fun t ↦ ∫ x, W x * f t x ∂μ)
      (∫ x, W x * deriv (fun t ↦ f t x) θ ∂μ) θ) :
    (TauCeti.fisherInformation P f θ)⁻¹ ≤ Var[W; P θ] := by
  have hderiv : HasDerivAt (fun t ↦ ∫ x, W x ∂P t) 1 θ :=
    (hasDerivAt_id θ).congr_of_eventuallyEq hunbiased
  simpa only [one_pow, one_div] using cramer_rao_of_hasDerivAt hreg hW hderiv hW'

/-- **Cramér–Rao Lower Bound for MSE**:
Under a `RegularDensityModel`, any square-integrable estimator `W` that is locally unbiased in a
neighborhood of `θ` and satisfies differentiation under the integral sign has MSE at least
`(I(θ))⁻¹`. -/
theorem cramer_rao_mse_unbiased {X : Type*} [MeasurableSpace X]
    {P : ℝ → Measure X} {μ : Measure X} {f : ℝ → X → ℝ} {θ : ℝ}
    (hreg : RegularDensityModel P μ f θ) {W : X → ℝ} (hW : MemLp W 2 (P θ))
    (hunbiased : ∀ᶠ t in 𝓝 θ, ∫ x, W x ∂P t = t)
    (hW' : HasDerivAt (fun t ↦ ∫ x, W x * f t x ∂μ)
      (∫ x, W x * deriv (fun t ↦ f t x) θ ∂μ) θ) :
    (TauCeti.fisherInformation P f θ)⁻¹ ≤ Ch06.mse (P θ) W θ := by
  have := hreg.prob.self_of_nhds
  have hcr := cramer_rao_unbiased hreg hW hunbiased hW'
  have hbias : Ch06.bias (P θ) W θ = 0 := by
    rw [Ch06.bias, hunbiased.self_of_nhds, sub_self]
  rwa [Ch06.mse_eq_bias_sq_add_variance hW θ, hbias, sq, mul_zero, zero_add]

end CramerRao

section MLE

/-- `θ_hat` is a **maximum likelihood estimator (MLE)** for the likelihood `f : Θ → X → ℝ`
if `θ_hat x` maximizes `θ ↦ f θ x` for every observation `x`. -/
def IsMLE {Θ X : Type*} (f : Θ → X → ℝ) (θ_hat : X → Θ) : Prop :=
  ∀ x θ, f θ x ≤ f (θ_hat x) x

/-- **Equivariance (Invariance) of the MLE** (Wasserman, Theorem 9.14):
If `θ_hat` is an MLE for `f` and `g : Θ ≃ Ψ` is a bijective reparameterization, then
`fun x ↦ g (θ_hat x)` is an MLE for the reparameterized likelihood
`fun ψ x ↦ f (g.symm ψ) x`. -/
theorem isMLE_comp_of_equiv {Θ Ψ X : Type*} {f : Θ → X → ℝ} {θ_hat : X → Θ}
    (h : IsMLE f θ_hat) (g : Θ ≃ Ψ) :
    IsMLE (fun ψ x ↦ f (g.symm ψ) x) (fun x ↦ g (θ_hat x)) := by
  intro x ψ
  simpa only [Equiv.symm_apply_apply] using h x (g.symm ψ)

end MLE

section MethodOfMoments

open Matrix Set
open scoped RealInnerProductSpace

private lemma tendsto_finset_sum_nhds {ι α κ : Type*} [AddCommMonoid α] [TopologicalSpace α]
    [ContinuousAdd α] {l : Filter κ} (s : Finset ι) {f : ι → κ → α} {a : ι → α}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun k ↦ ∑ i ∈ s, f i k) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- **Sample `j`-th Moment** (Wasserman, Definition 9.3):
`α̂_j = |κ|⁻¹ ∑_{i : κ} x_i^j`. Takes `0` when `κ` is empty. -/
noncomputable def sampleMoment {κ : Type*} [Fintype κ] (j : ℕ) (x : κ → ℝ) : ℝ :=
  ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i, x i ^ j

/-- **Sample Moment Vector** `(α̂₁, …, α̂ₖ)` in `EuclideanSpace ℝ (Fin k)`. -/
noncomputable def sampleMomentVec {κ : Type*} [Fintype κ] (k : ℕ) (x : κ → ℝ) :
    EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (fun j : Fin k ↦ sampleMoment (j.val + 1) x)

/-- **Population `j`-th Moment** under model `P : Θ → Measure ℝ`: `α_j(θ) = 𝔼_θ[X^j]`. -/
noncomputable def popMoment {Θ : Type*} (P : Θ → Measure ℝ) (j : ℕ) (θ : Θ) : ℝ :=
  ∫ x, x ^ j ∂P θ

/-- **Population Moment Vector** `(α₁(θ), …, αₖ(θ))` in `EuclideanSpace ℝ (Fin k)`. -/
noncomputable def popMomentVec {Θ : Type*} (P : Θ → Measure ℝ) (k : ℕ) (θ : Θ) :
    EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (fun j : Fin k ↦ popMoment P (j.val + 1) θ)

/-- **Local Method of Moments Estimator** (Wasserman, Definition 9.3):
`θ_hat` solves the first `k` sample moment equations `α(θ_hat x) = α̂(x)` whenever the sample
moment vector `sampleMomentVec k x` lies in `U`. Restricting to a domain `U` accommodates
models whose parameter space is open or constrained (e.g., positive variance or `(0, 1)`). -/
def IsMethodOfMomentsOn {Θ κ : Type*} [Fintype κ] (P : Θ → Measure ℝ) (k : ℕ)
    (U : Set (EuclideanSpace ℝ (Fin k))) (θ_hat : (κ → ℝ) → Θ) : Prop :=
  ∀ x, sampleMomentVec k x ∈ U → popMomentVec P k (θ_hat x) = sampleMomentVec k x

/-- **Global Method of Moments Estimator** (Wasserman, Definition 9.3):
`θ_hat` solves the first `k` moment equations `α(θ_hat x) = α̂(x)` for every sample `x`. -/
def IsMethodOfMoments {Θ κ : Type*} [Fintype κ] (P : Θ → Measure ℝ) (k : ℕ)
    (θ_hat : (κ → ℝ) → Θ) : Prop :=
  ∀ x, popMomentVec P k (θ_hat x) = sampleMomentVec k x

theorem IsMethodOfMoments.isMethodOfMomentsOn {Θ κ : Type*} [Fintype κ] {P : Θ → Measure ℝ}
    {k : ℕ} {θ_hat : (κ → ℝ) → Θ} (h : IsMethodOfMoments P k θ_hat)
    (U : Set (EuclideanSpace ℝ (Fin k))) :
    IsMethodOfMomentsOn P k U θ_hat :=
  fun x _ ↦ h x

theorem isMethodOfMoments_iff_forall_moment {Θ κ : Type*} [Fintype κ] {P : Θ → Measure ℝ}
    {k : ℕ} {θ_hat : (κ → ℝ) → Θ} :
    IsMethodOfMoments P k θ_hat ↔
      ∀ x (j : Fin k), popMoment P (j.val + 1) (θ_hat x) = sampleMoment (j.val + 1) x := by
  constructor
  · intro h x j
    exact congrArg (fun v : EuclideanSpace ℝ (Fin k) ↦ v j) (h x)
  · intro h x
    ext j
    exact h x j

/-- For i.i.d. observations with finite `j`-th moment, `sampleMoment j` converges in probability
to `𝔼[X₀^j]`. -/
theorem sampleMoment_tendstoInMeasure {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} {j : ℕ}
    (hindep : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hint : Integrable (fun ω ↦ X 0 ω ^ j) μ) :
    TendstoInMeasure μ (fun n ω ↦ sampleMoment j (fun i : Fin n ↦ X i.val ω)) atTop
      (fun _ ↦ μ[fun ω ↦ X 0 ω ^ j]) := by
  have hpow_meas : Measurable (fun y : ℝ ↦ y ^ j) := measurable_id.pow_const j
  have h_wlln := Ch05.weak_law_of_large_numbers (X := fun i ω ↦ X i ω ^ j) hint
    (fun _ _ hij ↦ (hindep.indepFun hij).comp hpow_meas hpow_meas)
    (fun i ↦ (hident i).comp hpow_meas)
  refine h_wlln.congr' (.of_forall fun n ↦ .of_forall fun ω ↦ ?_) EventuallyEq.rfl
  simp only [sampleMoment, Fintype.card_fin, div_eq_mul_inv, mul_comm,
    Fin.sum_univ_eq_sum_range (fun i ↦ X i ω ^ j)]

/-- For i.i.d. draws from `P θ₀` with `k` finite moments, the sample moment vector converges in
probability to `popMomentVec P k θ₀`. -/
theorem sampleMomentVec_tendstoInMeasure {Ω Θ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {P : Θ → Measure ℝ} {θ₀ : Θ} {k : ℕ}
    {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X μ) (hX : ∀ i, HasLaw (X i) (P θ₀) μ)
    (hmom : ∀ j : Fin k, Integrable (fun y : ℝ ↦ y ^ (j.val + 1)) (P θ₀)) :
    TendstoInMeasure μ (fun n ω ↦ sampleMomentVec k (fun i : Fin n ↦ X i.val ω)) atTop
      (fun _ ↦ popMomentVec P k θ₀) := by
  have hident : ∀ i, IdentDistrib (X i) (X 0) μ μ := fun i ↦
    ⟨(hX i).aemeasurable, (hX 0).aemeasurable, by rw [(hX i).map_eq, (hX 0).map_eq]⟩
  have hcoord : ∀ j : Fin k, TendstoInMeasure μ
      (fun n ω ↦ sampleMoment (j.val + 1) (fun i : Fin n ↦ X i.val ω)) atTop
      (fun _ ↦ popMoment P (j.val + 1) θ₀) := by
    intro j
    have hint0 : Integrable (fun ω ↦ X 0 ω ^ (j.val + 1)) μ :=
      (hX 0).integrable_comp (hmom j)
    have hmean : μ[fun ω ↦ X 0 ω ^ (j.val + 1)] = popMoment P (j.val + 1) θ₀ := by
      have hm : AEMeasurable (fun y : ℝ ↦ y ^ (j.val + 1)) ((P θ₀)) :=
        (measurable_id.pow_const (j.val + 1)).aemeasurable
      rw [← (hX 0).map_eq] at hm
      rw [← integral_map (hX 0).aemeasurable hm.aestronglyMeasurable, (hX 0).map_eq]
      rfl
    simpa only [hmean] using sampleMoment_tendstoInMeasure hindep hident hint0
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  let δ : ℝ := ε / ((k : ℝ) + 1)
  have hδ : 0 < δ := by positivity
  have hsum : Tendsto
      (fun n ↦ ∑ j : Fin k,
        μ {ω | δ ≤ dist (sampleMoment (j.val + 1) (fun i : Fin n ↦ X i.val ω))
          (popMoment P (j.val + 1) θ₀)}) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finset_sum_nhds Finset.univ fun j _ ↦
        (tendstoInMeasure_iff_dist.mp (hcoord j)) δ hδ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ bot_le) fun n ↦ ?_
  calc μ {ω | ε ≤ dist (sampleMomentVec k (fun i : Fin n ↦ X i.val ω))
          (popMomentVec P k θ₀)}
      ≤ μ (⋃ j : Fin k, {ω | δ ≤ dist
          (sampleMoment (j.val + 1) (fun i : Fin n ↦ X i.val ω))
          (popMoment P (j.val + 1) θ₀)}) := by
        refine measure_mono fun ω hω ↦ ?_
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hω ⊢
        by_contra! hlt
        have hsq : dist (sampleMomentVec k (fun i : Fin n ↦ X i.val ω))
            (popMomentVec P k θ₀) ^ 2 < ε ^ 2 := by
          rw [dist_eq_norm, PiLp.norm_sq_eq_of_L2]
          have hterm : ∀ j : Fin k,
              ‖(sampleMomentVec k (fun i : Fin n ↦ X i.val ω) -
                popMomentVec P k θ₀) j‖ ^ 2 ≤ δ ^ 2 := by
            intro j
            have hj := (hlt j).le
            rw [Real.dist_eq] at hj
            simpa only [PiLp.sub_apply, Real.norm_eq_abs, sampleMomentVec, popMomentVec,
              WithLp.ofLp_toLp] using pow_le_pow_left₀ (abs_nonneg _) hj 2
          calc ∑ j : Fin k,
                ‖(sampleMomentVec k (fun i : Fin n ↦ X i.val ω) -
                  popMomentVec P k θ₀) j‖ ^ 2
              ≤ ∑ _j : Fin k, δ ^ 2 := Finset.sum_le_sum fun j _ ↦ hterm j
            _ = (k : ℝ) * δ ^ 2 := by
                simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
            _ < ((k : ℝ) + 1) ^ 2 * δ ^ 2 := by
                have hk : (k : ℝ) < ((k : ℝ) + 1) ^ 2 := by nlinarith
                exact mul_lt_mul_of_pos_right hk (sq_pos_of_pos hδ)
            _ = ε ^ 2 := by
                dsimp only [δ]
                field_simp
        have hle := pow_le_pow_left₀ hε.le hω 2
        linarith
    _ ≤ ∑ j : Fin k,
          μ {ω | δ ≤ dist (sampleMoment (j.val + 1) (fun i : Fin n ↦ X i.val ω))
            (popMoment P (j.val + 1) θ₀)} :=
        (measure_iUnion_le _).trans_eq (tsum_fintype _)

/-- **Weak Consistency of Method of Moments Estimators** (Wasserman, Theorem 9.6(a)):
for i.i.d. draws from `P θ₀` with `k` finite moments, if `θ_hat n` solves the moment equations
on a neighborhood `U` of `popMomentVec P k θ₀` with values in `S` and `g` is a left inverse of
`popMomentVec P k` on `S` that is continuous at `popMomentVec P k θ₀`, then `θ_hat` is weakly
consistent for `θ₀`. -/
theorem methodOfMoments_weakly_consistent {Ω Θ : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace Θ] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : Θ → Measure ℝ} {θ₀ : Θ} {k : ℕ} {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X μ) (hX : ∀ i, HasLaw (X i) (P θ₀) μ)
    (hmom : ∀ j : Fin k, Integrable (fun y : ℝ ↦ y ^ (j.val + 1)) (P θ₀))
    {U : Set (EuclideanSpace ℝ (Fin k))} (hU : U ∈ 𝓝 (popMomentVec P k θ₀))
    {S : Set Θ} (hθ₀ : θ₀ ∈ S) {g : EuclideanSpace ℝ (Fin k) → Θ}
    (hg_cont : ContinuousAt g (popMomentVec P k θ₀))
    (hg_inv : ∀ θ ∈ S, g (popMomentVec P k θ) = θ)
    {θ_hat : ∀ n, (Fin n → ℝ) → Θ}
    (hMoM : ∀ᶠ n in atTop, IsMethodOfMomentsOn P k U (θ_hat n))
    (hmem : ∀ᶠ n in atTop, ∀ x : Fin n → ℝ,
      sampleMomentVec k x ∈ U → θ_hat n x ∈ S) :
    Ch06.IsWeaklyConsistent μ (fun n ω ↦ θ_hat n (fun i : Fin n ↦ X i.val ω)) θ₀ := by
  have hm_tendsto := sampleMomentVec_tendstoInMeasure hindep hX hmom
  have hg0 : g (popMomentVec P k θ₀) = θ₀ := hg_inv θ₀ hθ₀
  obtain ⟨r, hr, hball_U⟩ := Metric.mem_nhds_iff.mp hU
  rw [Ch06.IsWeaklyConsistent, tendstoInMeasure_iff_dist]
  intro δ hδ
  obtain ⟨η, hη, hball_g⟩ := Metric.continuousAt_iff.mp hg_cont δ hδ
  let η' : ℝ := min r η
  have hη' : 0 < η' := lt_min hr hη
  have h_ev := hMoM.and hmem
  have hm_ev := (tendstoInMeasure_iff_dist.mp hm_tendsto) η' hη'
  rw [ENNReal.tendsto_nhds_zero]
  intro γ hγ
  filter_upwards [h_ev, hm_ev.eventually (gt_mem_nhds hγ)] with n ⟨hn_mom, hn_mem⟩ hn_m
  refine (measure_mono fun ω hω ↦ ?_).trans hn_m.le
  simp only [Set.mem_ofPred_eq] at hω ⊢
  by_contra! hlt
  have hxU : sampleMomentVec k (fun i : Fin n ↦ X i.val ω) ∈ U :=
    hball_U (hlt.trans_le (min_le_left r η))
  have hθ_eq : θ_hat n (fun i : Fin n ↦ X i.val ω) =
      g (sampleMomentVec k (fun i : Fin n ↦ X i.val ω)) := by
    rw [← hn_mom _ hxU, hg_inv _ (hn_mem _ hxU)]
  have hdist_lt : dist (g (sampleMomentVec k (fun i : Fin n ↦ X i.val ω))) θ₀ < δ := by
    rw [← hg0]
    exact hball_g (hlt.trans_le (min_le_right r η))
  exact hω.not_gt (hθ_eq ▸ hdist_lt)

/-- **Weak Consistency of Global Method of Moments Estimators** (Wasserman, Theorem 9.6(a)):
specialization when `θ_hat n` solves the moment equations globally and `g` is a global inverse of
`popMomentVec P k` continuous at `popMomentVec P k θ₀`. -/
theorem methodOfMoments_weakly_consistent_global {Ω Θ : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace Θ] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : Θ → Measure ℝ} {θ₀ : Θ} {k : ℕ} {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X μ) (hX : ∀ i, HasLaw (X i) (P θ₀) μ)
    (hmom : ∀ j : Fin k, Integrable (fun y : ℝ ↦ y ^ (j.val + 1)) (P θ₀))
    {g : EuclideanSpace ℝ (Fin k) → Θ} (hg_cont : ContinuousAt g (popMomentVec P k θ₀))
    (hg_inv : ∀ θ, g (popMomentVec P k θ) = θ)
    {θ_hat : ∀ n, (Fin n → ℝ) → Θ} (hMoM : ∀ n, IsMethodOfMoments P k (θ_hat n)) :
    Ch06.IsWeaklyConsistent μ (fun n ω ↦ θ_hat n (fun i : Fin n ↦ X i.val ω)) θ₀ :=
  methodOfMoments_weakly_consistent hindep hX hmom Filter.univ_mem (Set.mem_univ θ₀) hg_cont
    (fun θ _ ↦ hg_inv θ) (Eventually.of_forall fun n ↦ (hMoM n).isMethodOfMomentsOn Set.univ)
    (Eventually.of_forall fun _ _ _ ↦ Set.mem_univ _)

private lemma hasFDerivAt_local_inverse_matrix {k : ℕ}
    {m g : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    {θ₀ : EuclideanSpace ℝ (Fin k)} {J : Matrix (Fin k) (Fin k) ℝ}
    (hJ : IsUnit J.det) (hm : HasFDerivAt m J.toEuclideanLin.toContinuousLinearMap θ₀)
    (hg_cont : ContinuousAt g (m θ₀)) (hg0 : g (m θ₀) = θ₀)
    (hmg : ∀ᶠ α in 𝓝 (m θ₀), m (g α) = α) :
    HasFDerivAt g J⁻¹.toEuclideanLin.toContinuousLinearMap (m θ₀) := by
  let e : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k) :=
    { toLinearMap := J.toEuclideanLin
      invFun := J⁻¹.toEuclideanLin
      left_inv := fun x ↦ by
        ext i
        change (J⁻¹ *ᵥ (J *ᵥ x.ofLp)) i = x i
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul J hJ, Matrix.one_mulVec]
      right_inv := fun y ↦ by
        ext i
        change (J *ᵥ (J⁻¹ *ᵥ y.ofLp)) i = y i
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv J hJ, Matrix.one_mulVec]
      continuous_toFun := J.toEuclideanLin.continuous_of_finiteDimensional
      continuous_invFun := J⁻¹.toEuclideanLin.continuous_of_finiteDimensional }
  have he_coe : (e : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)) =
      J.toEuclideanLin.toContinuousLinearMap := rfl
  have hm' : HasFDerivAt m (e : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k))
      (g (m θ₀)) := by
    rw [he_coe, hg0]
    exact hm
  have hinv := hm'.of_local_left_inverse hg_cont hmg
  have hsymm : (e.symm : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)) =
      J⁻¹.toEuclideanLin.toContinuousLinearMap := rfl
  rwa [hsymm] at hinv

/-- **Asymptotic Normality of Method of Moments Estimators** (Wasserman, Theorem 9.6(b)):
for i.i.d. draws from `P θ₀` with `2k` finite moments, if `θ_hat n` solves the moment equations
on a neighborhood `U` of `α₀ = popMomentVec P k θ₀` and `g` is a left inverse of
`popMomentVec P k` on `S` with Jacobian `M` at `α₀`, then `√n (θ_hat n - θ₀) →ᵈ N(0, M Σ_M Mᵀ)`,
where `Σ_M = Cov_{θ₀}(X, …, X^k)`. -/
theorem methodOfMoments_asymptotically_normal {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {μ : Measure Ω} {μ' : Measure Ω'}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    {p k : ℕ} {P : EuclideanSpace ℝ (Fin p) → Measure ℝ}
    {θ₀ : EuclideanSpace ℝ (Fin p)} {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X μ) (hX : ∀ i, HasLaw (X i) (P θ₀) μ)
    (hmom : ∀ j : Fin k, MemLp (fun y : ℝ ↦ y ^ (j.val + 1)) 2 (P θ₀))
    {U : Set (EuclideanSpace ℝ (Fin k))} (hU : U ∈ 𝓝 (popMomentVec P k θ₀))
    {S : Set (EuclideanSpace ℝ (Fin p))} (hθ₀ : θ₀ ∈ S)
    {g : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin p)}
    {M : Matrix (Fin p) (Fin k) ℝ}
    (hg_contOn : ContinuousOn g U)
    (hg_deriv : HasFDerivAt g M.toEuclideanLin.toContinuousLinearMap (popMomentVec P k θ₀))
    (hg_inv : ∀ θ ∈ S, g (popMomentVec P k θ) = θ)
    {θ_hat : ∀ n, (Fin n → ℝ) → EuclideanSpace ℝ (Fin p)}
    (hMoM : ∀ᶠ n in atTop, IsMethodOfMomentsOn P k U (θ_hat n))
    (hmem : ∀ᶠ n in atTop, ∀ x : Fin n → ℝ,
      sampleMomentVec k x ∈ U → θ_hat n x ∈ S)
    (hmeas : ∀ n, AEMeasurable (fun ω ↦ θ_hat n (fun i : Fin n ↦ X i.val ω)) μ)
    {W : Ω' → EuclideanSpace ℝ (Fin p)}
    (hW : HasLaw W (multivariateGaussian 0
      (M * TauCeti.covMatrix ((P θ₀).map
        (fun x : ℝ ↦ WithLp.toLp 2 (fun j : Fin k ↦ x ^ (j.val + 1)))) * Mᵀ)) μ') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) • (θ_hat n (fun i : Fin n ↦ X i.val ω) - θ₀))
      atTop W (fun _ ↦ μ) μ' := by
  classical
  let ψ : ℝ → EuclideanSpace ℝ (Fin k) :=
    fun x ↦ WithLp.toLp 2 (fun j : Fin k ↦ x ^ (j.val + 1))
  have hψ_meas : Measurable ψ :=
    (PiLp.continuous_toLp 2 (fun _ : Fin k ↦ ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun j ↦ measurable_id.pow_const (j.val + 1))
  let Y : ℕ → Ω → EuclideanSpace ℝ (Fin k) := fun i ω ↦ ψ (X i ω)
  have hY_mem : MemLp (Y 0) 2 μ := by
    have hsum_eq : Y 0 = fun ω ↦ ∑ j : Fin k,
        (X 0 ω ^ (j.val + 1)) • EuclideanSpace.single j (1 : ℝ) := by
      ext ω j
      simp [Y, ψ, EuclideanSpace.single, Pi.single_apply]
    rw [hsum_eq]
    have hsum_mem : MemLp (∑ j : Fin k, fun ω ↦
        (X 0 ω ^ (j.val + 1)) • EuclideanSpace.single j (1 : ℝ)) 2 μ := by
      refine memLp_finsetSum' Finset.univ fun j _ ↦ ?_
      have hcoord : MemLp (fun ω ↦ X 0 ω ^ (j.val + 1)) 2 μ := by
        have hm := hmom j
        rw [← (hX 0).map_eq] at hm
        exact (memLp_map_measure_iff hm.aestronglyMeasurable (hX 0).aemeasurable).mp hm
      simpa only [Function.comp_def, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.id_apply] using
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single j (1 : ℝ))).comp_memLp'
          hcoord
    convert hsum_mem using 1
    ext ω
    simp [Finset.sum_apply]
  have hY_indep : iIndepFun Y μ := hindep.comp (fun _ ↦ ψ) (fun _ ↦ hψ_meas)
  have hY_ident : ∀ i, IdentDistrib (Y i) (Y 0) μ μ := fun i ↦
    ⟨hψ_meas.comp_aemeasurable (hX i).aemeasurable,
      hψ_meas.comp_aemeasurable (hX 0).aemeasurable, by
      change Measure.map (ψ ∘ X i) μ = Measure.map (ψ ∘ X 0) μ
      rw [← AEMeasurable.map_map_of_aemeasurable hψ_meas.aemeasurable (hX i).aemeasurable,
        ← AEMeasurable.map_map_of_aemeasurable hψ_meas.aemeasurable (hX 0).aemeasurable,
        (hX i).map_eq, (hX 0).map_eq]⟩
  have hY_map : μ.map (Y 0) = (P θ₀).map ψ := by
    change Measure.map (ψ ∘ X 0) μ = (P θ₀).map ψ
    rw [← (hX 0).map_eq,
      AEMeasurable.map_map_of_aemeasurable hψ_meas.aemeasurable (hX 0).aemeasurable]
  have hY_mean : μ[Y 0] = popMomentVec P k θ₀ := by
    ext j
    have hint0 : Integrable (Y 0) μ := hY_mem.integrable one_le_two
    have hcomm := (EuclideanSpace.proj j).integral_comp_comm hint0
    change ∫ ω, (Y 0 ω) j ∂μ = (∫ ω, Y 0 ω ∂μ) j at hcomm
    rw [← hcomm]
    have heval : ∫ ω, (fun y : ℝ ↦ y ^ (j.val + 1)) (X 0 ω) ∂μ =
        ∫ y, y ^ (j.val + 1) ∂(μ.map (X 0)) :=
      (integral_map (hX 0).aemeasurable (by
        rw [(hX 0).map_eq]
        exact (measurable_id.pow_const (j.val + 1)).aestronglyMeasurable)).symm
    rw [heval, (hX 0).map_eq]
    rfl
  let covM := TauCeti.covMatrix ((P θ₀).map ψ)
  have hcovM_psd : covM.PosSemidef := by
    dsimp only [covM]
    rw [← hY_map]
    exact TauCeti.posSemidef_covMatrix_map hY_mem
  have hclt := Ch05.multivariate_central_limit_theorem hY_mem hY_indep hY_ident
    (Z := (id : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)))
    (μ' := multivariateGaussian 0 covM) ⟨aemeasurable_id, by rw [hY_map, Measure.map_id]⟩
  let α_hat : ℕ → Ω → EuclideanSpace ℝ (Fin k) :=
    fun n ω ↦ sampleMomentVec k (fun i : Fin n ↦ X i.val ω)
  have hclt' : TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) • (α_hat n ω - popMomentVec P k θ₀))
      atTop (id : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k))
      (fun _ ↦ μ) (multivariateGaussian 0 covM) := by
    refine hclt.congr (fun n ↦ .of_forall fun ω ↦ ?_) EventuallyEq.rfl
    rw [hY_mean]
    congr 2
    ext j
    simp only [α_hat, sampleMomentVec, sampleMoment, Fintype.card_fin, Y, ψ, WithLp.ofLp_smul,
      WithLp.ofLp_sum, WithLp.ofLp_toLp, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    rw [Fin.sum_univ_eq_sum_range fun i ↦ X i ω ^ (j.val + 1)]
  have hα_meas : ∀ n, AEMeasurable (α_hat n) μ := by
    intro n
    refine (PiLp.continuous_toLp 2 (fun _ : Fin k ↦ ℝ)).measurable.comp_aemeasurable
      (aemeasurable_pi_iff.mpr fun j ↦ ?_)
    have hm_j : AEMeasurable
        (fun ω ↦ sampleMoment (j.val + 1) (fun i : Fin n ↦ X i.val ω)) μ := by
      simp only [sampleMoment, Fintype.card_fin]
      exact (Finset.aemeasurable_fun_sum (Finset.univ : Finset (Fin n)) fun i _ ↦
        (measurable_id.pow_const (j.val + 1)).comp_aemeasurable
          (hX i.val).aemeasurable).const_smul ((n : ℝ)⁻¹)
    exact hm_j
  obtain ⟨r, hr, hball_U⟩ := Metric.mem_nhds_iff.mp hU
  let B : Set (EuclideanSpace ℝ (Fin k)) := Metric.ball (popMomentVec P k θ₀) r
  let g' : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin p) :=
    fun α ↦ if α ∈ B then g α else θ₀
  have hg'_meas : Measurable g' := by
    refine measurable_of_isOpen fun V hV ↦ ?_
    have hpre : g' ⁻¹' V = (B ∩ g ⁻¹' V) ∪ (if θ₀ ∈ V then Bᶜ else ∅) := by
      ext α
      by_cases hα : α ∈ B <;> by_cases hθ : θ₀ ∈ V <;> simp [g', hα, hθ]
    rw [hpre]
    have hopen : IsOpen (B ∩ g ⁻¹' V) :=
      (hg_contOn.mono hball_U).isOpen_inter_preimage Metric.isOpen_ball hV
    have hrest : MeasurableSet (if θ₀ ∈ V then Bᶜ else ∅) := by
      split_ifs
      · exact Metric.isOpen_ball.measurableSet.compl
      · exact MeasurableSet.empty
    exact hopen.measurableSet.union hrest
  have hg'_eq : g' =ᶠ[𝓝 (popMomentVec P k θ₀)] g := by
    filter_upwards [Metric.ball_mem_nhds (popMomentVec P k θ₀) hr] with α hα
    simp only [g', B, hα, ↓reduceIte]
  have hg'_deriv : HasFDerivAt g' M.toEuclideanLin.toContinuousLinearMap
      (popMomentVec P k θ₀) :=
    hg_deriv.congr_of_eventuallyEq hg'_eq
  have ha : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hdelta := Ch05.delta_method ha hclt' hg'_deriv
    (fun n ↦ hg'_meas.comp_aemeasurable (hα_meas n))
  have hg0 : g (popMomentVec P k θ₀) = θ₀ := hg_inv θ₀ hθ₀
  have hg'0 : g' (popMomentVec P k θ₀) = θ₀ := by
    have hmem0 : popMomentVec P k θ₀ ∈ B := Metric.mem_ball_self hr
    simp [g', hmem0, hg0]
  have h_lin : HasLaw (fun z ↦ M.toEuclideanLin.toContinuousLinearMap z)
      (multivariateGaussian 0 (M * covM * Mᵀ)) (multivariateGaussian 0 covM) := by
    have haff := (⟨aemeasurable_id, Measure.map_id⟩ :
      HasLaw (id : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k))
        (multivariateGaussian 0 covM) (multivariateGaussian 0 covM)).affine_multivariateGaussian
      hcovM_psd M 0
    simpa using haff
  have h_g_dist : TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) • (g' (α_hat n ω) - θ₀))
      atTop W (fun _ ↦ μ) μ' := by
    refine ⟨fun n ↦
        ((hg'_meas.comp_aemeasurable (hα_meas n)).sub_const θ₀).const_smul √(n : ℝ),
      hW.aemeasurable, ?_⟩
    have h_eq : (⟨(multivariateGaussian 0 covM).map
        (fun z ↦ M.toEuclideanLin.toContinuousLinearMap (id z)),
        inferInstance⟩ : ProbabilityMeasure (EuclideanSpace ℝ (Fin p))) =
        ⟨μ'.map W, inferInstance⟩ := by
      refine Subtype.ext ?_
      change (multivariateGaussian 0 covM).map
          (fun z ↦ M.toEuclideanLin.toContinuousLinearMap z) =
        μ'.map W
      rw [h_lin.map_eq, hW.map_eq]
    have ht := hdelta.tendsto
    simp only [hg'0] at ht
    exact h_eq ▸ ht
  have hP0 : IsProbabilityMeasure (P θ₀) := by
    rw [← (hX 0).map_eq]
    exact (Measure.isProbabilityMeasure_map_iff (hX 0).aemeasurable).mpr inferInstance
  have hm_prob := sampleMomentVec_tendstoInMeasure hindep hX
    (fun j ↦ (hmom j).integrable one_le_two)
  have h_diff_prob : TendstoInMeasure μ
      ((fun (n : ℕ) ω ↦ √(n : ℝ) • (θ_hat n (fun i : Fin n ↦ X i.val ω) - θ₀)) -
        (fun (n : ℕ) ω ↦ √(n : ℝ) • (g' (α_hat n ω) - θ₀))) atTop 0 := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendstoInMeasure_iff_dist.mp hm_prob) r hr) (Eventually.of_forall fun _ ↦ bot_le) ?_
    filter_upwards [hMoM, hmem] with n hn_mom hn_mem
    refine measure_mono fun ω hω ↦ ?_
    simp only [mem_ofPred_eq, Pi.sub_apply, Pi.zero_apply, sub_zero] at hω ⊢
    by_contra! hlt
    have hαB : α_hat n ω ∈ B := hlt
    have hxU : sampleMomentVec k (fun i : Fin n ↦ X i.val ω) ∈ U := hball_U hlt
    have hθ_eq : θ_hat n (fun i : Fin n ↦ X i.val ω) = g' (α_hat n ω) := by
      have hg'eq : g' (α_hat n ω) = g (α_hat n ω) := by simp [g', hαB]
      rw [hg'eq]
      dsimp only [α_hat]
      rw [← hn_mom _ hxU, hg_inv _ (hn_mem _ hxU)]
    rw [hθ_eq, sub_self, norm_zero] at hω
    exact hε.not_ge hω
  exact tendstoInDistribution_of_tendstoInMeasure_sub _ _ h_g_dist h_diff_prob
    (fun n ↦ ((hmeas n).sub_const θ₀).const_smul √(n : ℝ))

/-- **Asymptotic Normality of Method of Moments via Jacobian Inverse** (Wasserman, Theorem 9.6(b)):
derives the derivative of the local inverse `g` from `HasFDerivAt (popMomentVec P k) J θ₀` with
invertible Jacobian matrix `J`. -/
theorem methodOfMoments_asymptotically_normal_of_jacobian {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {μ : Measure Ω} {μ' : Measure Ω'}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    {k : ℕ} {P : EuclideanSpace ℝ (Fin k) → Measure ℝ}
    {θ₀ : EuclideanSpace ℝ (Fin k)} {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X μ) (hX : ∀ i, HasLaw (X i) (P θ₀) μ)
    (hmom : ∀ j : Fin k, MemLp (fun y : ℝ ↦ y ^ (j.val + 1)) 2 (P θ₀))
    {U : Set (EuclideanSpace ℝ (Fin k))} (hU : U ∈ 𝓝 (popMomentVec P k θ₀))
    {S : Set (EuclideanSpace ℝ (Fin k))} (hθ₀ : θ₀ ∈ S)
    {g : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    {J : Matrix (Fin k) (Fin k) ℝ} (hJ : IsUnit J.det)
    (hm_deriv : HasFDerivAt (popMomentVec P k) J.toEuclideanLin.toContinuousLinearMap θ₀)
    (hg_contOn : ContinuousOn g U)
    (hg_inv : ∀ θ ∈ S, g (popMomentVec P k θ) = θ)
    (hmg : ∀ᶠ α in 𝓝 (popMomentVec P k θ₀), popMomentVec P k (g α) = α)
    {θ_hat : ∀ n, (Fin n → ℝ) → EuclideanSpace ℝ (Fin k)}
    (hMoM : ∀ᶠ n in atTop, IsMethodOfMomentsOn P k U (θ_hat n))
    (hmem : ∀ᶠ n in atTop, ∀ x : Fin n → ℝ,
      sampleMomentVec k x ∈ U → θ_hat n x ∈ S)
    (hmeas : ∀ n, AEMeasurable (fun ω ↦ θ_hat n (fun i : Fin n ↦ X i.val ω)) μ)
    {W : Ω' → EuclideanSpace ℝ (Fin k)}
    (hW : HasLaw W (multivariateGaussian 0
      (J⁻¹ * TauCeti.covMatrix ((P θ₀).map
        (fun x : ℝ ↦ WithLp.toLp 2 (fun j : Fin k ↦ x ^ (j.val + 1)))) * (J⁻¹)ᵀ)) μ') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) • (θ_hat n (fun i : Fin n ↦ X i.val ω) - θ₀))
      atTop W (fun _ ↦ μ) μ' := by
  have hg_deriv := hasFDerivAt_local_inverse_matrix hJ hm_deriv
    (hg_contOn.continuousAt hU) (hg_inv θ₀ hθ₀) hmg
  exact methodOfMoments_asymptotically_normal hindep hX hmom hU hθ₀ hg_contOn hg_deriv hg_inv
    hMoM hmem hmeas hW

end MethodOfMoments

section LikelihoodAndConsistency

open scoped ENNReal

/-- **Product Likelihood Function** for a finite sample `x : κ → X` (Wasserman, Definition 9.7):
`L_n(θ; x) = ∏_{i : κ} f(x_i; θ)`. -/
noncomputable def likelihoodProd {Θ X κ : Type*} [Fintype κ]
    (f : Θ → X → ℝ) (θ : Θ) (x : κ → X) : ℝ :=
  ∏ i, f θ (x i)

/-- **Log-Likelihood Sum** for a finite sample `x : κ → X` (Wasserman, Definition 9.8):
`ℓ_n(θ; x) = ∑_{i : κ} log f(x_i; θ)`. -/
noncomputable def logLikelihoodSum {Θ X κ : Type*} [Fintype κ]
    (f : Θ → X → ℝ) (θ : Θ) (x : κ → X) : ℝ :=
  ∑ i, Real.log (f θ (x i))

theorem log_likelihoodProd_eq_logLikelihoodSum {Θ X κ : Type*} [Fintype κ]
    {f : Θ → X → ℝ} {θ : Θ} {x : κ → X} (hpos : ∀ i, f θ (x i) ≠ 0) :
    Real.log (likelihoodProd f θ x) = logLikelihoodSum f θ x := by
  simpa only [likelihoodProd, logLikelihoodSum] using Real.log_prod fun i _ ↦ hpos i

theorem likelihoodProd_eq_exp_logLikelihoodSum {Θ X κ : Type*} [Fintype κ]
    {f : Θ → X → ℝ} {θ : Θ} {x : κ → X} (hpos : ∀ i, 0 < f θ (x i)) :
    likelihoodProd f θ x = Real.exp (logLikelihoodSum f θ x) := by
  rw [← log_likelihoodProd_eq_logLikelihoodSum (fun i ↦ (hpos i).ne')]
  exact (Real.exp_log (Finset.prod_pos fun i _ ↦ hpos i)).symm

/-- Maximizing a strictly positive product likelihood implies maximizing the log-likelihood sum. -/
theorem isMLE_logLikelihoodSum_of_likelihoodProd {Θ X κ : Type*} [Fintype κ]
    {f : Θ → X → ℝ} {θ_hat : (κ → X) → Θ} (hpos : ∀ θ a, 0 < f θ a)
    (hmle : IsMLE (likelihoodProd f) θ_hat) :
    IsMLE (logLikelihoodSum f) θ_hat := by
  intro x θ
  rw [← log_likelihoodProd_eq_logLikelihoodSum (fun i ↦ (hpos θ (x i)).ne'),
    ← log_likelihoodProd_eq_logLikelihoodSum (fun i ↦ (hpos (θ_hat x) (x i)).ne')]
  exact Real.log_le_log (Finset.prod_pos fun i _ ↦ hpos θ (x i)) (hmle x θ)

/-- Under strict positivity of `f`, maximizing the product likelihood is equivalent to maximizing
the log-likelihood sum. -/
theorem isMLE_likelihoodProd_iff_logLikelihoodSum {Θ X κ : Type*} [Fintype κ]
    {f : Θ → X → ℝ} {θ_hat : (κ → X) → Θ} (hpos : ∀ θ a, 0 < f θ a) :
    IsMLE (likelihoodProd f) θ_hat ↔ IsMLE (logLikelihoodSum f) θ_hat := by
  refine ⟨isMLE_logLikelihoodSum_of_likelihoodProd hpos, fun h x θ ↦ ?_⟩
  rw [likelihoodProd_eq_exp_logLikelihoodSum (fun i ↦ hpos θ (x i)),
    likelihoodProd_eq_exp_logLikelihoodSum (fun i ↦ hpos (θ_hat x) (x i))]
  exact Real.exp_le_exp.mpr (h x θ)

/-- **Product Density Bridge**: if `P θ` has density `f θ` with respect to `μ`, then the i.i.d.
product measure `Measure.pi (fun _ : κ ↦ P θ)` has density `likelihoodProd f θ` with respect to
`Measure.pi (fun _ : κ ↦ μ)`. -/
theorem hasDensity_pi_likelihoodProd {Θ X κ : Type*} [Fintype κ] [MeasurableSpace X]
    {P : Θ → Measure X} {μ : Measure X} [SigmaFinite μ] {f : Θ → X → ℝ}
    (hf : ∀ θ, TauCeti.HasDensity (P θ) μ (f θ)) (θ : Θ) :
    TauCeti.HasDensity (Measure.pi fun _ : κ ↦ P θ) (Measure.pi fun _ : κ ↦ μ)
      (likelihoodProd f θ) :=
  TauCeti.HasDensity.pi fun _ ↦ hf θ

/-- **Relative Density of Dominated Positive-Density Laws**:
if `P₀` and `P₁` have densities `f₀` and `f₁` with respect to a `σ`-finite measure `ν` and
`0 < f₁` `ν`-almost everywhere, then `P₀ ≪ P₁` and `P₀` has density `f₀ / f₁` with respect
to `P₁`. -/
theorem hasDensity_of_hasDensity_div {X : Type*} [MeasurableSpace X]
    {P₀ P₁ ν : Measure X} [SigmaFinite ν] {f₀ f₁ : X → ℝ}
    (h₀ : TauCeti.HasDensity P₀ ν f₀) (h₁ : TauCeti.HasDensity P₁ ν f₁)
    (hpos : ∀ᵐ x ∂ν, 0 < f₁ x) :
    P₀ ≪ P₁ ∧ TauCeti.HasDensity P₀ P₁ (fun x ↦ f₀ x / f₁ x) := by
  have hac : P₀ ≪ P₁ := by
    intro s hs0
    rw [h₁.measure_apply_eq_zero_iff] at hs0
    have hnull_s : ν s = 0 := by
      have hsub : s =ᵐ[ν] ({x | 0 < f₁ x} ∩ s : Set X) := by
        filter_upwards [hpos] with x hx
        simp [hx]
      exact (measure_congr hsub).trans hs0
    exact h₀.absolutelyContinuous hnull_s
  refine ⟨hac, h₀.measurable.div h₁.measurable, ?_, ?_⟩
  · filter_upwards [h₁.absolutelyContinuous.ae_le h₀.ae_nonneg, h₁.ae_pos] with x h0 h1
    exact div_nonneg h0 h1.le
  · rw [h₀.eq_withDensity, h₁.eq_withDensity]
    have hmul := withDensity_mul₀ (μ := ν)
      (f := fun x ↦ ENNReal.ofReal (f₁ x))
      (g := fun x ↦ ENNReal.ofReal (f₀ x / f₁ x))
      h₁.measurable.ennreal_ofReal.aemeasurable
      (h₀.measurable.div h₁.measurable).ennreal_ofReal.aemeasurable
    rw [← hmul]
    refine withDensity_congr_ae ?_
    filter_upwards [h₀.ae_nonneg, hpos] with x h0 hx
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul hx.le, mul_div_cancel₀ _ hx.ne']

/-- **Log-Likelihood Ratio Identification**:
under `HasDensity P₀ ν f₀` and `HasDensity P₁ ν f₁` with `0 < f₁` `ν`-a.e., Mathlib's
`llr P₀ P₁` agrees `P₀`-almost everywhere with `log (f₀ / f₁)`. -/
theorem llr_ae_eq_log_div {X : Type*} [MeasurableSpace X] {P₀ P₁ ν : Measure X}
    [IsProbabilityMeasure P₀] [SigmaFinite ν] {f₀ f₁ : X → ℝ}
    (h₀ : TauCeti.HasDensity P₀ ν f₀) (h₁ : TauCeti.HasDensity P₁ ν f₁)
    (hpos : ∀ᵐ x ∂ν, 0 < f₁ x) :
    llr P₀ P₁ =ᵐ[P₀] fun x ↦ Real.log (f₀ x / f₁ x) := by
  obtain ⟨hac, hdens⟩ := hasDensity_of_hasDensity_div h₀ h₁ hpos
  have hrn : (fun x ↦ (P₀.rnDeriv P₁ x).toReal) =ᵐ[P₀] fun x ↦ f₀ x / f₁ x :=
    hac.ae_eq hdens.ae_eq_toReal_rnDeriv.symm
  filter_upwards [hrn] with x hx
  simp only [llr, hx]

/-- **KL Divergence Integral Formula** (Wasserman, eq. (9.6)):
for probability laws with densities `f₀, f₁` w.r.t. `ν` (`0 < f₁` `ν`-a.e.) and integrable
log-likelihood ratio, `klDiv P₀ P₁ = ENNReal.ofReal (∫ x, log (f₀ x / f₁ x) ∂P₀)`. -/
theorem klDiv_eq_ofReal_integral_log_div {X : Type*} [MeasurableSpace X] {P₀ P₁ ν : Measure X}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] [SigmaFinite ν] {f₀ f₁ : X → ℝ}
    (h₀ : TauCeti.HasDensity P₀ ν f₀) (h₁ : TauCeti.HasDensity P₁ ν f₁)
    (hpos : ∀ᵐ x ∂ν, 0 < f₁ x)
    (hint : Integrable (fun x ↦ Real.log (f₀ x / f₁ x)) P₀) :
    InformationTheory.klDiv P₀ P₁ =
      ENNReal.ofReal (∫ x, Real.log (f₀ x / f₁ x) ∂P₀) := by
  obtain ⟨hac, _⟩ := hasDensity_of_hasDensity_div h₀ h₁ hpos
  have hllr := llr_ae_eq_log_div h₀ h₁ hpos
  have hint_llr : Integrable (llr P₀ P₁) P₀ := hint.congr hllr.symm
  rw [InformationTheory.klDiv_of_ac_of_integrable hac hint_llr, probReal_univ, probReal_univ,
    add_sub_cancel_right, integral_congr_ae hllr]

/-- **Gibbs' Inequality in Density Ratio Form**:
`0 ≤ ∫ x, log (f₀ x / f₁ x) ∂P₀` for probability densities with integrable log-ratio. -/
theorem integral_log_div_nonneg {X : Type*} [MeasurableSpace X] {P₀ P₁ ν : Measure X}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] [SigmaFinite ν] {f₀ f₁ : X → ℝ}
    (h₀ : TauCeti.HasDensity P₀ ν f₀) (h₁ : TauCeti.HasDensity P₁ ν f₁)
    (hpos : ∀ᵐ x ∂ν, 0 < f₁ x)
    (hint : Integrable (fun x ↦ Real.log (f₀ x / f₁ x)) P₀) :
    0 ≤ ∫ x, Real.log (f₀ x / f₁ x) ∂P₀ := by
  obtain ⟨hac, _⟩ := hasDensity_of_hasDensity_div h₀ h₁ hpos
  have hllr := llr_ae_eq_log_div h₀ h₁ hpos
  have hint_llr : Integrable (llr P₀ P₁) P₀ := hint.congr hllr.symm
  rw [← integral_congr_ae hllr]
  exact Ch04.integral_llr_nonneg hac hint_llr

/-- **Strict Positivity of KL Divergence Between Distinct Laws** (Wasserman, §9.5):
if `P₀ ≠ P₁`, then `0 < ∫ x, log (f₀ x / f₁ x) ∂P₀`. -/
theorem integral_log_div_pos_of_ne {X : Type*} [MeasurableSpace X] {P₀ P₁ ν : Measure X}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] [SigmaFinite ν] {f₀ f₁ : X → ℝ}
    (h₀ : TauCeti.HasDensity P₀ ν f₀) (h₁ : TauCeti.HasDensity P₁ ν f₁)
    (hpos : ∀ᵐ x ∂ν, 0 < f₁ x)
    (hint : Integrable (fun x ↦ Real.log (f₀ x / f₁ x)) P₀) (hne : P₀ ≠ P₁) :
    0 < ∫ x, Real.log (f₀ x / f₁ x) ∂P₀ := by
  have hkl_ne : InformationTheory.klDiv P₀ P₁ ≠ 0 :=
    mt Ch04.klDiv_eq_zero_iff.mp hne
  have hkl_pos : 0 < InformationTheory.klDiv P₀ P₁ :=
    lt_of_le_of_ne Ch04.klDiv_nonneg hkl_ne.symm
  rw [klDiv_eq_ofReal_integral_log_div h₀ h₁ hpos hint, ENNReal.ofReal_pos] at hkl_pos
  exact hkl_pos

/-- **Weak Consistency of the MLE (Log-Likelihood Form)** (Wasserman, Theorem 9.13):
if `θ_hat n` maximizes `logLikelihoodSum f`, `n⁻¹ (l_n(θ) - l_n(θ₀))` converges uniformly in
probability to `-K θ`, and `K` separates `θ₀` (`inf_{d(θ, θ₀) ≥ δ} K θ > 0`), then `θ_hat`
is weakly consistent for `θ₀`. -/
theorem mle_weakly_consistent_of_logLikelihoodSum {Ω Θ α : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace Θ] {μ : Measure Ω} {f : Θ → α → ℝ} {θ₀ : Θ}
    {X : ℕ → Ω → α} {K : Θ → ℝ} {θ_hat : ∀ n, (Fin n → α) → Θ}
    (hmle : ∀ᶠ n in atTop, IsMLE (logLikelihoodSum f) (θ_hat n))
    (hunif : ∀ ε > 0, Tendsto (fun (n : ℕ) ↦ μ {ω | ∃ θ : Θ,
      ε ≤ |(n : ℝ)⁻¹ * (logLikelihoodSum f θ (fun i : Fin n ↦ X i.val ω) -
        logLikelihoodSum f θ₀ (fun i : Fin n ↦ X i.val ω)) - (-K θ)|}) atTop (𝓝 0))
    (hsep : ∀ δ > 0, ∃ η > 0, ∀ θ : Θ, δ ≤ dist θ θ₀ → η ≤ K θ) :
    Ch06.IsWeaklyConsistent μ (fun n ω ↦ θ_hat n (fun i : Fin n ↦ X i.val ω)) θ₀ := by
  rw [Ch06.IsWeaklyConsistent, tendstoInMeasure_iff_dist]
  intro δ hδ
  obtain ⟨η, hη, hK_sep⟩ := hsep δ hδ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hunif η hη)
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [hmle, eventually_ge_atTop 1] with n hn_mle hn1
  refine measure_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  let x : Fin n → α := fun i ↦ X i.val ω
  refine ⟨θ_hat n x, ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hdiff_nn : 0 ≤ (n : ℝ)⁻¹ * (logLikelihoodSum f (θ_hat n x) x -
      logLikelihoodSum f θ₀ x) :=
    mul_nonneg (inv_nonneg.mpr hn_pos.le) (sub_nonneg.mpr (hn_mle x θ₀))
  have hK_le : η ≤ K (θ_hat n x) := hK_sep (θ_hat n x) hω
  have hge : η ≤ (n : ℝ)⁻¹ * (logLikelihoodSum f (θ_hat n x) x -
      logLikelihoodSum f θ₀ x) - (-K (θ_hat n x)) := by
    linarith
  exact hge.trans (le_abs_self _)

/-- **Weak Consistency of the MLE** (Wasserman, Theorem 9.13):
for a strictly positive density `f`, if `θ_hat n` maximizes `likelihoodProd f`,
`n⁻¹ (l_n(θ) - l_n(θ₀))` converges uniformly in probability to `-K θ`, and `K` is bounded
away from `0` outside every `δ`-ball around `θ₀`, then `θ_hat` is weakly consistent for `θ₀`. -/
theorem mle_weakly_consistent {Ω Θ α : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace Θ] {μ : Measure Ω} {f : Θ → α → ℝ} {θ₀ : Θ}
    {X : ℕ → Ω → α} {K : Θ → ℝ} {θ_hat : ∀ n, (Fin n → α) → Θ}
    (hpos : ∀ θ a, 0 < f θ a)
    (hmle : ∀ᶠ n in atTop, IsMLE (likelihoodProd f) (θ_hat n))
    (hunif : ∀ ε > 0, Tendsto (fun (n : ℕ) ↦ μ {ω | ∃ θ : Θ,
      ε ≤ |(n : ℝ)⁻¹ * (logLikelihoodSum f θ (fun i : Fin n ↦ X i.val ω) -
        logLikelihoodSum f θ₀ (fun i : Fin n ↦ X i.val ω)) - (-K θ)|}) atTop (𝓝 0))
    (hsep : ∀ δ > 0, ∃ η > 0, ∀ θ : Θ, δ ≤ dist θ θ₀ → η ≤ K θ) :
    Ch06.IsWeaklyConsistent μ (fun n ω ↦ θ_hat n (fun i : Fin n ↦ X i.val ω)) θ₀ :=
  mle_weakly_consistent_of_logLikelihoodSum
    (hmle.mono fun _ hn ↦ isMLE_logLikelihoodSum_of_likelihoodProd hpos hn) hunif hsep

/-- **Weak Consistency of the MLE via KL Divergence** (Wasserman, Theorem 9.13):
explicit KL-divergence separation form linking `klDiv (P θ₀) (P θ)` (`Ch04`) to uniform
convergence in probability of the normalized log-likelihood ratio. -/
theorem mle_weakly_consistent_klDiv {Ω Θ α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [PseudoMetricSpace Θ] {μ : Measure Ω} {P : Θ → Measure α}
    [∀ θ, IsProbabilityMeasure (P θ)] {ν : Measure α} [SigmaFinite ν] {f : Θ → α → ℝ}
    (hdens : ∀ θ, TauCeti.HasDensity (P θ) ν (f θ)) (hpos : ∀ θ a, 0 < f θ a)
    (θ₀ : Θ) (hint : ∀ θ, Integrable (fun a ↦ Real.log (f θ₀ a / f θ a)) (P θ₀))
    {X : ℕ → Ω → α} {θ_hat : ∀ n, (Fin n → α) → Θ}
    (hmle : ∀ᶠ n in atTop, IsMLE (likelihoodProd f) (θ_hat n))
    (hunif : ∀ ε > 0, Tendsto (fun (n : ℕ) ↦ μ {ω | ∃ θ : Θ,
      ε ≤ |(n : ℝ)⁻¹ * (logLikelihoodSum f θ (fun i : Fin n ↦ X i.val ω) -
        logLikelihoodSum f θ₀ (fun i : Fin n ↦ X i.val ω)) -
        (-(InformationTheory.klDiv (P θ₀) (P θ)).toReal)|}) atTop (𝓝 0))
    (hsep : ∀ δ > 0, ∃ η > 0, ∀ θ : Θ, δ ≤ dist θ θ₀ →
      ENNReal.ofReal η ≤ InformationTheory.klDiv (P θ₀) (P θ)) :
    Ch06.IsWeaklyConsistent μ (fun n ω ↦ θ_hat n (fun i : Fin n ↦ X i.val ω)) θ₀ := by
  refine mle_weakly_consistent hpos hmle hunif ?_
  intro δ hδ
  obtain ⟨η, hη, hkl⟩ := hsep δ hδ
  refine ⟨η, hη, fun θ hθ ↦ ?_⟩
  have hkl_eq := klDiv_eq_ofReal_integral_log_div (hdens θ₀) (hdens θ)
    (ae_of_all _ (hpos θ)) (hint θ)
  have hne_top : InformationTheory.klDiv (P θ₀) (P θ) ≠ ⊤ := by
    rw [hkl_eq]
    exact ENNReal.ofReal_ne_top
  exact ENNReal.ofReal_le_iff_le_toReal hne_top |>.mp (hkl θ hθ)

end LikelihoodAndConsistency

section ScoreAndFisherInfo

/-- **Score Function** `s(x; θ) = ∂/∂θ log f(x; θ)` (Wasserman, Definition 9.16). -/
noncomputable def scoreFunction {X : Type*} (f : ℝ → X → ℝ) (θ : ℝ) (x : X) : ℝ :=
  TauCeti.likelihoodScore f θ x

/-- **Sample Score** `∑_{i : κ} s(x_i; θ)` for a finite sample `x : κ → X`. -/
noncomputable def sampleScore {X κ : Type*} [Fintype κ]
    (f : ℝ → X → ℝ) (θ : ℝ) (x : κ → X) : ℝ :=
  ∑ i, scoreFunction f θ (x i)

/-- **Sample Fisher Information** `I_n(θ)` for `κ`-indexed i.i.d. draws from `P` with joint
likelihood `likelihoodProd f` (Wasserman, Definition 9.16 / Theorem 9.17). -/
noncomputable def sampleFisherInfo {X : Type*} [MeasurableSpace X]
    (κ : Type*) [Fintype κ] (P : ℝ → Measure X) (f : ℝ → X → ℝ) (θ : ℝ) : ℝ :=
  TauCeti.fisherInformation (fun t ↦ Measure.pi fun _ : κ ↦ P t) (likelihoodProd f) θ

private lemma regularDensityModel_local_extension {X : Type*} [MeasurableSpace X]
    {P : ℝ → Measure X} {μ : Measure X} {f : ℝ → X → ℝ} {θ : ℝ}
    (hreg : RegularDensityModel P μ f θ) :
    ∃ (P' : ℝ → Measure X) (f' : ℝ → X → ℝ),
      (∀ t, IsProbabilityMeasure (P' t)) ∧
      (∀ t, TauCeti.HasDensity (P' t) μ (f' t)) ∧
      P' θ = P θ ∧
      f' θ = f θ ∧
      (∀ x, (fun t ↦ f' t x) =ᶠ[𝓝 θ] (fun t ↦ f t x)) ∧
      P' =ᶠ[𝓝 θ] P ∧
      (∀ᵐ x ∂μ, DifferentiableAt ℝ (fun t ↦ f' t x) θ) ∧
      HasDerivAt (fun t ↦ ∫ x, f' t x ∂μ) (∫ x, deriv (fun t ↦ f' t x) θ ∂μ) θ ∧
      (∀ x, TauCeti.likelihoodScore f' θ x = TauCeti.likelihoodScore f θ x) ∧
      TauCeti.fisherInformation P' f' θ = TauCeti.fisherInformation P f θ := by
  classical
  let s : Set ℝ := {t | IsProbabilityMeasure (P t) ∧ TauCeti.HasDensity (P t) μ (f t)}
  have hs_nhds : ∀ᶠ t in 𝓝 θ, t ∈ s := hreg.prob.and hreg.hasDensity
  have hθ_mem : θ ∈ s := hs_nhds.self_of_nhds
  let P' : ℝ → Measure X := fun t ↦ if t ∈ s then P t else P θ
  let f' : ℝ → X → ℝ := fun t x ↦ if t ∈ s then f t x else f θ x
  have hP'_prob : ∀ t, IsProbabilityMeasure (P' t) := fun t ↦ by
    by_cases ht : t ∈ s
    · simpa [P', ht] using ht.left
    · simpa [P', ht] using hθ_mem.left
  have hdens' : ∀ t, TauCeti.HasDensity (P' t) μ (f' t) := fun t ↦ by
    by_cases ht : t ∈ s
    · simpa [P', f', ht] using ht.right
    · simpa [P', f', ht] using hθ_mem.right
  have hP_theta : P' θ = P θ := by simp [P']
  have hf_theta : f' θ = f θ := by simp [f']
  have hf_ev : ∀ x, (fun t ↦ f' t x) =ᶠ[𝓝 θ] (fun t ↦ f t x) := by
    intro x
    filter_upwards [hs_nhds] with t ht
    simp [f', ht]
  have hP_ev : P' =ᶠ[𝓝 θ] P := by
    filter_upwards [hs_nhds] with t ht
    simp [P', ht]
  have hae_diff' : ∀ᵐ x ∂μ, DifferentiableAt ℝ (fun t ↦ f' t x) θ := by
    filter_upwards [hreg.ae_differentiableAt] with x hx
    exact hx.congr_of_eventuallyEq (hf_ev x)
  have hderiv_f_eq : ∀ x, deriv (fun t ↦ f' t x) θ = deriv (fun t ↦ f t x) θ :=
    fun x ↦ (hf_ev x).deriv_eq
  have h1' : HasDerivAt (fun t ↦ ∫ x, f' t x ∂μ)
      (∫ x, deriv (fun t ↦ f' t x) θ ∂μ) θ := by
    have hcongr_int :
        (fun t ↦ ∫ x, f' t x ∂μ) =ᶠ[𝓝 θ] (fun t ↦ ∫ x, f t x ∂μ) := by
      filter_upwards [hs_nhds] with t ht
      simp [f', ht]
    simpa only [hderiv_f_eq] using hreg.hasDerivAt_integral.congr_of_eventuallyEq hcongr_int
  have hscore_eq : ∀ x, TauCeti.likelihoodScore f' θ x = TauCeti.likelihoodScore f θ x := by
    intro x
    simp only [TauCeti.likelihoodScore_def]
    exact ((hf_ev x).fun_comp Real.log).deriv_eq
  have hI_eq : TauCeti.fisherInformation P' f' θ = TauCeti.fisherInformation P f θ := by
    simp only [TauCeti.fisherInformation_def, hP_theta, hscore_eq]
  exact ⟨P', f', hP'_prob, hdens', hP_theta, hf_theta, hf_ev, hP_ev, hae_diff', h1',
    hscore_eq, hI_eq⟩

/-- **Mean-Zero Score Property** (Wasserman, Theorem 9.17):
under a `RegularDensityModel`, `𝔼_θ[s(X; θ)] = 0`. -/
theorem expectation_score_eq_zero {X : Type*} [MeasurableSpace X]
    {P : ℝ → Measure X} {μ : Measure X} {f : ℝ → X → ℝ} {θ : ℝ}
    (hreg : RegularDensityModel P μ f θ) :
    ∫ x, scoreFunction f θ x ∂P θ = 0 := by
  obtain ⟨P', f', hprob', hdens', hP_theta, _, _, _, hae_diff', h1', hscore_eq, _⟩ :=
    regularDensityModel_local_extension hreg
  have h0 := TauCeti.integral_likelihoodScore_eq_zero hdens' hae_diff' h1'
  simpa only [scoreFunction, ← hP_theta, ← hscore_eq] using h0

/-- Under a `RegularDensityModel`, the score function lies in `L²(P θ)`. -/
theorem memLp_scoreFunction {X : Type*} [MeasurableSpace X]
    {P : ℝ → Measure X} {μ : Measure X} {f : ℝ → X → ℝ} {θ : ℝ}
    (hreg : RegularDensityModel P μ f θ) :
    MemLp (scoreFunction f θ) 2 (P θ) := by
  obtain ⟨P', f', _, hdens', hP_theta, _, _, _, hae_diff', _, hscore_eq, hI_eq⟩ :=
    regularDensityModel_local_extension hreg
  have hI_ne : TauCeti.fisherInformation P' f' θ ≠ 0 :=
    (hI_eq.symm ▸ hreg.fisherInformation_pos).ne'
  have hm := TauCeti.memLp_likelihoodScore hdens' hae_diff' hI_ne
  have hfun : TauCeti.likelihoodScore f' θ = scoreFunction f θ := funext hscore_eq
  rwa [hP_theta, hfun] at hm

/-- **Score Variance Equals Fisher Information** (Wasserman, Theorem 9.17):
under a `RegularDensityModel`, `Var_θ(s(X; θ)) = I(θ)`. -/
theorem variance_scoreFunction_eq_fisherInformation {X : Type*} [MeasurableSpace X]
    {P : ℝ → Measure X} {μ : Measure X} {f : ℝ → X → ℝ} {θ : ℝ}
    (hreg : RegularDensityModel P μ f θ) :
    Var[scoreFunction f θ; P θ] = TauCeti.fisherInformation P f θ := by
  have hprob : IsProbabilityMeasure (P θ) := hreg.prob.self_of_nhds
  have hmem := memLp_scoreFunction hreg
  rw [variance_eq_sub hmem, expectation_score_eq_zero hreg, zero_pow two_ne_zero, sub_zero,
    TauCeti.fisherInformation_def]
  rfl

/-- `Measure.pi (fun _ : κ ↦ P θ)`-almost everywhere, the score of the product likelihood equals
the sum of individual coordinate scores. -/
theorem sampleScore_ae_eq_likelihoodScore_prod {X κ : Type*} [Fintype κ] [MeasurableSpace X]
    {P : ℝ → Measure X} {μ : Measure X} {f : ℝ → X → ℝ} {θ : ℝ}
    (hreg : RegularDensityModel P μ f θ) :
    ∀ᵐ x ∂Measure.pi (fun _ : κ ↦ P θ),
      TauCeti.likelihoodScore (likelihoodProd f) θ x = sampleScore f θ x := by
  have hprob : IsProbabilityMeasure (P θ) := hreg.prob.self_of_nhds
  have hdens : TauCeti.HasDensity (P θ) μ (f θ) := hreg.hasDensity.self_of_nhds
  have hae_single : ∀ᵐ y ∂P θ, 0 < f θ y ∧ DifferentiableAt ℝ (fun t ↦ f t y) θ :=
    hdens.ae_pos.and (hdens.absolutelyContinuous.ae_le hreg.ae_differentiableAt)
  have hae_coord : ∀ᵐ x ∂Measure.pi (fun _ : κ ↦ P θ),
      ∀ i : κ, 0 < f θ (x i) ∧ DifferentiableAt ℝ (fun t ↦ f t (x i)) θ :=
    ae_all_iff.mpr fun i ↦
      (measurePreserving_eval (fun _ : κ ↦ P θ) i).quasiMeasurePreserving.ae hae_single
  filter_upwards [hae_coord] with x hx
  have h_pos_nhds : ∀ᶠ t in 𝓝 θ, ∀ i : κ, 0 < f t (x i) := by
    have h_each : ∀ i : κ, ∀ᶠ t in 𝓝 θ, 0 < f t (x i) := fun i ↦
      (hx i).right.continuousAt.eventually (Ioi_mem_nhds (hx i).left)
    exact Filter.eventually_all.mpr h_each
  have hlog_eq : (fun t ↦ Real.log (likelihoodProd f t x)) =ᶠ[𝓝 θ]
      (fun t ↦ ∑ i : κ, Real.log (f t (x i))) := by
    filter_upwards [h_pos_nhds] with t ht
    exact log_likelihoodProd_eq_logLikelihoodSum (fun i ↦ (ht i).ne')
  have hsum_deriv : HasDerivAt (fun t ↦ ∑ i : κ, Real.log (f t (x i)))
      (sampleScore f θ x) θ := by
    have hterm : ∀ i : κ, HasDerivAt (fun t ↦ Real.log (f t (x i)))
        (scoreFunction f θ (x i)) θ := fun i ↦ by
      rw [scoreFunction, TauCeti.likelihoodScore_def]
      exact ((hx i).right.log (hx i).left.ne').hasDerivAt
    simpa only [sampleScore] using HasDerivAt.fun_sum fun i _ ↦ hterm i
  rw [TauCeti.likelihoodScore_def]
  exact hlog_eq.deriv_eq.trans hsum_deriv.deriv

/-- **Additivity of Fisher Information Under I.I.D. Sampling** (Wasserman, Theorem 9.17):
for `κ`-indexed i.i.d. draws from a `RegularDensityModel`, `I_n(θ) = |κ| * I(θ)`. -/
theorem fisherInfo_iIndep_add {X : Type*} [MeasurableSpace X]
    (κ : Type*) [Fintype κ] {P : ℝ → Measure X} {μ : Measure X} {f : ℝ → X → ℝ} {θ : ℝ}
    (hreg : RegularDensityModel P μ f θ) :
    sampleFisherInfo κ P f θ = (Fintype.card κ : ℝ) * TauCeti.fisherInformation P f θ := by
  have hprob : IsProbabilityMeasure (P θ) := hreg.prob.self_of_nhds
  have hmem := memLp_scoreFunction hreg
  have hzero := expectation_score_eq_zero hreg
  have hvar := variance_scoreFunction_eq_fisherInformation hreg
  have hae := sampleScore_ae_eq_likelihoodScore_prod (κ := κ) hreg
  have hsum_mem : MemLp (fun x : κ → X ↦ ∑ i : κ, scoreFunction f θ (x i)) 2
      (Measure.pi fun _ : κ ↦ P θ) := by
    have hsum_eq : (fun x : κ → X ↦ ∑ i : κ, scoreFunction f θ (x i)) =
        ∑ i : κ, fun x : κ → X ↦ scoreFunction f θ (x i) := by
      ext x; simp [Finset.sum_apply]
    rw [hsum_eq]
    exact memLp_finsetSum' Finset.univ fun i _ ↦
      hmem.comp_measurePreserving (measurePreserving_eval (fun _ : κ ↦ P θ) i)
  have hsum_zero : ∫ x : κ → X, ∑ i : κ, scoreFunction f θ (x i)
      ∂Measure.pi (fun _ : κ ↦ P θ) = 0 := by
    change ∫ x : κ → X, ∑ i : κ, (scoreFunction f θ ∘ Function.eval i) x
      ∂Measure.pi (fun _ : κ ↦ P θ) = 0
    rw [integral_finsetSum Finset.univ fun i _ ↦
      (hmem.comp_measurePreserving (measurePreserving_eval (fun _ : κ ↦ P θ) i)).integrable
        one_le_two]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    dsimp only [Function.comp_apply]
    rw [integral_comp_eval hmem.aestronglyMeasurable, hzero]
  have hvar_sum : Var[fun x : κ → X ↦ ∑ i : κ, scoreFunction f θ (x i);
      Measure.pi fun _ : κ ↦ P θ] =
      (Fintype.card κ : ℝ) * TauCeti.fisherInformation P f θ := by
    have hpi := variance_sum_pi (μ := fun _ : κ ↦ P θ) (X := fun _ ↦ scoreFunction f θ)
      (fun _ ↦ hmem)
    simpa only [Finset.sum_fn, hvar, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hpi
  rw [sampleFisherInfo, TauCeti.fisherInformation_def]
  have hcongr_sq : (fun x : κ → X ↦ TauCeti.likelihoodScore (likelihoodProd f) θ x ^ 2) =ᵐ[
      Measure.pi fun _ : κ ↦ P θ]
      fun x ↦ (∑ i : κ, scoreFunction f θ (x i)) ^ 2 := by
    filter_upwards [hae] with x hx
    rw [hx, sampleScore]
  rw [integral_congr_ae hcongr_sq, ← hvar_sum, variance_eq_sub hsum_mem, hsum_zero,
    zero_pow two_ne_zero, sub_zero]
  rfl

/-- **Additivity of Fisher Information for Sample Size `n`** (Wasserman, Theorem 9.17):
`I_n(θ) = n * I(θ)` for `Fin n`. -/
theorem fisherInfo_iIndep_add_fin {X : Type*} [MeasurableSpace X] (n : ℕ)
    {P : ℝ → Measure X} {μ : Measure X} {f : ℝ → X → ℝ} {θ : ℝ}
    (hreg : RegularDensityModel P μ f θ) :
    sampleFisherInfo (Fin n) P f θ = (n : ℝ) * TauCeti.fisherInformation P f θ := by
  simpa only [Fintype.card_fin] using fisherInfo_iIndep_add (Fin n) hreg

/-- Variance of the partial score sum `∑_{i < n} s(X_i; θ)` for i.i.d. observations `X_i ~ P θ`
equals `n * I(θ)`. -/
theorem variance_sum_scoreFunction {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {P : ℝ → Measure α} {ν : Measure α}
    {f : ℝ → α → ℝ} {θ : ℝ} (hreg : RegularDensityModel P ν f θ)
    {X : ℕ → Ω → α} (hindep : iIndepFun X μ) (hX : ∀ i, HasLaw (X i) (P θ) μ)
    (n : ℕ) :
    Var[fun ω ↦ ∑ i ∈ Finset.range n, scoreFunction f θ (X i ω); μ] =
      (n : ℝ) * TauCeti.fisherInformation P f θ := by
  have hmem := memLp_scoreFunction hreg
  have hvar := variance_scoreFunction_eq_fisherInformation hreg
  have hs_mem : ∀ i : ℕ, MemLp (fun ω ↦ scoreFunction f θ (X i ω)) 2 μ := fun i ↦ by
    have hm := hmem
    rw [← (hX i).map_eq] at hm
    exact (memLp_map_measure_iff hm.aestronglyMeasurable (hX i).aemeasurable).mp hm
  have hs_indep : iIndepFun (fun i ω ↦ scoreFunction f θ (X i ω)) μ := by
    have hsm : ∀ i, AEMeasurable (scoreFunction f θ) (μ.map (X i)) := fun i ↦ by
      rw [(hX i).map_eq]
      exact hmem.aestronglyMeasurable.aemeasurable
    exact hindep.comp₀ (fun _ ↦ scoreFunction f θ) (fun i ↦ (hX i).aemeasurable) hsm
  have hsum_var := IndepFun.variance_sum (s := Finset.range n)
    (fun i _ ↦ hs_mem i) (fun _ _ _ _ hij ↦ hs_indep.indepFun hij)
  have hterm : ∀ i : ℕ, Var[fun ω ↦ scoreFunction f θ (X i ω); μ] =
      TauCeti.fisherInformation P f θ := fun i ↦ by
    change Var[(scoreFunction f θ) ∘ (X i); μ] = TauCeti.fisherInformation P f θ
    have hmeas_s : AEMeasurable (scoreFunction f θ) (P θ) :=
      hmem.aestronglyMeasurable.aemeasurable
    rw [← variance_map (by rw [(hX i).map_eq]; exact hmeas_s) (hX i).aemeasurable,
      (hX i).map_eq, hvar]
  have hfn : (∑ i ∈ Finset.range n, fun ω ↦ scoreFunction f θ (X i ω)) =
      fun ω ↦ ∑ i ∈ Finset.range n, scoreFunction f θ (X i ω) := by
    ext ω; simp [Finset.sum_apply]
  rw [← hfn, hsum_var]
  simp only [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Second moment of the partial score sum `∑_{i < n} s(X_i; θ)` for i.i.d. observations
`X_i ~ P θ` equals `n * I(θ)`. -/
theorem integral_sq_sum_scoreFunction {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {P : ℝ → Measure α} {ν : Measure α}
    {f : ℝ → α → ℝ} {θ : ℝ} (hreg : RegularDensityModel P ν f θ)
    {X : ℕ → Ω → α} (hindep : iIndepFun X μ) (hX : ∀ i, HasLaw (X i) (P θ) μ)
    (n : ℕ) :
    ∫ ω, (∑ i ∈ Finset.range n, scoreFunction f θ (X i ω)) ^ 2 ∂μ =
      (n : ℝ) * TauCeti.fisherInformation P f θ := by
  have hmem := memLp_scoreFunction hreg
  have hs_mem : ∀ i : ℕ, MemLp (fun ω ↦ scoreFunction f θ (X i ω)) 2 μ := fun i ↦ by
    have hm := hmem
    rw [← (hX i).map_eq] at hm
    exact (memLp_map_measure_iff hm.aestronglyMeasurable (hX i).aemeasurable).mp hm
  have hsum_mem :
      MemLp (fun ω ↦ ∑ i ∈ Finset.range n, scoreFunction f θ (X i ω)) 2 μ := by
    have hfn : (∑ i ∈ Finset.range n, fun ω ↦ scoreFunction f θ (X i ω)) =
        fun ω ↦ ∑ i ∈ Finset.range n, scoreFunction f θ (X i ω) := by
      ext ω; simp [Finset.sum_apply]
    rw [← hfn]
    exact memLp_finsetSum' (Finset.range n) fun i _ ↦ hs_mem i
  have hzero : ∫ ω, ∑ i ∈ Finset.range n, scoreFunction f θ (X i ω) ∂μ = 0 := by
    rw [integral_finsetSum (Finset.range n) fun i _ ↦ (hs_mem i).integrable one_le_two]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    change ∫ ω, (scoreFunction f θ) (X i ω) ∂μ = 0
    rw [← integral_map (hX i).aemeasurable
      (by rw [(hX i).map_eq]; exact hmem.aestronglyMeasurable),
      (hX i).map_eq, expectation_score_eq_zero hreg]
  have hvar := variance_sum_scoreFunction hreg hindep hX n
  rw [variance_eq_sub hsum_mem, hzero, zero_pow two_ne_zero, sub_zero] at hvar
  exact hvar

/-- **Second-Derivative Identity for Fisher Information** (Wasserman, Lemma 9.16 / Theorem 9.31):
general version allowing `f θ x = 0` on a `μ`-null or support-constant set where `f''(θ, x) = 0`.
Under twice differentiability under the integral sign, `I(θ) = -𝔼_θ[∂²/∂θ² log f(X; θ)]`. -/
theorem fisherInfo_eq_neg_expectation_second_deriv_of_ae_zero {X : Type*} [MeasurableSpace X]
    {P : ℝ → Measure X} {μ : Measure X} {f : ℝ → X → ℝ} {θ : ℝ}
    (hreg : RegularDensityModel P μ f θ)
    (hzero_snd : ∀ᵐ x ∂μ, f θ x = 0 → deriv (fun t ↦ deriv (fun u ↦ f u x) t) θ = 0)
    (hd_nhds : ∀ᵐ x ∂μ, ∀ᶠ t in 𝓝 θ, DifferentiableAt ℝ (fun u ↦ f u x) t)
    (hd2 : ∀ᵐ x ∂μ, DifferentiableAt ℝ (fun t ↦ deriv (fun u ↦ f u x) t) θ)
    (h1_nhds : ∀ᶠ t in 𝓝 θ,
      HasDerivAt (fun u ↦ ∫ x, f u x ∂μ) (∫ x, deriv (fun u ↦ f u x) t ∂μ) t)
    (h2 : HasDerivAt (fun t ↦ ∫ x, deriv (fun u ↦ f u x) t ∂μ)
      (∫ x, deriv (fun t ↦ deriv (fun u ↦ f u x) t) θ ∂μ) θ)
    (hint2 : Integrable (fun x ↦ deriv (fun t ↦ deriv (fun u ↦ f u x) t) θ) μ) :
    TauCeti.fisherInformation P f θ =
      -∫ x, deriv (fun t ↦ scoreFunction f t x) θ ∂P θ := by
  have hdens : TauCeti.HasDensity (P θ) μ (f θ) := hreg.hasDensity.self_of_nhds
  have hprob_ev : ∀ᶠ t in 𝓝 θ, ∀ᶠ u in 𝓝 t,
      IsProbabilityMeasure (P u) ∧ TauCeti.HasDensity (P u) μ (f u) :=
    (hreg.prob.and hreg.hasDensity).eventually_nhds
  have hderiv1_zero : ∀ᶠ t in 𝓝 θ, ∫ x, deriv (fun u ↦ f u x) t ∂μ = 0 := by
    filter_upwards [h1_nhds, hprob_ev] with t ht_deriv ht_prob
    have hconst : (fun u ↦ ∫ x, f u x ∂μ) =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) := by
      filter_upwards [ht_prob] with u hu
      have : IsProbabilityMeasure (P u) := hu.left
      exact hu.right.integral_eq_one
    exact ht_deriv.unique ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hconst)
  have hderiv2_zero : ∫ x, deriv (fun t ↦ deriv (fun u ↦ f u x) t) θ ∂μ = 0 :=
    h2.unique ((hasDerivAt_const θ (0 : ℝ)).congr_of_eventuallyEq hderiv1_zero)
  have hscore_mem : MemLp (scoreFunction f θ) 2 (P θ) := memLp_scoreFunction hreg
  have hscore_sq_int_P : Integrable (fun x ↦ scoreFunction f θ x ^ 2) (P θ) :=
    hscore_mem.integrable_sq
  have hscore_sq_int_μ : Integrable (fun x ↦ f θ x * scoreFunction f θ x ^ 2) μ := by
    simpa only [smul_eq_mul] using hdens.integrable_iff.mp hscore_sq_int_P
  have hae_id : ∀ᵐ x ∂μ, f θ x * deriv (fun t ↦ scoreFunction f t x) θ =
      deriv (fun t ↦ deriv (fun u ↦ f u x) t) θ - f θ x * scoreFunction f θ x ^ 2 := by
    filter_upwards [hd_nhds, hd2, hzero_snd, hdens.ae_nonneg] with x hdx hdx2 hx0 hx_nn
    by_cases hfx : f θ x = 0
    · simp [hfx, hx0 hfx]
    · have hfx_pos : 0 < f θ x := lt_of_le_of_ne hx_nn (Ne.symm hfx)
      have hdx_theta : DifferentiableAt ℝ (fun u ↦ f u x) θ := hdx.self_of_nhds
      have hf_pos_ev : ∀ᶠ t in 𝓝 θ, 0 < f t x :=
        hdx_theta.continuousAt.eventually (Ioi_mem_nhds hfx_pos)
      have hs_eq : (fun t ↦ scoreFunction f t x) =ᶠ[𝓝 θ]
          fun t ↦ deriv (fun u ↦ f u x) t / f t x := by
        filter_upwards [hdx, hf_pos_ev] with t hdt hft
        exact TauCeti.likelihoodScore_eq_deriv_div hdt hft.ne'
      have hdiv_deriv := hdx2.hasDerivAt.div hdx_theta.hasDerivAt hfx
      have hs_deriv : deriv (fun t ↦ scoreFunction f t x) θ =
          (deriv (fun t ↦ deriv (fun u ↦ f u x) t) θ * f θ x -
            deriv (fun u ↦ f u x) θ * deriv (fun u ↦ f u x) θ) / f θ x ^ 2 :=
        hs_eq.deriv_eq.trans hdiv_deriv.deriv
      have hs0 : scoreFunction f θ x = deriv (fun u ↦ f u x) θ / f θ x :=
        TauCeti.likelihoodScore_eq_deriv_div hdx_theta hfx
      rw [hs_deriv, hs0]
      field_simp [hfx]
  have h_eq : ∫ x, f θ x * deriv (fun t ↦ scoreFunction f t x) θ ∂μ =
      -TauCeti.fisherInformation P f θ := by
    rw [integral_congr_ae hae_id, integral_sub hint2 hscore_sq_int_μ, hderiv2_zero, zero_sub]
    congr 1
    rw [TauCeti.fisherInformation_def, hdens.integral_eq]
    rfl
  rw [← neg_eq_iff_eq_neg, ← h_eq, hdens.integral_mul_eq]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  ring

/-- **Second-Derivative Identity for Fisher Information** (Wasserman, Lemma 9.16 / Theorem 9.31):
for a `RegularDensityModel` with `μ`-a.e. positive density at `θ` and twice-differentiable
densities under the integral sign, `I(θ) = -𝔼_θ[∂²/∂θ² log f(X; θ)]`. -/
theorem fisherInfo_eq_neg_expectation_second_deriv {X : Type*} [MeasurableSpace X]
    {P : ℝ → Measure X} {μ : Measure X} {f : ℝ → X → ℝ} {θ : ℝ}
    (hreg : RegularDensityModel P μ f θ) (hpos : ∀ᵐ x ∂μ, 0 < f θ x)
    (hd_nhds : ∀ᵐ x ∂μ, ∀ᶠ t in 𝓝 θ, DifferentiableAt ℝ (fun u ↦ f u x) t)
    (hd2 : ∀ᵐ x ∂μ, DifferentiableAt ℝ (fun t ↦ deriv (fun u ↦ f u x) t) θ)
    (h1_nhds : ∀ᶠ t in 𝓝 θ,
      HasDerivAt (fun u ↦ ∫ x, f u x ∂μ) (∫ x, deriv (fun u ↦ f u x) t ∂μ) t)
    (h2 : HasDerivAt (fun t ↦ ∫ x, deriv (fun u ↦ f u x) t ∂μ)
      (∫ x, deriv (fun t ↦ deriv (fun u ↦ f u x) t) θ ∂μ) θ)
    (hint2 : Integrable (fun x ↦ deriv (fun t ↦ deriv (fun u ↦ f u x) t) θ) μ) :
    TauCeti.fisherInformation P f θ =
      -∫ x, deriv (fun t ↦ scoreFunction f t x) θ ∂P θ :=
  fisherInfo_eq_neg_expectation_second_deriv_of_ae_zero hreg
    (hpos.mono fun _ hx h0 ↦ absurd h0 hx.ne') hd_nhds hd2 h1_nhds h2 hint2

end ScoreAndFisherInfo

section MLEAsymptotics

open Matrix
open scoped NNReal RealInnerProductSpace

/-- **Central Limit Theorem for the Score Function** (Wasserman, Theorem 9.18 ingredient):
for i.i.d. observations `X_i ~ P θ₀` under a `RegularDensityModel`,
`√n * (n⁻¹ ∑_{i < n} s(X_i; θ₀)) →ᵈ N(0, I(θ₀))`. -/
theorem score_central_limit_theorem {Ω Ω' α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [MeasurableSpace α] {μ : Measure Ω} {μ' : Measure Ω'}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] {P : ℝ → Measure α} {ν : Measure α}
    {f : ℝ → α → ℝ} {θ₀ : ℝ} (hreg : RegularDensityModel P ν f θ₀)
    {X : ℕ → Ω → α} (hindep : iIndepFun X μ) (hX : ∀ i, HasLaw (X i) (P θ₀) μ)
    {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 (TauCeti.fisherInformation P f θ₀).toNNReal) μ') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        scoreFunction f θ₀ (X i ω)))
      atTop Z (fun _ ↦ μ) μ' := by
  have hprob : IsProbabilityMeasure (P θ₀) := hreg.prob.self_of_nhds
  have hmem := memLp_scoreFunction hreg
  have hvar := variance_scoreFunction_eq_fisherInformation hreg
  let S : ℕ → Ω → ℝ := fun i ω ↦ scoreFunction f θ₀ (X i ω)
  have hS_mem0 : MemLp (S 0) 2 μ := by
    have hm := hmem
    rw [← (hX 0).map_eq] at hm
    exact (memLp_map_measure_iff hm.aestronglyMeasurable (hX 0).aemeasurable).mp hm
  have hsm : ∀ i, AEMeasurable (scoreFunction f θ₀) (μ.map (X i)) := fun i ↦ by
    rw [(hX i).map_eq]
    exact hmem.aestronglyMeasurable.aemeasurable
  have hS_indep : iIndepFun S μ :=
    hindep.comp₀ (fun _ ↦ scoreFunction f θ₀) (fun i ↦ (hX i).aemeasurable) hsm
  have hS_ident : ∀ i, IdentDistrib (S i) (S 0) μ μ := fun i ↦
    ⟨(hsm i).comp_aemeasurable (hX i).aemeasurable,
      (hsm 0).comp_aemeasurable (hX 0).aemeasurable, by
      change Measure.map (scoreFunction f θ₀ ∘ X i) μ = Measure.map (scoreFunction f θ₀ ∘ X 0) μ
      rw [← AEMeasurable.map_map_of_aemeasurable (hsm i) (hX i).aemeasurable,
        ← AEMeasurable.map_map_of_aemeasurable (hsm 0) (hX 0).aemeasurable,
        (hX i).map_eq, (hX 0).map_eq]⟩
  have hS_mean : μ[S 0] = 0 := by
    change ∫ ω, scoreFunction f θ₀ (X 0 ω) ∂μ = 0
    rw [← integral_map (hX 0).aemeasurable
      (by rw [(hX 0).map_eq]; exact hmem.aestronglyMeasurable),
      (hX 0).map_eq, expectation_score_eq_zero hreg]
  have hS_var : Var[S 0; μ] = TauCeti.fisherInformation P f θ₀ := by
    change Var[scoreFunction f θ₀ ∘ X 0; μ] = TauCeti.fisherInformation P f θ₀
    rw [← variance_map (hsm 0) (hX 0).aemeasurable, (hX 0).map_eq, hvar]
  have hclt := Ch05.central_limit_theorem hS_mem0 hS_indep hS_ident (by rwa [hS_var])
  refine hclt.congr (fun n ↦ .of_forall fun ω ↦ ?_) EventuallyEq.rfl
  dsimp only [S]
  rw [hS_mean, sub_zero, div_eq_mul_inv, mul_comm _ (n : ℝ)⁻¹]

/-- **Asymptotic Normality of 1D MLE via Taylor Score Expansion** (Wasserman, Theorem 9.18):
if `H_n →ᵖ I(θ₀) > 0` and `H_n * √n (θ_hat n - θ₀) = √n (n⁻¹ ∑_{i<n} s(X_i; θ₀)) + o_p(1)`,
then `√n (θ_hat n - θ₀) →ᵈ N(0, I(θ₀)⁻¹)`. -/
theorem mle_asymptotically_normal_of_taylor {Ω Ω' α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [MeasurableSpace α] {μ : Measure Ω} {μ' : Measure Ω'}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] {P : ℝ → Measure α} {ν : Measure α}
    {f : ℝ → α → ℝ} {θ₀ : ℝ} (hreg : RegularDensityModel P ν f θ₀)
    {X : ℕ → Ω → α} (hindep : iIndepFun X μ) (hX : ∀ i, HasLaw (X i) (P θ₀) μ)
    {θ_hat H_n : ℕ → Ω → ℝ}
    (hmeas : ∀ n, AEMeasurable (θ_hat n) μ)
    (hH_meas : ∀ n, AEMeasurable (H_n n) μ)
    (hH_prob : TendstoInMeasure μ H_n atTop (fun _ ↦ TauCeti.fisherInformation P f θ₀))
    (h_taylor : IsLittleOP μ
      (fun (n : ℕ) ω ↦ H_n n ω * (√(n : ℝ) * (θ_hat n ω - θ₀)) -
        √(n : ℝ) * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, scoreFunction f θ₀ (X i ω)))
      atTop (fun _ ↦ 1))
    {W : Ω' → ℝ}
    (hW : HasLaw W (gaussianReal 0 (TauCeti.fisherInformation P f θ₀)⁻¹.toNNReal) μ') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * (θ_hat n ω - θ₀)) atTop W
      (fun _ ↦ μ) μ' := by
  let I₀ : ℝ := TauCeti.fisherInformation P f θ₀
  have hI₀_pos : 0 < I₀ := hreg.fisherInformation_pos
  let V_n : ℕ → Ω → ℝ := fun n ω ↦
    √(n : ℝ) * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, scoreFunction f θ₀ (X i ω))
  let U_n : ℕ → Ω → ℝ := fun n ω ↦ H_n n ω * (√(n : ℝ) * (θ_hat n ω - θ₀))
  have hV_clt := score_central_limit_theorem hreg hindep hX
    (Z := (id : ℝ → ℝ)) (μ' := gaussianReal 0 I₀.toNNReal)
    ⟨aemeasurable_id, Measure.map_id⟩
  have hU_meas : ∀ n, AEMeasurable (U_n n) μ := fun n ↦
    (hH_meas n).mul (((hmeas n).sub_const θ₀).const_mul √(n : ℝ))
  have h_diff_UV : TendstoInMeasure μ (U_n - V_n) atTop 0 :=
    isLittleOP_one_iff_tendstoInMeasure.mp h_taylor
  have hU_dist : TendstoInDistribution U_n atTop (id : ℝ → ℝ) (fun _ ↦ μ)
      (gaussianReal 0 I₀.toNNReal) :=
    tendstoInDistribution_of_tendstoInMeasure_sub U_n (id : ℝ → ℝ) hV_clt h_diff_UV hU_meas
  have h_div := Ch05.slutsky_div hU_dist hH_prob hI₀_pos.ne' hH_meas
  have h_law_div : (gaussianReal 0 I₀.toNNReal).map (fun z : ℝ ↦ z / I₀) =
      gaussianReal 0 I₀⁻¹.toNNReal := by
    have hmul : (fun z : ℝ ↦ z / I₀) = fun z : ℝ ↦ I₀⁻¹ * z := by
      ext z; ring
    rw [hmul, gaussianReal_map_const_mul, mul_zero]
    congr 1
    apply NNReal.coe_injective
    simp only [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ hI₀_pos.le,
      Real.coe_toNNReal _ (inv_nonneg.mpr hI₀_pos.le)]
    field_simp [hI₀_pos.ne']
  have h_div_W : TendstoInDistribution (fun n ω ↦ U_n n ω / H_n n ω) atTop W
      (fun _ ↦ μ) μ' := by
    refine ⟨h_div.forall_aemeasurable, hW.aemeasurable, ?_⟩
    have h_eq : (⟨(gaussianReal 0 I₀.toNNReal).map (fun z ↦ id z / I₀), inferInstance⟩ :
        ProbabilityMeasure ℝ) = ⟨μ'.map W, inferInstance⟩ := by
      apply Subtype.ext
      change (gaussianReal 0 I₀.toNNReal).map (fun z : ℝ ↦ z / I₀) = μ'.map W
      rw [h_law_div, hW.map_eq]
    exact h_eq ▸ h_div.tendsto
  have h_diff_final : TendstoInMeasure μ
      ((fun (n : ℕ) ω ↦ √(n : ℝ) * (θ_hat n ω - θ₀)) -
        (fun n ω ↦ U_n n ω / H_n n ω)) atTop 0 := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((tendstoInMeasure_iff_dist.mp hH_prob) I₀ hI₀_pos)
      (fun _ ↦ bot_le) fun n ↦ measure_mono fun ω hω ↦ ?_
    simp only [Set.mem_ofPred_eq, Pi.sub_apply, Pi.zero_apply, sub_zero, Real.norm_eq_abs]
      at hω ⊢
    by_contra! hlt
    rw [Real.dist_eq] at hlt
    have hH_pos : 0 < H_n n ω := by linarith [(abs_lt.mp hlt).left]
    have hcancel : U_n n ω / H_n n ω = √(n : ℝ) * (θ_hat n ω - θ₀) := by
      dsimp only [U_n]
      exact mul_div_cancel_left₀ _ hH_pos.ne'
    rw [hcancel, sub_self, abs_zero] at hω
    exact hε.not_ge hω
  exact tendstoInDistribution_of_tendstoInMeasure_sub _ _ h_div_W h_diff_final
    (fun n ↦ ((hmeas n).sub_const θ₀).const_mul √(n : ℝ))

private lemma aemeasurable_ite_eq_const {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) (c a : ℝ) :
    AEMeasurable (fun ω ↦ if f ω = c then a else g ω) μ := by
  let f' := hf.mk f
  let g' := hg.mk g
  have hm : Measurable (fun ω ↦ if f' ω = c then a else g' ω) :=
    Measurable.ite (hf.measurable_mk (measurableSet_singleton c))
      measurable_const hg.measurable_mk
  refine hm.aemeasurable.congr ?_
  filter_upwards [hf.ae_eq_mk, hg.ae_eq_mk] with ω hωf hωg
  dsimp only [f', g']
  simp only [hωf, hωg]

/-- **Asymptotic Normality of the 1D MLE** (Wasserman, Theorem 9.18):
if `θ_hat` is weakly consistent, solves the score equation `l'_n(θ_hat n) = 0` with probability
tending to `1`, the individual scores are differentiable on a ball around `θ₀`, and the average
second derivative `n⁻¹ l''_n(t)` converges uniformly in probability near `θ₀` to `-I(θ₀)`, then
`√n (θ_hat n - θ₀) →ᵈ N(0, I(θ₀)⁻¹)`. -/
theorem mle_asymptotically_normal {Ω Ω' α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [MeasurableSpace α] {μ : Measure Ω} {μ' : Measure Ω'}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] {P : ℝ → Measure α} {ν : Measure α}
    {f : ℝ → α → ℝ} {θ₀ : ℝ} (hreg : RegularDensityModel P ν f θ₀)
    {X : ℕ → Ω → α} (hindep : iIndepFun X μ) (hX : ∀ i, HasLaw (X i) (P θ₀) μ)
    {θ_hat : ℕ → Ω → ℝ} (hmeas : ∀ n, AEMeasurable (θ_hat n) μ)
    (hcons : Ch06.IsWeaklyConsistent μ θ_hat θ₀)
    (hscore_eq : Tendsto
      (fun n ↦ μ {ω | ∑ i ∈ Finset.range n, scoreFunction f (θ_hat n ω) (X i ω) ≠ 0})
      atTop (𝓝 0))
    (hdiff : ∃ r > 0, ∀ i ω t, t ∈ Metric.ball θ₀ r →
      HasDerivAt (fun u ↦ scoreFunction f u (X i ω))
        (deriv (fun u ↦ scoreFunction f u (X i ω)) t) t)
    (hhess : ∀ ε > 0, ∃ δ > 0, Tendsto (fun (n : ℕ) ↦ μ {ω | ∃ t ∈ Metric.ball θ₀ δ,
      ε ≤ |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        deriv (fun u ↦ scoreFunction f u (X i ω)) t +
        TauCeti.fisherInformation P f θ₀|}) atTop (𝓝 0))
    {W : Ω' → ℝ}
    (hW : HasLaw W (gaussianReal 0 (TauCeti.fisherInformation P f θ₀)⁻¹.toNNReal) μ') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * (θ_hat n ω - θ₀)) atTop W
      (fun _ ↦ μ) μ' := by
  classical
  let I₀ : ℝ := TauCeti.fisherInformation P f θ₀
  have hprob : IsProbabilityMeasure (P θ₀) := hreg.prob.self_of_nhds
  have hmem := memLp_scoreFunction hreg
  have hsm : AEMeasurable (scoreFunction f θ₀) (P θ₀) :=
    hmem.aestronglyMeasurable.aemeasurable
  let H_n : ℕ → Ω → ℝ := fun n ω ↦
    if θ_hat n ω = θ₀ then I₀ else
      ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, scoreFunction f θ₀ (X i ω)) / (θ_hat n ω - θ₀)
  have hH_meas : ∀ n, AEMeasurable (H_n n) μ := fun n ↦ by
    refine aemeasurable_ite_eq_const (hmeas n) ?_ θ₀ I₀
    have hs_sum : AEMeasurable (fun ω ↦ ∑ i ∈ Finset.range n, scoreFunction f θ₀ (X i ω)) μ :=
      Finset.aemeasurable_fun_sum (Finset.range n) fun i _ ↦ by
        have hsm_i : AEMeasurable (scoreFunction f θ₀) (μ.map (X i)) := (hX i).map_eq.symm ▸ hsm
        exact hsm_i.comp_aemeasurable (hX i).aemeasurable
    exact (hs_sum.const_mul (n : ℝ)⁻¹).div ((hmeas n).sub_const θ₀)
  obtain ⟨r, hr, hderiv_r⟩ := hdiff
  have hH_prob : TendstoInMeasure μ H_n atTop (fun _ ↦ I₀) := by
    rw [tendstoInMeasure_iff_dist]
    intro ε hε
    obtain ⟨δ, hδ, hhess_lim⟩ := hhess ε hε
    let η : ℝ := min r δ
    have hη : 0 < η := lt_min hr hδ
    have hcons_lim := (tendstoInMeasure_iff_dist.mp hcons) η hη
    have hsum_lim : Tendsto (fun n ↦ μ {ω | η ≤ dist (θ_hat n ω) θ₀} +
        μ {ω | ∑ i ∈ Finset.range n, scoreFunction f (θ_hat n ω) (X i ω) ≠ 0} +
        μ {ω | ∃ t ∈ Metric.ball θ₀ δ,
          ε ≤ |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
            deriv (fun u ↦ scoreFunction f u (X i ω)) t + I₀|}) atTop (𝓝 (0 + 0 + 0)) :=
      (hcons_lim.add hscore_eq).add hhess_lim
    rw [add_zero, add_zero] at hsum_lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_lim
      (Eventually.of_forall fun _ ↦ bot_le) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have h_uni : ∀ A B C : Set Ω, μ (A ∪ B ∪ C) ≤ μ A + μ B + μ C := fun A B C ↦
      calc μ (A ∪ B ∪ C) ≤ μ (A ∪ B) + μ C := measure_union_le _ _
        _ ≤ μ A + μ B + μ C := by gcongr; exact measure_union_le _ _
    refine le_trans (measure_mono fun ω hω ↦ ?_) (h_uni _ _ _)
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
    by_contra! hnot
    obtain ⟨⟨hdist_lt, hsc_zero⟩, hhess_bd⟩ := hnot
    by_cases hθ_eq : θ_hat n ω = θ₀
    · simp only [H_n, hθ_eq, ↓reduceIte, dist_self] at hω
      exact hε.not_ge hω
    · have hsc0 : ∑ i ∈ Finset.range n, scoreFunction f (θ_hat n ω) (X i ω) = 0 := hsc_zero
      let F : ℝ → ℝ := fun u ↦ ∑ i ∈ Finset.range n, scoreFunction f u (X i ω)
      let F' : ℝ → ℝ := fun u ↦
        ∑ i ∈ Finset.range n, deriv (fun s ↦ scoreFunction f s (X i ω)) u
      have hF_deriv : ∀ u ∈ Metric.ball θ₀ r, HasDerivAt F (F' u) u := fun u hu ↦
        HasDerivAt.fun_sum fun i _ ↦ hderiv_r i ω u hu
      let a : ℝ := min θ₀ (θ_hat n ω)
      let b : ℝ := max θ₀ (θ_hat n ω)
      have hab : a < b := min_lt_max.mpr (Ne.symm hθ_eq)
      have hIcc_sub : Set.Icc a b ⊆ Metric.ball θ₀ r := by
        intro u hu
        rw [Metric.mem_ball, Real.dist_eq]
        have hθ_r : |θ_hat n ω - θ₀| < r := by
          rw [← Real.dist_eq]
          exact hdist_lt.trans_le (min_le_left r δ)
        rcases le_or_gt θ₀ (θ_hat n ω) with hle | hgt
        · simp only [a, b, min_eq_left hle, max_eq_right hle, Set.mem_Icc] at hu
          rw [abs_lt] at hθ_r ⊢
          constructor <;> linarith
        · simp only [a, b, min_eq_right hgt.le, max_eq_left hgt.le, Set.mem_Icc] at hu
          rw [abs_lt] at hθ_r ⊢
          constructor <;> linarith
      have hF_cont : ContinuousOn F (Set.Icc a b) := fun u hu ↦
        (hF_deriv u (hIcc_sub hu)).continuousAt.continuousWithinAt
      have hF_int : ∀ u ∈ Set.Ioo a b, HasDerivAt F (F' u) u := fun u hu ↦
        hF_deriv u (hIcc_sub (Set.Ioo_subset_Icc_self hu))
      obtain ⟨t, ht_mem, ht_eq⟩ := exists_hasDerivAt_eq_slope F F' hab hF_cont hF_int
      have ht_ball : t ∈ Metric.ball θ₀ δ := by
        rw [Metric.mem_ball, Real.dist_eq]
        have hθ_δ : |θ_hat n ω - θ₀| < δ := by
          rw [← Real.dist_eq]
          exact hdist_lt.trans_le (min_le_right r δ)
        rcases le_or_gt θ₀ (θ_hat n ω) with hle | hgt
        · simp only [a, b, min_eq_left hle, max_eq_right hle, Set.mem_Ioo] at ht_mem
          rw [abs_lt] at hθ_δ ⊢
          constructor <;> linarith
        · simp only [a, b, min_eq_right hgt.le, max_eq_left hgt.le, Set.mem_Ioo] at ht_mem
          rw [abs_lt] at hθ_δ ⊢
          constructor <;> linarith
      have hslope_eq : (F b - F a) / (b - a) = -F θ₀ / (θ_hat n ω - θ₀) := by
        rcases le_or_gt θ₀ (θ_hat n ω) with hle | hgt
        · have hb : b = θ_hat n ω := max_eq_right hle
          have ha : a = θ₀ := min_eq_left hle
          rw [hb, ha]
          have hFb : F (θ_hat n ω) = 0 := hsc0
          rw [hFb, zero_sub]
        · have ha : a = θ_hat n ω := min_eq_right hgt.le
          have hb : b = θ₀ := max_eq_left hgt.le
          rw [hb, ha]
          have hFa : F (θ_hat n ω) = 0 := hsc0
          rw [hFa, sub_zero]
          have hne : θ₀ - θ_hat n ω ≠ 0 := sub_ne_zero.mpr (Ne.symm hθ_eq)
          have hne' : θ_hat n ω - θ₀ ≠ 0 := sub_ne_zero.mpr hθ_eq
          field_simp [hne, hne']
          ring
      have hH_eq : H_n n ω = -(n : ℝ)⁻¹ * F' t := by
        simp only [H_n, hθ_eq, ↓reduceIte]
        have hF0 : ∑ i ∈ Finset.range n, scoreFunction f θ₀ (X i ω) = F θ₀ := rfl
        rw [hF0, ht_eq, hslope_eq]
        ring
      have hbd := hhess_bd t ht_ball
      have hdist_eq : dist (H_n n ω) I₀ = |(n : ℝ)⁻¹ * F' t + I₀| := by
        rw [Real.dist_eq, hH_eq]
        have hsub : -(n : ℝ)⁻¹ * F' t - I₀ = -((n : ℝ)⁻¹ * F' t + I₀) := by ring
        rw [hsub, abs_neg]
      rw [hdist_eq] at hω
      exact hbd.not_ge hω
  have h_taylor : IsLittleOP μ
      (fun (n : ℕ) ω ↦ H_n n ω * (√(n : ℝ) * (θ_hat n ω - θ₀)) -
        √(n : ℝ) * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, scoreFunction f θ₀ (X i ω)))
      atTop (fun _ ↦ 1) := by
    rw [isLittleOP_one_iff_tendstoInMeasure, tendstoInMeasure_iff_norm]
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hscore_eq
      (fun _ ↦ bot_le) fun n ↦ measure_mono fun ω hω ↦ ?_
    simp only [Set.mem_ofPred_eq, Pi.zero_apply, sub_zero, Real.norm_eq_abs] at hω ⊢
    by_contra hzero
    by_cases hθ_eq : θ_hat n ω = θ₀
    · have hsc0 : ∑ i ∈ Finset.range n, scoreFunction f θ₀ (X i ω) = 0 := by
        simpa only [hθ_eq] using hzero
      simp only [hθ_eq, sub_self, mul_zero, hsc0, abs_zero] at hω
      exact hε.not_ge hω
    · have hne : θ_hat n ω - θ₀ ≠ 0 := sub_ne_zero.mpr hθ_eq
      have h_id : H_n n ω * (√(n : ℝ) * (θ_hat n ω - θ₀)) =
          √(n : ℝ) * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, scoreFunction f θ₀ (X i ω)) := by
        simp only [H_n, hθ_eq, ↓reduceIte]
        field_simp [hne]
      rw [h_id, sub_self, abs_zero] at hω
      exact hε.not_ge hω
  exact mle_asymptotically_normal_of_taylor hreg hindep hX hmeas hH_meas hH_prob h_taylor hW

/-- **Estimated Standard Error of the 1D MLE** (Wasserman, Definition 9.19):
`sê_n = (√(max n 1 * I_hat))⁻¹`, coinciding with `(√(n * I_hat))⁻¹` for `n ≥ 1` while staying
strictly positive at `n = 0` when `0 < I_hat`. -/
noncomputable def mleStdErr (I_hat : ℝ) (n : ℕ) : ℝ :=
  (√(max (n : ℝ) 1 * I_hat))⁻¹

theorem mleStdErr_pos {I_hat : ℝ} (hI : 0 < I_hat) (n : ℕ) : 0 < mleStdErr I_hat n := by
  have hmax : (0 : ℝ) < max (n : ℝ) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  exact inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos hmax hI))

theorem mleStdErr_of_pos {I_hat : ℝ} {n : ℕ} (hn : 1 ≤ n) :
    mleStdErr I_hat n = (√((n : ℝ) * I_hat))⁻¹ := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  simp [mleStdErr, max_eq_left hn1]

/-- **Studentized Asymptotic Normality of the MLE** (Wasserman, Theorem 9.19):
if `√n (θ_hat n - θ₀) →ᵈ N(0, I₀⁻¹)` with `I₀ > 0` and `I_hat n →ᵖ I₀`, then
`(θ_hat n - θ₀) / mleStdErr (I_hat n) n →ᵈ N(0, 1)`. -/
theorem mle_studentized_asymptotically_normal {Ω Ω' Ω'' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [MeasurableSpace Ω''] {μ : Measure Ω} {μ' : Measure Ω'}
    {μ'' : Measure Ω''} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    [IsProbabilityMeasure μ''] {θ_hat I_hat : ℕ → Ω → ℝ} {θ₀ I₀ : ℝ} (hI₀ : 0 < I₀)
    {W : Ω' → ℝ} (hW : HasLaw W (gaussianReal 0 I₀⁻¹.toNNReal) μ')
    (hnorm : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * (θ_hat n ω - θ₀)) atTop W
      (fun _ ↦ μ) μ')
    (hθ_meas : ∀ n, AEMeasurable (θ_hat n) μ) (hI_meas : ∀ n, AEMeasurable (I_hat n) μ)
    (hI_prob : TendstoInMeasure μ I_hat atTop (fun _ ↦ I₀))
    {Z : Ω'' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) μ'') :
    TendstoInDistribution (fun n ω ↦ (θ_hat n ω - θ₀) / mleStdErr (I_hat n ω) n) atTop Z
      (fun _ ↦ μ) μ'' := by
  have hsqrt_prob : TendstoInMeasure μ (fun n ω ↦ √(I_hat n ω)) atTop (fun _ ↦ √I₀) :=
    Ch05.continuous_mapping_prob Real.continuous_sqrt
      (fun n ↦ (hI_meas n).aestronglyMeasurable) hI_prob
  have hsqrt_meas : ∀ n, AEMeasurable (fun ω ↦ √(I_hat n ω)) μ := fun n ↦
    Real.continuous_sqrt.measurable.comp_aemeasurable (hI_meas n)
  have hmul := Ch05.slutsky_mul hnorm hsqrt_prob hsqrt_meas
  have hlaw_mul : (μ'.map (fun ω ↦ √I₀ * W ω)) = gaussianReal 0 1 := by
    change Measure.map ((fun z ↦ √I₀ * z) ∘ W) μ' = gaussianReal 0 1
    rw [← AEMeasurable.map_map_of_aemeasurable (measurable_const_mul _).aemeasurable
      hW.aemeasurable, hW.map_eq, gaussianReal_map_const_mul, mul_zero]
    congr 1
    apply NNReal.coe_injective
    simp only [NNReal.coe_mul, NNReal.coe_one, Real.sq_sqrt hI₀.le,
      Real.coe_toNNReal _ (inv_nonneg.mpr hI₀.le)]
    exact mul_inv_cancel₀ hI₀.ne'
  have hmul_Z : TendstoInDistribution
      (fun (n : ℕ) ω ↦ (√(n : ℝ) * (θ_hat n ω - θ₀)) * √(I_hat n ω))
      atTop Z (fun _ ↦ μ) μ'' := by
    refine ⟨hmul.forall_aemeasurable, hZ.aemeasurable, ?_⟩
    have h_eq : (⟨μ'.map (fun ω ↦ √I₀ * W ω), inferInstance⟩ : ProbabilityMeasure ℝ) =
        ⟨μ''.map Z, inferInstance⟩ := Subtype.ext (hlaw_mul.trans hZ.map_eq.symm)
    exact h_eq ▸ hmul.tendsto
  let X_stud : ℕ → Ω → ℝ := fun n ω ↦ (√(n : ℝ) * (θ_hat n ω - θ₀)) * √(I_hat n ω)
  let Y_stud : ℕ → Ω → ℝ := fun n ω ↦ (θ_hat n ω - θ₀) / mleStdErr (I_hat n ω) n
  have hY_meas : ∀ n, AEMeasurable (Y_stud n) μ := fun n ↦ by
    have hse_meas : AEMeasurable (fun ω ↦ mleStdErr (I_hat n ω) n) μ := by
      have hm : Measurable (fun y : ℝ ↦ (√(max (n : ℝ) 1 * y))⁻¹) :=
        ((measurable_const.mul measurable_id).sqrt.inv)
      exact hm.comp_aemeasurable (hI_meas n)
    exact ((hθ_meas n).sub_const θ₀).div hse_meas
  have hYX : ∀ᶠ n in atTop, ∀ ω, Y_stud n ω = X_stud n ω := by
    refine eventually_atTop.mpr ⟨1, fun n hn ω ↦ ?_⟩
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    dsimp only [Y_stud, X_stud]
    rw [mleStdErr_of_pos hn, div_inv_eq_mul, Real.sqrt_mul hn0]
    ring
  have hXY_zero : TendstoInMeasure μ (Y_stud - X_stud) atTop 0 := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hYX] with n hn
    have hset : {ω | ε ≤ ‖(Y_stud - X_stud) n ω - 0‖} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Pi.sub_apply, hn ω, sub_self, norm_zero,
        Set.mem_empty_iff_false, iff_false, not_le]
      exact hε
    have hmeas0 : μ {ω | ε ≤ ‖(Y_stud - X_stud) n ω - 0‖} = 0 := by rw [hset, measure_empty]
    simpa only [Pi.zero_apply] using hmeas0.symm
  exact tendstoInDistribution_of_tendstoInMeasure_sub Y_stud Z hmul_Z hXY_zero hY_meas

/-- **Asymptotic Coverage of the MLE Normal Confidence Interval** (Wasserman, Theorem 9.19):
the Wald confidence interval `θ_hat n ± z_{α/2} mleStdErr (I_hat n) n` achieves asymptotic
coverage `1 - α`. -/
theorem mle_asymptotic_ci_coverage {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {μ' : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    {θ_hat I_hat : ℕ → Ω → ℝ} {θ₀ I₀ α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hI₀ : 0 < I₀)
    {W : Ω' → ℝ} (hW : HasLaw W (gaussianReal 0 I₀⁻¹.toNNReal) μ')
    (hnorm : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * (θ_hat n ω - θ₀)) atTop W
      (fun _ ↦ μ) μ')
    (hθ_meas : ∀ n, AEMeasurable (θ_hat n) μ)
    (hI_pos : ∀ n ω, 0 < I_hat n ω) (hI_meas : ∀ n, AEMeasurable (I_hat n) μ)
    (hI_prob : TendstoInMeasure μ I_hat atTop (fun _ ↦ I₀)) :
    Tendsto (fun n ↦ μ.real {ω | θ₀ ∈ Ch06.normalConfidenceInterval (θ_hat n ω)
      (mleStdErr (I_hat n ω) n) α}) atTop (𝓝 (1 - α)) := by
  have hstud : Ch06.IsAsymptoticallyNormal μ θ_hat (fun n ω ↦ mleStdErr (I_hat n ω) n) θ₀ :=
    mle_studentized_asymptotically_normal hI₀ hW hnorm hθ_meas hI_meas hI_prob
      (Z := (id : ℝ → ℝ)) (μ'' := gaussianReal 0 1) ⟨aemeasurable_id, Measure.map_id⟩
  exact Ch06.normalConfidenceInterval_asymptotic_coverage hα
    (fun n ω ↦ mleStdErr_pos (hI_pos n ω) n) hstud

/-- **MLE Normal Confidence Interval Has `Ch06.HasAsymptoticCoverage`** (Wasserman, Theorem 9.19):
packaged `HasAsymptoticCoverage` form for an asymptotically normal MLE with consistent variance
estimate. -/
theorem hasAsymptoticCoverage_mle_ci {Ω : Type*} [MeasurableSpace Ω]
    {P : ℝ → Measure Ω} [∀ θ, IsProbabilityMeasure (P θ)]
    {θ_hat I_hat : ℕ → Ω → ℝ} {I : ℝ → ℝ} {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hI₀ : ∀ θ, 0 < I θ)
    (hnorm : ∀ θ, TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * (θ_hat n ω - θ)) atTop
      (id : ℝ → ℝ) (fun _ ↦ P θ) (gaussianReal 0 (I θ)⁻¹.toNNReal))
    (hθ_meas : ∀ n, Measurable (θ_hat n))
    (hI_pos : ∀ n ω, 0 < I_hat n ω) (hI_meas : ∀ n, Measurable (I_hat n))
    (hI_prob : ∀ θ, TendstoInMeasure (P θ) I_hat atTop (fun _ ↦ I θ)) :
    Ch06.HasAsymptoticCoverage (fun _ : ℕ ↦ P)
      (fun n ω ↦ Ch06.normalConfidenceInterval (θ_hat n ω) (mleStdErr (I_hat n ω) n) α) α := by
  refine Ch06.hasAsymptoticCoverage_normalConfidenceInterval hα
    (fun n ω ↦ mleStdErr_pos (hI_pos n ω) n) hθ_meas (fun n ↦ ?_) (fun θ ↦ ?_)
  · have hm : Measurable (fun y : ℝ ↦ (√(max (n : ℝ) 1 * y))⁻¹) :=
      (measurable_const.mul measurable_id).sqrt.inv
    exact hm.comp (hI_meas n)
  · exact mle_studentized_asymptotically_normal (hI₀ θ)
      (W := (id : ℝ → ℝ)) (μ' := gaussianReal 0 (I θ)⁻¹.toNNReal)
      ⟨aemeasurable_id, Measure.map_id⟩ (hnorm θ)
      (fun n ↦ (hθ_meas n).aemeasurable) (fun n ↦ (hI_meas n).aemeasurable)
      (hI_prob θ) ⟨aemeasurable_id, Measure.map_id⟩

/-- **Asymptotic Relative Efficiency (ARE)** (Wasserman, Definition 9.21 & Theorem 9.23):
`σ₁Sq / σ₂Sq`, comparing the Cramér–Rao bound `(I(θ))⁻¹` against the asymptotic variance `σ_T²`
of an estimator sequence. -/
noncomputable def asymptoticRelativeEfficiency (σ₁Sq σ₂Sq : ℝ) : ℝ :=
  σ₁Sq / σ₂Sq

theorem are_le_one_of_le {I₀ σSq : ℝ} (hσ : 0 < σSq) (hle : I₀⁻¹ ≤ σSq) :
    asymptoticRelativeEfficiency I₀⁻¹ σSq ≤ 1 :=
  (div_le_one hσ).mpr hle

private lemma ae_deriv_eq_zero_of_eq_zero {X : Type*} [MeasurableSpace X]
    {P : ℝ → Measure X} {ν : Measure X} {f : ℝ → X → ℝ} {θ : ℝ}
    (hreg : RegularDensityModel P ν f θ) :
    ∀ᵐ y ∂ν, f θ y = 0 → deriv (fun t ↦ f t y) θ = 0 := by
  let u : ℕ → ℝ := fun k ↦ θ + ((k : ℝ) + 1)⁻¹
  let v : ℕ → ℝ := fun k ↦ θ - ((k : ℝ) + 1)⁻¹
  have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0))
  have hu_tend : Tendsto u atTop (𝓝 θ) := by
    simpa [u] using (tendsto_const_nhds (x := θ)).add hinv
  have hv_tend : Tendsto v atTop (𝓝 θ) := by
    simpa [v] using (tendsto_const_nhds (x := θ)).sub hinv
  obtain ⟨Ku, hKu⟩ := eventually_atTop.mp (hu_tend.eventually hreg.hasDensity)
  obtain ⟨Kv, hKv⟩ := eventually_atTop.mp (hv_tend.eventually hreg.hasDensity)
  have hae_u : ∀ᵐ y ∂ν, ∀ k ≥ Ku, 0 ≤ f (u k) y := ae_all_iff.mpr fun k ↦ by
    by_cases hk : Ku ≤ k
    · filter_upwards [(hKu k hk).ae_nonneg] with y hy _; exact hy
    · exact ae_of_all _ fun _ hbad ↦ absurd hbad hk
  have hae_v : ∀ᵐ y ∂ν, ∀ k ≥ Kv, 0 ≤ f (v k) y := ae_all_iff.mpr fun k ↦ by
    by_cases hk : Kv ≤ k
    · filter_upwards [(hKv k hk).ae_nonneg] with y hy _; exact hy
    · exact ae_of_all _ fun _ hbad ↦ absurd hbad hk
  have hdensθ : TauCeti.HasDensity (P θ) ν (f θ) := hreg.hasDensity.self_of_nhds
  filter_upwards [hreg.ae_differentiableAt, hdensθ.ae_nonneg, hae_u, hae_v]
    with y hy_diff _ hfu hfv hy0
  have hslope := hy_diff.hasDerivAt.tendsto_slope_zero
  have hu0 : ∀ k : ℕ, u k - θ = ((k : ℝ) + 1)⁻¹ := fun k ↦ by dsimp [u]; ring
  have hv0 : ∀ k : ℕ, v k - θ = -((k : ℝ) + 1)⁻¹ := fun k ↦ by dsimp [v]; ring
  have hslope_u : Tendsto (fun k : ℕ ↦ ((u k - θ)⁻¹ * (f (u k) y - f θ y))) atTop
      (𝓝 (deriv (fun t ↦ f t y) θ)) := by
    have hdiff_ne : Tendsto (fun k : ℕ ↦ u k - θ) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hinv.congr fun k ↦ (hu0 k).symm)
        (.of_forall fun k ↦ by rw [hu0]; exact ne_of_gt (by positivity))
    simpa [Function.comp_def, smul_eq_mul] using hslope.comp hdiff_ne
  have hslope_v : Tendsto (fun k : ℕ ↦ ((v k - θ)⁻¹ * (f (v k) y - f θ y))) atTop
      (𝓝 (deriv (fun t ↦ f t y) θ)) := by
    have hdiff_ne : Tendsto (fun k : ℕ ↦ v k - θ) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((by simpa using hinv.neg : Tendsto (fun k : ℕ ↦ -((k : ℝ) + 1)⁻¹) atTop (𝓝 0)).congr
          fun k ↦ (hv0 k).symm)
        (.of_forall fun k ↦ by rw [hv0]; exact neg_ne_zero.mpr (ne_of_gt (by positivity)))
    simpa [Function.comp_def, smul_eq_mul] using hslope.comp hdiff_ne
  have hnonneg : 0 ≤ deriv (fun t ↦ f t y) θ := by
    refine ge_of_tendsto hslope_u (eventually_atTop.mpr ⟨Ku, fun k hk ↦ ?_⟩)
    rw [hy0, sub_zero]
    have hpos : 0 ≤ u k - θ := by
      rw [hu0 k]
      positivity
    exact mul_nonneg (inv_nonneg.mpr hpos) (hfu k hk)
  have hnonpos : deriv (fun t ↦ f t y) θ ≤ 0 := by
    refine le_of_tendsto hslope_v (eventually_atTop.mpr ⟨Kv, fun k hk ↦ ?_⟩)
    rw [hy0, sub_zero]
    have hneg : v k - θ ≤ 0 := by
      rw [hv0 k, neg_nonpos]
      positivity
    exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr hneg) (hfv k hk)
  exact le_antisymm hnonpos hnonneg

/-- **Product Regularity for I.I.D. Samples**: for `n ≥ 1` and a `SigmaFinite` dominating
measure `ν`, `n`-fold i.i.d. sampling from a `RegularDensityModel` is again a
`RegularDensityModel` with Fisher information `n * I(θ)`. -/
theorem regularDensityModel_pi {X : Type*} [MeasurableSpace X]
    {P : ℝ → Measure X} {ν : Measure X} [SigmaFinite ν] {f : ℝ → X → ℝ} {θ : ℝ}
    (hreg : RegularDensityModel P ν f θ) {n : ℕ} (hn : 1 ≤ n) :
    RegularDensityModel (fun t ↦ Measure.pi fun _ : Fin n ↦ P t)
      (Measure.pi fun _ : Fin n ↦ ν) (likelihoodProd f) θ := by
  have hprob_nhds : ∀ᶠ t in 𝓝 θ, IsProbabilityMeasure (Measure.pi fun _ : Fin n ↦ P t) := by
    filter_upwards [hreg.prob] with t ht
    exact Measure.pi.instIsProbabilityMeasure (μ := fun _ : Fin n ↦ P t)
  have hdens_nhds : ∀ᶠ t in 𝓝 θ, TauCeti.HasDensity (Measure.pi fun _ : Fin n ↦ P t)
      (Measure.pi fun _ : Fin n ↦ ν) (likelihoodProd f t) := by
    filter_upwards [hreg.hasDensity] with t ht
    exact hasDensity_pi_likelihoodProd (θ := t) (fun _ ↦ ht)
  have hqmp : ∀ i : Fin n,
      QuasiMeasurePreserving (Function.eval i) (Measure.pi fun _ : Fin n ↦ ν) ν := by
    intro i
    refine ⟨(measurable_pi_apply i).aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hνs ↦ ?_⟩
    rw [Measure.map_apply (measurable_pi_apply i) hs]
    have hpre : Function.eval i ⁻¹' s =
        Set.pi Set.univ (Function.update (fun _ : Fin n ↦ (Set.univ : Set X)) i s) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_univ_pi]
      constructor
      · intro hx j
        by_cases hj : j = i
        · subst hj; simpa
        · simp [Function.update, hj]
      · intro hx
        simpa using hx i
    rw [hpre, Measure.pi_pi]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp [hνs]
  have hae_diff_pi : ∀ᵐ x ∂Measure.pi fun _ : Fin n ↦ ν,
      DifferentiableAt ℝ (fun t ↦ likelihoodProd f t x) θ := by
    have hae_coord : ∀ᵐ x ∂Measure.pi fun _ : Fin n ↦ ν,
        ∀ i : Fin n, DifferentiableAt ℝ (fun t ↦ f t (x i)) θ :=
      ae_all_iff.mpr fun i ↦ QuasiMeasurePreserving.ae (hqmp i) hreg.ae_differentiableAt
    filter_upwards [hae_coord] with x hx
    exact (HasDerivAt.fun_finsetProd fun i _ ↦ (hx i).hasDerivAt).differentiableAt
  have hderiv_pi :
      HasDerivAt (fun t ↦ ∫ x, likelihoodProd f t x ∂Measure.pi fun _ : Fin n ↦ ν)
        (∫ x, deriv (fun t ↦ likelihoodProd f t x) θ ∂Measure.pi fun _ : Fin n ↦ ν) θ := by
    have hconst : (fun t ↦ ∫ x, likelihoodProd f t x ∂Measure.pi fun _ : Fin n ↦ ν) =ᶠ[𝓝 θ]
        fun _ ↦ (1 : ℝ) := by
      filter_upwards [hprob_nhds, hdens_nhds] with t hpt hdt
      exact hdt.integral_eq_one
    have h0_deriv : HasDerivAt
        (fun t ↦ ∫ x, likelihoodProd f t x ∂Measure.pi fun _ : Fin n ↦ ν) 0 θ :=
      (hasDerivAt_const θ (1 : ℝ)).congr_of_eventuallyEq hconst
    have hdensθ : TauCeti.HasDensity (P θ) ν (f θ) := hreg.hasDensity.self_of_nhds
    have hprobθ : IsProbabilityMeasure (P θ) := hreg.prob.self_of_nhds
    have hmem_s : MemLp (scoreFunction f θ) 2 (P θ) := memLp_scoreFunction hreg
    have hint_s : Integrable (scoreFunction f θ) (P θ) := hmem_s.integrable one_le_two
    have hint_prod : Integrable (fun y ↦ f θ y * scoreFunction f θ y) ν := by
      simpa only [smul_eq_mul] using hdensθ.integrable_iff.mp hint_s
    have hae_df : (fun y ↦ deriv (fun t ↦ f t y) θ) =ᵐ[ν]
        fun y ↦ f θ y * scoreFunction f θ y := by
      filter_upwards [hreg.ae_differentiableAt, hdensθ.ae_nonneg,
        ae_deriv_eq_zero_of_eq_zero hreg] with y hy_diff hy_nn hy0
      rcases eq_or_lt_of_le hy_nn with hy_eq | hy_pos
      · have h0 : f θ y = 0 := hy_eq.symm
        simp [h0, hy0 h0]
      · have hsc : scoreFunction f θ y = deriv (fun t ↦ f t y) θ / f θ y := by
          rw [scoreFunction, TauCeti.likelihoodScore_def]
          exact (hy_diff.hasDerivAt.log hy_pos.ne').deriv
        rw [hsc, mul_div_cancel₀ _ hy_pos.ne']
    have hint_df : Integrable (fun y ↦ deriv (fun t ↦ f t y) θ) ν :=
      hint_prod.congr hae_df.symm
    have hconst_1d : (fun t ↦ ∫ y, f t y ∂ν) =ᶠ[𝓝 θ] fun _ ↦ (1 : ℝ) := by
      filter_upwards [hreg.prob, hreg.hasDensity] with t hpt hdt
      exact hdt.integral_eq_one
    have h0_1d : HasDerivAt (fun t ↦ ∫ y, f t y ∂ν) 0 θ :=
      (hasDerivAt_const θ (1 : ℝ)).congr_of_eventuallyEq hconst_1d
    have hint_df_zero : ∫ y, deriv (fun t ↦ f t y) θ ∂ν = 0 :=
      hreg.hasDerivAt_integral.unique h0_1d
    let g_mat : Fin n → Fin n → X → ℝ :=
      fun i j y ↦ if j = i then deriv (fun t ↦ f t y) θ else f θ y
    have hg_int : ∀ i j : Fin n, Integrable (g_mat i j) ν := fun i j ↦ by
      by_cases hji : j = i
      · simpa only [g_mat, hji, ↓reduceIte] using hint_df
      · simpa only [g_mat, hji, ↓reduceIte] using hdensθ.integrable
    have hsum_zero : ∫ x : Fin n → X, (∑ i : Fin n, ∏ j : Fin n, g_mat i j (x j))
        ∂(Measure.pi fun _ : Fin n ↦ ν) = 0 := by
      have hterm_zero : ∀ i : Fin n,
          ∫ x : Fin n → X, (∏ j : Fin n, g_mat i j (x j))
            ∂(Measure.pi fun _ : Fin n ↦ ν) = 0 := fun i ↦ by
        rw [integral_fintype_prod_eq_prod]
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        simp only [g_mat, ↓reduceIte, hint_df_zero]
      rw [integral_finsetSum Finset.univ fun i _ ↦ Integrable.fintype_prod (hg_int i)]
      exact Finset.sum_eq_zero fun i _ ↦ hterm_zero i
    have hae_prod_deriv : (fun x : Fin n → X ↦ deriv (fun t ↦ likelihoodProd f t x) θ) =ᵐ[
        Measure.pi fun _ : Fin n ↦ ν]
        fun x ↦ ∑ i : Fin n, ∏ j : Fin n, g_mat i j (x j) := by
      have hae_coord : ∀ᵐ x ∂Measure.pi fun _ : Fin n ↦ ν,
          ∀ i : Fin n, DifferentiableAt ℝ (fun t ↦ f t (x i)) θ :=
        ae_all_iff.mpr fun i ↦ QuasiMeasurePreserving.ae (hqmp i) hreg.ae_differentiableAt
      filter_upwards [hae_coord] with x hx
      have hpd := HasDerivAt.fun_finsetProd (u := Finset.univ) fun i _ ↦ (hx i).hasDerivAt
      change deriv (fun t ↦ ∏ i : Fin n, f t (x i)) θ = _
      rw [hpd.deriv]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ g_mat i j (x j)) (Finset.mem_univ i)]
      simp only [smul_eq_mul, mul_comm (∏ j ∈ Finset.univ.erase i, f θ (x j))]
      congr 1
      · simp [g_mat]
      · refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hne : j ≠ i := (Finset.mem_erase.mp hj).left
        simp [g_mat, hne]
    have hpi_zero : ∫ x : Fin n → X, deriv (fun t ↦ likelihoodProd f t x) θ
        ∂(Measure.pi fun _ : Fin n ↦ ν) = 0 :=
      (integral_congr_ae hae_prod_deriv).trans hsum_zero
    rwa [hpi_zero]
  refine ⟨hprob_nhds, hdens_nhds, hae_diff_pi, hderiv_pi, ?_⟩
  have hI_pos := hreg.fisherInformation_pos
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hn)
  have h_eq := fisherInfo_iIndep_add_fin n hreg
  rw [sampleFisherInfo] at h_eq
  exact h_eq.symm ▸ mul_pos hn_pos hI_pos

/-- **Asymptotic Relative Efficiency Bound via Cramér–Rao** (Wasserman, Theorem 9.23):
if a regular estimator sequence `U_n` for i.i.d. draws from `RegularDensityModel P ν f θ` is
eventually locally unbiased and satisfies `(n : ℝ) * Var(U_n) → σSq > 0`, then
`I(θ)⁻¹ ≤ σSq` and `ARE = I(θ)⁻¹ / σSq ≤ 1`. -/
theorem are_le_one_of_cramer_rao {X : Type*} [MeasurableSpace X]
    {P : ℝ → Measure X} {ν : Measure X} [SigmaFinite ν] {f : ℝ → X → ℝ} {θ σSq : ℝ}
    (hreg : RegularDensityModel P ν f θ) (hσ : 0 < σSq)
    {U : ∀ n, (Fin n → X) → ℝ}
    (hU2 : ∀ᶠ n in atTop, MemLp (U n) 2 (Measure.pi fun _ : Fin n ↦ P θ))
    (hunb : ∀ᶠ n in atTop, ∀ᶠ t in 𝓝 θ, ∫ x, U n x ∂(Measure.pi fun _ : Fin n ↦ P t) = t)
    (hU' : ∀ᶠ n in atTop, HasDerivAt
      (fun t ↦ ∫ x, U n x * likelihoodProd f t x ∂(Measure.pi fun _ : Fin n ↦ ν))
      (∫ x, U n x * deriv (fun t ↦ likelihoodProd f t x) θ ∂(Measure.pi fun _ : Fin n ↦ ν)) θ)
    (hvar_lim : Tendsto (fun n : ℕ ↦
      (n : ℝ) * Var[U n; Measure.pi fun _ : Fin n ↦ P θ]) atTop (𝓝 σSq)) :
    (TauCeti.fisherInformation P f θ)⁻¹ ≤ σSq ∧
      asymptoticRelativeEfficiency (TauCeti.fisherInformation P f θ)⁻¹ σSq ≤ 1 := by
  have hbound : ∀ᶠ (n : ℕ) in atTop,
      (TauCeti.fisherInformation P f θ)⁻¹ ≤
        (n : ℝ) * Var[U n; Measure.pi fun _ : Fin n ↦ P θ] := by
    filter_upwards [eventually_ge_atTop (1 : ℕ), hU2, hunb, hU'] with n hn hnU2 hnunb hnU'
    have hreg_pi := regularDensityModel_pi hreg hn
    have hcr := cramer_rao_unbiased hreg_pi hnU2 hnunb hnU'
    have hI_pi : TauCeti.fisherInformation (fun t ↦ Measure.pi fun _ : Fin n ↦ P t)
        (likelihoodProd f) θ = (n : ℝ) * TauCeti.fisherInformation P f θ :=
      fisherInfo_iIndep_add_fin n hreg
    rw [hI_pi] at hcr
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hn)
    calc (TauCeti.fisherInformation P f θ)⁻¹
        = (n : ℝ) * ((n : ℝ) * TauCeti.fisherInformation P f θ)⁻¹ := by
          field_simp [hn_pos.ne', hreg.fisherInformation_pos.ne']
      _ ≤ (n : ℝ) * Var[U n; Measure.pi fun _ : Fin n ↦ P θ] :=
          mul_le_mul_of_nonneg_left hcr hn_pos.le
  have hle : (TauCeti.fisherInformation P f θ)⁻¹ ≤ σSq :=
    ge_of_tendsto hvar_lim hbound
  exact ⟨hle, are_le_one_of_le hσ hle⟩

/-- **Finite-Sample Cramér–Rao Variance Optimality** (Wasserman, §9.7–9.8):
if an unbiased estimator `W` achieves the Cramér–Rao lower bound `Var[W; P θ] = I(θ)⁻¹`, then
it has variance at most that of every locally unbiased square-integrable estimator satisfying
differentiation under the integral sign. -/
theorem cramer_rao_variance_le_of_eq_inv_fisherInfo {X : Type*} [MeasurableSpace X]
    {P : ℝ → Measure X} {μ : Measure X} {f : ℝ → X → ℝ} {θ : ℝ}
    (hreg : RegularDensityModel P μ f θ) {W V : X → ℝ}
    (hW_eq : Var[W; P θ] = (TauCeti.fisherInformation P f θ)⁻¹)
    (hV2 : MemLp V 2 (P θ)) (hV_unb : ∀ᶠ t in 𝓝 θ, ∫ x, V x ∂P t = t)
    (hV' : HasDerivAt (fun t ↦ ∫ x, V x * f t x ∂μ)
      (∫ x, V x * deriv (fun t ↦ f t x) θ ∂μ) θ) :
    Var[W; P θ] ≤ Var[V; P θ] :=
  hW_eq ▸ cramer_rao_unbiased hreg hV2 hV_unb hV'

/-- **Cramér–Rao Attainment Implies UMVU** (Wasserman, §9.7–9.8):
if an unbiased `L²` estimator `W` of `θ` achieves `Var[W; P θ] = I(θ)⁻¹` across a family of
`RegularDensityModel`s in which all `L²`-unbiased competitors satisfy differentiation under the
integral sign, then `W` is uniformly minimum variance unbiased
(`TauCeti.IsMinimumVarianceUnbiasedEstimator`). -/
theorem cramer_rao_isMinimumVarianceUnbiasedEstimator {X : Type*} [MeasurableSpace X]
    {P : ℝ → Measure X} {μ : Measure X} {f : ℝ → X → ℝ}
    (hreg : ∀ θ, RegularDensityModel P μ f θ) {W : X → ℝ}
    (hW_unb : TauCeti.IsUnbiasedEstimator P W id) (hW2 : ∀ θ, MemLp W 2 (P θ))
    (hW_eq : ∀ θ, Var[W; P θ] = (TauCeti.fisherInformation P f θ)⁻¹)
    (hdiff : ∀ V, TauCeti.IsUnbiasedEstimator P V id → (∀ θ, MemLp V 2 (P θ)) → ∀ θ,
      HasDerivAt (fun t ↦ ∫ x, V x * f t x ∂μ) (∫ x, V x * deriv (fun t ↦ f t x) θ ∂μ) θ) :
    TauCeti.IsMinimumVarianceUnbiasedEstimator P W id :=
  TauCeti.IsMinimumVarianceUnbiasedEstimator.mk hW_unb hW2 fun V hV_unb hV2 θ ↦
    cramer_rao_variance_le_of_eq_inv_fisherInfo (hreg θ) (hW_eq θ) (hV2 θ)
      (Eventually.of_forall fun t ↦ hV_unb.integral_eq t) (hdiff V hV_unb hV2 θ)

/-- **Univariate Delta Method for the MLE** (Wasserman, Theorem 9.24):
if `√n (θ_hat n - θ₀) →ᵈ N(0, I(θ₀)⁻¹)` and `g` is differentiable at `θ₀` with derivative `g'`,
then `√n (g(θ_hat n) - g(θ₀)) →ᵈ N(0, (g')² / I(θ₀))`. -/
theorem mle_delta_method {Ω Ω' Ω'' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace Ω''] {μ : Measure Ω} {μ' : Measure Ω'} {μ'' : Measure Ω''}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] [IsProbabilityMeasure μ'']
    {α : Type*} [MeasurableSpace α] {P : ℝ → Measure α} {f : ℝ → α → ℝ} {θ₀ : ℝ}
    {θ_hat : ℕ → Ω → ℝ} {Z : Ω' → ℝ} {W : Ω'' → ℝ} {g : ℝ → ℝ} {g' : ℝ}
    (hZ : HasLaw Z (gaussianReal 0 (TauCeti.fisherInformation P f θ₀)⁻¹.toNNReal) μ')
    (hW : HasLaw W (gaussianReal 0
      (NNReal.mk (g' ^ 2) (sq_nonneg _) * (TauCeti.fisherInformation P f θ₀)⁻¹.toNNReal)) μ'')
    (hnorm : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * (θ_hat n ω - θ₀)) atTop Z
      (fun _ ↦ μ) μ')
    (hg : HasDerivAt g g' θ₀) (hgθ : ∀ n, AEMeasurable (fun ω ↦ g (θ_hat n ω)) μ) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * (g (θ_hat n ω) - g θ₀)) atTop W
      (fun _ ↦ μ) μ'' :=
  Ch05.delta_method_gaussianReal hZ hW hnorm hg hgθ

/-- **Multiparameter Score Vector** (Wasserman, §9.10):
`∇_θ log f(x; θ)` in `EuclideanSpace ℝ (Fin p)`. -/
noncomputable def vecScore {p : ℕ} {α : Type*}
    (f : EuclideanSpace ℝ (Fin p) → α → ℝ) (θ : EuclideanSpace ℝ (Fin p)) (x : α) :
    EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 fun i : Fin p ↦
    fderiv ℝ (fun t ↦ Real.log (f t x)) θ (EuclideanSpace.single i 1)

/-- **Fisher Information Matrix** (Wasserman, Definition 9.25):
`I(θ)_{ij} = 𝔼_θ[(∂/∂θ_i log f(X; θ)) (∂/∂θ_j log f(X; θ))]`. -/
noncomputable def fisherInfoMatrix {p : ℕ} {α : Type*} [MeasurableSpace α]
    (P : EuclideanSpace ℝ (Fin p) → Measure α)
    (f : EuclideanSpace ℝ (Fin p) → α → ℝ) (θ : EuclideanSpace ℝ (Fin p)) :
    Matrix (Fin p) (Fin p) ℝ :=
  TauCeti.fisherInformationMatrix (fun i x ↦ (vecScore f θ x) i) (P θ)

theorem fisherInfoMatrix_posSemidef {p : ℕ} {α : Type*} [MeasurableSpace α]
    {P : EuclideanSpace ℝ (Fin p) → Measure α}
    {f : EuclideanSpace ℝ (Fin p) → α → ℝ} {θ : EuclideanSpace ℝ (Fin p)}
    (hmem : MemLp (vecScore f θ) 2 (P θ)) :
    (fisherInfoMatrix P f θ).PosSemidef := by
  have hcomp : ∀ i : Fin p, MemLp (fun x ↦ (vecScore f θ x) i) 2 (P θ) := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hmem
  exact TauCeti.posSemidef_fisherInformationMatrix hcomp

theorem fisherInfoMatrix_eq_covMatrix_map {p : ℕ} {α : Type*} [MeasurableSpace α]
    {P : EuclideanSpace ℝ (Fin p) → Measure α} {f : EuclideanSpace ℝ (Fin p) → α → ℝ}
    {θ : EuclideanSpace ℝ (Fin p)} [IsProbabilityMeasure (P θ)]
    (hmem : MemLp (vecScore f θ) 2 (P θ))
    (hzero : ∫ x, vecScore f θ x ∂P θ = 0) :
    TauCeti.covMatrix ((P θ).map (vecScore f θ)) = fisherInfoMatrix P f θ := by
  have hae : AEMeasurable (vecScore f θ) (P θ) := hmem.aestronglyMeasurable.aemeasurable
  have hmean : ∀ i : Fin p, ∫ y, y i ∂((P θ).map (vecScore f θ)) = 0 := fun i ↦ by
    have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin p) ↦ y i) := by fun_prop
    rw [integral_map hae hcont.aestronglyMeasurable]
    have hcomm := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm
      (hmem.integrable one_le_two)
    change ∫ x, (vecScore f θ x) i ∂P θ = (∫ x, vecScore f θ x ∂P θ) i at hcomm
    rw [hcomm, hzero]
    rfl
  ext i j
  dsimp only [fisherInfoMatrix]
  rw [TauCeti.covMatrix_apply, TauCeti.fisherInformationMatrix_apply]
  unfold ProbabilityTheory.covariance
  simp only [hmean i, hmean j, sub_zero]
  have hcont_prod : Continuous (fun y : EuclideanSpace ℝ (Fin p) ↦ y i * y j) := by fun_prop
  rw [integral_map hae hcont_prod.aestronglyMeasurable]

/-- **Multivariate Score Central Limit Theorem** (Wasserman, Theorem 9.27 ingredient):
for i.i.d. draws `X_i ~ P θ₀`, `√n (n⁻¹ ∑_{i < n} s(X_i; θ₀)) →ᵈ N(0, I(θ₀))`. -/
theorem score_vec_central_limit_theorem {Ω Ω' α : Type*} {p : ℕ}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace α]
    {μ : Measure Ω} {μ' : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    {P : EuclideanSpace ℝ (Fin p) → Measure α}
    {f : EuclideanSpace ℝ (Fin p) → α → ℝ} {θ₀ : EuclideanSpace ℝ (Fin p)}
    (hmem : MemLp (vecScore f θ₀) 2 (P θ₀))
    (hzero : ∫ x, vecScore f θ₀ x ∂P θ₀ = 0)
    {X : ℕ → Ω → α} (hindep : iIndepFun X μ) (hX : ∀ i, HasLaw (X i) (P θ₀) μ)
    {Z : Ω' → EuclideanSpace ℝ (Fin p)}
    (hZ : HasLaw Z (multivariateGaussian 0 (fisherInfoMatrix P f θ₀)) μ') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) • ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, vecScore f θ₀ (X i ω)))
      atTop Z (fun _ ↦ μ) μ' := by
  have : IsProbabilityMeasure (P θ₀) := by
    rw [← (hX 0).map_eq]
    exact (Measure.isProbabilityMeasure_map_iff (hX 0).aemeasurable).mpr inferInstance
  let V : ℕ → Ω → EuclideanSpace ℝ (Fin p) := fun i ω ↦ vecScore f θ₀ (X i ω)
  have hsm : ∀ i, AEMeasurable (vecScore f θ₀) (μ.map (X i)) := fun i ↦ by
    rw [(hX i).map_eq]
    exact hmem.aestronglyMeasurable.aemeasurable
  have hV_mem : MemLp (V 0) 2 μ := by
    have hm := hmem
    rw [← (hX 0).map_eq] at hm
    exact (memLp_map_measure_iff hm.aestronglyMeasurable (hX 0).aemeasurable).mp hm
  have hV_indep : iIndepFun V μ :=
    hindep.comp₀ (fun _ ↦ vecScore f θ₀) (fun i ↦ (hX i).aemeasurable) hsm
  have hV_ident : ∀ i, IdentDistrib (V i) (V 0) μ μ := fun i ↦
    ⟨(hsm i).comp_aemeasurable (hX i).aemeasurable,
      (hsm 0).comp_aemeasurable (hX 0).aemeasurable, by
      change Measure.map (vecScore f θ₀ ∘ X i) μ = Measure.map (vecScore f θ₀ ∘ X 0) μ
      rw [← AEMeasurable.map_map_of_aemeasurable (hsm i) (hX i).aemeasurable,
        ← AEMeasurable.map_map_of_aemeasurable (hsm 0) (hX 0).aemeasurable,
        (hX i).map_eq, (hX 0).map_eq]⟩
  have hV_map : μ.map (V 0) = (P θ₀).map (vecScore f θ₀) := by
    change Measure.map (vecScore f θ₀ ∘ X 0) μ = (P θ₀).map (vecScore f θ₀)
    rw [← (hX 0).map_eq]
    exact (AEMeasurable.map_map_of_aemeasurable (hsm 0) (hX 0).aemeasurable).symm
  have hV_mean : μ[V 0] = 0 := by
    change ∫ ω, vecScore f θ₀ (X 0 ω) ∂μ = 0
    rw [← integral_map (hX 0).aemeasurable
      (by rw [(hX 0).map_eq]; exact hmem.aestronglyMeasurable),
      (hX 0).map_eq, hzero]
  have hcov_eq : TauCeti.covMatrix (μ.map (V 0)) = fisherInfoMatrix P f θ₀ := by
    rw [hV_map]
    exact fisherInfoMatrix_eq_covMatrix_map hmem hzero
  have hZ' : HasLaw Z (multivariateGaussian 0 (TauCeti.covMatrix (μ.map (V 0)))) μ' := by
    rwa [hcov_eq]
  have hclt := Ch05.multivariate_central_limit_theorem hV_mem hV_indep hV_ident hZ'
  refine hclt.congr (fun n ↦ .of_forall fun ω ↦ ?_) EventuallyEq.rfl
  dsimp only [V]
  rw [hV_mean, sub_zero]

/-- **Asymptotic Normality of the Multiparameter MLE** (Wasserman, Theorem 9.27):
under positive-definite Fisher information matrix `I(θ₀)`, observed Hessian average `H_n →ᵖ I(θ₀)`,
and Taylor score expansion `H_n (√n (θ_hat n - θ₀)) = √n (n⁻¹ ∑ s(X_i; θ₀)) + o_p(1)`, we have
`√n (θ_hat n - θ₀) →ᵈ N(0, I(θ₀)⁻¹)`. -/
theorem mle_multiparameter_asymptotically_normal {Ω Ω' α : Type*} {p : ℕ}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace α]
    {μ : Measure Ω} {μ' : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    {P : EuclideanSpace ℝ (Fin p) → Measure α}
    {f : EuclideanSpace ℝ (Fin p) → α → ℝ} {θ₀ : EuclideanSpace ℝ (Fin p)}
    (hI₀ : (fisherInfoMatrix P f θ₀).PosDef)
    (hmem : MemLp (vecScore f θ₀) 2 (P θ₀))
    (hzero : ∫ x, vecScore f θ₀ x ∂P θ₀ = 0)
    {X : ℕ → Ω → α} (hindep : iIndepFun X μ) (hX : ∀ i, HasLaw (X i) (P θ₀) μ)
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    {H_n : ℕ → Ω → Matrix (Fin p) (Fin p) ℝ}
    (hθ_meas : ∀ n, AEMeasurable (θ_hat n) μ)
    (hH_meas : ∀ i j n, AEMeasurable (fun ω ↦ H_n n ω i j) μ)
    (hH_prob : ∀ i j, TendstoInMeasure μ (fun n ω ↦ H_n n ω i j) atTop
      (fun _ ↦ fisherInfoMatrix P f θ₀ i j))
    (h_taylor : IsLittleOP μ
      (fun (n : ℕ) ω ↦
        (H_n n ω).toEuclideanLin (√(n : ℝ) • (θ_hat n ω - θ₀)) -
          √(n : ℝ) • ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, vecScore f θ₀ (X i ω)))
      atTop (fun _ ↦ 1))
    {W : Ω' → EuclideanSpace ℝ (Fin p)}
    (hW : HasLaw W (multivariateGaussian 0 (fisherInfoMatrix P f θ₀)⁻¹) μ') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (θ_hat n ω - θ₀)) atTop W
      (fun _ ↦ μ) μ' := by
  let I₀ : Matrix (Fin p) (Fin p) ℝ := fisherInfoMatrix P f θ₀
  have hI₀_psd : I₀.PosSemidef := hI₀.posSemidef
  have hI₀_det_pos : 0 < I₀.det := hI₀.det_pos
  have hI₀_det_ne : I₀.det ≠ 0 := hI₀_det_pos.ne'
  let V_n : ℕ → Ω → EuclideanSpace ℝ (Fin p) := fun n ω ↦
    √(n : ℝ) • ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, vecScore f θ₀ (X i ω))
  let U_n : ℕ → Ω → EuclideanSpace ℝ (Fin p) := fun n ω ↦
    (H_n n ω).toEuclideanLin (√(n : ℝ) • (θ_hat n ω - θ₀))
  have hV_clt := score_vec_central_limit_theorem hmem hzero hindep hX
    (Z := (id : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)))
    (μ' := multivariateGaussian 0 I₀) ⟨aemeasurable_id, Measure.map_id⟩
  have hU_meas : ∀ n, AEMeasurable (U_n n) μ := fun n ↦ by
    have hU_eq : U_n n = fun ω ↦ WithLp.toLp 2 fun i : Fin p ↦
        ∑ j : Fin p, H_n n ω i j * (√(n : ℝ) * (θ_hat n ω j - θ₀ j)) := by
      ext ω i
      have hlhs : U_n n ω i =
          √(n : ℝ) * (∑ j : Fin p, H_n n ω i j * θ_hat n ω j -
            ∑ j : Fin p, H_n n ω i j * θ₀ j) := by
        simp [U_n, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
      rw [hlhs, ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hU_eq]
    refine (PiLp.continuous_toLp 2 (fun _ : Fin p ↦ ℝ)).measurable.comp_aemeasurable
      (aemeasurable_pi_iff.mpr fun i ↦ Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦ ?_)
    have hj : AEMeasurable (fun ω ↦ θ_hat n ω j) μ :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp_aemeasurable (hθ_meas n)
    exact (hH_meas i j n).mul (((hj.sub_const (θ₀ j)).const_mul √(n : ℝ)))
  have hU_dist : TendstoInDistribution U_n atTop
      (id : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
      (fun _ ↦ μ) (multivariateGaussian 0 I₀) :=
    tendstoInDistribution_of_tendstoInMeasure_sub U_n id hV_clt
      (isLittleOP_one_iff_tendstoInMeasure.mp h_taylor) hU_meas
  let H_fn : ℕ → Ω → (Fin p → Fin p → ℝ) := fun n ω i j ↦ H_n n ω i j
  let A₀ : Fin p → Fin p → ℝ := fun i j ↦ I₀ i j
  have hH_fn_meas : ∀ n, AEMeasurable (H_fn n) μ := fun n ↦
    aemeasurable_pi_iff.mpr fun i ↦ aemeasurable_pi_iff.mpr fun j ↦ hH_meas i j n
  have hH_fn_prob : TendstoInMeasure μ H_fn atTop (fun _ ↦ A₀) := by
    rw [tendstoInMeasure_iff_dist]
    intro ε hε
    have h_uni : Tendsto (fun n ↦ ∑ i : Fin p, ∑ j : Fin p,
        μ {ω | ε ≤ dist (H_n n ω i j) (I₀ i j)}) atTop (𝓝 0) := by
      have h0 : (∑ _i : Fin p, ∑ _j : Fin p, (0 : ENNReal)) = 0 := by simp
      rw [← h0]
      exact tendsto_finsetSum Finset.univ fun i _ ↦
        tendsto_finsetSum Finset.univ fun j _ ↦ (tendstoInMeasure_iff_dist.mp (hH_prob i j)) ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_uni
      (fun _ ↦ bot_le) fun n ↦ ?_
    have hsub : {ω | ε ≤ dist (H_fn n ω) A₀} ⊆
        ⋃ i : Fin p, ⋃ j : Fin p, {ω | ε ≤ dist (H_n n ω i j) (I₀ i j)} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at hω ⊢
      by_contra! hlt
      have hdist : dist (H_fn n ω) A₀ < ε :=
        (dist_pi_lt_iff hε).mpr fun i ↦ (dist_pi_lt_iff hε).mpr fun j ↦ hlt i j
      exact hω.not_gt hdist
    exact (measure_mono hsub).trans (le_trans (measure_iUnion_fintype_le μ _)
      (Finset.sum_le_sum fun i _ ↦ measure_iUnion_fintype_le μ _))
  let δ : ℝ := |I₀.det| / 2
  have hδ : 0 < δ := half_pos (abs_pos.mpr hI₀_det_ne)
  let safeInv : ℝ → ℝ := fun x ↦ x / max (x ^ 2) (δ ^ 2)
  have hsafeInv_cont : Continuous safeInv := by
    refine continuous_id.div ((continuous_id.pow 2).max continuous_const) fun x ↦ ?_
    exact ne_of_gt (lt_of_lt_of_le (sq_pos_of_pos hδ) (le_max_right _ _))
  have hsafeInv_eq : ∀ x : ℝ, δ ≤ |x| → safeInv x = x⁻¹ := fun x hx ↦ by
    have hsq : δ ^ 2 ≤ x ^ 2 := by
      rw [← sq_abs x]
      exact pow_le_pow_left₀ hδ.le hx 2
    have hx_ne : x ≠ 0 := by
      intro hx0
      rw [hx0, abs_zero] at hx
      exact hδ.not_ge hx
    simp only [safeInv, max_eq_left hsq]
    field_simp [hx_ne]
  let M_inv : (Fin p → Fin p → ℝ) → Matrix (Fin p) (Fin p) ℝ := fun A ↦
    safeInv (Matrix.of A).det • (Matrix.of A).adjugate
  let Φ : EuclideanSpace ℝ (Fin p) × (Fin p → Fin p → ℝ) → EuclideanSpace ℝ (Fin p) :=
    fun pA ↦ WithLp.toLp 2 fun i : Fin p ↦
      ∑ j : Fin p, M_inv pA.2 i j * pA.1 j
  have hΦ_eq : ∀ u A, Φ (u, A) = (M_inv A).toEuclideanLin u := fun u A ↦ by
    ext i
    simp [Φ, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
  have hΦ_cont : Continuous Φ := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin p ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
    refine continuous_finsetSum Finset.univ fun j _ ↦ Continuous.mul ?_ ?_
    · have hdet_cont : Continuous fun A : Fin p → Fin p → ℝ ↦ (Matrix.of A).det :=
        Continuous.matrix_det continuous_id
      have hadj_cont : Continuous fun A : Fin p → Fin p → ℝ ↦ (Matrix.of A).adjugate i j :=
        (continuous_apply j).comp ((continuous_apply i).comp
          (Continuous.matrix_adjugate continuous_id))
      exact ((hsafeInv_cont.comp hdet_cont).comp continuous_snd).mul
        (hadj_cont.comp continuous_snd)
    · exact (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_fst
  have hSlutsky := hU_dist.continuous_comp_prodMk_of_tendstoInMeasure_const
    hΦ_cont hH_fn_prob hH_fn_meas
  have hM_inv0 : M_inv A₀ = I₀⁻¹ := by
    have hδ0 : δ ≤ |I₀.det| := by
      have hpos : 0 < |I₀.det| := abs_pos.mpr hI₀_det_ne
      dsimp only [δ]
      linarith
    simp only [M_inv]
    change safeInv I₀.det • I₀.adjugate = I₀⁻¹
    rw [hsafeInv_eq I₀.det hδ0, Matrix.inv_def, Ring.inverse_eq_inv']
  have hcov_inv : I₀⁻¹ * I₀ * (I₀⁻¹)ᵀ = I₀⁻¹ := by
    have hsymm : I₀ᵀ = I₀ := hI₀_psd.isHermitian.isSymm
    have hunit : IsUnit I₀.det := isUnit_iff_ne_zero.mpr hI₀_det_ne
    rw [Matrix.transpose_nonsing_inv, hsymm, Matrix.nonsing_inv_mul I₀ hunit, Matrix.one_mul]
  have h_law_lim : (multivariateGaussian 0 I₀).map (fun z ↦ Φ (id z, A₀)) = μ'.map W := by
    have hfn : (fun z ↦ Φ (id z, A₀)) = fun z ↦ I₀⁻¹.toEuclideanLin z := by
      ext z i
      rw [hΦ_eq, hM_inv0]
      rfl
    rw [hfn, hW.map_eq]
    have haff := (⟨aemeasurable_id, Measure.map_id⟩ :
      HasLaw (id : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
        (multivariateGaussian 0 I₀) (multivariateGaussian 0 I₀)).affine_multivariateGaussian
      hI₀_psd I₀⁻¹ 0
    simpa [hcov_inv] using haff.map_eq
  have hΦ_W : TendstoInDistribution (fun n ω ↦ Φ (U_n n ω, H_fn n ω)) atTop W
      (fun _ ↦ μ) μ' := by
    refine ⟨hSlutsky.forall_aemeasurable, hW.aemeasurable, ?_⟩
    have h_eq : (⟨(multivariateGaussian 0 I₀).map (fun z ↦ Φ (id z, A₀)),
        inferInstance⟩ : ProbabilityMeasure (EuclideanSpace ℝ (Fin p))) =
        ⟨μ'.map W, inferInstance⟩ := Subtype.ext h_law_lim
    exact h_eq ▸ hSlutsky.tendsto
  have hdet_cont : ContinuousAt (fun A : Fin p → Fin p → ℝ ↦ (Matrix.of A).det) A₀ :=
    (Continuous.matrix_det continuous_id).continuousAt
  obtain ⟨r, hr, hr_det⟩ := Metric.continuousAt_iff.mp hdet_cont δ hδ
  have h_diff_prob : TendstoInMeasure μ
      ((fun (n : ℕ) ω ↦ √(n : ℝ) • (θ_hat n ω - θ₀)) -
        (fun n ω ↦ Φ (U_n n ω, H_fn n ω))) atTop 0 := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendstoInMeasure_iff_dist.mp hH_fn_prob) r hr) (Eventually.of_forall fun _ ↦ bot_le)
      (.of_forall fun n ↦ measure_mono fun ω hω ↦ ?_)
    simp only [Set.mem_ofPred_eq, Pi.sub_apply, Pi.zero_apply, sub_zero] at hω ⊢
    by_contra! hlt
    have hdet_lt : dist (H_n n ω).det I₀.det < δ := hr_det hlt
    have hdet_ge : δ ≤ |(H_n n ω).det| := by
      rw [Real.dist_eq] at hdet_lt
      have htri : |I₀.det| - |(H_n n ω).det| ≤ |I₀.det - (H_n n ω).det| :=
        abs_sub_abs_le_abs_sub _ _
      rw [abs_sub_comm] at htri
      dsimp only [δ] at hdet_lt ⊢
      linarith
    have hM_eq : M_inv (H_fn n ω) = (H_n n ω)⁻¹ := by
      simp only [M_inv, H_fn]
      change safeInv (H_n n ω).det • (H_n n ω).adjugate = (H_n n ω)⁻¹
      rw [hsafeInv_eq (H_n n ω).det hdet_ge, Matrix.inv_def, Ring.inverse_eq_inv']
    have hunit : IsUnit (H_n n ω).det := by
      rw [isUnit_iff_ne_zero]
      intro h0
      rw [h0, abs_zero] at hdet_ge
      exact hδ.not_ge hdet_ge
    have hΦ_rec : Φ (U_n n ω, H_fn n ω) = √(n : ℝ) • (θ_hat n ω - θ₀) := by
      rw [hΦ_eq, hM_eq]
      ext i
      change ((H_n n ω)⁻¹ *ᵥ ((H_n n ω) *ᵥ (√(n : ℝ) • (θ_hat n ω - θ₀)).ofLp)) i =
        (√(n : ℝ) • (θ_hat n ω - θ₀)) i
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
    rw [hΦ_rec, sub_self, norm_zero] at hω
    exact hε.not_ge hω
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ W hΦ_W h_diff_prob fun n ↦ ?_
  exact ((hθ_meas n).sub_const θ₀).const_smul √(n : ℝ)

/-- **Coordinate Marginals of the Multiparameter MLE** (Wasserman, Theorem 9.27):
under `√n (θ_hat n - θ₀) →ᵈ N(0, S)` with `S` positive semidefinite (in particular `S = I(θ₀)⁻¹`),
each coordinate satisfies `√n (θ_hat n j - θ₀ j) →ᵈ N(0, S_{jj})`. -/
theorem mle_multiparameter_marginal_asymptotically_normal {Ω Ω' Ω'' : Type*} {p : ℕ}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace Ω'']
    {μ : Measure Ω} {μ' : Measure Ω'} {μ'' : Measure Ω''}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] [IsProbabilityMeasure μ'']
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {θ₀ : EuclideanSpace ℝ (Fin p)}
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef)
    {W : Ω' → EuclideanSpace ℝ (Fin p)} (hW : HasLaw W (multivariateGaussian 0 S) μ')
    (hnorm : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (θ_hat n ω - θ₀)) atTop W
      (fun _ ↦ μ) μ')
    (j : Fin p) {Z : Ω'' → ℝ} (hZ : HasLaw Z (gaussianReal 0 (S j j).toNNReal) μ'') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * (θ_hat n ω j - θ₀ j)) atTop Z
      (fun _ ↦ μ) μ'' := by
  have hproj_cont : Continuous (fun x : EuclideanSpace ℝ (Fin p) ↦ x j) :=
    (EuclideanSpace.proj j).continuous
  have hcomp := hnorm.continuous_comp hproj_cont
  have hlaw_proj : μ'.map (fun ω ↦ W ω j) = μ''.map Z := by
    change Measure.map ((fun x : EuclideanSpace ℝ (Fin p) ↦ x j) ∘ W) μ' = μ''.map Z
    rw [← AEMeasurable.map_map_of_aemeasurable hproj_cont.measurable.aemeasurable
      hW.aemeasurable, hW.map_eq, hZ.map_eq]
    simpa using (measurePreserving_eval_multivariateGaussian (μ := 0) hS (i := j)).map_eq
  have hcomp' : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * (θ_hat n ω j - θ₀ j))
      atTop (fun ω ↦ W ω j) (fun _ ↦ μ) μ' :=
    hcomp.congr (fun n ↦ .of_forall fun ω ↦ by simp [smul_eq_mul]) EventuallyEq.rfl
  refine ⟨hcomp'.forall_aemeasurable, hZ.aemeasurable, ?_⟩
  have h_eq : (⟨μ'.map (fun ω ↦ W ω j), inferInstance⟩ : ProbabilityMeasure ℝ) =
      ⟨μ''.map Z, inferInstance⟩ := Subtype.ext hlaw_proj
  exact h_eq ▸ hcomp'.tendsto

/-- **Scalar Multiparameter Delta Method for the MLE** (Wasserman, Theorem 9.28):
for scalar `g : ℝ^p → ℝ` differentiable at `θ₀` with gradient `∇g` (`L x = ⟪∇g, x⟫`),
`√n (g(θ_hat n) - g(θ₀)) →ᵈ N(0, ∇gᵀ S ∇g)`. -/
theorem mle_multiparameter_delta_method_real {Ω Ω' Ω'' : Type*} {p : ℕ}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace Ω'']
    {μ : Measure Ω} {μ' : Measure Ω'} {μ'' : Measure Ω''}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] [IsProbabilityMeasure μ'']
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {θ₀ : EuclideanSpace ℝ (Fin p)}
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef)
    {W : Ω' → EuclideanSpace ℝ (Fin p)} (hW : HasLaw W (multivariateGaussian 0 S) μ')
    (hnorm : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (θ_hat n ω - θ₀)) atTop W
      (fun _ ↦ μ) μ')
    {g : EuclideanSpace ℝ (Fin p) → ℝ} {L : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ}
    (hg : HasFDerivAt g L θ₀) (hgθ : ∀ n, AEMeasurable (fun ω ↦ g (θ_hat n ω)) μ)
    {Z : Ω'' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0
      (((fun j : Fin p ↦ L (EuclideanSpace.single j 1)) ⬝ᵥ
        (S *ᵥ fun j : Fin p ↦ L (EuclideanSpace.single j 1)))).toNNReal) μ'') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * (g (θ_hat n ω) - g θ₀)) atTop Z
      (fun _ ↦ μ) μ'' := by
  have ha : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hdelta := Ch05.delta_method ha hnorm hg hgθ
  let grad : Fin p → ℝ := fun j ↦ L (EuclideanSpace.single j 1)
  let J : Matrix (Fin 1) (Fin p) ℝ := Matrix.of fun _ j ↦ grad j
  have hL_eq : ∀ x : EuclideanSpace ℝ (Fin p), L x = (J.toEuclideanLin x) 0 := by
    intro x
    have hx : x = ∑ j : Fin p, x j • EuclideanSpace.single j (1 : ℝ) := by
      ext i
      simp [EuclideanSpace.single, Pi.single_apply]
    conv_lhs => rw [hx, map_sum]
    simp only [map_smul, smul_eq_mul, J, Matrix.toEuclideanLin, grad]
    change ∑ j : Fin p, x j * L (EuclideanSpace.single j 1) =
      ((Matrix.of fun (_ : Fin 1) j ↦ L (EuclideanSpace.single j 1)) *ᵥ x.ofLp) 0
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have haff := hW.affine_multivariateGaussian hS J 0
  have hS_J : (J * S * Jᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hS.mul_mul_conjTranspose_same J
  have hvar_eq : (J * S * Jᵀ) 0 0 = grad ⬝ᵥ (S *ᵥ grad) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, J, Matrix.of_apply, dotProduct, mulVec,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [mul_assoc, ← Finset.mul_sum]
  have hlaw_L : μ'.map (fun ω ↦ L (W ω)) = μ''.map Z := by
    have hfun : (fun ω ↦ L (W ω)) = (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) ∘
        (fun ω ↦ J.toEuclideanLin (W ω) + 0) := by
      ext ω; simp [hL_eq]
    rw [hfun]
    have hcont0 : Continuous (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) :=
      (EuclideanSpace.proj 0).continuous
    rw [← AEMeasurable.map_map_of_aemeasurable hcont0.measurable.aemeasurable
      haff.aemeasurable, haff.map_eq]
    have hm := (measurePreserving_eval_multivariateGaussian
      (μ := J.toEuclideanLin 0 + 0) hS_J (i := 0)).map_eq
    simpa [hvar_eq, hZ.map_eq] using hm
  refine ⟨by simpa [smul_eq_mul] using hdelta.forall_aemeasurable, hZ.aemeasurable, ?_⟩
  have h_eq : (⟨μ'.map (fun ω ↦ L (W ω)), inferInstance⟩ : ProbabilityMeasure ℝ) =
      ⟨μ''.map Z, inferInstance⟩ := Subtype.ext hlaw_L
  simpa [smul_eq_mul] using h_eq ▸ hdelta.tendsto

/-- **Vector Multiparameter Delta Method for the MLE** (Wasserman, Theorem 9.28):
for `g : ℝ^p → ℝ^q` with Jacobian matrix `J` at `θ₀`,
`√n (g(θ_hat n) - g(θ₀)) →ᵈ N(0, J S Jᵀ)`. -/
theorem mle_multiparameter_delta_method {Ω Ω' Ω'' : Type*} {p q : ℕ}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace Ω'']
    {μ : Measure Ω} {μ' : Measure Ω'} {μ'' : Measure Ω''}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] [IsProbabilityMeasure μ'']
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {θ₀ : EuclideanSpace ℝ (Fin p)}
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef)
    {W : Ω' → EuclideanSpace ℝ (Fin p)} (hW : HasLaw W (multivariateGaussian 0 S) μ')
    (hnorm : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (θ_hat n ω - θ₀)) atTop W
      (fun _ ↦ μ) μ')
    {g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q)} {J : Matrix (Fin q) (Fin p) ℝ}
    (hg : HasFDerivAt g J.toEuclideanLin.toContinuousLinearMap θ₀)
    (hgθ : ∀ n, AEMeasurable (fun ω ↦ g (θ_hat n ω)) μ)
    {Z : Ω'' → EuclideanSpace ℝ (Fin q)}
    (hZ : HasLaw Z (multivariateGaussian 0 (J * S * Jᵀ)) μ'') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (g (θ_hat n ω) - g θ₀)) atTop Z
      (fun _ ↦ μ) μ'' := by
  have ha : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hdelta := Ch05.delta_method ha hnorm hg hgθ
  have haff := hW.affine_multivariateGaussian hS J 0
  have hlaw : μ'.map (fun ω ↦ J.toEuclideanLin.toContinuousLinearMap (W ω)) = μ''.map Z := by
    simpa [hZ.map_eq] using haff.map_eq
  refine ⟨hdelta.forall_aemeasurable, hZ.aemeasurable, ?_⟩
  have h_eq : (⟨μ'.map (fun ω ↦ J.toEuclideanLin.toContinuousLinearMap (W ω)),
      inferInstance⟩ : ProbabilityMeasure (EuclideanSpace ℝ (Fin q))) =
      ⟨μ''.map Z, inferInstance⟩ := Subtype.ext hlaw
  exact h_eq ▸ hdelta.tendsto

end MLEAsymptotics

section SufficiencyRaoBlackwellExpFamily

open scoped RealInnerProductSpace

section SufficiencyAndFactorization

/-- **Sufficient Statistic via Conditional Expectation** (Wasserman, Definition 9.32):
`T : X → S` is sufficient for the model `P : Θ → Measure X` if and only if for every
measurable set (equivalently bounded measurable function) there is a single conditional
expectation modulo `σ(T)` that serves simultaneously for every `P θ`. -/
theorem isSufficientStatistic_iff_condExp {Θ X S : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] [Nonempty X] [MeasurableSpace S] {P : Θ → Measure X}
    [∀ θ, IsProbabilityMeasure (P θ)] {T : X → S} (hT : Measurable T) :
    TauCeti.IsSufficientStatistic P T ↔
      ∀ (φ : X → ℝ), Measurable φ → (∃ C : ℝ, ∀ x, |φ x| ≤ C) →
        ∃ ψ : S → ℝ, Measurable ψ ∧ ∀ θ,
          (P θ)[φ | MeasurableSpace.comap T ‹_›] =ᵐ[P θ] ψ ∘ T :=
  TauCeti.isSufficientStatistic_iff_exists_condExp_ae_eq hT

/-- **Kernel Characterization of Sufficiency** (Wasserman, Definition 9.32):
if `T` is sufficient for `{P θ}`, there exists a Markov kernel `κ : Kernel S X` representing
the common conditional distribution of `X` given `T(X)` for every `θ`. -/
theorem isSufficientStatistic_exists_kernel {Θ X S : Type*} [MeasurableSpace X]
    [MeasurableSpace S] {P : Θ → Measure X} {T : X → S}
    (hS : TauCeti.IsSufficientStatistic P T) :
    ∃ κ : Kernel S X, IsMarkovKernel κ ∧
      ∀ θ, (P θ).map (fun x ↦ (T x, x)) = ((P θ).map T) ⊗ₘ κ :=
  hS.exists_kernel

/-- **Minimal Sufficiency of the Likelihood Ratio Map** (Wasserman, Theorems 9.35–9.36):
if `{P θ}` is dominated by `μ` with densities `f θ` and `f θ₀ > 0` `μ`-a.e., then the
likelihood ratio map `x ↦ (θ ↦ f θ x / f θ₀ x)` is a minimal sufficient statistic. -/
theorem likelihoodRatio_isMinimalSufficient {Θ X : Type*} [Countable Θ] [MeasurableSpace X]
    [StandardBorelSpace X] {P : Θ → Measure X} [∀ θ, IsProbabilityMeasure (P θ)]
    {μ : Measure X} [SigmaFinite μ] {f : Θ → X → ℝ}
    (hμ : ∀ θ, TauCeti.HasDensity (P θ) μ (f θ))
    (θ₀ : Θ) (hpos₀ : ∀ᵐ x ∂μ, 0 < f θ₀ x) :
    TauCeti.IsMinimalSufficientStatistic P (fun x θ ↦ f θ x / f θ₀ x) :=
  TauCeti.isMinimalSufficientStatistic_likelihoodRatio P μ f hμ θ₀ hpos₀

/-- **Minimal Sufficiency via Likelihood Ratio Equivalence** (Wasserman, Theorem 9.36):
any statistic `T : X → S` that factors measurably through the likelihood-ratio map `L`
(`T =ᵐ[P θ] φ ∘ L`) and measurably recovers `L` (`L =ᵐ[P θ] g ∘ T`) is minimal sufficient. -/
theorem minimalSufficient_likelihoodRatio {Θ X S : Type*} [Countable Θ] [MeasurableSpace X]
    [StandardBorelSpace X] [MeasurableSpace S] {P : Θ → Measure X}
    [∀ θ, IsProbabilityMeasure (P θ)] {μ : Measure X} [SigmaFinite μ]
    {f : Θ → X → ℝ} (hμ : ∀ θ, TauCeti.HasDensity (P θ) μ (f θ))
    (θ₀ : Θ) (hpos₀ : ∀ᵐ x ∂μ, 0 < f θ₀ x)
    {T : X → S} (hT : Measurable T)
    (h_factor : ∃ φ : (Θ → ℝ) → S, Measurable φ ∧
      ∀ θ, T =ᵐ[P θ] fun x ↦ φ (fun θ' ↦ f θ' x / f θ₀ x))
    (h_rec : ∃ g : S → (Θ → ℝ), Measurable g ∧
      ∀ θ, (fun x θ' ↦ f θ' x / f θ₀ x) =ᵐ[P θ] fun x ↦ g (T x)) :
    TauCeti.IsMinimalSufficientStatistic P T := by
  have hL_min := TauCeti.isMinimalSufficientStatistic_likelihoodRatio P μ f hμ θ₀ hpos₀
  obtain ⟨φ, hφ_meas, hφ⟩ := h_factor
  obtain ⟨g, hg_meas, hg⟩ := h_rec
  have hleft : ∀ θ, (g ∘ φ ∘ fun x θ' ↦ f θ' x / f θ₀ x) =ᵐ[P θ] fun x θ' ↦ f θ' x / f θ₀ x :=
    fun θ ↦ by
      filter_upwards [hφ θ, hg θ] with x hxφ hxg
      change g (φ (fun θ' ↦ f θ' x / f θ₀ x)) = fun θ' ↦ f θ' x / f θ₀ x
      rw [← hxφ, ← hxg]
  exact (hL_min.comp_of_ae_leftInverse hφ_meas hg_meas hleft).of_ae_eq hT fun θ ↦ (hφ θ).symm

/-- **Neyman–Fisher Factorization Theorem** (Wasserman, Theorem 9.40):
for a dominated model `P θ` with densities `f θ` w.r.t. a `σ`-finite measure `μ`, a measurable
statistic `T : X → S` is sufficient if and only if each density factors a.e. as
`f θ x = g θ (T x) * h x` for measurable `g θ : S → ℝ` and `h : X → ℝ`. -/
theorem neyman_fisher_factorization {Θ X S : Type*} [Nonempty Θ] [MeasurableSpace X]
    [StandardBorelSpace X] [MeasurableSpace S] {P : Θ → Measure X} {μ : Measure X}
    [SigmaFinite μ] [∀ θ, IsProbabilityMeasure (P θ)] {f : Θ → X → ℝ}
    (hf : ∀ θ, TauCeti.HasDensity (P θ) μ (f θ)) {T : X → S} (hT : Measurable T) :
    TauCeti.IsSufficientStatistic P T ↔
      ∃ (g : Θ → S → ℝ) (h : X → ℝ),
        (∀ θ, Measurable (g θ) ∧ ∀ s, 0 ≤ g θ s) ∧
        Measurable h ∧ (∀ x, 0 ≤ h x) ∧
        ∀ θ, ∀ᵐ x ∂μ, f θ x = g θ (T x) * h x :=
  TauCeti.isSufficientStatistic_iff_exists_factorization P μ f hf T hT

/-- Forward implication of Neyman–Fisher factorization from a sufficient statistic. -/
theorem exists_factorization_of_isSufficientStatistic {Θ X S : Type*} [Nonempty Θ]
    [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace S] {P : Θ → Measure X}
    {μ : Measure X} [SigmaFinite μ] [∀ θ, IsProbabilityMeasure (P θ)] {f : Θ → X → ℝ}
    (hf : ∀ θ, TauCeti.HasDensity (P θ) μ (f θ)) {T : X → S} (hT : Measurable T)
    (hS : TauCeti.IsSufficientStatistic P T) :
    ∃ (g : Θ → S → ℝ) (h : X → ℝ),
        (∀ θ, Measurable (g θ) ∧ ∀ s, 0 ≤ g θ s) ∧
        Measurable h ∧ (∀ x, 0 ≤ h x) ∧
        ∀ θ, ∀ᵐ x ∂μ, f θ x = g θ (T x) * h x :=
  (neyman_fisher_factorization hf hT).mp hS

end SufficiencyAndFactorization

section RaoBlackwell

/-- **Rao–Blackwell Conditional Expectation Map** `φ(s) = ∫ δ(y) dκ(s, y)` for a conditional
distribution kernel `κ : Kernel S X` given `T = s`. -/
noncomputable def raoBlackwellMap {X S : Type*} [MeasurableSpace X] [MeasurableSpace S]
    (κ : Kernel S X) (δ : X → ℝ) (s : S) : ℝ :=
  ∫ y, δ y ∂κ s

/-- **Rao–Blackwellized Estimator** `δ_RB(x) = raoBlackwellMap κ δ (T x)`. -/
noncomputable def raoBlackwellEstimator {X S : Type*} [MeasurableSpace X] [MeasurableSpace S]
    (κ : Kernel S X) (T : X → S) (δ : X → ℝ) (x : X) : ℝ :=
  raoBlackwellMap κ δ (T x)

/-- **Rao–Blackwell Reduction for Conditional Expectation Estimators** (Wasserman, Theorem 9.42):
any measurable function `δ_RB : S → ℝ` satisfying `(δ_RB ∘ T) =ᵐ[P θ] (P θ)[δ | σ(T)]` for all
`θ` has the same expectation as `δ`, smaller or equal variance, and smaller or equal MSE for any
estimand `g θ`. -/
theorem rao_blackwell_of_condExp {Θ X S : Type*} [MeasurableSpace X] [MeasurableSpace S]
    {P : Θ → Measure X} [∀ θ, IsProbabilityMeasure (P θ)]
    {T : X → S} (hT : Measurable T) {δ : X → ℝ} (hδ2 : ∀ θ, MemLp δ 2 (P θ))
    {φ : S → ℝ} (hφ : Measurable φ)
    (hae : ∀ θ, (fun x ↦ φ (T x)) =ᵐ[P θ]
      (P θ)[δ | MeasurableSpace.comap T ‹MeasurableSpace S›]) :
    let δ_RB : X → ℝ := fun x ↦ φ (T x)
    Measurable δ_RB ∧
      (∀ θ, MemLp δ_RB 2 (P θ)) ∧
      (∀ θ, ∫ x, δ_RB x ∂P θ = ∫ x, δ x ∂P θ) ∧
      (∀ θ, Var[δ_RB; P θ] ≤ Var[δ; P θ]) ∧
      (∀ (g : Θ → ℝ) (θ : Θ), Ch06.mse (P θ) δ_RB (g θ) ≤ Ch06.mse (P θ) δ (g θ)) := by
  intro δ_RB
  have hmeas : Measurable δ_RB := hφ.comp hT
  have hmT : MeasurableSpace.comap T ‹MeasurableSpace S› ≤ ‹MeasurableSpace X› := hT.comap_le
  have hmem : ∀ θ, MemLp δ_RB 2 (P θ) := fun θ ↦
    ((hδ2 θ).condExp one_le_two).ae_eq (hae θ).symm
  have hmean : ∀ θ, ∫ x, δ_RB x ∂P θ = ∫ x, δ x ∂P θ := fun θ ↦ by
    rw [integral_congr_ae (hae θ)]
    exact Ch03.law_of_iterated_expectations hmT ((hδ2 θ).integrable one_le_two)
  have hvar : ∀ θ, Var[δ_RB; P θ] ≤ Var[δ; P θ] := fun θ ↦ by
    have hltv := Ch03.law_of_total_variance hmT (hδ2 θ)
    have hcv_nn : 0 ≤ (P θ)[Var[δ; P θ | MeasurableSpace.comap T ‹MeasurableSpace S›]] := by
      refine integral_nonneg_of_ae ?_
      exact condExp_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
    have hle_ce : Var[(P θ)[δ | MeasurableSpace.comap T ‹MeasurableSpace S›]; P θ] ≤
        Var[δ; P θ] := by
      linarith
    rwa [variance_congr (hae θ)]
  have hmse : ∀ (g : Θ → ℝ) (θ : Θ), Ch06.mse (P θ) δ_RB (g θ) ≤ Ch06.mse (P θ) δ (g θ) := by
    intro g θ
    rw [Ch06.mse_eq_bias_sq_add_variance (hmem θ) (g θ),
      Ch06.mse_eq_bias_sq_add_variance (hδ2 θ) (g θ),
      Ch06.bias, Ch06.bias, hmean θ]
    gcongr
    exact hvar θ
  exact ⟨hmeas, hmem, hmean, hvar, hmse⟩

/-- **Rao–Blackwell Theorem** (Wasserman, Theorem 9.42):
given a sufficient statistic `T : X → S` for `{P θ}` on a `StandardBorelSpace X` and a
square-integrable unbiased estimator `δ` of `g`, there exists an estimator `δ_RB = φ ∘ T`
depending on the data only through `T` that is `L²`-unbiased for `g` and has variance and MSE at
most those of `δ` under every `P θ`. -/
theorem rao_blackwell {Θ X S : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace S] {P : Θ → Measure X} [∀ θ, IsProbabilityMeasure (P θ)]
    {T : X → S} (hT : Measurable T) (hS : TauCeti.IsSufficientStatistic P T)
    {δ : X → ℝ} {g : Θ → ℝ} (hδ_unb : TauCeti.IsUnbiasedEstimator P δ g)
    (hδ2 : ∀ θ, MemLp δ 2 (P θ)) :
    ∃ φ : S → ℝ, Measurable φ ∧
      TauCeti.IsUnbiasedEstimator P (fun x ↦ φ (T x)) g ∧
      (∀ θ, MemLp (fun x ↦ φ (T x)) 2 (P θ)) ∧
      (∀ θ, Var[fun x ↦ φ (T x); P θ] ≤ Var[δ; P θ]) ∧
      (∀ θ, Ch06.mse (P θ) (fun x ↦ φ (T x)) (g θ) ≤ Ch06.mse (P θ) δ (g θ)) := by
  obtain ⟨κ, hκ, hcomp⟩ := hS.exists_kernel
  let φ : S → ℝ := raoBlackwellMap κ δ
  have hφ : Measurable φ :=
    hδ_unb.measurable.stronglyMeasurable.integral_kernel.measurable
  have hae : ∀ θ, (fun x ↦ φ (T x)) =ᵐ[P θ]
      (P θ)[δ | MeasurableSpace.comap T ‹MeasurableSpace S›] := fun θ ↦ by
    exact (ProbabilityTheory.condExp_ae_eq_integral_of_map_prodMk_eq_compProd
      hT (hcomp θ) ((hδ2 θ).integrable one_le_two)).symm
  obtain ⟨hmeas_rb, hmem_rb, hmean_rb, hvar_rb, hmse_rb⟩ :=
    rao_blackwell_of_condExp hT hδ2 hφ hae
  have hunb_rb : TauCeti.IsUnbiasedEstimator P (fun x ↦ φ (T x)) g :=
    TauCeti.IsUnbiasedEstimator.mk hmeas_rb (fun θ ↦ (hmem_rb θ).integrable one_le_two)
      fun θ ↦ (hmean_rb θ).trans (hδ_unb.integral_eq θ)
  exact ⟨φ, hφ, hunb_rb, hmem_rb, hvar_rb, fun θ ↦ hmse_rb g θ⟩

end RaoBlackwell

section ExponentialFamilies

open TauCeti

/-- **Convexity of the Natural Parameter Space** (Wasserman, §9.13 / Theorem 9.47). -/
theorem expFamily_naturalParameterSpace_convex {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (ν : Measure X) (T : X → E) :
    Convex ℝ (naturalParameterSpace ν T) :=
  convex_naturalParameterSpace ν T

/-- Every parameter in the natural parameter space induces a probability measure. -/
theorem expFamily_isProbabilityMeasure {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ν : Measure X} [NeZero ν]
    {T : X → E} {η : E} (hη : η ∈ naturalParameterSpace ν T) :
    IsProbabilityMeasure (exponentialFamilyMeasure ν T η) :=
  isProbabilityMeasure_exponentialFamilyMeasure hη

/-- **Gradient and Hessian of the Log-Partition Function in Exponential Families**
(Wasserman, Theorem 9.47):
for `η₀ ∈ interior (naturalParameterSpace ν T)`, the cumulant generating function
`A(η) = logPartition ν T η` is twice Fréchet differentiable at `η₀` with:
1. First derivative `fderiv ℝ A η₀ = innerSL ℝ 𝔼_{η₀}[T(X)]`, i.e. `𝔼_{η₀}[⟪T(X), v⟫] = D A(η₀) v`;
2. Second derivative `fderiv ℝ (fderiv ℝ A) η₀ u v = Cov_{η₀}(⟪T(X), u⟫, ⟪T(X), v⟫)`. -/
theorem expFamily_hasFDerivAt_and_second_deriv {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {ν : Measure X} [NeZero ν] {T : X → E} {η₀ : E}
    (hη₀ : η₀ ∈ interior (naturalParameterSpace ν T)) :
    HasFDerivAt (logPartition ν T)
      (innerSL ℝ (∫ x, T x ∂exponentialFamilyMeasure ν T η₀)) η₀ ∧
      HasFDerivAt (fderiv ℝ (logPartition ν T))
        ((fderiv ℝ (fderiv ℝ (logPartition ν T)) η₀)) η₀ ∧
      (∀ u v : E,
        fderiv ℝ (fderiv ℝ (logPartition ν T)) η₀ u v =
          cov[fun x ↦ ⟪T x, u⟫, fun x ↦ ⟪T x, v⟫; exponentialFamilyMeasure ν T η₀]) := by
  have hη₀_mem : η₀ ∈ naturalParameterSpace ν T := interior_subset hη₀
  have hprob₀ : IsProbabilityMeasure (exponentialFamilyMeasure ν T η₀) :=
    isProbabilityMeasure_exponentialFamilyMeasure hη₀_mem
  obtain ⟨r₁, hr₁, hball_int⟩ := Metric.isOpen_iff.mp isOpen_interior η₀ hη₀
  obtain ⟨r₂, hr₂, hint_dom⟩ := exists_integrable_exp_inner_add_mul_norm hη₀
  let ρ : ℝ := min r₁ r₂
  have hρ : 0 < ρ := lt_min hr₁ hr₂
  have hT_aesm : AEStronglyMeasurable T ν :=
    aestronglyMeasurable_of_mem_interior_naturalParameterSpace hη₀
  have hball_exp_int : ∀ s ∈ Metric.ball η₀ ρ, Integrable (fun x ↦ Real.exp ⟪s, T x⟫) ν := by
    intro s hs
    have hcont_inner : Continuous (fun y : E ↦ Real.exp ⟪s, y⟫) :=
      Real.continuous_exp.comp (continuous_const.inner continuous_id)
    have hsm : AEStronglyMeasurable (fun x ↦ Real.exp ⟪s, T x⟫) ν :=
      hcont_inner.comp_aestronglyMeasurable hT_aesm
    refine hint_dom.mono' hsm (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    have hsub : ⟪s, T x⟫ ≤ ⟪η₀, T x⟫ + r₂ * ‖T x‖ := by
      calc ⟪s, T x⟫ = ⟪η₀, T x⟫ + ⟪s - η₀, T x⟫ := by
            rw [← inner_add_left, add_sub_cancel]
        _ ≤ ⟪η₀, T x⟫ + ‖s - η₀‖ * ‖T x‖ := by
            gcongr; exact real_inner_le_norm _ _
        _ ≤ ⟪η₀, T x⟫ + r₂ * ‖T x‖ := by
            gcongr
            rw [← dist_eq_norm]
            exact ((Metric.mem_ball.mp hs).trans_le (min_le_right _ _)).le
    exact Real.exp_le_exp.mpr hsub
  have hint_exp1 : Integrable (fun x ↦ Real.exp (⟪η₀, T x⟫ + (ρ / 2) * ‖T x‖) * ‖T x‖) ν := by
    have hcont1 : Continuous (fun y : E ↦ Real.exp (⟪η₀, y⟫ + (ρ / 2) * ‖y‖) * ‖y‖) :=
      (Real.continuous_exp.comp
        ((continuous_const.inner continuous_id).add (continuous_const.mul continuous_norm))).mul
        continuous_norm
    have hsm : AEStronglyMeasurable (fun x ↦ Real.exp (⟪η₀, T x⟫ + (ρ / 2) * ‖T x‖) * ‖T x‖) ν :=
      hcont1.comp_aestronglyMeasurable hT_aesm
    refine (hint_dom.const_mul (2 / ρ)).mono' hsm (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have h_u : (ρ / 2) * ‖T x‖ ≤ Real.exp ((ρ / 2) * ‖T x‖) := by
      linarith [Real.add_one_le_exp ((ρ / 2) * ‖T x‖)]
    calc Real.exp (⟪η₀, T x⟫ + (ρ / 2) * ‖T x‖) * ‖T x‖
        = (2 / ρ) * (Real.exp (⟪η₀, T x⟫ + (ρ / 2) * ‖T x‖) * ((ρ / 2) * ‖T x‖)) := by
          field_simp [hρ.ne']
      _ ≤ (2 / ρ) * (Real.exp (⟪η₀, T x⟫ + (ρ / 2) * ‖T x‖) * Real.exp ((ρ / 2) * ‖T x‖)) := by
          gcongr
      _ = (2 / ρ) * Real.exp (⟪η₀, T x⟫ + ρ * ‖T x‖) := by
          rw [← Real.exp_add]
          ring_nf
      _ ≤ (2 / ρ) * Real.exp (⟪η₀, T x⟫ + r₂ * ‖T x‖) := by
          gcongr
          exact min_le_right _ _
  have hint_exp2 :
      Integrable (fun x ↦ Real.exp (⟪η₀, T x⟫ + (ρ / 2) * ‖T x‖) * ‖T x‖ ^ 2) ν := by
    have hcont2 : Continuous (fun y : E ↦ Real.exp (⟪η₀, y⟫ + (ρ / 2) * ‖y‖) * ‖y‖ ^ 2) :=
      (Real.continuous_exp.comp
        ((continuous_const.inner continuous_id).add (continuous_const.mul continuous_norm))).mul
        (continuous_norm.pow 2)
    have hsm : AEStronglyMeasurable
        (fun x ↦ Real.exp (⟪η₀, T x⟫ + (ρ / 2) * ‖T x‖) * ‖T x‖ ^ 2) ν :=
      hcont2.comp_aestronglyMeasurable hT_aesm
    refine (hint_dom.const_mul ((4 / ρ) ^ 2)).mono' hsm (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have h_u : (ρ / 4) * ‖T x‖ ≤ Real.exp ((ρ / 4) * ‖T x‖) := by
      linarith [Real.add_one_le_exp ((ρ / 4) * ‖T x‖)]
    have h_u2 : ((ρ / 4) * ‖T x‖) ^ 2 ≤ Real.exp ((ρ / 2) * ‖T x‖) := by
      calc ((ρ / 4) * ‖T x‖) ^ 2 ≤ (Real.exp ((ρ / 4) * ‖T x‖)) ^ 2 := by gcongr
        _ = Real.exp ((ρ / 2) * ‖T x‖) := by
            rw [sq, ← Real.exp_add]; ring_nf
    calc Real.exp (⟪η₀, T x⟫ + (ρ / 2) * ‖T x‖) * ‖T x‖ ^ 2
        = (4 / ρ) ^ 2 * (Real.exp (⟪η₀, T x⟫ + (ρ / 2) * ‖T x‖) * ((ρ / 4) * ‖T x‖) ^ 2) := by
          field_simp [hρ.ne']
      _ ≤ (4 / ρ) ^ 2 * (Real.exp (⟪η₀, T x⟫ + (ρ / 2) * ‖T x‖) *
            Real.exp ((ρ / 2) * ‖T x‖)) := by
          gcongr
      _ = (4 / ρ) ^ 2 * Real.exp (⟪η₀, T x⟫ + ρ * ‖T x‖) := by
          rw [← Real.exp_add]; ring_nf
      _ ≤ (4 / ρ) ^ 2 * Real.exp (⟪η₀, T x⟫ + r₂ * ‖T x‖) := by
          gcongr; exact min_le_right _ _
  let Z : E → ℝ := fun t ↦ ∫ x, Real.exp ⟪t, T x⟫ ∂ν
  have hZ_bound1 : ∀ x s, s ∈ Metric.ball η₀ (ρ / 2) →
      ‖Real.exp ⟪s, T x⟫ • innerSL ℝ (T x)‖ ≤
        Real.exp (⟪η₀, T x⟫ + (ρ / 2) * ‖T x‖) * ‖T x‖ := fun x s hs ↦ by
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hinner_bd : ‖innerSL ℝ (T x)‖ ≤ ‖T x‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ by
        change |⟪T x, v⟫| ≤ ‖T x‖ * ‖v‖
        exact abs_real_inner_le_norm (T x) v
    have hexp_bd : Real.exp ⟪s, T x⟫ ≤ Real.exp (⟪η₀, T x⟫ + (ρ / 2) * ‖T x‖) := by
      refine Real.exp_le_exp.mpr ?_
      calc ⟪s, T x⟫ = ⟪η₀, T x⟫ + ⟪s - η₀, T x⟫ := by
            rw [← inner_add_left, add_sub_cancel]
        _ ≤ ⟪η₀, T x⟫ + ‖s - η₀‖ * ‖T x‖ := by
            gcongr; exact real_inner_le_norm _ _
        _ ≤ ⟪η₀, T x⟫ + (ρ / 2) * ‖T x‖ := by
            gcongr
            rw [← dist_eq_norm]
            exact (Metric.mem_ball.mp hs).le
    exact mul_le_mul hexp_bd hinner_bd (norm_nonneg _) (Real.exp_pos _).le
  have hZ_diff_ball : ∀ t ∈ Metric.ball η₀ (ρ / 2),
      Integrable (fun x ↦ Real.exp ⟪t, T x⟫ • innerSL ℝ (T x)) ν ∧
      HasFDerivAt Z (∫ x, Real.exp ⟪t, T x⟫ • innerSL ℝ (T x) ∂ν) t := by
    intro t ht
    have hF_meas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (fun x ↦ Real.exp ⟪s, T x⟫) ν :=
      Eventually.of_forall fun s ↦
        (Real.continuous_exp.comp (continuous_const.inner continuous_id)).comp_aestronglyMeasurable
          hT_aesm
    have ht_int : Integrable (fun x ↦ Real.exp ⟪t, T x⟫) ν :=
      hball_exp_int t (Metric.ball_subset_ball (by linarith) ht)
    have hF'_meas : AEStronglyMeasurable (fun x ↦ Real.exp ⟪t, T x⟫ • innerSL ℝ (T x)) ν := by
      have hcont : Continuous (fun y : E ↦ Real.exp ⟪t, y⟫ • innerSL ℝ y) :=
        (Real.continuous_exp.comp (continuous_const.inner continuous_id)).smul
          (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).continuous
      exact hcont.comp_aestronglyMeasurable hT_aesm
    have h_int' : Integrable (fun x ↦ Real.exp ⟪t, T x⟫ • innerSL ℝ (T x)) ν :=
      hint_exp1.mono' hF'_meas (.of_forall fun x ↦ hZ_bound1 x t ht)
    have h_diff : ∀ᵐ x ∂ν, ∀ s ∈ Metric.ball η₀ (ρ / 2),
        HasFDerivAt (fun s ↦ Real.exp ⟪s, T x⟫) (Real.exp ⟪s, T x⟫ • innerSL ℝ (T x)) s := by
      refine .of_forall fun x s _ ↦ ?_
      have hlin : HasFDerivAt (fun s ↦ ⟪s, T x⟫) (innerSL ℝ (T x)) s :=
        ((innerSL ℝ (T x)).hasFDerivAt (x := s)).congr_of_eventuallyEq
          (Eventually.of_forall fun u ↦ (real_inner_comm u (T x)).symm)
      exact hlin.exp
    exact ⟨h_int', hasFDerivAt_integral_of_dominated_of_fderiv_le
      (Metric.isOpen_ball.mem_nhds ht) hF_meas ht_int hF'_meas
      (.of_forall fun x s hs ↦ hZ_bound1 x s hs) hint_exp1 h_diff⟩
  have h_opNorm_smulRight : ∀ (f g : E →L[ℝ] ℝ), ‖f.smulRight g‖ ≤ ‖f‖ * ‖g‖ := fun f g ↦
    ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg f) (norm_nonneg g)) fun u ↦ by
      rw [ContinuousLinearMap.smulRight_apply, norm_smul]
      calc ‖f u‖ * ‖g‖ ≤ (‖f‖ * ‖u‖) * ‖g‖ :=
            mul_le_mul_of_nonneg_right (f.le_opNorm u) (norm_nonneg g)
        _ = ‖f‖ * ‖g‖ * ‖u‖ := by ring
  have hF₂'_meas_expr : AEStronglyMeasurable
      (fun x ↦ (Real.exp ⟪η₀, T x⟫ • innerSL ℝ (T x)).smulRight (innerSL ℝ (T x))) ν := by
    let Φ₂ : E → E →L[ℝ] (E →L[ℝ] ℝ) := fun y ↦
      (Real.exp ⟪η₀, y⟫ • innerSL ℝ y).smulRight (innerSL ℝ y)
    have hΦ₂_cont : Continuous Φ₂ :=
      (isBoundedBilinearMap_smulRight
        (𝕜 := ℝ) (E := E) (F := E →L[ℝ] ℝ)).continuous.comp₂
        ((Real.continuous_exp.comp (continuous_const.inner continuous_id)).smul
          (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).continuous)
        (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).continuous
    exact hΦ₂_cont.comp_aestronglyMeasurable hT_aesm
  have hZ_second :
      HasFDerivAt (fderiv ℝ Z)
        (∫ x, (Real.exp ⟪η₀, T x⟫ • innerSL ℝ (T x)).smulRight (innerSL ℝ (T x)) ∂ν) η₀ := by
    let F₂ : E → X → E →L[ℝ] ℝ := fun s x ↦ Real.exp ⟪s, T x⟫ • innerSL ℝ (T x)
    let F₂' : E → X → E →L[ℝ] (E →L[ℝ] ℝ) := fun s x ↦
      (Real.exp ⟪s, T x⟫ • innerSL ℝ (T x)).smulRight (innerSL ℝ (T x))
    have hF₂_meas : ∀ᶠ s in 𝓝 η₀, AEStronglyMeasurable (F₂ s) ν :=
      Eventually.of_forall fun s ↦
        ((Real.continuous_exp.comp (continuous_const.inner continuous_id)).smul
          (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).continuous).comp_aestronglyMeasurable hT_aesm
    have hF₂_int : Integrable (F₂ η₀) ν := (hZ_diff_ball η₀ (Metric.mem_ball_self (half_pos hρ))).1
    have h_bound₂ : ∀ᵐ x ∂ν, ∀ s ∈ Metric.ball η₀ (ρ / 2),
        ‖F₂' s x‖ ≤ Real.exp (⟪η₀, T x⟫ + (ρ / 2) * ‖T x‖) * ‖T x‖ ^ 2 := by
      refine .of_forall fun x s hs ↦ ?_
      have h_smul_bd := h_opNorm_smulRight (F₂ s x) (innerSL ℝ (T x))
      have hinner_bd : ‖innerSL ℝ (T x)‖ ≤ ‖T x‖ :=
        ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ by
          change |⟪T x, v⟫| ≤ ‖T x‖ * ‖v‖
          exact abs_real_inner_le_norm (T x) v
      calc ‖F₂' s x‖ ≤ ‖F₂ s x‖ * ‖innerSL ℝ (T x)‖ := h_smul_bd
        _ ≤ (Real.exp (⟪η₀, T x⟫ + (ρ / 2) * ‖T x‖) * ‖T x‖) * ‖T x‖ := by
            gcongr; exact hZ_bound1 x s hs
        _ = Real.exp (⟪η₀, T x⟫ + (ρ / 2) * ‖T x‖) * ‖T x‖ ^ 2 := by ring
    have h_diff₂ : ∀ᵐ x ∂ν, ∀ s ∈ Metric.ball η₀ (ρ / 2),
        HasFDerivAt (fun s ↦ F₂ s x) (F₂' s x) s := by
      refine .of_forall fun x s _ ↦ ?_
      have hlin : HasFDerivAt (fun s ↦ ⟪s, T x⟫) (innerSL ℝ (T x)) s :=
        ((innerSL ℝ (T x)).hasFDerivAt (x := s)).congr_of_eventuallyEq
          (Eventually.of_forall fun u ↦ (real_inner_comm u (T x)).symm)
      exact hlin.exp.smul_const (innerSL ℝ (T x))
    have h_int_deriv := hasFDerivAt_integral_of_dominated_of_fderiv_le
      (Metric.ball_mem_nhds η₀ (half_pos hρ)) hF₂_meas hF₂_int hF₂'_meas_expr
      h_bound₂ hint_exp2 h_diff₂
    refine h_int_deriv.congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds η₀ (half_pos hρ)] with t ht
    exact (hZ_diff_ball t ht).2.fderiv
  have hZ_pos : ∀ t ∈ Metric.ball η₀ (ρ / 2), 0 < Z t := fun t ht ↦ by
    have ht_int : Integrable (fun x ↦ Real.exp ⟪t, T x⟫) ν :=
      hball_exp_int t (Metric.ball_subset_ball (by linarith) ht)
    refine (integral_pos_iff_support_of_nonneg (fun x ↦ (Real.exp_pos _).le) ht_int).mpr ?_
    have hsupp : Function.support (fun x ↦ Real.exp ⟪t, T x⟫) = Set.univ := by
      ext x
      simp [(Real.exp_pos _).ne']
    rw [hsupp]
    exact Measure.measure_univ_pos.mpr (NeZero.ne ν)
  have hZ_pos₀ : 0 < Z η₀ := hZ_pos η₀ (Metric.mem_ball_self (half_pos hρ))
  have hA_eq : ∀ t, logPartition ν T t = Real.log (Z t) := fun t ↦ by
    simp only [logPartition_def, Z]
  have hA_diff_ball : ∀ t ∈ Metric.ball η₀ (ρ / 2),
      HasFDerivAt (logPartition ν T) ((Z t)⁻¹ • fderiv ℝ Z t) t := fun t ht ↦ by
    have hZ_t := (hZ_diff_ball t ht).2
    have ht_pos := hZ_pos t ht
    have hfun : logPartition ν T = fun s ↦ Real.log (Z s) := funext hA_eq
    rw [hfun, hZ_t.fderiv]
    exact hZ_t.log ht_pos.ne'
  have hZ_eq_inner :
      (Z η₀)⁻¹ • fderiv ℝ Z η₀ =
        innerSL ℝ (∫ x, T x ∂exponentialFamilyMeasure ν T η₀) := by
    ext v
    have hZ'_int := (hZ_diff_ball η₀ (Metric.mem_ball_self (half_pos hρ))).1
    have hZ'_fderiv : fderiv ℝ Z η₀ = ∫ x, Real.exp ⟪η₀, T x⟫ • innerSL ℝ (T x) ∂ν :=
      (hZ_diff_ball η₀ (Metric.mem_ball_self (half_pos hρ))).2.fderiv
    have hT_mem : MemLp T 2 (exponentialFamilyMeasure ν T η₀) :=
      memLp_exponentialFamilyMeasure hη₀ 2
    have hT_int : Integrable T (exponentialFamilyMeasure ν T η₀) := hT_mem.integrable one_le_two
    have hcomm : (∫ x, Real.exp ⟪η₀, T x⟫ • innerSL ℝ (T x) ∂ν) v =
        ∫ x, Real.exp ⟪η₀, T x⟫ * ⟪T x, v⟫ ∂ν :=
      ((ContinuousLinearMap.apply ℝ ℝ v).integral_comp_comm hZ'_int).symm
    rw [smul_apply, smul_eq_mul, hZ'_fderiv, hcomm,
      ← div_eq_inv_mul,
      ← integral_exponentialFamilyMeasure_eq_div (ν := ν) (T := T) (η := η₀) (fun x ↦ ⟪T x, v⟫)]
    have h_in := (innerSL ℝ v : E →L[ℝ] ℝ).integral_comp_comm hT_int
    have h_in_lhs : ∫ x, ⟪T x, v⟫ ∂exponentialFamilyMeasure ν T η₀ =
        ∫ x, (innerSL ℝ v : E →L[ℝ] ℝ) (T x) ∂exponentialFamilyMeasure ν T η₀ :=
      integral_congr_ae (.of_forall fun x ↦ real_inner_comm _ _)
    have h_in_rhs : (innerSL ℝ v : E →L[ℝ] ℝ) (∫ x, T x ∂exponentialFamilyMeasure ν T η₀) =
        (innerSL ℝ (∫ x, T x ∂exponentialFamilyMeasure ν T η₀)) v :=
      real_inner_comm _ _
    exact h_in_lhs.trans (h_in.trans h_in_rhs)
  have hA_hasFDeriv₀ : HasFDerivAt (logPartition ν T)
      (innerSL ℝ (∫ x, T x ∂exponentialFamilyMeasure ν T η₀)) η₀ :=
    (hA_diff_ball η₀ (Metric.mem_ball_self (half_pos hρ))).congr_fderiv hZ_eq_inner
  have hZ_inv_diff :
      HasFDerivAt (fun t ↦ (Z t)⁻¹) (-(Z η₀ ^ 2)⁻¹ • fderiv ℝ Z η₀) η₀ := by
    have hinv := (hasFDerivAt_inv hZ_pos₀.ne').comp η₀
      (hZ_diff_ball η₀ (Metric.mem_ball_self (half_pos hρ))).2
    refine hinv.congr_fderiv ?_
    ext w
    rw [ContinuousLinearMap.comp_apply,
      (hZ_diff_ball η₀ (Metric.mem_ball_self (half_pos hρ))).2.fderiv, smul_apply, smul_eq_mul]
    simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    ring
  have hA_second := (hZ_inv_diff.smul hZ_second).congr_fderiv (add_comm _ _)
  have hA_second' :
      HasFDerivAt (fderiv ℝ (logPartition ν T))
        ((-(Z η₀ ^ 2)⁻¹ • fderiv ℝ Z η₀).smulRight (fderiv ℝ Z η₀) +
          (Z η₀)⁻¹ • ∫ x, (Real.exp ⟪η₀, T x⟫ • innerSL ℝ (T x)).smulRight (innerSL ℝ (T x)) ∂ν)
        η₀ := by
    refine hA_second.congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds η₀ (half_pos hρ)] with t ht
    exact (hA_diff_ball t ht).fderiv
  refine ⟨hA_hasFDeriv₀, (hA_second'.congr_fderiv hA_second'.fderiv.symm), fun u v ↦ ?_⟩
  rw [hA_second'.fderiv]
  have hZ'_int := (hZ_diff_ball η₀ (Metric.mem_ball_self (half_pos hρ))).1
  have hZ'_fderiv : fderiv ℝ Z η₀ = ∫ x, Real.exp ⟪η₀, T x⟫ • innerSL ℝ (T x) ∂ν :=
    (hZ_diff_ball η₀ (Metric.mem_ball_self (half_pos hρ))).2.fderiv
  have hT_mem : MemLp T 2 (exponentialFamilyMeasure ν T η₀) :=
    memLp_exponentialFamilyMeasure hη₀ 2
  have hu_mem : MemLp (fun x ↦ ⟪T x, u⟫) 2 (exponentialFamilyMeasure ν T η₀) := by
    have h1 : MemLp (fun x ↦ ⟪u, T x⟫) 2 (exponentialFamilyMeasure ν T η₀) :=
      (innerSL ℝ u : E →L[ℝ] ℝ).comp_memLp' hT_mem
    simpa only [real_inner_comm] using h1
  have hv_mem : MemLp (fun x ↦ ⟪T x, v⟫) 2 (exponentialFamilyMeasure ν T η₀) := by
    have h1 : MemLp (fun x ↦ ⟪v, T x⟫) 2 (exponentialFamilyMeasure ν T η₀) :=
      (innerSL ℝ v : E →L[ℝ] ℝ).comp_memLp' hT_mem
    simpa only [real_inner_comm] using h1
  have hcomm_u : (∫ x, Real.exp ⟪η₀, T x⟫ • innerSL ℝ (T x) ∂ν) u =
      ∫ x, Real.exp ⟪η₀, T x⟫ * ⟪T x, u⟫ ∂ν :=
    ((ContinuousLinearMap.apply ℝ ℝ u).integral_comp_comm hZ'_int).symm
  have hcomm_v : (∫ x, Real.exp ⟪η₀, T x⟫ • innerSL ℝ (T x) ∂ν) v =
      ∫ x, Real.exp ⟪η₀, T x⟫ * ⟪T x, v⟫ ∂ν :=
    ((ContinuousLinearMap.apply ℝ ℝ v).integral_comp_comm hZ'_int).symm
  have hZ_v_deriv : HasFDerivAt (fun t ↦ fderiv ℝ Z t v)
      (∫ x, (Real.exp ⟪η₀, T x⟫ * ⟪T x, v⟫) • innerSL ℝ (T x) ∂ν) η₀ := by
    let F_v : E → X → ℝ := fun t x ↦ Real.exp ⟪t, T x⟫ * ⟪T x, v⟫
    let F_v' : E → X → E →L[ℝ] ℝ := fun t x ↦ (Real.exp ⟪t, T x⟫ * ⟪T x, v⟫) • innerSL ℝ (T x)
    have hFv_meas : ∀ᶠ s in 𝓝 η₀, AEStronglyMeasurable (F_v s) ν :=
      Eventually.of_forall fun s ↦
        ((Real.continuous_exp.comp (continuous_const.inner continuous_id)).mul
          (continuous_id.inner continuous_const)).comp_aestronglyMeasurable hT_aesm
    have hFv_int : Integrable (F_v η₀) ν := by
      have hi := (ContinuousLinearMap.apply ℝ ℝ v).integrable_comp hZ'_int
      exact hi
    have hFv'_meas : AEStronglyMeasurable (F_v' η₀) ν :=
      (((Real.continuous_exp.comp (continuous_const.inner continuous_id)).mul
        (continuous_id.inner continuous_const)).smul
        (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).continuous).comp_aestronglyMeasurable hT_aesm
    have h_bound_v : ∀ᵐ x ∂ν, ∀ s ∈ Metric.ball η₀ (ρ / 2),
        ‖F_v' s x‖ ≤ Real.exp (⟪η₀, T x⟫ + (ρ / 2) * ‖T x‖) * ‖T x‖ ^ 2 * ‖v‖ := by
      refine .of_forall fun x s hs ↦ ?_
      have hinner_bd : ‖innerSL ℝ (T x)‖ ≤ ‖T x‖ :=
        ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ by
          change |⟪T x, w⟫| ≤ ‖T x‖ * ‖w‖
          exact abs_real_inner_le_norm (T x) w
      have hxv : |⟪T x, v⟫| ≤ ‖T x‖ * ‖v‖ := abs_real_inner_le_norm (T x) v
      have hexp : Real.exp ⟪s, T x⟫ ≤ Real.exp (⟪η₀, T x⟫ + (ρ / 2) * ‖T x‖) := by
        refine Real.exp_le_exp.mpr ?_
        calc ⟪s, T x⟫ = ⟪η₀, T x⟫ + ⟪s - η₀, T x⟫ := by rw [← inner_add_left, add_sub_cancel]
          _ ≤ ⟪η₀, T x⟫ + ‖s - η₀‖ * ‖T x‖ := by gcongr; exact real_inner_le_norm _ _
          _ ≤ ⟪η₀, T x⟫ + (ρ / 2) * ‖T x‖ := by
              gcongr; rw [← dist_eq_norm]; exact (Metric.mem_ball.mp hs).le
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc Real.exp ⟪s, T x⟫ * |⟪T x, v⟫| * ‖innerSL ℝ (T x)‖
          ≤ Real.exp (⟪η₀, T x⟫ + (ρ / 2) * ‖T x‖) * (‖T x‖ * ‖v‖) * ‖T x‖ := by gcongr
        _ = Real.exp (⟪η₀, T x⟫ + (ρ / 2) * ‖T x‖) * ‖T x‖ ^ 2 * ‖v‖ := by ring
    have h_diff_v : ∀ᵐ x ∂ν, ∀ s ∈ Metric.ball η₀ (ρ / 2),
        HasFDerivAt (fun s ↦ F_v s x) (F_v' s x) s := by
      refine .of_forall fun x s _ ↦ ?_
      have hlin : HasFDerivAt (fun s ↦ ⟪s, T x⟫) (innerSL ℝ (T x)) s :=
        ((innerSL ℝ (T x)).hasFDerivAt (x := s)).congr_of_eventuallyEq
          (Eventually.of_forall fun w ↦ (real_inner_comm w (T x)).symm)
      simpa [F_v, F_v', mul_comm ⟪T x, v⟫, smul_smul] using hlin.exp.mul_const ⟪T x, v⟫
    have h_int_v := hasFDerivAt_integral_of_dominated_of_fderiv_le
      (Metric.ball_mem_nhds η₀ (half_pos hρ)) hFv_meas hFv_int hFv'_meas h_bound_v
      (hint_exp2.mul_const ‖v‖) h_diff_v
    refine h_int_v.congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds η₀ (half_pos hρ)] with t ht
    have ht_int := (hZ_diff_ball t ht).1
    have ht_fd := (hZ_diff_ball t ht).2.fderiv
    have hc := ((ContinuousLinearMap.apply ℝ ℝ v).integral_comp_comm ht_int).symm
    change (∫ x, Real.exp ⟪t, T x⟫ • innerSL ℝ (T x) ∂ν) v =
      ∫ x, Real.exp ⟪t, T x⟫ * ⟪T x, v⟫ ∂ν at hc
    rw [ht_fd, hc]
  have h_clm_v := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp η₀ hZ_second
  have h_eq_eval : (∫ x, (Real.exp ⟪η₀, T x⟫ • innerSL ℝ (T x)).smulRight (innerSL ℝ (T x)) ∂ν) u
      v = ∫ x, Real.exp ⟪η₀, T x⟫ * (⟪T x, u⟫ * ⟪T x, v⟫) ∂ν := by
    have huniq := h_clm_v.unique hZ_v_deriv
    have h_lhs : ((ContinuousLinearMap.apply ℝ ℝ v).comp
        (∫ x, (Real.exp ⟪η₀, T x⟫ • innerSL ℝ (T x)).smulRight (innerSL ℝ (T x)) ∂ν)) u =
        (∫ x, (Real.exp ⟪η₀, T x⟫ • innerSL ℝ (T x)).smulRight (innerSL ℝ (T x)) ∂ν) u v := rfl
    have hint_uv : Integrable (fun x ↦ (Real.exp ⟪η₀, T x⟫ * ⟪T x, v⟫) • innerSL ℝ (T x)) ν :=
      (hint_exp2.mul_const ‖v‖).mono'
        ((((Real.continuous_exp.comp (continuous_const.inner continuous_id)).mul
          (continuous_id.inner continuous_const)).smul
          (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).continuous).comp_aestronglyMeasurable hT_aesm)
        (.of_forall fun x ↦ by
          have hinner_bd : ‖innerSL ℝ (T x)‖ ≤ ‖T x‖ :=
            ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ by
              change |⟪T x, w⟫| ≤ ‖T x‖ * ‖w‖
              exact abs_real_inner_le_norm (T x) w
          have hxv : |⟪T x, v⟫| ≤ ‖T x‖ * ‖v‖ := abs_real_inner_le_norm (T x) v
          have hexp : Real.exp ⟪η₀, T x⟫ ≤ Real.exp (⟪η₀, T x⟫ + (ρ / 2) * ‖T x‖) := by
            refine Real.exp_le_exp.mpr ?_
            linarith [mul_nonneg (half_pos hρ).le (norm_nonneg (T x))]
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          calc Real.exp ⟪η₀, T x⟫ * |⟪T x, v⟫| * ‖innerSL ℝ (T x)‖
              ≤ Real.exp (⟪η₀, T x⟫ + (ρ / 2) * ‖T x‖) * (‖T x‖ * ‖v‖) * ‖T x‖ := by gcongr
            _ = Real.exp (⟪η₀, T x⟫ + (ρ / 2) * ‖T x‖) * ‖T x‖ ^ 2 * ‖v‖ := by ring)
    have hcomm_uv : (∫ x, (Real.exp ⟪η₀, T x⟫ * ⟪T x, v⟫) • innerSL ℝ (T x) ∂ν) u =
        ∫ x, Real.exp ⟪η₀, T x⟫ * ⟪T x, v⟫ * ⟪T x, u⟫ ∂ν :=
      ((ContinuousLinearMap.apply ℝ ℝ u).integral_comp_comm hint_uv).symm
    rw [← h_lhs, huniq, hcomm_uv]
    refine integral_congr_ae (.of_forall fun x ↦ by ring)
  rw [add_apply, add_apply, smul_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, smul_apply, hZ'_fderiv, hcomm_u, hcomm_v, h_eq_eval]
  simp only [smul_eq_mul]
  rw [show (-(Z η₀ ^ 2)⁻¹ * ∫ x, Real.exp ⟪η₀, T x⟫ * ⟪T x, u⟫ ∂ν) *
        ∫ x, Real.exp ⟪η₀, T x⟫ * ⟪T x, v⟫ ∂ν +
      (Z η₀)⁻¹ * ∫ x, Real.exp ⟪η₀, T x⟫ * (⟪T x, u⟫ * ⟪T x, v⟫) ∂ν =
      (∫ x, Real.exp ⟪η₀, T x⟫ * (⟪T x, u⟫ * ⟪T x, v⟫) ∂ν) / Z η₀ -
        ((∫ x, Real.exp ⟪η₀, T x⟫ * ⟪T x, u⟫ ∂ν) / Z η₀) *
          ((∫ x, Real.exp ⟪η₀, T x⟫ * ⟪T x, v⟫ ∂ν) / Z η₀) by
      field_simp [hZ_pos₀.ne']; ring]
  rw [← integral_exponentialFamilyMeasure_eq_div (ν := ν) (T := T) (η := η₀)
      (fun x ↦ ⟪T x, u⟫ * ⟪T x, v⟫),
    ← integral_exponentialFamilyMeasure_eq_div (ν := ν) (T := T) (η := η₀) (fun x ↦ ⟪T x, u⟫),
    ← integral_exponentialFamilyMeasure_eq_div (ν := ν) (T := T) (η := η₀) (fun x ↦ ⟪T x, v⟫),
    covariance_eq_sub hu_mem hv_mem]
  rfl

/-- **Mean Identity via Log-Partition Gradient** (Wasserman, Theorem 9.47):
for any direction `v`, `𝔼_η₀[⟪T(X), v⟫] = (D A(η₀)) v`. -/
theorem expFamily_mean_eq_fderiv_logPartition {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {ν : Measure X} [NeZero ν] {T : X → E} {η₀ : E}
    (hη₀ : η₀ ∈ interior (naturalParameterSpace ν T)) (v : E) :
    fderiv ℝ (logPartition ν T) η₀ v = ⟪∫ x, T x ∂exponentialFamilyMeasure ν T η₀, v⟫ := by
  rw [(expFamily_hasFDerivAt_and_second_deriv hη₀).left.fderiv]
  rfl

/-- **Coordinate Mean Identity in Exponential Families** (Wasserman, Theorem 9.47):
for `η₀ ∈ interior (naturalParameterSpace ν T)` in `EuclideanSpace ℝ (Fin p)`,
`∂A/∂η_i(η₀) = 𝔼_{η₀}[T_i(X)]`. -/
theorem expFamily_mean_coord_eq_partial_logPartition {X : Type*} [MeasurableSpace X] {p : ℕ}
    {ν : Measure X} [NeZero ν] {T : X → EuclideanSpace ℝ (Fin p)} {η₀ : EuclideanSpace ℝ (Fin p)}
    (hη₀ : η₀ ∈ interior (naturalParameterSpace ν T)) (i : Fin p) :
    fderiv ℝ (logPartition ν T) η₀ (EuclideanSpace.single i 1) =
      ∫ x, T x i ∂exponentialFamilyMeasure ν T η₀ := by
  have hprob : IsProbabilityMeasure (exponentialFamilyMeasure ν T η₀) :=
    isProbabilityMeasure_exponentialFamilyMeasure (interior_subset hη₀)
  have hT_int : Integrable T (exponentialFamilyMeasure ν T η₀) :=
    (memLp_exponentialFamilyMeasure hη₀ 2).integrable one_le_two
  rw [expFamily_mean_eq_fderiv_logPartition hη₀ (EuclideanSpace.single i 1)]
  have hproj : (∫ x, T x ∂exponentialFamilyMeasure ν T η₀) i =
      ∫ x, T x i ∂exponentialFamilyMeasure ν T η₀ := by
    have hc := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hT_int
    exact hc.symm
  rw [← hproj, EuclideanSpace.inner_single_right]
  simp

/-- **Vector Gradient Identity `∇A(η₀) = 𝔼_{η₀}[T(X)]`** (Wasserman, Theorem 9.47). -/
theorem expFamily_mean_eq_grad_logPartition {X : Type*} [MeasurableSpace X] {p : ℕ}
    {ν : Measure X} [NeZero ν] {T : X → EuclideanSpace ℝ (Fin p)} {η₀ : EuclideanSpace ℝ (Fin p)}
    (hη₀ : η₀ ∈ interior (naturalParameterSpace ν T)) :
    WithLp.toLp 2 (fun i : Fin p ↦ fderiv ℝ (logPartition ν T) η₀ (EuclideanSpace.single i 1)) =
      ∫ x, T x ∂exponentialFamilyMeasure ν T η₀ := by
  have hprob : IsProbabilityMeasure (exponentialFamilyMeasure ν T η₀) :=
    isProbabilityMeasure_exponentialFamilyMeasure (interior_subset hη₀)
  have hT_int : Integrable T (exponentialFamilyMeasure ν T η₀) :=
    (memLp_exponentialFamilyMeasure hη₀ 2).integrable one_le_two
  ext i
  rw [WithLp.ofLp_toLp, expFamily_mean_coord_eq_partial_logPartition hη₀ i]
  exact ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hT_int)

/-- **1D Mean Identity `A'(η₀) = 𝔼_{η₀}[T(X)]`** (Wasserman, Theorem 9.47). -/
theorem expFamily_mean_eq_deriv_logPartition {X : Type*} [MeasurableSpace X]
    {ν : Measure X} [NeZero ν] {T : X → ℝ} {η₀ : ℝ}
    (hη₀ : η₀ ∈ interior (naturalParameterSpace ν T)) :
    deriv (logPartition ν T) η₀ = ∫ x, T x ∂exponentialFamilyMeasure ν T η₀ := by
  have hfderiv := (expFamily_hasFDerivAt_and_second_deriv hη₀).left.hasDerivAt
  simpa using hfderiv.deriv

/-- **Covariance Identity via Second Log-Partition Derivative** (Wasserman, Theorem 9.47):
`D² A(η₀)(u, v) = Cov_{η₀}(⟪T(X), u⟫, ⟪T(X), v⟫)`. -/
theorem expFamily_cov_eq_second_fderiv_logPartition {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {ν : Measure X} [NeZero ν] {T : X → E} {η₀ : E}
    (hη₀ : η₀ ∈ interior (naturalParameterSpace ν T)) (u v : E) :
    fderiv ℝ (fderiv ℝ (logPartition ν T)) η₀ u v =
      cov[fun x ↦ ⟪T x, u⟫, fun x ↦ ⟪T x, v⟫; exponentialFamilyMeasure ν T η₀] :=
  (expFamily_hasFDerivAt_and_second_deriv hη₀).right.right u v

/-- **Covariance Matrix Equals Hessian of Log-Partition Function `∇²A(η₀) = Cov_{η₀}(T(X))`**
(Wasserman, Theorem 9.47). -/
theorem expFamily_covMatrix_eq_hessian_logPartition {X : Type*} [MeasurableSpace X] {p : ℕ}
    {ν : Measure X} [NeZero ν] {T : X → EuclideanSpace ℝ (Fin p)} {η₀ : EuclideanSpace ℝ (Fin p)}
    (hη₀ : η₀ ∈ interior (naturalParameterSpace ν T)) :
    Matrix.of (fun i j : Fin p ↦
      fderiv ℝ (fderiv ℝ (logPartition ν T)) η₀
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) =
      covMatrix ((exponentialFamilyMeasure ν T η₀).map T) := by
  have hprob : IsProbabilityMeasure (exponentialFamilyMeasure ν T η₀) :=
    isProbabilityMeasure_exponentialFamilyMeasure (interior_subset hη₀)
  have hT_mem : MemLp T 2 (exponentialFamilyMeasure ν T η₀) :=
    memLp_exponentialFamilyMeasure hη₀ 2
  have hae : AEMeasurable T (exponentialFamilyMeasure ν T η₀) :=
    hT_mem.aestronglyMeasurable.aemeasurable
  ext i j
  rw [Matrix.of_apply, expFamily_cov_eq_second_fderiv_logPartition hη₀
    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1), covMatrix_apply]
  have hproj_eq : ∀ (k : Fin p) (x : X),
      ⟪T x, EuclideanSpace.single k (1 : ℝ)⟫ = T x k := fun k x ↦ by
    rw [EuclideanSpace.inner_single_right]; simp
  simp_rw [hproj_eq]
  have hci : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin p) ↦ y i)
      ((exponentialFamilyMeasure ν T η₀).map T) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.aestronglyMeasurable
  have hcj : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin p) ↦ y j)
      ((exponentialFamilyMeasure ν T η₀).map T) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.aestronglyMeasurable
  exact (covariance_map hci hcj hae).symm

/-- **1D Variance Identity `A''(η₀) = Var_{η₀}(T(X))`** (Wasserman, Theorem 9.47). -/
theorem expFamily_var_eq_second_deriv_logPartition {X : Type*} [MeasurableSpace X]
    {ν : Measure X} [NeZero ν] {T : X → ℝ} {η₀ : ℝ}
    (hη₀ : η₀ ∈ interior (naturalParameterSpace ν T)) :
    deriv (deriv (logPartition ν T)) η₀ = Var[T; exponentialFamilyMeasure ν T η₀] := by
  have hsec := (expFamily_hasFDerivAt_and_second_deriv hη₀).right.left
  have hderiv_eq : (fun t : ℝ ↦ deriv (logPartition ν T) t) =
      fun t : ℝ ↦ fderiv ℝ (logPartition ν T) t 1 := rfl
  have hcomp := ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).hasFDerivAt (x := fderiv ℝ
    (logPartition ν T) η₀)).comp η₀ hsec
  have h2 : HasDerivAt (fun t : ℝ ↦ deriv (logPartition ν T) t)
      (fderiv ℝ (fderiv ℝ (logPartition ν T)) η₀ 1 1) η₀ := by
    rw [hderiv_eq]
    exact hcomp.hasDerivAt
  rw [h2.deriv, expFamily_cov_eq_second_fderiv_logPartition hη₀ 1 1]
  have hprob : IsProbabilityMeasure (exponentialFamilyMeasure ν T η₀) :=
    isProbabilityMeasure_exponentialFamilyMeasure (interior_subset hη₀)
  have hae : AEMeasurable T (exponentialFamilyMeasure ν T η₀) :=
    (memLp_exponentialFamilyMeasure hη₀ 2).aestronglyMeasurable.aemeasurable
  have h_id : (fun x ↦ ⟪T x, (1 : ℝ)⟫) = T := by
    ext x; simp
  rw [h_id, covariance_self hae]

/-- **Positive Semidefiniteness of the Log-Partition Hessian** (Wasserman, Theorem 9.47). -/
theorem expFamily_hessian_posSemidef {X : Type*} [MeasurableSpace X] {p : ℕ}
    {ν : Measure X} [NeZero ν] {T : X → EuclideanSpace ℝ (Fin p)} {η₀ : EuclideanSpace ℝ (Fin p)}
    (hη₀ : η₀ ∈ interior (naturalParameterSpace ν T)) :
    (Matrix.of (fun i j : Fin p ↦
      fderiv ℝ (fderiv ℝ (logPartition ν T)) η₀
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))).PosSemidef := by
  have hprob : IsProbabilityMeasure (exponentialFamilyMeasure ν T η₀) :=
    isProbabilityMeasure_exponentialFamilyMeasure (interior_subset hη₀)
  rw [expFamily_covMatrix_eq_hessian_logPartition hη₀]
  exact posSemidef_covMatrix_map (memLp_exponentialFamilyMeasure hη₀ 2)

end ExponentialFamilies

end SufficiencyRaoBlackwellExpFamily

section ProfileLikelihoodEquivariance

open Set

/-- **Profile (Induced) Likelihood** for a general parameter transformation `g : Θ → Ψ`
(Wasserman, Theorem 9.14 / Zehna's Theorem): `L*(ψ; x) = sup_{θ : g(θ) = ψ} f(θ; x)`. -/
noncomputable def profileLikelihood {Θ Ψ X : Type*} (f : Θ → X → ℝ) (g : Θ → Ψ)
    (ψ : Ψ) (x : X) : ℝ :=
  sSup {r | ∃ θ, g θ = ψ ∧ f θ x = r}

theorem profileLikelihood_apply_eq_of_isMLE {Θ Ψ X : Type*} {f : Θ → X → ℝ}
    {θ_hat : X → Θ} (h : IsMLE f θ_hat) (g : Θ → Ψ) (x : X) :
    profileLikelihood f g (g (θ_hat x)) x = f (θ_hat x) x := by
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨f (θ_hat x) x, θ_hat x, rfl, rfl⟩ ?_
    rintro r ⟨θ, _, rfl⟩
    exact h x θ
  · refine le_csSup ?_ ⟨θ_hat x, rfl, rfl⟩
    exact ⟨f (θ_hat x) x, fun r ⟨θ, _, hr⟩ ↦ hr ▸ h x θ⟩

/-- **Zehna's Equivariance on `Set.range g`** (Wasserman, Theorem 9.14):
for any many-to-one transformation `g : Θ → Ψ`, `g (θ_hat x)` maximizes the profile
likelihood over all values `ψ ∈ Set.range g`. -/
theorem isMLE_profileLikelihood_on_range {Θ Ψ X : Type*} {f : Θ → X → ℝ}
    {θ_hat : X → Θ} (h : IsMLE f θ_hat) (g : Θ → Ψ) :
    ∀ x ψ, ψ ∈ Set.range g →
      profileLikelihood f g ψ x ≤ profileLikelihood f g (g (θ_hat x)) x := by
  rintro x ψ ⟨θ, rfl⟩
  rw [profileLikelihood_apply_eq_of_isMLE h g x]
  refine csSup_le ⟨f θ x, θ, rfl, rfl⟩ ?_
  rintro r ⟨θ', _, rfl⟩
  exact h x θ'

/-- **Equivariance of the MLE via Profile Likelihood** (Wasserman, Theorem 9.14):
for any surjective map `g : Θ → Ψ`, `g ∘ θ_hat` is an MLE of `profileLikelihood f g`. -/
theorem isMLE_profileLikelihood_of_surjective {Θ Ψ X : Type*} {f : Θ → X → ℝ}
    {θ_hat : X → Θ} (h : IsMLE f θ_hat) {g : Θ → Ψ} (hg : Function.Surjective g) :
    IsMLE (profileLikelihood f g) (fun x ↦ g (θ_hat x)) :=
  fun x ψ ↦ isMLE_profileLikelihood_on_range h g x ψ (hg ψ)

/-- **Equivariance of the MLE via Profile Likelihood for Nonnegative Likelihoods**
(Wasserman, Theorem 9.14): for any (possibly non-surjective) `g : Θ → Ψ` and likelihood
with `0 ≤ f (θ_hat x) x`, `g ∘ θ_hat` is an MLE of `profileLikelihood f g`. -/
theorem isMLE_profileLikelihood_of_nonneg {Θ Ψ X : Type*} {f : Θ → X → ℝ}
    {θ_hat : X → Θ} (h : IsMLE f θ_hat) (hnn : ∀ x, 0 ≤ f (θ_hat x) x) (g : Θ → Ψ) :
    IsMLE (profileLikelihood f g) (fun x ↦ g (θ_hat x)) := by
  intro x ψ
  by_cases hne : ∃ θ, g θ = ψ
  · exact isMLE_profileLikelihood_on_range h g x ψ hne
  · rw [profileLikelihood_apply_eq_of_isMLE h g x]
    have hempty : {r : ℝ | ∃ θ, g θ = ψ ∧ f θ x = r} = ∅ := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro θ hθ _
      exact hne ⟨θ, hθ⟩
    rw [profileLikelihood, hempty, Real.sSup_empty]
    exact hnn x

end ProfileLikelihoodEquivariance

section MethodOfMomentsIFT

open Matrix Set
open scoped RealInnerProductSpace

private noncomputable def matrixCLE {k : ℕ} (J : Matrix (Fin k) (Fin k) ℝ) (hJ : IsUnit J.det) :
    EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k) :=
  { toLinearMap := J.toEuclideanLin
    invFun := J⁻¹.toEuclideanLin
    left_inv := fun x ↦ by
      ext i
      change (J⁻¹ *ᵥ (J *ᵥ x.ofLp)) i = x i
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul J hJ, Matrix.one_mulVec]
    right_inv := fun y ↦ by
      ext i
      change (J *ᵥ (J⁻¹ *ᵥ y.ofLp)) i = y i
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv J hJ, Matrix.one_mulVec]
    continuous_toFun := J.toEuclideanLin.continuous_of_finiteDimensional
    continuous_invFun := J⁻¹.toEuclideanLin.continuous_of_finiteDimensional }

/-- **Existence, Consistency & Asymptotic Normality of Method of Moments Estimators**
(Wasserman, Theorem 9.6): given i.i.d. observations `X_i ~ P θ₀` with `2k` finite moments and
invertible strict Jacobian `J` of `popMomentVec P k` at `θ₀`, the inverse function theorem
constructs a local neighborhood `U ∈ 𝓝 (popMomentVec P k θ₀)` and measurable estimators
`θ_hat n : (Fin n → ℝ) → EuclideanSpace ℝ (Fin k)` that solve the moment equations with
probability tending to `1`, are weakly consistent for `θ₀`, and satisfy
`√n (θ_hat n - θ₀) →ᵈ N(0, J⁻¹ Σ_M (J⁻¹)ᵀ)`. -/
theorem methodOfMoments_exists_consistent_and_asymptotically_normal {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {μ' : Measure Ω'}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] {k : ℕ}
    {P : EuclideanSpace ℝ (Fin k) → Measure ℝ} {θ₀ : EuclideanSpace ℝ (Fin k)}
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X μ) (hX : ∀ i, HasLaw (X i) (P θ₀) μ)
    (hmom : ∀ j : Fin k, MemLp (fun y : ℝ ↦ y ^ (j.val + 1)) 2 (P θ₀))
    {J : Matrix (Fin k) (Fin k) ℝ} (hJ : IsUnit J.det)
    (hm_strict : HasStrictFDerivAt (popMomentVec P k)
      J.toEuclideanLin.toContinuousLinearMap θ₀)
    {W : Ω' → EuclideanSpace ℝ (Fin k)}
    (hW : HasLaw W (multivariateGaussian 0
      (J⁻¹ * TauCeti.covMatrix ((P θ₀).map
        (fun x : ℝ ↦ WithLp.toLp 2 (fun j : Fin k ↦ x ^ (j.val + 1)))) * (J⁻¹)ᵀ)) μ') :
    ∃ (U : Set (EuclideanSpace ℝ (Fin k)))
      (θ_hat : ∀ n, (Fin n → ℝ) → EuclideanSpace ℝ (Fin k)),
      U ∈ 𝓝 (popMomentVec P k θ₀) ∧
        (∀ n, IsMethodOfMomentsOn P k U (θ_hat n)) ∧
        Tendsto (fun n ↦ μ {ω | popMomentVec P k
          (θ_hat n (fun i : Fin n ↦ X i.val ω)) ≠
            sampleMomentVec k (fun i : Fin n ↦ X i.val ω)}) atTop (𝓝 0) ∧
        Ch06.IsWeaklyConsistent μ (fun n ω ↦ θ_hat n (fun i : Fin n ↦ X i.val ω)) θ₀ ∧
        TendstoInDistribution
          (fun (n : ℕ) ω ↦ √(n : ℝ) • (θ_hat n (fun i : Fin n ↦ X i.val ω) - θ₀))
          atTop W (fun _ ↦ μ) μ' := by
  classical
  let e := matrixCLE J hJ
  have he_coe : (e : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)) =
      J.toEuclideanLin.toContinuousLinearMap := rfl
  have hm_strict' : HasStrictFDerivAt (popMomentVec P k)
      (e : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)) θ₀ :=
    he_coe.symm ▸ hm_strict
  let φ := hm_strict'.toOpenPartialHomeomorph (popMomentVec P k)
  let U : Set (EuclideanSpace ℝ (Fin k)) := φ.target
  let S : Set (EuclideanSpace ℝ (Fin k)) := φ.source
  let g : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) :=
    fun α ↦ if α ∈ U then φ.symm α else θ₀
  let θ_hat : ∀ n, (Fin n → ℝ) → EuclideanSpace ℝ (Fin k) :=
    fun _ x ↦ g (sampleMomentVec k x)
  have hU_open : IsOpen U := φ.open_target
  have hU_mem : popMomentVec P k θ₀ ∈ U :=
    hm_strict'.image_mem_toOpenPartialHomeomorph_target
  have hU_nhds : U ∈ 𝓝 (popMomentVec P k θ₀) := hU_open.mem_nhds hU_mem
  have hθ₀_mem : θ₀ ∈ S := hm_strict'.mem_toOpenPartialHomeomorph_source
  have hg_contOn : ContinuousOn g U := by
    refine φ.continuousOn_symm.congr fun α hα ↦ ?_
    change (if α ∈ U then φ.symm α else θ₀) = φ.symm α
    split_ifs with h
    · rfl
    · exact absurd hα h
  have hg_inv : ∀ θ ∈ S, g (popMomentVec P k θ) = θ := by
    intro θ hθ
    have hm_map : popMomentVec P k θ ∈ U := φ.map_source hθ
    change (if popMomentVec P k θ ∈ U then φ.symm (popMomentVec P k θ) else θ₀) = θ
    split_ifs
    exact φ.left_inv hθ
  have hmg_all : ∀ α ∈ U, popMomentVec P k (g α) = α := by
    intro α hα
    change popMomentVec P k (if α ∈ U then φ.symm α else θ₀) = α
    split_ifs
    exact φ.right_inv hα
  have hmg : ∀ᶠ α in 𝓝 (popMomentVec P k θ₀), popMomentVec P k (g α) = α :=
    Filter.eventually_of_mem hU_nhds hmg_all
  have hMoM : ∀ n, IsMethodOfMomentsOn P k U (θ_hat n) := fun _ x hx ↦ hmg_all _ hx
  have hmem : ∀ n (x : Fin n → ℝ), sampleMomentVec k x ∈ U → θ_hat n x ∈ S := by
    intro _ x hx
    change (if sampleMomentVec k x ∈ U then φ.symm (sampleMomentVec k x) else θ₀) ∈ S
    split_ifs
    exact φ.map_target hx
  have hg_meas : Measurable g := by
    refine measurable_of_isOpen fun V hV ↦ ?_
    have hpre : g ⁻¹' V = (U ∩ g ⁻¹' V) ∪ (if θ₀ ∈ V then Uᶜ else ∅) := by
      ext α
      by_cases hα : α ∈ U <;> by_cases hθ : θ₀ ∈ V <;> simp [g, hα, hθ]
    rw [hpre]
    have hopen : IsOpen (U ∩ g ⁻¹' V) := hg_contOn.isOpen_inter_preimage hU_open hV
    have hrest : MeasurableSet (if θ₀ ∈ V then Uᶜ else ∅) := by
      split_ifs
      · exact hU_open.measurableSet.compl
      · exact MeasurableSet.empty
    exact hopen.measurableSet.union hrest
  have h_sample_meas : ∀ n,
      AEMeasurable (fun ω ↦ sampleMomentVec k (fun i : Fin n ↦ X i.val ω)) μ := fun n ↦ by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin k ↦ ℝ)).measurable.comp_aemeasurable
      (aemeasurable_pi_iff.mpr fun j ↦ ?_)
    simp only [sampleMoment, Fintype.card_fin]
    exact (Finset.aemeasurable_fun_sum (Finset.univ : Finset (Fin n)) fun i _ ↦
      (measurable_id.pow_const (j.val + 1)).comp_aemeasurable
        (hX i.val).aemeasurable).const_smul ((n : ℝ)⁻¹)
  have hmeas : ∀ n, AEMeasurable (fun ω ↦ θ_hat n (fun i : Fin n ↦ X i.val ω)) μ := fun n ↦
    hg_meas.comp_aemeasurable (h_sample_meas n)
  have hP0 : IsProbabilityMeasure (P θ₀) := by
    rw [← (hX 0).map_eq]
    exact (Measure.isProbabilityMeasure_map_iff (hX 0).aemeasurable).mpr inferInstance
  have hm_tendsto := sampleMomentVec_tendstoInMeasure (k := k) hindep hX
    (fun j ↦ (hmom j).integrable one_le_two)
  obtain ⟨r, hr, hball_U⟩ := Metric.mem_nhds_iff.mp hU_nhds
  have hsol_prob : Tendsto (fun n ↦ μ {ω | popMomentVec P k
      (θ_hat n (fun i : Fin n ↦ X i.val ω)) ≠
        sampleMomentVec k (fun i : Fin n ↦ X i.val ω)}) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((tendstoInMeasure_iff_dist.mp hm_tendsto) r hr) (fun _ ↦ bot_le) fun n ↦ ?_
    refine measure_mono fun ω hω ↦ ?_
    simp only [Set.mem_ofPred_eq] at hω ⊢
    by_contra! hlt
    exact hω (hMoM n _ (hball_U hlt))
  have hcons := methodOfMoments_weakly_consistent (θ_hat := θ_hat) hindep hX
    (fun j ↦ (hmom j).integrable one_le_two) hU_nhds hθ₀_mem (hg_contOn.continuousAt hU_nhds)
    hg_inv (Eventually.of_forall hMoM) (Eventually.of_forall hmem)
  have hnorm := methodOfMoments_asymptotically_normal_of_jacobian (θ_hat := θ_hat) hindep hX
    hmom hU_nhds hθ₀_mem hJ hm_strict.hasFDerivAt hg_contOn hg_inv hmg
    (Eventually.of_forall hMoM) (Eventually.of_forall hmem) hmeas hW
  exact ⟨U, θ_hat, hU_nhds, hMoM, hsol_prob, hcons, hnorm⟩

end MethodOfMomentsIFT

section UniformLLNAndCompactMLE

open Set

private lemma exists_countable_dense_of_isCompact {Θ : Type*} [PseudoMetricSpace Θ]
    {K : Set Θ} (hK : IsCompact K) (hKne : K.Nonempty) :
    ∃ D : ℕ → Θ, (∀ m, D m ∈ K) ∧ ∀ θ ∈ K, ∀ r > 0, ∃ m, dist (D m) θ < r := by
  have htb : TotallyBounded K := hK.totallyBounded
  choose t ht_sub ht_fin ht_cov using fun j : ℕ ↦
    Metric.finite_approx_of_totallyBounded htb ((j : ℝ) + 1)⁻¹ (by positivity)
  let S : Set Θ := ⋃ j : ℕ, t j
  have hS_count : S.Countable := Set.countable_iUnion fun j ↦ (ht_fin j).countable
  have hS_sub : S ⊆ K := Set.iUnion_subset ht_sub
  have hS_ne : S.Nonempty := by
    obtain ⟨θ₀, hθ₀⟩ := hKne
    have hcov := ht_cov 0 hθ₀
    simp only [Set.mem_iUnion, exists_prop] at hcov
    obtain ⟨y, hy, _⟩ := hcov
    exact ⟨y, Set.mem_iUnion.mpr ⟨0, hy⟩⟩
  obtain ⟨D, hD_eq⟩ := hS_count.exists_eq_range hS_ne
  refine ⟨D, fun m ↦ hS_sub (hD_eq ▸ Set.mem_range_self m), fun θ hθ r hr ↦ ?_⟩
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hr
  have hcov := ht_cov j hθ
  simp only [Set.mem_iUnion, Metric.mem_ball, exists_prop] at hcov
  obtain ⟨y, hy_t, hy_dist⟩ := hcov
  have hy_S : y ∈ S := Set.mem_iUnion.mpr ⟨j, hy_t⟩
  rw [hD_eq] at hy_S
  obtain ⟨m, rfl⟩ := hy_S
  rw [dist_comm] at hy_dist
  refine ⟨m, hy_dist.trans ?_⟩
  simpa only [one_div] using hj

/-- **Uniform Weak Law of Large Numbers over Compact Parameter Sets** (Wasserman, §9.5 / Thm. 9.13
ingredient): if `K` is compact, `φ θ a` is measurable in `a` for each `θ ∈ K`, continuous in `θ` on
`K` for every `a`, and dominated by a `ν`-integrable envelope `M`, then the sample average of
`φ θ (X_i)` converges uniformly over `θ ∈ K` in probability to `𝔼[φ θ]`. -/
theorem uniform_lln_of_compact {Ω Θ α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [PseudoMetricSpace Θ] {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure α}
    {K : Set Θ} (hK : IsCompact K) {X : ℕ → Ω → α}
    (hindep : iIndepFun X μ) (hX : ∀ i, HasLaw (X i) ν μ)
    {φ : Θ → α → ℝ} (hmeas : ∀ θ ∈ K, Measurable (φ θ))
    (hcont : ∀ a, ContinuousOn (fun θ ↦ φ θ a) K)
    {M : α → ℝ} (hM_int : Integrable M ν) (hM_bd : ∀ θ ∈ K, ∀ a, |φ θ a| ≤ M a) :
    ∀ ε > 0, Tendsto (fun (n : ℕ) ↦ μ {ω | ∃ θ ∈ K,
      ε ≤ |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, φ θ (X i ω) - ∫ a, φ θ a ∂ν|})
      atTop (𝓝 0) := by
  intro ε hε
  classical
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp only [Set.mem_empty_iff_false, false_and, exists_false, Set.ofPred_false, measure_empty]
    exact tendsto_const_nhds
  obtain ⟨D, hDK, hD_dense⟩ := exists_countable_dense_of_isCompact hK hKne
  have hν_prob : IsProbabilityMeasure ν := by
    rw [← (hX 0).map_eq]
    exact (Measure.isProbabilityMeasure_map_iff (hX 0).aemeasurable).mpr inferInstance
  have hint_φ : ∀ θ ∈ K, Integrable (φ θ) ν := fun θ hθ ↦
    hM_int.mono' (hmeas θ hθ).aestronglyMeasurable
      (ae_of_all _ fun a ↦ by simpa [Real.norm_eq_abs] using hM_bd θ hθ a)
  let w : Θ → ℕ → α → ℝ := fun θ k a ↦
    (⨆ m : ℕ, if dist (D m) θ < ((k : ℝ) + 1)⁻¹
      then ENNReal.ofReal |φ (D m) a - φ θ a| else 0).toReal
  have hw_meas : ∀ θ ∈ K, ∀ k, Measurable (w θ k) := fun θ hθ k ↦ by
    refine ENNReal.measurable_toReal.comp (Measurable.iSup fun m ↦ ?_)
    by_cases hm : dist (D m) θ < ((k : ℝ) + 1)⁻¹
    · simp only [hm, ↓reduceIte]
      exact (((hmeas (D m) (hDK m)).sub (hmeas θ hθ)).norm).ennreal_ofReal
    · simp only [hm, ↓reduceIte, measurable_const]
  have hw_nonneg : ∀ θ k a, 0 ≤ w θ k a := fun _ _ _ ↦ ENNReal.toReal_nonneg
  have hw_le_env : ∀ θ ∈ K, ∀ k a, w θ k a ≤ 2 * M a := fun θ hθ k a ↦ by
    have hM_nn : 0 ≤ M a := (abs_nonneg (φ θ a)).trans (hM_bd θ hθ a)
    have hsup_le : (⨆ m : ℕ, if dist (D m) θ < ((k : ℝ) + 1)⁻¹
        then ENNReal.ofReal |φ (D m) a - φ θ a| else 0) ≤ ENNReal.ofReal (2 * M a) := by
      refine iSup_le fun m ↦ ?_
      split_ifs
      · refine ENNReal.ofReal_le_ofReal ?_
        calc |φ (D m) a - φ θ a| ≤ |φ (D m) a| + |φ θ a| := abs_sub _ _
          _ ≤ M a + M a := add_le_add (hM_bd (D m) (hDK m) a) (hM_bd θ hθ a)
          _ = 2 * M a := by ring
      · exact bot_le
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hsup_le).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hw_int : ∀ θ ∈ K, ∀ k, Integrable (w θ k) ν := fun θ hθ k ↦
    (hM_int.const_mul 2).mono' (hw_meas θ hθ k).aestronglyMeasurable
      (ae_of_all _ fun a ↦ by
        rw [Real.norm_of_nonneg (hw_nonneg θ k a)]
        exact hw_le_env θ hθ k a)
  have hw_bound : ∀ θ ∈ K, ∀ θ' ∈ K, ∀ (k : ℕ), dist θ' θ < ((k : ℝ) + 1)⁻¹ →
      ∀ a, |φ θ' a - φ θ a| ≤ w θ k a := by
    intro θ hθ θ' hθ' k hdist a
    refine le_of_forall_pos_lt_add fun η hη ↦ ?_
    obtain ⟨δ, hδ, hδ_cont⟩ := Metric.continuousWithinAt_iff.mp (hcont a θ' hθ') η hη
    let r : ℝ := min δ (((k : ℝ) + 1)⁻¹ - dist θ' θ)
    have hr : 0 < r := lt_min hδ (sub_pos.mpr hdist)
    obtain ⟨m, hm⟩ := hD_dense θ' hθ' r hr
    have hm_ball : dist (D m) θ < ((k : ℝ) + 1)⁻¹ := by
      calc dist (D m) θ ≤ dist (D m) θ' + dist θ' θ := dist_triangle _ _ _
        _ < r + dist θ' θ := by gcongr
        _ ≤ (((k : ℝ) + 1)⁻¹ - dist θ' θ) + dist θ' θ := by gcongr; exact min_le_right _ _
        _ = ((k : ℝ) + 1)⁻¹ := sub_add_cancel _ _
    have hm_diff : |φ (D m) a - φ θ' a| < η := by
      simpa only [Real.dist_eq] using hδ_cont (hDK m) (hm.trans_le (min_le_left _ _))
    have htri : |φ θ' a - φ θ a| < |φ (D m) a - φ θ a| + η := by
      calc |φ θ' a - φ θ a| ≤ |φ (D m) a - φ θ' a| + |φ (D m) a - φ θ a| := by
            simpa only [abs_sub_comm (φ θ' a)] using abs_sub_le (φ θ' a) (φ (D m) a) (φ θ a)
        _ < η + |φ (D m) a - φ θ a| := by gcongr
        _ = |φ (D m) a - φ θ a| + η := add_comm _ _
    have hle_w : |φ (D m) a - φ θ a| ≤ w θ k a := by
      have hterm : ENNReal.ofReal |φ (D m) a - φ θ a| ≤
          ⨆ m' : ℕ, if dist (D m') θ < ((k : ℝ) + 1)⁻¹
            then ENNReal.ofReal |φ (D m') a - φ θ a| else 0 := by
        calc ENNReal.ofReal |φ (D m) a - φ θ a|
            = if dist (D m) θ < ((k : ℝ) + 1)⁻¹
                then ENNReal.ofReal |φ (D m) a - φ θ a| else 0 := by simp [hm_ball]
          _ ≤ _ := le_iSup (fun m' : ℕ ↦ if dist (D m') θ < ((k : ℝ) + 1)⁻¹
              then ENNReal.ofReal |φ (D m') a - φ θ a| else 0) m
      have hne_top : (⨆ m' : ℕ, if dist (D m') θ < ((k : ℝ) + 1)⁻¹
          then ENNReal.ofReal |φ (D m') a - φ θ a| else 0) ≠ ⊤ := by
        refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := 2 * M a))
          (iSup_le fun m' ↦ ?_)
        split_ifs
        · refine ENNReal.ofReal_le_ofReal ?_
          calc |φ (D m') a - φ θ a| ≤ |φ (D m') a| + |φ θ a| := abs_sub _ _
            _ ≤ M a + M a := add_le_add (hM_bd (D m') (hDK m') a) (hM_bd θ hθ a)
            _ = 2 * M a := by ring
        · exact bot_le
      simpa only [ENNReal.toReal_ofReal (abs_nonneg _)] using ENNReal.toReal_mono hne_top hterm
    linarith
  have hw_tend_int : ∀ θ ∈ K, Tendsto (fun k ↦ ∫ a, w θ k a ∂ν) atTop (𝓝 0) := by
    intro θ hθ
    have hlim_zero : (∫ _a : α, (0 : ℝ) ∂ν) = 0 := by simp
    rw [← hlim_zero]
    refine tendsto_integral_of_dominated_convergence (fun a ↦ 2 * M a)
      (fun k ↦ (hw_meas θ hθ k).aestronglyMeasurable) (hM_int.const_mul 2)
      (fun k ↦ ae_of_all _ fun a ↦ by
        rw [Real.norm_of_nonneg (hw_nonneg θ k a)]
        exact hw_le_env θ hθ k a)
      (ae_of_all _ fun a ↦ ?_)
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨δ, hδ, hδ_cont⟩ := Metric.continuousWithinAt_iff.mp (hcont a θ hθ) (η / 2) (half_pos hη)
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    refine ⟨N, fun k hk ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hw_nonneg θ k a)]
    have hk_lt : ((k : ℝ) + 1)⁻¹ < δ := by
      have hk_le : ((k : ℝ) + 1)⁻¹ ≤ ((N : ℝ) + 1)⁻¹ := by
        gcongr
      exact hk_le.trans_lt (by simpa only [one_div] using hN)
    have hsup_le : (⨆ m : ℕ, if dist (D m) θ < ((k : ℝ) + 1)⁻¹
        then ENNReal.ofReal |φ (D m) a - φ θ a| else 0) ≤ ENNReal.ofReal (η / 2) := by
      refine iSup_le fun m ↦ ?_
      split_ifs with hm
      · exact ENNReal.ofReal_le_ofReal
          ((hδ_cont (hDK m) (hm.trans hk_lt)).le)
      · exact bot_le
    have htoReal : w θ k a ≤ η / 2 :=
      (ENNReal.toReal_mono (ENNReal.ofReal_ne_top (r := η / 2)) hsup_le).trans_eq
        (ENNReal.toReal_ofReal (half_pos hη).le)
    linarith
  have hchoose_k : ∀ θ ∈ K, ∃ k : ℕ, ∫ a, w θ k a ∂ν < ε / 4 := fun θ hθ ↦
    ((hw_tend_int θ hθ).eventually (gt_mem_nhds (by positivity))).exists
  choose k_of hk_int_lt using fun (θ : K) ↦ hchoose_k θ.val θ.property
  let rad : Θ → ℝ := fun θ ↦ if h : θ ∈ K then ((k_of ⟨θ, h⟩ : ℝ) + 1)⁻¹ else 1
  have hrad_eq : ∀ θ (hθ : θ ∈ K), rad θ = ((k_of ⟨θ, hθ⟩ : ℝ) + 1)⁻¹ := fun θ hθ ↦ by
    dsimp only [rad]
    split_ifs
    rfl
  let wk : Θ → α → ℝ := fun θ a ↦ if h : θ ∈ K then w θ (k_of ⟨θ, h⟩) a else 0
  have hwk_eq : ∀ θ (hθ : θ ∈ K), wk θ = w θ (k_of ⟨θ, hθ⟩) := fun θ hθ ↦ funext fun a ↦ by
    dsimp only [wk]
    split_ifs
    rfl
  have hcov : K ⊆ ⋃ θ ∈ K, Metric.ball θ (rad θ) := by
    intro θ hθ
    refine Set.mem_iUnion₂.mpr ⟨θ, hθ, Metric.mem_ball_self ?_⟩
    rw [hrad_eq θ hθ]
    positivity
  obtain ⟨S, hSK, hS_fin, hS_cov⟩ := hK.elim_finite_subcover_image
    (fun _ _ ↦ Metric.isOpen_ball) hcov
  let Sf : Finset Θ := hS_fin.toFinset
  have hSf_sub : (Sf : Set Θ) ⊆ K := fun θ hθ ↦ hSK (hS_fin.mem_toFinset.mp hθ)
  let hident : ∀ i, IdentDistrib (X i) (X 0) μ μ := fun i ↦
    ⟨(hX i).aemeasurable, (hX 0).aemeasurable, by rw [(hX i).map_eq, (hX 0).map_eq]⟩
  have hwlln_map : ∀ {ψ : α → ℝ}, Measurable ψ → Integrable ψ ν →
      Tendsto (fun (n : ℕ) ↦ μ {ω | ε / 4 ≤ |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ψ (X i ω) -
        ∫ a, ψ a ∂ν|}) atTop (𝓝 0) := by
    intro ψ hψ_meas hψ_int
    have hXψ_int : Integrable (fun ω ↦ ψ (X 0 ω)) μ := (hX 0).integrable_comp hψ_int
    have hmean : μ[fun ω ↦ ψ (X 0 ω)] = ∫ a, ψ a ∂ν := by
      have hm : AEStronglyMeasurable ψ (μ.map (X 0)) := by
        rw [(hX 0).map_eq]
        exact hψ_meas.aestronglyMeasurable
      rw [← integral_map (hX 0).aemeasurable hm, (hX 0).map_eq]
    have hwlln := Ch05.weak_law_of_large_numbers hXψ_int
      (fun _ _ hij ↦ (hindep.indepFun hij).comp hψ_meas hψ_meas)
      (fun i ↦ (hident i).comp hψ_meas)
    have hlim := (tendstoInMeasure_iff_dist.mp hwlln) (ε / 4) (by positivity)
    refine hlim.congr fun n ↦ ?_
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq, Real.dist_eq, Function.comp_apply, div_eq_mul_inv,
      mul_comm _ (n : ℝ)⁻¹]
    rw [hmean]
  have hsum_tend : Tendsto (fun (n : ℕ) ↦ ∑ θj ∈ Sf,
      (μ {ω | ε / 4 ≤ |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
          φ θj (X i ω) - ∫ a, φ θj a ∂ν|} +
        μ {ω | ε / 4 ≤ |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
          wk θj (X i ω) - ∫ a, wk θj a ∂ν|}))
      atTop (𝓝 0) := by
    have h0 : (∑ _θj ∈ Sf, ((0 : ENNReal) + 0)) = 0 := by simp
    rw [← h0]
    refine tendsto_finsetSum Sf fun θj hθjS ↦ ?_
    have hθjK : θj ∈ K := hSf_sub hθjS
    refine Tendsto.add (hwlln_map (hmeas θj hθjK) (hint_φ θj hθjK)) ?_
    have hψ_meas : Measurable (wk θj) := by
      rw [hwk_eq θj hθjK]
      exact hw_meas θj hθjK (k_of ⟨θj, hθjK⟩)
    have hψ_int : Integrable (wk θj) ν := by
      rw [hwk_eq θj hθjK]
      exact hw_int θj hθjK (k_of ⟨θj, hθjK⟩)
    exact hwlln_map hψ_meas hψ_int
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_tend
    (Eventually.of_forall fun _ ↦ bot_le) (eventually_ge_atTop 1 |>.mono fun n hn1 ↦ ?_)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  calc μ {ω | ∃ θ ∈ K, ε ≤ |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, φ θ (X i ω) - ∫ a, φ θ a ∂ν|}
      ≤ μ (⋃ θj ∈ Sf,
          ({ω | ε / 4 ≤ |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
              φ θj (X i ω) - ∫ a, φ θj a ∂ν|} ∪
            {ω | ε / 4 ≤ |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
              wk θj (X i ω) - ∫ a, wk θj a ∂ν|})) := by
        refine measure_mono fun ω hω ↦ ?_
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_union] at hω ⊢
        obtain ⟨θ, hθK, hbad⟩ := hω
        have hmem_cov := hS_cov hθK
        simp only [Set.mem_iUnion, exists_prop] at hmem_cov
        obtain ⟨θj, hθjS, hball⟩ := hmem_cov
        have hθjSf : θj ∈ Sf := hS_fin.mem_toFinset.mpr hθjS
        have hθjK : θj ∈ K := hSf_sub hθjSf
        refine ⟨θj, hθjSf, ?_⟩
        by_contra! hgood
        obtain ⟨hgood_φ, hgood_w⟩ := hgood
        rw [hwk_eq θj hθjK] at hgood_w
        let kj := k_of ⟨θj, hθjK⟩
        have hball' : dist θ θj < ((kj : ℝ) + 1)⁻¹ := by
          have hb : dist θ θj < rad θj := Metric.mem_ball.mp hball
          rwa [hrad_eq θj hθjK] at hb
        have hdiff_avg : |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, φ θ (X i ω) -
            (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, φ θj (X i ω)| ≤
            (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, w θj kj (X i ω) := by
          rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
            abs_of_pos (inv_pos.mpr hn_pos)]
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hn_pos.le)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
          exact hw_bound θj hθjK θ hθK kj hball' (X i ω)
        have hdiff_int : |∫ a, φ θ a ∂ν - ∫ a, φ θj a ∂ν| ≤ ∫ a, w θj kj a ∂ν := by
          rw [← integral_sub (hint_φ θ hθK) (hint_φ θj hθjK), ← Real.norm_eq_abs]
          refine (norm_integral_le_integral_norm _).trans ?_
          exact integral_mono (hint_φ θ hθK |>.sub (hint_φ θj hθjK) |>.norm)
            (hw_int θj hθjK kj) fun a ↦ hw_bound θj hθjK θ hθK kj hball' a
        have h_w_mean_lt : (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, w θj kj (X i ω) < ε / 2 := by
          have h1 : (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, w θj kj (X i ω) -
              ∫ a, w θj kj a ∂ν < ε / 4 := (abs_lt.mp hgood_w).right
          have h2 : ∫ a, w θj kj a ∂ν < ε / 4 := hk_int_lt ⟨θj, hθjK⟩
          linarith
        have h_int_lt : |∫ a, φ θ a ∂ν - ∫ a, φ θj a ∂ν| < ε / 4 :=
          hdiff_int.trans_lt (hk_int_lt ⟨θj, hθjK⟩)
        have htri : |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, φ θ (X i ω) - ∫ a, φ θ a ∂ν| ≤
            |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, φ θ (X i ω) -
              (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, φ θj (X i ω)| +
            |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, φ θj (X i ω) - ∫ a, φ θj a ∂ν| +
            |∫ a, φ θj a ∂ν - ∫ a, φ θ a ∂ν| := by
          have h1 := abs_sub_le
            ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, φ θ (X i ω))
            ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, φ θj (X i ω))
            (∫ a, φ θj a ∂ν)
          have h2 := abs_sub_le
            ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, φ θ (X i ω))
            (∫ a, φ θj a ∂ν)
            (∫ a, φ θ a ∂ν)
          linarith
        rw [abs_sub_comm (∫ a, φ θj a ∂ν) (∫ a, φ θ a ∂ν)] at htri
        linarith
    _ ≤ ∑ θj ∈ Sf, μ ({ω | ε / 4 ≤ |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
          φ θj (X i ω) - ∫ a, φ θj a ∂ν|} ∪
        {ω | ε / 4 ≤ |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
          wk θj (X i ω) - ∫ a, wk θj a ∂ν|}) :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ θj ∈ Sf, _ := Finset.sum_le_sum fun _ _ ↦ measure_union_le _ _

/-- **Weak Consistency of the MLE on a Compact Parameter Space** (Wasserman, Theorem 9.13):
derives uniform convergence of the normalized log-likelihood ratio via `uniform_lln_of_compact`
and positive KL separation on compact sets `K \ ball θ₀ δ`, proving `θ_hat n →ᵖ θ₀` for
i.i.d. draws `X_i ~ P θ₀`. -/
theorem mle_weakly_consistent_of_compact {Ω Θ α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [PseudoMetricSpace Θ] {P : Θ → Measure α} [∀ θ, IsProbabilityMeasure (P θ)]
    {ν : Measure α} [SigmaFinite ν] {f : Θ → α → ℝ} {K : Set Θ} (hK : IsCompact K)
    {θ₀ : Θ} (hθ₀ : θ₀ ∈ K)
    (hdens : ∀ θ ∈ K, TauCeti.HasDensity (P θ) ν (f θ))
    (hpos : ∀ θ ∈ K, ∀ a, 0 < f θ a)
    (hident : ∀ θ ∈ K, θ ≠ θ₀ → P θ ≠ P θ₀)
    (hcont : ∀ a, ContinuousOn (fun θ ↦ f θ a) K)
    (hmeas_f : ∀ θ ∈ K, Measurable (f θ))
    {M : α → ℝ} (hM_int : Integrable M (P θ₀))
    (hM_bd : ∀ θ ∈ K, ∀ a, |Real.log (f θ a / f θ₀ a)| ≤ M a)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → α}
    (hindep : iIndepFun X μ) (hX : ∀ i, HasLaw (X i) (P θ₀) μ)
    {θ_hat : ∀ n, (Fin n → α) → Θ}
    (hmem : ∀ᶠ n in atTop, ∀ x : Fin n → α, θ_hat n x ∈ K)
    (hmle : ∀ᶠ n in atTop, ∀ x : Fin n → α, ∀ θ ∈ K,
      likelihoodProd f θ x ≤ likelihoodProd f (θ_hat n x) x) :
    Ch06.IsWeaklyConsistent μ (fun n ω ↦ θ_hat n (fun i : Fin n ↦ X i.val ω)) θ₀ := by
  let φ : Θ → α → ℝ := fun θ a ↦ Real.log (f θ a / f θ₀ a)
  have hφ_meas : ∀ θ ∈ K, Measurable (φ θ) := fun θ hθ ↦
    ((hmeas_f θ hθ).div (hmeas_f θ₀ hθ₀)).log
  have hφ_cont : ∀ a, ContinuousOn (fun θ ↦ φ θ a) K := fun a ↦ by
    refine ContinuousOn.log ((hcont a).div continuousOn_const fun _ _ ↦ (hpos θ₀ hθ₀ a).ne')
      fun θ hθ ↦ div_ne_zero (hpos θ hθ a).ne' (hpos θ₀ hθ₀ a).ne'
  have hunif := uniform_lln_of_compact hK hindep hX hφ_meas hφ_cont hM_int hM_bd
  have hkl_cont : ContinuousOn (fun θ ↦ ∫ a, Real.log (f θ₀ a / f θ a) ∂P θ₀) K := by
    refine continuousOn_of_dominated
      (fun θ hθ ↦ ((hmeas_f θ₀ hθ₀).div (hmeas_f θ hθ)).log.aestronglyMeasurable)
      (fun θ hθ ↦ ae_of_all _ fun a ↦ ?_) hM_int (ae_of_all _ fun a ↦ ?_)
    · rw [Real.norm_eq_abs, ← inv_div, Real.log_inv, abs_neg]
      exact hM_bd θ hθ a
    · refine ContinuousOn.log
        (continuousOn_const.div (hcont a) fun θ hθ ↦ (hpos θ hθ a).ne')
        fun θ hθ ↦ div_ne_zero (hpos θ₀ hθ₀ a).ne' (hpos θ hθ a).ne'
  rw [Ch06.IsWeaklyConsistent, tendstoInMeasure_iff_dist]
  intro δ hδ
  let Kδ : Set Θ := K \ Metric.ball θ₀ δ
  have hKδ_compact : IsCompact Kδ := hK.diff Metric.isOpen_ball
  rcases Kδ.eq_empty_or_nonempty with hKδ_empty | hKδ_ne
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hmem] with n hn_mem
    have hset_empty : {ω | δ ≤ dist (θ_hat n (fun i : Fin n ↦ X i.val ω)) θ₀} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      by_contra! hle
      have hin : θ_hat n (fun i : Fin n ↦ X i.val ω) ∈ Kδ :=
        ⟨hn_mem _, fun hball ↦ hle.not_gt (Metric.mem_ball.mp hball)⟩
      rw [hKδ_empty] at hin
      exact hin
    rw [hset_empty, measure_empty]
  obtain ⟨θ_star, hθ_star_mem, hθ_star_min⟩ :=
    hKδ_compact.exists_isMinOn hKδ_ne (hkl_cont.mono Set.sdiff_subset)
  let η : ℝ := ∫ a, Real.log (f θ₀ a / f θ_star a) ∂P θ₀
  have hint_star : Integrable (fun a ↦ Real.log (f θ₀ a / f θ_star a)) (P θ₀) := by
    have hm : Measurable (fun a ↦ Real.log (f θ₀ a / f θ_star a)) :=
      ((hmeas_f θ₀ hθ₀).div (hmeas_f θ_star hθ_star_mem.1)).log
    refine hM_int.mono' hm.aestronglyMeasurable (ae_of_all _ fun a ↦ ?_)
    rw [Real.norm_eq_abs, ← inv_div, Real.log_inv, abs_neg]
    exact hM_bd θ_star hθ_star_mem.1 a
  have hθ_star_ne : θ_star ≠ θ₀ := by
    intro heq
    have hin := hθ_star_mem.2
    rw [heq] at hin
    exact hin (Metric.mem_ball_self hδ)
  have hη_pos : 0 < η := integral_log_div_pos_of_ne (hdens θ₀ hθ₀)
    (hdens θ_star hθ_star_mem.1) (ae_of_all _ (hpos θ_star hθ_star_mem.1))
    hint_star (hident θ_star hθ_star_mem.1 hθ_star_ne).symm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hunif η hη_pos)
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [hmem, hmle, eventually_ge_atTop 1] with n hn_mem hn_mle hn1
  refine measure_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  let x : Fin n → α := fun i ↦ X i.val ω
  have hxK : θ_hat n x ∈ K := hn_mem x
  refine ⟨θ_hat n x, hxK, ?_⟩
  have h_sum_eq : (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, φ (θ_hat n x) (X i ω) =
      (n : ℝ)⁻¹ * (logLikelihoodSum f (θ_hat n x) x - logLikelihoodSum f θ₀ x) := by
    congr 1
    rw [← Fin.sum_univ_eq_sum_range]
    simp only [logLikelihoodSum, φ, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact Real.log_div (hpos (θ_hat n x) hxK (x i)).ne' (hpos θ₀ hθ₀ (x i)).ne'
  have h_int_eq : -∫ a, φ (θ_hat n x) a ∂P θ₀ =
      ∫ a, Real.log (f θ₀ a / f (θ_hat n x) a) ∂P θ₀ := by
    rw [← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun a ↦ ?_)
    simp only [φ]
    rw [← Real.log_inv, inv_div]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hlog_mle : logLikelihoodSum f θ₀ x ≤ logLikelihoodSum f (θ_hat n x) x := by
    rw [← log_likelihoodProd_eq_logLikelihoodSum (fun i ↦ (hpos θ₀ hθ₀ (x i)).ne'),
      ← log_likelihoodProd_eq_logLikelihoodSum (fun i ↦ (hpos (θ_hat n x) hxK (x i)).ne')]
    exact Real.log_le_log (Finset.prod_pos fun i _ ↦ hpos θ₀ hθ₀ (x i)) (hn_mle x θ₀ hθ₀)
  have hdiff_nn : 0 ≤ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, φ (θ_hat n x) (X i ω) := by
    rw [h_sum_eq]
    exact mul_nonneg (inv_nonneg.mpr hn_pos.le) (sub_nonneg.mpr hlog_mle)
  have hK_le : η ≤ -∫ a, φ (θ_hat n x) a ∂P θ₀ := by
    rw [h_int_eq]
    exact hθ_star_min ⟨hxK, fun hball ↦ hω.not_gt (Metric.mem_ball.mp hball)⟩
  have hge : η ≤ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, φ (θ_hat n x) (X i ω) -
      ∫ a, φ (θ_hat n x) a ∂P θ₀ := by
    linarith
  exact hge.trans (le_abs_self _)

/-- **Weak Consistency of the MLE on a `CompactSpace`** (Wasserman, Theorem 9.13):
specialization of `mle_weakly_consistent_of_compact` to `[CompactSpace Θ]` and global `IsMLE`. -/
theorem mle_weakly_consistent_of_compactSpace {Ω Θ α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [PseudoMetricSpace Θ] [CompactSpace Θ] {P : Θ → Measure α}
    [∀ θ, IsProbabilityMeasure (P θ)] {ν : Measure α} [SigmaFinite ν]
    {f : Θ → α → ℝ} (θ₀ : Θ) (hdens : ∀ θ, TauCeti.HasDensity (P θ) ν (f θ))
    (hpos : ∀ θ a, 0 < f θ a) (hident : ∀ θ, θ ≠ θ₀ → P θ ≠ P θ₀)
    (hcont : ∀ a, Continuous (fun θ ↦ f θ a)) (hmeas_f : ∀ θ, Measurable (f θ))
    {M : α → ℝ} (hM_int : Integrable M (P θ₀))
    (hM_bd : ∀ θ a, |Real.log (f θ a / f θ₀ a)| ≤ M a)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → α}
    (hindep : iIndepFun X μ) (hX : ∀ i, HasLaw (X i) (P θ₀) μ)
    {θ_hat : ∀ n, (Fin n → α) → Θ} (hmle : ∀ᶠ n in atTop, IsMLE (likelihoodProd f) (θ_hat n)) :
    Ch06.IsWeaklyConsistent μ (fun n ω ↦ θ_hat n (fun i : Fin n ↦ X i.val ω)) θ₀ :=
  mle_weakly_consistent_of_compact isCompact_univ (Set.mem_univ θ₀)
    (fun θ _ ↦ hdens θ) (fun θ _ a ↦ hpos θ a) (fun θ _ hne ↦ hident θ hne)
    (fun a ↦ (hcont a).continuousOn) (fun θ _ ↦ hmeas_f θ) hM_int (fun θ _ a ↦ hM_bd θ a)
    hindep hX (Eventually.of_forall fun _ _ ↦ Set.mem_univ _)
    (hmle.mono fun _ h x θ _ ↦ h x θ)

end UniformLLNAndCompactMLE

section MLEAsymptoticsAndDeltaExtensions

open Set
open scoped NNReal

private lemma tendstoInMeasure_comp_continuousAt {Ω E F : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace E] [PseudoMetricSpace F] {μ : Measure Ω}
    {Y : ℕ → Ω → E} {y₀ : E} {g : E → F}
    (hY : TendstoInMeasure μ Y atTop (fun _ ↦ y₀)) (hg : ContinuousAt g y₀) :
    TendstoInMeasure μ (fun n ω ↦ g (Y n ω)) atTop (fun _ ↦ g y₀) := by
  rw [tendstoInMeasure_iff_dist] at hY ⊢
  intro ε hε
  obtain ⟨δ, hδ, hδ_cont⟩ := Metric.continuousAt_iff.mp hg ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hY δ hδ)
    (fun _ ↦ bot_le) fun n ↦ measure_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  by_contra! hlt
  exact hω.not_gt (hδ_cont hlt)

private lemma tendsto_measureReal_comp_continuousAt {X : ℕ → Type*}
    [∀ n, MeasurableSpace (X n)] {P : ∀ n, Measure (X n)} [∀ n, IsProbabilityMeasure (P n)]
    {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    {Y : ∀ n, X n → E} {y₀ : E} {g : E → F}
    (hY : ∀ δ > 0, Tendsto (fun n ↦ (P n).real {x | δ ≤ dist (Y n x) y₀}) atTop (𝓝 0))
    (hg : ContinuousAt g y₀) :
    ∀ ε > 0, Tendsto (fun n ↦ (P n).real {x | ε ≤ dist (g (Y n x)) (g y₀)}) atTop (𝓝 0) := by
  intro ε hε
  obtain ⟨δ, hδ, hδ_cont⟩ := Metric.continuousAt_iff.mp hg ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hY δ hδ)
    (fun _ ↦ measureReal_nonneg) fun n ↦ measureReal_mono fun x hx ↦ ?_
  simp only [Set.mem_ofPred_eq] at hx ⊢
  by_contra! hlt
  exact hx.not_gt (hδ_cont hlt)

private lemma tendsto_measureReal_of_sqrt_smul_tendstoInDistribution_indexed
    {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)] {P : ∀ n, Measure (X n)}
    [∀ n, IsProbabilityMeasure (P n)] {Ω' E : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'}
    [IsProbabilityMeasure μ'] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {Y : ∀ n, X n → E} {y₀ : E} {W : Ω' → E}
    (hnorm : TendstoInDistribution (fun (n : ℕ) x ↦ √(n : ℝ) • (Y n x - y₀)) atTop W P μ') :
    ∀ δ > 0, Tendsto (fun n ↦ (P n).real {x | δ ≤ dist (Y n x) y₀}) atTop (𝓝 0) := by
  intro δ hδ
  have hnorm_dist : TendstoInDistribution
      (fun (n : ℕ) x ↦ ‖√(n : ℝ) • (Y n x - y₀)‖) atTop (fun ω' ↦ ‖W ω'‖) P μ' :=
    hnorm.continuous_comp continuous_norm
  let ν : Measure ℝ := μ'.map (fun ω' ↦ ‖W ω'‖)
  have hν_fin : IsFiniteMeasure ν :=
    Measure.isFiniteMeasure_map μ' (fun ω' ↦ ‖W ω'‖)
  have h_inter : (⋂ k : ℕ, Set.Ici (k : ℝ)) = ∅ := by
    ext t
    simp only [Set.mem_iInter, Set.mem_Ici, Set.mem_empty_iff_false, iff_false, not_forall, not_le]
    exact exists_nat_gt t
  have hν_tend : Tendsto (fun k : ℕ ↦ ν (Set.Ici (k : ℝ))) atTop (𝓝 0) := by
    rw [← measure_empty (μ := ν), ← h_inter]
    refine tendsto_measure_iInter_atTop (fun k ↦ measurableSet_Ici.nullMeasurableSet)
      (fun i j hij ↦ Set.Ici_subset_Ici.mpr (Nat.cast_le.mpr hij))
      ⟨0, measure_ne_top ν _⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := (hν_tend.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε))).exists
  have h_port := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto
    hnorm_dist.tendsto (isClosed_Ici (a := (M : ℝ)))
  have h_map_le : ∀ᶠ n in atTop,
      (P n).map (fun x ↦ ‖√(n : ℝ) • (Y n x - y₀)‖) (Set.Ici (M : ℝ)) < ENNReal.ofReal ε :=
    eventually_lt_of_limsup_lt (h_port.trans_lt hM)
  have h_mul_tend : Tendsto (fun n : ℕ ↦ √(n : ℝ) * δ) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_mul_const hδ
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h_map_le.and (h_mul_tend.eventually_ge_atTop (M : ℝ)))
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hmap_lt, hM_le⟩ := hN n hn
  have hmeas_lt : (P n) {x | (M : ℝ) ≤ ‖√(n : ℝ) • (Y n x - y₀)‖} < ENNReal.ofReal ε := by
    have heq : (P n).map (fun x ↦ ‖√(n : ℝ) • (Y n x - y₀)‖) (Set.Ici (M : ℝ)) =
        (P n) {x | (M : ℝ) ≤ ‖√(n : ℝ) • (Y n x - y₀)‖} := by
      rw [Measure.map_apply_of_aemeasurable (hnorm_dist.forall_aemeasurable n) measurableSet_Ici]
      rfl
    rwa [← heq]
  have hsub : {x | δ ≤ dist (Y n x) y₀} ⊆ {x | (M : ℝ) ≤ ‖√(n : ℝ) • (Y n x - y₀)‖} := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), ← dist_eq_norm]
    exact hM_le.trans (mul_le_mul_of_nonneg_left hx (Real.sqrt_nonneg _))
  have hreal_lt : (P n).real {x | δ ≤ dist (Y n x) y₀} < ε := by
    rw [measureReal_def]
    exact (ENNReal.toReal_lt_of_lt_ofReal ((measure_mono hsub).trans_lt hmeas_lt))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact hreal_lt

private lemma tendstoInMeasure_of_sqrt_smul_tendstoInDistribution {Ω Ω' E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {μ' : Measure Ω'}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    {Y : ℕ → Ω → E} {y₀ : E} {W : Ω' → E}
    (hnorm : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (Y n ω - y₀)) atTop W
      (fun _ ↦ μ) μ') :
    TendstoInMeasure μ Y atTop (fun _ ↦ y₀) := by
  rw [tendstoInMeasure_iff_measureReal_dist]
  exact tendsto_measureReal_of_sqrt_smul_tendstoInDistribution_indexed hnorm

/-- **Score Equation at a Local Maximum** (Wasserman, Theorem 9.18 ingredient):
any local maximizer `θ_star` of `logLikelihoodSum f · x` at which every observation has a positive
differentiable density satisfies `sampleScore f θ_star x = 0`. -/
theorem sampleScore_eq_zero_of_isLocalMax {X κ : Type*} [Fintype κ] {f : ℝ → X → ℝ}
    {θ_star : ℝ} {x : κ → X}
    (hmax : ∀ᶠ u in 𝓝 θ_star, logLikelihoodSum f u x ≤ logLikelihoodSum f θ_star x)
    (hpos : ∀ i, 0 < f θ_star (x i))
    (hdiff : ∀ i, DifferentiableAt ℝ (fun u ↦ f u (x i)) θ_star) :
    sampleScore f θ_star x = 0 := by
  have hlocal : IsLocalMax (fun u ↦ logLikelihoodSum f u x) θ_star := hmax
  have hderiv0 : deriv (fun u ↦ logLikelihoodSum f u x) θ_star = 0 := hlocal.deriv_eq_zero
  have hterm : ∀ i : κ, HasDerivAt (fun u ↦ Real.log (f u (x i)))
      (scoreFunction f θ_star (x i)) θ_star := fun i ↦ by
    rw [scoreFunction, TauCeti.likelihoodScore_def]
    exact ((hdiff i).log (hpos i).ne').hasDerivAt
  have hsum : HasDerivAt (fun u ↦ logLikelihoodSum f u x) (sampleScore f θ_star x) θ_star := by
    simpa only [logLikelihoodSum, sampleScore] using HasDerivAt.fun_sum fun i _ ↦ hterm i
  exact hsum.deriv.symm.trans hderiv0

/-- **Score Equation for an Interior Global MLE** (Wasserman, Theorem 9.18 ingredient):
for a strictly positive differentiable likelihood `f`, every global MLE `θ_hat` solves the
sample score equation `∑ i, scoreFunction f (θ_hat x) (x i) = 0`. -/
theorem sampleScore_eq_zero_of_isMLE {X κ : Type*} [Fintype κ] {f : ℝ → X → ℝ}
    {θ_hat : (κ → X) → ℝ} (hmle : IsMLE (likelihoodProd f) θ_hat) (hpos : ∀ θ a, 0 < f θ a)
    (hdiff : ∀ x i, DifferentiableAt ℝ (fun u ↦ f u (x i)) (θ_hat x)) (x : κ → X) :
    sampleScore f (θ_hat x) x = 0 := by
  have hmle_log : IsMLE (logLikelihoodSum f) θ_hat :=
    isMLE_logLikelihoodSum_of_likelihoodProd hpos hmle
  exact sampleScore_eq_zero_of_isLocalMax (Eventually.of_forall fun u ↦ hmle_log x u)
    (fun i ↦ hpos (θ_hat x) (x i)) (hdiff x)

/-- **Uniform Hessian Convergence from Score-Derivative Lipschitz Dominance**
(Wasserman, Theorem 9.18 ingredient): if `s'(θ₀, ·)` integrates to `-I₀` and `s'(t, ·)` satisfies
a local Lipschitz bound `|s'(t, a) - s'(θ₀, a)| ≤ M a * |t - θ₀|` for integrable `M`, then the
averaged Hessian converges uniformly in probability near `θ₀` to `-I₀`. -/
theorem uniform_hessian_tendstoInMeasure_of_lipschitz {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure α}
    {f : ℝ → α → ℝ} {θ₀ I₀ : ℝ} {X : ℕ → Ω → α}
    (hindep : iIndepFun X μ) (hX : ∀ i, HasLaw (X i) ν μ)
    (hs'_int : Integrable (fun a ↦ deriv (fun u ↦ scoreFunction f u a) θ₀) ν)
    (hs'_mean : ∫ a, deriv (fun u ↦ scoreFunction f u a) θ₀ ∂ν = -I₀)
    {r : ℝ} (hr : 0 < r) {M : α → ℝ} (hM_int : Integrable M ν)
    (hM_lip : ∀ t ∈ Metric.ball θ₀ r, ∀ a,
      |deriv (fun u ↦ scoreFunction f u a) t -
        deriv (fun u ↦ scoreFunction f u a) θ₀| ≤ M a * |t - θ₀|) :
    ∀ ε > 0, ∃ δ > 0, Tendsto (fun (n : ℕ) ↦ μ {ω | ∃ t ∈ Metric.ball θ₀ δ,
      ε ≤ |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        deriv (fun u ↦ scoreFunction f u (X i ω)) t + I₀|}) atTop (𝓝 0) := by
  intro ε hε
  have hν_prob : IsProbabilityMeasure ν := by
    rw [← (hX 0).map_eq]
    exact (Measure.isProbabilityMeasure_map_iff (hX 0).aemeasurable).mpr inferInstance
  have hM_nn : ∀ a, 0 ≤ M a := fun a ↦ by
    let t₀ : ℝ := θ₀ + r / 2
    have ht₀_mem : t₀ ∈ Metric.ball θ₀ r := by
      rw [Metric.mem_ball, Real.dist_eq]
      simp only [t₀, add_sub_cancel_left]
      rw [abs_of_pos (half_pos hr)]
      linarith
    have hbd := hM_lip t₀ ht₀_mem a
    have ht₀_pos : 0 < |t₀ - θ₀| := by
      simp only [t₀, add_sub_cancel_left]
      exact abs_pos.mpr (half_pos hr).ne'
    have hnn_mul : 0 ≤ M a * |t₀ - θ₀| := (abs_nonneg _).trans hbd
    exact nonneg_of_mul_nonneg_left hnn_mul ht₀_pos
  have hM_int_nn : 0 ≤ ∫ a, M a ∂ν := integral_nonneg hM_nn
  let C : ℝ := ∫ a, M a ∂ν + 1
  have hC_pos : 0 < C := by positivity
  let δ : ℝ := min r (ε / (2 * C))
  have hδ : 0 < δ := lt_min hr (by positivity)
  refine ⟨δ, hδ, ?_⟩
  let hident : ∀ i, IdentDistrib (X i) (X 0) μ μ := fun i ↦
    ⟨(hX i).aemeasurable, (hX 0).aemeasurable, by rw [(hX i).map_eq, (hX 0).map_eq]⟩
  have hwlln_map : ∀ {ψ : α → ℝ}, Integrable ψ ν → ∀ η > 0,
      Tendsto (fun (n : ℕ) ↦ μ {ω | η ≤ |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ψ (X i ω) -
        ∫ a, ψ a ∂ν|}) atTop (𝓝 0) := by
    intro ψ hψ_int η hη
    have hXψ_int : Integrable (fun ω ↦ ψ (X 0 ω)) μ := (hX 0).integrable_comp hψ_int
    have hmean : μ[fun ω ↦ ψ (X 0 ω)] = ∫ a, ψ a ∂ν := by
      have hm : AEStronglyMeasurable ψ (μ.map (X 0)) := by
        rw [(hX 0).map_eq]
        exact hψ_int.aestronglyMeasurable
      rw [← integral_map (hX 0).aemeasurable hm, (hX 0).map_eq]
    let ψm : α → ℝ := hψ_int.aemeasurable.mk ψ
    have hψm_meas : Measurable ψm := hψ_int.aemeasurable.measurable_mk
    have hψ_ae : ψ =ᵐ[ν] ψm := hψ_int.aemeasurable.ae_eq_mk
    have hqmp : ∀ i, QuasiMeasurePreserving (X i) μ ν := fun i ↦
      ⟨(hX i).aemeasurable, (hX i).map_eq ▸ Measure.AbsolutelyContinuous.rfl⟩
    have hXψ_ae : ∀ i, (fun ω ↦ ψ (X i ω)) =ᵐ[μ] fun ω ↦ ψm (X i ω) := fun i ↦
      (hqmp i).ae hψ_ae
    have hXψ_indep : Pairwise fun i j ↦ IndepFun (fun ω ↦ ψ (X i ω)) (fun ω ↦ ψ (X j ω)) μ := by
      intro i j hij
      exact ((hindep.indepFun hij).comp hψm_meas hψm_meas).congr
        (hXψ_ae i).symm (hXψ_ae j).symm
    have hψm_map : ∀ i, AEMeasurable ψm (μ.map (X i)) := fun i ↦ by
      rw [(hX i).map_eq]
      exact hψm_meas.aemeasurable
    have hXψ_ident : ∀ i, IdentDistrib (fun ω ↦ ψ (X i ω)) (fun ω ↦ ψ (X 0 ω)) μ μ := fun i ↦ by
      have hae_i : AEMeasurable (fun ω ↦ ψ (X i ω)) μ :=
        (hψm_meas.comp_aemeasurable (hX i).aemeasurable).congr (hXψ_ae i).symm
      have hae_0 : AEMeasurable (fun ω ↦ ψ (X 0 ω)) μ :=
        (hψm_meas.comp_aemeasurable (hX 0).aemeasurable).congr (hXψ_ae 0).symm
      refine ⟨hae_i, hae_0, ?_⟩
      rw [Measure.map_congr (hXψ_ae i), Measure.map_congr (hXψ_ae 0)]
      change Measure.map (ψm ∘ X i) μ = Measure.map (ψm ∘ X 0) μ
      rw [← AEMeasurable.map_map_of_aemeasurable (hψm_map i) (hX i).aemeasurable,
        ← AEMeasurable.map_map_of_aemeasurable (hψm_map 0) (hX 0).aemeasurable,
        (hX i).map_eq, (hX 0).map_eq]
    have hwlln := Ch05.weak_law_of_large_numbers hXψ_int hXψ_indep hXψ_ident
    have hlim := (tendstoInMeasure_iff_dist.mp hwlln) η hη
    refine hlim.congr fun n ↦ ?_
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq, Real.dist_eq, div_eq_mul_inv, mul_comm _ (n : ℝ)⁻¹]
    rw [hmean]
  have h1 := hwlln_map hs'_int (ε / 4) (by positivity)
  have h2 := hwlln_map hM_int (1 : ℝ) zero_lt_one
  have hsum : Tendsto (fun (n : ℕ) ↦
      μ {ω | ε / 4 ≤ |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
          deriv (fun u ↦ scoreFunction f u (X i ω)) θ₀ - (-I₀)|} +
        μ {ω | 1 ≤ |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, M (X i ω) - ∫ a, M a ∂ν|})
      atTop (𝓝 (0 + 0)) := by
    refine Tendsto.add ?_ h2
    simpa only [hs'_mean] using h1
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ ↦ bot_le) (eventually_ge_atTop 1 |>.mono fun n hn1 ↦ ?_)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  calc μ {ω | ∃ t ∈ Metric.ball θ₀ δ, ε ≤ |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
          deriv (fun u ↦ scoreFunction f u (X i ω)) t + I₀|}
      ≤ μ ({ω | ε / 4 ≤ |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
            deriv (fun u ↦ scoreFunction f u (X i ω)) θ₀ - (-I₀)|} ∪
          {ω | 1 ≤ |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, M (X i ω) - ∫ a, M a ∂ν|}) := by
        refine measure_mono fun ω hω ↦ ?_
        simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
        by_contra! hgood
        obtain ⟨hs'_lt, hM_lt⟩ := hgood
        obtain ⟨t, ht_ball, hbad⟩ := hω
        have ht_r : t ∈ Metric.ball θ₀ r :=
          Metric.ball_subset_ball (min_le_left r (ε / (2 * C))) ht_ball
        have ht_dist : |t - θ₀| < δ := by
          simpa only [Metric.mem_ball, Real.dist_eq] using ht_ball
        have hM_sum_lt : (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, M (X i ω) < C := by
          have h := (abs_lt.mp hM_lt).right
          dsimp only [C]
          linarith
        have hdiff_avg : |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
            deriv (fun u ↦ scoreFunction f u (X i ω)) t -
            (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
              deriv (fun u ↦ scoreFunction f u (X i ω)) θ₀| ≤
            ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, M (X i ω)) * |t - θ₀| := by
          rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.mpr hn_pos),
            mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hn_pos.le)
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun i _ ↦ hM_lip t ht_r (X i ω)
        have hdiff_lt : |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
            deriv (fun u ↦ scoreFunction f u (X i ω)) t -
            (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
              deriv (fun u ↦ scoreFunction f u (X i ω)) θ₀| < ε / 2 := by
          have h_c_lt : ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, M (X i ω)) * |t - θ₀| ≤
              C * δ :=
            mul_le_mul hM_sum_lt.le ht_dist.le (abs_nonneg _) hC_pos.le
          have hCδ : C * δ ≤ ε / 2 := by
            calc C * δ ≤ C * (ε / (2 * C)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC_pos.le
              _ = ε / 2 := by field_simp [hC_pos.ne']
          have h_strict : ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, M (X i ω)) * |t - θ₀| < ε / 2 := by
            calc ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, M (X i ω)) * |t - θ₀|
                < C * δ := by
                  rcases eq_or_lt_of_le (abs_nonneg (t - θ₀)) with ht0 | ht_pos
                  · rw [← ht0, mul_zero]
                    exact mul_pos hC_pos hδ
                  · exact (mul_lt_mul_of_pos_right hM_sum_lt ht_pos).trans
                      (mul_lt_mul_of_pos_left ht_dist hC_pos)
              _ ≤ ε / 2 := hCδ
          exact hdiff_avg.trans_lt h_strict
        have htri : |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
            deriv (fun u ↦ scoreFunction f u (X i ω)) t + I₀| ≤
            |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
              deriv (fun u ↦ scoreFunction f u (X i ω)) t -
              (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
                deriv (fun u ↦ scoreFunction f u (X i ω)) θ₀| +
            |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
              deriv (fun u ↦ scoreFunction f u (X i ω)) θ₀ - (-I₀)| := by
          rw [← sub_neg_eq_add ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
            deriv (fun u ↦ scoreFunction f u (X i ω)) t) I₀]
          exact abs_sub_le
            ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, deriv (fun u ↦ scoreFunction f u (X i ω)) t)
            ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, deriv (fun u ↦ scoreFunction f u (X i ω)) θ₀)
            (-I₀)
        linarith
    _ ≤ _ := measure_union_le _ _

/-- **Uniform Hessian Convergence from Third-Derivative Dominance**
(Wasserman, Theorem 9.18 ingredient): derives `uniform_hessian_tendstoInMeasure_of_lipschitz`
from a uniform bound `|d³ log f(a; u) / du³| ≤ M(a)` on `Metric.ball θ₀ r`. -/
theorem uniform_hessian_tendstoInMeasure_of_third_deriv {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure α}
    {f : ℝ → α → ℝ} {θ₀ I₀ : ℝ} {X : ℕ → Ω → α}
    (hindep : iIndepFun X μ) (hX : ∀ i, HasLaw (X i) ν μ)
    (hs'_int : Integrable (fun a ↦ deriv (fun u ↦ scoreFunction f u a) θ₀) ν)
    (hs'_mean : ∫ a, deriv (fun u ↦ scoreFunction f u a) θ₀ ∂ν = -I₀)
    {r : ℝ} (hr : 0 < r) {d3 : ℝ → α → ℝ} {M : α → ℝ} (hM_int : Integrable M ν)
    (hd3 : ∀ t ∈ Metric.ball θ₀ r, ∀ a,
      HasDerivAt (fun u ↦ deriv (fun s ↦ scoreFunction f s a) u) (d3 t a) t ∧ |d3 t a| ≤ M a) :
    ∀ ε > 0, ∃ δ > 0, Tendsto (fun (n : ℕ) ↦ μ {ω | ∃ t ∈ Metric.ball θ₀ δ,
      ε ≤ |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        deriv (fun u ↦ scoreFunction f u (X i ω)) t + I₀|}) atTop (𝓝 0) := by
  refine uniform_hessian_tendstoInMeasure_of_lipschitz hindep hX hs'_int hs'_mean hr hM_int ?_
  intro t ht a
  have hmvt := (convex_ball θ₀ r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u ↦ deriv (fun s ↦ scoreFunction f s a) u) (f' := fun u ↦ d3 u a)
    (fun u hu ↦ (hd3 u hu a).1.hasDerivWithinAt)
    (fun u hu ↦ by simpa only [Real.norm_eq_abs] using (hd3 u hu a).2)
    (Metric.mem_ball_self hr) ht
  simpa only [Real.norm_eq_abs] using hmvt

/-- **Asymptotic Normality of the 1D MLE from Third-Derivative Dominance**
(Wasserman, Theorem 9.18): derives both the sample score equation (`sampleScore_eq_zero_of_isMLE`)
and uniform Hessian convergence (`uniform_hessian_tendstoInMeasure_of_third_deriv`) for a weakly
consistent MLE under a `RegularDensityModel`, yielding `√n (θ_hat n - θ₀) →ᵈ N(0, I(θ₀)⁻¹)`. -/
theorem mle_asymptotically_normal_of_third_deriv {Ω Ω' α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [MeasurableSpace α] {μ : Measure Ω} {μ' : Measure Ω'}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] {P : ℝ → Measure α} {ν : Measure α}
    {f : ℝ → α → ℝ} {θ₀ : ℝ} (hreg : RegularDensityModel P ν f θ₀)
    {X : ℕ → Ω → α} (hindep : iIndepFun X μ) (hX : ∀ i, HasLaw (X i) (P θ₀) μ)
    (hpos : ∀ θ a, 0 < f θ a)
    {θ_hat : ∀ n, (Fin n → α) → ℝ}
    (hmle : ∀ᶠ n in atTop, IsMLE (likelihoodProd f) (θ_hat n))
    (hmeas : ∀ n, AEMeasurable (fun ω ↦ θ_hat n (fun i : Fin n ↦ X i.val ω)) μ)
    (hcons : Ch06.IsWeaklyConsistent μ (fun n ω ↦ θ_hat n (fun i : Fin n ↦ X i.val ω)) θ₀)
    (hdiff_f : ∀ n (x : Fin n → α) i, DifferentiableAt ℝ (fun u ↦ f u (x i)) (θ_hat n x))
    {r : ℝ} (hr : 0 < r)
    (hdiff_s : ∀ t ∈ Metric.ball θ₀ r, ∀ a,
      HasDerivAt (fun u ↦ scoreFunction f u a)
        (deriv (fun u ↦ scoreFunction f u a) t) t)
    {d3 : ℝ → α → ℝ} {M : α → ℝ} (hM_int : Integrable M (P θ₀))
    (hd3 : ∀ t ∈ Metric.ball θ₀ r, ∀ a,
      HasDerivAt (fun u ↦ deriv (fun s ↦ scoreFunction f s a) u) (d3 t a) t ∧ |d3 t a| ≤ M a)
    (hs'_int : Integrable (fun a ↦ deriv (fun u ↦ scoreFunction f u a) θ₀) (P θ₀))
    (hs'_mean : ∫ a, deriv (fun u ↦ scoreFunction f u a) θ₀ ∂P θ₀ =
      -TauCeti.fisherInformation P f θ₀)
    {W : Ω' → ℝ}
    (hW : HasLaw W (gaussianReal 0 (TauCeti.fisherInformation P f θ₀)⁻¹.toNNReal) μ') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) * (θ_hat n (fun i : Fin n ↦ X i.val ω) - θ₀))
      atTop W (fun _ ↦ μ) μ' := by
  have hscore_eq : Tendsto (fun n ↦ μ {ω | ∑ i ∈ Finset.range n,
      scoreFunction f (θ_hat n (fun i : Fin n ↦ X i.val ω)) (X i ω) ≠ 0}) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hmle] with n hn_mle
    have hempty : {ω | ∑ i ∈ Finset.range n,
        scoreFunction f (θ_hat n (fun i : Fin n ↦ X i.val ω)) (X i ω) ≠ 0} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
      let x : Fin n → α := fun i ↦ X i.val ω
      rw [← Fin.sum_univ_eq_sum_range fun i ↦ scoreFunction f (θ_hat n x) (X i ω)]
      exact sampleScore_eq_zero_of_isMLE hn_mle hpos (hdiff_f n) x
    rw [hempty, measure_empty]
  have hdiff : ∃ r' > 0, ∀ (i : ℕ) (ω : Ω) t, t ∈ Metric.ball θ₀ r' →
      HasDerivAt (fun u ↦ scoreFunction f u (X i ω))
        (deriv (fun u ↦ scoreFunction f u (X i ω)) t) t :=
    ⟨r, hr, fun i ω t ht ↦ hdiff_s t ht (X i ω)⟩
  have hhess := uniform_hessian_tendstoInMeasure_of_third_deriv hindep hX hs'_int hs'_mean hr
    hM_int hd3
  exact mle_asymptotically_normal hreg hindep hX hmeas hcons hscore_eq hdiff hhess hW

/-- **Studentized Asymptotic Normality with Plug-In `I(θ_hat n)`** (Wasserman, Theorem 9.18(b)):
if `√n (θ_hat n - θ₀) →ᵈ N(0, I(θ₀)⁻¹)` with `I(θ₀) > 0` and `θ ↦ I(θ)` is continuous at `θ₀`,
then `(θ_hat n - θ₀) / mleStdErr (I(θ_hat n)) n →ᵈ N(0, 1)`. -/
theorem mle_studentized_of_continuousAt_fisherInfo {Ω Ω' Ω'' α : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace Ω''] [MeasurableSpace α]
    {μ : Measure Ω} {μ' : Measure Ω'} {μ'' : Measure Ω''}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] [IsProbabilityMeasure μ'']
    {P : ℝ → Measure α} {f : ℝ → α → ℝ} {θ₀ : ℝ}
    (hI₀ : 0 < TauCeti.fisherInformation P f θ₀)
    {θ_hat : ℕ → Ω → ℝ}
    {W : Ω' → ℝ} (hW : HasLaw W (gaussianReal 0 (TauCeti.fisherInformation P f θ₀)⁻¹.toNNReal) μ')
    (hnorm : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * (θ_hat n ω - θ₀)) atTop W
      (fun _ ↦ μ) μ')
    (hθ_meas : ∀ n, AEMeasurable (θ_hat n) μ)
    (hI_cont : ContinuousAt (TauCeti.fisherInformation P f) θ₀)
    (hI_meas : ∀ n, AEMeasurable (fun ω ↦ TauCeti.fisherInformation P f (θ_hat n ω)) μ)
    {Z : Ω'' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) μ'') :
    TendstoInDistribution
      (fun n ω ↦ (θ_hat n ω - θ₀) / mleStdErr (TauCeti.fisherInformation P f (θ_hat n ω)) n)
      atTop Z (fun _ ↦ μ) μ'' := by
  have hcons := tendstoInMeasure_of_sqrt_smul_tendstoInDistribution hnorm
  have hI_prob := tendstoInMeasure_comp_continuousAt hcons hI_cont
  exact mle_studentized_asymptotically_normal hI₀ hW hnorm hθ_meas hI_meas hI_prob hZ

/-- **Indexed-Space Asymptotic Coverage under Eventual Positivity of `se`** (Wasserman,
Theorem 9.19): relaxes global `∀ n x, 0 < se n x` to `(P n).real {x | se n x ≤ 0} → 0`. -/
theorem normalConfidenceInterval_asymptotic_coverage_of_eventually_pos_indexed {X : ℕ → Type*}
    [∀ n, MeasurableSpace (X n)] {P : ∀ n, Measure (X n)} [∀ n, IsProbabilityMeasure (P n)]
    {θ_hat se : ∀ n, X n → ℝ} {θ α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hnorm : Ch06.IsAsymptoticallyNormalIndexed P θ_hat se θ)
    (hse_pos : Tendsto (fun n ↦ (P n).real {x | se n x ≤ 0}) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (P n).real {x | θ ∈ Ch06.normalConfidenceInterval (θ_hat n x) (se n x) α})
      atTop (𝓝 (1 - α)) := by
  let z := Ch06.normalQuantile (1 - α / 2)
  have hz_pos : 0 < z := Ch06.normalQuantile_pos (by linarith [hα.2]) (by linarith [hα.1])
  have hfront : gaussianReal 0 1 (frontier (Set.Ioo (-z) z)) = 0 := by
    have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    rw [frontier_Ioo (by linarith : -z < z), ← Set.singleton_union]
    exact measure_union_null (measure_singleton (-z)) (measure_singleton z)
  have hlim_Z := Ch06.tendsto_measureReal_of_null_frontier_gaussianReal (X := X) (μ := P) hnorm
    measurableSet_Ioo hfront
  rw [Ch06.measureReal_gaussianReal_Ioo_quantile hα] at hlim_Z
  let A : ∀ n, Set (X n) := fun n ↦ {x | θ ∈ Ch06.normalConfidenceInterval (θ_hat n x) (se n x) α}
  let B : ∀ n, Set (X n) := fun n ↦ {x | (θ_hat n x - θ) / se n x ∈ Set.Ioo (-z) z}
  let E : ∀ n, Set (X n) := fun n ↦ {x | se n x ≤ 0}
  have hmem_iff : ∀ n x, se n x > 0 → (x ∈ A n ↔ x ∈ B n) := fun n x hse ↦ by
    simp only [A, B, Set.mem_ofPred_eq, Ch06.normalConfidenceInterval, Set.mem_Ioo, z]
    rw [lt_div_iff₀ hse, div_lt_iff₀ hse]
    constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  have hle_AB : ∀ n, (P n).real (A n) ≤ (P n).real (B n) + (P n).real (E n) := fun n ↦ by
    have hsub : A n ⊆ B n ∪ E n := fun x hx ↦ by
      by_cases hpos : 0 < se n x
      · exact Or.inl ((hmem_iff n x hpos).mp hx)
      · exact Or.inr (not_lt.mp hpos)
    exact (measureReal_mono hsub).trans (measureReal_union_le _ _)
  have hle_BA : ∀ n, (P n).real (B n) - (P n).real (E n) ≤ (P n).real (A n) := fun n ↦ by
    have hsub : B n ⊆ A n ∪ E n := fun x hx ↦ by
      by_cases hpos : 0 < se n x
      · exact Or.inl ((hmem_iff n x hpos).mpr hx)
      · exact Or.inr (not_lt.mp hpos)
    have h1 : (P n).real (B n) ≤ (P n).real (A n) + (P n).real (E n) :=
      (measureReal_mono hsub).trans (measureReal_union_le _ _)
    linarith
  have hlo : Tendsto (fun n ↦ (P n).real (B n) - (P n).real (E n)) atTop (𝓝 (1 - α)) := by
    simpa only [sub_zero] using hlim_Z.sub hse_pos
  have hhi : Tendsto (fun n ↦ (P n).real (B n) + (P n).real (E n)) atTop (𝓝 (1 - α)) := by
    simpa only [add_zero] using hlim_Z.add hse_pos
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi hle_BA hle_AB

/-- **Indexed-Space Studentized Asymptotic Normality of the MLE** (Wasserman, Theorem 9.19):
for `ℕ`-indexed sample spaces `(X n, P n)` and consistent variance estimate `I_hat n →ᵖ I₀ > 0`,
`(θ_hat n - θ₀) / mleStdErr (I_hat n) n →ᵈ N(0, 1)` (without global positivity of `I_hat`). -/
theorem mle_studentized_asymptotically_normal_indexed {X : ℕ → Type*} {Ω' : Type*}
    [∀ n, MeasurableSpace (X n)] [MeasurableSpace Ω'] {P : ∀ n, Measure (X n)} {μ' : Measure Ω'}
    [∀ n, IsProbabilityMeasure (P n)] [IsProbabilityMeasure μ']
    {θ_hat I_hat : ∀ n, X n → ℝ} {θ₀ I₀ : ℝ} (hI₀ : 0 < I₀)
    {W : Ω' → ℝ} (hW : HasLaw W (gaussianReal 0 I₀⁻¹.toNNReal) μ')
    (hnorm : TendstoInDistribution (fun (n : ℕ) x ↦ √(n : ℝ) * (θ_hat n x - θ₀)) atTop W
      P μ')
    (hθ_meas : ∀ n, AEMeasurable (θ_hat n) (P n))
    (hI_meas : ∀ n, AEMeasurable (I_hat n) (P n))
    (hI_prob : ∀ ε > 0, Tendsto (fun n ↦ (P n).real {x | ε ≤ dist (I_hat n x) I₀}) atTop (𝓝 0)) :
    Ch06.IsAsymptoticallyNormalIndexed P θ_hat (fun n x ↦ mleStdErr (I_hat n x) n) θ₀ := by
  let se : ∀ n, X n → ℝ := fun n _ ↦ mleStdErr I₀ n
  have hse_pos : ∀ n x, 0 < se n x := fun n _ ↦ mleStdErr_pos hI₀ n
  have hse_meas : ∀ n, AEMeasurable (se n) (P n) := fun _ ↦ aemeasurable_const
  have hse_hat_meas : ∀ n, AEMeasurable (fun x ↦ mleStdErr (I_hat n x) n) (P n) := fun n ↦
    ((measurable_const.mul measurable_id).sqrt.inv).comp_aemeasurable (hI_meas n)
  have hstud0 : Ch06.IsAsymptoticallyNormalIndexed P θ_hat se θ₀ := by
    have hmul : TendstoInDistribution (fun (n : ℕ) x ↦ (√(n : ℝ) * (θ_hat n x - θ₀)) * √I₀)
        atTop (fun ω' ↦ W ω' * √I₀) P μ' :=
      hnorm.continuous_comp (continuous_id.mul continuous_const)
    have hlaw : μ'.map (fun ω' ↦ W ω' * √I₀) = gaussianReal 0 1 := by
      have hfun : (fun ω' ↦ W ω' * √I₀) = (fun z ↦ √I₀ * z) ∘ W := funext fun ω' ↦ by
        dsimp only [Function.comp_apply]
        ring
      rw [hfun, ← AEMeasurable.map_map_of_aemeasurable (measurable_const_mul _).aemeasurable
        hW.aemeasurable, hW.map_eq, gaussianReal_map_const_mul, mul_zero]
      congr 1
      apply NNReal.coe_injective
      simp only [NNReal.coe_mul, NNReal.coe_mk, Real.sq_sqrt hI₀.le,
        Real.coe_toNNReal _ (inv_nonneg.mpr hI₀.le)]
      exact mul_inv_cancel₀ hI₀.ne'
    have hZ : TendstoInDistribution (fun (n : ℕ) x ↦ (√(n : ℝ) * (θ_hat n x - θ₀)) * √I₀)
        atTop (id : ℝ → ℝ) P (gaussianReal 0 1) := by
      refine ⟨hmul.forall_aemeasurable, aemeasurable_id, ?_⟩
      have h_eq : (⟨μ'.map (fun ω' ↦ W ω' * √I₀), inferInstance⟩ : ProbabilityMeasure ℝ) =
          ⟨(gaussianReal 0 1).map id, inferInstance⟩ :=
        Subtype.ext (hlaw.trans Measure.map_id.symm)
      exact h_eq ▸ hmul.tendsto
    have hsame : ∀ᶠ (n : ℕ) in atTop, ∀ x,
        (θ_hat n x - θ₀) / se n x = (√(n : ℝ) * (θ_hat n x - θ₀)) * √I₀ := by
      refine eventually_atTop.mpr ⟨1, fun n hn x ↦ ?_⟩
      dsimp only [se]
      rw [mleStdErr_of_pos hn, div_inv_eq_mul, Real.sqrt_mul (Nat.cast_nonneg n)]
      ring
    have hm_se : ∀ n, AEMeasurable (fun x ↦ (θ_hat n x - θ₀) / se n x) (P n) := fun n ↦
      ((hθ_meas n).sub_const θ₀).div (hse_meas n)
    refine ⟨hm_se, aemeasurable_id, hZ.tendsto.congr' ?_⟩
    filter_upwards [hsame] with n hn
    apply Subtype.ext
    change (P n).map (fun x ↦ (√(n : ℝ) * (θ_hat n x - θ₀)) * √I₀) =
      (P n).map (fun x ↦ (θ_hat n x - θ₀) / se n x)
    exact Measure.map_congr (ae_of_all _ fun x ↦ (hn x).symm)
  refine Ch06.isAsymptoticallyNormalIndexed_of_slutsky hstud0 hse_pos hse_meas hse_hat_meas ?_
  let g : ℝ → ℝ := fun y ↦ √I₀ / √y
  have hg_cont : ContinuousAt g I₀ :=
    continuousAt_const.div (Real.continuous_sqrt.continuousAt) (Real.sqrt_ne_zero'.mpr hI₀)
  have hg0 : g I₀ = 1 := div_self (Real.sqrt_ne_zero'.mpr hI₀)
  have hg_prob := tendsto_measureReal_comp_continuousAt hI_prob hg_cont
  rw [hg0] at hg_prob
  intro ε hε
  have hsum : Tendsto (fun n ↦
      (P n).real {x | I₀ / 2 ≤ dist (I_hat n x) I₀} +
        (P n).real {x | ε ≤ dist (g (I_hat n x)) 1}) atTop (𝓝 (0 + 0)) :=
    (hI_prob (I₀ / 2) (half_pos hI₀)).add (hg_prob ε hε)
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    (eventually_ge_atTop 1 |>.mono fun n hn1 ↦ ?_)
  have hsub : {x | ε ≤ dist (mleStdErr (I_hat n x) n / se n x) 1} ⊆
      {x | I₀ / 2 ≤ dist (I_hat n x) I₀} ∪ {x | ε ≤ dist (g (I_hat n x)) 1} := by
    intro x hx
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hx ⊢
    by_contra! hnot
    obtain ⟨hI_lt, hg_lt⟩ := hnot
    rw [Real.dist_eq] at hI_lt
    have hI_pos : 0 < I_hat n x := by linarith [(abs_lt.mp hI_lt).left]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hratio : mleStdErr (I_hat n x) n / se n x = g (I_hat n x) := by
      dsimp only [se, g]
      rw [mleStdErr_of_pos hn1, mleStdErr_of_pos hn1,
        Real.sqrt_mul hn_pos.le, Real.sqrt_mul hn_pos.le, inv_div_inv]
      have hsn : √(n : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hn_pos
      field_simp [hsn]
    rw [hratio] at hx
    exact hx.not_gt hg_lt
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

/-- **Indexed-Space Asymptotic Coverage of the MLE Confidence Interval** (Wasserman, Theorem 9.19):
for `ℕ`-indexed sample spaces `(X n, P n)` and consistent variance estimate `I_hat n →ᵖ I₀ > 0`
(no global positivity required), the MLE normal CI achieves asymptotic coverage `1 - α`. -/
theorem mle_asymptotic_ci_coverage_indexed {X : ℕ → Type*} {Ω' : Type*}
    [∀ n, MeasurableSpace (X n)] [MeasurableSpace Ω'] {P : ∀ n, Measure (X n)} {μ' : Measure Ω'}
    [∀ n, IsProbabilityMeasure (P n)] [IsProbabilityMeasure μ']
    {θ_hat I_hat : ∀ n, X n → ℝ} {θ₀ I₀ α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hI₀ : 0 < I₀)
    {W : Ω' → ℝ} (hW : HasLaw W (gaussianReal 0 I₀⁻¹.toNNReal) μ')
    (hnorm : TendstoInDistribution (fun (n : ℕ) x ↦ √(n : ℝ) * (θ_hat n x - θ₀)) atTop W P μ')
    (hθ_meas : ∀ n, AEMeasurable (θ_hat n) (P n))
    (hI_meas : ∀ n, AEMeasurable (I_hat n) (P n))
    (hI_prob : ∀ ε > 0, Tendsto (fun n ↦ (P n).real {x | ε ≤ dist (I_hat n x) I₀}) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (P n).real {x | θ₀ ∈ Ch06.normalConfidenceInterval (θ_hat n x)
      (mleStdErr (I_hat n x) n) α}) atTop (𝓝 (1 - α)) := by
  have hstud := mle_studentized_asymptotically_normal_indexed hI₀ hW hnorm hθ_meas hI_meas hI_prob
  have hse_nonpos : Tendsto (fun n ↦ (P n).real {x | mleStdErr (I_hat n x) n ≤ 0})
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hI_prob (I₀ / 2) (half_pos hI₀)) (fun _ ↦ measureReal_nonneg) fun n ↦
      measureReal_mono fun x hx ↦ ?_
    simp only [Set.mem_ofPred_eq, Real.dist_eq] at hx ⊢
    by_contra! hlt
    have hI_pos : 0 < I_hat n x := by linarith [(abs_lt.mp hlt).left]
    exact hx.not_gt (mleStdErr_pos hI_pos n)
  exact normalConfidenceInterval_asymptotic_coverage_of_eventually_pos_indexed hα hstud hse_nonpos

/-- **Asymptotic Coverage of the Plug-In MLE Confidence Interval** (Wasserman, Theorem 9.19):
plugging in `I(θ_hat n)` directly under `ContinuousAt I θ₀` without global positivity of `I`. -/
theorem mle_asymptotic_ci_coverage_plugin {Ω Ω' α_sp : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [MeasurableSpace α_sp] {μ : Measure Ω} {μ' : Measure Ω'}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    {P : ℝ → Measure α_sp} {f : ℝ → α_sp → ℝ} {θ_hat : ℕ → Ω → ℝ} {θ₀ α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hI₀ : 0 < TauCeti.fisherInformation P f θ₀)
    {W : Ω' → ℝ} (hW : HasLaw W (gaussianReal 0 (TauCeti.fisherInformation P f θ₀)⁻¹.toNNReal) μ')
    (hnorm : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * (θ_hat n ω - θ₀)) atTop W
      (fun _ ↦ μ) μ')
    (hθ_meas : ∀ n, AEMeasurable (θ_hat n) μ)
    (hI_cont : ContinuousAt (TauCeti.fisherInformation P f) θ₀)
    (hI_meas : ∀ n, AEMeasurable (fun ω ↦ TauCeti.fisherInformation P f (θ_hat n ω)) μ) :
    Tendsto (fun n ↦ μ.real {ω | θ₀ ∈ Ch06.normalConfidenceInterval (θ_hat n ω)
      (mleStdErr (TauCeti.fisherInformation P f (θ_hat n ω)) n) α})
      atTop (𝓝 (1 - α)) := by
  have hcons := tendstoInMeasure_of_sqrt_smul_tendstoInDistribution hnorm
  have hI_prob := tendstoInMeasure_comp_continuousAt hcons hI_cont
  exact mle_asymptotic_ci_coverage_indexed hα hI₀ hW hnorm hθ_meas hI_meas
    fun ε hε ↦ (tendstoInMeasure_iff_measureReal_dist.mp hI_prob) ε hε

/-- **Packaged Indexed-Space `HasAsymptoticCoverage` for the MLE CI** (Wasserman, Theorem 9.19):
covers `ℕ`-indexed observation spaces `(X n, P n)` and consistent variance estimates `I_hat n`
without global pointwise positivity assumptions. -/
theorem hasAsymptoticCoverage_mle_ci_indexed {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    {P : ∀ n, ℝ → Measure (X n)} [∀ n θ, IsProbabilityMeasure (P n θ)]
    {θ_hat I_hat : ∀ n, X n → ℝ} {I : ℝ → ℝ} {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hI₀ : ∀ θ, 0 < I θ)
    (hnorm : ∀ θ, TendstoInDistribution (fun (n : ℕ) x ↦ √(n : ℝ) * (θ_hat n x - θ)) atTop
      (id : ℝ → ℝ) (fun n ↦ P n θ) (gaussianReal 0 (I θ)⁻¹.toNNReal))
    (hθ_meas : ∀ n, Measurable (θ_hat n)) (hI_meas : ∀ n, Measurable (I_hat n))
    (hI_prob : ∀ θ, ∀ ε > 0, Tendsto (fun n ↦ (P n θ).real {x | ε ≤ dist (I_hat n x) (I θ)})
      atTop (𝓝 0)) :
    Ch06.HasAsymptoticCoverage P
      (fun n x ↦ Ch06.normalConfidenceInterval (θ_hat n x) (mleStdErr (I_hat n x) n) α) α := by
  refine ⟨inferInstance, fun n θ ↦ ?_, fun θ ε hε ↦ ?_⟩
  · have hm_se : Measurable (fun x ↦ mleStdErr (I_hat n x) n) :=
      (measurable_const.mul measurable_id).sqrt.inv.comp (hI_meas n)
    have hm_lo : Measurable fun x ↦ θ_hat n x -
        Ch06.normalQuantile (1 - α / 2) * mleStdErr (I_hat n x) n :=
      (hθ_meas n).sub (measurable_const.mul hm_se)
    have hm_hi : Measurable fun x ↦ θ_hat n x +
        Ch06.normalQuantile (1 - α / 2) * mleStdErr (I_hat n x) n :=
      (hθ_meas n).add (measurable_const.mul hm_se)
    change MeasurableSet {x | θ_hat n x - Ch06.normalQuantile (1 - α / 2) *
        mleStdErr (I_hat n x) n < θ ∧
      θ < θ_hat n x + Ch06.normalQuantile (1 - α / 2) * mleStdErr (I_hat n x) n}
    exact (measurableSet_lt hm_lo measurable_const).inter
      (measurableSet_lt measurable_const hm_hi)
  · have hcov := mle_asymptotic_ci_coverage_indexed hα (hI₀ θ)
      (W := (id : ℝ → ℝ)) (μ' := gaussianReal 0 (I θ)⁻¹.toNNReal)
      ⟨aemeasurable_id, Measure.map_id⟩ (hnorm θ)
      (fun n ↦ (hθ_meas n).aemeasurable) (fun n ↦ (hI_meas n).aemeasurable) (hI_prob θ)
    exact ((tendsto_order.1 hcov).1 (1 - α - ε) (by linarith)).mono fun _ h ↦ h.le

/-- **Packaged Indexed-Space `HasAsymptoticCoverage` with Plug-In `I(θ_hat n)`**
(Wasserman, Theorem 9.19). -/
theorem hasAsymptoticCoverage_mle_ci_indexed_plugin {X : ℕ → Type*} {α_sp : Type*}
    [∀ n, MeasurableSpace (X n)] [MeasurableSpace α_sp]
    {P_obs : ∀ n, ℝ → Measure (X n)} [∀ n θ, IsProbabilityMeasure (P_obs n θ)]
    {P : ℝ → Measure α_sp} {f : ℝ → α_sp → ℝ} {θ_hat : ∀ n, X n → ℝ} {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hI₀ : ∀ θ, 0 < TauCeti.fisherInformation P f θ)
    (hI_cont : ∀ θ, ContinuousAt (TauCeti.fisherInformation P f) θ)
    (hI_meas : Measurable (TauCeti.fisherInformation P f))
    (hnorm : ∀ θ, TendstoInDistribution (fun (n : ℕ) x ↦ √(n : ℝ) * (θ_hat n x - θ)) atTop
      (id : ℝ → ℝ) (fun n ↦ P_obs n θ)
      (gaussianReal 0 (TauCeti.fisherInformation P f θ)⁻¹.toNNReal))
    (hθ_meas : ∀ n, Measurable (θ_hat n)) :
    Ch06.HasAsymptoticCoverage P_obs
      (fun n x ↦ Ch06.normalConfidenceInterval (θ_hat n x)
        (mleStdErr (TauCeti.fisherInformation P f (θ_hat n x)) n) α) α := by
  refine hasAsymptoticCoverage_mle_ci_indexed hα hI₀ hnorm hθ_meas
    (fun n ↦ hI_meas.comp (hθ_meas n)) fun θ ↦ ?_
  have hcons := tendsto_measureReal_of_sqrt_smul_tendstoInDistribution_indexed (hnorm θ)
  exact tendsto_measureReal_comp_continuousAt hcons (hI_cont θ)

/-- **Estimated Standard Error for Scalar MLE Transformations** (Wasserman, Theorem 9.24):
`sê(g(θ_hat)) = |g'(θ_hat)| * mleStdErr I_hat n`. -/
noncomputable def mleDeltaStdErr (g' : ℝ → ℝ) (θ_hat I_hat : ℝ) (n : ℕ) : ℝ :=
  |g' θ_hat| * mleStdErr I_hat n

/-- **Studentized Delta Method for Univariate MLEs** (Wasserman, Theorem 9.24):
if `√n (θ_hat n - θ₀) →ᵈ N(0, I₀⁻¹)`, `I_hat n →ᵖ I₀ > 0`, `g` has nonzero continuous derivative
`g'` at `θ₀`, then `(g (θ_hat n) - g θ₀) / mleDeltaStdErr g' (θ_hat n) (I_hat n) n →ᵈ N(0, 1)`. -/
theorem mle_delta_method_studentized {Ω Ω' Ω'' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace Ω''] {μ : Measure Ω} {μ' : Measure Ω'} {μ'' : Measure Ω''}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] [IsProbabilityMeasure μ'']
    {θ_hat I_hat : ℕ → Ω → ℝ} {θ₀ I₀ : ℝ} (hI₀ : 0 < I₀)
    {W : Ω' → ℝ} (hW : HasLaw W (gaussianReal 0 I₀⁻¹.toNNReal) μ')
    (hnorm : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * (θ_hat n ω - θ₀)) atTop W
      (fun _ ↦ μ) μ')
    (_hθ_meas : ∀ n, AEMeasurable (θ_hat n) μ) (hI_meas : ∀ n, AEMeasurable (I_hat n) μ)
    (hI_prob : TendstoInMeasure μ I_hat atTop (fun _ ↦ I₀))
    {g g' : ℝ → ℝ} (hg : HasDerivAt g (g' θ₀) θ₀) (hg'0 : g' θ₀ ≠ 0)
    (hg'_cont : ContinuousAt g' θ₀)
    (hgθ : ∀ n, AEMeasurable (fun ω ↦ g (θ_hat n ω)) μ)
    (hg'θ : ∀ n, AEMeasurable (fun ω ↦ g' (θ_hat n ω)) μ)
    {Z : Ω'' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) μ'') :
    TendstoInDistribution
      (fun n ω ↦ (g (θ_hat n ω) - g θ₀) / mleDeltaStdErr g' (θ_hat n ω) (I_hat n ω) n)
      atTop Z (fun _ ↦ μ) μ'' := by
  let v : ℝ≥0 := NNReal.mk (g' θ₀ ^ 2) (sq_nonneg _) * I₀⁻¹.toNNReal
  have hv_val : (v : ℝ) = g' θ₀ ^ 2 * I₀⁻¹ := by
    simp [v, Real.coe_toNNReal _ (inv_nonneg.mpr hI₀.le)]
  have hdelta := Ch05.delta_method_gaussianReal hW
    (W := (id : ℝ → ℝ)) (μ'' := gaussianReal 0 v) ⟨aemeasurable_id, Measure.map_id⟩
    hnorm hg hgθ
  let se₀ : ℕ → Ω → ℝ := fun n _ ↦ |g' θ₀| * mleStdErr I₀ n
  have hse₀_pos : ∀ n ω, 0 < se₀ n ω := fun n _ ↦
    mul_pos (abs_pos.mpr hg'0) (mleStdErr_pos hI₀ n)
  have hse₀_meas : ∀ n, AEMeasurable (se₀ n) μ := fun _ ↦ aemeasurable_const
  have hse_hat_meas : ∀ n, AEMeasurable (fun ω ↦ mleDeltaStdErr g' (θ_hat n ω) (I_hat n ω) n) μ :=
    fun n ↦ (continuous_abs.measurable.comp_aemeasurable (hg'θ n)).mul
      (((measurable_const.mul measurable_id).sqrt.inv).comp_aemeasurable (hI_meas n))
  have hstud0 : Ch06.IsAsymptoticallyNormal μ (fun n ω ↦ g (θ_hat n ω)) se₀ (g θ₀) := by
    let c : ℝ := √I₀ / |g' θ₀|
    have hmul := hdelta.continuous_comp (g := fun z : ℝ ↦ z * c)
      (continuous_id.mul continuous_const)
    have hlaw : (gaussianReal 0 v).map (fun z : ℝ ↦ z * c) = gaussianReal 0 1 := by
      have hfun : (fun z : ℝ ↦ z * c) = fun z : ℝ ↦ c * z := by
        ext z; ring
      rw [hfun, gaussianReal_map_const_mul, mul_zero]
      congr 1
      apply NNReal.coe_injective
      simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_one, hv_val, c, div_pow,
        Real.sq_sqrt hI₀.le, sq_abs]
      field_simp [hI₀.ne', hg'0]
    have hZ0 : TendstoInDistribution
        (fun (n : ℕ) ω ↦ (√(n : ℝ) * (g (θ_hat n ω) - g θ₀)) * c)
        atTop (id : ℝ → ℝ) (fun _ ↦ μ) (gaussianReal 0 1) := by
      refine ⟨hmul.forall_aemeasurable, aemeasurable_id, ?_⟩
      have h_eq : (⟨(gaussianReal 0 v).map (fun z : ℝ ↦ id z * c), inferInstance⟩ :
          ProbabilityMeasure ℝ) = ⟨(gaussianReal 0 1).map id, inferInstance⟩ :=
        Subtype.ext (hlaw.trans Measure.map_id.symm)
      exact h_eq ▸ hmul.tendsto
    have hsame : ∀ᶠ (n : ℕ) in atTop, ∀ ω,
        (g (θ_hat n ω) - g θ₀) / se₀ n ω = (√(n : ℝ) * (g (θ_hat n ω) - g θ₀)) * c := by
      refine eventually_atTop.mpr ⟨1, fun n hn ω ↦ ?_⟩
      dsimp only [se₀, c]
      rw [mleStdErr_of_pos hn, div_eq_mul_inv, mul_inv, inv_inv,
        Real.sqrt_mul (Nat.cast_nonneg n), div_eq_mul_inv]
      ring
    have hm_se : ∀ n, AEMeasurable (fun ω ↦ (g (θ_hat n ω) - g θ₀) / se₀ n ω) μ := fun n ↦
      ((hgθ n).sub_const (g θ₀)).div (hse₀_meas n)
    refine ⟨hm_se, aemeasurable_id, hZ0.tendsto.congr' ?_⟩
    filter_upwards [hsame] with n hn
    apply Subtype.ext
    change μ.map (fun ω ↦ (√(n : ℝ) * (g (θ_hat n ω) - g θ₀)) * c) =
      μ.map (fun ω ↦ (g (θ_hat n ω) - g θ₀) / se₀ n ω)
    exact Measure.map_congr (ae_of_all _ fun ω ↦ (hn ω).symm)
  have hcons := tendstoInMeasure_of_sqrt_smul_tendstoInDistribution hnorm
  have h_abs_cont : ContinuousAt (fun x ↦ |g' x|) θ₀ := hg'_cont.abs
  have hg'_prob := tendstoInMeasure_comp_continuousAt hcons h_abs_cont
  have hratio : TendstoInMeasure μ
      (fun n ω ↦ mleDeltaStdErr g' (θ_hat n ω) (I_hat n ω) n / se₀ n ω)
      atTop (fun _ ↦ (1 : ℝ)) := by
    have h1 : TendstoInMeasure μ (fun n ω ↦ |g' (θ_hat n ω)| / |g' θ₀|)
        atTop (fun _ ↦ (1 : ℝ)) := by
      have h := tendstoInMeasure_comp_continuousAt hg'_prob
        (continuousAt_id.div_const |g' θ₀|)
      simpa only [Function.comp_def, id_eq, div_self (abs_pos.mpr hg'0).ne'] using h
    have h2 : TendstoInMeasure μ (fun n ω ↦ √I₀ / √(I_hat n ω)) atTop (fun _ ↦ (1 : ℝ)) := by
      have h := tendstoInMeasure_comp_continuousAt (g := fun x ↦ √I₀ / √x) hI_prob
        (continuousAt_const.div Real.continuous_sqrt.continuousAt (Real.sqrt_ne_zero'.mpr hI₀))
      simpa only [Function.comp_def, div_self (Real.sqrt_ne_zero'.mpr hI₀)] using h
    have h1m : ∀ n, AEStronglyMeasurable (fun ω ↦ |g' (θ_hat n ω)| / |g' θ₀|) μ := fun n ↦
      ((continuous_abs.measurable.comp_aemeasurable (hg'θ n)).div_const
        |g' θ₀|).aestronglyMeasurable
    have h2m : ∀ n, AEStronglyMeasurable (fun ω ↦ √I₀ / √(I_hat n ω)) μ := fun n ↦
      (aemeasurable_const.div
        (Real.continuous_sqrt.measurable.comp_aemeasurable (hI_meas n))).aestronglyMeasurable
    have hprod : TendstoInMeasure μ
        (fun n ω ↦ (|g' (θ_hat n ω)| / |g' θ₀|) * (√I₀ / √(I_hat n ω)))
        atTop (fun _ ↦ (1 : ℝ)) := by
      simpa only [Ch05.TendstoInProb, mul_one] using Ch05.tendstoInProb_mul h1m h2m h1 h2
    rw [tendstoInMeasure_iff_dist] at hprod hI_prob ⊢
    intro ε hε
    have hsum : Tendsto (fun n ↦
        μ {ω | I₀ / 2 ≤ dist (I_hat n ω) I₀} +
          μ {ω | ε ≤ dist ((|g' (θ_hat n ω)| / |g' θ₀|) * (√I₀ / √(I_hat n ω))) 1})
        atTop (𝓝 (0 + 0)) :=
      (hI_prob (I₀ / 2) (half_pos hI₀)).add (hprod ε hε)
    rw [add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (Eventually.of_forall fun _ ↦ bot_le) (eventually_ge_atTop 1 |>.mono fun n hn1 ↦ ?_)
    have hsub : {ω | ε ≤ dist (mleDeltaStdErr g' (θ_hat n ω) (I_hat n ω) n / se₀ n ω) 1} ⊆
        {ω | I₀ / 2 ≤ dist (I_hat n ω) I₀} ∪
          {ω | ε ≤ dist ((|g' (θ_hat n ω)| / |g' θ₀|) * (√I₀ / √(I_hat n ω))) 1} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
      by_contra! hnot
      obtain ⟨hI_lt, hp_lt⟩ := hnot
      rw [Real.dist_eq] at hI_lt
      have hI_pos : 0 < I_hat n ω := by linarith [(abs_lt.mp hI_lt).left]
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      have h_eq : mleDeltaStdErr g' (θ_hat n ω) (I_hat n ω) n / se₀ n ω =
          (|g' (θ_hat n ω)| / |g' θ₀|) * (√I₀ / √(I_hat n ω)) := by
        dsimp only [mleDeltaStdErr, se₀]
        rw [mleStdErr_of_pos hn1, mleStdErr_of_pos hn1,
          Real.sqrt_mul hn_pos.le, Real.sqrt_mul hn_pos.le]
        have hsn : √(n : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hn_pos
        field_simp [hsn]
      rw [h_eq] at hω
      exact hω.not_gt hp_lt
    exact (measure_mono hsub).trans (measure_union_le _ _)
  have hstud_hat := Ch06.isAsymptoticallyNormal_of_slutsky hstud0 hse₀_pos hse₀_meas
    hse_hat_meas hratio
  refine ⟨hstud_hat.forall_aemeasurable, hZ.aemeasurable, ?_⟩
  have h_eq : (⟨(gaussianReal 0 1).map id, inferInstance⟩ : ProbabilityMeasure ℝ) =
      ⟨μ''.map Z, inferInstance⟩ := Subtype.ext (Measure.map_id.trans hZ.map_eq.symm)
  exact h_eq ▸ hstud_hat.tendsto

/-- **Asymptotic Coverage of the Delta-Method MLE Confidence Interval** (Wasserman, Theorem 9.24):
`g(θ_hat n) ± z_{α/2} |g'(θ_hat n)| mleStdErr (I_hat n) n` achieves asymptotic coverage `1 - α`. -/
theorem mle_delta_method_ci_coverage {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {μ' : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    {θ_hat I_hat : ℕ → Ω → ℝ} {θ₀ I₀ α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hI₀ : 0 < I₀)
    {W : Ω' → ℝ} (hW : HasLaw W (gaussianReal 0 I₀⁻¹.toNNReal) μ')
    (hnorm : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * (θ_hat n ω - θ₀)) atTop W
      (fun _ ↦ μ) μ')
    (hθ_meas : ∀ n, AEMeasurable (θ_hat n) μ) (hI_meas : ∀ n, AEMeasurable (I_hat n) μ)
    (hI_prob : TendstoInMeasure μ I_hat atTop (fun _ ↦ I₀))
    {g g' : ℝ → ℝ} (hg : HasDerivAt g (g' θ₀) θ₀) (hg'0 : g' θ₀ ≠ 0)
    (hg'_cont : ContinuousAt g' θ₀)
    (hgθ : ∀ n, AEMeasurable (fun ω ↦ g (θ_hat n ω)) μ)
    (hg'θ : ∀ n, AEMeasurable (fun ω ↦ g' (θ_hat n ω)) μ) :
    Tendsto (fun n ↦ μ.real {ω | g θ₀ ∈ Ch06.normalConfidenceInterval (g (θ_hat n ω))
      (mleDeltaStdErr g' (θ_hat n ω) (I_hat n ω) n) α}) atTop (𝓝 (1 - α)) := by
  have hstud_Z := mle_delta_method_studentized hI₀ hW hnorm hθ_meas hI_meas hI_prob hg hg'0
    hg'_cont hgθ hg'θ (Z := (id : ℝ → ℝ)) (μ'' := gaussianReal 0 1)
    ⟨aemeasurable_id, Measure.map_id⟩
  have hstud : Ch06.IsAsymptoticallyNormalIndexed (fun _ ↦ μ)
      (fun n ω ↦ g (θ_hat n ω)) (fun n ω ↦ mleDeltaStdErr g' (θ_hat n ω) (I_hat n ω) n) (g θ₀) :=
    hstud_Z
  have hcons := tendstoInMeasure_of_sqrt_smul_tendstoInDistribution hnorm
  have hg'_prob := tendstoInMeasure_comp_continuousAt hcons hg'_cont
  rw [tendstoInMeasure_iff_measureReal_dist] at hI_prob hg'_prob
  have hse_nonpos : Tendsto (fun n ↦
      μ.real {ω | mleDeltaStdErr g' (θ_hat n ω) (I_hat n ω) n ≤ 0}) atTop (𝓝 0) := by
    have hsum : Tendsto (fun n ↦
        μ.real {ω | I₀ / 2 ≤ dist (I_hat n ω) I₀} +
          μ.real {ω | |g' θ₀| / 2 ≤ dist (g' (θ_hat n ω)) (g' θ₀)})
        atTop (𝓝 (0 + 0)) :=
      (hI_prob (I₀ / 2) (half_pos hI₀)).add (hg'_prob (|g' θ₀| / 2) (half_pos (abs_pos.mpr hg'0)))
    rw [add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) (Eventually.of_forall fun n ↦ ?_)
    have hsub : {ω | mleDeltaStdErr g' (θ_hat n ω) (I_hat n ω) n ≤ 0} ⊆
        {ω | I₀ / 2 ≤ dist (I_hat n ω) I₀} ∪
          {ω | |g' θ₀| / 2 ≤ dist (g' (θ_hat n ω)) (g' θ₀)} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
      by_contra! hnot
      obtain ⟨hI_lt, hg'_lt⟩ := hnot
      rw [Real.dist_eq] at hI_lt hg'_lt
      have hI_pos : 0 < I_hat n ω := by linarith [(abs_lt.mp hI_lt).left]
      have hg'_ne : g' (θ_hat n ω) ≠ 0 := by
        intro hz
        rw [hz, zero_sub, abs_neg] at hg'_lt
        linarith [abs_pos.mpr hg'0]
      have hpos : 0 < mleDeltaStdErr g' (θ_hat n ω) (I_hat n ω) n :=
        mul_pos (abs_pos.mpr hg'_ne) (mleStdErr_pos hI_pos n)
      exact hω.not_gt hpos
    exact (measureReal_mono hsub).trans (measureReal_union_le _ _)
  exact normalConfidenceInterval_asymptotic_coverage_of_eventually_pos_indexed hα hstud hse_nonpos

/-- **Plug-In Delta-Method MLE Confidence Interval Coverage** (Wasserman, Theorem 9.24):
specializes `mle_delta_method_ci_coverage` to `I_hat n = I(θ_hat n)`. -/
theorem mle_delta_method_ci_coverage_plugin {Ω Ω' α_sp : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [MeasurableSpace α_sp] {μ : Measure Ω} {μ' : Measure Ω'}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    {P : ℝ → Measure α_sp} {f : ℝ → α_sp → ℝ} {θ_hat : ℕ → Ω → ℝ} {θ₀ α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hI₀ : 0 < TauCeti.fisherInformation P f θ₀)
    {W : Ω' → ℝ} (hW : HasLaw W (gaussianReal 0 (TauCeti.fisherInformation P f θ₀)⁻¹.toNNReal) μ')
    (hnorm : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * (θ_hat n ω - θ₀)) atTop W
      (fun _ ↦ μ) μ')
    (hθ_meas : ∀ n, AEMeasurable (θ_hat n) μ)
    (hI_cont : ContinuousAt (TauCeti.fisherInformation P f) θ₀)
    (hI_meas : ∀ n, AEMeasurable (fun ω ↦ TauCeti.fisherInformation P f (θ_hat n ω)) μ)
    {g g' : ℝ → ℝ} (hg : HasDerivAt g (g' θ₀) θ₀) (hg'0 : g' θ₀ ≠ 0)
    (hg'_cont : ContinuousAt g' θ₀)
    (hgθ : ∀ n, AEMeasurable (fun ω ↦ g (θ_hat n ω)) μ)
    (hg'θ : ∀ n, AEMeasurable (fun ω ↦ g' (θ_hat n ω)) μ) :
    Tendsto (fun n ↦ μ.real {ω | g θ₀ ∈ Ch06.normalConfidenceInterval (g (θ_hat n ω))
      (mleDeltaStdErr g' (θ_hat n ω) (TauCeti.fisherInformation P f (θ_hat n ω)) n) α})
      atTop (𝓝 (1 - α)) := by
  have hcons := tendstoInMeasure_of_sqrt_smul_tendstoInDistribution hnorm
  have hI_prob := tendstoInMeasure_comp_continuousAt hcons hI_cont
  exact mle_delta_method_ci_coverage hα hI₀ hW hnorm hθ_meas hI_meas hI_prob hg hg'0
    hg'_cont hgθ hg'θ

end MLEAsymptoticsAndDeltaExtensions

section MultiparameterMLEExtensions

open Matrix Set
open scoped NNReal RealInnerProductSpace

/-- **Multiparameter Log-Likelihood Hessian Entry** (Wasserman, Theorem 9.27 ingredient):
`(∂² / ∂θ_j ∂θ_k) log f(x; θ)` evaluated as `fderiv (u ↦ (vecScore f u x) k) θ e_j`. -/
noncomputable def vecHessianEntry {p : ℕ} {α : Type*}
    (f : EuclideanSpace ℝ (Fin p) → α → ℝ) (θ : EuclideanSpace ℝ (Fin p)) (x : α)
    (k j : Fin p) : ℝ :=
  fderiv ℝ (fun u ↦ (vecScore f u x) k) θ (EuclideanSpace.single j 1)

/-- **Score Vector Equation for an Interior Global Multiparameter MLE**
(Wasserman, Theorem 9.27 ingredient): for strictly positive differentiable densities, every MLE
`θ_hat` satisfies `∑ i, vecScore f (θ_hat x) (x i) = 0`. -/
theorem vecScore_eq_zero_of_isMLE {p : ℕ} {α κ : Type*} [Fintype κ]
    {f : EuclideanSpace ℝ (Fin p) → α → ℝ} {θ_hat : (κ → α) → EuclideanSpace ℝ (Fin p)}
    (hmle : IsMLE (likelihoodProd f) θ_hat) (hpos : ∀ θ a, 0 < f θ a)
    (hdiff : ∀ x i, DifferentiableAt ℝ (fun u ↦ f u (x i)) (θ_hat x)) (x : κ → α) :
    ∑ i : κ, vecScore f (θ_hat x) (x i) = 0 := by
  have hmle_log : IsMLE (logLikelihoodSum f) θ_hat :=
    isMLE_logLikelihoodSum_of_likelihoodProd hpos hmle
  have hmax : IsLocalMax (fun u ↦ logLikelihoodSum f u x) (θ_hat x) :=
    Eventually.of_forall fun u ↦ hmle_log x u
  have hf0 : fderiv ℝ (fun u ↦ logLikelihoodSum f u x) (θ_hat x) = 0 := hmax.fderiv_eq_zero
  have hterm : ∀ i : κ, DifferentiableAt ℝ (fun u ↦ Real.log (f u (x i))) (θ_hat x) := fun i ↦
    (hdiff x i).log (hpos (θ_hat x) (x i)).ne'
  have hsum : HasFDerivAt (fun u ↦ logLikelihoodSum f u x)
      (∑ i : κ, fderiv ℝ (fun u ↦ Real.log (f u (x i))) (θ_hat x)) (θ_hat x) :=
    HasFDerivAt.fun_sum fun i _ ↦ (hterm i).hasFDerivAt
  have hf_eq : ∑ i : κ, fderiv ℝ (fun u ↦ Real.log (f u (x i))) (θ_hat x) = 0 :=
    hsum.fderiv.symm.trans hf0
  ext k
  simp only [PiLp.zero_apply, WithLp.ofLp_sum, Finset.sum_apply]
  have hcomp : (∑ i : κ, fderiv ℝ (fun u ↦ Real.log (f u (x i))) (θ_hat x))
      (EuclideanSpace.single k (1 : ℝ)) = 0 := by
    rw [hf_eq]
    rfl
  simpa only [vecScore, WithLp.ofLp_toLp, FunLike.coe_sum, Finset.sum_apply]
    using hcomp

private lemma aemeasurable_ite_eq_vec {Ω : Type*} {p : ℕ} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → EuclideanSpace ℝ (Fin p)} {g : Ω → ℝ}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) (c : EuclideanSpace ℝ (Fin p)) (a : ℝ) :
    AEMeasurable (fun ω ↦ if f ω = c then a else g ω) μ := by
  let f' := hf.mk f
  let g' := hg.mk g
  have hm : Measurable (fun ω ↦ if f' ω = c then a else g' ω) :=
    Measurable.ite (hf.measurable_mk (measurableSet_singleton c)) measurable_const hg.measurable_mk
  refine hm.aemeasurable.congr ?_
  filter_upwards [hf.ae_eq_mk, hg.ae_eq_mk] with ω hωf hωg
  dsimp only [f', g']
  simp only [hωf, hωg]

/-- **Asymptotic Normality of the Multiparameter MLE from Hessian Lipschitz Dominance**
(Wasserman, Theorem 9.27): derives the secant matrix convergence `H_n →ᵖ I(θ₀)` and Taylor score
identity `o_p(1)` via a measurable rank-1 secant matrix, MVT along `[0, 1]`, and WLLN. -/
theorem mle_multiparameter_asymptotically_normal_of_hessian_lipschitz {Ω Ω' α : Type*} {p : ℕ}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace α]
    {μ : Measure Ω} {μ' : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    {P : EuclideanSpace ℝ (Fin p) → Measure α}
    {f : EuclideanSpace ℝ (Fin p) → α → ℝ} {θ₀ : EuclideanSpace ℝ (Fin p)}
    (hI₀ : (fisherInfoMatrix P f θ₀).PosDef)
    (hmem : MemLp (vecScore f θ₀) 2 (P θ₀))
    (hzero : ∫ x, vecScore f θ₀ x ∂P θ₀ = 0)
    {X : ℕ → Ω → α} (hindep : iIndepFun X μ) (hX : ∀ i, HasLaw (X i) (P θ₀) μ)
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hθ_meas : ∀ n, AEMeasurable (θ_hat n) μ)
    (hcons : Ch06.IsWeaklyConsistent μ θ_hat θ₀)
    (hscore_eq : Tendsto
      (fun n ↦ μ {ω | ∑ i ∈ Finset.range n, vecScore f (θ_hat n ω) (X i ω) ≠ 0})
      atTop (𝓝 0))
    {r : ℝ} (hr : 0 < r)
    (hdiff_score : ∀ u ∈ Metric.ball θ₀ r, ∀ a (k : Fin p),
      DifferentiableAt ℝ (fun w ↦ (vecScore f w a) k) u)
    (hhess_int : ∀ k j : Fin p, Integrable (fun a ↦ vecHessianEntry f θ₀ a k j) (P θ₀))
    (hhess_mean : ∀ k j : Fin p,
      ∫ a, vecHessianEntry f θ₀ a k j ∂P θ₀ = -fisherInfoMatrix P f θ₀ k j)
    {M : α → ℝ} (hM_int : Integrable M (P θ₀))
    (hM_lip : ∀ u ∈ Metric.ball θ₀ r, ∀ a (k j : Fin p),
      |vecHessianEntry f u a k j - vecHessianEntry f θ₀ a k j| ≤ M a * dist u θ₀)
    {W : Ω' → EuclideanSpace ℝ (Fin p)}
    (hW : HasLaw W (multivariateGaussian 0 (fisherInfoMatrix P f θ₀)⁻¹) μ') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (θ_hat n ω - θ₀)) atTop W
      (fun _ ↦ μ) μ' := by
  classical
  let I₀ : Matrix (Fin p) (Fin p) ℝ := fisherInfoMatrix P f θ₀
  have hP0_prob : IsProbabilityMeasure (P θ₀) := by
    rw [← (hX 0).map_eq]
    exact (Measure.isProbabilityMeasure_map_iff (hX 0).aemeasurable).mpr inferInstance
  let u_n : ℕ → Ω → EuclideanSpace ℝ (Fin p) := fun n ω ↦
    (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, vecScore f θ₀ (X i ω)
  have hsm_vec : AEMeasurable (vecScore f θ₀) (P θ₀) := hmem.aestronglyMeasurable.aemeasurable
  have hu_meas : ∀ n, AEMeasurable (u_n n) μ := fun n ↦ by
    have hs_sum : AEMeasurable (fun ω ↦ ∑ i ∈ Finset.range n, vecScore f θ₀ (X i ω)) μ :=
      Finset.aemeasurable_fun_sum (Finset.range n) fun i _ ↦ by
        have hsm_i : AEMeasurable (vecScore f θ₀) (μ.map (X i)) := (hX i).map_eq.symm ▸ hsm_vec
        exact hsm_i.comp_aemeasurable (hX i).aemeasurable
    exact hs_sum.const_smul (n : ℝ)⁻¹
  let H_n : ℕ → Ω → Matrix (Fin p) (Fin p) ℝ := fun n ω ↦ Matrix.of fun k j ↦
    if θ_hat n ω = θ₀ then I₀ k j else
      I₀ k j + ((u_n n ω k - (I₀.toEuclideanLin (θ_hat n ω - θ₀)) k) *
        (θ_hat n ω j - θ₀ j)) / ‖θ_hat n ω - θ₀‖ ^ 2
  have hH_meas : ∀ k j n, AEMeasurable (fun ω ↦ H_n n ω k j) μ := fun k j n ↦ by
    refine aemeasurable_ite_eq_vec (hθ_meas n) ?_ θ₀ (I₀ k j)
    have huk : AEMeasurable (fun ω ↦ u_n n ω k) μ :=
      (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.measurable.comp_aemeasurable (hu_meas n)
    have hdk : AEMeasurable (fun ω ↦ (I₀.toEuclideanLin (θ_hat n ω - θ₀)) k) μ :=
      ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp
        I₀.toEuclideanLin.continuous_of_finiteDimensional).measurable.comp_aemeasurable
        ((hθ_meas n).sub_const θ₀)
    have hdj : AEMeasurable (fun ω ↦ θ_hat n ω j - θ₀ j) μ :=
      ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp_aemeasurable
        (hθ_meas n)).sub_const (θ₀ j)
    have hnsq : AEMeasurable (fun ω ↦ ‖θ_hat n ω - θ₀‖ ^ 2) μ :=
      ((continuous_norm.pow 2).measurable.comp_aemeasurable ((hθ_meas n).sub_const θ₀))
    exact aemeasurable_const.add (((huk.sub hdk).mul hdj).div hnsq)
  have h_taylor : IsLittleOP μ
      (fun (n : ℕ) ω ↦
        (H_n n ω).toEuclideanLin (√(n : ℝ) • (θ_hat n ω - θ₀)) -
          √(n : ℝ) • ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, vecScore f θ₀ (X i ω)))
      atTop (fun _ ↦ 1) := by
    rw [isLittleOP_one_iff_tendstoInMeasure, tendstoInMeasure_iff_norm]
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hscore_eq
      (fun _ ↦ bot_le) fun n ↦ measure_mono fun ω hω ↦ ?_
    simp only [Set.mem_ofPred_eq, Pi.zero_apply, sub_zero] at hω ⊢
    by_contra hsc0
    by_cases hθ_eq : θ_hat n ω = θ₀
    · have hu0 : u_n n ω = 0 := by
        dsimp only [u_n]
        rw [← hθ_eq, hsc0, smul_zero]
      have hzero_vec : (H_n n ω).toEuclideanLin (√(n : ℝ) • (θ_hat n ω - θ₀)) -
          √(n : ℝ) • u_n n ω = 0 := by
        rw [hθ_eq, sub_self, smul_zero, map_zero, hu0, smul_zero, sub_self]
      change ‖(H_n n ω).toEuclideanLin (√(n : ℝ) • (θ_hat n ω - θ₀)) - √(n : ℝ) • u_n n ω‖ ≥ ε
        at hω
      rw [hzero_vec, norm_zero] at hω
      exact hε.not_ge hω
    · have hd_ne : θ_hat n ω - θ₀ ≠ 0 := sub_ne_zero.mpr hθ_eq
      have hnorm_ne : ‖θ_hat n ω - θ₀‖ ≠ 0 := norm_ne_zero_iff.mpr hd_ne
      have hsec_eq : (H_n n ω).toEuclideanLin (θ_hat n ω - θ₀) = u_n n ω := by
        ext k
        have hdot : ∑ j : Fin p, (θ_hat n ω j - θ₀ j) * (θ_hat n ω j - θ₀ j) =
            ‖θ_hat n ω - θ₀‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
          ring
        change ∑ j : Fin p, H_n n ω k j * (θ_hat n ω j - θ₀ j) = u_n n ω k
        have hH_ent : ∀ j : Fin p, H_n n ω k j = I₀ k j +
            ((u_n n ω k - (I₀.toEuclideanLin (θ_hat n ω - θ₀)) k) *
              (θ_hat n ω j - θ₀ j)) / ‖θ_hat n ω - θ₀‖ ^ 2 := fun j ↦ by
          dsimp only [H_n]
          rw [Matrix.of_apply, ite_eq_right hθ_eq]
        simp_rw [hH_ent, add_mul, Finset.sum_add_distrib]
        have hI_lin : ∑ j : Fin p, I₀ k j * (θ_hat n ω j - θ₀ j) =
            (I₀.toEuclideanLin (θ_hat n ω - θ₀)) k := rfl
        have h_extra : ∑ j : Fin p, ((u_n n ω k - (I₀.toEuclideanLin (θ_hat n ω - θ₀)) k) *
            (θ_hat n ω j - θ₀ j)) / ‖θ_hat n ω - θ₀‖ ^ 2 * (θ_hat n ω j - θ₀ j) =
            u_n n ω k - (I₀.toEuclideanLin (θ_hat n ω - θ₀)) k := by
          have hfact : ∀ j : Fin p, ((u_n n ω k - (I₀.toEuclideanLin (θ_hat n ω - θ₀)) k) *
              (θ_hat n ω j - θ₀ j)) / ‖θ_hat n ω - θ₀‖ ^ 2 * (θ_hat n ω j - θ₀ j) =
              ((u_n n ω k - (I₀.toEuclideanLin (θ_hat n ω - θ₀)) k) / ‖θ_hat n ω - θ₀‖ ^ 2) *
                ((θ_hat n ω j - θ₀ j) * (θ_hat n ω j - θ₀ j)) := fun j ↦ by ring
          simp_rw [hfact, ← Finset.mul_sum, hdot]
          field_simp [hnorm_ne]
        rw [hI_lin, h_extra, add_sub_cancel]
      have hzero_vec : (H_n n ω).toEuclideanLin (√(n : ℝ) • (θ_hat n ω - θ₀)) -
          √(n : ℝ) • u_n n ω = 0 := by
        rw [map_smul, hsec_eq, sub_self]
      change ‖(H_n n ω).toEuclideanLin (√(n : ℝ) • (θ_hat n ω - θ₀)) - √(n : ℝ) • u_n n ω‖ ≥ ε
        at hω
      rw [hzero_vec, norm_zero] at hω
      exact hε.not_ge hω
  have hH_prob : ∀ k j, TendstoInMeasure μ (fun n ω ↦ H_n n ω k j) atTop
      (fun _ ↦ I₀ k j) := by
    intro k j
    have hp_pos : 0 < p := Fin.pos k
    let k0 : Fin p := ⟨0, hp_pos⟩
    have hM_nn : ∀ a, 0 ≤ M a := fun a ↦ by
      let u₀ : EuclideanSpace ℝ (Fin p) := θ₀ + (r / 2) • EuclideanSpace.single k0 (1 : ℝ)
      have hu₀_mem : u₀ ∈ Metric.ball θ₀ r := by
        rw [Metric.mem_ball, dist_eq_norm]
        simp only [u₀, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (half_pos hr).le,
          PiLp.norm_single, norm_one, mul_one]
        linarith
      have hdist_pos : 0 < dist u₀ θ₀ := by
        rw [dist_eq_norm]
        simp only [u₀, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (half_pos hr).le,
          PiLp.norm_single, norm_one, mul_one]
        exact half_pos hr
      have hbd := hM_lip u₀ hu₀_mem a k j
      exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hbd) hdist_pos
    have hM_int_nn : 0 ≤ ∫ a, M a ∂P θ₀ := integral_nonneg hM_nn
    let C : ℝ := ∫ a, M a ∂P θ₀ + 1
    have hC_pos : 0 < C := by positivity
    let hident : ∀ i, IdentDistrib (X i) (X 0) μ μ := fun i ↦
      ⟨(hX i).aemeasurable, (hX 0).aemeasurable, by rw [(hX i).map_eq, (hX 0).map_eq]⟩
    have hwlln_map : ∀ {ψ : α → ℝ}, Integrable ψ (P θ₀) → ∀ η > 0,
        Tendsto (fun (n : ℕ) ↦ μ {ω | η ≤ |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ψ (X i ω) -
          ∫ a, ψ a ∂P θ₀|}) atTop (𝓝 0) := by
      intro ψ hψ_int η hη
      have hXψ_int : Integrable (fun ω ↦ ψ (X 0 ω)) μ := (hX 0).integrable_comp hψ_int
      have hmean : μ[fun ω ↦ ψ (X 0 ω)] = ∫ a, ψ a ∂P θ₀ := by
        have hm : AEStronglyMeasurable ψ (μ.map (X 0)) := by
          rw [(hX 0).map_eq]
          exact hψ_int.aestronglyMeasurable
        rw [← integral_map (hX 0).aemeasurable hm, (hX 0).map_eq]
      let ψm : α → ℝ := hψ_int.aemeasurable.mk ψ
      have hψm_meas : Measurable ψm := hψ_int.aemeasurable.measurable_mk
      have hψ_ae : ψ =ᵐ[P θ₀] ψm := hψ_int.aemeasurable.ae_eq_mk
      have hqmp : ∀ i, QuasiMeasurePreserving (X i) μ (P θ₀) := fun i ↦
        ⟨(hX i).aemeasurable, (hX i).map_eq ▸ Measure.AbsolutelyContinuous.rfl⟩
      have hXψ_ae : ∀ i, (fun ω ↦ ψ (X i ω)) =ᵐ[μ] fun ω ↦ ψm (X i ω) := fun i ↦
        (hqmp i).ae hψ_ae
      have hXψ_indep : Pairwise fun i₁ i₂ ↦
          IndepFun (fun ω ↦ ψ (X i₁ ω)) (fun ω ↦ ψ (X i₂ ω)) μ := fun i₁ i₂ hij ↦
        ((hindep.indepFun hij).comp hψm_meas hψm_meas).congr
          (hXψ_ae i₁).symm (hXψ_ae i₂).symm
      have hψm_map : ∀ i, AEMeasurable ψm (μ.map (X i)) := fun i ↦ by
        rw [(hX i).map_eq]
        exact hψm_meas.aemeasurable
      have hXψ_ident : ∀ i, IdentDistrib (fun ω ↦ ψ (X i ω)) (fun ω ↦ ψ (X 0 ω)) μ μ := fun i ↦ by
        have hae_i : AEMeasurable (fun ω ↦ ψ (X i ω)) μ :=
          (hψm_meas.comp_aemeasurable (hX i).aemeasurable).congr (hXψ_ae i).symm
        have hae_0 : AEMeasurable (fun ω ↦ ψ (X 0 ω)) μ :=
          (hψm_meas.comp_aemeasurable (hX 0).aemeasurable).congr (hXψ_ae 0).symm
        refine ⟨hae_i, hae_0, ?_⟩
        rw [Measure.map_congr (hXψ_ae i), Measure.map_congr (hXψ_ae 0)]
        change Measure.map (ψm ∘ X i) μ = Measure.map (ψm ∘ X 0) μ
        rw [← AEMeasurable.map_map_of_aemeasurable (hψm_map i) (hX i).aemeasurable,
          ← AEMeasurable.map_map_of_aemeasurable (hψm_map 0) (hX 0).aemeasurable,
          (hX i).map_eq, (hX 0).map_eq]
      have hwlln := Ch05.weak_law_of_large_numbers hXψ_int hXψ_indep hXψ_ident
      have hlim := (tendstoInMeasure_iff_dist.mp hwlln) η hη
      refine hlim.congr fun n ↦ ?_
      congr 1
      ext ω
      simp only [Set.mem_ofPred_eq, Real.dist_eq, div_eq_mul_inv, mul_comm _ (n : ℝ)⁻¹]
      rw [hmean]
    rw [tendstoInMeasure_iff_dist]
    intro ε hε
    let η : ℝ := ε / ((p : ℝ) + 1)
    have hη : 0 < η := by positivity
    let δ : ℝ := min r (η / (2 * C))
    have hδ : 0 < δ := lt_min hr (by positivity)
    have hcons_lim := (tendstoInMeasure_iff_dist.mp hcons) δ hδ
    have hM_lim := hwlln_map hM_int 1 zero_lt_one
    have hhess_lim : Tendsto (fun (n : ℕ) ↦ ∑ l : Fin p,
        μ {ω | η / 4 ≤ |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
          vecHessianEntry f θ₀ (X i ω) k l - (-I₀ k l)|}) atTop (𝓝 0) := by
      have h0 : (∑ _l : Fin p, (0 : ENNReal)) = 0 := by simp
      rw [← h0]
      refine tendsto_finsetSum Finset.univ fun l _ ↦ ?_
      simpa only [hhess_mean k l] using hwlln_map (hhess_int k l) (η / 4) (by positivity)
    have hsum : Tendsto (fun (n : ℕ) ↦
        μ {ω | δ ≤ dist (θ_hat n ω) θ₀} +
          μ {ω | ∑ i ∈ Finset.range n, vecScore f (θ_hat n ω) (X i ω) ≠ 0} +
          μ {ω | 1 ≤ |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, M (X i ω) - ∫ a, M a ∂P θ₀|} +
          ∑ l : Fin p, μ {ω | η / 4 ≤ |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
            vecHessianEntry f θ₀ (X i ω) k l - (-I₀ k l)|}) atTop (𝓝 (0 + 0 + 0 + 0)) :=
      ((hcons_lim.add hscore_eq).add hM_lim).add hhess_lim
    rw [add_zero, add_zero, add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (Eventually.of_forall fun _ ↦ bot_le) (eventually_ge_atTop 1 |>.mono fun n hn1 ↦ ?_)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    let A1 := {ω | δ ≤ dist (θ_hat n ω) θ₀}
    let A2 := {ω | ∑ i ∈ Finset.range n, vecScore f (θ_hat n ω) (X i ω) ≠ 0}
    let A3 := {ω | 1 ≤ |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, M (X i ω) - ∫ a, M a ∂P θ₀|}
    let A4 := ⋃ l : Fin p, {ω | η / 4 ≤ |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
      vecHessianEntry f θ₀ (X i ω) k l - (-I₀ k l)|}
    have hmono : {ω | ε ≤ dist (H_n n ω k j) (I₀ k j)} ⊆ A1 ∪ A2 ∪ A3 ∪ A4 := by
      intro ω hω
      simp only [A1, A2, A3, A4, Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion] at hω ⊢
      by_contra! hnot
      obtain ⟨⟨⟨hdist_lt, hsc0⟩, hM_lt⟩, hF_lt⟩ := hnot
      by_cases hθ_eq : θ_hat n ω = θ₀
      · have hH_eq : H_n n ω k j = I₀ k j := by
          dsimp only [H_n]
          rw [Matrix.of_apply, ite_eq_left hθ_eq]
        rw [hH_eq, dist_self] at hω
        exact hε.not_ge hω
      · let d : EuclideanSpace ℝ (Fin p) := θ_hat n ω - θ₀
        have hd_ne : d ≠ 0 := sub_ne_zero.mpr hθ_eq
        have hd_norm_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
        have hd_lt : ‖d‖ < δ := by simpa only [d, ← dist_eq_norm] using hdist_lt
        let Φ : ℝ → ℝ := fun t ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
          (vecScore f (θ₀ + t • d) (X i ω)) k
        have hΦ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
            HasDerivAt Φ ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ∑ l : Fin p,
              vecHessianEntry f (θ₀ + t • d) (X i ω) k l * d l) t := by
          intro t ht
          have hγ : HasDerivAt (fun s : ℝ ↦ θ₀ + s • d) d t := by
            simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const d).const_add θ₀
          have hpt_mem : θ₀ + t • d ∈ Metric.ball θ₀ r := by
            rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
              Real.norm_of_nonneg ht.1]
            calc t * ‖d‖ ≤ 1 * ‖d‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg d)
              _ = ‖d‖ := one_mul _
              _ < δ := hd_lt
              _ ≤ r := min_le_left _ _
          have hterm : ∀ i ∈ Finset.range n,
              HasDerivAt (fun s : ℝ ↦ (vecScore f (θ₀ + s • d) (X i ω)) k)
                (∑ l : Fin p, vecHessianEntry f (θ₀ + t • d) (X i ω) k l * d l) t := by
            intro i _
            have hfd := (hdiff_score (θ₀ + t • d) hpt_mem (X i ω) k).hasFDerivAt
            have hcomp := hfd.comp_hasDerivAt t hγ
            have hd_exp : d = ∑ l : Fin p, d l • EuclideanSpace.single l (1 : ℝ) := by
              ext m
              simp [EuclideanSpace.single, Pi.single_apply]
            have hlin : fderiv ℝ (fun w ↦ (vecScore f w (X i ω)) k) (θ₀ + t • d) d =
                ∑ l : Fin p, vecHessianEntry f (θ₀ + t • d) (X i ω) k l * d l := by
              conv_lhs => arg 2; rw [hd_exp]
              rw [map_sum]
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              rw [map_smul, smul_eq_mul, mul_comm]
              rfl
            rwa [← hlin]
          exact (HasDerivAt.fun_sum hterm).const_mul (n : ℝ)⁻¹
        have hΦ_cont : ContinuousOn Φ (Set.Icc 0 1) := fun t ht ↦
          (hΦ_deriv t ht).continuousAt.continuousWithinAt
        have hΦ_int : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
            HasDerivAt Φ ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ∑ l : Fin p,
              vecHessianEntry f (θ₀ + t • d) (X i ω) k l * d l) t :=
          fun t ht ↦ hΦ_deriv t (Set.Ioo_subset_Icc_self ht)
        obtain ⟨t, ht_mem, ht_eq⟩ := exists_hasDerivAt_eq_slope Φ _ zero_lt_one hΦ_cont hΦ_int
        have hΦ1 : Φ 1 = 0 := by
          dsimp only [Φ]
          rw [one_smul, add_sub_cancel]
          have h0 : (∑ i ∈ Finset.range n, vecScore f (θ_hat n ω) (X i ω)) k = 0 := by
            rw [hsc0]
            rfl
          have h0' : ∑ i ∈ Finset.range n, (vecScore f (θ_hat n ω) (X i ω)) k = 0 := by
            simpa only [WithLp.ofLp_sum, Finset.sum_apply] using h0
          rw [h0', mul_zero]
        have hΦ0 : Φ 0 = u_n n ω k := by
          dsimp only [Φ, u_n]
          rw [zero_smul, add_zero]
          simp only [PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply]
        have h_u_eq : u_n n ω k = -∑ l : Fin p, ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
            vecHessianEntry f (θ₀ + t • d) (X i ω) k l) * d l := by
          rw [hΦ1, hΦ0, zero_sub, sub_zero, div_one, Finset.sum_comm, Finset.mul_sum] at ht_eq
          have hrew : ∀ l : Fin p, (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
              vecHessianEntry f (θ₀ + t • d) (X i ω) k l * d l =
              ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
                vecHessianEntry f (θ₀ + t • d) (X i ω) k l) * d l := fun l ↦ by
            rw [← Finset.sum_mul, mul_assoc]
          simp_rw [hrew] at ht_eq
          linarith
        have hI_d : (I₀.toEuclideanLin d) k = ∑ l : Fin p, I₀ k l * d l := rfl
        have hdiff_u : u_n n ω k - (I₀.toEuclideanLin d) k =
            -∑ l : Fin p, ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
              vecHessianEntry f (θ₀ + t • d) (X i ω) k l + I₀ k l) * d l := by
          rw [h_u_eq, hI_d]
          simp_rw [add_mul, Finset.sum_add_distrib]
          ring
        have h_t_mem : θ₀ + t • d ∈ Metric.ball θ₀ r := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg ht_mem.1.le]
          calc t * ‖d‖ ≤ 1 * ‖d‖ := mul_le_mul_of_nonneg_right ht_mem.2.le (norm_nonneg d)
            _ = ‖d‖ := one_mul _
            _ < δ := hd_lt
            _ ≤ r := min_le_left _ _
        have h_t_dist : dist (θ₀ + t • d) θ₀ < δ := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_mem.1.le]
          calc t * ‖d‖ ≤ 1 * ‖d‖ := mul_le_mul_of_nonneg_right ht_mem.2.le (norm_nonneg d)
            _ = ‖d‖ := one_mul _
            _ < δ := hd_lt
        have hM_sum_lt : (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, M (X i ω) < C := by
          have h := (abs_lt.mp hM_lt).right
          dsimp only [C]
          linarith
        have h_kl_bd : ∀ l : Fin p, |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
            vecHessianEntry f (θ₀ + t • d) (X i ω) k l + I₀ k l| < η := by
          intro l
          have h_lip_avg : |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
              vecHessianEntry f (θ₀ + t • d) (X i ω) k l -
              (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
                vecHessianEntry f θ₀ (X i ω) k l| ≤
              ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, M (X i ω)) * dist (θ₀ + t • d) θ₀ := by
            rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.mpr hn_pos),
              mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hn_pos.le)
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            rw [Finset.sum_mul]
            exact Finset.sum_le_sum fun i _ ↦ hM_lip (θ₀ + t • d) h_t_mem (X i ω) k l
          have hCδ : C * δ ≤ η / 2 := by
            calc C * δ ≤ C * (η / (2 * C)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC_pos.le
              _ = η / 2 := by field_simp [hC_pos.ne']
          have h_lip_lt : |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
              vecHessianEntry f (θ₀ + t • d) (X i ω) k l -
              (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
                vecHessianEntry f θ₀ (X i ω) k l| < η / 2 := by
            refine h_lip_avg.trans_lt (lt_of_lt_of_le ?_ hCδ)
            rcases eq_or_lt_of_le (dist_nonneg (x := θ₀ + t • d) (y := θ₀)) with h0 | hd_pos
            · rw [← h0, mul_zero]
              exact mul_pos hC_pos hδ
            · exact (mul_lt_mul_of_pos_right hM_sum_lt hd_pos).trans
                (mul_lt_mul_of_pos_left h_t_dist hC_pos)
          have htri : |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
              vecHessianEntry f (θ₀ + t • d) (X i ω) k l + I₀ k l| ≤
              |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
                vecHessianEntry f (θ₀ + t • d) (X i ω) k l -
                (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
                  vecHessianEntry f θ₀ (X i ω) k l| +
              |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
                vecHessianEntry f θ₀ (X i ω) k l - (-I₀ k l)| := by
            rw [← sub_neg_eq_add ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
              vecHessianEntry f (θ₀ + t • d) (X i ω) k l) (I₀ k l)]
            exact abs_sub_le _ _ (-I₀ k l)
          have hfl := hF_lt l
          linarith
        have h_u_bd : |u_n n ω k - (I₀.toEuclideanLin d) k| ≤
            (∑ l : Fin p, |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
              vecHessianEntry f (θ₀ + t • d) (X i ω) k l + I₀ k l|) * ‖d‖ := by
          rw [hdiff_u, abs_neg]
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun l _ ↦ ?_
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le d l
        have hH_sub : |H_n n ω k j - I₀ k j| =
            (|u_n n ω k - (I₀.toEuclideanLin d) k| * |d j|) / ‖d‖ ^ 2 := by
          dsimp only [H_n]
          rw [Matrix.of_apply, ite_eq_right hθ_eq, add_sub_cancel_left]
          change |((u_n n ω k - (I₀.toEuclideanLin d) k) * d j) / ‖d‖ ^ 2| = _
          rw [abs_div, abs_mul, abs_of_pos (sq_pos_of_pos hd_norm_pos)]
        have h_dj : |d j| ≤ ‖d‖ := by
          simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le d j
        have h_H_bd : |H_n n ω k j - I₀ k j| < ε := by
          rw [hH_sub]
          have h1 : (|u_n n ω k - (I₀.toEuclideanLin d) k| * |d j|) / ‖d‖ ^ 2 ≤
              (((∑ l : Fin p, |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
                vecHessianEntry f (θ₀ + t • d) (X i ω) k l + I₀ k l|) * ‖d‖) * ‖d‖) /
                ‖d‖ ^ 2 := by
            gcongr
          have h2 : (((∑ l : Fin p, |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
              vecHessianEntry f (θ₀ + t • d) (X i ω) k l + I₀ k l|) * ‖d‖) * ‖d‖) / ‖d‖ ^ 2 =
              ∑ l : Fin p, |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
                vecHessianEntry f (θ₀ + t • d) (X i ω) k l + I₀ k l| := by
            field_simp [hd_norm_pos.ne']
          have h3 : ∑ l : Fin p, |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
              vecHessianEntry f (θ₀ + t • d) (X i ω) k l + I₀ k l| < (p : ℝ) * η := by
            calc ∑ l : Fin p, _ < ∑ _l : Fin p, η :=
                  Finset.sum_lt_sum_of_nonempty ⟨k, Finset.mem_univ k⟩ fun l _ ↦ h_kl_bd l
              _ = (p : ℝ) * η := by simp [Finset.card_univ]
          have h4 : (p : ℝ) * η < ε := by
            dsimp only [η]
            rw [mul_div_assoc', div_lt_iff₀ (by positivity : (0 : ℝ) < (p : ℝ) + 1)]
            nlinarith
          exact lt_of_le_of_lt (h1.trans_eq h2) (h3.trans h4)
        exact h_H_bd.not_ge (by simpa only [Real.dist_eq] using hω)
    have h4_le : μ A4 ≤ ∑ l : Fin p, μ {ω | η / 4 ≤ |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        vecHessianEntry f θ₀ (X i ω) k l - (-I₀ k l)|} :=
      measure_iUnion_fintype_le μ _
    calc μ {ω | ε ≤ dist (H_n n ω k j) (I₀ k j)}
        ≤ μ (A1 ∪ A2 ∪ A3 ∪ A4) := measure_mono hmono
      _ ≤ μ (A1 ∪ A2 ∪ A3) + μ A4 := measure_union_le _ _
      _ ≤ (μ (A1 ∪ A2) + μ A3) + μ A4 := by gcongr; exact measure_union_le _ _
      _ ≤ (μ A1 + μ A2 + μ A3) + μ A4 := by gcongr; exact measure_union_le _ _
      _ ≤ _ := by gcongr
  exact mle_multiparameter_asymptotically_normal hI₀ hmem hzero hindep hX hθ_meas hH_meas hH_prob
    h_taylor hW

/-- **Asymptotic Normality of the Multiparameter MLE from `IsMLE` & Third-Derivative Bounds**
(Wasserman, Theorem 9.27). -/
theorem mle_multiparameter_asymptotically_normal_of_isMLE_and_third_deriv
    {Ω Ω' α : Type*} {p : ℕ} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace α]
    {μ : Measure Ω} {μ' : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    {P : EuclideanSpace ℝ (Fin p) → Measure α}
    {f : EuclideanSpace ℝ (Fin p) → α → ℝ} {θ₀ : EuclideanSpace ℝ (Fin p)}
    (hI₀ : (fisherInfoMatrix P f θ₀).PosDef)
    (hmem : MemLp (vecScore f θ₀) 2 (P θ₀))
    (hzero : ∫ x, vecScore f θ₀ x ∂P θ₀ = 0)
    {X : ℕ → Ω → α} (hindep : iIndepFun X μ) (hX : ∀ i, HasLaw (X i) (P θ₀) μ)
    (hpos : ∀ θ a, 0 < f θ a)
    {θ_hat : ∀ n, (Fin n → α) → EuclideanSpace ℝ (Fin p)}
    (hmle : ∀ᶠ n in atTop, IsMLE (likelihoodProd f) (θ_hat n))
    (hθ_meas : ∀ n, AEMeasurable (fun ω ↦ θ_hat n (fun i : Fin n ↦ X i.val ω)) μ)
    (hcons : Ch06.IsWeaklyConsistent μ (fun n ω ↦ θ_hat n (fun i : Fin n ↦ X i.val ω)) θ₀)
    (hdiff_f : ∀ n (x : Fin n → α) i, DifferentiableAt ℝ (fun u ↦ f u (x i)) (θ_hat n x))
    {r : ℝ} (hr : 0 < r)
    (hdiff_score : ∀ u ∈ Metric.ball θ₀ r, ∀ a (k : Fin p),
      DifferentiableAt ℝ (fun w ↦ (vecScore f w a) k) u)
    (hhess_int : ∀ k j : Fin p, Integrable (fun a ↦ vecHessianEntry f θ₀ a k j) (P θ₀))
    (hhess_mean : ∀ k j : Fin p,
      ∫ a, vecHessianEntry f θ₀ a k j ∂P θ₀ = -fisherInfoMatrix P f θ₀ k j)
    {M : α → ℝ} (hM_int : Integrable M (P θ₀))
    (hd3 : ∀ u ∈ Metric.ball θ₀ r, ∀ a (k j : Fin p),
      ‖fderiv ℝ (fun w ↦ vecHessianEntry f w a k j) u‖ ≤ M a)
    (hdiff2 : ∀ u ∈ Metric.ball θ₀ r, ∀ a (k j : Fin p),
      DifferentiableAt ℝ (fun w ↦ vecHessianEntry f w a k j) u)
    {W : Ω' → EuclideanSpace ℝ (Fin p)}
    (hW : HasLaw W (multivariateGaussian 0 (fisherInfoMatrix P f θ₀)⁻¹) μ') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) • (θ_hat n (fun i : Fin n ↦ X i.val ω) - θ₀))
      atTop W (fun _ ↦ μ) μ' := by
  have hscore_eq : Tendsto (fun n ↦ μ {ω | ∑ i ∈ Finset.range n,
      vecScore f (θ_hat n (fun i : Fin n ↦ X i.val ω)) (X i ω) ≠ 0}) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hmle] with n hn_mle
    have hempty : {ω | ∑ i ∈ Finset.range n,
        vecScore f (θ_hat n (fun i : Fin n ↦ X i.val ω)) (X i ω) ≠ 0} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
      let x : Fin n → α := fun i ↦ X i.val ω
      rw [← Fin.sum_univ_eq_sum_range fun i ↦ vecScore f (θ_hat n x) (X i ω)]
      exact vecScore_eq_zero_of_isMLE hn_mle hpos (hdiff_f n) x
    rw [hempty, measure_empty]
  have hM_lip : ∀ u ∈ Metric.ball θ₀ r, ∀ a (k j : Fin p),
      |vecHessianEntry f u a k j - vecHessianEntry f θ₀ a k j| ≤ M a * dist u θ₀ := by
    intro u hu a k j
    have hmvt := (convex_ball θ₀ r).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun w ↦ vecHessianEntry f w a k j)
      (fun w hw ↦ (hdiff2 w hw a k j).hasFDerivAt.hasFDerivWithinAt)
      (fun w hw ↦ hd3 w hw a k j) (Metric.mem_ball_self hr) hu
    rw [Real.norm_eq_abs, ← dist_eq_norm] at hmvt
    exact hmvt
  exact mle_multiparameter_asymptotically_normal_of_hessian_lipschitz hI₀ hmem hzero hindep hX
    hθ_meas hcons hscore_eq hr hdiff_score hhess_int hhess_mean hM_int hM_lip hW

/-- **Estimated Marginal Standard Error for Multiparameter MLE** (Wasserman, Theorem 9.27):
`sê(θ_hat_j) = √(S_hat_{jj} / max n 1)`. -/
noncomputable def mleMarginalStdErr (s_jj : ℝ) (n : ℕ) : ℝ :=
  √(s_jj / max (n : ℝ) 1)

/-- **Studentized Marginal Asymptotic Normality for Multiparameter MLEs** (Wasserman, Theorem 9.27):
if `√n • (θ_hat n - θ₀) →ᵈ N(0, S)` with `S_{jj} > 0` and `S_hat_jj n →ᵖ S_{jj}`, then
`(θ_hat n j - θ₀ j) / mleMarginalStdErr (S_hat_jj n) n →ᵈ N(0, 1)`. -/
theorem mle_multiparameter_marginal_studentized {Ω Ω' Ω'' : Type*} {p : ℕ}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace Ω'']
    {μ : Measure Ω} {μ' : Measure Ω'} {μ'' : Measure Ω''}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] [IsProbabilityMeasure μ'']
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {θ₀ : EuclideanSpace ℝ (Fin p)}
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef)
    {W : Ω' → EuclideanSpace ℝ (Fin p)} (hW : HasLaw W (multivariateGaussian 0 S) μ')
    (hnorm : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (θ_hat n ω - θ₀)) atTop W
      (fun _ ↦ μ) μ')
    (hθ_meas : ∀ n, AEMeasurable (θ_hat n) μ)
    (j : Fin p) (hs_jj : 0 < S j j) {s_hat : ℕ → Ω → ℝ}
    (hs_meas : ∀ n, AEMeasurable (s_hat n) μ)
    (hs_prob : TendstoInMeasure μ s_hat atTop (fun _ ↦ S j j))
    {Z : Ω'' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) μ'') :
    TendstoInDistribution
      (fun n ω ↦ (θ_hat n ω j - θ₀ j) / mleMarginalStdErr (s_hat n ω) n)
      atTop Z (fun _ ↦ μ) μ'' := by
  have hmarg := mle_multiparameter_marginal_asymptotically_normal hS hW hnorm j
    (Z := (id : ℝ → ℝ)) (μ'' := gaussianReal 0 (S j j).toNNReal)
    ⟨aemeasurable_id, Measure.map_id⟩
  let se₀ : ℕ → Ω → ℝ := fun n _ ↦ mleMarginalStdErr (S j j) n
  have hse₀_pos : ∀ n ω, 0 < se₀ n ω := fun n _ ↦ by
    have hmax : (0 : ℝ) < max (n : ℝ) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    exact Real.sqrt_pos.mpr (div_pos hs_jj hmax)
  have hse₀_meas : ∀ n, AEMeasurable (se₀ n) μ := fun _ ↦ aemeasurable_const
  have hse_hat_meas : ∀ n, AEMeasurable (fun ω ↦ mleMarginalStdErr (s_hat n ω) n) μ := fun n ↦
    ((measurable_id.div_const (max (n : ℝ) 1)).sqrt).comp_aemeasurable (hs_meas n)
  have hstud0 : Ch06.IsAsymptoticallyNormal μ (fun n ω ↦ θ_hat n ω j) se₀ (θ₀ j) := by
    let c : ℝ := (√(S j j))⁻¹
    have hmul := hmarg.continuous_comp (g := fun z : ℝ ↦ z * c) (continuous_id.mul continuous_const)
    have hlaw : (gaussianReal 0 (S j j).toNNReal).map (fun z : ℝ ↦ z * c) =
        gaussianReal 0 1 := by
      have hfun : (fun z : ℝ ↦ z * c) = fun z : ℝ ↦ c * z := by ext z; ring
      rw [hfun, gaussianReal_map_const_mul, mul_zero]
      congr 1
      apply NNReal.coe_injective
      simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_one, c, inv_pow,
        Real.sq_sqrt hs_jj.le, Real.coe_toNNReal _ hs_jj.le]
      exact inv_mul_cancel₀ hs_jj.ne'
    have hZ0 : TendstoInDistribution (fun (n : ℕ) ω ↦ (√(n : ℝ) * (θ_hat n ω j - θ₀ j)) * c)
        atTop (id : ℝ → ℝ) (fun _ ↦ μ) (gaussianReal 0 1) := by
      refine ⟨hmul.forall_aemeasurable, aemeasurable_id, ?_⟩
      have h_eq : (⟨(gaussianReal 0 (S j j).toNNReal).map (fun z : ℝ ↦ z * c),
          inferInstance⟩ : ProbabilityMeasure ℝ) = ⟨(gaussianReal 0 1).map id, inferInstance⟩ :=
        Subtype.ext (hlaw.trans Measure.map_id.symm)
      exact h_eq ▸ hmul.tendsto
    have hsame : ∀ᶠ (n : ℕ) in atTop, ∀ ω,
        (θ_hat n ω j - θ₀ j) / se₀ n ω = (√(n : ℝ) * (θ_hat n ω j - θ₀ j)) * c := by
      refine eventually_atTop.mpr ⟨1, fun n hn ω ↦ ?_⟩
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
      dsimp only [se₀, mleMarginalStdErr, c]
      rw [max_eq_left hn1, Real.sqrt_div hs_jj.le, div_div_eq_mul_div, ← div_eq_mul_inv]
      ring
    have hm_se : ∀ n, AEMeasurable (fun ω ↦ (θ_hat n ω j - θ₀ j) / se₀ n ω) μ := fun n ↦
      (((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp_aemeasurable
        (hθ_meas n)).sub_const (θ₀ j)).div (hse₀_meas n)
    refine ⟨hm_se, aemeasurable_id, hZ0.tendsto.congr' ?_⟩
    filter_upwards [hsame] with n hn
    apply Subtype.ext
    change μ.map (fun ω ↦ (√(n : ℝ) * (θ_hat n ω j - θ₀ j)) * c) =
      μ.map (fun ω ↦ (θ_hat n ω j - θ₀ j) / se₀ n ω)
    exact Measure.map_congr (ae_of_all _ fun ω ↦ (hn ω).symm)
  have hratio : TendstoInMeasure μ
      (fun n ω ↦ mleMarginalStdErr (s_hat n ω) n / se₀ n ω) atTop (fun _ ↦ (1 : ℝ)) := by
    let g : ℝ → ℝ := fun y ↦ √y / √(S j j)
    have hg_cont : ContinuousAt g (S j j) :=
      Real.continuous_sqrt.continuousAt.div continuousAt_const (Real.sqrt_ne_zero'.mpr hs_jj)
    have hg0 : g (S j j) = 1 := div_self (Real.sqrt_ne_zero'.mpr hs_jj)
    have hg_prob := tendstoInMeasure_comp_continuousAt hs_prob hg_cont
    rw [hg0] at hg_prob
    rw [tendstoInMeasure_iff_dist] at hg_prob ⊢
    intro ε hε
    refine (hg_prob ε hε).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    congr 1
    ext ω
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hsn : √(n : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hn_pos
    have heq : mleMarginalStdErr (s_hat n ω) n / se₀ n ω = g (s_hat n ω) := by
      dsimp only [mleMarginalStdErr, se₀, g]
      rw [max_eq_left hn1, Real.sqrt_div' _ hn_pos.le, Real.sqrt_div' _ hn_pos.le]
      field_simp [hsn]
    simp only [Set.mem_ofPred_eq, heq]
  have hstud_hat := Ch06.isAsymptoticallyNormal_of_slutsky hstud0 hse₀_pos hse₀_meas
    hse_hat_meas hratio
  refine ⟨hstud_hat.forall_aemeasurable, hZ.aemeasurable, ?_⟩
  have h_eq : (⟨(gaussianReal 0 1).map id, inferInstance⟩ : ProbabilityMeasure ℝ) =
      ⟨μ''.map Z, inferInstance⟩ := Subtype.ext (Measure.map_id.trans hZ.map_eq.symm)
  exact h_eq ▸ hstud_hat.tendsto

/-- **Asymptotic Coverage of Multiparameter Marginal MLE CI** (Wasserman, Theorem 9.27). -/
theorem mle_multiparameter_marginal_ci_coverage {Ω Ω' : Type*} {p : ℕ}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {μ' : Measure Ω'}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {θ₀ : EuclideanSpace ℝ (Fin p)}
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef)
    {W : Ω' → EuclideanSpace ℝ (Fin p)} (hW : HasLaw W (multivariateGaussian 0 S) μ')
    (hnorm : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (θ_hat n ω - θ₀)) atTop W
      (fun _ ↦ μ) μ')
    (hθ_meas : ∀ n, AEMeasurable (θ_hat n) μ) (j : Fin p) (hs_jj : 0 < S j j)
    {s_hat : ℕ → Ω → ℝ} (hs_meas : ∀ n, AEMeasurable (s_hat n) μ)
    (hs_prob : TendstoInMeasure μ s_hat atTop (fun _ ↦ S j j))
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n ↦ μ.real {ω | θ₀ j ∈ Ch06.normalConfidenceInterval (θ_hat n ω j)
      (mleMarginalStdErr (s_hat n ω) n) α}) atTop (𝓝 (1 - α)) := by
  have hstud := mle_multiparameter_marginal_studentized hS hW hnorm hθ_meas j hs_jj hs_meas
    hs_prob (Z := (id : ℝ → ℝ)) (μ'' := gaussianReal 0 1) ⟨aemeasurable_id, Measure.map_id⟩
  have hse_nonpos : Tendsto (fun n ↦ μ.real {ω | mleMarginalStdErr (s_hat n ω) n ≤ 0})
      atTop (𝓝 0) := by
    rw [tendstoInMeasure_iff_measureReal_dist] at hs_prob
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hs_prob (S j j / 2) (half_pos hs_jj)) (fun _ ↦ measureReal_nonneg) fun n ↦
      measureReal_mono fun ω hω ↦ ?_
    simp only [Set.mem_ofPred_eq, Real.dist_eq] at hω ⊢
    by_contra! hlt
    have hs_pos : 0 < s_hat n ω := by linarith [(abs_lt.mp hlt).left]
    have hmax : (0 : ℝ) < max (n : ℝ) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    exact hω.not_gt (Real.sqrt_pos.mpr (div_pos hs_pos hmax))
  exact normalConfidenceInterval_asymptotic_coverage_of_eventually_pos_indexed hα hstud hse_nonpos

/-- **Estimated Standard Error for Multiparameter Delta-Method MLEs** (Wasserman, Theorem 9.28):
`sê(g(θ_hat)) = √((∇g(θ_hat)ᵀ S_hat ∇g(θ_hat)) / max n 1)`. -/
noncomputable def mleMultiparameterDeltaStdErr {p : ℕ}
    (grad : EuclideanSpace ℝ (Fin p) → Fin p → ℝ) (θ_hat : EuclideanSpace ℝ (Fin p))
    (S_hat : Matrix (Fin p) (Fin p) ℝ) (n : ℕ) : ℝ :=
  √((grad θ_hat ⬝ᵥ (S_hat *ᵥ grad θ_hat)) / max (n : ℝ) 1)

/-- **Studentized Multiparameter Delta Method for MLEs** (Wasserman, Theorem 9.28):
if `√n • (θ_hat n - θ₀) →ᵈ N(0, S)`, `S_hat n →ᵖ S` entrywise, `g` is differentiable at `θ₀`
with continuous gradient `grad` and `0 < grad θ₀ ⬝ᵥ (S *ᵥ grad θ₀)`, then
`(g (θ_hat n) - g θ₀) / mleMultiparameterDeltaStdErr grad (θ_hat n) (S_hat n) n →ᵈ N(0, 1)`. -/
theorem mle_multiparameter_delta_method_studentized {Ω Ω' Ω'' : Type*} {p : ℕ}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace Ω'']
    {μ : Measure Ω} {μ' : Measure Ω'} {μ'' : Measure Ω''}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] [IsProbabilityMeasure μ'']
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {θ₀ : EuclideanSpace ℝ (Fin p)}
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef)
    {W : Ω' → EuclideanSpace ℝ (Fin p)} (hW : HasLaw W (multivariateGaussian 0 S) μ')
    (hnorm : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (θ_hat n ω - θ₀)) atTop W
      (fun _ ↦ μ) μ')
    (_hθ_meas : ∀ n, AEMeasurable (θ_hat n) μ)
    {S_hat : ℕ → Ω → Matrix (Fin p) (Fin p) ℝ}
    (hS_meas : ∀ k j n, AEMeasurable (fun ω ↦ S_hat n ω k j) μ)
    (hS_prob : ∀ k j, TendstoInMeasure μ (fun n ω ↦ S_hat n ω k j) atTop (fun _ ↦ S k j))
    {g : EuclideanSpace ℝ (Fin p) → ℝ} {L : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ}
    (hg : HasFDerivAt g L θ₀) (hgθ : ∀ n, AEMeasurable (fun ω ↦ g (θ_hat n ω)) μ)
    {grad : EuclideanSpace ℝ (Fin p) → Fin p → ℝ}
    (hgrad0 : grad θ₀ = fun j : Fin p ↦ L (EuclideanSpace.single j 1))
    (hgrad_cont : ContinuousAt grad θ₀)
    (hgrad_meas : ∀ j n, AEMeasurable (fun ω ↦ grad (θ_hat n ω) j) μ)
    (hv_pos : 0 < grad θ₀ ⬝ᵥ (S *ᵥ grad θ₀))
    {Z : Ω'' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) μ'') :
    TendstoInDistribution
      (fun n ω ↦ (g (θ_hat n ω) - g θ₀) /
        mleMultiparameterDeltaStdErr grad (θ_hat n ω) (S_hat n ω) n)
      atTop Z (fun _ ↦ μ) μ'' := by
  let v : ℝ := grad θ₀ ⬝ᵥ (S *ᵥ grad θ₀)
  have hv_eq : (fun j : Fin p ↦ L (EuclideanSpace.single j 1)) ⬝ᵥ
      (S *ᵥ fun j : Fin p ↦ L (EuclideanSpace.single j 1)) = v := by
    simp only [v, hgrad0]
  have hdelta := mle_multiparameter_delta_method_real hS hW hnorm hg hgθ
    (Z := (id : ℝ → ℝ)) (μ'' := gaussianReal 0 v.toNNReal)
    ⟨aemeasurable_id, by simpa only [hv_eq] using Measure.map_id⟩
  let se₀ : ℕ → Ω → ℝ := fun n _ ↦ √(v / max (n : ℝ) 1)
  have hse₀_pos : ∀ n ω, 0 < se₀ n ω := fun n _ ↦ by
    have hmax : (0 : ℝ) < max (n : ℝ) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    exact Real.sqrt_pos.mpr (div_pos hv_pos hmax)
  have hse₀_meas : ∀ n, AEMeasurable (se₀ n) μ := fun _ ↦ aemeasurable_const
  let q_hat : ℕ → Ω → ℝ := fun n ω ↦ grad (θ_hat n ω) ⬝ᵥ (S_hat n ω *ᵥ grad (θ_hat n ω))
  have hq_meas : ∀ n, AEMeasurable (q_hat n) μ := fun n ↦ by
    simp only [q_hat, dotProduct, mulVec]
    exact Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
      (hgrad_meas i n).mul (Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦
        (hS_meas i j n).mul (hgrad_meas j n))
  have hse_hat_meas : ∀ n, AEMeasurable (fun ω ↦
      mleMultiparameterDeltaStdErr grad (θ_hat n ω) (S_hat n ω) n) μ := fun n ↦
    ((measurable_id.div_const (max (n : ℝ) 1)).sqrt).comp_aemeasurable (hq_meas n)
  have hstud0 : Ch06.IsAsymptoticallyNormal μ (fun n ω ↦ g (θ_hat n ω)) se₀ (g θ₀) := by
    let c : ℝ := (√v)⁻¹
    have hv : 0 < v := hv_pos
    have hmul := hdelta.continuous_comp (g := fun z : ℝ ↦ z * c)
      (continuous_id.mul continuous_const)
    have hlaw : (gaussianReal 0 v.toNNReal).map (fun z : ℝ ↦ z * c) = gaussianReal 0 1 := by
      have hfun : (fun z : ℝ ↦ z * c) = fun z : ℝ ↦ c * z := by ext z; ring
      rw [hfun, gaussianReal_map_const_mul, mul_zero]
      congr 1
      apply NNReal.coe_injective
      simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_one, c, inv_pow,
        Real.sq_sqrt hv.le, Real.coe_toNNReal _ hv.le]
      exact inv_mul_cancel₀ hv.ne'
    have hZ0 : TendstoInDistribution (fun (n : ℕ) ω ↦ (√(n : ℝ) * (g (θ_hat n ω) - g θ₀)) * c)
        atTop (id : ℝ → ℝ) (fun _ ↦ μ) (gaussianReal 0 1) := by
      refine ⟨hmul.forall_aemeasurable, aemeasurable_id, ?_⟩
      have h_eq : (⟨(gaussianReal 0 v.toNNReal).map (fun z : ℝ ↦ z * c), inferInstance⟩ :
          ProbabilityMeasure ℝ) = ⟨(gaussianReal 0 1).map id, inferInstance⟩ :=
        Subtype.ext (hlaw.trans Measure.map_id.symm)
      exact h_eq ▸ hmul.tendsto
    have hsame : ∀ᶠ (n : ℕ) in atTop, ∀ ω,
        (g (θ_hat n ω) - g θ₀) / se₀ n ω = (√(n : ℝ) * (g (θ_hat n ω) - g θ₀)) * c := by
      refine eventually_atTop.mpr ⟨1, fun n hn ω ↦ ?_⟩
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
      dsimp only [se₀, c]
      rw [max_eq_left hn1, Real.sqrt_div hv_pos.le, div_div_eq_mul_div, ← div_eq_mul_inv]
      ring
    have hm_se : ∀ n, AEMeasurable (fun ω ↦ (g (θ_hat n ω) - g θ₀) / se₀ n ω) μ := fun n ↦
      ((hgθ n).sub_const (g θ₀)).div (hse₀_meas n)
    refine ⟨hm_se, aemeasurable_id, hZ0.tendsto.congr' ?_⟩
    filter_upwards [hsame] with n hn
    apply Subtype.ext
    change μ.map (fun ω ↦ (√(n : ℝ) * (g (θ_hat n ω) - g θ₀)) * c) =
      μ.map (fun ω ↦ (g (θ_hat n ω) - g θ₀) / se₀ n ω)
    exact Measure.map_congr (ae_of_all _ fun ω ↦ (hn ω).symm)
  have hcons := tendstoInMeasure_of_sqrt_smul_tendstoInDistribution hnorm
  have hgrad_prob : TendstoInMeasure μ (fun n ω ↦ grad (θ_hat n ω)) atTop (fun _ ↦ grad θ₀) :=
    tendstoInMeasure_comp_continuousAt hcons hgrad_cont
  have hS_mat_prob : TendstoInMeasure μ (fun n ω i j ↦ S_hat n ω i j) atTop
      (fun _ i j ↦ S i j) := by
    rw [tendstoInMeasure_iff_dist]
    intro ε hε
    have hsum : Tendsto (fun (n : ℕ) ↦ ∑ i : Fin p, ∑ j : Fin p,
        μ {ω | ε ≤ dist (S_hat n ω i j) (S i j)}) atTop (𝓝 0) := by
      have h0 : (∑ _i : Fin p, ∑ _j : Fin p, (0 : ENNReal)) = 0 := by simp
      rw [← h0]
      exact tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_finsetSum Finset.univ fun j _ ↦
        (tendstoInMeasure_iff_dist.mp (hS_prob i j)) ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ ↦ bot_le) fun n ↦ ?_
    have hsub : {ω | ε ≤ dist (fun i j ↦ S_hat n ω i j) (fun i j ↦ S i j)} ⊆
        ⋃ i : Fin p, ⋃ j : Fin p, {ω | ε ≤ dist (S_hat n ω i j) (S i j)} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at hω ⊢
      by_contra! hlt
      exact hω.not_gt ((dist_pi_lt_iff hε).mpr fun i ↦ (dist_pi_lt_iff hε).mpr fun j ↦ hlt i j)
    exact (measure_mono hsub).trans (le_trans (measure_iUnion_fintype_le μ _)
      (Finset.sum_le_sum fun i _ ↦ measure_iUnion_fintype_le μ _))
  have hS_mat_meas : ∀ n, AEMeasurable (fun ω i j ↦ S_hat n ω i j) μ := fun n ↦
    aemeasurable_pi_iff.mpr fun i ↦ aemeasurable_pi_iff.mpr fun j ↦ hS_meas i j n
  have hgrad_pi_meas : ∀ n, AEMeasurable (fun ω ↦ grad (θ_hat n ω)) μ := fun n ↦
    aemeasurable_pi_iff.mpr fun j ↦ hgrad_meas j n
  have hpair_dist : TendstoInDistribution (fun n ω ↦ (grad (θ_hat n ω), fun i j ↦ S_hat n ω i j))
      atTop (fun _ : Unit ↦ (grad θ₀, fun i j ↦ S i j)) (fun _ ↦ μ) (Measure.dirac ()) := by
    have hpair_prob := Ch05.tendstoInMeasure_prodMk hgrad_prob hS_mat_prob
    refine ⟨fun n ↦ (hgrad_pi_meas n).prodMk (hS_mat_meas n), aemeasurable_const, ?_⟩
    have h_eq := (Ch05.tendstoInDistribution_of_tendstoInMeasure
      (fun n ↦ (hgrad_pi_meas n).prodMk (hS_mat_meas n)) aemeasurable_const hpair_prob).tendsto
    simpa only [Measure.map_const, measure_univ, one_smul] using h_eq
  let q_fn : (Fin p → ℝ) × (Fin p → Fin p → ℝ) → ℝ :=
    fun pA ↦ pA.1 ⬝ᵥ (Matrix.of pA.2 *ᵥ pA.1)
  have hq_cont : Continuous q_fn := by
    simp only [q_fn, dotProduct, mulVec, Matrix.of_apply]
    exact continuous_finsetSum Finset.univ fun i _ ↦
      ((continuous_apply i).comp continuous_fst).mul
        (continuous_finsetSum Finset.univ fun j _ ↦
          ((continuous_apply j).comp ((continuous_apply i).comp continuous_snd)).mul
            ((continuous_apply j).comp continuous_fst))
  have hq_dist := hpair_dist.continuous_comp hq_cont
  have hq_prob : TendstoInMeasure μ q_hat atTop (fun _ ↦ v) := by
    have h_const_dist : TendstoInDistribution q_hat atTop (fun _ : Unit ↦ v)
        (fun _ ↦ μ) (Measure.dirac ()) := by
      refine hq_dist.congr (fun n ↦ .of_forall fun ω ↦ rfl) (.of_forall fun _ ↦ rfl)
    exact Ch05.tendstoInMeasure_const_of_tendstoInDistribution_const h_const_dist
  have hratio : TendstoInMeasure μ
      (fun n ω ↦ mleMultiparameterDeltaStdErr grad (θ_hat n ω) (S_hat n ω) n / se₀ n ω)
      atTop (fun _ ↦ (1 : ℝ)) := by
    let φ : ℝ → ℝ := fun y ↦ √y / √v
    have hφ_cont : ContinuousAt φ v :=
      Real.continuous_sqrt.continuousAt.div continuousAt_const (Real.sqrt_ne_zero'.mpr hv_pos)
    have hφ0 : φ v = 1 := div_self (Real.sqrt_ne_zero'.mpr hv_pos)
    have hφ_prob := tendstoInMeasure_comp_continuousAt hq_prob hφ_cont
    rw [hφ0] at hφ_prob
    rw [tendstoInMeasure_iff_dist] at hφ_prob ⊢
    intro ε hε
    refine (hφ_prob ε hε).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    congr 1
    ext ω
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hsn : √(n : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hn_pos
    have heq : mleMultiparameterDeltaStdErr grad (θ_hat n ω) (S_hat n ω) n / se₀ n ω =
        φ (q_hat n ω) := by
      dsimp only [mleMultiparameterDeltaStdErr, se₀, q_hat, φ]
      rw [max_eq_left hn1, Real.sqrt_div' _ hn_pos.le, Real.sqrt_div' _ hn_pos.le]
      field_simp [hsn]
    simp only [Set.mem_ofPred_eq, heq]
  have hstud_hat := Ch06.isAsymptoticallyNormal_of_slutsky hstud0 hse₀_pos hse₀_meas
    hse_hat_meas hratio
  refine ⟨hstud_hat.forall_aemeasurable, hZ.aemeasurable, ?_⟩
  have h_eq : (⟨(gaussianReal 0 1).map id, inferInstance⟩ : ProbabilityMeasure ℝ) =
      ⟨μ''.map Z, inferInstance⟩ := Subtype.ext (Measure.map_id.trans hZ.map_eq.symm)
  exact h_eq ▸ hstud_hat.tendsto

/-- **Asymptotic Coverage of Multiparameter Delta-Method MLE CI** (Wasserman, Theorem 9.28). -/
theorem mle_multiparameter_delta_method_ci_coverage {Ω Ω' : Type*} {p : ℕ}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {μ' : Measure Ω'}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {θ₀ : EuclideanSpace ℝ (Fin p)}
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef)
    {W : Ω' → EuclideanSpace ℝ (Fin p)} (hW : HasLaw W (multivariateGaussian 0 S) μ')
    (hnorm : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (θ_hat n ω - θ₀)) atTop W
      (fun _ ↦ μ) μ')
    (hθ_meas : ∀ n, AEMeasurable (θ_hat n) μ)
    {S_hat : ℕ → Ω → Matrix (Fin p) (Fin p) ℝ}
    (hS_meas : ∀ k j n, AEMeasurable (fun ω ↦ S_hat n ω k j) μ)
    (hS_prob : ∀ k j, TendstoInMeasure μ (fun n ω ↦ S_hat n ω k j) atTop (fun _ ↦ S k j))
    {g : EuclideanSpace ℝ (Fin p) → ℝ} {L : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ}
    (hg : HasFDerivAt g L θ₀) (hgθ : ∀ n, AEMeasurable (fun ω ↦ g (θ_hat n ω)) μ)
    {grad : EuclideanSpace ℝ (Fin p) → Fin p → ℝ}
    (hgrad0 : grad θ₀ = fun j : Fin p ↦ L (EuclideanSpace.single j 1))
    (hgrad_cont : ContinuousAt grad θ₀)
    (hgrad_meas : ∀ j n, AEMeasurable (fun ω ↦ grad (θ_hat n ω) j) μ)
    (hv_pos : 0 < grad θ₀ ⬝ᵥ (S *ᵥ grad θ₀))
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n ↦ μ.real {ω | g θ₀ ∈ Ch06.normalConfidenceInterval (g (θ_hat n ω))
      (mleMultiparameterDeltaStdErr grad (θ_hat n ω) (S_hat n ω) n) α}) atTop (𝓝 (1 - α)) := by
  have hstud := mle_multiparameter_delta_method_studentized hS hW hnorm hθ_meas hS_meas hS_prob hg
    hgθ hgrad0 hgrad_cont hgrad_meas hv_pos (Z := (id : ℝ → ℝ)) (μ'' := gaussianReal 0 1)
    ⟨aemeasurable_id, Measure.map_id⟩
  have hcons := tendstoInMeasure_of_sqrt_smul_tendstoInDistribution hnorm
  have hgrad_prob : TendstoInMeasure μ (fun n ω ↦ grad (θ_hat n ω)) atTop (fun _ ↦ grad θ₀) :=
    tendstoInMeasure_comp_continuousAt hcons hgrad_cont
  have hse_nonpos : Tendsto (fun n ↦
      μ.real {ω | mleMultiparameterDeltaStdErr grad (θ_hat n ω) (S_hat n ω) n ≤ 0})
      atTop (𝓝 0) := by
    let v : ℝ := grad θ₀ ⬝ᵥ (S *ᵥ grad θ₀)
    let η : ℝ := v / 2
    let q_hat : ℕ → Ω → ℝ := fun n ω ↦ grad (θ_hat n ω) ⬝ᵥ (S_hat n ω *ᵥ grad (θ_hat n ω))
    let q_fn : (Fin p → ℝ) × (Fin p → Fin p → ℝ) → ℝ :=
      fun pA ↦ pA.1 ⬝ᵥ (Matrix.of pA.2 *ᵥ pA.1)
    have hq_cont : ContinuousAt q_fn (grad θ₀, fun i j ↦ S i j) := by
      refine Continuous.continuousAt ?_
      simp only [q_fn, dotProduct, mulVec, Matrix.of_apply]
      exact continuous_finsetSum Finset.univ fun i _ ↦
        ((continuous_apply i).comp continuous_fst).mul
          (continuous_finsetSum Finset.univ fun j _ ↦
            ((continuous_apply j).comp ((continuous_apply i).comp continuous_snd)).mul
              ((continuous_apply j).comp continuous_fst))
    have hS_mat_prob : TendstoInMeasure μ (fun n ω i j ↦ S_hat n ω i j) atTop
        (fun _ i j ↦ S i j) := by
      rw [tendstoInMeasure_iff_dist]
      intro ε hε
      have hsum : Tendsto (fun (n : ℕ) ↦ ∑ i : Fin p, ∑ j : Fin p,
          μ {ω | ε ≤ dist (S_hat n ω i j) (S i j)}) atTop (𝓝 0) := by
        have h0 : (∑ _i : Fin p, ∑ _j : Fin p, (0 : ENNReal)) = 0 := by simp
        rw [← h0]
        exact tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_finsetSum Finset.univ fun j _ ↦
          (tendstoInMeasure_iff_dist.mp (hS_prob i j)) ε hε
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
        (fun _ ↦ bot_le) fun n ↦ ?_
      have hsub : {ω | ε ≤ dist (fun i j ↦ S_hat n ω i j) (fun i j ↦ S i j)} ⊆
          ⋃ i : Fin p, ⋃ j : Fin p, {ω | ε ≤ dist (S_hat n ω i j) (S i j)} := by
        intro ω hω
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at hω ⊢
        by_contra! hlt
        exact hω.not_gt ((dist_pi_lt_iff hε).mpr fun i ↦ (dist_pi_lt_iff hε).mpr fun j ↦ hlt i j)
      exact (measure_mono hsub).trans (le_trans (measure_iUnion_fintype_le μ _)
        (Finset.sum_le_sum fun i _ ↦ measure_iUnion_fintype_le μ _))
    have hpair_prob := Ch05.tendstoInMeasure_prodMk hgrad_prob hS_mat_prob
    have hq_prob := tendstoInMeasure_comp_continuousAt hpair_prob hq_cont
    rw [tendstoInMeasure_iff_measureReal_dist] at hq_prob
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hq_prob η (half_pos hv_pos)) (fun _ ↦ measureReal_nonneg) fun n ↦
      measureReal_mono fun ω hω ↦ ?_
    simp only [Set.mem_ofPred_eq, Real.dist_eq] at hω ⊢
    by_contra! hlt
    have hq_eq : q_fn (grad (θ_hat n ω), fun i j ↦ S_hat n ω i j) = q_hat n ω := rfl
    have hv_eq : q_fn (grad θ₀, fun i j ↦ S i j) = v := rfl
    rw [hq_eq, hv_eq] at hlt
    have hv : 0 < v := hv_pos
    have hq_pos : 0 < q_hat n ω := by
      have h1 := (abs_lt.mp hlt).1
      dsimp only [η] at h1
      linarith
    have hmax : (0 : ℝ) < max (n : ℝ) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    exact hω.not_gt (Real.sqrt_pos.mpr (div_pos hq_pos hmax))
  exact normalConfidenceInterval_asymptotic_coverage_of_eventually_pos_indexed hα hstud hse_nonpos

/-- **Plug-In Multiparameter Delta-Method MLE Confidence Interval Coverage**
(Wasserman, Theorem 9.28): specializes `mle_multiparameter_delta_method_ci_coverage` to
`S = I(θ₀)⁻¹` and plug-in `S_hat n = I(θ_hat n)⁻¹` when `I` is continuous at `θ₀` and
`I(θ₀)` is positive definite. -/
theorem mle_multiparameter_delta_method_fisherInfo_ci_coverage {Ω Ω' α_sp : Type*} {p : ℕ}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace α_sp]
    {μ : Measure Ω} {μ' : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    {P : EuclideanSpace ℝ (Fin p) → Measure α_sp}
    {f : EuclideanSpace ℝ (Fin p) → α_sp → ℝ} {θ₀ : EuclideanSpace ℝ (Fin p)}
    (hI₀ : (fisherInfoMatrix P f θ₀).PosDef)
    (hI_cont : ContinuousAt (fun θ (k j : Fin p) ↦ fisherInfoMatrix P f θ k j) θ₀)
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    {W : Ω' → EuclideanSpace ℝ (Fin p)}
    (hW : HasLaw W (multivariateGaussian 0 (fisherInfoMatrix P f θ₀)⁻¹) μ')
    (hnorm : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (θ_hat n ω - θ₀)) atTop W
      (fun _ ↦ μ) μ')
    (hθ_meas : ∀ n, AEMeasurable (θ_hat n) μ)
    (hS_meas : ∀ k j n, AEMeasurable (fun ω ↦ (fisherInfoMatrix P f (θ_hat n ω))⁻¹ k j) μ)
    {g : EuclideanSpace ℝ (Fin p) → ℝ} {L : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ}
    (hg : HasFDerivAt g L θ₀) (hgθ : ∀ n, AEMeasurable (fun ω ↦ g (θ_hat n ω)) μ)
    {grad : EuclideanSpace ℝ (Fin p) → Fin p → ℝ}
    (hgrad0 : grad θ₀ = fun j : Fin p ↦ L (EuclideanSpace.single j 1))
    (hgrad_cont : ContinuousAt grad θ₀)
    (hgrad_meas : ∀ j n, AEMeasurable (fun ω ↦ grad (θ_hat n ω) j) μ)
    (hv_pos : 0 < grad θ₀ ⬝ᵥ ((fisherInfoMatrix P f θ₀)⁻¹ *ᵥ grad θ₀))
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n ↦ μ.real {ω | g θ₀ ∈ Ch06.normalConfidenceInterval (g (θ_hat n ω))
      (mleMultiparameterDeltaStdErr grad (θ_hat n ω) (fisherInfoMatrix P f (θ_hat n ω))⁻¹ n) α})
      atTop (𝓝 (1 - α)) := by
  have hcons := tendstoInMeasure_of_sqrt_smul_tendstoInDistribution hnorm
  have hI_prob := tendstoInMeasure_comp_continuousAt hcons hI_cont
  have hinv_cont : ∀ k j : Fin p,
      ContinuousAt (fun A : Fin p → Fin p → ℝ ↦ (Matrix.of A)⁻¹ k j)
        (fun a b ↦ fisherInfoMatrix P f θ₀ a b) := by
    intro k j
    let A₀ : Fin p → Fin p → ℝ := fun a b ↦ fisherInfoMatrix P f θ₀ a b
    have hdet0 : (Matrix.of A₀).det ≠ 0 := hI₀.det_pos.ne'
    have hdet_cont : ContinuousAt (fun A : Fin p → Fin p → ℝ ↦ (Matrix.of A).det) A₀ :=
      (Continuous.matrix_det continuous_id).continuousAt
    have hadj_cont : ContinuousAt (fun A : Fin p → Fin p → ℝ ↦ (Matrix.of A).adjugate k j) A₀ :=
      ((continuous_apply j).comp ((continuous_apply k).comp
        (Continuous.matrix_adjugate continuous_id))).continuousAt
    have hform_cont : ContinuousAt (fun A : Fin p → Fin p → ℝ ↦
        ((Matrix.of A).det)⁻¹ * (Matrix.of A).adjugate k j) A₀ :=
      (hdet_cont.inv₀ hdet0).mul hadj_cont
    have hnhds : ∀ᶠ A in 𝓝 A₀, (Matrix.of A).det ≠ 0 :=
      hdet_cont.eventually_ne hdet0
    refine hform_cont.congr ?_
    filter_upwards [hnhds] with A hA
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
    rfl
  have hS_prob : ∀ k j, TendstoInMeasure μ
      (fun n ω ↦ (fisherInfoMatrix P f (θ_hat n ω))⁻¹ k j) atTop
      (fun _ ↦ (fisherInfoMatrix P f θ₀)⁻¹ k j) := fun k j ↦
    tendstoInMeasure_comp_continuousAt hI_prob (hinv_cont k j)
  exact mle_multiparameter_delta_method_ci_coverage hI₀.inv.posSemidef hW hnorm hθ_meas hS_meas
    hS_prob hg hgθ hgrad0 hgrad_cont hgrad_meas hv_pos hα

end MultiparameterMLEExtensions

section SufficiencyPartitionAndGeneralRaoBlackwell

open Set

universe u v w r

/-- **Sufficient Statistic (`AllOfStatistics.Ch09` alias)** (Wasserman, Definition 9.32). -/
abbrev IsSufficientStatistic := @TauCeti.IsSufficientStatistic

/-- **Minimal Sufficient Statistic (`AllOfStatistics.Ch09` alias)** (Wasserman, Definition 9.35). -/
abbrev IsMinimalSufficientStatistic {Θ : Type u} {X : Type v} {S : Type w}
    [MeasurableSpace X] [MeasurableSpace S] (P : Θ → Measure X) (T : X → S) : Prop :=
  @TauCeti.IsMinimalSufficientStatistic.{u, v, w, r} Θ X S _ _ P T

/-- **Likelihood Equivalence Relation** `x ↔ y` (Wasserman, §9.11 / Definition 9.32):
`f(x; θ)` and `f(y; θ)` are proportional as functions of `θ` (`∃ c > 0, ∀ θ, f θ x = c * f θ y`). -/
def LikelihoodEquiv {Θ X : Type*} (f : Θ → X → ℝ) (x y : X) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ θ, f θ x = c * f θ y

theorem likelihoodEquiv_equivalence {Θ X : Type*} (f : Θ → X → ℝ) :
    Equivalence (LikelihoodEquiv f) := by
  refine ⟨fun x ↦ ⟨1, zero_lt_one, fun θ ↦ (one_mul _).symm⟩, ?_, ?_⟩
  · rintro x y ⟨c, hc, hxy⟩
    refine ⟨c⁻¹, inv_pos.mpr hc, fun θ ↦ ?_⟩
    rw [hxy θ, inv_mul_cancel_left₀ hc.ne']
  · rintro x y z ⟨c₁, hc₁, hxy⟩ ⟨c₂, hc₂, hyz⟩
    refine ⟨c₁ * c₂, mul_pos hc₁ hc₂, fun θ ↦ ?_⟩
    rw [hxy θ, hyz θ, mul_assoc]

/-- **`T` Refines the Likelihood Equivalence Partition** (Wasserman, Definition 9.32):
if `T x = T y`, then `x ↔ y` (`LikelihoodEquiv f x y`). -/
def RefinesLikelihoodPartition {Θ X S : Type*} (f : Θ → X → ℝ) (T : X → S) : Prop :=
  ∀ x y, T x = T y → LikelihoodEquiv f x y

/-- **`T` Generates the Likelihood Equivalence Partition** (Wasserman, Theorem 9.36):
`T x = T y ↔ LikelihoodEquiv f x y`. -/
def IsLikelihoodPartition {Θ X S : Type*} (f : Θ → X → ℝ) (T : X → S) : Prop :=
  ∀ x y, T x = T y ↔ LikelihoodEquiv f x y

theorem refinesLikelihoodPartition_of_factorization {Θ X S : Type*} {f : Θ → X → ℝ}
    {T : X → S} {g : Θ → S → ℝ} {h : X → ℝ}
    (hpos : ∀ x, 0 < h x) (hfac : ∀ θ x, f θ x = g θ (T x) * h x) :
    RefinesLikelihoodPartition f T := by
  intro x y hTxy
  refine ⟨h x / h y, div_pos (hpos x) (hpos y), fun θ ↦ ?_⟩
  rw [hfac θ x, hfac θ y, hTxy]
  have hy_ne : h y ≠ 0 := (hpos y).ne'
  field_simp [hy_ne]

/-- Almost-everywhere likelihood partition refinement for general dominated models
(Wasserman, Definition 9.32): if `[Countable Θ]` and `T` is sufficient, then outside a `μ`-null
set `N`, `T x = T y → LikelihoodEquiv f x y`. -/
theorem ae_refinesLikelihoodPartition_of_isSufficientStatistic {Θ X S : Type*}
    [Countable Θ] [Nonempty Θ] [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace S]
    {P : Θ → Measure X} {μ : Measure X} [SigmaFinite μ] [∀ θ, IsProbabilityMeasure (P θ)]
    {f : Θ → X → ℝ} (hf : ∀ θ, TauCeti.HasDensity (P θ) μ (f θ))
    (hpos : ∀ θ, ∀ᵐ x ∂μ, 0 < f θ x) {T : X → S} (hT : Measurable T)
    (hS : IsSufficientStatistic P T) :
    ∃ N : Set X, μ N = 0 ∧ ∀ x ∉ N, ∀ y ∉ N, T x = T y → LikelihoodEquiv f x y := by
  obtain ⟨g, h, hg, hh_meas, hh_nn, hfac⟩ :=
    exists_factorization_of_isSufficientStatistic hf hT hS
  let θ₀ : Θ := Classical.arbitrary Θ
  have hall : ∀ᵐ x ∂μ, ∀ θ, f θ x = g θ (T x) * h x := ae_all_iff.mpr hfac
  have hpos_h : ∀ᵐ x ∂μ, 0 < h x := by
    filter_upwards [hpos θ₀, hall, (hf θ₀).ae_nonneg] with x hx0 hxf _
    rw [hxf θ₀] at hx0
    exact lt_of_le_of_ne (hh_nn x) (right_ne_zero_of_mul hx0.ne').symm
  have hgood := hall.and hpos_h
  let N : Set X := {x | ¬ ((∀ θ, f θ x = g θ (T x) * h x) ∧ 0 < h x)}
  refine ⟨N, ?_, fun x hxN y hyN hTxy ↦ ?_⟩
  · simpa only [N, ae_iff] using hgood
  · dsimp only [N] at hxN hyN
    rw [Set.mem_ofPred_eq, not_not] at hxN hyN
    rcases hxN with ⟨hx_all, hx_pos⟩
    rcases hyN with ⟨hy_all, hy_pos⟩
    refine ⟨h x / h y, div_pos hx_pos hy_pos, fun θ ↦ ?_⟩
    rw [hx_all θ, hy_all θ, hTxy]
    field_simp [hy_pos.ne']

private lemma ae_forall_of_countable_ne_zero {X : Type*} [Countable X] [MeasurableSpace X]
    {μ : Measure X} (hμx : ∀ x : X, μ {x} ≠ 0) {Q : X → Prop} (hQ : ∀ᵐ x ∂μ, Q x) :
    ∀ x : X, Q x := by
  intro x
  by_contra hnx
  have hsub : ({x} : Set X) ⊆ {y | ¬ Q y} := fun y hy ↦ by
    rw [Set.mem_singleton_iff.mp hy]
    exact hnx
  exact hμx x (measure_mono_null hsub hQ)

/-- **Partition Characterization of Sufficiency on Countable Sample Spaces**
(Wasserman, Definition 9.32): for arbitrary (possibly uncountable) `Θ` on a discrete countable
sample space where every sample point has non-null reference mass and at least one positive
density, `IsSufficientStatistic P T ↔ RefinesLikelihoodPartition f T`. -/
theorem isSufficientStatistic_iff_refinesLikelihoodPartition_of_countable {Θ X S : Type*}
    [Nonempty Θ] [Countable X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [StandardBorelSpace X] [MeasurableSpace S] [MeasurableSingletonClass S]
    {P : Θ → Measure X} [∀ θ, IsProbabilityMeasure (P θ)]
    {μ : Measure X} [SigmaFinite μ] {f : Θ → X → ℝ}
    (hf : ∀ θ, TauCeti.HasDensity (P θ) μ (f θ)) (hμx : ∀ x : X, μ {x} ≠ 0)
    (hpos_ex : ∀ x : X, ∃ θ : Θ, 0 < f θ x) {T : X → S} (hT : Measurable T) :
    IsSufficientStatistic P T ↔ RefinesLikelihoodPartition f T := by
  classical
  constructor
  · intro hS x y hTxy
    obtain ⟨g, h, _, _, hh_nn, hfac⟩ :=
      exists_factorization_of_isSufficientStatistic hf hT hS
    have hx_all : ∀ θ, f θ x = g θ (T x) * h x := fun θ ↦
      ae_forall_of_countable_ne_zero hμx (hfac θ) x
    have hy_all : ∀ θ, f θ y = g θ (T y) * h y := fun θ ↦
      ae_forall_of_countable_ne_zero hμx (hfac θ) y
    obtain ⟨θx, hθx⟩ := hpos_ex x
    obtain ⟨θy, hθy⟩ := hpos_ex y
    have hx_pos : 0 < h x := by
      rw [hx_all θx] at hθx
      exact lt_of_le_of_ne (hh_nn x) (right_ne_zero_of_mul hθx.ne').symm
    have hy_pos : 0 < h y := by
      rw [hy_all θy] at hθy
      exact lt_of_le_of_ne (hh_nn y) (right_ne_zero_of_mul hθy.ne').symm
    refine ⟨h x / h y, div_pos hx_pos hy_pos, fun θ ↦ ?_⟩
    rw [hx_all θ, hy_all θ, hTxy]
    field_simp [hy_pos.ne']
  · intro hRef
    have hf_nn : ∀ θ x, 0 ≤ f θ x := fun θ x ↦
      ae_forall_of_countable_ne_zero hμx (hf θ).ae_nonneg x
    let rep : ∀ s : S, s ∈ Set.range T → X := fun _ hs ↦ Classical.choose hs
    have hrep_eq : ∀ s (hs : s ∈ Set.range T), T (rep s hs) = s := fun s hs ↦
      Classical.choose_spec hs
    have hcoeff : ∀ x : X, ∃ c : ℝ, 0 < c ∧
        ∀ θ, f θ x = c * f θ (rep (T x) (Set.mem_range_self x)) := fun x ↦
      hRef x (rep (T x) (Set.mem_range_self x))
        (hrep_eq (T x) (Set.mem_range_self x)).symm
    let h : X → ℝ := fun x ↦ Classical.choose (hcoeff x)
    let g : Θ → S → ℝ := fun θ s ↦ if hs : s ∈ Set.range T then f θ (rep s hs) else 0
    have hh_pos : ∀ x, 0 < h x := fun x ↦ (Classical.choose_spec (hcoeff x)).1
    have hfac_all : ∀ θ x, f θ x = g θ (T x) * h x := fun θ x ↦ by
      have hspec := (Classical.choose_spec (hcoeff x)).2 θ
      have hx_mem : T x ∈ Set.range T := Set.mem_range_self x
      have hg_eq : g θ (T x) = f θ (rep (T x) hx_mem) := by
        dsimp only [g]
        split_ifs
        rfl
      rw [hg_eq, mul_comm]
      exact hspec
    have hg_meas : ∀ θ, Measurable (g θ) := fun θ ↦ by
      intro B hB
      have h_range_count : (Set.range T).Countable := Set.countable_range T
      have hsub_count : (Set.range T ∩ (g θ) ⁻¹' B).Countable :=
        h_range_count.mono Set.inter_subset_left
      have h_pre : (g θ) ⁻¹' B =
          (Set.range T ∩ (g θ) ⁻¹' B) ∪ (if (0 : ℝ) ∈ B then (Set.range T)ᶜ else ∅) := by
        ext s
        by_cases hs : s ∈ Set.range T <;> by_cases h0 : (0 : ℝ) ∈ B
        · simp [hs, h0]
        · simp [hs, h0]
        · have hg0 : g θ s = 0 := by
            dsimp only [g]
            split_ifs
            rfl
          simp [hs, h0, hg0]
        · have hg0 : g θ s = 0 := by
            dsimp only [g]
            split_ifs
            rfl
          simp [hs, h0, hg0]
      rw [h_pre]
      have hrest : MeasurableSet (if (0 : ℝ) ∈ B then (Set.range T)ᶜ else ∅) := by
        split_ifs
        · exact h_range_count.measurableSet.compl
        · exact MeasurableSet.empty
      exact hsub_count.measurableSet.union hrest
    have hg_nn : ∀ θ s, 0 ≤ g θ s := fun θ s ↦ by
      dsimp only [g]
      split_ifs with hs
      · exact hf_nn θ _
      · exact le_rfl
    exact (neyman_fisher_factorization hf hT).mpr
      ⟨g, h, fun θ ↦ ⟨hg_meas θ, hg_nn θ⟩, measurable_of_countable h, fun x ↦ (hh_pos x).le,
        fun θ ↦ ae_of_all _ (hfac_all θ)⟩

/-- **Minimal Sufficiency via Likelihood-Equivalence Partition on Countable Sample Spaces**
(Wasserman, Theorems 9.35–9.36): works for arbitrary (possibly uncountable) parameter spaces `Θ`
and quantifies over sufficient statistics in ANY universe `r`. -/
theorem isMinimalSufficientStatistic_of_likelihoodEquiv_of_countable
    {Θ : Type u} {X : Type v} {S : Type w}
    [Nonempty Θ] [Countable X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [StandardBorelSpace X] [MeasurableSpace S] [MeasurableSingletonClass S]
    {P : Θ → Measure X} [∀ θ, IsProbabilityMeasure (P θ)]
    {μ : Measure X} [SigmaFinite μ] {f : Θ → X → ℝ}
    (hf : ∀ θ, TauCeti.HasDensity (P θ) μ (f θ)) (hμx : ∀ x : X, μ {x} ≠ 0)
    (hpos_ex : ∀ x : X, ∃ θ : Θ, 0 < f θ x) {T : X → S} (hT : Measurable T)
    (hPart : IsLikelihoodPartition f T) :
    IsMinimalSufficientStatistic.{u, v, w, r} P T := by
  classical
  have hTsuff : IsSufficientStatistic P T :=
    (isSufficientStatistic_iff_refinesLikelihoodPartition_of_countable hf hμx hpos_ex hT).mpr
      fun x y hxy ↦ (hPart x y).mp hxy
  dsimp only [IsMinimalSufficientStatistic]
  rw [TauCeti.isMinimalSufficientStatistic_def]
  refine ⟨hTsuff, fun S' _ U hU ↦ ?_⟩
  obtain ⟨g, h, hg, _, hh_nn, hfac⟩ :=
    exists_factorization_of_isSufficientStatistic hf hU.measurable hU
  have hf_all : ∀ θ x, f θ x = g θ (U x) * h x := fun θ x ↦
    ae_forall_of_countable_ne_zero hμx (hfac θ) x
  have hh_pos : ∀ x : X, 0 < h x := fun x ↦ by
    obtain ⟨θx, hθx⟩ := hpos_ex x
    rw [hf_all θx x] at hθx
    exact lt_of_le_of_ne (hh_nn x) (right_ne_zero_of_mul hθx.ne').symm
  have hwitness : ∀ x y : X, ¬ LikelihoodEquiv f x y →
      ∃ θ₁ θ₂ : Θ, f θ₁ x * f θ₂ y ≠ f θ₂ x * f θ₁ y := by
    intro x y hnot
    by_contra! hall
    obtain ⟨θa, hθa⟩ := hpos_ex x
    obtain ⟨θb, hθb⟩ := hpos_ex y
    have hmul_pos : 0 < f θb x * f θa y := by
      rw [← hall θa θb]
      exact mul_pos hθa hθb
    have hf_bx : f θb x ≠ 0 := left_ne_zero_of_mul hmul_pos.ne'
    have hf_by_pos : 0 < f θb y := hθb
    have hf_bx_pos : 0 < f θb x := by
      have hf_nn : ∀ θ z, 0 ≤ f θ z := fun θ z ↦
        ae_forall_of_countable_ne_zero hμx (hf θ).ae_nonneg z
      exact lt_of_le_of_ne (hf_nn θb x) hf_bx.symm
    refine hnot ⟨f θb x / f θb y, div_pos hf_bx_pos hf_by_pos, fun θ ↦ ?_⟩
    have heq := hall θ θb
    field_simp [hf_by_pos.ne']
    linarith [heq]
  let P_bad : Set (X × X) := {p | ¬ LikelihoodEquiv f p.fst p.snd}
  have hP_count : P_bad.Countable := Set.to_countable P_bad
  let w₁ : P_bad → Θ := fun p ↦ Classical.choose (hwitness p.val.fst p.val.snd p.property)
  let w₂ : P_bad → Θ := fun p ↦
    Classical.choose (Classical.choose_spec (hwitness p.val.fst p.val.snd p.property))
  have hw_spec : ∀ p : P_bad,
      f (w₁ p) p.val.fst * f (w₂ p) p.val.snd ≠ f (w₂ p) p.val.fst * f (w₁ p) p.val.snd :=
    fun p ↦ Classical.choose_spec (Classical.choose_spec
      (hwitness p.val.fst p.val.snd p.property))
  let Θ₀ : Set Θ := (Set.range w₁) ∪ (Set.range w₂)
  have hΘ₀_count : Θ₀.Countable := (Set.countable_range w₁).union (Set.countable_range w₂)
  let A : X → Set S' := fun x ↦ ⋂ θ₁ ∈ Θ₀, ⋂ θ₂ ∈ Θ₀,
    {s' : S' | g θ₁ s' * f θ₂ x = g θ₂ s' * f θ₁ x}
  have hA_meas : ∀ x : X, MeasurableSet (A x) := fun x ↦ by
    refine MeasurableSet.biInter hΘ₀_count fun θ₁ _ ↦ MeasurableSet.biInter hΘ₀_count fun θ₂ _ ↦ ?_
    exact measurableSet_eq_fun ((hg θ₁).1.mul measurable_const) ((hg θ₂).1.mul measurable_const)
  have hUx_mem_A : ∀ x : X, U x ∈ A x := fun x ↦ by
    simp only [A, Set.mem_iInter, Set.mem_ofPred_eq]
    intro θ₁ _ θ₂ _
    have h1 : f θ₁ x = g θ₁ (U x) * h x := hf_all θ₁ x
    have h2 : f θ₂ x = g θ₂ (U x) * h x := hf_all θ₂ x
    rw [h1, h2]
    ring
  have hUy_mem_imp : ∀ x y : X, U y ∈ A x → T y = T x := fun x y hyA ↦ by
    refine (hPart y x).mpr ?_
    by_contra hnot
    let p_mem : P_bad := ⟨(y, x), hnot⟩
    have hw1_mem : w₁ p_mem ∈ Θ₀ := Or.inl ⟨p_mem, rfl⟩
    have hw2_mem : w₂ p_mem ∈ Θ₀ := Or.inr ⟨p_mem, rfl⟩
    simp only [A, Set.mem_iInter, Set.mem_ofPred_eq] at hyA
    have heq := hyA (w₁ p_mem) hw1_mem (w₂ p_mem) hw2_mem
    have hprod_eq : f (w₁ p_mem) y * f (w₂ p_mem) x = f (w₂ p_mem) y * f (w₁ p_mem) x := by
      calc f (w₁ p_mem) y * f (w₂ p_mem) x
          = (g (w₁ p_mem) (U y) * h y) * f (w₂ p_mem) x := by rw [hf_all (w₁ p_mem) y]
        _ = (g (w₁ p_mem) (U y) * f (w₂ p_mem) x) * h y := by ring
        _ = (g (w₂ p_mem) (U y) * f (w₁ p_mem) x) * h y := by rw [heq]
        _ = (g (w₂ p_mem) (U y) * h y) * f (w₁ p_mem) x := by ring
        _ = f (w₂ p_mem) y * f (w₁ p_mem) x := by rw [hf_all (w₂ p_mem) y]
    exact hw_spec p_mem hprod_eq
  have h_ne : Nonempty X := nonempty_of_isProbabilityMeasure (P (Classical.arbitrary Θ))
  obtain ⟨e, he_eq⟩ := (Set.countable_univ : (Set.univ : Set X).Countable).exists_eq_range
    ⟨Classical.choice h_ne, Set.mem_univ _⟩
  have he_surj : Function.Surjective e := fun x ↦ by
    have hx : x ∈ Set.range e := he_eq ▸ Set.mem_univ x
    exact hx
  let B : ℕ → Set S' := fun n ↦ A (e n) \ ⋃ k < n, A (e k)
  have hB_meas : ∀ n : ℕ, MeasurableSet (B n) := fun n ↦
    (hA_meas (e n)).diff (MeasurableSet.biUnion (Set.to_countable _) fun k _ ↦ hA_meas (e k))
  let φ : S' → S := fun s' ↦
    if h_ex : ∃ n : ℕ, s' ∈ B n then T (e (Nat.find h_ex)) else T (e 0)
  have hφ_meas : Measurable φ := fun V _ ↦ by
    have hpre : φ ⁻¹' V =
        (⋃ n ∈ {n : ℕ | T (e n) ∈ V}, B n) ∪
          (if T (e 0) ∈ V then (⋃ n : ℕ, B n)ᶜ else ∅) := by
      ext s'
      by_cases h_ex : ∃ n : ℕ, s' ∈ B n
      · let n₀ := Nat.find h_ex
        have hn₀_mem : s' ∈ B n₀ := Nat.find_spec h_ex
        have h_eq : φ s' = T (e n₀) := by
          dsimp only [φ]
          split_ifs
          rfl
        have h_mem_uni : s' ∈ ⋃ n : ℕ, B n := Set.mem_iUnion.mpr ⟨n₀, hn₀_mem⟩
        have h_only : ∀ n : ℕ, s' ∈ B n → n = n₀ := fun n hn ↦ by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact (Nat.find_min h_ex hlt) hn
          · have hsub : s' ∈ ⋃ k < n, A (e k) :=
              Set.mem_iUnion₂.mpr ⟨n₀, hgt, hn₀_mem.1⟩
            exact hn.2 hsub
        simp only [Set.mem_preimage, h_eq, Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq]
        constructor
        · intro hV
          exact Or.inl ⟨n₀, hV, hn₀_mem⟩
        · rintro (⟨n, hVn, hn⟩ | h_bad)
          · rwa [h_only n hn] at hVn
          · split_ifs at h_bad
            · exact absurd h_mem_uni h_bad
            · exact False.elim h_bad
      · have h_eq : φ s' = T (e 0) := by
          dsimp only [φ]
          split_ifs
          rfl
        have h_not_uni : s' ∉ ⋃ n : ℕ, B n := by
          intro hmem
          exact h_ex (Set.mem_iUnion.mp hmem)
        simp only [Set.mem_preimage, h_eq, Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq]
        constructor
        · intro hV
          refine Or.inr ?_
          split_ifs
          exact h_not_uni
        · rintro (⟨n, _, hn⟩ | h_mem)
          · exact absurd ⟨n, hn⟩ h_ex
          · by_contra h0
            simp [h0] at h_mem
    rw [hpre]
    have h1 : MeasurableSet (⋃ n ∈ {n : ℕ | T (e n) ∈ V}, B n) :=
      MeasurableSet.biUnion (Set.to_countable _) fun n _ ↦ hB_meas n
    have h2 : MeasurableSet (if T (e 0) ∈ V then (⋃ n : ℕ, B n)ᶜ else ∅) := by
      split_ifs
      · exact (MeasurableSet.iUnion hB_meas).compl
      · exact MeasurableSet.empty
    exact h1.union h2
  refine ⟨φ, hφ_meas, fun θ ↦ ae_of_all _ fun x ↦ ?_⟩
  obtain ⟨m, hm⟩ := he_surj x
  have h_ex : ∃ n : ℕ, U x ∈ B n := by
    let Pnat : ℕ → Prop := fun k ↦ U x ∈ A (e k)
    have h_exA : ∃ k : ℕ, Pnat k := ⟨m, by dsimp only [Pnat]; rw [hm]; exact hUx_mem_A x⟩
    refine ⟨Nat.find h_exA, Nat.find_spec h_exA, ?_⟩
    simp only [Set.mem_iUnion, exists_prop, not_exists, not_and]
    intro k hk hmemk
    exact Nat.find_min h_exA hk hmemk
  let n₀ := Nat.find h_ex
  have hn₀_mem : U x ∈ B n₀ := Nat.find_spec h_ex
  have hφ_eq : φ (U x) = T (e n₀) := by
    dsimp only [φ]
    split_ifs
    rfl
  change T x = φ (U x)
  rw [hφ_eq]
  exact hUy_mem_imp (e n₀) x hn₀_mem.1

private def likelihoodSetoid {Θ X : Type*} (f : Θ → X → ℝ) : Setoid X where
  r := LikelihoodEquiv f
  iseqv := likelihoodEquiv_equivalence f

private structure LikelihoodQuot {X : Type*} (s : Setoid X) where
  val : Quotient s

private instance {X : Type*} (s : Setoid X) :
    MeasurableSpace (LikelihoodQuot s) := ⊤

private instance {X : Type*} (s : Setoid X) :
    MeasurableSingletonClass (LikelihoodQuot s) := ⟨fun _ ↦ trivial⟩

private instance {X : Type*} [Countable X] (s : Setoid X) :
    Countable (LikelihoodQuot s) := by
  let q : X → LikelihoodQuot s := fun x ↦ ⟨Quotient.mk s x⟩
  have hq : Function.Surjective q := fun ⟨y⟩ ↦ by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep y
    exact ⟨x, rfl⟩
  exact Function.Surjective.countable hq

/-- **Two-Way Likelihood-Equivalence Characterization of Minimal Sufficiency**
(Wasserman, Theorem 9.36): on a countable sample space (with arbitrary uncountable `Θ`),
a measurable statistic `T` is minimal sufficient iff `T x = T y ↔ LikelihoodEquiv f x y`. -/
theorem isMinimalSufficientStatistic_iff_likelihoodEquiv_of_countable
    {Θ : Type u} {X : Type v} {S : Type w}
    [Nonempty Θ] [Countable X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [StandardBorelSpace X] [MeasurableSpace S] [MeasurableSingletonClass S]
    {P : Θ → Measure X} [∀ θ, IsProbabilityMeasure (P θ)]
    {μ : Measure X} [SigmaFinite μ] {f : Θ → X → ℝ}
    (hf : ∀ θ, TauCeti.HasDensity (P θ) μ (f θ)) (hμx : ∀ x : X, μ {x} ≠ 0)
    (hpos_ex : ∀ x : X, ∃ θ : Θ, 0 < f θ x) {T : X → S} (hT : Measurable T) :
    IsMinimalSufficientStatistic.{u, v, w, v} P T ↔ IsLikelihoodPartition f T := by
  constructor
  · intro hT_min x y
    obtain ⟨hTsuff, hTmin⟩ :=
      (TauCeti.isMinimalSufficientStatistic_def (P := P) (T := T)).mp hT_min
    constructor
    · intro hTxy
      exact (isSufficientStatistic_iff_refinesLikelihoodPartition_of_countable hf hμx hpos_ex hT).mp
        hTsuff x y hTxy
    · intro hxy
      let q : X → LikelihoodQuot (likelihoodSetoid f) :=
        fun z ↦ ⟨Quotient.mk (likelihoodSetoid f) z⟩
      have hq_meas : Measurable q := measurable_of_countable q
      have hq_part : IsLikelihoodPartition f q := fun a b ↦
        ⟨fun h ↦ Quotient.exact (congrArg LikelihoodQuot.val h),
          fun h ↦ congrArg LikelihoodQuot.mk (Quotient.sound h)⟩
      have hq_suff : IsSufficientStatistic P q :=
        (isSufficientStatistic_iff_refinesLikelihoodPartition_of_countable hf hμx hpos_ex
          hq_meas).mpr fun a b hab ↦ (hq_part a b).mp hab
      obtain ⟨φ, _, hfac⟩ := hTmin (LikelihoodQuot (likelihoodSetoid f)) q hq_suff
      have hpt : ∀ z : X, T z = φ (q z) := fun z ↦ by
        obtain ⟨θz, hfz⟩ := hpos_ex z
        have hPz : P θz {z} ≠ 0 := by
          rw [(hf θz).eq_withDensity, withDensity_apply _ (measurableSet_singleton z),
            lintegral_singleton]
          exact mul_ne_zero (ENNReal.ofReal_pos.mpr hfz).ne' (hμx z)
        by_contra hne
        exact hPz (measure_mono_null (fun w hw ↦ by rw [Set.mem_singleton_iff.mp hw]; exact hne)
          (ae_iff.mp (hfac θz)))
      have hx := hpt x
      have hy := hpt y
      have hqxy : q x = q y := (hq_part x y).mpr hxy
      rw [hx, hy, hqxy]
  · exact isMinimalSufficientStatistic_of_likelihoodEquiv_of_countable hf hμx hpos_ex hT

/-- **Two-Way Likelihood-Ratio Equivalence Characterization on General Standard Borel Spaces**
(Wasserman, Theorem 9.36): for `[Countable Θ]` and `f θ₀ > 0` `μ`-a.e., a measurable statistic `T`
is minimal sufficient if and only if `T` and the likelihood ratio map `L` recover each other a.e. -/
theorem minimalSufficient_iff_likelihoodRatio_factorization
    {Θ : Type u} {X : Type v} {S : Type w} [Countable Θ] [MeasurableSpace X]
    [StandardBorelSpace X] [MeasurableSpace S] {P : Θ → Measure X}
    [∀ θ, IsProbabilityMeasure (P θ)] {μ : Measure X} [SigmaFinite μ]
    {f : Θ → X → ℝ} (hf : ∀ θ, TauCeti.HasDensity (P θ) μ (f θ))
    (θ₀ : Θ) (hpos₀ : ∀ᵐ x ∂μ, 0 < f θ₀ x) {T : X → S} (hT : Measurable T) :
    IsMinimalSufficientStatistic.{u, v, w, u} P T ↔
      (∃ φ : (Θ → ℝ) → S, Measurable φ ∧
        ∀ θ, T =ᵐ[P θ] fun x ↦ φ (fun θ' ↦ f θ' x / f θ₀ x)) ∧
      (∃ g : S → (Θ → ℝ), Measurable g ∧
        ∀ θ, (fun x θ' ↦ f θ' x / f θ₀ x) =ᵐ[P θ] fun x ↦ g (T x)) := by
  constructor
  · intro hT_min
    obtain ⟨hTsuff, hTmin⟩ :=
      (TauCeti.isMinimalSufficientStatistic_def (P := P) (T := T)).mp hT_min
    have hL_min : IsMinimalSufficientStatistic.{u, v, u, w} P
        (fun x θ ↦ f θ x / f θ₀ x) :=
      likelihoodRatio_isMinimalSufficient hf θ₀ hpos₀
    have h_factor := hTmin (Θ → ℝ) (fun x θ ↦ f θ x / f θ₀ x) hL_min.isSufficientStatistic
    have h_rec := hL_min.exists_ae_eq_comp hTsuff
    exact ⟨h_factor, h_rec⟩
  · rintro ⟨h_factor, h_rec⟩
    exact minimalSufficient_likelihoodRatio hf θ₀ hpos₀ hT h_factor h_rec

/-- **General `L²` Rao–Blackwell Theorem** (Wasserman, Theorem 9.42):
for ANY measurable square-integrable estimator `δ` (without assuming unbiasedness), conditioning
on a sufficient statistic `T` yields `δ_RB = φ ∘ T` with `φ ∘ T =ᵐ[P θ] E_θ[δ | σ(T)]`,
identical expectation, no greater variance, and no greater MSE under every `θ` and `g`. -/
theorem rao_blackwell_general {Θ X S : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace S] {P : Θ → Measure X} [∀ θ, IsProbabilityMeasure (P θ)]
    {T : X → S} (hT : Measurable T) (hS : IsSufficientStatistic P T)
    {δ : X → ℝ} (hδ_meas : Measurable δ) (hδ2 : ∀ θ, MemLp δ 2 (P θ)) :
    ∃ φ : S → ℝ, Measurable φ ∧
      (∀ θ, (fun x ↦ φ (T x)) =ᵐ[P θ]
        (P θ)[δ | MeasurableSpace.comap T ‹MeasurableSpace S›]) ∧
      (∀ θ, MemLp (fun x ↦ φ (T x)) 2 (P θ)) ∧
      (∀ θ, ∫ x, φ (T x) ∂P θ = ∫ x, δ x ∂P θ) ∧
      (∀ θ, Var[fun x ↦ φ (T x); P θ] ≤ Var[δ; P θ]) ∧
      (∀ (g : Θ → ℝ) (θ : Θ),
        Ch06.mse (P θ) (fun x ↦ φ (T x)) (g θ) ≤ Ch06.mse (P θ) δ (g θ)) := by
  obtain ⟨κ, _, hcomp⟩ := hS.exists_kernel
  let φ : S → ℝ := raoBlackwellMap κ δ
  have hφ : Measurable φ :=
    hδ_meas.stronglyMeasurable.integral_kernel.measurable
  have hae : ∀ θ, (fun x ↦ φ (T x)) =ᵐ[P θ]
      (P θ)[δ | MeasurableSpace.comap T ‹MeasurableSpace S›] := fun θ ↦
    (ProbabilityTheory.condExp_ae_eq_integral_of_map_prodMk_eq_compProd
      hT (hcomp θ) ((hδ2 θ).integrable one_le_two)).symm
  obtain ⟨_, hmem_rb, hmean_rb, hvar_rb, hmse_rb⟩ :=
    rao_blackwell_of_condExp hT hδ2 hφ hae
  exact ⟨φ, hφ, hae, hmem_rb, hmean_rb, hvar_rb, hmse_rb⟩

end SufficiencyPartitionAndGeneralRaoBlackwell

section AsymptoticEfficiency

/-- Square root of the raised-cosine prior density on `[a, b]`,
`ψ(t) = √(2 / (b - a)) * cos(π * (t - (a + b) / 2) / (b - a))`. -/
noncomputable def raisedCosineSqrt (a b t : ℝ) : ℝ :=
  Real.sqrt (2 / (b - a)) * Real.cos (Real.pi * (t - (a + b) / 2) / (b - a))

/-- Raised-cosine prior density on `[a, b]`:
`λ(t) = (2 / (b - a)) * cos²(π * (t - (a + b) / 2) / (b - a))` on `[a, b]` and `0` outside. -/
noncomputable def raisedCosinePrior (a b t : ℝ) : ℝ :=
  if t ∈ Set.Icc a b then (raisedCosineSqrt a b t) ^ 2 else 0

lemma raisedCosinePrior_nonneg (a b t : ℝ) : 0 ≤ raisedCosinePrior a b t := by
  unfold raisedCosinePrior
  split_ifs
  · exact sq_nonneg _
  · exact le_rfl

lemma raisedCosineSqrt_left {a b : ℝ} (hab : a < b) : raisedCosineSqrt a b a = 0 := by
  unfold raisedCosineSqrt
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  have harg : Real.pi * (a - (a + b) / 2) / (b - a) = -(Real.pi / 2) := by
    field_simp
    ring
  rw [harg, Real.cos_neg, Real.cos_pi_div_two, mul_zero]

lemma raisedCosineSqrt_right {a b : ℝ} (hab : a < b) : raisedCosineSqrt a b b = 0 := by
  unfold raisedCosineSqrt
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  have harg : Real.pi * (b - (a + b) / 2) / (b - a) = Real.pi / 2 := by
    field_simp
    ring
  rw [harg, Real.cos_pi_div_two, mul_zero]

lemma hasDerivAt_raisedCosineSqrt (a b t : ℝ) :
    HasDerivAt (raisedCosineSqrt a b)
      (-Real.sqrt (2 / (b - a)) * (Real.pi / (b - a)) *
        Real.sin (Real.pi * (t - (a + b) / 2) / (b - a))) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ Real.pi * (s - (a + b) / 2) / (b - a))
      (Real.pi / (b - a)) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ s - (a + b) / 2) 1 t := (hasDerivAt_id t).sub_const _
    simpa using (h1.const_mul Real.pi).div_const (b - a)
  have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (Real.pi * (s - (a + b) / 2) / (b - a)))
      (-Real.sin (Real.pi * (t - (a + b) / 2) / (b - a)) * (Real.pi / (b - a))) t :=
    hlin.cos
  change HasDerivAt (fun s ↦ Real.sqrt (2 / (b - a)) *
    Real.cos (Real.pi * (s - (a + b) / 2) / (b - a))) _ t
  refine (hcos.const_mul (Real.sqrt (2 / (b - a)))).congr_deriv ?_
  ring

lemma deriv_raisedCosineSqrt (a b t : ℝ) :
    deriv (raisedCosineSqrt a b) t =
      -Real.sqrt (2 / (b - a)) * (Real.pi / (b - a)) *
        Real.sin (Real.pi * (t - (a + b) / 2) / (b - a)) :=
  (hasDerivAt_raisedCosineSqrt a b t).deriv

lemma continuous_raisedCosineSqrt (a b : ℝ) : Continuous (raisedCosineSqrt a b) := by
  unfold raisedCosineSqrt
  fun_prop

lemma continuous_deriv_raisedCosineSqrt (a b : ℝ) :
    Continuous (fun t ↦ deriv (raisedCosineSqrt a b) t) := by
  simp_rw [deriv_raisedCosineSqrt]
  fun_prop

lemma integral_raisedCosineSqrt_sq {a b : ℝ} (hab : a < b) :
    ∫ t in a..b, (raisedCosineSqrt a b t) ^ 2 = 1 := by
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  have hpos : 0 ≤ 2 / (b - a) := div_nonneg zero_le_two (sub_pos.mpr hab).le
  let F : ℝ → ℝ := fun t ↦
    (1 / (b - a)) * (t + ((b - a) / (2 * Real.pi)) *
      Real.sin (2 * (Real.pi * (t - (a + b) / 2) / (b - a))))
  have hF : ∀ t ∈ Set.uIcc a b, HasDerivAt F ((raisedCosineSqrt a b t) ^ 2) t := by
    intro t _
    have harg : HasDerivAt (fun s : ℝ ↦ 2 * (Real.pi * (s - (a + b) / 2) / (b - a)))
        (2 * Real.pi / (b - a)) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ s - (a + b) / 2) 1 t := (hasDerivAt_id t).sub_const _
      simpa [mul_div_assoc] using ((h1.const_mul Real.pi).div_const (b - a)).const_mul 2
    have hsin : HasDerivAt
        (fun s : ℝ ↦ Real.sin (2 * (Real.pi * (s - (a + b) / 2) / (b - a))))
        (Real.cos (2 * (Real.pi * (t - (a + b) / 2) / (b - a))) *
          (2 * Real.pi / (b - a))) t :=
      harg.sin
    have hcomb := ((hasDerivAt_id' t).fun_add
      (hsin.const_mul ((b - a) / (2 * Real.pi)))).const_mul (1 / (b - a))
    refine hcomb.congr_deriv ?_
    unfold raisedCosineSqrt
    rw [mul_pow, Real.sq_sqrt hpos, Real.cos_two_mul]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    (((continuous_raisedCosineSqrt a b).pow 2).intervalIntegrable a b)
  rw [hftc]
  dsimp only [F]
  have ha_arg : 2 * (Real.pi * (a - (a + b) / 2) / (b - a)) = -Real.pi := by
    field_simp; ring
  have hb_arg : 2 * (Real.pi * (b - (a + b) / 2) / (b - a)) = Real.pi := by
    field_simp; ring
  rw [ha_arg, hb_arg, Real.sin_neg, Real.sin_pi]
  field_simp
  ring

lemma integral_raisedCosinePrior {a b : ℝ} (hab : a < b) :
    ∫ t in a..b, raisedCosinePrior a b t = 1 := by
  have hcongr :
      ∫ t in a..b, raisedCosinePrior a b t = ∫ t in a..b, (raisedCosineSqrt a b t) ^ 2 := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hab.le] at ht
    simp [raisedCosinePrior, ht]
  rw [hcongr, integral_raisedCosineSqrt_sq hab]

lemma integral_raisedCosineSqrt_deriv_sq {a b : ℝ} (hab : a < b) :
    ∫ t in a..b, 4 * (deriv (raisedCosineSqrt a b) t) ^ 2 = 4 * Real.pi ^ 2 / (b - a) ^ 2 := by
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  have hpos : 0 ≤ 2 / (b - a) := div_nonneg zero_le_two (sub_pos.mpr hab).le
  let G : ℝ → ℝ := fun t ↦
    (4 * Real.pi ^ 2 / (b - a) ^ 3) * (t - ((b - a) / (2 * Real.pi)) *
      Real.sin (2 * (Real.pi * (t - (a + b) / 2) / (b - a))))
  have hG : ∀ t ∈ Set.uIcc a b, HasDerivAt G (4 * (deriv (raisedCosineSqrt a b) t) ^ 2) t := by
    intro t _
    have harg : HasDerivAt (fun s : ℝ ↦ 2 * (Real.pi * (s - (a + b) / 2) / (b - a)))
        (2 * Real.pi / (b - a)) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ s - (a + b) / 2) 1 t := (hasDerivAt_id t).sub_const _
      simpa [mul_div_assoc] using ((h1.const_mul Real.pi).div_const (b - a)).const_mul 2
    have hsin := harg.sin
    have hcomb := ((hasDerivAt_id' t).fun_sub
      (hsin.const_mul ((b - a) / (2 * Real.pi)))).const_mul (4 * Real.pi ^ 2 / (b - a) ^ 3)
    refine hcomb.congr_deriv ?_
    rw [deriv_raisedCosineSqrt]
    have hsc : Real.sin (Real.pi * (t - (a + b) / 2) / (b - a)) ^ 2 =
        (1 - Real.cos (2 * (Real.pi * (t - (a + b) / 2) / (b - a)))) / 2 := by
      have hc := Real.cos_two_mul (Real.pi * (t - (a + b) / 2) / (b - a))
      have h1 := Real.sin_sq_add_cos_sq (Real.pi * (t - (a + b) / 2) / (b - a))
      linarith
    have hsq : (-Real.sqrt (2 / (b - a)) * (Real.pi / (b - a)) *
          Real.sin (Real.pi * (t - (a + b) / 2) / (b - a))) ^ 2 =
        (2 / (b - a)) * (Real.pi / (b - a)) ^ 2 *
          Real.sin (Real.pi * (t - (a + b) / 2) / (b - a)) ^ 2 := by
      calc (-Real.sqrt (2 / (b - a)) * (Real.pi / (b - a)) *
            Real.sin (Real.pi * (t - (a + b) / 2) / (b - a))) ^ 2
          = (Real.sqrt (2 / (b - a))) ^ 2 * (Real.pi / (b - a)) ^ 2 *
              Real.sin (Real.pi * (t - (a + b) / 2) / (b - a)) ^ 2 := by ring
        _ = (2 / (b - a)) * (Real.pi / (b - a)) ^ 2 *
              Real.sin (Real.pi * (t - (a + b) / 2) / (b - a)) ^ 2 := by
            rw [Real.sq_sqrt hpos]
    rw [hsq, hsc]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG
    ((continuous_const.mul ((continuous_deriv_raisedCosineSqrt a b).pow 2)).intervalIntegrable
      a b)
  rw [hftc]
  dsimp only [G]
  have ha_arg : 2 * (Real.pi * (a - (a + b) / 2) / (b - a)) = -Real.pi := by
    field_simp; ring
  have hb_arg : 2 * (Real.pi * (b - (a + b) / 2) / (b - a)) = Real.pi := by
    field_simp; ring
  rw [ha_arg, hb_arg, Real.sin_neg, Real.sin_pi]
  field_simp
  ring

lemma raisedCosinePrior_affine (θ₀ : ℝ) {h c : ℝ} (hh : 0 < h) (hc : 0 < c) (u : ℝ) :
    raisedCosinePrior (θ₀ - h / c) (θ₀ + h / c) (θ₀ + u / c) =
      c * raisedCosinePrior (-h) h u := by
  have hmem : θ₀ + u / c ∈ Set.Icc (θ₀ - h / c) (θ₀ + h / c) ↔ u ∈ Set.Icc (-h) h := by
    simp only [Set.mem_Icc]
    rw [sub_eq_add_neg, add_le_add_iff_left, add_le_add_iff_left, ← neg_div,
      div_le_div_iff_of_pos_right hc, div_le_div_iff_of_pos_right hc]
  unfold raisedCosinePrior
  by_cases hu : u ∈ Set.Icc (-h) h
  · have ht : θ₀ + u / c ∈ Set.Icc (θ₀ - h / c) (θ₀ + h / c) := hmem.mpr hu
    rw [ite_eq_left ht, ite_eq_left hu]
    unfold raisedCosineSqrt
    have hwidth : (θ₀ + h / c) - (θ₀ - h / c) = 2 * h / c := by ring
    have hmid : (θ₀ - h / c + (θ₀ + h / c)) / 2 = θ₀ := by ring
    have hwidth2 : h - (-h) = 2 * h := by ring
    have hmid2 : (-h + h) / 2 = 0 := by ring
    rw [hwidth, hmid, hwidth2, hmid2, sub_zero]
    have hratio : 2 / (2 * h / c) = c * (2 / (2 * h)) := by
      have hh' : h ≠ 0 := hh.ne'
      have hc' : c ≠ 0 := hc.ne'
      field_simp
    have harg : Real.pi * (θ₀ + u / c - θ₀) / (2 * h / c) = Real.pi * u / (2 * h) := by
      have hh' : h ≠ 0 := hh.ne'
      have hc' : c ≠ 0 := hc.ne'
      field_simp
      ring
    rw [hratio, harg, mul_pow, Real.sq_sqrt (by positivity), mul_pow,
      Real.sq_sqrt (by positivity)]
    ring
  · have ht : ¬(θ₀ + u / c ∈ Set.Icc (θ₀ - h / c) (θ₀ + h / c)) := mt hmem.mp hu
    rw [ite_eq_right (fun hbad ↦ absurd hbad ht), ite_eq_right (fun hbad ↦ absurd hbad hu),
      mul_zero]

/-- Smooth one-parameter regular statistical model on `U : Set ℝ`: every `t ∈ U` defines a
`RegularDensityModel P ν f t` with jointly measurable density `(t, x) ↦ f t x`, jointly
`AEStronglyMeasurable` parameter derivative on every compact subinterval `[a, b] ⊆ U`,
`ν`-almost-everywhere differentiability and nonnegativity simultaneously on `U`, and continuous
Fisher information `t ↦ I(t)` on `U`. -/
structure SmoothRegularModelOn {X : Type*} [MeasurableSpace X]
    (P : ℝ → Measure X) (ν : Measure X) (f : ℝ → X → ℝ) (U : Set ℝ) : Prop where
  /-- The dominating measure `ν` is `σ`-finite. -/
  sigmaFinite : SigmaFinite ν
  /-- Local regularity holds at every parameter value `t ∈ U`. -/
  reg : ∀ t ∈ U, RegularDensityModel P ν f t
  /-- Joint measurability of the density `(t, x) ↦ f t x`. -/
  measurable_f : Measurable (fun p : ℝ × X ↦ f p.1 p.2)
  /-- Joint measurability of `deriv (f · x) t` on every compact `[a, b] ⊆ U`. -/
  aestronglyMeasurable_deriv : ∀ a b : ℝ, Set.Icc a b ⊆ U →
    AEStronglyMeasurable (fun p : ℝ × X ↦ deriv (fun s ↦ f s p.2) p.1)
      ((volume.restrict (Set.Icc a b)).prod ν)
  /-- Almost everywhere in `x`, `t ↦ f t x` is differentiable at every `t ∈ U`. -/
  ae_diffOn : ∀ᵐ x ∂ν, ∀ t ∈ U, DifferentiableAt ℝ (fun s ↦ f s x) t
  /-- Almost everywhere in `x`, `0 ≤ f t x` for all `t ∈ U`. -/
  ae_nonnegOn : ∀ᵐ x ∂ν, ∀ t ∈ U, 0 ≤ f t x
  /-- Continuity of the Fisher information `t ↦ I(t)` on `U`. -/
  continuousOn_fisherInfo : ContinuousOn (fun t ↦ TauCeti.fisherInformation P f t) U

/-- An `n`-fold i.i.d. product of a `SmoothRegularModelOn P ν f U` is a
`SmoothRegularModelOn` with product measure and Fisher information `n * I(t)`. -/
theorem SmoothRegularModelOn.pi {X : Type*} [MeasurableSpace X]
    {P : ℝ → Measure X} {ν : Measure X} {f : ℝ → X → ℝ} {U : Set ℝ}
    (hmod : SmoothRegularModelOn P ν f U) {n : ℕ} (hn : 1 ≤ n) :
    SmoothRegularModelOn (fun t ↦ Measure.pi fun _ : Fin n ↦ P t)
      (Measure.pi fun _ : Fin n ↦ ν) (likelihoodProd f) U := by
  classical
  have : SigmaFinite ν := hmod.sigmaFinite
  have hpi_sf : SigmaFinite (Measure.pi fun _ : Fin n ↦ ν) := inferInstance
  have hdiff_pi :
      ∀ᵐ x : Fin n → X ∂(Measure.pi fun _ : Fin n ↦ ν),
        ∀ t ∈ U, DifferentiableAt ℝ (fun s ↦ likelihoodProd f s x) t := by
    have hcoord :
        ∀ᵐ x : Fin n → X ∂(Measure.pi fun _ : Fin n ↦ ν),
          ∀ i : Fin n, ∀ t ∈ U, DifferentiableAt ℝ (fun s ↦ f s (x i)) t :=
      ae_all_iff.mpr fun i ↦
        (Measure.quasiMeasurePreserving_eval (μ := fun _ : Fin n ↦ ν) i).ae hmod.ae_diffOn
    filter_upwards [hcoord] with x hx t ht
    change DifferentiableAt ℝ (fun s ↦ ∏ i : Fin n, f s (x i)) t
    exact (HasDerivAt.fun_finsetProd fun i _ ↦ (hx i t ht).hasDerivAt).differentiableAt
  have hnn_pi :
      ∀ᵐ x : Fin n → X ∂(Measure.pi fun _ : Fin n ↦ ν),
        ∀ t ∈ U, 0 ≤ likelihoodProd f t x := by
    have hcoord :
        ∀ᵐ x : Fin n → X ∂(Measure.pi fun _ : Fin n ↦ ν),
          ∀ i : Fin n, ∀ t ∈ U, 0 ≤ f t (x i) :=
      ae_all_iff.mpr fun i ↦
        (Measure.quasiMeasurePreserving_eval (μ := fun _ : Fin n ↦ ν) i).ae hmod.ae_nonnegOn
    filter_upwards [hcoord] with x hx t ht
    exact Finset.prod_nonneg fun i _ ↦ hx i t ht
  refine
    { sigmaFinite := hpi_sf
      reg := fun t ht ↦ regularDensityModel_pi (hmod.reg t ht) hn
      measurable_f := by
        change Measurable (fun p : ℝ × (Fin n → X) ↦ ∏ i : Fin n, f p.1 (p.2 i))
        exact Finset.measurable_prod _ fun i _ ↦
          hmod.measurable_f.comp
            (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
      aestronglyMeasurable_deriv := fun a b hsub ↦ ?_
      ae_diffOn := hdiff_pi
      ae_nonnegOn := hnn_pi
      continuousOn_fisherInfo := by
        have heq : Set.EqOn
            (fun t ↦ TauCeti.fisherInformation (fun s ↦ Measure.pi fun _ : Fin n ↦ P s)
              (likelihoodProd f) t)
            (fun t ↦ (n : ℝ) * TauCeti.fisherInformation P f t) U := fun t ht ↦ by
          change sampleFisherInfo (Fin n) P f t = _
          exact fisherInfo_iIndep_add_fin n (hmod.reg t ht)
        exact (continuousOn_const.mul hmod.continuousOn_fisherInfo).congr heq }
  let μn := Measure.pi fun _ : Fin n ↦ ν
  let μp := (volume.restrict (Set.Icc a b)).prod μn
  let prodSum : ℝ × (Fin n → X) → ℝ := fun p ↦
    ∑ i : Fin n,
      (∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, f p.1 (p.2 j)) *
        deriv (fun s ↦ f s (p.2 i)) p.1
  have hsum_meas : AEStronglyMeasurable prodSum μp := by
    refine Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ ?_
    have hprod_meas : Measurable (fun p : ℝ × (Fin n → X) ↦
        ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, f p.1 (p.2 j)) :=
      Finset.measurable_prod _ fun j _ ↦
        hmod.measurable_f.comp (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))
    have hqmp :
        QuasiMeasurePreserving (Prod.map id (Function.eval i)) μp
          ((volume.restrict (Set.Icc a b)).prod ν) := by
      refine ⟨(measurable_fst.prodMk
          ((measurable_pi_apply i).comp measurable_snd)).aemeasurable, ?_⟩
      refine Measure.AbsolutelyContinuous.mk fun S hS hS0 ↦ ?_
      rw [Measure.map_apply (by fun_prop) hS, Measure.prod_apply (hS.preimage (by fun_prop))]
      rw [Measure.prod_apply hS] at hS0
      have hae0 : ∀ᵐ t ∂(volume.restrict (Set.Icc a b)), ν (Prod.mk t ⁻¹' S) = 0 :=
        (lintegral_eq_zero_iff (measurable_measure_prodMk_left hS)).mp hS0
      refine lintegral_eq_zero_of_ae_eq_zero ?_
      filter_upwards [hae0] with t ht0
      have hpre : Prod.mk t ⁻¹' (Prod.map id (Function.eval i) ⁻¹' S) =
          ((Function.eval i : (Fin n → X) → X) ⁻¹' (Prod.mk t ⁻¹' S)) := by
        ext x; rfl
      rw [hpre]
      exact (Measure.quasiMeasurePreserving_eval (μ := fun _ : Fin n ↦ ν) i).preimage_null ht0
    have hd_meas :
        AEStronglyMeasurable (fun p : ℝ × (Fin n → X) ↦ deriv (fun s ↦ f s (p.2 i)) p.1) μp :=
      (hmod.aestronglyMeasurable_deriv a b hsub).comp_quasiMeasurePreserving hqmp
    exact hprod_meas.aestronglyMeasurable.mul hd_meas
  have hdiff_coord :
      ∀ᵐ x : Fin n → X ∂μn, ∀ i : Fin n, ∀ t ∈ U, DifferentiableAt ℝ (fun s ↦ f s (x i)) t :=
    ae_all_iff.mpr fun i ↦
      (Measure.quasiMeasurePreserving_eval (μ := fun _ : Fin n ↦ ν) i).ae hmod.ae_diffOn
  have hae_eq :
      (fun p : ℝ × (Fin n → X) ↦ deriv (fun s ↦ likelihoodProd f s p.2) p.1) =ᵐ[μp] prodSum := by
    obtain ⟨N, hGcN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp hdiff_coord)
    have hN_prod : μp (Set.univ ×ˢ N) = 0 := by
      rw [Measure.prod_prod, hN0, mul_zero]
    have hIcc_prod : μp ((Set.Icc a b)ᶜ ×ˢ Set.univ) = 0 := by
      rw [Measure.prod_prod]
      have : (volume.restrict (Set.Icc a b)) (Set.Icc a b)ᶜ = 0 :=
        ae_iff.mp (ae_restrict_mem measurableSet_Icc)
      rw [this, zero_mul]
    rw [EventuallyEq, ae_iff]
    refine measure_mono_null ?_ (measure_union_null hIcc_prod hN_prod)
    rintro ⟨t, x⟩ hne
    by_cases ht_cc : t ∈ Set.Icc a b
    · by_cases hxN : x ∈ N
      · exact Or.inr ⟨Set.mem_univ t, hxN⟩
      · exfalso
        have hx_diff : ∀ i : Fin n, ∀ s ∈ U, DifferentiableAt ℝ (fun r ↦ f r (x i)) s :=
          by_contra fun hbad ↦ hxN (hGcN hbad)
        have hhd := HasDerivAt.fun_finsetProd (u := (Finset.univ : Finset (Fin n)))
          fun i _ ↦ (hx_diff i t (hsub ht_cc)).hasDerivAt
        exact hne (by simpa [likelihoodProd, prodSum] using hhd.deriv)
    · exact Or.inl ⟨ht_cc, Set.mem_univ x⟩
  exact hsum_meas.congr hae_eq.symm

/-- **Van Trees Inequality (Bayesian Cramér–Rao Lower Bound on Bounded Domain)**
(Wasserman, §9.10–§9.12; Gill–Levit 1995):
for any `SmoothRegularModelOn P ν f (Set.Icc a b)` (`a < b`) and any bounded measurable estimator
`T : X → ℝ`, integrating the MSE against the raised-cosine prior `λ_{a,b}` yields
`(∫_a^b λ_{a,b}(t) I(t) dt + 4 π² / (b - a)²)⁻¹ ≤ ∫_a^b λ_{a,b}(t) ∫ (T x - t)² dP_t dt`. -/
theorem van_trees_inequality_bounded {X : Type*} [MeasurableSpace X]
    {P : ℝ → Measure X} {ν : Measure X} {f : ℝ → X → ℝ} {a b : ℝ}
    (hmod : SmoothRegularModelOn P ν f (Set.Icc a b)) (hab : a < b)
    {T : X → ℝ} (hT : Measurable T) (hbd : ∃ C : ℝ, ∀ x, |T x| ≤ C) :
    ((∫ t in a..b, raisedCosinePrior a b t * TauCeti.fisherInformation P f t) +
        4 * Real.pi ^ 2 / (b - a) ^ 2)⁻¹ ≤
      ∫ t in a..b, raisedCosinePrior a b t * ∫ x, (T x - t) ^ 2 ∂P t := by
  obtain ⟨C, hC⟩ := hbd
  have : SigmaFinite ν := hmod.sigmaFinite
  let μt : Measure ℝ := volume.restrict (Set.Icc a b)
  let μ : Measure (ℝ × X) := μt.prod ν
  let ψ : ℝ → ℝ := raisedCosineSqrt a b
  let ψ' : ℝ → ℝ := deriv ψ
  let lam : ℝ → ℝ := raisedCosinePrior a b
  let A : ℝ × X → ℝ := fun p ↦ (T p.2 - p.1) * ψ p.1 * Real.sqrt (f p.1 p.2)
  let B : ℝ × X → ℝ := fun p ↦
    (ψ p.1 * (deriv (fun s ↦ f s p.2) p.1 / f p.1 p.2) + 2 * ψ' p.1) *
      Real.sqrt (f p.1 p.2)
  have hψ_cont : Continuous ψ := continuous_raisedCosineSqrt a b
  have hψ'_cont : Continuous ψ' := continuous_deriv_raisedCosineSqrt a b
  have hA_meas : AEStronglyMeasurable A μ :=
    (((hT.comp measurable_snd).sub measurable_fst).mul
      (hψ_cont.measurable.comp measurable_fst)).aestronglyMeasurable.mul
        ((hmod.measurable_f.sqrt).aestronglyMeasurable)
  have hB_meas : AEStronglyMeasurable B μ := by
    have hd := hmod.aestronglyMeasurable_deriv a b Set.Subset.rfl
    have hdiv : AEStronglyMeasurable
        (fun p : ℝ × X ↦ deriv (fun s ↦ f s p.2) p.1 / f p.1 p.2) μ :=
      (hd.aemeasurable.div hmod.measurable_f.aemeasurable).aestronglyMeasurable
    have hq : AEStronglyMeasurable
        (fun p : ℝ × X ↦ ψ p.1 * (deriv (fun s ↦ f s p.2) p.1 / f p.1 p.2) + 2 * ψ' p.1) μ :=
      ((hψ_cont.measurable.comp measurable_fst).aestronglyMeasurable.mul hdiv).add
        ((continuous_const.mul hψ'_cont).measurable.comp measurable_fst).aestronglyMeasurable
    exact hq.mul hmod.measurable_f.sqrt.aestronglyMeasurable
  let GoodX : Set X := {x | (∀ t ∈ Set.Icc a b, DifferentiableAt ℝ (fun s ↦ f s x) t) ∧
    (∀ t ∈ Set.Icc a b, 0 ≤ f t x)}
  have hGoodX : ∀ᵐ x ∂ν, x ∈ GoodX := hmod.ae_diffOn.and hmod.ae_nonnegOn
  have ht_ioo : ∀ᵐ t ∂μt, t ∈ Set.Ioo a b := by
    have ht_icc : ∀ᵐ t ∂μt, t ∈ Set.Icc a b := ae_restrict_mem measurableSet_Icc
    have ht_a : ∀ᵐ t ∂μt, t ≠ a := ae_restrict_of_ae (ae_iff.mpr (by simp))
    have ht_b : ∀ᵐ t ∂μt, t ≠ b := ae_restrict_of_ae (ae_iff.mpr (by simp))
    filter_upwards [ht_icc, ht_a, ht_b] with t ht hna hnb
    exact ⟨lt_of_le_of_ne ht.1 hna.symm, lt_of_le_of_ne ht.2 hnb⟩
  have hGood_prod : ∀ᵐ p ∂μ, p.1 ∈ Set.Ioo a b ∧ p.2 ∈ GoodX := by
    obtain ⟨N, hGcN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp hGoodX)
    have h1 : μ ((Set.Ioo a b)ᶜ ×ˢ Set.univ) = 0 := by
      rw [Measure.prod_prod, show μt (Set.Ioo a b)ᶜ = 0 from ae_iff.mp ht_ioo, zero_mul]
    have h2 : μ (Set.univ ×ˢ N) = 0 := by
      rw [Measure.prod_prod, hN0, mul_zero]
    rw [ae_iff]
    refine measure_mono_null ?_ (measure_union_null h1 h2)
    rintro ⟨t, x⟩ hbad
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, Set.mem_union,
      Set.mem_prod, Set.mem_univ, and_true, true_and] at hbad ⊢
    exact hbad.imp_right fun hx ↦ hGcN hx
  have hf'_zero {t : ℝ} {x : X} (ht : t ∈ Set.Ioo a b) (hx : x ∈ GoodX)
      (hf0 : f t x = 0) : deriv (fun s ↦ f s x) t = 0 := by
    have hmin : IsLocalMin (fun s ↦ f s x) t := by
      refine Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) fun s hs ↦ ?_
      change f t x ≤ f s x
      rw [hf0]
      exact hx.2 s (Set.Ioo_subset_Icc_self hs)
    exact hmin.deriv_eq_zero
  have hf_score {t : ℝ} {x : X} (ht : t ∈ Set.Icc a b) (hx : x ∈ GoodX)
      (hpos : 0 < f t x) :
      TauCeti.likelihoodScore f t x = deriv (fun s ↦ f s x) t / f t x := by
    rw [TauCeti.likelihoodScore_def]
    simpa [Function.comp_def, div_eq_mul_inv, mul_comm] using
      ((Real.hasDerivAt_log hpos.ne').comp t (hx.1 t ht).hasDerivAt).deriv
  have hBsq_fib_ae (t : ℝ) (ht : t ∈ Set.Icc a b) :
      (fun x ↦ B (t, x) ^ 2) =ᵐ[ν]
        fun x ↦ (ψ t * TauCeti.likelihoodScore f t x + 2 * ψ' t) ^ 2 * f t x := by
    filter_upwards [hGoodX] with x hx
    by_cases hf0 : f t x = 0
    · simp [B, hf0]
    · have hpos : 0 < f t x := lt_of_le_of_ne (hx.2 t ht) (Ne.symm hf0)
      dsimp only [B]
      rw [hf_score ht hx hpos, mul_pow, Real.sq_sqrt hpos.le]
  have hBsq_eq :
      (fun p ↦ B p ^ 2) =ᵐ[μ]
        fun p ↦ (ψ p.1 * TauCeti.likelihoodScore f p.1 p.2 + 2 * ψ' p.1) ^ 2 *
          f p.1 p.2 := by
    filter_upwards [hGood_prod] with p hp
    rcases p with ⟨t, x⟩
    obtain ⟨ht_oo, hx⟩ := hp
    have ht_cc := Set.Ioo_subset_Icc_self ht_oo
    by_cases hf0 : f t x = 0
    · simp [B, hf0]
    · have hpos : 0 < f t x := lt_of_le_of_ne (hx.2 t ht_cc) (Ne.symm hf0)
      dsimp only [B]
      rw [hf_score ht_cc hx hpos, mul_pow, Real.sq_sqrt hpos.le]
  have hAsq_eq :
      (fun p ↦ A p ^ 2) =ᵐ[μ] fun p ↦ (T p.2 - p.1) ^ 2 * ψ p.1 ^ 2 * f p.1 p.2 := by
    filter_upwards [hGood_prod] with p hp
    rcases p with ⟨t, x⟩
    obtain ⟨ht_oo, hx⟩ := hp
    have hnn : 0 ≤ f t x := hx.2 t (Set.Ioo_subset_Icc_self ht_oo)
    dsimp only [A]
    rw [mul_pow, Real.sq_sqrt hnn, mul_pow]
  let hD_fx : ℝ × X → ℝ := fun p ↦ deriv (fun s ↦ ψ s ^ 2 * f s p.2) p.1
  have hprod_deriv {t : ℝ} {x : X} (ht : t ∈ Set.Icc a b) (hx : x ∈ GoodX) :
      HasDerivAt (fun s ↦ ψ s ^ 2 * f s x)
        (2 * ψ t * ψ' t * f t x + ψ t ^ 2 * deriv (fun s ↦ f s x) t) t := by
    have hψ_at : HasDerivAt ψ (ψ' t) t :=
      (hasDerivAt_raisedCosineSqrt a b t).differentiableAt.hasDerivAt
    have hψ2 : HasDerivAt (fun s ↦ ψ s ^ 2) (2 * ψ t * ψ' t) t :=
      (hψ_at.fun_pow 2).congr_deriv (by simp)
    exact (hψ2.fun_mul (hx.1 t ht).hasDerivAt).congr_deriv (by ring)
  have hAB_eq :
      (fun p ↦ A p * B p) =ᵐ[μ] fun p ↦ (T p.2 - p.1) * hD_fx p := by
    filter_upwards [hGood_prod] with ⟨t, x⟩ ⟨ht_oo, hx⟩
    have ht_cc := Set.Ioo_subset_Icc_self ht_oo
    have hd_eq : hD_fx (t, x) =
        2 * ψ t * ψ' t * f t x + ψ t ^ 2 * deriv (fun s ↦ f s x) t :=
      (hprod_deriv ht_cc hx).deriv
    by_cases hf0 : f t x = 0
    · have hdf0 := hf'_zero ht_oo hx hf0
      simp [A, B, hd_eq, hf0, hdf0]
    · have hpos : 0 < f t x := lt_of_le_of_ne (hx.2 t ht_cc) (Ne.symm hf0)
      dsimp only [A, B]
      rw [hd_eq]
      have hsq : Real.sqrt (f t x) * Real.sqrt (f t x) = f t x :=
        Real.mul_self_sqrt hpos.le
      calc (T x - t) * ψ t * Real.sqrt (f t x) *
            ((ψ t * (deriv (fun s ↦ f s x) t / f t x) + 2 * ψ' t) * Real.sqrt (f t x))
          = (T x - t) *
              (ψ t * (ψ t * (deriv (fun s ↦ f s x) t / f t x) + 2 * ψ' t) *
                (Real.sqrt (f t x) * Real.sqrt (f t x))) := by ring
        _ = (T x - t) *
              (2 * ψ t * ψ' t * f t x + ψ t ^ 2 * deriv (fun s ↦ f s x) t) := by
            rw [hsq]; field_simp; ring
  have hB_psi_eq :
      (fun p ↦ B p * (ψ p.1 * Real.sqrt (f p.1 p.2))) =ᵐ[μ] hD_fx := by
    filter_upwards [hGood_prod] with ⟨t, x⟩ ⟨ht_oo, hx⟩
    have ht_cc := Set.Ioo_subset_Icc_self ht_oo
    have hd_eq : hD_fx (t, x) =
        2 * ψ t * ψ' t * f t x + ψ t ^ 2 * deriv (fun s ↦ f s x) t :=
      (hprod_deriv ht_cc hx).deriv
    by_cases hf0 : f t x = 0
    · have hdf0 := hf'_zero ht_oo hx hf0
      simp [B, hd_eq, hf0, hdf0]
    · have hpos : 0 < f t x := lt_of_le_of_ne (hx.2 t ht_cc) (Ne.symm hf0)
      dsimp only [B]
      rw [hd_eq]
      have hsq : Real.sqrt (f t x) * Real.sqrt (f t x) = f t x :=
        Real.mul_self_sqrt hpos.le
      calc (ψ t * (deriv (fun s ↦ f s x) t / f t x) + 2 * ψ' t) * Real.sqrt (f t x) *
            (ψ t * Real.sqrt (f t x))
          = ψ t * (ψ t * (deriv (fun s ↦ f s x) t / f t x) + 2 * ψ' t) *
              (Real.sqrt (f t x) * Real.sqrt (f t x)) := by ring
        _ = 2 * ψ t * ψ' t * f t x + ψ t ^ 2 * deriv (fun s ↦ f s x) t := by
            rw [hsq]; field_simp; ring
  have hBsq_fib (t : ℝ) (ht : t ∈ Set.Icc a b) :
      Integrable (fun x ↦ (ψ t * TauCeti.likelihoodScore f t x + 2 * ψ' t) ^ 2 * f t x) ν ∧
        ∫ x, (ψ t * TauCeti.likelihoodScore f t x + 2 * ψ' t) ^ 2 * f t x ∂ν =
          ψ t ^ 2 * TauCeti.fisherInformation P f t + 4 * ψ' t ^ 2 := by
    have hreg_t := hmod.reg t ht
    have hprob : IsProbabilityMeasure (P t) := hreg_t.prob.self_of_nhds
    have hdens : TauCeti.HasDensity (P t) ν (f t) := hreg_t.hasDensity.self_of_nhds
    have hs := memLp_scoreFunction hreg_t
    have hs_int : Integrable (TauCeti.likelihoodScore f t) (P t) := hs.integrable one_le_two
    have hs2_int : Integrable (fun x ↦ TauCeti.likelihoodScore f t x ^ 2) (P t) := hs.integrable_sq
    have hs0 : ∫ x, TauCeti.likelihoodScore f t x ∂P t = 0 := expectation_score_eq_zero hreg_t
    have hexp_fn : (fun x ↦ (ψ t * TauCeti.likelihoodScore f t x + 2 * ψ' t) ^ 2) =
        fun x ↦
          ψ t ^ 2 * TauCeti.likelihoodScore f t x ^ 2 +
            4 * ψ t * ψ' t * TauCeti.likelihoodScore f t x + 4 * ψ' t ^ 2 := by
      ext x; ring
    have hint1 : Integrable (fun x ↦ ψ t ^ 2 * TauCeti.likelihoodScore f t x ^ 2) (P t) :=
      hs2_int.const_mul _
    have hint2 : Integrable (fun x ↦ 4 * ψ t * ψ' t * TauCeti.likelihoodScore f t x) (P t) :=
      hs_int.const_mul _
    have hint3 : Integrable (fun _ : X ↦ 4 * ψ' t ^ 2) (P t) := integrable_const _
    have hint12 : Integrable
        (fun x ↦ ψ t ^ 2 * TauCeti.likelihoodScore f t x ^ 2 +
          4 * ψ t * ψ' t * TauCeti.likelihoodScore f t x) (P t) :=
      hint1.add hint2
    have hint_P : Integrable
        (fun x ↦ (ψ t * TauCeti.likelihoodScore f t x + 2 * ψ' t) ^ 2) (P t) := by
      rw [hexp_fn]
      exact hint12.add hint3
    have hint_val_P :
        ∫ x, (ψ t * TauCeti.likelihoodScore f t x + 2 * ψ' t) ^ 2 ∂P t =
          ψ t ^ 2 * TauCeti.fisherInformation P f t + 4 * ψ' t ^ 2 := by
      rw [hexp_fn, integral_add hint12 hint3, integral_add hint1 hint2,
        integral_const_mul, integral_const_mul, hs0, mul_zero, add_zero, integral_const,
        smul_eq_mul, probReal_univ, one_mul, TauCeti.fisherInformation_def]
    refine ⟨?_, ?_⟩
    · have h1 := hdens.integrable_iff.mp hint_P
      exact h1.congr (Eventually.of_forall fun x ↦ by simp [smul_eq_mul, mul_comm])
    · rw [← hdens.integral_mul_eq]
      exact hint_val_P
  have hBsq_int : Integrable (fun p ↦ B p ^ 2) μ := by
    have hcont_rhs : ContinuousOn
        (fun t ↦ ψ t ^ 2 * TauCeti.fisherInformation P f t + 4 * ψ' t ^ 2) (Set.Icc a b) :=
      ((hψ_cont.continuousOn.pow 2).mul hmod.continuousOn_fisherInfo).add
        (continuousOn_const.mul (hψ'_cont.continuousOn.pow 2))
    have hint_t : IntegrableOn
        (fun t ↦ ψ t ^ 2 * TauCeti.fisherInformation P f t + 4 * ψ' t ^ 2) (Set.Icc a b) volume :=
      hcont_rhs.integrableOn_Icc
    dsimp only [μ]
    rw [integrable_prod_iff
      (show AEStronglyMeasurable (fun p ↦ B p ^ 2) (μt.prod ν) from hB_meas.pow 2)]
    refine ⟨?_, ?_⟩
    · filter_upwards [ht_ioo] with t ht_oo
      have ht_cc := Set.Ioo_subset_Icc_self ht_oo
      exact (hBsq_fib t ht_cc).1.congr (hBsq_fib_ae t ht_cc).symm
    · refine hint_t.congr ?_
      filter_upwards [ht_ioo] with t ht_oo
      have ht_cc := Set.Ioo_subset_Icc_self ht_oo
      simp_rw [Real.norm_of_nonneg (sq_nonneg _)]
      rw [integral_congr_ae (hBsq_fib_ae t ht_cc)]
      exact ((hBsq_fib t ht_cc).2).symm
  have hBsq_val : ∫ p, B p ^ 2 ∂μ =
      (∫ t in a..b, lam t * TauCeti.fisherInformation P f t) +
        4 * Real.pi ^ 2 / (b - a) ^ 2 := by
    rw [integral_prod _ hBsq_int]
    have hcongr_t : (fun t ↦ ∫ x, B (t, x) ^ 2 ∂ν) =ᵐ[μt]
        fun t ↦ ψ t ^ 2 * TauCeti.fisherInformation P f t + 4 * ψ' t ^ 2 := by
      filter_upwards [ht_ioo] with t ht_oo
      have ht_cc := Set.Ioo_subset_Icc_self ht_oo
      rw [integral_congr_ae (hBsq_fib_ae t ht_cc)]
      exact (hBsq_fib t ht_cc).2
    rw [integral_congr_ae hcongr_t, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hab.le]
    have h1 : IntervalIntegrable (fun t ↦ ψ t ^ 2 * TauCeti.fisherInformation P f t) volume a b :=
      (((hψ_cont.continuousOn.pow 2).mul hmod.continuousOn_fisherInfo).mono
        (by rw [Set.uIcc_of_le hab.le])).intervalIntegrable
    have h2 : IntervalIntegrable (fun t ↦ 4 * ψ' t ^ 2) volume a b :=
      (continuous_const.mul (hψ'_cont.pow 2)).intervalIntegrable a b
    rw [intervalIntegral.integral_add h1 h2, integral_raisedCosineSqrt_deriv_sq hab]
    congr 1
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hab.le] at ht
    simp [lam, raisedCosinePrior, ht, ψ]
  have hAsq_fib (t : ℝ) (ht : t ∈ Set.Icc a b) :
      Integrable (fun x ↦ (T x - t) ^ 2 * ψ t ^ 2 * f t x) ν ∧
        ∫ x, (T x - t) ^ 2 * ψ t ^ 2 * f t x ∂ν = lam t * ∫ x, (T x - t) ^ 2 ∂P t := by
    have hreg_t := hmod.reg t ht
    have hprob : IsProbabilityMeasure (P t) := hreg_t.prob.self_of_nhds
    have hdens : TauCeti.HasDensity (P t) ν (f t) := hreg_t.hasDensity.self_of_nhds
    have hbd_fn : ∀ x, ‖(T x - t) ^ 2‖ ≤ (C + max |a| |b|) ^ 2 := fun x ↦ by
      have ht_abs : |t| ≤ max |a| |b| :=
        abs_le.mpr ⟨by linarith [ht.1, neg_abs_le a, le_max_left |a| |b|],
          by linarith [ht.2, le_abs_self b, le_max_right |a| |b|]⟩
      have hnorm : |T x - t| ≤ C + max |a| |b| :=
        (abs_sub _ _).trans (add_le_add (hC x) ht_abs)
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (T x - t)]
      nlinarith [abs_nonneg (T x - t)]
    have hint_P : Integrable (fun x ↦ (T x - t) ^ 2) (P t) :=
      .of_bound ((hT.sub_const t).pow_const 2).aestronglyMeasurable _ (Eventually.of_forall hbd_fn)
    have hint_ν : Integrable (fun x ↦ (T x - t) ^ 2 * ψ t ^ 2 * f t x) ν := by
      have h1 := hdens.integrable_iff.mp (hint_P.const_mul (ψ t ^ 2))
      exact h1.congr (Eventually.of_forall fun x ↦ by simp [smul_eq_mul]; ring)
    have hval : ∫ x, (T x - t) ^ 2 * ψ t ^ 2 * f t x ∂ν =
        lam t * ∫ x, (T x - t) ^ 2 ∂P t := by
      have heq : (fun x ↦ (T x - t) ^ 2 * ψ t ^ 2 * f t x) =
          fun x ↦ (ψ t ^ 2 * (T x - t) ^ 2) * f t x := by
        ext x; ring
      rw [heq, ← hdens.integral_mul_eq, integral_const_mul]
      simp [lam, raisedCosinePrior, ht, ψ]
    exact ⟨hint_ν, hval⟩
  have hAsq_fib_ae (t : ℝ) (ht : t ∈ Set.Icc a b) :
      (fun x ↦ A (t, x) ^ 2) =ᵐ[ν] fun x ↦ (T x - t) ^ 2 * ψ t ^ 2 * f t x := by
    filter_upwards [hGoodX] with x hx
    dsimp only [A]
    rw [mul_pow, Real.sq_sqrt (hx.2 t ht), mul_pow]
  have hAsq_int : Integrable (fun p ↦ A p ^ 2) μ := by
    have hcont_bd : ContinuousOn
        (fun t ↦ (C + max |a| |b|) ^ 2 * ψ t ^ 2) (Set.Icc a b) :=
      continuousOn_const.mul (hψ_cont.continuousOn.pow 2)
    have hmaj_int : Integrable (fun t ↦ (C + max |a| |b|) ^ 2 * ψ t ^ 2) μt :=
      hcont_bd.integrableOn_Icc
    dsimp only [μ]
    rw [integrable_prod_iff
      (show AEStronglyMeasurable (fun p ↦ A p ^ 2) (μt.prod ν) from hA_meas.pow 2)]
    refine ⟨?_, ?_⟩
    · filter_upwards [ht_ioo] with t ht_oo
      have ht_cc := Set.Ioo_subset_Icc_self ht_oo
      exact (hAsq_fib t ht_cc).1.congr (hAsq_fib_ae t ht_cc).symm
    · have hmeas_norm : AEStronglyMeasurable (fun t ↦ ∫ x, ‖A (t, x) ^ 2‖ ∂ν) μt :=
        (hA_meas.pow 2).norm.integral_prod_right'
      refine hmaj_int.mono' hmeas_norm ?_
      filter_upwards [ht_ioo] with t ht_oo
      have ht_cc := Set.Ioo_subset_Icc_self ht_oo
      have hprob : IsProbabilityMeasure (P t) := (hmod.reg t ht_cc).prob.self_of_nhds
      simp_rw [Real.norm_of_nonneg (sq_nonneg _)]
      rw [integral_congr_ae (hAsq_fib_ae t ht_cc), (hAsq_fib t ht_cc).2]
      have hint_nonneg : 0 ≤ ∫ x, (T x - t) ^ 2 ∂P t :=
        integral_nonneg fun _ ↦ sq_nonneg _
      have hint_le : ∫ x, (T x - t) ^ 2 ∂P t ≤ (C + max |a| |b|) ^ 2 := by
        calc ∫ x, (T x - t) ^ 2 ∂P t
            ≤ ∫ x, (C + max |a| |b|) ^ 2 ∂P t := by
              refine integral_mono ?_ (integrable_const _) fun x ↦ ?_
              · exact .of_bound ((hT.sub_const t).pow_const 2).aestronglyMeasurable
                  ((C + max |a| |b|) ^ 2)
                  (Eventually.of_forall fun x ↦ by
                    have ht_abs : |t| ≤ max |a| |b| :=
                      abs_le.mpr ⟨by linarith [ht_cc.1, neg_abs_le a, le_max_left |a| |b|],
                        by linarith [ht_cc.2, le_abs_self b, le_max_right |a| |b|]⟩
                    have hnorm := (abs_sub (T x) t).trans (add_le_add (hC x) ht_abs)
                    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (T x - t)]
                    nlinarith [abs_nonneg (T x - t)])
              · have ht_abs : |t| ≤ max |a| |b| :=
                  abs_le.mpr ⟨by linarith [ht_cc.1, neg_abs_le a, le_max_left |a| |b|],
                    by linarith [ht_cc.2, le_abs_self b, le_max_right |a| |b|]⟩
                have hnorm := (abs_sub (T x) t).trans (add_le_add (hC x) ht_abs)
                rw [← sq_abs (T x - t)]
                nlinarith [abs_nonneg (T x - t)]
          _ = (C + max |a| |b|) ^ 2 := by simp [probReal_univ]
      have hlam_eq : lam t = ψ t ^ 2 := by simp [lam, raisedCosinePrior, ht_cc, ψ]
      rw [hlam_eq, Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hint_nonneg)]
      calc ψ t ^ 2 * ∫ x, (T x - t) ^ 2 ∂P t
          ≤ ψ t ^ 2 * (C + max |a| |b|) ^ 2 :=
            mul_le_mul_of_nonneg_left hint_le (sq_nonneg _)
        _ = (C + max |a| |b|) ^ 2 * ψ t ^ 2 := mul_comm _ _
  have hAsq_val :
      ∫ p, A p ^ 2 ∂μ = ∫ t in a..b, lam t * ∫ x, (T x - t) ^ 2 ∂P t := by
    rw [integral_prod _ hAsq_int]
    have hcongr_t : (fun t ↦ ∫ x, A (t, x) ^ 2 ∂ν) =ᵐ[μt]
        fun t ↦ lam t * ∫ x, (T x - t) ^ 2 ∂P t := by
      filter_upwards [ht_ioo] with t ht_oo
      have ht_cc := Set.Ioo_subset_Icc_self ht_oo
      rw [integral_congr_ae (hAsq_fib_ae t ht_cc)]
      exact (hAsq_fib t ht_cc).2
    rw [integral_congr_ae hcongr_t, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hab.le]
  have hAB_int : Integrable (fun p ↦ A p * B p) μ := by
    have hdom : Integrable (fun p ↦ (A p ^ 2 + B p ^ 2) / 2) μ :=
      (hAsq_int.add hBsq_int).div_const 2
    refine hdom.mono' (hA_meas.mul hB_meas) (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [sq_nonneg (A p + B p), sq_nonneg (A p - B p)]
  have hpsi_f_meas : AEStronglyMeasurable (fun p : ℝ × X ↦ ψ p.1 * Real.sqrt (f p.1 p.2)) μ :=
    (hψ_cont.measurable.comp measurable_fst).aestronglyMeasurable.mul
      hmod.measurable_f.sqrt.aestronglyMeasurable
  have hpsi_f_sq_int : Integrable (fun p : ℝ × X ↦ (ψ p.1 * Real.sqrt (f p.1 p.2)) ^ 2) μ := by
    have hcont_ψ2 : ContinuousOn (fun t ↦ ψ t ^ 2) (Set.Icc a b) :=
      hψ_cont.continuousOn.pow 2
    dsimp only [μ]
    rw [integrable_prod_iff
      (show AEStronglyMeasurable (fun p : ℝ × X ↦ (ψ p.1 * Real.sqrt (f p.1 p.2)) ^ 2)
        (μt.prod ν) from hpsi_f_meas.pow 2)]
    refine ⟨?_, ?_⟩
    · filter_upwards [ht_ioo] with t ht_oo
      have ht_cc := Set.Ioo_subset_Icc_self ht_oo
      have hprob : IsProbabilityMeasure (P t) := (hmod.reg t ht_cc).prob.self_of_nhds
      have hdens : TauCeti.HasDensity (P t) ν (f t) := (hmod.reg t ht_cc).hasDensity.self_of_nhds
      have hfib_ae : (fun x ↦ (ψ t * Real.sqrt (f t x)) ^ 2) =ᵐ[ν]
          fun x ↦ ψ t ^ 2 * f t x := by
        filter_upwards [hGoodX] with x hx
        rw [mul_pow, Real.sq_sqrt (hx.2 t ht_cc)]
      exact (hdens.integrable.const_mul (ψ t ^ 2)).congr hfib_ae.symm
    · have hcongr_1 : (fun t ↦ ∫ x, ‖(ψ t * Real.sqrt (f t x)) ^ 2‖ ∂ν) =ᵐ[μt]
          fun t ↦ ψ t ^ 2 := by
        filter_upwards [ht_ioo] with t ht_oo
        have ht_cc := Set.Ioo_subset_Icc_self ht_oo
        have hprob : IsProbabilityMeasure (P t) := (hmod.reg t ht_cc).prob.self_of_nhds
        have hdens : TauCeti.HasDensity (P t) ν (f t) := (hmod.reg t ht_cc).hasDensity.self_of_nhds
        have hfib_ae : (fun x ↦ (ψ t * Real.sqrt (f t x)) ^ 2) =ᵐ[ν]
            fun x ↦ ψ t ^ 2 * f t x := by
          filter_upwards [hGoodX] with x hx
          rw [mul_pow, Real.sq_sqrt (hx.2 t ht_cc)]
        simp_rw [Real.norm_of_nonneg (sq_nonneg _)]
        rw [integral_congr_ae hfib_ae, integral_const_mul]
        have heq1 : ∫ x, (1 : ℝ) ∂P t = ∫ x, 1 * f t x ∂ν := hdens.integral_mul_eq _
        have heq2 : ∫ x, f t x ∂ν = 1 := by
          simpa [one_mul, probReal_univ] using heq1.symm
        rw [heq2, mul_one]
      exact hcont_ψ2.integrableOn_Icc.congr hcongr_1.symm
  have hD_int : Integrable hD_fx μ := by
    have hmul_int : Integrable (fun p : ℝ × X ↦ B p * (ψ p.1 * Real.sqrt (f p.1 p.2))) μ := by
      have hdom : Integrable (fun p : ℝ × X ↦
          (B p ^ 2 + (ψ p.1 * Real.sqrt (f p.1 p.2)) ^ 2) / 2) μ :=
        (hBsq_int.add hpsi_f_sq_int).div_const 2
      refine hdom.mono' (hB_meas.mul hpsi_f_meas) (Eventually.of_forall fun p ↦ ?_)
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> nlinarith [sq_nonneg (B p + ψ p.1 * Real.sqrt (f p.1 p.2)),
        sq_nonneg (B p - ψ p.1 * Real.sqrt (f p.1 p.2))]
    exact hmul_int.congr hB_psi_eq
  have hlam_f_int : Integrable (fun p : ℝ × X ↦ ψ p.1 ^ 2 * f p.1 p.2) μ := by
    refine hpsi_f_sq_int.congr ?_
    filter_upwards [hGood_prod] with p hp
    rcases p with ⟨t, x⟩
    rw [mul_pow, Real.sq_sqrt (hp.2.2 t (Set.Ioo_subset_Icc_self hp.1))]
  have hAB_val : ∫ p, A p * B p ∂μ = 1 := by
    have hH_int : Integrable (fun p : ℝ × X ↦ (T p.2 - p.1) * hD_fx p) μ :=
      hAB_int.congr hAB_eq
    rw [integral_congr_ae hAB_eq, integral_prod_symm _ hH_int]
    have hD_fib : ∀ᵐ x ∂ν, Integrable (fun t ↦ hD_fx (t, x)) μt :=
      (integrable_prod_iff' hD_int.aestronglyMeasurable).mp hD_int |>.1
    have hfx_eq : (fun x ↦ ∫ t, (T x - t) * hD_fx (t, x) ∂μt) =ᵐ[ν]
        fun x ↦ ∫ t, ψ t ^ 2 * f t x ∂μt := by
      filter_upwards [hGoodX, hD_fib] with x hx hDx
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le]
      have hu : ∀ t ∈ Set.uIcc a b, HasDerivAt (fun s ↦ T x - s) (-1) t := fun t _ ↦ by
        simpa using (hasDerivAt_const t (T x)).fun_sub (hasDerivAt_id' t)
      have hv : ∀ t ∈ Set.uIcc a b,
          HasDerivAt (fun s ↦ ψ s ^ 2 * f s x) (hD_fx (t, x)) t := fun t ht ↦ by
        rw [Set.uIcc_of_le hab.le] at ht
        have hd := hprod_deriv ht hx
        exact hd.congr_deriv hd.deriv.symm
      have hu' : IntervalIntegrable (fun _ : ℝ ↦ (-1 : ℝ)) volume a b := intervalIntegrable_const
      have hv' : IntervalIntegrable (fun t ↦ hD_fx (t, x)) volume a b :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr hDx
      rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv']
      dsimp only [ψ, μt]
      rw [raisedCosineSqrt_left hab, raisedCosineSqrt_right hab]
      simp [intervalIntegral.integral_of_le hab.le, integral_Icc_eq_integral_Ioc,
        MeasureTheory.integral_neg]
    rw [integral_congr_ae hfx_eq, ← integral_prod_symm _ hlam_f_int, integral_prod _ hlam_f_int]
    have hinner : (fun t ↦ ∫ x, ψ t ^ 2 * f t x ∂ν) =ᵐ[μt] fun t ↦ ψ t ^ 2 := by
      filter_upwards [ht_ioo] with t ht_oo
      have ht_cc := Set.Ioo_subset_Icc_self ht_oo
      have hprob : IsProbabilityMeasure (P t) := (hmod.reg t ht_cc).prob.self_of_nhds
      have hdens : TauCeti.HasDensity (P t) ν (f t) := (hmod.reg t ht_cc).hasDensity.self_of_nhds
      rw [integral_const_mul]
      have heq1 : ∫ x, (1 : ℝ) ∂P t = ∫ x, 1 * f t x ∂ν := hdens.integral_mul_eq _
      have heq2 : ∫ x, f t x ∂ν = 1 := by
        simpa [one_mul, probReal_univ] using heq1.symm
      rw [heq2, mul_one]
    rw [integral_congr_ae hinner, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hab.le, integral_raisedCosineSqrt_sq hab]
  have hJ_pos : 0 < ∫ p, B p ^ 2 ∂μ := by
    rw [hBsq_val]
    have h1 : 0 ≤ ∫ t in a..b, lam t * TauCeti.fisherInformation P f t :=
      intervalIntegral.integral_nonneg hab.le fun t _ ↦
        mul_nonneg (raisedCosinePrior_nonneg a b t) (TauCeti.fisherInformation_nonneg P f t)
    have h2 : 0 < 4 * Real.pi ^ 2 / (b - a) ^ 2 := by
      have : 0 < Real.pi := Real.pi_pos
      have : 0 < b - a := sub_pos.mpr hab
      positivity
    linarith
  set J : ℝ := ∫ p, B p ^ 2 ∂μ
  set V : ℝ := ∫ p, A p ^ 2 ∂μ
  have hquad_nonneg : 0 ≤ ∫ p, (A p - J⁻¹ * B p) ^ 2 ∂μ :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hquad_exp :
      ∫ p, (A p - J⁻¹ * B p) ^ 2 ∂μ = V - 2 * J⁻¹ * (∫ p, A p * B p ∂μ) + J⁻¹ ^ 2 * J := by
    have hfn : (fun p ↦ (A p - J⁻¹ * B p) ^ 2) =
        fun p ↦ A p ^ 2 - 2 * J⁻¹ * (A p * B p) + J⁻¹ ^ 2 * B p ^ 2 := by
      ext p; ring
    have h1 : Integrable (fun p ↦ A p ^ 2) μ := hAsq_int
    have h2 : Integrable (fun p ↦ 2 * J⁻¹ * (A p * B p)) μ := hAB_int.const_mul _
    have h12 : Integrable (fun p ↦ A p ^ 2 - 2 * J⁻¹ * (A p * B p)) μ := h1.sub h2
    have h3 : Integrable (fun p ↦ J⁻¹ ^ 2 * B p ^ 2) μ := hBsq_int.const_mul _
    rw [hfn, integral_add h12 h3, integral_sub h1 h2,
      integral_const_mul, integral_const_mul]
  rw [hAB_val] at hquad_exp
  have hJ_ne : J ≠ 0 := hJ_pos.ne'
  have hV_ge : J⁻¹ ≤ V := by
    have : V - 2 * J⁻¹ * 1 + J⁻¹ ^ 2 * J = V - J⁻¹ := by
      field_simp
      ring
    linarith
  simpa only [J, V, hBsq_val, hAsq_val] using hV_ge

/-- **Van Trees Inequality for i.i.d. Samples** (Wasserman, §9.10–§9.12):
for `n ≥ 1` i.i.d. observations from `SmoothRegularModelOn P ν f (Set.Icc a b)` (`a < b`) and any
bounded measurable estimator `T : (Fin n → X) → ℝ`,
`(n ∫_a^b λ_{a,b}(t) I(t) dt + 4 π² / (b - a)²)⁻¹ ≤ ∫_a^b λ_{a,b}(t) ∫ (T x - t)² dP_t^n dt`. -/
theorem van_trees_inequality_iid {X : Type*} [MeasurableSpace X]
    {P : ℝ → Measure X} {ν : Measure X} {f : ℝ → X → ℝ} {a b : ℝ}
    (hmod : SmoothRegularModelOn P ν f (Set.Icc a b)) (hab : a < b)
    {n : ℕ} (hn : 1 ≤ n) {T : (Fin n → X) → ℝ} (hT : Measurable T)
    (hbd : ∃ C : ℝ, ∀ x, |T x| ≤ C) :
    ((n : ℝ) * (∫ t in a..b, raisedCosinePrior a b t * TauCeti.fisherInformation P f t) +
        4 * Real.pi ^ 2 / (b - a) ^ 2)⁻¹ ≤
      ∫ t in a..b, raisedCosinePrior a b t *
        ∫ x, (T x - t) ^ 2 ∂(Measure.pi fun _ : Fin n ↦ P t) := by
  have hvt := van_trees_inequality_bounded (hmod.pi hn) hab hT hbd
  have hcongr :
      ∫ t in a..b, raisedCosinePrior a b t *
          TauCeti.fisherInformation (fun s ↦ Measure.pi fun _ : Fin n ↦ P s)
            (likelihoodProd f) t =
        (n : ℝ) * ∫ t in a..b, raisedCosinePrior a b t * TauCeti.fisherInformation P f t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hab.le] at ht
    change raisedCosinePrior a b t * sampleFisherInfo (Fin n) P f t = _
    rw [fisherInfo_iIndep_add_fin n (hmod.reg t ht)]
    ring
  rwa [hcongr] at hvt

private lemma aestronglyMeasurable_integral_pi_mul {X : Type*} [MeasurableSpace X]
    {P : ℝ → Measure X} {ν : Measure X} {f : ℝ → X → ℝ} {U : Set ℝ}
    (hmod : SmoothRegularModelOn P ν f U) {n : ℕ} (hn : 1 ≤ n)
    {Φ : ℝ → (Fin n → X) → ℝ} (hΦ_meas : Measurable (Function.uncurry Φ))
    {a b : ℝ} (hsub : Set.Icc a b ⊆ U) :
    AEStronglyMeasurable
      (fun t ↦ ∫ x, Φ t x ∂(Measure.pi fun _ : Fin n ↦ P t))
      (volume.restrict (Set.Icc a b)) := by
  have hpi := hmod.pi hn
  have : SigmaFinite (Measure.pi fun _ : Fin n ↦ ν) := hpi.sigmaFinite
  let Ψ : ℝ × (Fin n → X) → ℝ := fun p ↦ Φ p.1 p.2 * likelihoodProd f p.1 p.2
  have hΨ_meas : StronglyMeasurable Ψ :=
    (hΦ_meas.mul hpi.measurable_f).stronglyMeasurable
  have hsm : StronglyMeasurable
      (fun t ↦ ∫ x, Ψ (t, x) ∂(Measure.pi fun _ : Fin n ↦ ν)) :=
    hΨ_meas.integral_prod_right'
  refine hsm.aestronglyMeasurable.congr ?_
  refine (ae_restrict_iff' measurableSet_Icc).mpr (.of_forall fun t ht ↦ ?_)
  exact ((hpi.reg t (hsub ht)).hasDensity.self_of_nhds.integral_mul_eq (Φ t)).symm

private lemma integrableOn_integral_pi_of_bound {X : Type*} [MeasurableSpace X]
    {P : ℝ → Measure X} {ν : Measure X} {f : ℝ → X → ℝ} {U : Set ℝ}
    (hmod : SmoothRegularModelOn P ν f U) {n : ℕ} (hn : 1 ≤ n)
    {Φ : ℝ → (Fin n → X) → ℝ} (hΦ_meas : Measurable (Function.uncurry Φ))
    {K a b : ℝ} (hsub : Set.Icc a b ⊆ U)
    (hΦ_bd : ∀ t ∈ Set.Icc a b, ∀ x, |Φ t x| ≤ K) :
    IntegrableOn (fun t ↦ ∫ x, Φ t x ∂(Measure.pi fun _ : Fin n ↦ P t))
      (Set.Icc a b) volume := by
  have hpi := hmod.pi hn
  have hdom : IntegrableOn (fun _ : ℝ ↦ K) (Set.Icc a b) volume :=
    integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  refine hdom.mono' (aestronglyMeasurable_integral_pi_mul hmod hn hΦ_meas hsub) ?_
  refine (ae_restrict_iff' measurableSet_Icc).mpr (.of_forall fun t ht ↦ ?_)
  have hprob : IsProbabilityMeasure (Measure.pi fun _ : Fin n ↦ P t) :=
    (hpi.reg t (hsub ht)).prob.self_of_nhds
  have hle : ‖∫ x, Φ t x ∂(Measure.pi fun _ : Fin n ↦ P t)‖ ≤
      K * (Measure.pi fun _ : Fin n ↦ P t).real Set.univ :=
    norm_integral_le_of_norm_le_const
      (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hΦ_bd t ht x)
  simpa [probReal_univ] using hle

/-- **Locally Clipped Van Trees Lower Bound at `1 / √n` Scale** (Gill–Levit 1995):
for any measurable estimator `T : (Fin n → X) → ℝ` (`n ≥ 1`), any `h > 0`, `M ≥ h`, and
`Set.Icc (θ₀ - h / √n) (θ₀ + h / √n) ⊆ U`,
`((∫_{-h}^h λ_{-h,h}(u) I(θ₀ + u / √n) du) + π² / h²)⁻¹ ≤
  ∫_{-h}^h λ_{-h,h}(u) ∫ min(n (T x - (θ₀ + u / √n))², (M + h)²) dP^n(θ₀ + u / √n) du`. -/
theorem van_trees_inequality_iid_clipped {X : Type*} [MeasurableSpace X]
    {P : ℝ → Measure X} {ν : Measure X} {f : ℝ → X → ℝ} {U : Set ℝ}
    (hmod : SmoothRegularModelOn P ν f U) {n : ℕ} (hn : 1 ≤ n)
    {θ₀ h M : ℝ} (hh : 0 < h) (hM : h ≤ M)
    (hsub : Set.Icc (θ₀ - h / Real.sqrt (n : ℝ)) (θ₀ + h / Real.sqrt (n : ℝ)) ⊆ U)
    {T : (Fin n → X) → ℝ} (hT : Measurable T) :
    ((∫ u in (-h)..h, raisedCosinePrior (-h) h u *
          TauCeti.fisherInformation P f (θ₀ + u / Real.sqrt (n : ℝ))) +
        Real.pi ^ 2 / h ^ 2)⁻¹ ≤
      ∫ u in (-h)..h, raisedCosinePrior (-h) h u *
        ∫ x, min ((n : ℝ) * (T x - (θ₀ + u / Real.sqrt (n : ℝ))) ^ 2) ((M + h) ^ 2)
          ∂(Measure.pi fun _ : Fin n ↦ P (θ₀ + u / Real.sqrt (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set c : ℝ := Real.sqrt (n : ℝ)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr hn_pos
  have hc_sq : c ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  set θ_lo : ℝ := θ₀ - h / c
  set θ_hi : ℝ := θ₀ + h / c
  have hθ : θ_lo < θ_hi := by
    have : 0 < h / c := div_pos hh hc_pos
    linarith
  let T_clip : (Fin n → X) → ℝ := fun x ↦ θ₀ + c⁻¹ * max (-M) (min M (c * (T x - θ₀)))
  have hT_clip : Measurable T_clip := by
    have h1 : Measurable fun x ↦ c * (T x - θ₀) := (hT.sub_const θ₀).const_mul c
    have h2 : Measurable fun x ↦ max (-M) (min M (c * (T x - θ₀))) :=
      measurable_const.max (measurable_const.min h1)
    exact measurable_const.add (h2.const_mul c⁻¹)
  have hM_nonneg : 0 ≤ M := hh.le.trans hM
  have hclip_bd : ∃ C : ℝ, ∀ x, |T_clip x| ≤ C := by
    refine ⟨|θ₀| + c⁻¹ * M, fun x ↦ ?_⟩
    have hmax : |max (-M) (min M (c * (T x - θ₀)))| ≤ M := by
      rw [abs_le]
      exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    calc |T_clip x|
        = |θ₀ + c⁻¹ * max (-M) (min M (c * (T x - θ₀)))| := rfl
      _ ≤ |θ₀| + |c⁻¹ * max (-M) (min M (c * (T x - θ₀)))| := abs_add_le _ _
      _ = |θ₀| + c⁻¹ * |max (-M) (min M (c * (T x - θ₀)))| := by
          rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hc_pos.le)]
      _ ≤ |θ₀| + c⁻¹ * M := by gcongr
  have hmod_cc : SmoothRegularModelOn P ν f (Set.Icc θ_lo θ_hi) :=
    { sigmaFinite := hmod.sigmaFinite
      reg := fun t ht ↦ hmod.reg t (hsub ht)
      measurable_f := hmod.measurable_f
      aestronglyMeasurable_deriv := fun a' b' hab' ↦
        hmod.aestronglyMeasurable_deriv a' b' (hab'.trans hsub)
      ae_diffOn := hmod.ae_diffOn.mono fun x hx t ht ↦ hx t (hsub ht)
      ae_nonnegOn := hmod.ae_nonnegOn.mono fun x hx t ht ↦ hx t (hsub ht)
      continuousOn_fisherInfo := hmod.continuousOn_fisherInfo.mono hsub }
  have hvt := van_trees_inequality_iid hmod_cc hθ hn hT_clip hclip_bd
  have hc_inv_ne : c⁻¹ ≠ 0 := inv_ne_zero hc_pos.ne'
  have hlo_eq : c⁻¹ * (-h) + θ₀ = θ_lo := by dsimp only [θ_lo]; ring
  have hhi_eq : c⁻¹ * h + θ₀ = θ_hi := by dsimp only [θ_hi]; ring
  have hLHS_cov :
      (n : ℝ) * (∫ t in θ_lo..θ_hi, raisedCosinePrior θ_lo θ_hi t *
          TauCeti.fisherInformation P f t) +
        4 * Real.pi ^ 2 / (θ_hi - θ_lo) ^ 2 =
      (n : ℝ) * ((∫ u in (-h)..h, raisedCosinePrior (-h) h u *
          TauCeti.fisherInformation P f (θ₀ + u / c)) +
        Real.pi ^ 2 / h ^ 2) := by
    have hcov := intervalIntegral.integral_comp_mul_add (a := -h) (b := h)
      (f := fun t ↦ raisedCosinePrior θ_lo θ_hi t * TauCeti.fisherInformation P f t)
      hc_inv_ne θ₀
    rw [hlo_eq, hhi_eq, inv_inv] at hcov
    have hI_cov :
        ∫ t in θ_lo..θ_hi, raisedCosinePrior θ_lo θ_hi t * TauCeti.fisherInformation P f t =
          ∫ u in (-h)..h, raisedCosinePrior (-h) h u *
            TauCeti.fisherInformation P f (θ₀ + u / c) := by
      have harg_eq :
          ∫ u in (-h)..h, raisedCosinePrior θ_lo θ_hi (c⁻¹ * u + θ₀) *
              TauCeti.fisherInformation P f (c⁻¹ * u + θ₀) =
            c * ∫ u in (-h)..h, raisedCosinePrior (-h) h u *
              TauCeti.fisherInformation P f (θ₀ + u / c) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun u _ ↦ ?_
        have hadd : c⁻¹ * u + θ₀ = θ₀ + u / c := by ring
        rw [hadd, raisedCosinePrior_affine θ₀ hh hc_pos u]
        ring
      have hcov' := congrArg (c⁻¹ * ·) hcov
      simp only [smul_eq_mul] at hcov'
      rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul] at hcov'
      rw [← hcov', harg_eq]
      rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul]
    have hwidth : 4 * Real.pi ^ 2 / (θ_hi - θ_lo) ^ 2 = (n : ℝ) * (Real.pi ^ 2 / h ^ 2) := by
      have hw : θ_hi - θ_lo = 2 * h / c := by dsimp only [θ_lo, θ_hi]; ring
      rw [hw]
      have hdiv : (2 * h / c) ^ 2 = 4 * h ^ 2 / (n : ℝ) := by
        rw [div_pow, mul_pow, hc_sq]; ring
      rw [hdiv]
      field_simp
    rw [hI_cov, hwidth]
    ring
  have hRHS_cov :
      ∫ t in θ_lo..θ_hi, raisedCosinePrior θ_lo θ_hi t *
          ∫ x, (T_clip x - t) ^ 2 ∂(Measure.pi fun _ : Fin n ↦ P t) =
        (n : ℝ)⁻¹ * ∫ u in (-h)..h, raisedCosinePrior (-h) h u *
          ∫ x, (max (-M) (min M (c * (T x - θ₀))) - u) ^ 2
            ∂(Measure.pi fun _ : Fin n ↦ P (θ₀ + u / c)) := by
    have hcov := intervalIntegral.integral_comp_mul_add (a := -h) (b := h)
      (f := fun t ↦ raisedCosinePrior θ_lo θ_hi t *
        ∫ x, (T_clip x - t) ^ 2 ∂(Measure.pi fun _ : Fin n ↦ P t))
      hc_inv_ne θ₀
    rw [hlo_eq, hhi_eq, inv_inv] at hcov
    have hcov' := congrArg (c⁻¹ * ·) hcov
    simp only [smul_eq_mul] at hcov'
    rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul] at hcov'
    rw [← hcov']
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    have hadd : c⁻¹ * u + θ₀ = θ₀ + u / c := by ring
    rw [hadd, raisedCosinePrior_affine θ₀ hh hc_pos u]
    have hx_eq (x : Fin n → X) :
        (T_clip x - (θ₀ + u / c)) ^ 2 =
          (n : ℝ)⁻¹ * (max (-M) (min M (c * (T x - θ₀))) - u) ^ 2 := by
      have hdiff : T_clip x - (θ₀ + u / c) =
          c⁻¹ * (max (-M) (min M (c * (T x - θ₀))) - u) := by
        dsimp only [T_clip]
        ring
      rw [hdiff, mul_pow, inv_pow, hc_sq]
    simp_rw [hx_eq, integral_const_mul]
    field_simp
  rw [hLHS_cov, mul_inv, hRHS_cov] at hvt
  have hscale :
      ((∫ u in (-h)..h, raisedCosinePrior (-h) h u *
            TauCeti.fisherInformation P f (θ₀ + u / c)) + Real.pi ^ 2 / h ^ 2)⁻¹ ≤
        ∫ u in (-h)..h, raisedCosinePrior (-h) h u *
          ∫ x, (max (-M) (min M (c * (T x - θ₀))) - u) ^ 2
            ∂(Measure.pi fun _ : Fin n ↦ P (θ₀ + u / c)) := by
    have hmul := mul_le_mul_of_nonneg_left hvt hn_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul,
      ← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul] at hmul
    exact hmul
  have hRHS_le :
      ∫ u in (-h)..h, raisedCosinePrior (-h) h u *
          ∫ x, (max (-M) (min M (c * (T x - θ₀))) - u) ^ 2
            ∂(Measure.pi fun _ : Fin n ↦ P (θ₀ + u / c)) ≤
        ∫ u in (-h)..h, raisedCosinePrior (-h) h u *
          ∫ x, min ((n : ℝ) * (T x - (θ₀ + u / c)) ^ 2) ((M + h) ^ 2)
            ∂(Measure.pi fun _ : Fin n ↦ P (θ₀ + u / c)) := by
    have hpt (u : ℝ) (hu : u ∈ Set.Icc (-h) h) (x : Fin n → X) :
        (max (-M) (min M (c * (T x - θ₀))) - u) ^ 2 ≤
          min ((n : ℝ) * (T x - (θ₀ + u / c)) ^ 2) ((M + h) ^ 2) := by
      set z : ℝ := c * (T x - (θ₀ + u / c))
      have hz_eq : c * (T x - θ₀) = z + u := by
        dsimp only [z]
        have : c * (u / c) = u := mul_div_cancel₀ u hc_pos.ne'
        linarith
      have hnz_eq : (n : ℝ) * (T x - (θ₀ + u / c)) ^ 2 = z ^ 2 := by
        dsimp only [z]
        rw [mul_pow, hc_sq]
      rw [hz_eq, hnz_eq]
      have huM : -M ≤ u ∧ u ≤ M := ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hle_z2 : (max (-M) (min M (z + u)) - u) ^ 2 ≤ z ^ 2 := by
        have habs : |max (-M) (min M (z + u)) - u| ≤ |z| := by
          rcases le_total (z + u) (-M) with hlo | hlo
          · have hmin : min M (z + u) = z + u := min_eq_right (by linarith)
            have hmax : max (-M) (min M (z + u)) = -M := by rw [hmin]; exact max_eq_left hlo
            rw [hmax, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
            linarith
          · rcases le_total M (z + u) with hhi | hhi
            · have hmin : min M (z + u) = M := min_eq_left hhi
              have hmax : max (-M) (min M (z + u)) = M := by
                rw [hmin]; exact max_eq_right (by linarith)
              rw [hmax, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
              linarith
            · have hmin : min M (z + u) = z + u := min_eq_right hhi
              have hmax : max (-M) (min M (z + u)) = z + u := by
                rw [hmin]; exact max_eq_right hlo
              rw [hmax]
              simp
        exact sq_le_sq.mpr habs
      have hle_K2 : (max (-M) (min M (z + u)) - u) ^ 2 ≤ (M + h) ^ 2 := by
        have hw_bd : |max (-M) (min M (z + u))| ≤ M :=
          abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
        have hu_bd : |u| ≤ h := abs_le.mpr hu
        have habs : |max (-M) (min M (z + u)) - u| ≤ M + h :=
          (abs_sub _ _).trans (add_le_add hw_bd hu_bd)
        rw [← abs_of_nonneg (by positivity : 0 ≤ M + h)] at habs
        exact sq_le_sq.mpr habs
      exact le_min hle_z2 hle_K2
    have hinner_le (u : ℝ) (hu : u ∈ Set.Icc (-h) h) :
        ∫ x, (max (-M) (min M (c * (T x - θ₀))) - u) ^ 2
            ∂(Measure.pi fun _ : Fin n ↦ P (θ₀ + u / c)) ≤
          ∫ x, min ((n : ℝ) * (T x - (θ₀ + u / c)) ^ 2) ((M + h) ^ 2)
            ∂(Measure.pi fun _ : Fin n ↦ P (θ₀ + u / c)) := by
      have ht_cc : θ₀ + u / c ∈ Set.Icc θ_lo θ_hi := by
        have hlo := (div_le_div_iff_of_pos_right hc_pos).mpr hu.1
        have hhi := (div_le_div_iff_of_pos_right hc_pos).mpr hu.2
        rw [neg_div] at hlo
        dsimp only [θ_lo, θ_hi]
        exact ⟨by linarith, by linarith⟩
      have hprob_u : IsProbabilityMeasure (P (θ₀ + u / c)) :=
        (hmod_cc.reg (θ₀ + u / c) ht_cc).prob.self_of_nhds
      have hpi_u : IsProbabilityMeasure (Measure.pi fun _ : Fin n ↦ P (θ₀ + u / c)) := inferInstance
      have hmeas1 : Measurable fun x : Fin n → X ↦
          (max (-M) (min M (c * (T x - θ₀))) - u) ^ 2 := by
        have ha : Measurable fun x ↦ max (-M) (min M (c * (T x - θ₀))) :=
          measurable_const.max (measurable_const.min ((hT.sub_const θ₀).const_mul c))
        exact (ha.sub_const u).pow_const 2
      have hmeas2 : Measurable fun x : Fin n → X ↦
          min ((n : ℝ) * (T x - (θ₀ + u / c)) ^ 2) ((M + h) ^ 2) :=
        (((hT.sub_const (θ₀ + u / c)).pow_const 2).const_mul (n : ℝ)).min measurable_const
      refine integral_mono ?_ ?_ (fun x ↦ hpt u hu x)
      · refine .of_bound hmeas1.aestronglyMeasurable ((M + h) ^ 2) (Eventually.of_forall fun x ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact (hpt u hu x).trans (min_le_right _ _)
      · refine .of_bound hmeas2.aestronglyMeasurable ((M + h) ^ 2) (Eventually.of_forall fun x ↦ ?_)
        have hnn : 0 ≤ min ((n : ℝ) * (T x - (θ₀ + u / c)) ^ 2) ((M + h) ^ 2) :=
          le_min (mul_nonneg hn_pos.le (sq_nonneg _)) (sq_nonneg _)
        rw [Real.norm_of_nonneg hnn]
        exact min_le_right _ _
    let Φ₁ : ℝ → (Fin n → X) → ℝ := fun t x ↦
      (max (-M) (min M (c * (T x - θ₀))) - c * (t - θ₀)) ^ 2
    let Φ₂ : ℝ → (Fin n → X) → ℝ := fun t x ↦
      min ((n : ℝ) * (T x - t) ^ 2) ((M + h) ^ 2)
    have hΦ₁_meas : Measurable (Function.uncurry Φ₁) := by
      have ha : Measurable fun p : ℝ × (Fin n → X) ↦
          max (-M) (min M (c * (T p.2 - θ₀))) :=
        measurable_const.max
          (measurable_const.min ((hT.comp measurable_snd |>.sub_const θ₀).const_mul c))
      exact (ha.sub ((measurable_fst.sub_const θ₀).const_mul c)).pow_const 2
    have hΦ₂_meas : Measurable (Function.uncurry Φ₂) := by
      have hdiff : Measurable fun p : ℝ × (Fin n → X) ↦ T p.2 - p.1 :=
        (hT.comp measurable_snd).sub measurable_fst
      exact ((hdiff.pow_const 2).const_mul (n : ℝ)).min measurable_const
    have hΦ₁_bd : ∀ t ∈ Set.Icc θ_lo θ_hi, ∀ x, |Φ₁ t x| ≤ (M + h) ^ 2 := by
      intro t ht x
      have hu : c * (t - θ₀) ∈ Set.Icc (-h) h := by
        have h1 : θ_lo - θ₀ ≤ t - θ₀ := by linarith [ht.1]
        have h2 : t - θ₀ ≤ θ_hi - θ₀ := by linarith [ht.2]
        have he1 : c * (θ_lo - θ₀) = -h := by
          dsimp only [θ_lo]; field_simp; ring
        have he2 : c * (θ_hi - θ₀) = h := by
          dsimp only [θ_hi]; field_simp; ring
        exact ⟨by nlinarith, by nlinarith⟩
      have heq_u : Φ₁ t x =
          (max (-M) (min M (c * (T x - θ₀))) - c * (t - θ₀)) ^ 2 := rfl
      rw [heq_u, abs_of_nonneg (sq_nonneg _)]
      have hhw : |max (-M) (min M (c * (T x - θ₀)))| ≤ M :=
        abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
      have hhu : |c * (t - θ₀)| ≤ h := abs_le.mpr hu
      have habs : |max (-M) (min M (c * (T x - θ₀))) - c * (t - θ₀)| ≤ M + h :=
        (abs_sub _ _).trans (add_le_add hhw hhu)
      rw [← abs_of_nonneg (by positivity : 0 ≤ M + h)] at habs
      exact sq_le_sq.mpr habs
    have hΦ₂_bd : ∀ t ∈ Set.Icc θ_lo θ_hi, ∀ x, |Φ₂ t x| ≤ (M + h) ^ 2 := by
      intro t _ x
      have hnn : 0 ≤ Φ₂ t x := le_min (mul_nonneg hn_pos.le (sq_nonneg _)) (sq_nonneg _)
      rw [abs_of_nonneg hnn]
      exact min_le_right _ _
    have hint1_t := integrableOn_integral_pi_of_bound hmod_cc hn hΦ₁_meas Set.Subset.rfl hΦ₁_bd
    have hint2_t := integrableOn_integral_pi_of_bound hmod_cc hn hΦ₂_meas Set.Subset.rfl hΦ₂_bd
    have hcont_prior : ContinuousOn (raisedCosinePrior (-h) h) (Set.uIcc (-h) h) := by
      rw [Set.uIcc_of_le (by linarith : -h ≤ h)]
      refine ((continuous_raisedCosineSqrt (-h) h).continuousOn.pow 2).congr fun u hu ↦ ?_
      simp [raisedCosinePrior, hu]
    have ha_eq : θ_lo / c⁻¹ - c * θ₀ = -h := by
      dsimp only [θ_lo]; field_simp; ring
    have hb_eq : θ_hi / c⁻¹ - c * θ₀ = h := by
      dsimp only [θ_hi]; field_simp; ring
    have hint1_u : IntervalIntegrable
        (fun u ↦ raisedCosinePrior (-h) h u *
          ∫ x, (max (-M) (min M (c * (T x - θ₀))) - u) ^ 2
            ∂(Measure.pi fun _ : Fin n ↦ P (θ₀ + u / c))) volume (-h) h := by
      have hcomp := (intervalIntegrable_iff_integrableOn_Icc_of_le hθ.le).mpr hint1_t
      have hshift := (hcomp.comp_mul_left (c := c⁻¹)).comp_add_right (c * θ₀)
      rw [ha_eq, hb_eq] at hshift
      refine (hshift.congr_ae (Eventually.of_forall fun u ↦ ?_)).continuousOn_mul hcont_prior
      have harg_eq : c⁻¹ * (u + c * θ₀) = θ₀ + u / c := by field_simp; ring
      have hc_eq : c * (θ₀ + u / c - θ₀) = u := by field_simp; ring
      simp only [Φ₁, harg_eq, hc_eq]
    have hint2_u : IntervalIntegrable
        (fun u ↦ raisedCosinePrior (-h) h u *
          ∫ x, min ((n : ℝ) * (T x - (θ₀ + u / c)) ^ 2) ((M + h) ^ 2)
            ∂(Measure.pi fun _ : Fin n ↦ P (θ₀ + u / c))) volume (-h) h := by
      have hcomp := (intervalIntegrable_iff_integrableOn_Icc_of_le hθ.le).mpr hint2_t
      have hshift := (hcomp.comp_mul_left (c := c⁻¹)).comp_add_right (c * θ₀)
      rw [ha_eq, hb_eq] at hshift
      refine (hshift.congr_ae (Eventually.of_forall fun u ↦ ?_)).continuousOn_mul hcont_prior
      have harg_eq : c⁻¹ * (u + c * θ₀) = θ₀ + u / c := by field_simp; ring
      simp only [Φ₂, harg_eq]
    refine intervalIntegral.integral_mono_on (by linarith : -h ≤ h) hint1_u hint2_u fun u hu ↦ ?_
    exact mul_le_mul_of_nonneg_left (hinner_le u hu) (raisedCosinePrior_nonneg (-h) h u)
  exact hscale.trans hRHS_le

section LocalAsymptoticEfficiency

open scoped NNReal ENNReal BoundedContinuousFunction

private lemma raisedCosinePrior_le {a b : ℝ} (hab : a < b) (t : ℝ) :
    raisedCosinePrior a b t ≤ 2 / (b - a) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  unfold raisedCosinePrior
  split_ifs with ht
  · unfold raisedCosineSqrt
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    calc (2 / (b - a)) * Real.cos (Real.pi * (t - (a + b) / 2) / (b - a)) ^ 2
        ≤ (2 / (b - a)) * 1 :=
          mul_le_mul_of_nonneg_left (Real.cos_sq_le_one _) (by positivity)
      _ = 2 / (b - a) := mul_one _
  · positivity

private lemma continuousOn_raisedCosinePrior {a b : ℝ} (hab : a < b) :
    ContinuousOn (raisedCosinePrior a b) (Set.uIcc a b) := by
  rw [Set.uIcc_of_le hab.le]
  refine ((continuous_raisedCosineSqrt a b).continuousOn.pow 2).congr fun t ht ↦ ?_
  simp [raisedCosinePrior, ht]

private noncomputable def clippedSqBCF (K : ℝ) (hK : 0 ≤ K) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨fun z : ℝ ↦ min (z ^ 2) K, by fun_prop⟩ K fun x y ↦ by
    have hx : 0 ≤ min (x ^ 2) K ∧ min (x ^ 2) K ≤ K :=
      ⟨le_min (sq_nonneg x) hK, min_le_right _ _⟩
    have hy : 0 ≤ min (y ^ 2) K ∧ min (y ^ 2) K ≤ K :=
      ⟨le_min (sq_nonneg y) hK, min_le_right _ _⟩
    dsimp only [ContinuousMap.coe_mk]
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith

private lemma clippedSqBCF_apply {K : ℝ} (hK : 0 ≤ K) (z : ℝ) :
    clippedSqBCF K hK z = min (z ^ 2) K := rfl

private lemma intervalIntegrable_prior_mul_clippedRisk {X : Type*} [MeasurableSpace X]
    {P : ℝ → Measure X} {ν : Measure X} {f : ℝ → X → ℝ} {U : Set ℝ}
    (hmod : SmoothRegularModelOn P ν f U) {n : ℕ} (hn : 1 ≤ n)
    {θ₀ h K : ℝ} (hh : 0 < h) (hK : 0 ≤ K)
    (hsub : Set.Icc (θ₀ - h / Real.sqrt (n : ℝ)) (θ₀ + h / Real.sqrt (n : ℝ)) ⊆ U)
    {T : (Fin n → X) → ℝ} (hT : Measurable T) :
    IntervalIntegrable
      (fun u ↦ raisedCosinePrior (-h) h u *
        ∫ x, min ((n : ℝ) * (T x - (θ₀ + u / Real.sqrt (n : ℝ))) ^ 2) K
          ∂(Measure.pi fun _ : Fin n ↦ P (θ₀ + u / Real.sqrt (n : ℝ))))
      volume (-h) h := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
  set c : ℝ := Real.sqrt (n : ℝ)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr hn_pos
  set θ_lo : ℝ := θ₀ - h / c
  set θ_hi : ℝ := θ₀ + h / c
  have hθ : θ_lo < θ_hi := by
    have : 0 < h / c := div_pos hh hc_pos
    dsimp only [θ_lo, θ_hi]; linarith
  let Φ : ℝ → (Fin n → X) → ℝ := fun t x ↦ min ((n : ℝ) * (T x - t) ^ 2) K
  have hΦ_meas : Measurable (Function.uncurry Φ) := by
    have hdiff : Measurable fun p : ℝ × (Fin n → X) ↦ T p.2 - p.1 :=
      (hT.comp measurable_snd).sub measurable_fst
    exact ((hdiff.pow_const 2).const_mul (n : ℝ)).min measurable_const
  have hΦ_bd : ∀ t ∈ Set.Icc θ_lo θ_hi, ∀ x, |Φ t x| ≤ K := fun t _ x ↦ by
    have hnn : 0 ≤ Φ t x := le_min (mul_nonneg hn_pos.le (sq_nonneg _)) hK
    rw [abs_of_nonneg hnn]
    exact min_le_right _ _
  have hint_t := integrableOn_integral_pi_of_bound hmod hn hΦ_meas hsub hΦ_bd
  have hcomp := (intervalIntegrable_iff_integrableOn_Icc_of_le hθ.le).mpr hint_t
  have hshift := (hcomp.comp_mul_left (c := c⁻¹)).comp_add_right (c * θ₀)
  have ha_eq : θ_lo / c⁻¹ - c * θ₀ = -h := by dsimp only [θ_lo]; field_simp; ring
  have hb_eq : θ_hi / c⁻¹ - c * θ₀ = h := by dsimp only [θ_hi]; field_simp; ring
  rw [ha_eq, hb_eq] at hshift
  refine (hshift.congr_ae (Eventually.of_forall fun u ↦ ?_)).continuousOn_mul
    (continuousOn_raisedCosinePrior (by linarith : -h < h))
  have harg_eq : c⁻¹ * (u + c * θ₀) = θ₀ + u / c := by field_simp; ring
  simp only [Φ, harg_eq]

private lemma exists_mem_Icc_le_of_le_integral_prior {h c : ℝ} (hh : 0 < h)
    {g : ℝ → ℝ}
    (hint : IntervalIntegrable (fun u ↦ raisedCosinePrior (-h) h u * g u) volume (-h) h)
    (hle : c ≤ ∫ u in (-h)..h, raisedCosinePrior (-h) h u * g u)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ u ∈ Set.Icc (-h) h, c - ε ≤ g u := by
  by_contra hnone
  push Not at hnone
  have hint_const : IntervalIntegrable (fun u ↦ raisedCosinePrior (-h) h u * (c - ε))
      volume (-h) h :=
    (continuousOn_raisedCosinePrior (by linarith : -h < h)).intervalIntegrable.mul_const (c - ε)
  have hupper : ∫ u in (-h)..h, raisedCosinePrior (-h) h u * g u ≤ c - ε := by
    calc ∫ u in (-h)..h, raisedCosinePrior (-h) h u * g u
        ≤ ∫ u in (-h)..h, raisedCosinePrior (-h) h u * (c - ε) := by
          refine intervalIntegral.integral_mono_on (by linarith) hint hint_const fun u hu ↦ ?_
          exact mul_le_mul_of_nonneg_left (hnone u hu).le (raisedCosinePrior_nonneg (-h) h u)
      _ = (∫ u in (-h)..h, raisedCosinePrior (-h) h u) * (c - ε) := by
          rw [intervalIntegral.integral_mul_const]
      _ = c - ε := by rw [integral_raisedCosinePrior (by linarith : -h < h), one_mul]
  linarith

private lemma quasiMeasurePreserving_add_div {a b c d s : ℝ} :
    QuasiMeasurePreserving (fun p : ℝ × ℝ ↦ p.1 + p.2 / s)
      ((volume.restrict (Set.Ioc a b)).prod (volume.restrict (Set.Ioc c d))) volume := by
  have hmeas : Measurable (fun p : ℝ × ℝ ↦ p.1 + p.2 / s) :=
    measurable_fst.add (measurable_snd.div_const s)
  refine ⟨hmeas.aemeasurable, ?_⟩
  refine Measure.AbsolutelyContinuous.mk fun S hS hS0 ↦ ?_
  have hpre_meas : MeasurableSet ((fun p : ℝ × ℝ ↦ p.1 + p.2 / s) ⁻¹' S) :=
    hS.preimage hmeas
  rw [Measure.map_apply hmeas hS, Measure.prod_apply_symm hpre_meas]
  refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun u ↦ ?_)
  dsimp only
  have hzero : volume ((fun θ : ℝ ↦ θ + u / s) ⁻¹' S) = 0 := by
    rw [← Measure.map_apply (measurable_id'.add_const (u / s)) hS,
      map_add_right_eq_self volume (u / s), hS0]
  exact le_antisymm ((Measure.restrict_apply_le _ _).trans hzero.le) zero_le

private lemma nat_sqrt_bound {h δ : ℝ} (hh : 0 < h) (hδ : 0 < δ) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, h / Real.sqrt (n : ℝ) < δ := by
  refine ⟨max 1 (Nat.ceil ((h / δ) ^ 2) + 1), le_max_left _ _, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n :=
    Nat.cast_pos.mpr (Nat.succ_le_iff.mp ((le_max_left _ _).trans hn))
  have hc_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hn_gt : (h / δ) ^ 2 < n := by
    have h1 : (h / δ) ^ 2 ≤ Nat.ceil ((h / δ) ^ 2) := Nat.le_ceil _
    have h2 : (Nat.ceil ((h / δ) ^ 2) : ℝ) + 1 ≤ n := by
      exact_mod_cast (le_max_right 1 (Nat.ceil ((h / δ) ^ 2) + 1)).trans hn
    linarith
  have hc_gt : h / δ < Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ h / δ)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hn_gt
  exact (div_lt_iff₀ hc_pos).mpr (by rwa [div_lt_iff₀ hδ, mul_comm] at hc_gt)

private lemma integral_clippedRisk_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X → ℝ} (hT : Measurable T)
    {n : ℕ} {t K : ℝ} (hK : 0 ≤ K) :
    0 ≤ ∫ x, min ((n : ℝ) * (T x - t) ^ 2) K ∂μ ∧
      ∫ x, min ((n : ℝ) * (T x - t) ^ 2) K ∂μ ≤ K := by
  have hmeas : Measurable fun x ↦ min ((n : ℝ) * (T x - t) ^ 2) K :=
    (((hT.sub_const t).pow_const 2).const_mul (n : ℝ)).min measurable_const
  have hint : Integrable (fun x ↦ min ((n : ℝ) * (T x - t) ^ 2) K) μ :=
    .of_bound hmeas.aestronglyMeasurable K (Eventually.of_forall fun x ↦ by
      have hnn : 0 ≤ min ((n : ℝ) * (T x - t) ^ 2) K :=
        le_min (mul_nonneg (Nat.cast_nonneg n) (sq_nonneg _)) hK
      rw [Real.norm_of_nonneg hnn]
      exact min_le_right _ _)
  refine ⟨integral_nonneg fun x ↦ le_min (mul_nonneg (Nat.cast_nonneg n) (sq_nonneg _)) hK, ?_⟩
  calc ∫ x, min ((n : ℝ) * (T x - t) ^ 2) K ∂μ
      ≤ ∫ _, K ∂μ := integral_mono hint (integrable_const K) fun x ↦ min_le_right _ _
    _ = K := by simp [probReal_univ]

private lemma tendsto_integral_raisedCosinePrior_fisherInfo {X : Type*} [MeasurableSpace X]
    {P : ℝ → Measure X} {ν : Measure X} {f : ℝ → X → ℝ} {U : Set ℝ}
    (hmod : SmoothRegularModelOn P ν f U) {θ₀ h : ℝ} (hh : 0 < h) (hU : U ∈ 𝓝 θ₀) :
    Tendsto
      (fun n : ℕ ↦ ∫ u in (-h)..h,
        raisedCosinePrior (-h) h u * TauCeti.fisherInformation P f (θ₀ + u / Real.sqrt (n : ℝ)))
      atTop (𝓝 (TauCeti.fisherInformation P f θ₀)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
    Metric.continuousAt_iff.mp (hmod.continuousOn_fisherInfo.continuousAt hU) (ε / 2)
      (half_pos hε)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨N, hN1, hN⟩ := nat_sqrt_bound hh (lt_min hδ₁_pos hδ₂_pos)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hhc_lt := hN n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_le_iff.mp (hN1.trans hn))
  set c : ℝ := Real.sqrt (n : ℝ)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr hn_pos
  have hsub_u : ∀ u ∈ Set.Icc (-h) h, θ₀ + u / c ∈ U := fun u hu ↦ by
    apply hδ₂
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_div, abs_of_pos hc_pos]
    exact ((div_le_div_of_nonneg_right (abs_le.mpr hu) hc_pos.le).trans_lt hhc_lt).trans_le
      (min_le_right _ _)
  have hcont_I : ContinuousOn (fun u ↦ TauCeti.fisherInformation P f (θ₀ + u / c))
      (Set.uIcc (-h) h) := by
    rw [Set.uIcc_of_le (by linarith : -h ≤ h)]
    refine hmod.continuousOn_fisherInfo.comp (by fun_prop) fun u hu ↦ hsub_u u hu
  have hint_prod : IntervalIntegrable
      (fun u ↦ raisedCosinePrior (-h) h u * TauCeti.fisherInformation P f (θ₀ + u / c))
      volume (-h) h :=
    ((continuousOn_raisedCosinePrior (by linarith : -h < h)).mul hcont_I).intervalIntegrable
  have hint_diff : IntervalIntegrable
      (fun u ↦ raisedCosinePrior (-h) h u *
        (TauCeti.fisherInformation P f (θ₀ + u / c) - TauCeti.fisherInformation P f θ₀))
      volume (-h) h :=
    ((continuousOn_raisedCosinePrior (by linarith : -h < h)).mul
      (hcont_I.sub continuousOn_const)).intervalIntegrable
  have hint_bd : IntervalIntegrable
      (fun u ↦ raisedCosinePrior (-h) h u * (ε / 2)) volume (-h) h :=
    (continuousOn_raisedCosinePrior (by linarith : -h < h)).intervalIntegrable.mul_const (ε / 2)
  have heq :
      (∫ u in (-h)..h, raisedCosinePrior (-h) h u * TauCeti.fisherInformation P f (θ₀ + u / c)) -
          TauCeti.fisherInformation P f θ₀ =
        ∫ u in (-h)..h, raisedCosinePrior (-h) h u *
          (TauCeti.fisherInformation P f (θ₀ + u / c) - TauCeti.fisherInformation P f θ₀) := by
    have hconst : IntervalIntegrable
        (fun u ↦ raisedCosinePrior (-h) h u * TauCeti.fisherInformation P f θ₀) volume (-h) h :=
      (continuousOn_raisedCosinePrior (by linarith : -h < h)).intervalIntegrable.mul_const _
    have hsplit : (∫ u in (-h)..h, raisedCosinePrior (-h) h u *
          TauCeti.fisherInformation P f θ₀) = TauCeti.fisherInformation P f θ₀ := by
      rw [intervalIntegral.integral_mul_const,
        integral_raisedCosinePrior (by linarith : -h < h), one_mul]
    conv_lhs => rw [← hsplit]
    rw [← intervalIntegral.integral_sub hint_prod hconst]
    refine intervalIntegral.integral_congr fun u _ ↦ by ring
  rw [Real.dist_eq, heq]
  have habs_le := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
    (f := fun u ↦ raisedCosinePrior (-h) h u *
      (TauCeti.fisherInformation P f (θ₀ + u / c) - TauCeti.fisherInformation P f θ₀))
    (by linarith : -h ≤ h)
  have hint_abs : IntervalIntegrable
      (fun u ↦ |raisedCosinePrior (-h) h u *
        (TauCeti.fisherInformation P f (θ₀ + u / c) - TauCeti.fisherInformation P f θ₀)|)
      volume (-h) h :=
    hint_diff.abs
  have hle_half : ∫ u in (-h)..h, |raisedCosinePrior (-h) h u *
      (TauCeti.fisherInformation P f (θ₀ + u / c) - TauCeti.fisherInformation P f θ₀)| ≤
      ε / 2 := by
    calc ∫ u in (-h)..h, |raisedCosinePrior (-h) h u *
          (TauCeti.fisherInformation P f (θ₀ + u / c) - TauCeti.fisherInformation P f θ₀)|
        ≤ ∫ u in (-h)..h, raisedCosinePrior (-h) h u * (ε / 2) := by
          refine intervalIntegral.integral_mono_on (by linarith) hint_abs hint_bd fun u hu ↦ ?_
          rw [abs_mul, abs_of_nonneg (raisedCosinePrior_nonneg (-h) h u)]
          refine mul_le_mul_of_nonneg_left ?_ (raisedCosinePrior_nonneg (-h) h u)
          have hdist : dist (θ₀ + u / c) θ₀ < δ₁ := by
            rw [Real.dist_eq, add_sub_cancel_left, abs_div, abs_of_pos hc_pos]
            exact ((div_le_div_of_nonneg_right (abs_le.mpr hu) hc_pos.le).trans_lt
              hhc_lt).trans_le (min_le_left _ _)
          exact (hδ₁ hdist).le
      _ = ε / 2 := by
          rw [intervalIntegral.integral_mul_const,
            integral_raisedCosinePrior (by linarith : -h < h), one_mul]
  exact (habs_le.trans hle_half).trans_lt (half_lt_self hε)

/-- **Hájek–Le Cam Local Asymptotic Minimax Bound (Fixed Local Radius)** (Wasserman, §9.10–§9.12):
for any sequence of measurable estimators `T n : (Fin n → X) → ℝ` in a smooth regular model on
`U ∈ 𝓝 θ₀`, and any local scale `h > 0` and truncation radius `M ≥ h`, the asymptotic local
worst-case clipped rescaled MSE on `[θ₀ - h / √n, θ₀ + h / √n]` is bounded below by
`(I(θ₀) + π² / h²)⁻¹`. -/
theorem hajek_leCam_local_asymptotic_minimax_fixed_radius {X : Type*} [MeasurableSpace X]
    {P : ℝ → Measure X} {ν : Measure X} {f : ℝ → X → ℝ} {U : Set ℝ}
    (hmod : SmoothRegularModelOn P ν f U) {θ₀ h M : ℝ} (hh : 0 < h) (hM : h ≤ M) (hU : U ∈ 𝓝 θ₀)
    {T : ∀ n, (Fin n → X) → ℝ} (hT : ∀ n, Measurable (T n)) :
    (TauCeti.fisherInformation P f θ₀ + Real.pi ^ 2 / h ^ 2)⁻¹ ≤
      Filter.liminf (fun n : ℕ ↦
        sSup ((fun t ↦ ∫ x, min ((n : ℝ) * (T n x - t) ^ 2) ((M + h) ^ 2)
            ∂(Measure.pi fun _ : Fin n ↦ P t)) ''
          Set.Icc (θ₀ - h / Real.sqrt (n : ℝ)) (θ₀ + h / Real.sqrt (n : ℝ)))) atTop := by
  let S : ℕ → ℝ := fun n ↦
    sSup ((fun t ↦ ∫ x, min ((n : ℝ) * (T n x - t) ^ 2) ((M + h) ^ 2)
        ∂(Measure.pi fun _ : Fin n ↦ P t)) ''
      Set.Icc (θ₀ - h / Real.sqrt (n : ℝ)) (θ₀ + h / Real.sqrt (n : ℝ)))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨N, hN1, hN⟩ := nat_sqrt_bound hh hδ_pos
  have hsub_ev : ∀ n ≥ N,
      Set.Icc (θ₀ - h / Real.sqrt (n : ℝ)) (θ₀ + h / Real.sqrt (n : ℝ)) ⊆ U := by
    intro n hn t ht
    have hhc_lt := hN n hn
    apply hδ
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hpt_bd : ∀ n ≥ N, ∀ t ∈
      Set.Icc (θ₀ - h / Real.sqrt (n : ℝ)) (θ₀ + h / Real.sqrt (n : ℝ)),
      ∫ x, min ((n : ℝ) * (T n x - t) ^ 2) ((M + h) ^ 2)
        ∂(Measure.pi fun _ : Fin n ↦ P t) ≤ (M + h) ^ 2 := by
    intro n hn t ht
    have hprob : IsProbabilityMeasure (P t) := (hmod.reg t (hsub_ev n hn ht)).prob.self_of_nhds
    exact (integral_clippedRisk_le (hT n) (sq_nonneg (M + h))).2
  have hbdd_ev : ∀ n ≥ N,
      BddAbove ((fun t ↦ ∫ x, min ((n : ℝ) * (T n x - t) ^ 2) ((M + h) ^ 2)
          ∂(Measure.pi fun _ : Fin n ↦ P t)) ''
        Set.Icc (θ₀ - h / Real.sqrt (n : ℝ)) (θ₀ + h / Real.sqrt (n : ℝ))) := by
    intro n hn
    refine ⟨(M + h) ^ 2, ?_⟩
    rintro y ⟨t, ht, rfl⟩
    exact hpt_bd n hn t ht
  have hS_ev_le : ∀ᶠ n in atTop, S n ≤ (M + h) ^ 2 := by
    rw [eventually_atTop]
    refine ⟨N, fun n hn ↦ csSup_le ?_ (fun y ⟨t, ht, hy⟩ ↦ hy ▸ hpt_bd n hn t ht)⟩
    refine ⟨_, θ₀, ?_, rfl⟩
    have : 0 ≤ h / Real.sqrt (n : ℝ) := by positivity
    exact ⟨by linarith, by linarith⟩
  have hcob : atTop.IsCoboundedUnder (· ≥ ·) S :=
    Filter.isCoboundedUnder_ge_of_eventually_le atTop hS_ev_le
  have hLHS_le_S : ∀ᶠ n : ℕ in atTop,
      ((∫ u in (-h)..h, raisedCosinePrior (-h) h u *
            TauCeti.fisherInformation P f (θ₀ + u / Real.sqrt (n : ℝ))) +
          Real.pi ^ 2 / h ^ 2)⁻¹ ≤ S n := by
    rw [eventually_atTop]
    refine ⟨N, fun n hn ↦ ?_⟩
    have hn_ge1 : 1 ≤ n := hN1.trans hn
    have hvt := van_trees_inequality_iid_clipped hmod hn_ge1 hh hM (hsub_ev n hn) (hT n)
    have hint := intervalIntegrable_prior_mul_clippedRisk hmod hn_ge1 hh (sq_nonneg (M + h))
      (hsub_ev n hn) (hT n)
    have hconst : IntervalIntegrable (fun u ↦ raisedCosinePrior (-h) h u * S n) volume (-h) h :=
      (continuousOn_raisedCosinePrior (by linarith : -h < h)).intervalIntegrable.mul_const _
    refine hvt.trans ?_
    calc ∫ u in (-h)..h, raisedCosinePrior (-h) h u *
          ∫ x, min ((n : ℝ) * (T n x - (θ₀ + u / Real.sqrt (n : ℝ))) ^ 2) ((M + h) ^ 2)
            ∂(Measure.pi fun _ : Fin n ↦ P (θ₀ + u / Real.sqrt (n : ℝ)))
        ≤ ∫ u in (-h)..h, raisedCosinePrior (-h) h u * S n := by
          refine intervalIntegral.integral_mono_on (by linarith) hint hconst fun u hu ↦ ?_
          refine mul_le_mul_of_nonneg_left (le_csSup (hbdd_ev n hn) ?_)
            (raisedCosinePrior_nonneg (-h) h u)
          refine ⟨θ₀ + u / Real.sqrt (n : ℝ), ?_, rfl⟩
          have hc_pos : 0 < Real.sqrt (n : ℝ) :=
            Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn_ge1))
          have hlo := (div_le_div_iff_of_pos_right hc_pos).mpr hu.1
          have hhi := (div_le_div_iff_of_pos_right hc_pos).mpr hu.2
          rw [neg_div] at hlo
          exact ⟨by linarith, by linarith⟩
      _ = S n := by
          rw [intervalIntegral.integral_mul_const,
            integral_raisedCosinePrior (by linarith : -h < h), one_mul]
  have hI0_pos : 0 < TauCeti.fisherInformation P f θ₀ :=
    (hmod.reg θ₀ (mem_of_mem_nhds hU)).fisherInformation_pos
  have hdenom_pos : 0 < TauCeti.fisherInformation P f θ₀ + Real.pi ^ 2 / h ^ 2 := by positivity
  have hLHS_tend : Tendsto
      (fun n : ℕ ↦ ((∫ u in (-h)..h, raisedCosinePrior (-h) h u *
          TauCeti.fisherInformation P f (θ₀ + u / Real.sqrt (n : ℝ))) +
        Real.pi ^ 2 / h ^ 2)⁻¹)
      atTop (𝓝 (TauCeti.fisherInformation P f θ₀ + Real.pi ^ 2 / h ^ 2)⁻¹) :=
    ((tendsto_integral_raisedCosinePrior_fisherInfo hmod hh hU).add
      tendsto_const_nhds).inv₀ hdenom_pos.ne'
  refine le_of_forall_lt_imp_le_of_dense fun b hb ↦ Filter.le_liminf_of_le hcob ?_
  filter_upwards [hLHS_tend.eventually (lt_mem_nhds hb), hLHS_le_S] with n hbn hnS
  exact hbn.le.trans hnS

/-- **Hájek–Le Cam Local Asymptotic Minimax Theorem (Clipped Scaled Risk)**
(Wasserman, §9.10–§9.12): for any `δ > 0`, `ε > 0`, and sequence of measurable estimators
`T n : (Fin n → X) → ℝ`, there exists a bounded truncation threshold `K > 0` such that eventually
for large `n`, some parameter `t ∈ [θ₀ - δ, θ₀ + δ]` suffers clipped rescaled risk at least
`I(θ₀)⁻¹ - ε`. -/
theorem hajek_leCam_local_asymptotic_minimax {X : Type*} [MeasurableSpace X]
    {P : ℝ → Measure X} {ν : Measure X} {f : ℝ → X → ℝ} {U : Set ℝ}
    (hmod : SmoothRegularModelOn P ν f U) {θ₀ δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (hU : U ∈ 𝓝 θ₀)
    {T : ∀ n, (Fin n → X) → ℝ} (hT : ∀ n, Measurable (T n)) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      ∃ t ∈ Set.Icc (θ₀ - δ) (θ₀ + δ),
        (TauCeti.fisherInformation P f θ₀)⁻¹ - ε ≤
          ∫ x, min ((n : ℝ) * (T n x - t) ^ 2) K ∂(Measure.pi fun _ : Fin n ↦ P t) := by
  have hI0_pos : 0 < TauCeti.fisherInformation P f θ₀ :=
    (hmod.reg θ₀ (mem_of_mem_nhds hU)).fisherInformation_pos
  have hlim_h : Tendsto
      (fun k : ℕ ↦ (TauCeti.fisherInformation P f θ₀ + Real.pi ^ 2 / ((k : ℝ) + 1) ^ 2)⁻¹)
      atTop (𝓝 (TauCeti.fisherInformation P f θ₀)⁻¹) := by
    have hsq : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hdiv : Tendsto (fun k : ℕ ↦ Real.pi ^ 2 / ((k : ℝ) + 1) ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hsq
    simpa using (tendsto_const_nhds.add hdiv).inv₀ (by simpa using hI0_pos.ne')
  obtain ⟨k, hk⟩ :=
    (hlim_h.eventually (lt_mem_nhds (sub_lt_self _ (half_pos hε)))).exists
  set h : ℝ := (k : ℝ) + 1
  have hh : 0 < h := by positivity
  refine ⟨(2 * h) ^ 2, by positivity, ?_⟩
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨N₁, hN1_ge, hN1⟩ := nat_sqrt_bound hh (lt_min hδ hδ₀_pos)
  have hden_pos : 0 < TauCeti.fisherInformation P f θ₀ + Real.pi ^ 2 / h ^ 2 := by positivity
  have hLHS_tend : Tendsto
      (fun n : ℕ ↦ ((∫ u in (-h)..h, raisedCosinePrior (-h) h u *
          TauCeti.fisherInformation P f (θ₀ + u / Real.sqrt (n : ℝ))) +
        Real.pi ^ 2 / h ^ 2)⁻¹)
      atTop (𝓝 (TauCeti.fisherInformation P f θ₀ + Real.pi ^ 2 / h ^ 2)⁻¹) :=
    ((tendsto_integral_raisedCosinePrior_fisherInfo hmod hh hU).add
      tendsto_const_nhds).inv₀ hden_pos.ne'
  filter_upwards [eventually_ge_atTop N₁, hLHS_tend.eventually (lt_mem_nhds hk)]
    with n hn hLHS_gt
  have hn_ge1 : 1 ≤ n := hN1_ge.trans hn
  have hhc_lt := hN1 n hn
  have hsub_n : Set.Icc (θ₀ - h / Real.sqrt (n : ℝ)) (θ₀ + h / Real.sqrt (n : ℝ)) ⊆ U := by
    intro t ht
    apply hδ₀
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hlt_d₀ : h / Real.sqrt (n : ℝ) < δ₀ := hhc_lt.trans_le (min_le_right _ _)
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hvt := van_trees_inequality_iid_clipped hmod hn_ge1 hh le_rfl hsub_n (hT n)
  have hint := intervalIntegrable_prior_mul_clippedRisk hmod hn_ge1 hh (sq_nonneg (h + h))
    hsub_n (hT n)
  have hK_eq : (h + h) ^ 2 = (2 * h) ^ 2 := by ring
  rw [hK_eq] at hvt hint
  obtain ⟨u, hu, hu_le⟩ := exists_mem_Icc_le_of_le_integral_prior hh hint
    (hLHS_gt.le.trans hvt) (half_pos hε)
  refine ⟨θ₀ + u / Real.sqrt (n : ℝ), ?_, by linarith⟩
  have hc_pos : 0 < Real.sqrt (n : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn_ge1))
  have hlo := (div_le_div_iff_of_pos_right hc_pos).mpr hu.1
  have hhi := (div_le_div_iff_of_pos_right hc_pos).mpr hu.2
  rw [neg_div] at hlo
  have hlt_d : h / Real.sqrt (n : ℝ) < δ := hhc_lt.trans_le (min_le_left _ _)
  exact ⟨by linarith, by linarith⟩

/-- **Hájek–Le Cam Local Asymptotic Minimax Theorem (Unclipped MSE Corollary)**:
under the hypotheses of `hajek_leCam_local_asymptotic_minimax`, if `T n` has finite second moment
uniformly on `[θ₀ - δ, θ₀ + δ]` eventually for large `n`, then eventually some
`t ∈ [θ₀ - δ, θ₀ + δ]` satisfies `I(θ₀)⁻¹ - ε ≤ n * E_{P_t^n}[(T n - t)²]`. -/
theorem hajek_leCam_local_asymptotic_minimax_mse {X : Type*} [MeasurableSpace X]
    {P : ℝ → Measure X} {ν : Measure X} {f : ℝ → X → ℝ} {U : Set ℝ}
    (hmod : SmoothRegularModelOn P ν f U) {θ₀ δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (hU : U ∈ 𝓝 θ₀)
    {T : ∀ n, (Fin n → X) → ℝ} (hT : ∀ n, Measurable (T n))
    (hint : ∀ᶠ n : ℕ in atTop, ∀ t ∈ Set.Icc (θ₀ - δ) (θ₀ + δ),
      Integrable (fun x ↦ (T n x - t) ^ 2) (Measure.pi fun _ : Fin n ↦ P t)) :
    ∀ᶠ n : ℕ in atTop, ∃ t ∈ Set.Icc (θ₀ - δ) (θ₀ + δ),
      (TauCeti.fisherInformation P f θ₀)⁻¹ - ε ≤
        (n : ℝ) * ∫ x, (T n x - t) ^ 2 ∂(Measure.pi fun _ : Fin n ↦ P t) := by
  obtain ⟨K, hK, hlam⟩ := hajek_leCam_local_asymptotic_minimax hmod hδ hε hU hT
  filter_upwards [hlam, hint] with n ⟨t, ht, hrisk⟩ hint_n
  refine ⟨t, ht, hrisk.trans ?_⟩
  rw [← integral_const_mul]
  refine integral_mono ?_ ((hint_n t ht).const_mul (n : ℝ)) fun x ↦ min_le_left _ _
  have hmeas : Measurable fun x ↦ min ((n : ℝ) * (T n x - t) ^ 2) K :=
    ((((hT n).sub_const t).pow_const 2).const_mul (n : ℝ)).min measurable_const
  exact ((hint_n t ht).const_mul (n : ℝ)).mono' hmeas.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by
      have hnn : 0 ≤ min ((n : ℝ) * (T n x - t) ^ 2) K :=
        le_min (mul_nonneg (Nat.cast_nonneg n) (sq_nonneg _)) hK.le
      rw [Real.norm_of_nonneg hnn]
      exact min_le_left _ _)

/-- **ARE ≤ 1 for Regular Estimators (Weak Convergence Along `θ₀ + u / √n`)**
(Wasserman, Thm 9.23 / §9.10): if `√n (T_n - (θ₀ + u / √n))` converges weakly under
`P_{θ₀ + u / √n}^n` to a fixed limit probability law `L` (uniformly over local perturbations
`u : ℝ`) with finite second moment, then `I(θ₀)⁻¹ ≤ ∫ z, z² dL(z)`. -/
theorem are_le_one_of_regular_estimator {X : Type*} [MeasurableSpace X]
    {P : ℝ → Measure X} {ν : Measure X} {f : ℝ → X → ℝ} {U : Set ℝ}
    (hmod : SmoothRegularModelOn P ν f U) {θ₀ : ℝ} (hU : U ∈ 𝓝 θ₀)
    {T : ∀ n, (Fin n → X) → ℝ} (hT : ∀ n, Measurable (T n))
    {L : ProbabilityMeasure ℝ}
    (hreg : ∀ u : ℝ, ∀ g : ℝ →ᵇ ℝ,
      Tendsto (fun n : ℕ ↦
          ∫ x, g (Real.sqrt (n : ℝ) * (T n x - (θ₀ + u / Real.sqrt (n : ℝ))))
            ∂(Measure.pi fun _ : Fin n ↦ P (θ₀ + u / Real.sqrt (n : ℝ))))
        atTop (𝓝 (∫ z, g z ∂(L : Measure ℝ))))
    (hL2 : Integrable (fun z : ℝ ↦ z ^ 2) (L : Measure ℝ)) :
    (TauCeti.fisherInformation P f θ₀)⁻¹ ≤ ∫ z, z ^ 2 ∂(L : Measure ℝ) := by
  have hI0_pos : 0 < TauCeti.fisherInformation P f θ₀ :=
    (hmod.reg θ₀ (mem_of_mem_nhds hU)).fisherInformation_pos
  have hbound_h (h : ℝ) (hh : 0 < h) :
      (TauCeti.fisherInformation P f θ₀ + Real.pi ^ 2 / h ^ 2)⁻¹ ≤
        ∫ z, z ^ 2 ∂(L : Measure ℝ) := by
    set K : ℝ := (2 * h) ^ 2
    have hK_nn : 0 ≤ K := sq_nonneg _
    let gK : ℝ →ᵇ ℝ := clippedSqBCF K hK_nn
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨N, hN1, hN⟩ := nat_sqrt_bound hh hδ_pos
    have hsub_ev : ∀ n ≥ N,
        Set.Icc (θ₀ - h / Real.sqrt (n : ℝ)) (θ₀ + h / Real.sqrt (n : ℝ)) ⊆ U := by
      intro n hn t ht
      have hhc_lt := hN n hn
      apply hδ
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    let μh : Measure ℝ := volume.restrict (Set.Ioc (-h) h)
    let F : ℕ → ℝ → ℝ := fun n u ↦ raisedCosinePrior (-h) h u *
      ∫ x, min ((n : ℝ) * (T n x - (θ₀ + u / Real.sqrt (n : ℝ))) ^ 2) K
        ∂(Measure.pi fun _ : Fin n ↦ P (θ₀ + u / Real.sqrt (n : ℝ)))
    have hF_meas : ∀ᶠ n in atTop, AEStronglyMeasurable (F n) μh := by
      rw [eventually_atTop]
      refine ⟨N, fun n hn ↦ ?_⟩
      have hint := intervalIntegrable_prior_mul_clippedRisk hmod (hN1.trans hn) hh hK_nn
        (hsub_ev n hn) (hT n)
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp
        hint).aestronglyMeasurable
    have hF_bd : ∀ᶠ n in atTop, ∀ᵐ u ∂μh, ‖F n u‖ ≤ raisedCosinePrior (-h) h u * K := by
      rw [eventually_atTop]
      refine ⟨N, fun n hn ↦ (ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun u hu ↦ ?_)⟩
      have hn_ge1 : 1 ≤ n := hN1.trans hn
      have hc_pos : 0 < Real.sqrt (n : ℝ) :=
        Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn_ge1))
      have hlo := (div_le_div_iff_of_pos_right hc_pos).mpr hu.1.le
      have hhi := (div_le_div_iff_of_pos_right hc_pos).mpr hu.2
      rw [neg_div] at hlo
      have ht_mem : θ₀ + u / Real.sqrt (n : ℝ) ∈
          Set.Icc (θ₀ - h / Real.sqrt (n : ℝ)) (θ₀ + h / Real.sqrt (n : ℝ)) :=
        ⟨by linarith, by linarith⟩
      have hprob : IsProbabilityMeasure (P (θ₀ + u / Real.sqrt (n : ℝ))) :=
        (hmod.reg _ (hsub_ev n hn ht_mem)).prob.self_of_nhds
      have hbd_in := integral_clippedRisk_le (hT n) (n := n) hK_nn
        (μ := Measure.pi fun _ : Fin n ↦ P (θ₀ + u / Real.sqrt (n : ℝ)))
        (t := θ₀ + u / Real.sqrt (n : ℝ))
      have hF_nn : 0 ≤ F n u := mul_nonneg (raisedCosinePrior_nonneg (-h) h u) hbd_in.1
      rw [Real.norm_of_nonneg hF_nn]
      exact mul_le_mul_of_nonneg_left hbd_in.2 (raisedCosinePrior_nonneg (-h) h u)
    have hbound_int : Integrable (fun u ↦ raisedCosinePrior (-h) h u * K) μh :=
      ((continuousOn_raisedCosinePrior (by linarith : -h < h)).intervalIntegrable.mul_const K
        |> (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : -h ≤ h)).mp)
    have hF_lim : ∀ᵐ u ∂μh,
        Tendsto (fun n ↦ F n u) atTop
          (𝓝 (raisedCosinePrior (-h) h u * ∫ z, gK z ∂(L : Measure ℝ))) := by
      refine .of_forall fun u ↦ tendsto_const_nhds.mul ?_
      have heq_n (n : ℕ) :
          (∫ x, min ((n : ℝ) * (T n x - (θ₀ + u / Real.sqrt (n : ℝ))) ^ 2) K
            ∂(Measure.pi fun _ : Fin n ↦ P (θ₀ + u / Real.sqrt (n : ℝ)))) =
            ∫ x, gK (Real.sqrt (n : ℝ) * (T n x - (θ₀ + u / Real.sqrt (n : ℝ))))
              ∂(Measure.pi fun _ : Fin n ↦ P (θ₀ + u / Real.sqrt (n : ℝ))) := by
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        dsimp only [gK]
        rw [clippedSqBCF_apply, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      simpa only [heq_n] using hreg u gK
    have hRHS_tend :
        Tendsto (fun n ↦ ∫ u in (-h)..h, F n u) atTop
          (𝓝 (∫ z, gK z ∂(L : Measure ℝ))) := by
      have hconv := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        (fun u ↦ raisedCosinePrior (-h) h u * K) hF_meas hF_bd hbound_int hF_lim
      have hlim_val : ∫ u, raisedCosinePrior (-h) h u * ∫ z, gK z ∂(L : Measure ℝ) ∂μh =
          ∫ z, gK z ∂(L : Measure ℝ) := by
        rw [← intervalIntegral.integral_of_le (by linarith : -h ≤ h),
          intervalIntegral.integral_mul_const, integral_raisedCosinePrior (by linarith : -h < h),
          one_mul]
      simpa only [μh, intervalIntegral.integral_of_le (by linarith : -h ≤ h), hlim_val] using hconv
    have hLHS_tend : Tendsto
        (fun n : ℕ ↦ ((∫ u in (-h)..h, raisedCosinePrior (-h) h u *
            TauCeti.fisherInformation P f (θ₀ + u / Real.sqrt (n : ℝ))) +
          Real.pi ^ 2 / h ^ 2)⁻¹)
        atTop (𝓝 (TauCeti.fisherInformation P f θ₀ + Real.pi ^ 2 / h ^ 2)⁻¹) :=
      ((tendsto_integral_raisedCosinePrior_fisherInfo hmod hh hU).add
        tendsto_const_nhds).inv₀ (by positivity)
    have hvt_ev : ∀ᶠ n : ℕ in atTop,
        ((∫ u in (-h)..h, raisedCosinePrior (-h) h u *
            TauCeti.fisherInformation P f (θ₀ + u / Real.sqrt (n : ℝ))) +
          Real.pi ^ 2 / h ^ 2)⁻¹ ≤ ∫ u in (-h)..h, F n u := by
      rw [eventually_atTop]
      refine ⟨N, fun n hn ↦ ?_⟩
      have hvt := van_trees_inequality_iid_clipped hmod (hN1.trans hn) hh le_rfl
        (hsub_ev n hn) (hT n)
      simpa only [show (h + h) ^ 2 = K by dsimp only [K]; ring] using hvt
    have hlim_le : (TauCeti.fisherInformation P f θ₀ + Real.pi ^ 2 / h ^ 2)⁻¹ ≤
        ∫ z, gK z ∂(L : Measure ℝ) :=
      le_of_tendsto_of_tendsto hLHS_tend hRHS_tend hvt_ev
    have hg_le_z2 : ∫ z, gK z ∂(L : Measure ℝ) ≤ ∫ z, z ^ 2 ∂(L : Measure ℝ) := by
      have hgK_int : Integrable (fun z ↦ gK z) (L : Measure ℝ) :=
        .of_bound gK.continuous.measurable.aestronglyMeasurable K
          (Eventually.of_forall fun z ↦ by
            have hnn : 0 ≤ gK z := le_min (sq_nonneg z) hK_nn
            rw [Real.norm_of_nonneg hnn, clippedSqBCF_apply]
            exact min_le_right _ _)
      refine integral_mono hgK_int hL2 fun z ↦ ?_
      rw [clippedSqBCF_apply]
      exact min_le_left _ _
    exact hlim_le.trans hg_le_z2
  have hlim_h : Tendsto
      (fun k : ℕ ↦ (TauCeti.fisherInformation P f θ₀ + Real.pi ^ 2 / ((k : ℝ) + 1) ^ 2)⁻¹)
      atTop (𝓝 (TauCeti.fisherInformation P f θ₀)⁻¹) := by
    have hsq : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hdiv : Tendsto (fun k : ℕ ↦ Real.pi ^ 2 / ((k : ℝ) + 1) ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hsq
    simpa using (tendsto_const_nhds.add hdiv).inv₀ (by simpa using hI0_pos.ne')
  exact le_of_tendsto hlim_h (Eventually.of_forall fun k ↦ hbound_h ((k : ℝ) + 1) (by positivity))

/-- **ARE ≤ 1 for Regular Asymptotically Normal Estimators** (Wasserman, Theorem 9.23):
if `√n (T_n - (θ₀ + u / √n)) ⇒ N(0, σ²)` under `P_{θ₀ + u / √n}^n` for every `u : ℝ` with
`σ² > 0`, then `I(θ₀)⁻¹ ≤ σ²` and `asymptoticRelativeEfficiency (I(θ₀)⁻¹) σ² ≤ 1`. -/
theorem are_le_one_of_regular_asymptotically_normal {X : Type*} [MeasurableSpace X]
    {P : ℝ → Measure X} {ν : Measure X} {f : ℝ → X → ℝ} {U : Set ℝ}
    (hmod : SmoothRegularModelOn P ν f U) {θ₀ : ℝ} (hU : U ∈ 𝓝 θ₀)
    {T : ∀ n, (Fin n → X) → ℝ} (hT : ∀ n, Measurable (T n))
    {σSq : ℝ≥0} (hσ : 0 < (σSq : ℝ))
    (hreg : ∀ u : ℝ, ∀ g : ℝ →ᵇ ℝ,
      Tendsto (fun n : ℕ ↦
          ∫ x, g (Real.sqrt (n : ℝ) * (T n x - (θ₀ + u / Real.sqrt (n : ℝ))))
            ∂(Measure.pi fun _ : Fin n ↦ P (θ₀ + u / Real.sqrt (n : ℝ))))
        atTop (𝓝 (∫ z, g z ∂(gaussianReal 0 σSq)))) :
    (TauCeti.fisherInformation P f θ₀)⁻¹ ≤ (σSq : ℝ) ∧
      asymptoticRelativeEfficiency (TauCeti.fisherInformation P f θ₀)⁻¹ (σSq : ℝ) ≤ 1 := by
  let L : ProbabilityMeasure ℝ := ⟨gaussianReal 0 σSq, inferInstance⟩
  have hL2_mem : MemLp (fun z : ℝ ↦ z) 2 (gaussianReal 0 σSq) := memLp_id_gaussianReal 2
  have hL2 : Integrable (fun z : ℝ ↦ z ^ 2) (L : Measure ℝ) := hL2_mem.integrable_sq
  have hmean : ∫ z : ℝ, z ∂(gaussianReal 0 σSq) = 0 := integral_id_gaussianReal
  have hvar : Var[fun z : ℝ ↦ z; gaussianReal 0 σSq] = (σSq : ℝ) := variance_fun_id_gaussianReal
  have hsec : ∫ z : ℝ, z ^ 2 ∂(gaussianReal 0 σSq) = (σSq : ℝ) := by
    have hv := variance_eq_integral (μ := gaussianReal 0 σSq) (X := fun z : ℝ ↦ z)
      measurable_id'.aemeasurable
    rw [hvar, hmean] at hv
    simpa using hv.symm
  have hle : (TauCeti.fisherInformation P f θ₀)⁻¹ ≤ (σSq : ℝ) := by
    rw [← hsec]
    exact are_le_one_of_regular_estimator hmod hU hT (L := L) hreg hL2
  exact ⟨hle, are_le_one_of_le hσ hle⟩

private lemma measurable_raisedCosinePrior (a b : ℝ) : Measurable (raisedCosinePrior a b) :=
  Measurable.ite measurableSet_Icc
    ((continuous_raisedCosineSqrt a b).measurable.pow_const 2) measurable_const

private lemma leCam_superefficiency_ae_Icc {X : Type*} [MeasurableSpace X]
    {P : ℝ → Measure X} {ν : Measure X} {f : ℝ → X → ℝ} {U : Set ℝ}
    (hmod : SmoothRegularModelOn P ν f U) (hU : IsOpen U)
    {T : ∀ n, (Fin n → X) → ℝ} (hT : ∀ n, Measurable (T n))
    {L : ℝ → ProbabilityMeasure ℝ}
    (hconv : ∀ t ∈ U, ∀ g : ℝ →ᵇ ℝ,
      Tendsto (fun n : ℕ ↦ ∫ x, g (Real.sqrt (n : ℝ) * (T n x - t))
          ∂(Measure.pi fun _ : Fin n ↦ P t))
        atTop (𝓝 (∫ z, g z ∂(L t : Measure ℝ))))
    {v : ℝ → ℝ} (hv : ∀ t ∈ U, ∀ K : ℝ, 0 ≤ K → ∫ z, min (z ^ 2) K ∂(L t : Measure ℝ) ≤ v t)
    {a b : ℝ} (hab : a < b) (hab_sub : Set.Icc a b ⊆ U) :
    ∀ᵐ t ∂(volume.restrict (Set.Icc a b)), (TauCeti.fisherInformation P f t)⁻¹ ≤ v t := by
  classical
  obtain ⟨δ, hδ_pos, hthick⟩ := isCompact_Icc.exists_thickening_subset_open hU hab_sub
  set δ' : ℝ := δ / 2
  have hδ'_pos : 0 < δ' := half_pos hδ_pos
  have hsub_δ' : Set.Icc (a - δ') (b + δ') ⊆ U := by
    intro t ht
    apply hthick
    refine Metric.mem_thickening_iff.mpr ⟨min b (max a t), ⟨?_, min_le_left _ _⟩, ?_⟩
    · exact le_min hab.le (le_max_left _ _)
    · rw [Real.dist_eq, abs_lt]
      rcases le_total t a with hta | hta
      · rw [max_eq_left hta, min_eq_right hab.le]
        dsimp only [δ'] at ht
        exact ⟨by linarith [ht.1], by linarith⟩
      · rcases le_total b t with hbt | hbt
        · rw [max_eq_right hta, min_eq_left hbt]
          dsimp only [δ'] at ht
          exact ⟨by linarith, by linarith [ht.2]⟩
        · rw [max_eq_right hta, min_eq_right hbt]
          exact ⟨by linarith, by linarith⟩
  have hstep (m : ℕ) : ∀ᵐ t ∂(volume.restrict (Set.Icc a b)),
      (TauCeti.fisherInformation P f t + Real.pi ^ 2 / ((m : ℝ) + 1) ^ 2)⁻¹ ≤ v t := by
    set h : ℝ := (m : ℝ) + 1
    have hh : 0 < h := by positivity
    set K : ℝ := (2 * h) ^ 2
    have hK_nn : 0 ≤ K := sq_nonneg _
    let gK : ℝ →ᵇ ℝ := clippedSqBCF K hK_nn
    let R : ℕ → ℝ → ℝ := fun n t ↦
      ∫ x, min ((n : ℝ) * (T n x - t) ^ 2) K ∂(Measure.pi fun _ : Fin n ↦ P t)
    let rK : ℝ → ℝ := fun t ↦ ∫ z, min (z ^ 2) K ∂(L t : Measure ℝ)
    have hR_meas_δ' : ∀ n : ℕ, 1 ≤ n →
        AEStronglyMeasurable (R n) (volume.restrict (Set.Icc (a - δ') (b + δ'))) := by
      intro n hn
      have hΦ_meas : Measurable (Function.uncurry
          (fun (t : ℝ) (x : Fin n → X) ↦ min ((n : ℝ) * (T n x - t) ^ 2) K)) := by
        have hdiff : Measurable fun p : ℝ × (Fin n → X) ↦ T n p.2 - p.1 :=
          ((hT n).comp measurable_snd).sub measurable_fst
        exact ((hdiff.pow_const 2).const_mul (n : ℝ)).min measurable_const
      exact aestronglyMeasurable_integral_pi_mul hmod hn hΦ_meas hsub_δ'
    have hR_meas_ab : ∀ n : ℕ, 1 ≤ n →
        AEStronglyMeasurable (R n) (volume.restrict (Set.Icc a b)) := fun n hn ↦
      (hR_meas_δ' n hn).mono_measure (Measure.restrict_mono
        (Set.Icc_subset_Icc (by linarith) (by linarith)) le_rfl)
    have hR_tend (t : ℝ) (ht : t ∈ U) : Tendsto (fun n : ℕ ↦ R n t) atTop (𝓝 (rK t)) := by
      have heq_n (n : ℕ) : R n t =
          ∫ x, gK (Real.sqrt (n : ℝ) * (T n x - t)) ∂(Measure.pi fun _ : Fin n ↦ P t) := by
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        dsimp only [gK]
        rw [clippedSqBCF_apply, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      simpa only [heq_n, rK, gK, clippedSqBCF_apply] using hconv t ht gK
    have hrK_meas : AEStronglyMeasurable rK (volume.restrict (Set.Icc a b)) := by
      refine aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ hR_meas_ab (n + 1) (by omega)) ?_
      refine (ae_restrict_iff' measurableSet_Icc).mpr (.of_forall fun t ht ↦ ?_)
      exact (hR_tend t (hab_sub ht)).comp (tendsto_add_atTop_nat 1)
    have hrK_bd : ∀ t ∈ Set.Icc a b, 0 ≤ rK t ∧ rK t ≤ K := fun t _ ↦ by
      have hnn : 0 ≤ rK t := integral_nonneg fun z ↦ le_min (sq_nonneg z) hK_nn
      have hle : rK t ≤ K := by
        have hle_norm : ‖rK t‖ ≤ K * (L t : Measure ℝ).real Set.univ :=
          norm_integral_le_of_norm_le_const (Eventually.of_forall fun z ↦ by
            rw [Real.norm_of_nonneg (le_min (sq_nonneg z) hK_nn)]
            exact min_le_right _ _)
        rw [probReal_univ, mul_one, Real.norm_of_nonneg hnn] at hle_norm
        exact hle_norm
      exact ⟨hnn, hle⟩
    have hrK_int : IntervalIntegrable rK volume a b := by
      have hdom : IntegrableOn (fun _ : ℝ ↦ K) (Set.Icc a b) volume :=
        integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
      refine (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr ?_
      refine hdom.mono' hrK_meas ((ae_restrict_iff' measurableSet_Icc).mpr
        (.of_forall fun t ht ↦ ?_))
      rw [Real.norm_of_nonneg (hrK_bd t ht).1]
      exact (hrK_bd t ht).2
    have hI_inv_int : IntervalIntegrable
        (fun t ↦ (TauCeti.fisherInformation P f t + Real.pi ^ 2 / h ^ 2)⁻¹) volume a b := by
      have hcont : ContinuousOn
          (fun t ↦ (TauCeti.fisherInformation P f t + Real.pi ^ 2 / h ^ 2)⁻¹) (Set.uIcc a b) := by
        rw [Set.uIcc_of_le hab.le]
        refine ((hmod.continuousOn_fisherInfo.mono hab_sub).add
          continuousOn_const).inv₀ fun t _ ↦ ?_
        have hnn := TauCeti.fisherInformation_nonneg P f t
        exact (add_pos_of_nonneg_of_pos hnn
          (div_pos (sq_pos_of_pos Real.pi_pos) (sq_pos_of_pos hh))).ne'
      exact hcont.intervalIntegrable
    have hint_xy : ∀ x y : ℝ, a ≤ x → x < y → y ≤ b →
        ∫ t in x..y, (TauCeti.fisherInformation P f t + Real.pi ^ 2 / h ^ 2)⁻¹ ≤
          ∫ t in x..y, rK t := by
      intro x y hax hxy hyb
      obtain ⟨N, hN1, hN⟩ := nat_sqrt_bound hh hδ'_pos
      let I_ext : ℝ → ℝ :=
        (Set.Icc (a - δ') (b + δ')).piecewise (TauCeti.fisherInformation P f) 0
      have hI_ext_meas : Measurable I_ext :=
        (hmod.continuousOn_fisherInfo.mono hsub_δ').measurable_piecewise
          continuousOn_const measurableSet_Icc
      let μxy : Measure ℝ := volume.restrict (Set.Ioc x y)
      let μh : Measure ℝ := volume.restrict (Set.Ioc (-h) h)
      let prodμ : Measure (ℝ × ℝ) := μxy.prod μh
      have hLHS_int_le : ∀ n ≥ N,
          ∫ θ₀ in x..y,
            ((∫ u in (-h)..h, raisedCosinePrior (-h) h u *
                I_ext (θ₀ + u / Real.sqrt (n : ℝ))) +
              Real.pi ^ 2 / h ^ 2)⁻¹ ≤
            (∫ t in x..y, R n t) + 2 * K * (h / Real.sqrt (n : ℝ)) := by
        intro n hn
        have hn_ge1 : 1 ≤ n := hN1.trans hn
        set c : ℝ := Real.sqrt (n : ℝ)
        have hc_pos : 0 < c :=
          Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn_ge1))
        have hhc_lt : h / c < δ' := hN n hn
        let R_ext : ℝ → ℝ := Set.indicator (Set.Icc (a - δ') (b + δ')) (R n)
        have hR_ext_meas : AEStronglyMeasurable R_ext volume :=
          (aestronglyMeasurable_indicator_iff measurableSet_Icc).mpr (hR_meas_δ' n hn_ge1)
        have hR_ext_bd (t : ℝ) : |R_ext t| ≤ K := by
          dsimp only [R_ext]
          by_cases ht : t ∈ Set.Icc (a - δ') (b + δ')
          · rw [Set.indicator_of_mem ht]
            have hprob : IsProbabilityMeasure (P t) :=
              (hmod.reg t (hsub_δ' ht)).prob.self_of_nhds
            have hbd := integral_clippedRisk_le (hT n) (n := n) hK_nn
              (μ := Measure.pi fun _ : Fin n ↦ P t) (t := t)
            rw [abs_of_nonneg hbd.1]
            exact hbd.2
          · rw [Set.indicator_of_notMem ht, abs_zero]
            exact hK_nn
        have hR_ext_ii (p q : ℝ) : IntervalIntegrable R_ext volume p q := by
          rw [intervalIntegrable_iff]
          have : IsFiniteMeasure (volume.restrict (Set.uIoc p q)) := ⟨by simp⟩
          exact Integrable.of_bound hR_ext_meas.restrict K
            (Eventually.of_forall fun t ↦ by simpa [Real.norm_eq_abs] using hR_ext_bd t)
        let F_n : ℝ × ℝ → ℝ := fun p ↦ raisedCosinePrior (-h) h p.2 * R_ext (p.1 + p.2 / c)
        have hqmp := quasiMeasurePreserving_add_div (a := x) (b := y) (c := -h) (d := h) (s := c)
        have hF_meas : AEStronglyMeasurable F_n prodμ :=
          ((measurable_raisedCosinePrior (-h) h).comp measurable_snd).aestronglyMeasurable.mul
            (hR_ext_meas.comp_quasiMeasurePreserving hqmp)
        have hF_bd : ∀ p : ℝ × ℝ, ‖F_n p‖ ≤ (2 / (h - -h)) * K := fun p ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (raisedCosinePrior_nonneg (-h) h p.2)]
          have hden : 0 < h - -h := by linarith
          exact mul_le_mul (raisedCosinePrior_le (by linarith : -h < h) p.2)
            (hR_ext_bd _) (abs_nonneg _) (by positivity)
        have hF_int : Integrable F_n prodμ :=
          Integrable.of_bound hF_meas _ (Eventually.of_forall hF_bd)
        have hF_fib (θ₀ : ℝ) :
            (∫ u, F_n (θ₀, u) ∂μh) =
              ∫ u in (-h)..h, raisedCosinePrior (-h) h u * R_ext (θ₀ + u / c) := by
          dsimp only [μh, F_n]
          rw [← intervalIntegral.integral_of_le (by linarith : -h ≤ h)]
        have hF_fubini :
            (∫ θ₀ in x..y, ∫ u in (-h)..h, raisedCosinePrior (-h) h u * R_ext (θ₀ + u / c)) =
              ∫ u in (-h)..h, raisedCosinePrior (-h) h u *
                ∫ t in (x + u / c)..(y + u / c), R_ext t := by
          rw [intervalIntegral.integral_of_le hxy.le]
          calc ∫ θ₀ in Set.Ioc x y, ∫ u in (-h)..h, raisedCosinePrior (-h) h u * R_ext (θ₀ + u / c)
              = ∫ θ₀ in Set.Ioc x y, ∫ u, F_n (θ₀, u) ∂μh := by
                refine integral_congr_ae (.of_forall fun θ₀ ↦ (hF_fib θ₀).symm)
            _ = ∫ p, F_n p ∂prodμ := (integral_prod _ hF_int).symm
            _ = ∫ u, ∫ θ₀, F_n (θ₀, u) ∂μxy ∂μh := integral_prod_symm _ hF_int
            _ = ∫ u in (-h)..h, raisedCosinePrior (-h) h u *
                  ∫ t in (x + u / c)..(y + u / c), R_ext t := by
                dsimp only [μh]
                rw [← intervalIntegral.integral_of_le (by linarith : -h ≤ h)]
                refine intervalIntegral.integral_congr fun u _ ↦ ?_
                dsimp only [F_n, μxy]
                rw [integral_const_mul, ← intervalIntegral.integral_of_le hxy.le,
                  intervalIntegral.integral_comp_add_right (f := R_ext) (u / c)]
        have hshift_le : ∀ u ∈ Set.Icc (-h) h,
            ∫ t in (x + u / c)..(y + u / c), R_ext t ≤
              (∫ t in x..y, R_ext t) + 2 * K * (h / c) := by
          intro u hu
          set d : ℝ := u / c
          have hd_abs : |d| ≤ h / c := by
            dsimp only [d]
            rw [abs_div, abs_of_pos hc_pos]
            exact div_le_div_of_nonneg_right (abs_le.mpr hu) hc_pos.le
          have h1 : (∫ t in (x + d)..(y + d), R_ext t) =
              (∫ t in (x + d)..x, R_ext t) + (∫ t in x..y, R_ext t) +
                (∫ t in y..(y + d), R_ext t) := by
            have ha := intervalIntegral.integral_add_adjacent_intervals
              (hR_ext_ii (x + d) x) (hR_ext_ii x y)
            have hb := intervalIntegral.integral_add_adjacent_intervals
              (hR_ext_ii (x + d) y) (hR_ext_ii y (y + d))
            linarith
          have hb1 : |∫ t in (x + d)..x, R_ext t| ≤ K * (h / c) := by
            have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
              (a := x + d) (b := x) (f := R_ext) (C := K)
              fun t _ ↦ by simpa [Real.norm_eq_abs] using hR_ext_bd t
            rw [Real.norm_eq_abs] at hnorm
            have heq_len : |x - (x + d)| = |d| := by rw [sub_add_cancel_left, abs_neg]
            rw [heq_len] at hnorm
            exact hnorm.trans (mul_le_mul_of_nonneg_left hd_abs hK_nn)
          have hb2 : |∫ t in y..(y + d), R_ext t| ≤ K * (h / c) := by
            have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
              (a := y) (b := y + d) (f := R_ext) (C := K)
              fun t _ ↦ by simpa [Real.norm_eq_abs] using hR_ext_bd t
            rw [Real.norm_eq_abs] at hnorm
            have heq_len : |y + d - y| = |d| := by ring_nf
            rw [heq_len] at hnorm
            exact hnorm.trans (mul_le_mul_of_nonneg_left hd_abs hK_nn)
          have hle1 := le_abs_self (∫ t in (x + d)..x, R_ext t) |>.trans hb1
          have hle2 := le_abs_self (∫ t in y..(y + d), R_ext t) |>.trans hb2
          linarith
        have hLHS_pointwise : ∀ θ₀ ∈ Set.Icc x y,
            ((∫ u in (-h)..h, raisedCosinePrior (-h) h u * I_ext (θ₀ + u / c)) +
                Real.pi ^ 2 / h ^ 2)⁻¹ ≤
              ∫ u in (-h)..h, raisedCosinePrior (-h) h u * R_ext (θ₀ + u / c) := by
          intro θ₀ hθ₀
          have hsub_θ : Set.Icc (θ₀ - h / c) (θ₀ + h / c) ⊆ U := by
            intro t ht
            exact hsub_δ' ⟨by linarith [hθ₀.1, ht.1], by linarith [hθ₀.2, ht.2]⟩
          have hvt := van_trees_inequality_iid_clipped hmod hn_ge1 hh le_rfl hsub_θ (hT n)
          have hmem_u : ∀ u ∈ Set.uIcc (-h) h, θ₀ + u / c ∈ Set.Icc (a - δ') (b + δ') := by
            intro u hu
            rw [Set.uIcc_of_le (by linarith : -h ≤ h)] at hu
            have hlo := (div_le_div_iff_of_pos_right hc_pos).mpr hu.1
            have hhi := (div_le_div_iff_of_pos_right hc_pos).mpr hu.2
            rw [neg_div] at hlo
            exact ⟨by linarith [hθ₀.1], by linarith [hθ₀.2]⟩
          have hI_congr :
              ∫ u in (-h)..h, raisedCosinePrior (-h) h u * I_ext (θ₀ + u / c) =
                ∫ u in (-h)..h, raisedCosinePrior (-h) h u *
                  TauCeti.fisherInformation P f (θ₀ + u / c) := by
            refine intervalIntegral.integral_congr fun u hu ↦ ?_
            dsimp only [I_ext]
            rw [Set.piecewise_eq_of_mem _ _ _ (hmem_u u hu)]
          have hR_congr :
              ∫ u in (-h)..h, raisedCosinePrior (-h) h u * R_ext (θ₀ + u / c) =
                ∫ u in (-h)..h, raisedCosinePrior (-h) h u * R n (θ₀ + u / c) := by
            refine intervalIntegral.integral_congr fun u hu ↦ ?_
            dsimp only [R_ext]
            rw [Set.indicator_of_mem (hmem_u u hu)]
          rw [hI_congr, hR_congr]
          simpa only [show (h + h) ^ 2 = K by dsimp only [K]; ring] using hvt
        have hint_lhs : IntervalIntegrable
            (fun θ₀ ↦ ((∫ u in (-h)..h, raisedCosinePrior (-h) h u * I_ext (θ₀ + u / c)) +
              Real.pi ^ 2 / h ^ 2)⁻¹) volume x y := by
          have hI_comp : Measurable (fun p : ℝ × ℝ ↦ I_ext (p.1 + p.2 / c)) :=
            hI_ext_meas.comp (measurable_fst.add (measurable_snd.div_const c))
          have hsm : StronglyMeasurable
              (fun p : ℝ × ℝ ↦ raisedCosinePrior (-h) h p.2 * I_ext (p.1 + p.2 / c)) :=
            (((measurable_raisedCosinePrior (-h) h).comp measurable_snd).mul
              hI_comp).stronglyMeasurable
          have h1 : StronglyMeasurable
              (fun θ₀ ↦ ∫ u, raisedCosinePrior (-h) h u * I_ext (θ₀ + u / c) ∂μh) :=
            hsm.integral_prod_right'
          have hmeas_lhs : Measurable
              (fun θ₀ ↦ ((∫ u in (-h)..h, raisedCosinePrior (-h) h u * I_ext (θ₀ + u / c)) +
                Real.pi ^ 2 / h ^ 2)⁻¹) := by
            have heq_pt (θ₀ : ℝ) :
                (∫ u in (-h)..h, raisedCosinePrior (-h) h u * I_ext (θ₀ + u / c)) =
                  ∫ u, raisedCosinePrior (-h) h u * I_ext (θ₀ + u / c) ∂μh := by
              dsimp only [μh]
              rw [intervalIntegral.integral_of_le (by linarith)]
            simp_rw [heq_pt]
            exact (h1.measurable.add_const (Real.pi ^ 2 / h ^ 2)).inv
          have hbd_lhs (θ₀ : ℝ) :
              ‖((∫ u in (-h)..h, raisedCosinePrior (-h) h u * I_ext (θ₀ + u / c)) +
                Real.pi ^ 2 / h ^ 2)⁻¹‖ ≤ h ^ 2 / Real.pi ^ 2 := by
            have hI_nn : ∀ u : ℝ, 0 ≤ raisedCosinePrior (-h) h u * I_ext (θ₀ + u / c) := fun u ↦ by
              refine mul_nonneg (raisedCosinePrior_nonneg (-h) h u) ?_
              dsimp only [I_ext]
              by_cases hu : θ₀ + u / c ∈ Set.Icc (a - δ') (b + δ')
              · rw [Set.piecewise_eq_of_mem _ _ _ hu]
                exact TauCeti.fisherInformation_nonneg P f _
              · rw [Set.piecewise_eq_of_notMem _ _ _ hu]
                exact le_rfl
            have hint_pos : 0 ≤ ∫ u in (-h)..h,
                raisedCosinePrior (-h) h u * I_ext (θ₀ + u / c) :=
              intervalIntegral.integral_nonneg (by linarith) fun u _ ↦ hI_nn u
            have hden : Real.pi ^ 2 / h ^ 2 ≤
                (∫ u in (-h)..h, raisedCosinePrior (-h) h u * I_ext (θ₀ + u / c)) +
                  Real.pi ^ 2 / h ^ 2 := by linarith
            have hpi_pos : 0 < Real.pi ^ 2 / h ^ 2 := by positivity
            rw [Real.norm_of_nonneg (inv_nonneg.mpr (hpi_pos.le.trans hden))]
            calc ((∫ u in (-h)..h, raisedCosinePrior (-h) h u * I_ext (θ₀ + u / c)) +
                  Real.pi ^ 2 / h ^ 2)⁻¹
                ≤ (Real.pi ^ 2 / h ^ 2)⁻¹ := inv_anti₀ hpi_pos hden
              _ = h ^ 2 / Real.pi ^ 2 := by field_simp
          rw [intervalIntegrable_iff]
          have : IsFiniteMeasure (volume.restrict (Set.uIoc x y)) := ⟨by simp⟩
          exact Integrable.of_bound hmeas_lhs.aestronglyMeasurable _ (Eventually.of_forall hbd_lhs)
        have hint_rhs_fib : IntervalIntegrable
            (fun θ₀ ↦ ∫ u in (-h)..h, raisedCosinePrior (-h) h u * R_ext (θ₀ + u / c))
            volume x y := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hxy.le]
          have heq_fib :
              (fun θ₀ ↦ ∫ u in (-h)..h, raisedCosinePrior (-h) h u * R_ext (θ₀ + u / c)) =
                fun θ₀ ↦ ∫ u, F_n (θ₀, u) ∂μh := funext fun θ₀ ↦ (hF_fib θ₀).symm
          rw [heq_fib]
          exact hF_int.integral_prod_left
        have hint_u_shift : IntervalIntegrable
            (fun u ↦ raisedCosinePrior (-h) h u * ∫ t in (x + u / c)..(y + u / c), R_ext t)
            volume (-h) h := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
          have heq_u :
              (fun u ↦ raisedCosinePrior (-h) h u * ∫ t in (x + u / c)..(y + u / c), R_ext t) =
                fun u ↦ ∫ θ₀, F_n (θ₀, u) ∂μxy := by
            ext u
            dsimp only [F_n, μxy]
            rw [integral_const_mul, ← intervalIntegral.integral_of_le hxy.le,
              intervalIntegral.integral_comp_add_right (f := R_ext) (u / c)]
          rw [heq_u]
          exact hF_int.integral_prod_right
        have hint_const_u : IntervalIntegrable
            (fun u ↦ raisedCosinePrior (-h) h u * ((∫ t in x..y, R_ext t) + 2 * K * (h / c)))
            volume (-h) h :=
          (continuousOn_raisedCosinePrior (by linarith : -h < h)).intervalIntegrable.mul_const _
        have hR_eq_xy : ∫ t in x..y, R_ext t = ∫ t in x..y, R n t := by
          refine intervalIntegral.integral_congr fun t ht ↦ ?_
          rw [Set.uIcc_of_le hxy.le] at ht
          dsimp only [R_ext]
          exact Set.indicator_of_mem (show t ∈ Set.Icc (a - δ') (b + δ') from
            ⟨by linarith [hax, ht.1], by linarith [hyb, ht.2]⟩) _
        calc ∫ θ₀ in x..y,
              ((∫ u in (-h)..h, raisedCosinePrior (-h) h u * I_ext (θ₀ + u / c)) +
                Real.pi ^ 2 / h ^ 2)⁻¹
            ≤ ∫ θ₀ in x..y, ∫ u in (-h)..h, raisedCosinePrior (-h) h u * R_ext (θ₀ + u / c) :=
              intervalIntegral.integral_mono_on hxy.le hint_lhs hint_rhs_fib hLHS_pointwise
          _ = ∫ u in (-h)..h, raisedCosinePrior (-h) h u *
                ∫ t in (x + u / c)..(y + u / c), R_ext t := hF_fubini
          _ ≤ ∫ u in (-h)..h, raisedCosinePrior (-h) h u *
                ((∫ t in x..y, R_ext t) + 2 * K * (h / c)) := by
              refine intervalIntegral.integral_mono_on (by linarith) hint_u_shift hint_const_u
                fun u hu ↦ ?_
              exact mul_le_mul_of_nonneg_left (hshift_le u hu) (raisedCosinePrior_nonneg (-h) h u)
          _ = (∫ t in x..y, R n t) + 2 * K * (h / c) := by
              rw [intervalIntegral.integral_mul_const,
                integral_raisedCosinePrior (by linarith : -h < h), one_mul, hR_eq_xy]
      let L_seq : ℕ → ℝ → ℝ := fun n θ₀ ↦
        ((∫ u in (-h)..h, raisedCosinePrior (-h) h u * I_ext (θ₀ + u / Real.sqrt (n : ℝ))) +
          Real.pi ^ 2 / h ^ 2)⁻¹
      have hL_meas : ∀ᶠ n in atTop, AEStronglyMeasurable (L_seq n) μxy := by
        rw [eventually_atTop]
        refine ⟨N, fun n hn ↦ ?_⟩
        set c : ℝ := Real.sqrt (n : ℝ)
        have hI_comp : Measurable (fun p : ℝ × ℝ ↦ I_ext (p.1 + p.2 / c)) :=
          hI_ext_meas.comp (measurable_fst.add (measurable_snd.div_const c))
        have hsm : StronglyMeasurable
            (fun p : ℝ × ℝ ↦ raisedCosinePrior (-h) h p.2 * I_ext (p.1 + p.2 / c)) :=
          (((measurable_raisedCosinePrior (-h) h).comp measurable_snd).mul
            hI_comp).stronglyMeasurable
        have h1 : StronglyMeasurable
            (fun θ₀ ↦ ∫ u, raisedCosinePrior (-h) h u * I_ext (θ₀ + u / c) ∂μh) :=
          hsm.integral_prod_right'
        have heq_pt (θ₀ : ℝ) :
            (∫ u in (-h)..h, raisedCosinePrior (-h) h u * I_ext (θ₀ + u / c)) =
              ∫ u, raisedCosinePrior (-h) h u * I_ext (θ₀ + u / c) ∂μh := by
          dsimp only [μh]
          rw [intervalIntegral.integral_of_le (by linarith)]
        change AEStronglyMeasurable (fun θ₀ ↦
          ((∫ u in (-h)..h, raisedCosinePrior (-h) h u * I_ext (θ₀ + u / c)) +
            Real.pi ^ 2 / h ^ 2)⁻¹) μxy
        simp_rw [heq_pt]
        exact (h1.measurable.add_const (Real.pi ^ 2 / h ^ 2)).inv.aestronglyMeasurable
      have hL_bd : ∀ᶠ n in atTop, ∀ᵐ θ₀ ∂μxy, ‖L_seq n θ₀‖ ≤ h ^ 2 / Real.pi ^ 2 := by
        refine Eventually.of_forall fun n ↦ Eventually.of_forall fun θ₀ ↦ ?_
        have hI_nn : ∀ u : ℝ,
            0 ≤ raisedCosinePrior (-h) h u * I_ext (θ₀ + u / Real.sqrt (n : ℝ)) := fun u ↦ by
          refine mul_nonneg (raisedCosinePrior_nonneg (-h) h u) ?_
          dsimp only [I_ext]
          by_cases hu : θ₀ + u / Real.sqrt (n : ℝ) ∈ Set.Icc (a - δ') (b + δ')
          · rw [Set.piecewise_eq_of_mem _ _ _ hu]
            exact TauCeti.fisherInformation_nonneg P f _
          · rw [Set.piecewise_eq_of_notMem _ _ _ hu]
            exact le_rfl
        have hint_pos : 0 ≤ ∫ u in (-h)..h,
            raisedCosinePrior (-h) h u * I_ext (θ₀ + u / Real.sqrt (n : ℝ)) :=
          intervalIntegral.integral_nonneg (by linarith) fun u _ ↦ hI_nn u
        have hpi_pos : 0 < Real.pi ^ 2 / h ^ 2 := by positivity
        have hden : Real.pi ^ 2 / h ^ 2 ≤
            (∫ u in (-h)..h, raisedCosinePrior (-h) h u * I_ext (θ₀ + u / Real.sqrt (n : ℝ))) +
              Real.pi ^ 2 / h ^ 2 := by linarith
        change ‖((∫ u in (-h)..h, raisedCosinePrior (-h) h u *
            I_ext (θ₀ + u / Real.sqrt (n : ℝ))) + Real.pi ^ 2 / h ^ 2)⁻¹‖ ≤ h ^ 2 / Real.pi ^ 2
        rw [Real.norm_of_nonneg (inv_nonneg.mpr (hpi_pos.le.trans hden))]
        calc ((∫ u in (-h)..h, raisedCosinePrior (-h) h u * I_ext (θ₀ + u / Real.sqrt (n : ℝ))) +
              Real.pi ^ 2 / h ^ 2)⁻¹
            ≤ (Real.pi ^ 2 / h ^ 2)⁻¹ := inv_anti₀ hpi_pos hden
          _ = h ^ 2 / Real.pi ^ 2 := by field_simp
      have hL_bound_int : Integrable (fun _ : ℝ ↦ h ^ 2 / Real.pi ^ 2) μxy := by
        dsimp only [μxy]
        exact integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
      have hL_lim : ∀ᵐ θ₀ ∂μxy, Tendsto (fun n ↦ L_seq n θ₀) atTop
          (𝓝 (TauCeti.fisherInformation P f θ₀ + Real.pi ^ 2 / h ^ 2)⁻¹) := by
        refine (ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun θ₀ hθ₀ ↦ ?_)
        have hθ₀_U : U ∈ 𝓝 θ₀ :=
          hU.mem_nhds (hab_sub ⟨hax.trans hθ₀.1.le, hθ₀.2.trans hyb⟩)
        have hden_pos : 0 < TauCeti.fisherInformation P f θ₀ + Real.pi ^ 2 / h ^ 2 := by
          have := TauCeti.fisherInformation_nonneg P f θ₀
          positivity
        have hbase := ((tendsto_integral_raisedCosinePrior_fisherInfo hmod hh hθ₀_U).add
          tendsto_const_nhds).inv₀ hden_pos.ne'
        refine hbase.congr' ?_
        rw [Filter.EventuallyEq, eventually_atTop]
        refine ⟨N, fun n hn ↦ ?_⟩
        have hhc_lt := hN n hn
        have hn_ge1 : 1 ≤ n := hN1.trans hn
        have hc_pos : 0 < Real.sqrt (n : ℝ) :=
          Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn_ge1))
        dsimp only [L_seq]
        congr 2
        refine intervalIntegral.integral_congr fun u hu ↦ ?_
        rw [Set.uIcc_of_le (by linarith : -h ≤ h)] at hu
        have hlo := (div_le_div_iff_of_pos_right hc_pos).mpr hu.1
        have hhi := (div_le_div_iff_of_pos_right hc_pos).mpr hu.2
        rw [neg_div] at hlo
        have hmem : θ₀ + u / Real.sqrt (n : ℝ) ∈ Set.Icc (a - δ') (b + δ') :=
          ⟨by linarith [hax, hθ₀.1], by linarith [hyb, hθ₀.2]⟩
        dsimp only [I_ext]
        rw [Set.piecewise_eq_of_mem _ _ _ hmem]
      have hLHS_tend :
          Tendsto (fun n ↦ ∫ θ₀ in x..y, L_seq n θ₀) atTop
            (𝓝 (∫ θ₀ in x..y, (TauCeti.fisherInformation P f θ₀ + Real.pi ^ 2 / h ^ 2)⁻¹)) := by
        simpa only [intervalIntegral.integral_of_le hxy.le] using
          MeasureTheory.tendsto_integral_filter_of_dominated_convergence
            (fun _ ↦ h ^ 2 / Real.pi ^ 2) hL_meas hL_bd hL_bound_int hL_lim
      have hR_meas_xy : ∀ᶠ n in atTop, AEStronglyMeasurable (R n) μxy := by
        rw [eventually_atTop]
        refine ⟨N, fun n hn ↦ (hR_meas_ab n (hN1.trans hn)).mono_measure
          (Measure.restrict_mono (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc hax hyb))
            le_rfl)⟩
      have hR_bd_xy : ∀ᶠ n in atTop, ∀ᵐ t ∂μxy, ‖R n t‖ ≤ K := by
        rw [eventually_atTop]
        refine ⟨N, fun n hn ↦ (ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun t ht ↦ ?_)⟩
        have ht_U : t ∈ U := hab_sub ⟨hax.trans ht.1.le, ht.2.trans hyb⟩
        have hprob : IsProbabilityMeasure (P t) := (hmod.reg t ht_U).prob.self_of_nhds
        have hbd := integral_clippedRisk_le (hT n) (n := n) hK_nn
          (μ := Measure.pi fun _ : Fin n ↦ P t) (t := t)
        rw [Real.norm_of_nonneg hbd.1]
        exact hbd.2
      have hR_bound_int : Integrable (fun _ : ℝ ↦ K) μxy := by
        dsimp only [μxy]
        exact integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
      have hR_lim_xy : ∀ᵐ t ∂μxy, Tendsto (fun n ↦ R n t) atTop (𝓝 (rK t)) :=
        (ae_restrict_iff' measurableSet_Ioc).mpr
          (.of_forall fun t ht ↦ hR_tend t (hab_sub ⟨hax.trans ht.1.le, ht.2.trans hyb⟩))
      have hRHS_base : Tendsto (fun n ↦ ∫ t in x..y, R n t) atTop (𝓝 (∫ t in x..y, rK t)) := by
        simpa only [intervalIntegral.integral_of_le hxy.le] using
          MeasureTheory.tendsto_integral_filter_of_dominated_convergence
            (fun _ ↦ K) hR_meas_xy hR_bd_xy hR_bound_int hR_lim_xy
      have hsqrt_inv : Tendsto (fun n : ℕ ↦ 2 * K * (h / Real.sqrt (n : ℝ))) atTop (𝓝 0) := by
        have hdiv : Tendsto (fun n : ℕ ↦ h / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
          rw [Metric.tendsto_atTop]
          intro ε hε
          obtain ⟨M₀, _, hM₀⟩ := nat_sqrt_bound hh hε
          refine ⟨M₀, fun n hn ↦ ?_⟩
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hh.le (Real.sqrt_nonneg _))]
          exact hM₀ n hn
        simpa using tendsto_const_nhds.mul hdiv
      have hRHS_tend :
          Tendsto (fun n ↦ (∫ t in x..y, R n t) + 2 * K * (h / Real.sqrt (n : ℝ)))
            atTop (𝓝 (∫ t in x..y, rK t)) := by
        simpa using hRHS_base.add hsqrt_inv
      exact le_of_tendsto_of_tendsto hLHS_tend hRHS_tend (eventually_atTop.mpr ⟨N, hLHS_int_le⟩)
    let gm : ℝ → ℝ := fun t ↦
      rK t - (TauCeti.fisherInformation P f t + Real.pi ^ 2 / h ^ 2)⁻¹
    have hgm_ii : IntervalIntegrable gm volume a b := hrK_int.sub hI_inv_int
    have hgm_nonneg : ∀ x y : ℝ, a ≤ x → x ≤ y → y ≤ b → 0 ≤ ∫ t in x..y, gm t := by
      intro x y hax hxy hyb
      rcases eq_or_lt_of_le hxy with rfl | hlt
      · simp
      · have hle := hint_xy x y hax hlt hyb
        have hsub_set : Set.uIcc x y ⊆ Set.uIcc a b := by
          rw [Set.uIcc_of_le hlt.le, Set.uIcc_of_le hab.le]
          exact Set.Icc_subset_Icc hax hyb
        have hsub_ii : ∫ t in x..y, gm t =
            (∫ t in x..y, rK t) -
              ∫ t in x..y, (TauCeti.fisherInformation P f t + Real.pi ^ 2 / h ^ 2)⁻¹ :=
          intervalIntegral.integral_sub (hrK_int.mono_set hsub_set) (hI_inv_int.mono_set hsub_set)
        linarith
    have hae_deriv := hgm_ii.ae_hasDerivAt_integral
    have hae_ioo : ∀ᵐ t ∂(volume.restrict (Set.Icc a b)), t ∈ Set.Ioo a b := by
      have ht_icc : ∀ᵐ t ∂(volume.restrict (Set.Icc a b)), t ∈ Set.Icc a b :=
        ae_restrict_mem measurableSet_Icc
      have ht_a : ∀ᵐ t ∂(volume.restrict (Set.Icc a b)), t ≠ a :=
        ae_restrict_of_ae (ae_iff.mpr (by simp))
      have ht_b : ∀ᵐ t ∂(volume.restrict (Set.Icc a b)), t ≠ b :=
        ae_restrict_of_ae (ae_iff.mpr (by simp))
      filter_upwards [ht_icc, ht_a, ht_b] with t ht hna hnb
      exact ⟨lt_of_le_of_ne ht.1 hna.symm, lt_of_le_of_ne ht.2 hnb⟩
    filter_upwards [ae_restrict_of_ae hae_deriv, hae_ioo] with t hderiv ht_oo
    have ht_cc : t ∈ Set.Icc a b := Set.Ioo_subset_Icc_self ht_oo
    have ha_mem : a ∈ Set.uIcc a b := Set.left_mem_uIcc
    have ht_uicc : t ∈ Set.uIcc a b := (Set.uIcc_of_le hab.le).symm ▸ ht_cc
    have hD : HasDerivAt (fun x ↦ ∫ s in a..x, gm s) (gm t) t := hderiv ht_uicc a ha_mem
    have hslope := hD.tendsto_slope_zero_right
    have hslope_nn : ∀ᶠ s in 𝓝[>] (0 : ℝ),
        0 ≤ s⁻¹ • ((∫ u in a..(t + s), gm u) - ∫ u in a..t, gm u) := by
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr ht_oo.2)] with s hs
      have hts_le : t + s ≤ b := by linarith [hs.2]
      have hsub1 : Set.uIcc a t ⊆ Set.uIcc a b := by
        rw [Set.uIcc_of_le ht_cc.1, Set.uIcc_of_le hab.le]
        exact Set.Icc_subset_Icc le_rfl ht_cc.2
      have hsub2 : Set.uIcc t (t + s) ⊆ Set.uIcc a b := by
        rw [Set.uIcc_of_le (by linarith [hs.1]), Set.uIcc_of_le hab.le]
        exact Set.Icc_subset_Icc ht_cc.1 hts_le
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hgm_ii.mono_set hsub1) (hgm_ii.mono_set hsub2)
      have hdiff : (∫ u in a..(t + s), gm u) - ∫ u in a..t, gm u = ∫ u in t..(t + s), gm u := by
        linarith
      rw [hdiff, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr hs.1.le) (hgm_nonneg t (t + s) ht_cc.1 (by linarith [hs.1])
        hts_le)
    have hgm_nn : 0 ≤ gm t := ge_of_tendsto hslope hslope_nn
    have hrk_le : (TauCeti.fisherInformation P f t + Real.pi ^ 2 / h ^ 2)⁻¹ ≤ rK t := by
      dsimp only [gm] at hgm_nn
      linarith
    exact hrk_le.trans (hv t (hab_sub ht_cc) K hK_nn)
  filter_upwards [ae_all_iff.mpr hstep] with t ht_m
  have hI_nn : 0 ≤ TauCeti.fisherInformation P f t := TauCeti.fisherInformation_nonneg P f t
  by_cases hI0 : TauCeti.fisherInformation P f t = 0
  · have hpi_inv : ∀ m : ℕ, ((m : ℝ) + 1) ^ 2 / Real.pi ^ 2 ≤ v t := fun m ↦ by
      have h := ht_m m
      rw [hI0, zero_add] at h
      calc ((m : ℝ) + 1) ^ 2 / Real.pi ^ 2
          = (Real.pi ^ 2 / ((m : ℝ) + 1) ^ 2)⁻¹ := by field_simp
        _ ≤ v t := h
    obtain ⟨m, hm⟩ := exists_nat_gt (Real.pi * Real.sqrt (max (v t) 0))
    have hcontra : v t < ((m : ℝ) + 1) ^ 2 / Real.pi ^ 2 := by
      have hlt : Real.pi * Real.sqrt (max (v t) 0) < (m : ℝ) + 1 := by linarith
      have hsq0 : (Real.pi * Real.sqrt (max (v t) 0)) ^ 2 < ((m : ℝ) + 1) ^ 2 :=
        pow_lt_pow_left₀ hlt (mul_nonneg Real.pi_pos.le (Real.sqrt_nonneg _)) (by norm_num)
      rw [mul_pow, Real.sq_sqrt (le_max_right _ _)] at hsq0
      have hdiv : max (v t) 0 < ((m : ℝ) + 1) ^ 2 / Real.pi ^ 2 := by
        rw [lt_div_iff₀ (sq_pos_of_pos Real.pi_pos)]
        linarith
      exact (le_max_left (v t) 0).trans_lt hdiv
    exact absurd (hpi_inv m) (not_le_of_gt hcontra)
  · have hI_pos : 0 < TauCeti.fisherInformation P f t := lt_of_le_of_ne hI_nn (Ne.symm hI0)
    have hlim : Tendsto
        (fun m : ℕ ↦ (TauCeti.fisherInformation P f t + Real.pi ^ 2 / ((m : ℝ) + 1) ^ 2)⁻¹)
        atTop (𝓝 (TauCeti.fisherInformation P f t)⁻¹) := by
      have hsq : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) ^ 2) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hdiv : Tendsto (fun m : ℕ ↦ Real.pi ^ 2 / ((m : ℝ) + 1) ^ 2) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hsq
      simpa using (tendsto_const_nhds.add hdiv).inv₀ (by simpa using hI_pos.ne')
    exact le_of_tendsto hlim (Eventually.of_forall ht_m)

/-- **Le Cam's Superefficiency Theorem (Almost Everywhere Version)** (Wasserman, §9.10):
if `U ⊆ ℝ` is open, `P` is a `SmoothRegularModelOn P ν f U`, and `√n (T_n - t)` converges weakly
under `P_t^n` to a law `L_t` whose truncated second moments are bounded by `v t` for all `t ∈ U`,
then `I(t)⁻¹ ≤ v t` for Lebesgue-almost every `t ∈ U`. -/
theorem leCam_superefficiency_ae {X : Type*} [MeasurableSpace X]
    {P : ℝ → Measure X} {ν : Measure X} {f : ℝ → X → ℝ} {U : Set ℝ}
    (hmod : SmoothRegularModelOn P ν f U) (hU : IsOpen U)
    {T : ∀ n, (Fin n → X) → ℝ} (hT : ∀ n, Measurable (T n))
    {L : ℝ → ProbabilityMeasure ℝ}
    (hconv : ∀ t ∈ U, ∀ g : ℝ →ᵇ ℝ,
      Tendsto (fun n : ℕ ↦ ∫ x, g (Real.sqrt (n : ℝ) * (T n x - t))
          ∂(Measure.pi fun _ : Fin n ↦ P t))
        atTop (𝓝 (∫ z, g z ∂(L t : Measure ℝ))))
    {v : ℝ → ℝ} (hv : ∀ t ∈ U, ∀ K : ℝ, 0 ≤ K → ∫ z, min (z ^ 2) K ∂(L t : Measure ℝ) ≤ v t) :
    ∀ᵐ t ∂(volume.restrict U), (TauCeti.fisherInformation P f t)⁻¹ ≤ v t := by
  let S := {pq : ℚ × ℚ | (pq.1 : ℝ) < (pq.2 : ℝ) ∧ Set.Icc (pq.1 : ℝ) (pq.2 : ℝ) ⊆ U}
  let bad : Set ℝ := {t | ¬ (TauCeti.fisherInformation P f t)⁻¹ ≤ v t}
  have hbad_Icc : ∀ pq : S, volume (Set.Icc (pq.val.1 : ℝ) (pq.val.2 : ℝ) ∩ bad) = 0 := by
    rintro ⟨⟨p, q⟩, hpq, hsub⟩
    have hae := leCam_superefficiency_ae_Icc hmod hU hT hconv hv hpq hsub
    rw [ae_iff, Measure.restrict_apply' measurableSet_Icc, Set.inter_comm] at hae
    exact hae
  have hcover : U ∩ bad ⊆ ⋃ pq : S, Set.Icc (pq.val.1 : ℝ) (pq.val.2 : ℝ) ∩ bad := by
    rintro t ⟨htU, htbad⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU t htU
    obtain ⟨p, hp⟩ := exists_rat_btwn (by linarith : t - ε / 2 < t)
    obtain ⟨q, hq⟩ := exists_rat_btwn (by linarith : t < t + ε / 2)
    have hsub : Set.Icc (p : ℝ) (q : ℝ) ⊆ U := fun s hs ↦ by
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hp.1, hs.1], by linarith [hq.2, hs.2]⟩
    exact Set.mem_iUnion.mpr ⟨⟨⟨p, q⟩, hp.2.trans hq.1, hsub⟩, ⟨hp.2.le, hq.1.le⟩, htbad⟩
  have hvol_bad : volume (U ∩ bad) = 0 :=
    measure_mono_null hcover (measure_iUnion_null hbad_Icc)
  rw [ae_iff, Measure.restrict_apply' hU.measurableSet, Set.inter_comm]
  exact hvol_bad

/-- **Le Cam's Superefficiency Theorem (Measure-Zero Exceptional Set)** (Wasserman, §9.10):
the set of points `t ∈ U` at which `v t < I(t)⁻¹` (strictly beating the Cramér–Rao bound)
has Lebesgue measure zero. -/
theorem leCam_superefficiency_volume_zero {X : Type*} [MeasurableSpace X]
    {P : ℝ → Measure X} {ν : Measure X} {f : ℝ → X → ℝ} {U : Set ℝ}
    (hmod : SmoothRegularModelOn P ν f U) (hU : IsOpen U)
    {T : ∀ n, (Fin n → X) → ℝ} (hT : ∀ n, Measurable (T n))
    {L : ℝ → ProbabilityMeasure ℝ}
    (hconv : ∀ t ∈ U, ∀ g : ℝ →ᵇ ℝ,
      Tendsto (fun n : ℕ ↦ ∫ x, g (Real.sqrt (n : ℝ) * (T n x - t))
          ∂(Measure.pi fun _ : Fin n ↦ P t))
        atTop (𝓝 (∫ z, g z ∂(L t : Measure ℝ))))
    {v : ℝ → ℝ} (hv : ∀ t ∈ U, ∀ K : ℝ, 0 ≤ K → ∫ z, min (z ^ 2) K ∂(L t : Measure ℝ) ≤ v t) :
    volume {t ∈ U | v t < (TauCeti.fisherInformation P f t)⁻¹} = 0 := by
  have hae := leCam_superefficiency_ae hmod hU hT hconv hv
  rw [ae_iff, Measure.restrict_apply' hU.measurableSet] at hae
  refine measure_mono_null ?_ hae
  rintro t ⟨htU, hlt⟩
  exact ⟨not_le_of_gt hlt, htU⟩

/-- **Anderson's Lemma / Convolution Risk Inequality (ENNReal Bowl-Shaped Loss)**
(Wasserman, §9.10; Anderson 1955; van der Vaart, Lemma 8.5): taking a convolved limit law
`N(0, v) ∗ M` as input, for any `v : ℝ≥0`, any probability measure `M` on `ℝ`, and any measurable
symmetric sublevel-convex loss `ℓ : ℝ → ℝ≥0∞`, `∫⁻ x, ℓ x dN(0, v) ≤ ∫⁻ x, ℓ x d(N(0, v) ∗ M)`
(complementing the Hájek–Le Cam LAM and regular-estimator `ARE ≤ 1` theorems above). -/
theorem hajek_convolution_bowl_loss_le (v : ℝ≥0) (ℓ : ℝ → ℝ≥0∞) (hℓ : Measurable ℓ)
    (hsymm : ∀ x, ℓ (-x) = ℓ x) (hconv : ∀ c, Convex ℝ {x | ℓ x ≤ c})
    (M : Measure ℝ) [IsProbabilityMeasure M] :
    ∫⁻ x, ℓ x ∂(gaussianReal 0 v) ≤ ∫⁻ x, ℓ x ∂((gaussianReal 0 v).conv M) := by
  let S : Matrix Unit Unit ℝ := Matrix.of fun _ _ ↦ (v : ℝ)
  have hS : S.PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x ↦ ?_⟩
    · ext i j
      simp [S]
    · simp only [dotProduct, Matrix.mulVec, S, Matrix.of_apply, Fintype.univ_punit,
        Finset.sum_singleton, star_trivial]
      nlinarith [sq_nonneg (x ()), v.coe_nonneg]
  let e : EuclideanSpace ℝ Unit →L[ℝ] ℝ := EuclideanSpace.proj ()
  let ι : ℝ → EuclideanSpace ℝ Unit := fun r ↦ WithLp.toLp 2 (fun _ : Unit ↦ r)
  have he_meas : Measurable e := e.continuous.measurable
  have hι_meas : Measurable ι :=
    (WithLp.measurable_toLp 2 (Unit → ℝ)).comp (measurable_pi_iff.mpr fun _ ↦ measurable_id)
  have he_ι : ∀ r : ℝ, e (ι r) = r := fun r ↦ by simp [e, ι]
  have hG : (multivariateGaussian 0 S).map e = gaussianReal 0 v := by
    have hmp := (measurePreserving_eval_multivariateGaussian (μ := 0) (i := ()) hS).map_eq
    have heq_fn : (fun x : EuclideanSpace ℝ Unit ↦ x ()) = e := by
      ext x
      rw [EuclideanSpace.coe_proj]
    have hS00 : (S () ()).toNNReal = v := by simp [S]
    rw [heq_fn, hS00] at hmp
    simpa using hmp
  let M' : Measure (EuclideanSpace ℝ Unit) := M.map ι
  have hM'_prob : IsProbabilityMeasure M' :=
    (Measure.isProbabilityMeasure_map_iff hι_meas.aemeasurable).mpr inferInstance
  have hM'_map : M'.map e = M := by
    dsimp only [M']
    rw [Measure.map_map he_meas hι_meas]
    simp [Function.comp_def, he_ι]
  have hconv_map : ((multivariateGaussian 0 S).conv M').map e = (gaussianReal 0 v).conv M := by
    rw [Measure.map_conv_continuousLinearMap e, hG, hM'_map]
  have hℓe_conv : ∀ c : ℝ≥0∞, Convex ℝ {x : EuclideanSpace ℝ Unit | (ℓ ∘ e) x ≤ c} := by
    intro c x hx y hy a b ha hb hab
    change ℓ (e (a • x + b • y)) ≤ c
    rw [map_add, map_smul, map_smul]
    exact hconv c hx hy ha hb hab
  have hand := TauCeti.lintegral_multivariateGaussian_le_conv S (ℓ ∘ e) (hℓ.comp he_meas)
    (fun x ↦ by simp [map_neg, hsymm]) hℓe_conv M'
  calc ∫⁻ x, ℓ x ∂(gaussianReal 0 v)
      = ∫⁻ x, ℓ x ∂((multivariateGaussian 0 S).map e) := by rw [hG]
    _ = ∫⁻ x, (ℓ ∘ e) x ∂(multivariateGaussian 0 S) := lintegral_map hℓ he_meas
    _ ≤ ∫⁻ x, (ℓ ∘ e) x ∂((multivariateGaussian 0 S).conv M') := hand
    _ = ∫⁻ x, ℓ x ∂(((multivariateGaussian 0 S).conv M').map e) := (lintegral_map hℓ he_meas).symm
    _ = ∫⁻ x, ℓ x ∂((gaussianReal 0 v).conv M) := by rw [hconv_map]

/-- **Anderson's Lemma / Convolution Risk Inequality (Real-Valued Bowl-Shaped Loss)**:
taking a convolved limit law `N(0, v) ∗ M` as input, for any `v : ℝ≥0`, any probability measure
`M` on `ℝ`, and any nonnegative measurable symmetric sublevel-convex loss `ℓ : ℝ → ℝ` integrable
under `N(0, v) ∗ M`, `∫ x, ℓ x dN(0, v) ≤ ∫ x, ℓ x d(N(0, v) ∗ M)`. -/
theorem hajek_convolution_bowl_loss_le_real (v : ℝ≥0) (ℓ : ℝ → ℝ) (hℓ_meas : Measurable ℓ)
    (hℓ_nn : ∀ x, 0 ≤ ℓ x) (hsymm : ∀ x, ℓ (-x) = ℓ x) (hconv : ∀ c, Convex ℝ {x | ℓ x ≤ c})
    (M : Measure ℝ) [IsProbabilityMeasure M]
    (hint : Integrable ℓ ((gaussianReal 0 v).conv M)) :
    ∫ x, ℓ x ∂(gaussianReal 0 v) ≤ ∫ x, ℓ x ∂((gaussianReal 0 v).conv M) := by
  let ℓe : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (ℓ x)
  have hℓe_meas : Measurable ℓe := hℓ_meas.ennreal_ofReal
  have hℓe_symm : ∀ x, ℓe (-x) = ℓe x := fun x ↦ by simp [ℓe, hsymm]
  have hℓe_conv : ∀ c : ℝ≥0∞, Convex ℝ {x | ℓe x ≤ c} := by
    intro c
    rcases eq_or_ne c ∞ with rfl | hc
    · simpa [ℓe] using convex_univ
    · have heq : {x | ℓe x ≤ c} = {x | ℓ x ≤ c.toReal} := by
        ext x
        simp only [Set.mem_ofPred_eq, ℓe]
        exact ENNReal.ofReal_le_iff_le_toReal hc
      rw [heq]
      exact hconv c.toReal
  have hlin_le := hajek_convolution_bowl_loss_le v ℓe hℓe_meas hℓe_symm hℓe_conv M
  have hint_G : Integrable ℓ (gaussianReal 0 v) := by
    refine ⟨hℓ_meas.aestronglyMeasurable, ?_⟩
    have hfin_conv : ∫⁻ x, ℓe x ∂((gaussianReal 0 v).conv M) < ∞ := by
      have heq_conv : ∫⁻ x, ℓe x ∂((gaussianReal 0 v).conv M) =
          ENNReal.ofReal (∫ x, ℓ x ∂((gaussianReal 0 v).conv M)) :=
        (ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hℓ_nn)).symm
      rw [heq_conv]
      exact ENNReal.ofReal_lt_top
    have hfin_G : ∫⁻ x, ℓe x ∂(gaussianReal 0 v) < ∞ := hlin_le.trans_lt hfin_conv
    simpa [hasFiniteIntegral_iff_norm, ℓe, Real.norm_of_nonneg (hℓ_nn _)] using hfin_G
  rw [← ofReal_integral_eq_lintegral_ofReal hint_G (Eventually.of_forall hℓ_nn),
    ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hℓ_nn)] at hlin_le
  exact ENNReal.ofReal_le_ofReal_iff (integral_nonneg hℓ_nn) |>.mp hlin_le

/-- **Anderson Convolution Second-Moment / ARE Corollary** (Wasserman, Theorem 9.23;
Anderson 1955): for `I₀ > 0` and any probability noise law `M` on `ℝ` with `x ↦ x²` integrable under
`N(0, I₀⁻¹) ∗ M`, `I₀⁻¹ ≤ ∫ x, x² d(N(0, I₀⁻¹) ∗ M)` and `ARE(I₀⁻¹, ∫ x² d(N(0, I₀⁻¹) ∗ M)) ≤ 1`. -/
theorem hajek_convolution_second_moment_le_real {I₀ : ℝ} (hI : 0 < I₀)
    (M : Measure ℝ) [IsProbabilityMeasure M]
    (hint : Integrable (fun x : ℝ ↦ x ^ 2) ((gaussianReal 0 (I₀⁻¹).toNNReal).conv M)) :
    I₀⁻¹ ≤ ∫ x, x ^ 2 ∂((gaussianReal 0 (I₀⁻¹).toNNReal).conv M) ∧
      asymptoticRelativeEfficiency I₀⁻¹
        (∫ x, x ^ 2 ∂((gaussianReal 0 (I₀⁻¹).toNNReal).conv M)) ≤ 1 := by
  have hconv_sq : ∀ c : ℝ, Convex ℝ {x : ℝ | x ^ 2 ≤ c} := by
    intro c
    rw [convex_iff_forall_pos]
    intro x hx y hy a b ha hb hab
    change (a * x + b * y) ^ 2 ≤ c
    have hdiff : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 =
        a * b * (x - y) ^ 2 := by
      have ha1 : a = 1 - b := by linarith
      rw [ha1]
      ring
    have hnn : 0 ≤ a * b * (x - y) ^ 2 :=
      mul_nonneg (mul_nonneg ha.le hb.le) (sq_nonneg _)
    have hxy : a * x ^ 2 + b * y ^ 2 ≤ c := by
      calc a * x ^ 2 + b * y ^ 2 ≤ a * c + b * c :=
            add_le_add (mul_le_mul_of_nonneg_left hx ha.le) (mul_le_mul_of_nonneg_left hy hb.le)
        _ = c := by rw [← add_mul, hab, one_mul]
    linarith
  have hle := hajek_convolution_bowl_loss_le_real (I₀⁻¹).toNNReal (fun x : ℝ ↦ x ^ 2)
    (measurable_id.pow_const 2) (fun x ↦ sq_nonneg x) (fun x ↦ by ring) hconv_sq M hint
  have hG_sec : ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 (I₀⁻¹).toNNReal) = I₀⁻¹ := by
    have hv := variance_eq_integral (μ := gaussianReal 0 (I₀⁻¹).toNNReal) (X := fun z : ℝ ↦ z)
      measurable_id'.aemeasurable
    rw [variance_fun_id_gaussianReal, integral_id_gaussianReal] at hv
    have htoe : (((I₀⁻¹).toNNReal : ℝ≥0) : ℝ) = I₀⁻¹ := Real.coe_toNNReal _ (inv_nonneg.mpr hI.le)
    rw [htoe] at hv
    simpa using hv.symm
  rw [hG_sec] at hle
  exact ⟨hle, are_le_one_of_le (lt_of_lt_of_le (inv_pos.mpr hI) hle) hle⟩

end LocalAsymptoticEfficiency

end AsymptoticEfficiency

section UncountableMinimalSufficiency

open TopologicalSpace
open scoped ENNReal

/-- Countable mixture density `q(x) = ∑ₙ 2^{-(n+1)} f(θs n, x)` (evaluated via `ENNReal.ofReal`
and `.toReal`), giving a density of `TauCeti.countableMixture P θs` with respect to `μ`
(Wasserman, Theorems 9.35–9.36; Halmos–Savage). -/
noncomputable def countableMixtureDensity {X Θ : Type*} (f : Θ → X → ℝ) (θs : ℕ → Θ)
    (x : X) : ℝ :=
  (∑' n, TauCeti.mixtureWeight n * ENNReal.ofReal (f (θs n) x)).toReal

/-- The countable mixture density `countableMixtureDensity f θs` is strictly positive
`TauCeti.countableMixture P θs`-almost everywhere. -/
theorem countableMixtureDensity_pos_ae {Θ X : Type*} [MeasurableSpace X]
    {P : Θ → Measure X} [∀ θ, IsProbabilityMeasure (P θ)] {μ : Measure X}
    {f : Θ → X → ℝ} (hf : ∀ θ, TauCeti.HasDensity (P θ) μ (f θ)) (θs : ℕ → Θ) :
    ∀ᵐ x ∂(TauCeti.countableMixture P θs), 0 < countableMixtureDensity f θs x := by
  have : IsProbabilityMeasure (TauCeti.countableMixture P θs) :=
    TauCeti.isProbabilityMeasure_countableMixture
  exact (TauCeti.HasDensity.countableMixture (fun n ↦ hf (θs n))).ae_pos

private theorem countableSubfamily_ratios_factor_through_sufficient {Θ X S' : Type*}
    [Nonempty Θ] [MeasurableSpace X] [MeasurableSpace S']
    {P : Θ → Measure X} [∀ θ, IsProbabilityMeasure (P θ)]
    {μ : Measure X} [SFinite μ] {f : Θ → X → ℝ}
    (hf : ∀ θ, TauCeti.HasDensity (P θ) μ (f θ))
    (θs : ℕ → Θ) (hdom : ∀ θ, P θ ≪ TauCeti.countableMixture P θs)
    {U : X → S'} (hU : TauCeti.IsSufficientStatistic P U) :
    ∃ ψ : S' → ℕ → ℝ, Measurable ψ ∧
      ∀ θ, (fun x n ↦ f (θs n) x / countableMixtureDensity f θs x) =ᵐ[P θ] fun x ↦ ψ (U x) := by
  obtain ⟨g, h, hg, _, hh_nn, hfac⟩ := hU.exists_factorization μ f hf
  let den : S' → ℝ := fun v ↦
    (∑' k, TauCeti.mixtureWeight k * ENNReal.ofReal (g (θs k) v)).toReal
  let ψ : S' → ℕ → ℝ := fun v n ↦ g (θs n) v / den v
  have hden_sum_m :
      Measurable fun v ↦ ∑' k, TauCeti.mixtureWeight k * ENNReal.ofReal (g (θs k) v) := by
    have h_eq : (fun v ↦ ∑' k, TauCeti.mixtureWeight k * ENNReal.ofReal (g (θs k) v)) =
        fun v ↦ ⨆ N, ∑ k ∈ Finset.range N,
          TauCeti.mixtureWeight k * ENNReal.ofReal (g (θs k) v) :=
      funext fun _ ↦ ENNReal.tsum_eq_iSup_nat
    rw [h_eq]
    exact Measurable.iSup fun N ↦
      Finset.measurable_sum _ fun k _ ↦ measurable_const.mul
        (ENNReal.measurable_ofReal.comp (hg (θs k)).1)
  have hψ_m : Measurable ψ := measurable_pi_iff.2 fun n ↦
    (hg (θs n)).1.div (ENNReal.measurable_toReal.comp hden_sum_m)
  refine ⟨ψ, hψ_m, fun θ ↦ ?_⟩
  have hfac_all : ∀ᵐ x ∂μ, ∀ n, f (θs n) x = g (θs n) (U x) * h x :=
    ae_all_iff.2 fun n ↦ hfac (θs n)
  have hq_pos := (hdom θ) (countableMixtureDensity_pos_ae hf θs)
  filter_upwards [(hf θ).absolutelyContinuous hfac_all, hq_pos] with x hx_fac hx_pos
  funext n
  have hS_eq : (∑' k, TauCeti.mixtureWeight k * ENNReal.ofReal (f (θs k) x)) =
      (∑' k, TauCeti.mixtureWeight k * ENNReal.ofReal (g (θs k) (U x))) *
        ENNReal.ofReal (h x) := by
    calc (∑' k, TauCeti.mixtureWeight k * ENNReal.ofReal (f (θs k) x))
        = ∑' k, (TauCeti.mixtureWeight k * ENNReal.ofReal (g (θs k) (U x))) *
            ENNReal.ofReal (h x) := by
          refine tsum_congr fun k ↦ ?_
          rw [hx_fac k, ENNReal.ofReal_mul ((hg (θs k)).2 (U x)), mul_assoc]
      _ = (∑' k, TauCeti.mixtureWeight k * ENNReal.ofReal (g (θs k) (U x))) *
            ENNReal.ofReal (h x) := ENNReal.tsum_mul_right
  have hSf_ne_zero :
      (∑' k, TauCeti.mixtureWeight k * ENNReal.ofReal (f (θs k) x)) ≠ 0 := by
    intro hz
    have hq0 : countableMixtureDensity f θs x = 0 := by
      simp [countableMixtureDensity, hz]
    linarith
  have hh_ofReal_ne_zero : ENNReal.ofReal (h x) ≠ 0 := by
    intro hh0
    apply hSf_ne_zero
    rw [hS_eq, hh0, mul_zero]
  have hh_pos : 0 < h x :=
    lt_of_le_of_ne (hh_nn x) (fun h0 ↦ hh_ofReal_ne_zero (by simp [← h0]))
  have hq_eq : countableMixtureDensity f θs x = den (U x) * h x := by
    change (∑' k, TauCeti.mixtureWeight k * ENNReal.ofReal (f (θs k) x)).toReal = _
    rw [hS_eq, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hh_nn x)]
  change f (θs n) x / countableMixtureDensity f θs x = g (θs n) (U x) / den (U x)
  rw [hx_fac n, hq_eq, mul_div_mul_right _ _ hh_pos.ne']

/-- **Halmos–Savage Minimal Sufficiency from a Dominating Countable Subfamily**
(Wasserman, Theorems 9.35–9.36): for an arbitrary (possibly uncountable) parameter space `Θ` and
sample space `X`, if a sufficient statistic `T` factors measurably through the density ratios
along a countable subfamily `θs` whose mixture dominates every `P θ`, then `T` is minimal
sufficient. -/
theorem isMinimalSufficientStatistic_of_countable_subfamily_factor {Θ X S : Type*}
    [Nonempty Θ] [MeasurableSpace X] [MeasurableSpace S]
    {P : Θ → Measure X} [∀ θ, IsProbabilityMeasure (P θ)]
    {μ : Measure X} [SFinite μ] {f : Θ → X → ℝ}
    (hf : ∀ θ, TauCeti.HasDensity (P θ) μ (f θ))
    {θs : ℕ → Θ} (hdom : ∀ θ, P θ ≪ TauCeti.countableMixture P θs)
    {T : X → S} (hT_suff : TauCeti.IsSufficientStatistic P T)
    {φ : (ℕ → ℝ) → S} (hφ : Measurable φ)
    (hrec : ∀ θ, T =ᵐ[P θ] fun x ↦ φ (fun n ↦ f (θs n) x / countableMixtureDensity f θs x)) :
    TauCeti.IsMinimalSufficientStatistic P T := by
  rw [TauCeti.isMinimalSufficientStatistic_def]
  refine ⟨hT_suff, fun S' _ U hU ↦ ?_⟩
  obtain ⟨ψ, hψ, hfac⟩ := countableSubfamily_ratios_factor_through_sufficient hf θs hdom hU
  exact ⟨φ ∘ ψ, hφ.comp hψ, fun θ ↦ (hrec θ).trans ((hfac θ).fun_comp φ)⟩

/-- **Minimal Sufficiency via Neyman–Fisher Factorization and Countable Subfamily Recovery**
(Wasserman, Theorems 9.35–9.36): on a standard Borel sample space `X` with arbitrary parameter
space `Θ`, any measurable `T` with a Neyman–Fisher factorization that recovers from the density
ratios of a dominating countable subfamily is minimal sufficient. -/
theorem isMinimalSufficientStatistic_of_factorization_and_countable_recovery {Θ X S : Type*}
    [Nonempty Θ] [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace S]
    {P : Θ → Measure X} [∀ θ, IsProbabilityMeasure (P θ)]
    {μ : Measure X} [SFinite μ] {f : Θ → X → ℝ}
    (hf : ∀ θ, TauCeti.HasDensity (P θ) μ (f θ))
    {θs : ℕ → Θ} (hdom : ∀ θ, P θ ≪ TauCeti.countableMixture P θs)
    {T : X → S} (hT : Measurable T)
    {g : Θ → S → ℝ} {h : X → ℝ}
    (hg : ∀ θ, Measurable (g θ) ∧ ∀ s, 0 ≤ g θ s) (hhm : Measurable h)
    (hfac : ∀ θ, ∀ᵐ x ∂μ, f θ x = g θ (T x) * h x)
    {φ : (ℕ → ℝ) → S} (hφ : Measurable φ)
    (hrec : ∀ θ, T =ᵐ[P θ] fun x ↦ φ (fun n ↦ f (θs n) x / countableMixtureDensity f θs x)) :
    TauCeti.IsMinimalSufficientStatistic P T :=
  isMinimalSufficientStatistic_of_countable_subfamily_factor hf hdom
    (TauCeti.isSufficientStatistic_of_exists_factorization P μ f hf T hT g h hg hhm hfac)
    hφ hrec

/-- **Dense Countable Mixture Domination Under Continuous Densities** (Halmos–Savage lemma for
separable parameter spaces): if `Θ` has a first-countable topology, `θs : ℕ → Θ` has dense range,
and `θ ↦ f θ x` is continuous for every `x`, then `TauCeti.countableMixture P θs` dominates every
`P θ`. -/
theorem countableMixture_dominates_of_dense_continuous {Θ X : Type*}
    [TopologicalSpace Θ] [FirstCountableTopology Θ] [MeasurableSpace X]
    {P : Θ → Measure X} {μ : Measure X} {f : Θ → X → ℝ}
    (hf : ∀ θ, TauCeti.HasDensity (P θ) μ (f θ))
    (hc : ∀ x, Continuous fun θ ↦ f θ x)
    {θs : ℕ → Θ} (hdense : DenseRange θs) :
    ∀ θ, P θ ≪ TauCeti.countableMixture P θs := by
  intro θ
  refine Measure.AbsolutelyContinuous.mk fun s hs hQs ↦ ?_
  rw [TauCeti.countableMixture_apply_eq_zero_iff] at hQs
  have hzero_n : ∀ n, ∀ᵐ x ∂μ, x ∈ s → ENNReal.ofReal (f (θs n) x) = 0 := by
    intro n
    have hPn := hQs n
    rw [(hf (θs n)).eq_withDensity, MeasureTheory.withDensity_apply _ hs] at hPn
    exact (MeasureTheory.setLIntegral_eq_zero_iff hs
      (ENNReal.measurable_ofReal.comp (hf (θs n)).measurable)).1 hPn
  have hall := ae_all_iff.2 hzero_n
  obtain ⟨u, hu_mem, hu_tend⟩ :=
    mem_closure_iff_seq_limit.1 (hdense.closure_range ▸ Set.mem_univ θ)
  choose k hk_eq using hu_mem
  have hθ_ae : ∀ᵐ x ∂μ, x ∈ s → ENNReal.ofReal (f θ x) = 0 := by
    filter_upwards [hall] with x hx hxs
    have hcont : Continuous fun ϑ ↦ ENNReal.ofReal (f ϑ x) :=
      ENNReal.continuous_ofReal.comp (hc x)
    have htend : Tendsto (fun m ↦ ENNReal.ofReal (f (θs (k m)) x)) atTop
        (𝓝 (ENNReal.ofReal (f θ x))) :=
      (hcont.tendsto θ).comp (hu_tend.congr fun m ↦ (hk_eq m).symm)
    have hconst : Tendsto (fun m ↦ ENNReal.ofReal (f (θs (k m)) x)) atTop (𝓝 (0 : ℝ≥0∞)) :=
      tendsto_const_nhds.congr fun m ↦ (hx (k m) hxs).symm
    exact tendsto_nhds_unique htend hconst
  rw [(hf θ).eq_withDensity, MeasureTheory.withDensity_apply _ hs]
  exact (MeasureTheory.setLIntegral_eq_zero_iff hs
    (ENNReal.measurable_ofReal.comp (hf θ).measurable)).2 hθ_ae

private noncomputable def denseSeqIndex {Θ : Type*} [TopologicalSpace Θ] [FirstCountableTopology Θ]
    {θs : ℕ → Θ} (hdense : DenseRange θs) (θ : Θ) : ℕ → ℕ :=
  Classical.choose <| by
    obtain ⟨u, hu_mem, hu_tend⟩ :=
      mem_closure_iff_seq_limit.1 (hdense.closure_range ▸ Set.mem_univ θ)
    choose k hk_eq using hu_mem
    exact ⟨k, hu_tend.congr fun m ↦ (hk_eq m).symm⟩

private theorem tendsto_denseSeqIndex {Θ : Type*} [TopologicalSpace Θ] [FirstCountableTopology Θ]
    {θs : ℕ → Θ} (hdense : DenseRange θs) (θ : Θ) :
    Tendsto (fun m ↦ θs (denseSeqIndex hdense θ m)) atTop (𝓝 θ) :=
  Classical.choose_spec <| by
    obtain ⟨u, hu_mem, hu_tend⟩ :=
      mem_closure_iff_seq_limit.1 (hdense.closure_range ▸ Set.mem_univ θ)
    choose k hk_eq using hu_mem
    exact ⟨k, hu_tend.congr fun m ↦ (hk_eq m).symm⟩

private noncomputable def denseRatioRecovery {Θ : Type*}
    [TopologicalSpace Θ] [FirstCountableTopology Θ]
    {θs : ℕ → Θ} (hdense : DenseRange θs) (r : ℕ → ℝ) (θ : Θ) : ℝ :=
  (Filter.limsup (fun m ↦ ENNReal.ofReal (r (denseSeqIndex hdense θ m))) Filter.atTop).toReal

private theorem measurable_denseRatioRecovery {Θ : Type*}
    [TopologicalSpace Θ] [FirstCountableTopology Θ]
    {θs : ℕ → Θ} (hdense : DenseRange θs) :
    Measurable (denseRatioRecovery hdense) :=
  measurable_pi_iff.2 fun θ ↦ ENNReal.measurable_toReal.comp <|
    Measurable.limsup fun m ↦
      ENNReal.measurable_ofReal.comp (measurable_pi_apply (denseSeqIndex hdense θ m))

private theorem denseRatioRecovery_eq_div {Θ X : Type*}
    [TopologicalSpace Θ] [FirstCountableTopology Θ]
    {θs : ℕ → Θ} (hdense : DenseRange θs) {f : Θ → X → ℝ}
    (hc : ∀ x, Continuous fun θ ↦ f θ x) (x : X) {q : ℝ} (hq : 0 < q)
    (hnn : ∀ n, 0 ≤ f (θs n) x) (θ : Θ) :
    denseRatioRecovery hdense (fun n ↦ f (θs n) x / q) θ = f θ x / q := by
  have htend_f : Tendsto (fun m ↦ f (θs (denseSeqIndex hdense θ m)) x) atTop (𝓝 (f θ x)) :=
    ((hc x).tendsto θ).comp (tendsto_denseSeqIndex hdense θ)
  have hf_nn : 0 ≤ f θ x :=
    ge_of_tendsto htend_f (Eventually.of_forall fun m ↦ hnn (denseSeqIndex hdense θ m))
  have htend_e :
      Tendsto (fun m ↦ ENNReal.ofReal (f (θs (denseSeqIndex hdense θ m)) x / q)) atTop
        (𝓝 (ENNReal.ofReal (f θ x / q))) :=
    (ENNReal.continuous_ofReal.tendsto (f θ x / q)).comp (htend_f.div_const q)
  rw [denseRatioRecovery, htend_e.limsup_eq, ENNReal.toReal_ofReal (div_nonneg hf_nn hq.le)]

/-- **Minimal Sufficiency of Likelihood Ratio Statistic on Separable Parameter Spaces**
(Wasserman, Theorems 9.35–9.36): removing `[Countable Θ]` and `[Countable X]`, for any separable
first-countable parameter space `Θ` and standard Borel sample space `X` with continuous densities
`θ ↦ f θ x` and reference `θ₀` satisfying `f θ₀ > 0` `μ`-a.e., the full likelihood ratio map
`x ↦ (fun θ ↦ f θ x / f θ₀ x)` is minimal sufficient. -/
theorem likelihoodRatio_isMinimalSufficient_of_separable {Θ X : Type*}
    [TopologicalSpace Θ] [SeparableSpace Θ] [FirstCountableTopology Θ]
    [MeasurableSpace X] [StandardBorelSpace X]
    {P : Θ → Measure X} [∀ θ, IsProbabilityMeasure (P θ)]
    {μ : Measure X} [SFinite μ] {f : Θ → X → ℝ}
    (hf : ∀ θ, TauCeti.HasDensity (P θ) μ (f θ))
    (hc : ∀ x, Continuous fun θ ↦ f θ x)
    (θ₀ : Θ) (hpos₀ : ∀ᵐ x ∂μ, 0 < f θ₀ x) :
    TauCeti.IsMinimalSufficientStatistic P fun x θ ↦ f θ x / f θ₀ x := by
  have : Nonempty Θ := ⟨θ₀⟩
  obtain ⟨θs, hdense⟩ := TopologicalSpace.exists_dense_seq Θ
  have hdom : ∀ θ, P θ ≪ TauCeti.countableMixture P θs :=
    countableMixture_dominates_of_dense_continuous hf hc hdense
  let L : X → Θ → ℝ := fun x θ ↦ f θ x / f θ₀ x
  have hL_m : Measurable L :=
    measurable_pi_iff.2 fun θ ↦ (hf θ).measurable.div (hf θ₀).measurable
  have hL_fac : ∀ θ, ∀ᵐ x ∂μ, f θ x = max 0 (L x θ) * max 0 (f θ₀ x) := by
    intro θ
    filter_upwards [hpos₀, (hf θ).ae_nonneg] with x hx0 hxθ
    rw [max_eq_right (div_nonneg hxθ hx0.le), max_eq_right hx0.le]
    exact (div_mul_cancel₀ (f θ x) hx0.ne').symm
  let Φ : (ℕ → ℝ) → (Θ → ℝ) := denseRatioRecovery hdense
  let Ψ : (ℕ → ℝ) → (Θ → ℝ) := fun r θ ↦ Φ r θ / Φ r θ₀
  have hΦ_m : Measurable Φ := measurable_denseRatioRecovery hdense
  have hΨ_m : Measurable Ψ := measurable_pi_iff.2 fun θ ↦
    ((measurable_pi_iff.1 hΦ_m) θ).div ((measurable_pi_iff.1 hΦ_m) θ₀)
  have hrec :
      ∀ θ, L =ᵐ[P θ] fun x ↦ Ψ (fun n ↦ f (θs n) x / countableMixtureDensity f θs x) := by
    intro θ
    have hnn_all : ∀ᵐ x ∂μ, ∀ n, 0 ≤ f (θs n) x := ae_all_iff.2 fun n ↦ (hf (θs n)).ae_nonneg
    filter_upwards [(hf θ).absolutelyContinuous hpos₀,
      (hf θ).absolutelyContinuous hnn_all,
      (hdom θ) (countableMixtureDensity_pos_ae hf θs)] with x hx0 hxnn hqx
    funext θ'
    have h1 := denseRatioRecovery_eq_div hdense hc x hqx hxnn θ'
    have h2 := denseRatioRecovery_eq_div hdense hc x hqx hxnn θ₀
    change f θ' x / f θ₀ x = Φ (fun n ↦ f (θs n) x / countableMixtureDensity f θs x) θ' /
      Φ (fun n ↦ f (θs n) x / countableMixtureDensity f θs x) θ₀
    dsimp only [Φ]
    rw [h1, h2, div_div_div_cancel_right₀ hqx.ne']
  exact isMinimalSufficientStatistic_of_factorization_and_countable_recovery hf hdom hL_m
    (fun θ ↦ ⟨measurable_const.max (measurable_pi_apply θ), fun _ ↦ le_max_left _ _⟩)
    (measurable_const.max (hf θ₀).measurable) hL_fac hΨ_m hrec

section
universe u v w

/-- **Lehmann–Scheffé / Likelihood-Ratio Criterion for Minimal Sufficiency on Separable
Parameter Spaces** (Wasserman, Theorems 9.35–9.36): for a separable first-countable parameter
space `Θ`, standard Borel sample space `X`, and continuous densities with `f θ₀ > 0` `μ`-a.e.,
a measurable statistic `T : X → S` is minimal sufficient if and only if `T` and the full
likelihood ratio map `x ↦ (fun θ ↦ f θ x / f θ₀ x)` determine each other measurably `P θ`-a.e. -/
theorem minimalSufficient_iff_likelihoodRatio_of_separable {Θ : Type u} {X : Type v} {S : Type w}
    [TopologicalSpace Θ] [SeparableSpace Θ] [FirstCountableTopology Θ]
    [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace S]
    {P : Θ → Measure X} [∀ θ, IsProbabilityMeasure (P θ)]
    {μ : Measure X} [SFinite μ] {f : Θ → X → ℝ}
    (hf : ∀ θ, TauCeti.HasDensity (P θ) μ (f θ))
    (hc : ∀ x, Continuous fun θ ↦ f θ x)
    (θ₀ : Θ) (hpos₀ : ∀ᵐ x ∂μ, 0 < f θ₀ x)
    {T : X → S} (hT : Measurable T) :
    TauCeti.IsMinimalSufficientStatistic.{u, v, w, u} P T ↔
      (∃ φ : (Θ → ℝ) → S, Measurable φ ∧
          ∀ θ, T =ᵐ[P θ] fun x ↦ φ fun θ' ↦ f θ' x / f θ₀ x) ∧
        ∃ g : S → Θ → ℝ, Measurable g ∧
          ∀ θ, (fun x θ' ↦ f θ' x / f θ₀ x) =ᵐ[P θ] fun x ↦ g (T x) := by
  have : Nonempty Θ := ⟨θ₀⟩
  have hL_min_w : TauCeti.IsMinimalSufficientStatistic.{u, v, u, w} P
      (fun x θ' ↦ f θ' x / f θ₀ x) :=
    likelihoodRatio_isMinimalSufficient_of_separable hf hc θ₀ hpos₀
  have hL_suff : TauCeti.IsSufficientStatistic P (fun x θ' ↦ f θ' x / f θ₀ x) :=
    (TauCeti.isMinimalSufficientStatistic_def.{u, v, u, w}.1 hL_min_w).1
  constructor
  · intro hT_min
    exact ⟨hT_min.exists_ae_eq_comp hL_suff,
      hL_min_w.exists_ae_eq_comp (TauCeti.isMinimalSufficientStatistic_def.{u, v, w, u}.1 hT_min).1⟩
  · rintro ⟨⟨φ, hφ, hT_eq⟩, ⟨g, hg, hL_eq⟩⟩
    have hμ_ac : μ ≪ P θ₀ := by
      refine Measure.AbsolutelyContinuous.mk fun s hs hPs ↦ ?_
      rw [(hf θ₀).eq_withDensity, MeasureTheory.withDensity_apply _ hs] at hPs
      have hzero := (MeasureTheory.setLIntegral_eq_zero_iff hs
        (ENNReal.measurable_ofReal.comp (hf θ₀).measurable)).1 hPs
      have hsub : s ⊆ {x | ¬ (0 < f θ₀ x ∧ (x ∈ s → ENNReal.ofReal (f θ₀ x) = 0))} :=
        fun x hxs ⟨h1, h2⟩ ↦ h1.not_ge (ENNReal.ofReal_eq_zero.1 (h2 hxs))
      exact measure_mono_null hsub (ae_iff.1 (hpos₀.and hzero))
    have hT_fac : ∀ θ, ∀ᵐ x ∂μ, f θ x = max 0 (g (T x) θ) * max 0 (f θ₀ x) := by
      intro θ
      filter_upwards [hμ_ac (hL_eq θ₀), hpos₀, (hf θ).ae_nonneg] with x hLx hx0 hxθ
      have hLxθ : f θ x / f θ₀ x = g (T x) θ := congrFun hLx θ
      rw [← hLxθ, max_eq_right (div_nonneg hxθ hx0.le), max_eq_right hx0.le]
      exact (div_mul_cancel₀ (f θ x) hx0.ne').symm
    have hT_suff : TauCeti.IsSufficientStatistic P T :=
      TauCeti.isSufficientStatistic_of_exists_factorization P μ f hf T hT
        (fun θ s ↦ max 0 (g s θ)) (fun x ↦ max 0 (f θ₀ x))
        (fun θ ↦ ⟨measurable_const.max ((measurable_pi_iff.1 hg) θ), fun _ ↦ le_max_left _ _⟩)
        (measurable_const.max (hf θ₀).measurable) hT_fac
    rw [TauCeti.isMinimalSufficientStatistic_def]
    refine ⟨hT_suff, fun S' _ U hU ↦ ?_⟩
    obtain ⟨ψ, hψ, hL_comp⟩ :=
      (likelihoodRatio_isMinimalSufficient_of_separable.{u, v, u} hf hc θ₀ hpos₀).exists_ae_eq_comp
        hU
    exact ⟨φ ∘ ψ, hφ.comp hψ, fun θ ↦ (hT_eq θ).trans ((hL_comp θ).fun_comp φ)⟩

end

/-- **Existence of a Countable-Subfamily Minimal Sufficient Statistic on Separable Parameter
Spaces** (Halmos–Savage, without requiring a single `μ`-a.e. positive `f θ₀`): for any nonempty
separable first-countable parameter space `Θ`, standard Borel sample space `X`, and continuous
densities `θ ↦ f θ x`, there exists a countable sequence `θs : ℕ → Θ` whose mixture-normalized
likelihood ratios `x ↦ (fun n ↦ f (θs n) x / countableMixtureDensity f θs x)` are minimal
sufficient for the entire family `{P θ | θ ∈ Θ}`. -/
theorem exists_countable_subfamily_minimalSufficient_of_separableSpace {Θ X : Type*}
    [Nonempty Θ] [TopologicalSpace Θ] [SeparableSpace Θ] [FirstCountableTopology Θ]
    [MeasurableSpace X] [StandardBorelSpace X]
    {P : Θ → Measure X} [∀ θ, IsProbabilityMeasure (P θ)]
    {μ : Measure X} [SFinite μ] {f : Θ → X → ℝ}
    (hf : ∀ θ, TauCeti.HasDensity (P θ) μ (f θ))
    (hc : ∀ x, Continuous fun θ ↦ f θ x) :
    ∃ θs : ℕ → Θ, TauCeti.IsMinimalSufficientStatistic P
      fun x n ↦ f (θs n) x / countableMixtureDensity f θs x := by
  obtain ⟨θs, hdense⟩ := TopologicalSpace.exists_dense_seq Θ
  refine ⟨θs, ?_⟩
  have : IsProbabilityMeasure (TauCeti.countableMixture P θs) :=
    TauCeti.isProbabilityMeasure_countableMixture
  have hQ_d := TauCeti.HasDensity.countableMixture (fun n ↦ hf (θs n))
  have hdom : ∀ θ, P θ ≪ TauCeti.countableMixture P θs :=
    countableMixture_dominates_of_dense_continuous hf hc hdense
  let Z : Set X := {x | countableMixtureDensity f θs x ≤ 0}
  have hZm : MeasurableSet Z := hQ_d.measurable measurableSet_Iic
  have hQZ : (TauCeti.countableMixture P θs) Z = 0 := by
    rw [hQ_d.eq_withDensity, MeasureTheory.withDensity_apply _ hZm]
    exact (MeasureTheory.setLIntegral_eq_zero_iff hZm
      (ENNReal.measurable_ofReal.comp hQ_d.measurable)).2
      (ae_of_all _ fun _ hx ↦ ENNReal.ofReal_eq_zero.2 hx)
  rw [TauCeti.countableMixture_apply_eq_zero_iff] at hQZ
  have hZ_n : ∀ n, ∀ᵐ x ∂μ, x ∈ Z → ENNReal.ofReal (f (θs n) x) = 0 := by
    intro n
    have hPn := hQZ n
    rw [(hf (θs n)).eq_withDensity, MeasureTheory.withDensity_apply _ hZm] at hPn
    exact (MeasureTheory.setLIntegral_eq_zero_iff hZm
      (ENNReal.measurable_ofReal.comp (hf (θs n)).measurable)).1 hPn
  let T : X → ℕ → ℝ := fun x n ↦ f (θs n) x / countableMixtureDensity f θs x
  have hT_m : Measurable T :=
    measurable_pi_iff.2 fun n ↦ (hf (θs n)).measurable.div hQ_d.measurable
  have hT_fac : ∀ θ, ∀ᵐ x ∂μ,
      f θ x = denseRatioRecovery hdense (T x) θ * countableMixtureDensity f θs x := by
    intro θ
    have hnn_all : ∀ᵐ x ∂μ, ∀ n, 0 ≤ f (θs n) x := ae_all_iff.2 fun n ↦ (hf (θs n)).ae_nonneg
    filter_upwards [hnn_all, ae_all_iff.2 hZ_n] with x hxnn hxZ
    have hq_nn : 0 ≤ countableMixtureDensity f θs x := ENNReal.toReal_nonneg
    rcases lt_or_eq_of_le hq_nn with hq_pos | hq0
    · dsimp only [T]
      rw [denseRatioRecovery_eq_div hdense hc x hq_pos hxnn θ, div_mul_cancel₀ _ hq_pos.ne']
    · have hfn_zero : ∀ n, f (θs n) x = 0 := fun n ↦
        le_antisymm (ENNReal.ofReal_eq_zero.1 (hxZ n hq0.symm.le)) (hxnn n)
      have htend_f : Tendsto (fun m ↦ f (θs (denseSeqIndex hdense θ m)) x) atTop (𝓝 (f θ x)) :=
        ((hc x).tendsto θ).comp (tendsto_denseSeqIndex hdense θ)
      have hfθ_zero : f θ x = 0 := tendsto_nhds_unique htend_f
        (tendsto_const_nhds.congr fun m ↦ (hfn_zero (denseSeqIndex hdense θ m)).symm)
      change f θ x = _ * countableMixtureDensity f θs x
      rw [hfθ_zero, ← hq0, mul_zero]
  exact isMinimalSufficientStatistic_of_factorization_and_countable_recovery hf hdom hT_m
    (fun θ ↦ ⟨(measurable_pi_iff.1 (measurable_denseRatioRecovery hdense)) θ,
      fun _ ↦ ENNReal.toReal_nonneg⟩)
    hQ_d.measurable hT_fac measurable_id (fun _ ↦ ae_of_all _ fun _ ↦ rfl)

private noncomputable def seqRatioRecovery {Θ : Type*} (idx : Θ → ℕ → ℕ)
    (r : ℕ → ℝ) (θ : Θ) : ℝ :=
  (Filter.limsup (fun m ↦ ENNReal.ofReal (r (idx θ m))) Filter.atTop).toReal

private theorem measurable_seqRatioRecovery {Θ : Type*} (idx : Θ → ℕ → ℕ) :
    Measurable (seqRatioRecovery idx) :=
  measurable_pi_iff.2 fun θ ↦ ENNReal.measurable_toReal.comp <|
    Measurable.limsup fun m ↦ ENNReal.measurable_ofReal.comp (measurable_pi_apply (idx θ m))

private theorem seqRatioRecovery_eq_div {Θ X : Type*} {θs : ℕ → Θ} {idx : Θ → ℕ → ℕ}
    {f : Θ → X → ℝ} {θ : Θ} {x : X}
    (hlim : Tendsto (fun m ↦ f (θs (idx θ m)) x) atTop (𝓝 (f θ x)))
    {q : ℝ} (hq : 0 < q) (hnn : ∀ n, 0 ≤ f (θs n) x) :
    seqRatioRecovery idx (fun n ↦ f (θs n) x / q) θ = f θ x / q := by
  have hf_nn : 0 ≤ f θ x :=
    ge_of_tendsto hlim (Eventually.of_forall fun m ↦ hnn (idx θ m))
  have htend_e :
      Tendsto (fun m ↦ ENNReal.ofReal (f (θs (idx θ m)) x / q)) atTop
        (𝓝 (ENNReal.ofReal (f θ x / q))) :=
    (ENNReal.continuous_ofReal.tendsto (f θ x / q)).comp (hlim.div_const q)
  rw [seqRatioRecovery, htend_e.limsup_eq, ENNReal.toReal_ofReal (div_nonneg hf_nn hq.le)]

private theorem countableMixture_dominates_of_ae_seq_limit {Θ X : Type*} [MeasurableSpace X]
    {P : Θ → Measure X} {μ : Measure X} {f : Θ → X → ℝ}
    (hf : ∀ θ, TauCeti.HasDensity (P θ) μ (f θ)) {θs : ℕ → Θ} {idx : Θ → ℕ → ℕ}
    (hlim : ∀ θ, ∀ᵐ x ∂μ, Tendsto (fun m ↦ f (θs (idx θ m)) x) atTop (𝓝 (f θ x))) (θ : Θ) :
    P θ ≪ TauCeti.countableMixture P θs := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hQs ↦ ?_
  rw [TauCeti.countableMixture_apply_eq_zero_iff] at hQs
  have hn_ae : ∀ n, ∀ᵐ x ∂μ, x ∈ s → ENNReal.ofReal (f (θs n) x) = 0 := by
    intro n
    have hPn := hQs n
    rw [(hf (θs n)).eq_withDensity, MeasureTheory.withDensity_apply _ hs] at hPn
    exact (MeasureTheory.setLIntegral_eq_zero_iff hs
      (ENNReal.measurable_ofReal.comp (hf (θs n)).measurable)).mp hPn
  have hθ_ae : ∀ᵐ x ∂μ, x ∈ s → ENNReal.ofReal (f θ x) = 0 := by
    filter_upwards [ae_all_iff.mpr hn_ae, hlim θ] with x hx hlim_x hxs
    have htend :
        Tendsto (fun m ↦ ENNReal.ofReal (f (θs (idx θ m)) x)) atTop
          (𝓝 (ENNReal.ofReal (f θ x))) :=
      (ENNReal.continuous_ofReal.tendsto (f θ x)).comp hlim_x
    have hconst :
        Tendsto (fun m ↦ ENNReal.ofReal (f (θs (idx θ m)) x)) atTop (𝓝 (0 : ℝ≥0∞)) :=
      tendsto_const_nhds.congr fun m ↦ (hx (idx θ m) hxs).symm
    exact tendsto_nhds_unique htend hconst
  rw [(hf θ).eq_withDensity, MeasureTheory.withDensity_apply _ hs]
  exact (MeasureTheory.setLIntegral_eq_zero_iff hs
    (ENNReal.measurable_ofReal.comp (hf θ).measurable)).mpr hθ_ae

/-- **Halmos–Savage Theorem (General Dominated Families)** (Wasserman, Theorem 9.36):
for any nonempty (possibly uncountable) family of measures `P θ` with densities wrt a single
`SFinite` measure `μ`, there exists a countable sequence `θs : ℕ → Θ` whose countable mixture
dominates every `P θ`. -/
theorem exists_countableMixture_dominates {Θ X : Type*} [Nonempty Θ] [MeasurableSpace X]
    {P : Θ → Measure X} {μ : Measure X} [SFinite μ] {f : Θ → X → ℝ}
    (hf : ∀ θ, TauCeti.HasDensity (P θ) μ (f θ)) :
    ∃ θs : ℕ → Θ, ∀ θ, P θ ≪ TauCeti.countableMixture P θs :=
  TauCeti.exists_absolutelyContinuous_countableMixture P μ fun θ ↦ (hf θ).absolutelyContinuous

/-- **Countable-Subfamily Minimal Sufficiency via `μ`-a.e. Sequential Limits**
(Wasserman, Theorem 9.36): for any dominated family on a standard Borel space `X`, if a countable
sequence `θs : ℕ → Θ` approximates every density `μ`-almost everywhere via subsequences
`idx θ m ↦ θs (idx θ m)` with `f (θs (idx θ m)) x → f θ x`, then the mixture-normalized
likelihood ratios at `θs` are minimal sufficient. -/
theorem exists_countable_subfamily_minimalSufficient_of_ae_seq_limit {Θ X : Type*}
    [MeasurableSpace X] [StandardBorelSpace X]
    {P : Θ → Measure X} [∀ θ, IsProbabilityMeasure (P θ)]
    {μ : Measure X} [SFinite μ] {f : Θ → X → ℝ}
    (hf : ∀ θ, TauCeti.HasDensity (P θ) μ (f θ))
    {θs : ℕ → Θ} {idx : Θ → ℕ → ℕ}
    (hlim : ∀ θ, ∀ᵐ x ∂μ, Tendsto (fun m ↦ f (θs (idx θ m)) x) atTop (𝓝 (f θ x))) :
    TauCeti.IsMinimalSufficientStatistic P
      fun x n ↦ f (θs n) x / countableMixtureDensity f θs x := by
  have : Nonempty Θ := ⟨θs 0⟩
  have : IsProbabilityMeasure (TauCeti.countableMixture P θs) :=
    TauCeti.isProbabilityMeasure_countableMixture
  have hQ_d := TauCeti.HasDensity.countableMixture (fun n ↦ hf (θs n))
  have hdom : ∀ θ, P θ ≪ TauCeti.countableMixture P θs :=
    countableMixture_dominates_of_ae_seq_limit hf hlim
  let Z : Set X := {x | countableMixtureDensity f θs x ≤ 0}
  have hZm : MeasurableSet Z := hQ_d.measurable measurableSet_Iic
  have hQZ : (TauCeti.countableMixture P θs) Z = 0 := by
    rw [hQ_d.eq_withDensity, MeasureTheory.withDensity_apply _ hZm]
    exact (MeasureTheory.setLIntegral_eq_zero_iff hZm
      (ENNReal.measurable_ofReal.comp hQ_d.measurable)).mpr
      (ae_of_all _ fun _ hx ↦ ENNReal.ofReal_eq_zero.mpr hx)
  rw [TauCeti.countableMixture_apply_eq_zero_iff] at hQZ
  have hZ_n : ∀ n, ∀ᵐ x ∂μ, x ∈ Z → ENNReal.ofReal (f (θs n) x) = 0 := by
    intro n
    have hPn := hQZ n
    rw [(hf (θs n)).eq_withDensity, MeasureTheory.withDensity_apply _ hZm] at hPn
    exact (MeasureTheory.setLIntegral_eq_zero_iff hZm
      (ENNReal.measurable_ofReal.comp (hf (θs n)).measurable)).mp hPn
  let T : X → ℕ → ℝ := fun x n ↦ f (θs n) x / countableMixtureDensity f θs x
  have hT_m : Measurable T :=
    measurable_pi_iff.mpr fun n ↦ (hf (θs n)).measurable.div hQ_d.measurable
  have hT_fac : ∀ θ, ∀ᵐ x ∂μ,
      f θ x = seqRatioRecovery idx (T x) θ * countableMixtureDensity f θs x := by
    intro θ
    have hnn_all : ∀ᵐ x ∂μ, ∀ n, 0 ≤ f (θs n) x := ae_all_iff.mpr fun n ↦ (hf (θs n)).ae_nonneg
    filter_upwards [hnn_all, ae_all_iff.mpr hZ_n, hlim θ] with x hxnn hxZ hlim_x
    have hq_nn : 0 ≤ countableMixtureDensity f θs x := ENNReal.toReal_nonneg
    rcases lt_or_eq_of_le hq_nn with hq_pos | hq0
    · dsimp only [T]
      rw [seqRatioRecovery_eq_div hlim_x hq_pos hxnn, div_mul_cancel₀ _ hq_pos.ne']
    · have hfn_zero : ∀ n, f (θs n) x = 0 := fun n ↦
        le_antisymm (ENNReal.ofReal_eq_zero.mp (hxZ n hq0.symm.le)) (hxnn n)
      have hfθ_zero : f θ x = 0 := tendsto_nhds_unique hlim_x
        (tendsto_const_nhds.congr fun m ↦ (hfn_zero (idx θ m)).symm)
      change f θ x = _ * countableMixtureDensity f θs x
      rw [hfθ_zero, ← hq0, mul_zero]
  exact isMinimalSufficientStatistic_of_factorization_and_countable_recovery hf hdom hT_m
    (fun θ ↦ ⟨(measurable_pi_iff.mp (measurable_seqRatioRecovery idx)) θ,
      fun _ ↦ ENNReal.toReal_nonneg⟩)
    hQ_d.measurable hT_fac measurable_id (fun _ ↦ ae_of_all _ fun _ ↦ rfl)

/-- **Countable-Subfamily Minimal Sufficiency via Pointwise Sequential Limits**
(Wasserman, Theorem 9.36): for any dominated family on a standard Borel space `X` without
continuity in `θ`, if a countable sequence `θs : ℕ → Θ` approximates every density pointwise via
subsequences `idx θ m ↦ θs (idx θ m)` with `f (θs (idx θ m)) x → f θ x`, then the
mixture-normalized likelihood ratios at `θs` are minimal sufficient. -/
theorem exists_countable_subfamily_minimalSufficient_of_seq_limit {Θ X : Type*}
    [MeasurableSpace X] [StandardBorelSpace X]
    {P : Θ → Measure X} [∀ θ, IsProbabilityMeasure (P θ)]
    {μ : Measure X} [SFinite μ] {f : Θ → X → ℝ}
    (hf : ∀ θ, TauCeti.HasDensity (P θ) μ (f θ))
    {θs : ℕ → Θ} {idx : Θ → ℕ → ℕ}
    (hlim : ∀ θ x, Tendsto (fun m ↦ f (θs (idx θ m)) x) atTop (𝓝 (f θ x))) :
    TauCeti.IsMinimalSufficientStatistic P
      fun x n ↦ f (θs n) x / countableMixtureDensity f θs x :=
  exists_countable_subfamily_minimalSufficient_of_ae_seq_limit hf fun θ ↦ ae_of_all _ (hlim θ)

/-- **Countable-Subfamily Minimal Sufficiency for Right-Continuous Densities**
(Wasserman, Theorem 9.36): covers varying-support discontinuous families such as
`Uniform(0, θ]` whose densities `θ ↦ θ⁻¹ · 1_{0 < x ≤ θ}` are right-continuous in `θ`
(while `Uniform(0, θ)` with `θ ↦ θ⁻¹ · 1_{0 < x < θ}` is left-continuous and covered below). -/
theorem exists_countable_subfamily_minimalSufficient_of_rightContinuous {X : Type*}
    [MeasurableSpace X] [StandardBorelSpace X]
    {S : Set ℝ} (hS_open : IsOpen S) (hS_ne : S.Nonempty)
    {P : S → Measure X} [∀ θ, IsProbabilityMeasure (P θ)]
    {μ : Measure X} [SFinite μ] {f : S → X → ℝ}
    (hf : ∀ θ, TauCeti.HasDensity (P θ) μ (f θ))
    (hrc : ∀ (x : X) (θ : S),
      ContinuousWithinAt (fun θ' : S ↦ f θ' x) (Set.Ici θ) θ) :
    ∃ θs : ℕ → S, TauCeti.IsMinimalSufficientStatistic P
      fun x n ↦ f (θs n) x / countableMixtureDensity f θs x := by
  classical
  obtain ⟨θ₀, hθ₀⟩ := hS_ne
  let s₀ : S := ⟨θ₀, hθ₀⟩
  obtain ⟨qseq, hq_surj⟩ := exists_surjective_nat ℚ
  let θs : ℕ → S := fun n ↦ if hq : (qseq n : ℝ) ∈ S then ⟨(qseq n : ℝ), hq⟩ else s₀
  have hq_approx : ∀ (θ : S) (m : ℕ),
      ∃ n : ℕ, θ.val < (θs n).val ∧ (θs n).val < θ.val + 1 / ((m : ℝ) + 1) := by
    intro θ m
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hS_open θ.val θ.property
    set δ : ℝ := min ε (1 / ((m : ℝ) + 1))
    have hδ : 0 < δ := lt_min hε (by positivity)
    obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn (lt_add_of_pos_right θ.val hδ)
    have hq_mem : (q : ℝ) ∈ S := by
      refine hball ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hq_gt)]
      exact lt_of_lt_of_le (sub_lt_iff_lt_add'.mpr hq_lt) (min_le_left _ _)
    obtain ⟨n, hn⟩ := hq_surj q
    have hθs_val : (θs n).val = (q : ℝ) := by simp [θs, hn, hq_mem]
    exact ⟨n, hθs_val ▸ hq_gt,
      hθs_val ▸ lt_of_lt_of_le hq_lt (add_le_add le_rfl (min_le_right _ _))⟩
  choose idx hidx_gt hidx_lt using hq_approx
  have htend_val : ∀ θ : S, Tendsto (fun m ↦ (θs (idx θ m)).val) atTop (𝓝 θ.val) := by
    intro θ
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun m ↦ (hidx_gt θ m).le) (fun m ↦ (hidx_lt θ m).le)
    simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hlim : ∀ (θ : S) (x : X),
      Tendsto (fun m ↦ f (θs (idx θ m)) x) atTop (𝓝 (f θ x)) := by
    intro θ x
    have htend_within : Tendsto (fun m ↦ θs (idx θ m)) atTop (𝓝[Set.Ici θ] θ) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_subtype_rng.mpr (htend_val θ)) (Eventually.of_forall fun m ↦ (hidx_gt θ m).le)
    exact (hrc x θ).tendsto.comp htend_within
  exact ⟨θs, exists_countable_subfamily_minimalSufficient_of_seq_limit hf hlim⟩

/-- **Countable-Subfamily Minimal Sufficiency for Left-Continuous Densities**
(Wasserman, Theorem 9.36): covers varying-support discontinuous families such as
`Uniform(0, θ)` whose densities `θ ↦ θ⁻¹ · 1_{0 < x < θ}` are left-continuous in `θ`. -/
theorem exists_countable_subfamily_minimalSufficient_of_leftContinuous {X : Type*}
    [MeasurableSpace X] [StandardBorelSpace X]
    {S : Set ℝ} (hS_open : IsOpen S) (hS_ne : S.Nonempty)
    {P : S → Measure X} [∀ θ, IsProbabilityMeasure (P θ)]
    {μ : Measure X} [SFinite μ] {f : S → X → ℝ}
    (hf : ∀ θ, TauCeti.HasDensity (P θ) μ (f θ))
    (hlc : ∀ (x : X) (θ : S),
      ContinuousWithinAt (fun θ' : S ↦ f θ' x) (Set.Iic θ) θ) :
    ∃ θs : ℕ → S, TauCeti.IsMinimalSufficientStatistic P
      fun x n ↦ f (θs n) x / countableMixtureDensity f θs x := by
  classical
  obtain ⟨θ₀, hθ₀⟩ := hS_ne
  let s₀ : S := ⟨θ₀, hθ₀⟩
  obtain ⟨qseq, hq_surj⟩ := exists_surjective_nat ℚ
  let θs : ℕ → S := fun n ↦ if hq : (qseq n : ℝ) ∈ S then ⟨(qseq n : ℝ), hq⟩ else s₀
  have hq_approx : ∀ (θ : S) (m : ℕ),
      ∃ n : ℕ, θ.val - 1 / ((m : ℝ) + 1) < (θs n).val ∧ (θs n).val < θ.val := by
    intro θ m
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hS_open θ.val θ.property
    set δ : ℝ := min ε (1 / ((m : ℝ) + 1))
    have hδ : 0 < δ := lt_min hε (by positivity)
    obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn (sub_lt_self θ.val hδ)
    have hq_mem : (q : ℝ) ∈ S := by
      refine hball ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hq_lt), neg_sub]
      exact lt_of_lt_of_le (sub_lt_comm.mp hq_gt) (min_le_left _ _)
    obtain ⟨n, hn⟩ := hq_surj q
    have hθs_val : (θs n).val = (q : ℝ) := by simp [θs, hn, hq_mem]
    refine ⟨n, ?_, hθs_val ▸ hq_lt⟩
    exact hθs_val ▸ lt_of_le_of_lt (sub_le_sub_left (min_le_right _ _) _) hq_gt
  choose idx hidx_gt hidx_lt using hq_approx
  have htend_val : ∀ θ : S, Tendsto (fun m ↦ (θs (idx θ m)).val) atTop (𝓝 θ.val) := by
    intro θ
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds
      (fun m ↦ (hidx_gt θ m).le) (fun m ↦ (hidx_lt θ m).le)
    simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hlim : ∀ (θ : S) (x : X),
      Tendsto (fun m ↦ f (θs (idx θ m)) x) atTop (𝓝 (f θ x)) := by
    intro θ x
    have htend_within : Tendsto (fun m ↦ θs (idx θ m)) atTop (𝓝[Set.Iic θ] θ) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_subtype_rng.mpr (htend_val θ)) (Eventually.of_forall fun m ↦ (hidx_lt θ m).le)
    exact (hlc x θ).tendsto.comp htend_within
  exact ⟨θs, exists_countable_subfamily_minimalSufficient_of_seq_limit hf hlim⟩

/-- **Countable-Subfamily Minimal Sufficiency via `μ`-a.e. Continuous Densities**
(Wasserman, Theorem 9.36): removes pointwise-in-all-`x` continuity and open-set parameter
restrictions (`IsOpen S`). Whenever `θ ↦ f θ x` is continuous at `θ` for `μ`-almost every `x`
(covering shifted discontinuous families such as `Uniform(θ, θ + 1)` and boundary-varying
`Uniform(0, θ)`), a countable mixture-normalized likelihood-ratio subfamily is minimal
sufficient. -/
theorem exists_countable_subfamily_minimalSufficient_of_ae_continuous {Θ X : Type*}
    [Nonempty Θ] [TopologicalSpace Θ] [SeparableSpace Θ] [FirstCountableTopology Θ]
    [MeasurableSpace X] [StandardBorelSpace X]
    {P : Θ → Measure X} [∀ θ, IsProbabilityMeasure (P θ)]
    {μ : Measure X} [SFinite μ] {f : Θ → X → ℝ}
    (hf : ∀ θ, TauCeti.HasDensity (P θ) μ (f θ))
    (hc_ae : ∀ θ, ∀ᵐ x ∂μ, ContinuousAt (fun θ' ↦ f θ' x) θ) :
    ∃ θs : ℕ → Θ, TauCeti.IsMinimalSufficientStatistic P
      fun x n ↦ f (θs n) x / countableMixtureDensity f θs x := by
  obtain ⟨θs, hdense⟩ := TopologicalSpace.exists_dense_seq Θ
  refine ⟨θs, exists_countable_subfamily_minimalSufficient_of_ae_seq_limit hf
    (idx := denseSeqIndex hdense) fun θ ↦ ?_⟩
  filter_upwards [hc_ae θ] with x hx
  exact hx.tendsto.comp (tendsto_denseSeqIndex hdense θ)

end UncountableMinimalSufficiency

section
universe u v w r

/-- **Countable-Mixture Likelihood-Ratio Characterization of Minimal Sufficiency**
(Wasserman, Theorems 9.35–9.36): fully universe-polymorphic across `(Θ : Type u)`, `(X : Type v)`,
`(S : Type w)`, and test universe `r`, requiring neither a common `μ`-a.e. positive `f θ₀` nor
pointwise-in-`x` continuity. Under `μ`-a.e. sequential approximation by `θs`, `T : X → S` is
minimal sufficient wrt universe `r` if and only if `T` and the mixture-normalized likelihood
ratios `L(x)(n) = f(θs n)(x) / q(x)` determine each other measurably `P θ`-a.e. -/
theorem minimalSufficient_iff_countableMixtureRatio_of_ae_seq_limit
    {Θ : Type u} {X : Type v} {S : Type w}
    [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace S]
    {P : Θ → Measure X} [∀ θ, IsProbabilityMeasure (P θ)]
    {μ : Measure X} [SFinite μ] {f : Θ → X → ℝ}
    (hf : ∀ θ, TauCeti.HasDensity (P θ) μ (f θ))
    {θs : ℕ → Θ} {idx : Θ → ℕ → ℕ}
    (hlim : ∀ θ, ∀ᵐ x ∂μ, Tendsto (fun m ↦ f (θs (idx θ m)) x) atTop (𝓝 (f θ x)))
    {T : X → S} (hT : Measurable T) :
    let L : X → ℕ → ℝ := fun x n ↦ f (θs n) x / countableMixtureDensity f θs x
    TauCeti.IsMinimalSufficientStatistic.{u, v, w, r} P T ↔
      (∃ φ : (ℕ → ℝ) → S, Measurable φ ∧ ∀ θ, T =ᵐ[P θ] fun x ↦ φ (L x)) ∧
        (∃ g : S → ℕ → ℝ, Measurable g ∧ ∀ θ, L =ᵐ[P θ] fun x ↦ g (T x)) := by
  intro L
  constructor
  · intro hT_min
    have hL_min_r : TauCeti.IsMinimalSufficientStatistic.{u, v, 0, r} P L :=
      exists_countable_subfamily_minimalSufficient_of_ae_seq_limit hf hlim
    have hL_suff : TauCeti.IsSufficientStatistic P L := hL_min_r.isSufficientStatistic
    let e : (ℕ → ℝ) ≃ᵐ ULift.{r, 0} (ℕ → ℝ) := (MeasurableEquiv.ulift.{0, r}).symm
    obtain ⟨φ', hφ', hT_fac⟩ := hT_min.exists_ae_eq_comp (hL_suff.comp_measurableEquiv e)
    have hL_min_w : TauCeti.IsMinimalSufficientStatistic.{u, v, 0, w} P L :=
      exists_countable_subfamily_minimalSufficient_of_ae_seq_limit hf hlim
    have hT_suff : TauCeti.IsSufficientStatistic P T :=
      (TauCeti.isMinimalSufficientStatistic_def.{u, v, w, r}.mp hT_min).left
    obtain ⟨g, hg, hL_fac⟩ := hL_min_w.exists_ae_eq_comp hT_suff
    exact ⟨⟨φ' ∘ e, hφ'.comp e.measurable, hT_fac⟩, ⟨g, hg, hL_fac⟩⟩
  · rintro ⟨⟨φ, hφ, hT_eq⟩, ⟨g, hg, hL_eq⟩⟩
    have : Nonempty Θ := ⟨θs 0⟩
    have : IsProbabilityMeasure (TauCeti.countableMixture P θs) :=
      TauCeti.isProbabilityMeasure_countableMixture
    have hQ_d := TauCeti.HasDensity.countableMixture (fun n ↦ hf (θs n))
    have hdom : ∀ θ, P θ ≪ TauCeti.countableMixture P θs :=
      countableMixture_dominates_of_ae_seq_limit hf hlim
    have hLQ : L =ᵐ[TauCeti.countableMixture P θs] fun x ↦ g (T x) := by
      rw [Filter.EventuallyEq, ae_iff]
      exact TauCeti.countableMixture_apply_eq_zero_iff.mpr fun n ↦ ae_iff.mp (hL_eq (θs n))
    have hL_m : Measurable L :=
      measurable_pi_iff.mpr fun n ↦ (hf (θs n)).measurable.div hQ_d.measurable
    have hL_eq_mu_coord : ∀ n : ℕ, ∀ᵐ x ∂μ,
        0 < countableMixtureDensity f θs x → L x n = g (T x) n := by
      intro n
      let Nn : Set X := {x | L x n ≠ g (T x) n}
      have hNm : MeasurableSet Nn := by
        have hdiff : Measurable fun x ↦ L x n - g (T x) n :=
          ((measurable_pi_apply n).comp hL_m).sub (((measurable_pi_apply n).comp hg).comp hT)
        have heq : Nn = (fun x ↦ L x n - g (T x) n) ⁻¹' ({(0 : ℝ)}ᶜ) := by
          ext x
          simp [Nn, sub_eq_zero]
        rw [heq]
        exact hdiff (measurableSet_singleton 0).compl
      have hQn : (TauCeti.countableMixture P θs) Nn = 0 :=
        ae_iff.mp (hLQ.mono fun x hx ↦ congrFun hx n)
      rw [hQ_d.eq_withDensity, MeasureTheory.withDensity_apply _ hNm] at hQn
      have hzero := (MeasureTheory.setLIntegral_eq_zero_iff hNm
        (ENNReal.measurable_ofReal.comp hQ_d.measurable)).mp hQn
      filter_upwards [hzero] with x hx hq_pos
      by_contra hne
      exact hq_pos.not_ge (ENNReal.ofReal_eq_zero.mp (hx hne))
    have hL_eq_mu : ∀ᵐ x ∂μ, 0 < countableMixtureDensity f θs x → L x = g (T x) := by
      filter_upwards [ae_all_iff.mpr hL_eq_mu_coord] with x hx hq_pos
      funext n
      exact hx n hq_pos
    let Z : Set X := {x | countableMixtureDensity f θs x ≤ 0}
    have hZm : MeasurableSet Z := hQ_d.measurable measurableSet_Iic
    have hQZ : (TauCeti.countableMixture P θs) Z = 0 := by
      rw [hQ_d.eq_withDensity, MeasureTheory.withDensity_apply _ hZm]
      exact (MeasureTheory.setLIntegral_eq_zero_iff hZm
        (ENNReal.measurable_ofReal.comp hQ_d.measurable)).mpr
        (ae_of_all _ fun _ hx ↦ ENNReal.ofReal_eq_zero.mpr hx)
    have hnn_all : ∀ᵐ x ∂μ, ∀ n, 0 ≤ f (θs n) x := ae_all_iff.mpr fun n ↦ (hf (θs n)).ae_nonneg
    have hT_fac : ∀ θ, ∀ᵐ x ∂μ,
        f θ x = seqRatioRecovery idx (g (T x)) θ * countableMixtureDensity f θs x := by
      intro θ
      have hPZ : P θ Z = 0 := hdom θ hQZ
      rw [(hf θ).eq_withDensity, MeasureTheory.withDensity_apply _ hZm] at hPZ
      have hf_zero_Z := (MeasureTheory.setLIntegral_eq_zero_iff hZm
        (ENNReal.measurable_ofReal.comp (hf θ).measurable)).mp hPZ
      filter_upwards [hnn_all, hL_eq_mu, hlim θ, hf_zero_Z, (hf θ).ae_nonneg] with
          x hxnn hL_x hlim_x hfZ hxθ
      have hq_nn : 0 ≤ countableMixtureDensity f θs x := ENNReal.toReal_nonneg
      rcases lt_or_eq_of_le hq_nn with hq_pos | hq0
      · rw [← hL_x hq_pos]
        dsimp only [L]
        rw [seqRatioRecovery_eq_div hlim_x hq_pos hxnn, div_mul_cancel₀ _ hq_pos.ne']
      · have hf_zero : f θ x = 0 :=
          le_antisymm (ENNReal.ofReal_eq_zero.mp (hfZ hq0.symm.le)) hxθ
        rw [hf_zero, ← hq0, mul_zero]
    have hT_suff : TauCeti.IsSufficientStatistic P T :=
      TauCeti.isSufficientStatistic_of_exists_factorization P μ f hf T hT
        (fun θ s ↦ seqRatioRecovery idx (g s) θ) (countableMixtureDensity f θs)
        (fun θ ↦ ⟨((measurable_pi_iff.mp (measurable_seqRatioRecovery idx)) θ).comp hg,
          fun _ ↦ ENNReal.toReal_nonneg⟩)
        hQ_d.measurable hT_fac
    rw [TauCeti.isMinimalSufficientStatistic_def]
    refine ⟨hT_suff, fun S' _ U hU ↦ ?_⟩
    have hL_min_r : TauCeti.IsMinimalSufficientStatistic.{u, v, 0, r} P L :=
      exists_countable_subfamily_minimalSufficient_of_ae_seq_limit hf hlim
    obtain ⟨χ, hχ, hL_comp⟩ := hL_min_r.exists_ae_eq_comp hU
    exact ⟨φ ∘ χ, hφ.comp hχ, fun θ ↦ (hT_eq θ).trans ((hL_comp θ).fun_comp φ)⟩

end

end AllOfStatistics.Ch09
