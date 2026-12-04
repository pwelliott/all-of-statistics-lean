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
import AllOfStatistics.Ch03_Expectation
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Kernel.Disintegration.Map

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

end AllOfStatistics.Ch09
