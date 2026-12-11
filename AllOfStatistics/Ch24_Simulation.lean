/-
Copyright (c) 2026 All of Statistics Formalization Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: All of Statistics Formalization Contributors
-/
module

public import AllOfStatistics.Ch03_Expectation
public import AllOfStatistics.Ch04_Inequalities
public import AllOfStatistics.Ch05_Convergence
public import AllOfStatistics.Ch23_StochasticProcesses
public import TauCeti.Probability.Kernel.Invariance
public import TauCeti.Probability.Kernel.MetropolisHastings
public import TauCeti.Statistics.Bayes.MetropolisHastings

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Measure.TotalVariation.Integral
import TauCeti.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Probability.Kernel.Composition.MeasureCompProd
import TauCeti.Probability.Kernel.Composition.Power

/-!
# Chapter 24: Simulation Methods

Formalization of foundational Monte Carlo and MCMC results from Chapter 24 of Larry Wasserman's
*All of Statistics*:

* **Basic Monte Carlo** (Wasserman, Section 24.2): sample mean estimator `mcEstimate`,
  unbiasedness, variance reduction `Var(Î) = σ² / n`, almost sure convergence via SLLN, and
  asymptotic normality via the CLT.
* **Importance Sampling** (Wasserman, Section 24.3 & Theorem 24.5): importance-weighted estimator,
  unbiasedness, variance `Var(Î) = Var_g(h f / g) / n`, SLLN, CLT, and optimality of the
  proposal density `g*(x) = |h(x)| f(x) / ∫ |h(s)| f(s) dν`.
* **Metropolis–Hastings MCMC** (Wasserman, Section 24.4): general-kernel acceptance and
  reversibility (`ProbabilityTheory.Kernel.metropolisHastings`), continuous-density MH kernels
  (`mhDensityKernel`, detailed balance, stationarity & normalization w.r.t. density `f dν`,
  symmetric and independence proposal specializations, continuous-space Doeblin minorization
  total-variation geometric ergodicity and sample-average SLLN, countable discrete `L¹(π)`
  ergodicity), and finite-state MH ergodic convergence (`mh_ergodic_convergence`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace AllOfStatistics.Ch24

section BasicMonteCarlo

/-- **Basic Monte Carlo Estimator** (Wasserman, Section 24.2):
`Î_n = n⁻¹ ∑_{i < n} h(X_i)`. Takes the junk value `0` when `n = 0`. -/
noncomputable def mcEstimate {Ω α : Type*} (h : α → ℝ) (X : ℕ → Ω → α)
    (n : ℕ) (ω : Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, h (X i ω)

/-- **Unbiasedness of the Monte Carlo Estimator** (Wasserman, Section 24.2):
For `n ≥ 1` and identically distributed draws `X_i` with integrable `h(X_0)`,
`𝔼[Î_n] = 𝔼[h(X_0)]`. -/
theorem mcEstimate_unbiased {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} {h : α → ℝ} {X : ℕ → Ω → α}
    (hm : Measurable h) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hint : Integrable (fun ω ↦ h (X 0 ω)) μ) {n : ℕ} (hn : 0 < n) :
    μ[mcEstimate h X n] = μ[fun ω ↦ h (X 0 ω)] := by
  have hint_i : ∀ i, Integrable (fun ω ↦ h (X i ω)) μ := fun i ↦
    ((hident i).symm.comp hm).integrable_snd hint
  have heq_i : ∀ i, μ[fun ω ↦ h (X i ω)] = μ[fun ω ↦ h (X 0 ω)] := fun i ↦
    ((hident i).comp hm).integral_eq
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [mcEstimate, integral_const_mul]
  rw [integral_finsetSum _ (fun i _ ↦ hint_i i)]
  simp only [heq_i, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ hn_ne, one_mul]

/-- **Variance of the Monte Carlo Estimator** (Wasserman, Section 24.2):
For `n ≥ 1` and i.i.d. draws `X_i` with `h(X_0) ∈ L²`,
`Var(Î_n) = Var(h(X_0)) / n`. -/
theorem mcEstimate_variance {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {h : α → ℝ} {X : ℕ → Ω → α}
    (hm : Measurable h) (hindep : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hmem : MemLp (fun ω ↦ h (X 0 ω)) 2 μ) {n : ℕ} (hn : 0 < n) :
    Var[mcEstimate h X n; μ] = Var[fun ω ↦ h (X 0 ω); μ] / (n : ℝ) := by
  have hind_h : iIndepFun (fun i ω ↦ h (X i ω)) μ :=
    hindep.comp (fun _ ↦ h) (fun _ ↦ hm)
  have hident_h : ∀ i, IdentDistrib (fun ω ↦ h (X i ω)) (fun ω ↦ h (X 0 ω)) μ μ :=
    fun i ↦ (hident i).comp hm
  have hmem_i : ∀ i, MemLp (fun ω ↦ h (X i ω)) 2 μ := fun i ↦
    (hident_h i).symm.memLp_snd hmem
  have hmc_eq : mcEstimate h X n =
      fun ω ↦ (n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, fun ω' ↦ h (X i ω')) ω := by
    ext ω
    simp [mcEstimate]
  rw [hmc_eq, variance_const_mul]
  have hpair : ((Finset.range n : Finset ℕ) : Set ℕ).Pairwise
      fun i j ↦ (fun ω ↦ h (X i ω)) ⟂ᵢ[μ] (fun ω ↦ h (X j ω)) :=
    fun i _ j _ hij ↦ hind_h.indepFun hij
  rw [Ch03.variance_finset_sum_of_indep hpair (fun i _ ↦ hmem_i i)]
  have hvar_i : ∀ i, Var[fun ω ↦ h (X i ω); μ] = Var[fun ω ↦ h (X 0 ω); μ] :=
    fun i ↦ (hident_h i).variance_eq
  simp only [hvar_i, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp [hn_ne]

/-- **Almost Sure Convergence of Monte Carlo (SLLN)** (Wasserman, Section 24.2):
For i.i.d. draws `X_i` with integrable `h(X_0)`, `mcEstimate h X n → 𝔼[h(X_0)]` almost surely. -/
theorem mcEstimate_tendsto_ae {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {h : α → ℝ} {X : ℕ → Ω → α}
    (hm : Measurable h) (hindep : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hint : Integrable (fun ω ↦ h (X 0 ω)) μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ mcEstimate h X n ω) atTop (𝓝 μ[fun ω ↦ h (X 0 ω)]) := by
  have hind_h : iIndepFun (fun i ω ↦ h (X i ω)) μ :=
    hindep.comp (fun _ ↦ h) (fun _ ↦ hm)
  have hident_h : ∀ i, IdentDistrib (fun ω ↦ h (X i ω)) (fun ω ↦ h (X 0 ω)) μ μ :=
    fun i ↦ (hident i).comp hm
  have hslln := Ch05.strong_law_of_large_numbers hint
    (fun i j hij ↦ hind_h.indepFun hij) hident_h
  filter_upwards [hslln] with ω hω
  refine hω.congr fun n ↦ ?_
  simp only [mcEstimate]
  ring

/-- **Central Limit Theorem for Monte Carlo** (Wasserman, Section 24.2):
For i.i.d. draws `X_i` with `h(X_0) ∈ L²`,
`√n * (mcEstimate h X n - 𝔼[h(X_0)]) →ᵈ N(0, Var(h(X_0)))`. -/
theorem mcEstimate_clt {Ω Ω' α : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace α] {μ : Measure Ω} {μ' : Measure Ω'}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] {h : α → ℝ} {X : ℕ → Ω → α}
    {Z : Ω' → ℝ} (hm : Measurable h) (hindep : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hmem : MemLp (fun ω ↦ h (X 0 ω)) 2 μ)
    (hZ : HasLaw Z (gaussianReal 0 Var[fun ω ↦ h (X 0 ω); μ].toNNReal) μ') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) * (mcEstimate h X n ω - μ[fun ω ↦ h (X 0 ω)]))
      atTop Z (fun _ ↦ μ) μ' := by
  have hind_h : iIndepFun (fun i ω ↦ h (X i ω)) μ :=
    hindep.comp (fun _ ↦ h) (fun _ ↦ hm)
  have hident_h : ∀ i, IdentDistrib (fun ω ↦ h (X i ω)) (fun ω ↦ h (X 0 ω)) μ μ :=
    fun i ↦ (hident i).comp hm
  have hclt := Ch05.central_limit_theorem hmem hind_h hident_h hZ
  refine hclt.congr (fun n ↦ .of_forall fun ω ↦ ?_) EventuallyEq.rfl
  simp only [mcEstimate]
  ring_nf

end BasicMonteCarlo

section ImportanceSampling

/-- **Importance Sampling Weight / Rescaled Integrand** (Wasserman, Section 24.3):
`w(x) = h(x) * f(x) / g(x)`. -/
noncomputable def importanceWeight {α : Type*} (h f g : α → ℝ) (x : α) : ℝ :=
  h x * f x / g x

/-- **Importance Sampling Estimator** (Wasserman, Section 24.3):
`Î_n = n⁻¹ ∑_{i < n} h(X_i) f(X_i) / g(X_i)`. -/
noncomputable def importanceEstimate {Ω α : Type*} (h f g : α → ℝ)
    (X : ℕ → Ω → α) (n : ℕ) (ω : Ω) : ℝ :=
  mcEstimate (importanceWeight h f g) X n ω

/-- **Change of Measure Identity for Importance Sampling** (Wasserman, Section 24.3):
If `μ_g` has density `g` with respect to `ν` and `h x * f x ≠ 0 → 0 < g x` holds `ν`-a.e., then
`∫ (h * f / g) dμ_g = ∫ (h * f) dν`. -/
theorem importanceSampling_integral_eq {α : Type*} [MeasurableSpace α]
    {μ_g ν : Measure α} {h f g : α → ℝ}
    (hg : TauCeti.HasDensity μ_g ν g)
    (h_supp : ∀ᵐ x ∂ν, h x * f x ≠ 0 → 0 < g x) :
    ∫ x, importanceWeight h f g x ∂μ_g = ∫ x, h x * f x ∂ν := by
  rw [hg.integral_mul_eq]
  refine integral_congr_ae ?_
  filter_upwards [h_supp] with x hx
  by_cases hzero : h x * f x = 0
  · simp [importanceWeight, hzero]
  · have hgpos : g x ≠ 0 := (hx hzero).ne'
    simp [importanceWeight, div_mul_cancel₀ _ hgpos]

/-- **Unbiasedness of Importance Sampling** (Wasserman, Section 24.3):
If `n ≥ 1`, `X_i` are identically distributed with common law `μ_g` having density `g` under `ν`,
`h * f / g` is `μ_g`-integrable, and `g > 0` `ν`-a.e. on `{h * f ≠ 0}`, then
`𝔼[Î_n] = ∫ (h * f) dν`. -/
theorem importanceSampling_unbiased {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} {μ_g ν : Measure α} {h f g : α → ℝ} {X : ℕ → Ω → α}
    (hh : Measurable h) (hf : Measurable f) (hg : TauCeti.HasDensity μ_g ν g)
    (hX : ∀ i, HasLaw (X i) μ_g μ)
    (h_supp : ∀ᵐ x ∂ν, h x * f x ≠ 0 → 0 < g x)
    (hint : Integrable (importanceWeight h f g) μ_g) {n : ℕ} (hn : 0 < n) :
    μ[importanceEstimate h f g X n] = ∫ x, h x * f x ∂ν := by
  have hw_meas : Measurable (importanceWeight h f g) := (hh.mul hf).div hg.measurable
  have hident : ∀ i, IdentDistrib (X i) (X 0) μ μ := fun i ↦
    ⟨(hX i).aemeasurable, (hX 0).aemeasurable, by rw [(hX i).map_eq, (hX 0).map_eq]⟩
  have hint0 : Integrable (fun ω ↦ importanceWeight h f g (X 0 ω)) μ :=
    (integrable_map_measure hw_meas.aestronglyMeasurable (hX 0).aemeasurable).mp
      (by rwa [(hX 0).map_eq])
  dsimp only [importanceEstimate]
  rw [mcEstimate_unbiased hw_meas hident hint0 hn]
  change ∫ ω, importanceWeight h f g (X 0 ω) ∂μ = ∫ x, h x * f x ∂ν
  rw [← integral_map (hX 0).aemeasurable hw_meas.aestronglyMeasurable, (hX 0).map_eq]
  exact importanceSampling_integral_eq hg h_supp

/-- **Optimal Importance Sampling Proposal Density** (Wasserman, Theorem 24.5):
`g*(x) = |h(x)| f(x) / ∫ |h(s)| f(s) dν`. -/
noncomputable def optimalImportanceDensity {α : Type*} [MeasurableSpace α]
    (ν : Measure α) (h f : α → ℝ) (x : α) : ℝ :=
  |h x| * f x / ∫ s, |h s| * f s ∂ν

/-- The optimal importance density `g*` is everywhere nonnegative when `f ≥ 0` and
`∫ |h| f dν ≥ 0`. -/
theorem optimalImportanceDensity_nonneg {α : Type*} [MeasurableSpace α]
    (ν : Measure α) {h f : α → ℝ} (hf : ∀ x, 0 ≤ f x) (hint : 0 ≤ ∫ s, |h s| * f s ∂ν)
    (x : α) :
    0 ≤ optimalImportanceDensity ν h f x :=
  div_nonneg (mul_nonneg (abs_nonneg _) (hf x)) hint

/-- The optimal importance density `g*` integrates to `1` when `∫ |h| f dν > 0`. -/
theorem integral_optimalImportanceDensity_eq_one {α : Type*} [MeasurableSpace α]
    (ν : Measure α) {h f : α → ℝ}
    (hc : 0 < ∫ s, |h s| * f s ∂ν) :
    ∫ x, optimalImportanceDensity ν h f x ∂ν = 1 := by
  simp only [optimalImportanceDensity, div_eq_mul_inv, integral_mul_const]
  exact mul_inv_cancel₀ hc.ne'

/-- `ν.withDensity (ofReal ∘ optimalImportanceDensity ν h f)` is a probability measure whenever
`f ≥ 0`, `|h| * f` is `ν`-integrable, `f` and `h` are measurable, and `∫ |h| f dν > 0`. -/
theorem isProbabilityMeasure_optimalImportance {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {h f : α → ℝ} (hh : Measurable h) (hf : Measurable f)
    (hf_nn : ∀ x, 0 ≤ f x) (hint : Integrable (fun s ↦ |h s| * f s) ν)
    (hc : 0 < ∫ s, |h s| * f s ∂ν) :
    IsProbabilityMeasure
      (ν.withDensity fun x ↦ ENNReal.ofReal (optimalImportanceDensity ν h f x)) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ .univ, Measure.restrict_univ]
  have hmeas : Measurable (optimalImportanceDensity ν h f) :=
    (continuous_abs.measurable.comp hh |>.mul hf).div_const _
  have hint_g : Integrable (optimalImportanceDensity ν h f) ν :=
    hint.div_const _
  have hnn : ∀ᵐ x ∂ν, 0 ≤ optimalImportanceDensity ν h f x :=
    ae_of_all _ fun x ↦ optimalImportanceDensity_nonneg ν hf_nn hc.le x
  rw [← ofReal_integral_eq_lintegral_ofReal hint_g hnn,
    integral_optimalImportanceDensity_eq_one ν hc, ENNReal.ofReal_one]

/-- **Lower Bound on Importance Sampling Second Moment** (Wasserman, Theorem 24.5):
For any probability measure `μ_g` with density `g` under `ν` satisfying `h f ≠ 0 → g > 0`
`ν`-a.e., and `f ≥ 0`, any `importanceWeight h f g ∈ L²(μ_g)` satisfies
`(∫ |h| * f dν)² ≤ ∫ (h * f / g)² dμ_g`. -/
theorem importanceSampling_second_moment_ge {α : Type*} [MeasurableSpace α]
    {μ_g ν : Measure α} [IsProbabilityMeasure μ_g] {h f g : α → ℝ}
    (hg : TauCeti.HasDensity μ_g ν g) (hf_nn : ∀ x, 0 ≤ f x)
    (h_supp : ∀ᵐ x ∂ν, h x * f x ≠ 0 → 0 < g x)
    (hw : MemLp (importanceWeight h f g) 2 μ_g) :
    (∫ x, |h x| * f x ∂ν) ^ 2 ≤ ∫ x, (importanceWeight h f g x) ^ 2 ∂μ_g := by
  have hj := Ch04.sq_expectation_le_expectation_sq hw.abs
  simp only [Pi.abs_apply, sq_abs] at hj
  have habs_int : ∫ x, |importanceWeight h f g x| ∂μ_g = ∫ x, |h x| * f x ∂ν := by
    rw [hg.integral_mul_eq]
    refine integral_congr_ae ?_
    filter_upwards [hg.ae_nonneg, h_supp] with x hgx hsx
    by_cases hzero : h x * f x = 0
    · have h0' : |h x| * f x = 0 := by
        rw [← abs_of_nonneg (hf_nn x), ← abs_mul, hzero, abs_zero]
      simp [importanceWeight, hzero, h0']
    · have hgpos : 0 < g x := hsx hzero
      have habs : |h x * f x / g x| = |h x| * f x / g x := by
        rw [abs_div, abs_mul, abs_of_nonneg (hf_nn x), abs_of_pos hgpos]
      rw [importanceWeight, habs, div_mul_cancel₀ _ hgpos.ne']
  rw [habs_int] at hj
  exact hj

/-- **Optimal Importance Sampling Achieves the Lower Bound** (Wasserman, Theorem 24.5):
Under `μ_{g*}` with density `g*(x) = |h(x)| f(x) / ∫ |h| f dν`, the second moment of
`h * f / g*` equals `(∫ |h| f dν)²`. -/
theorem importanceSampling_optimal_second_moment {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {h f : α → ℝ} (hh : Measurable h) (hf : Measurable f)
    (hf_nn : ∀ x, 0 ≤ f x) (hc : 0 < ∫ s, |h s| * f s ∂ν) :
    let gStar := optimalImportanceDensity ν h f
    let μStar := ν.withDensity fun x ↦ ENNReal.ofReal (gStar x)
    ∫ x, (importanceWeight h f gStar x) ^ 2 ∂μStar = (∫ x, |h x| * f x ∂ν) ^ 2 := by
  intro gStar μStar
  have hmeas_g : Measurable gStar := (continuous_abs.measurable.comp hh |>.mul hf).div_const _
  have hnn_g : 0 ≤ᵐ[ν] gStar := ae_of_all _ fun x ↦
    optimalImportanceDensity_nonneg ν hf_nn hc.le x
  have hdens : TauCeti.HasDensity μStar ν gStar :=
    TauCeti.hasDensity_withDensity_ofReal hmeas_g hnn_g
  rw [hdens.integral_mul_eq]
  set c : ℝ := ∫ s, |h s| * f s ∂ν
  have heq : (fun x ↦ (importanceWeight h f gStar x) ^ 2 * gStar x) =
      fun x ↦ c * (|h x| * f x) := by
    ext x
    by_cases hx : |h x| * f x = 0
    · have hf_mul : h x * f x = 0 := by
        have h' : |h x * f x| = 0 := by
          rw [abs_mul, abs_of_nonneg (hf_nn x), hx]
        exact abs_eq_zero.mp h'
      simp [importanceWeight, gStar, optimalImportanceDensity, hx, hf_mul]
    · have hne_abs : |h x| ≠ 0 := fun ha ↦ hx (by simp [ha])
      have hne_f : f x ≠ 0 := fun hb ↦ hx (by simp [hb])
      have h_sq : (h x) ^ 2 = (|h x|) ^ 2 := (sq_abs (h x)).symm
      simp only [importanceWeight, gStar, optimalImportanceDensity]
      have : (h x * f x / (|h x| * f x / c)) ^ 2 * (|h x| * f x / c) =
          c * (|h x| * f x) := by
        calc (h x * f x / (|h x| * f x / c)) ^ 2 * (|h x| * f x / c)
            = ((h x * f x) ^ 2 / ((|h x| * f x) ^ 2 / c ^ 2)) * (|h x| * f x / c) := by
                rw [div_pow, div_pow]
          _ = ((h x) ^ 2 * (f x) ^ 2 / ((|h x|) ^ 2 * (f x) ^ 2 / c ^ 2)) *
                (|h x| * f x / c) := by
                ring_nf
          _ = (c ^ 2) * (|h x| * f x / c) := by
                rw [h_sq]
                field_simp [hne_abs, hne_f, hc.ne']
          _ = c * (|h x| * f x) := by
                field_simp [hc.ne']
      exact this
  rw [heq, integral_const_mul]
  ring

/-- **Variance Optimality of `g*` in Importance Sampling** (Wasserman, Theorem 24.5):
Among all probability densities `g` dominating `{h * f ≠ 0}` whose importance weight lies in
`L²(μ_g)`, `g*(x) = |h(x)| f(x) / ∫ |h| f dν` minimizes both the second moment and variance of
`h(X) f(X) / g(X)`. -/
theorem importanceSampling_optimal_variance {α : Type*} [MeasurableSpace α]
    {μ_g ν : Measure α} [IsProbabilityMeasure μ_g] {h f g : α → ℝ}
    (hh : Measurable h) (hf : Measurable f) (hf_nn : ∀ x, 0 ≤ f x)
    (hint : Integrable (fun s ↦ |h s| * f s) ν) (hc : 0 < ∫ s, |h s| * f s ∂ν)
    (hg : TauCeti.HasDensity μ_g ν g)
    (h_supp : ∀ᵐ x ∂ν, h x * f x ≠ 0 → 0 < g x)
    (hw : MemLp (importanceWeight h f g) 2 μ_g) :
    let gStar := optimalImportanceDensity ν h f
    let μStar := ν.withDensity fun x ↦ ENNReal.ofReal (gStar x)
    Var[importanceWeight h f gStar; μStar] ≤ Var[importanceWeight h f g; μ_g] := by
  intro gStar μStar
  have hprobStar : IsProbabilityMeasure μStar :=
    isProbabilityMeasure_optimalImportance hh hf hf_nn hint hc
  have hmeas_gStar : Measurable gStar :=
    (continuous_abs.measurable.comp hh |>.mul hf).div_const _
  have hnn_gStar : 0 ≤ᵐ[ν] gStar := ae_of_all _ fun x ↦
    optimalImportanceDensity_nonneg ν hf_nn hc.le x
  have hdensStar : TauCeti.HasDensity μStar ν gStar :=
    TauCeti.hasDensity_withDensity_ofReal hmeas_gStar hnn_gStar
  have hsuppStar : ∀ᵐ x ∂ν, h x * f x ≠ 0 → 0 < gStar x := by
    filter_upwards with x hne
    have hpos_abs : 0 < |h x| := abs_pos.mpr (left_ne_zero_of_mul hne)
    have hpos_f : 0 < f x := lt_of_le_of_ne (hf_nn x) (Ne.symm (right_ne_zero_of_mul hne))
    exact div_pos (mul_pos hpos_abs hpos_f) hc
  have hwStar_meas : Measurable (importanceWeight h f gStar) :=
    (hh.mul hf).div hmeas_gStar
  have hwStar_mem : MemLp (importanceWeight h f gStar) 2 μStar := by
    rw [memLp_two_iff_integrable_sq hwStar_meas.aestronglyMeasurable]
    rw [hdensStar.integrable_iff]
    set c : ℝ := ∫ s, |h s| * f s ∂ν
    have heq_int : (fun x ↦ gStar x • (importanceWeight h f gStar x) ^ 2) =
        fun x ↦ c * (|h x| * f x) := by
      ext x
      simp only [smul_eq_mul, mul_comm (gStar x)]
      by_cases hx : |h x| * f x = 0
      · have hf_mul : h x * f x = 0 := by
          have h' : |h x * f x| = 0 := by
            rw [abs_mul, abs_of_nonneg (hf_nn x), hx]
          exact abs_eq_zero.mp h'
        simp [importanceWeight, gStar, optimalImportanceDensity, hx, hf_mul]
      · have hne_abs : |h x| ≠ 0 := fun ha ↦ hx (by simp [ha])
        have hne_f : f x ≠ 0 := fun hb ↦ hx (by simp [hb])
        have h_sq : (h x) ^ 2 = (|h x|) ^ 2 := (sq_abs (h x)).symm
        have hc_def : c = ∫ s, |h s| * f s ∂ν := rfl
        simp only [importanceWeight, gStar, optimalImportanceDensity]
        rw [div_pow, div_pow, mul_pow, mul_pow, h_sq, hc_def]
        field_simp [hne_abs, hne_f, hc.ne']
    rw [heq_int]
    exact hint.const_mul c
  have : IsProbabilityMeasure μStar := hprobStar
  rw [variance_eq_sub hwStar_mem, variance_eq_sub hw]
  have hmeanStar : μStar[importanceWeight h f gStar] = ∫ x, h x * f x ∂ν :=
    importanceSampling_integral_eq hdensStar hsuppStar
  have hmean : μ_g[importanceWeight h f g] = ∫ x, h x * f x ∂ν :=
    importanceSampling_integral_eq hg h_supp
  change (∫ x, importanceWeight h f gStar x ^ 2 ∂μStar) -
      (μStar[importanceWeight h f gStar]) ^ 2 ≤
      (∫ x, importanceWeight h f g x ^ 2 ∂μ_g) - (μ_g[importanceWeight h f g]) ^ 2
  rw [hmeanStar, hmean, importanceSampling_optimal_second_moment hh hf hf_nn hc]
  exact sub_le_sub_right (importanceSampling_second_moment_ge hg hf_nn h_supp hw) _

/-- **Variance of Importance Sampling Estimator** (Wasserman, Section 24.3):
for i.i.d. draws `X_i ~ μ_g` with `importanceWeight h f g ∈ L²(μ_g)` and `n ≥ 1`,
`Var(Î_n) = Var_{μ_g}(h f / g) / n`. -/
theorem importanceSampling_variance {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {μ_g ν : Measure α} {h f g : α → ℝ}
    {X : ℕ → Ω → α} (hh : Measurable h) (hf : Measurable f)
    (hg : TauCeti.HasDensity μ_g ν g) (hindep : iIndepFun X μ)
    (hX : ∀ i, HasLaw (X i) μ_g μ) (hmem : MemLp (importanceWeight h f g) 2 μ_g)
    {n : ℕ} (hn : 0 < n) :
    Var[importanceEstimate h f g X n; μ] = Var[importanceWeight h f g; μ_g] / (n : ℝ) := by
  have hw_meas : Measurable (importanceWeight h f g) := (hh.mul hf).div hg.measurable
  have hident : ∀ i, IdentDistrib (X i) (X 0) μ μ := fun i ↦
    ⟨(hX i).aemeasurable, (hX 0).aemeasurable, by rw [(hX i).map_eq, (hX 0).map_eq]⟩
  have hmem0 : MemLp (fun ω ↦ importanceWeight h f g (X 0 ω)) 2 μ := by
    rw [← Function.comp_def, ← memLp_map_measure_iff hw_meas.aestronglyMeasurable
      (hX 0).aemeasurable, (hX 0).map_eq]
    exact hmem
  change Var[mcEstimate (importanceWeight h f g) X n; μ] = _
  rw [mcEstimate_variance hw_meas hindep hident hmem0 hn]
  have hvar0 : Var[fun ω ↦ importanceWeight h f g (X 0 ω); μ] =
      Var[importanceWeight h f g; μ_g] := by
    rw [← (hX 0).map_eq, variance_map hw_meas.aemeasurable (hX 0).aemeasurable]
    rfl
  rw [hvar0]

/-- **Second Moment of Importance Sampling Weight** (Wasserman, Section 24.3):
`∫ (h * f / g)² dμ_g = ∫ h² f² / g dν` when `g > 0` `ν`-a.e. on `{h * f ≠ 0}`. -/
theorem importanceSampling_second_moment_eq {α : Type*} [MeasurableSpace α]
    {μ_g ν : Measure α} {h f g : α → ℝ}
    (hg : TauCeti.HasDensity μ_g ν g)
    (h_supp : ∀ᵐ x ∂ν, h x * f x ≠ 0 → 0 < g x) :
    ∫ x, (importanceWeight h f g x) ^ 2 ∂μ_g =
      ∫ x, (h x) ^ 2 * (f x) ^ 2 / g x ∂ν := by
  rw [hg.integral_mul_eq]
  refine integral_congr_ae ?_
  filter_upwards [h_supp] with x hx
  by_cases hzero : h x * f x = 0
  · rcases mul_eq_zero.mp hzero with hh | hf
    · simp [importanceWeight, hh]
    · simp [importanceWeight, hf]
  · have hgpos : g x ≠ 0 := (hx hzero).ne'
    simp only [importanceWeight, div_pow, mul_pow]
    field_simp [hgpos]

/-- **Explicit Integral Variance Formula for Importance Sampling** (Wasserman, Section 24.3):
for i.i.d. draws `X_i ~ μ_g` with `h * f / g ∈ L²(μ_g)`, `g > 0` `ν`-a.e. on `{h * f ≠ 0}`,
and `n ≥ 1`, `Var(Î_n) = ((∫ h² f² / g dν) - (∫ h f dν)²) / n`. -/
theorem importanceSampling_variance_eq_integral {Ω α : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {μ_g ν : Measure α} {h f g : α → ℝ}
    {X : ℕ → Ω → α} (hh : Measurable h) (hf : Measurable f)
    (hg : TauCeti.HasDensity μ_g ν g) (hindep : iIndepFun X μ)
    (hX : ∀ i, HasLaw (X i) μ_g μ)
    (h_supp : ∀ᵐ x ∂ν, h x * f x ≠ 0 → 0 < g x)
    (hmem : MemLp (importanceWeight h f g) 2 μ_g)
    {n : ℕ} (hn : 0 < n) :
    Var[importanceEstimate h f g X n; μ] =
      ((∫ x, (h x) ^ 2 * (f x) ^ 2 / g x ∂ν) - (∫ x, h x * f x ∂ν) ^ 2) / (n : ℝ) := by
  have : IsProbabilityMeasure μ_g := ⟨by
    rw [← (hX 0).map_eq, Measure.map_apply_of_aemeasurable (hX 0).aemeasurable .univ,
      Set.preimage_univ, measure_univ]⟩
  rw [importanceSampling_variance hh hf hg hindep hX hmem hn, variance_eq_sub hmem]
  change ((∫ x, importanceWeight h f g x ^ 2 ∂μ_g) -
      (∫ x, importanceWeight h f g x ∂μ_g) ^ 2) / (n : ℝ) = _
  rw [importanceSampling_second_moment_eq hg h_supp, importanceSampling_integral_eq hg h_supp]

/-- **Almost Sure Convergence of Importance Sampling (SLLN)** (Wasserman, Section 24.3):
for i.i.d. draws `X_i ~ μ_g` with `importanceWeight h f g ∈ L¹(μ_g)` and `h f ≠ 0 → g > 0`
`ν`-a.e., `importanceEstimate h f g X n → ∫ h f dν` almost surely. -/
theorem importanceSampling_tendsto_ae {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {μ_g ν : Measure α} {h f g : α → ℝ}
    {X : ℕ → Ω → α} (hh : Measurable h) (hf : Measurable f)
    (hg : TauCeti.HasDensity μ_g ν g) (hindep : iIndepFun X μ)
    (hX : ∀ i, HasLaw (X i) μ_g μ)
    (h_supp : ∀ᵐ x ∂ν, h x * f x ≠ 0 → 0 < g x)
    (hint : Integrable (importanceWeight h f g) μ_g) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ importanceEstimate h f g X n ω) atTop
      (𝓝 (∫ x, h x * f x ∂ν)) := by
  have hw_meas : Measurable (importanceWeight h f g) := (hh.mul hf).div hg.measurable
  have hident : ∀ i, IdentDistrib (X i) (X 0) μ μ := fun i ↦
    ⟨(hX i).aemeasurable, (hX 0).aemeasurable, by rw [(hX i).map_eq, (hX 0).map_eq]⟩
  have hint0 : Integrable (fun ω ↦ importanceWeight h f g (X 0 ω)) μ :=
    (integrable_map_measure hw_meas.aestronglyMeasurable (hX 0).aemeasurable).mp
      (by rwa [(hX 0).map_eq])
  have hmean0 : μ[fun ω ↦ importanceWeight h f g (X 0 ω)] = ∫ x, h x * f x ∂ν := by
    change ∫ ω, importanceWeight h f g (X 0 ω) ∂μ = ∫ x, h x * f x ∂ν
    rw [← integral_map (hX 0).aemeasurable hw_meas.aestronglyMeasurable, (hX 0).map_eq]
    exact importanceSampling_integral_eq hg h_supp
  simpa only [importanceEstimate, hmean0] using mcEstimate_tendsto_ae hw_meas hindep hident hint0

/-- **Central Limit Theorem for Importance Sampling** (Wasserman, Section 24.3):
for i.i.d. draws `X_i ~ μ_g` with `importanceWeight h f g ∈ L²(μ_g)` and `h f ≠ 0 → g > 0`
`ν`-a.e., `√n * (importanceEstimate h f g X n - ∫ h f dν) →ᵈ N(0, Var_{μ_g}(h f / g))`. -/
theorem importanceSampling_clt {Ω Ω' α : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace α] {μ : Measure Ω} {μ' : Measure Ω'}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] {μ_g ν : Measure α}
    {h f g : α → ℝ} {X : ℕ → Ω → α} {Z : Ω' → ℝ}
    (hh : Measurable h) (hf : Measurable f) (hg : TauCeti.HasDensity μ_g ν g)
    (hindep : iIndepFun X μ) (hX : ∀ i, HasLaw (X i) μ_g μ)
    (h_supp : ∀ᵐ x ∂ν, h x * f x ≠ 0 → 0 < g x)
    (hmem : MemLp (importanceWeight h f g) 2 μ_g)
    (hZ : HasLaw Z (gaussianReal 0 Var[importanceWeight h f g; μ_g].toNNReal) μ') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) * (importanceEstimate h f g X n ω - ∫ x, h x * f x ∂ν))
      atTop Z (fun _ ↦ μ) μ' := by
  have hw_meas : Measurable (importanceWeight h f g) := (hh.mul hf).div hg.measurable
  have hident : ∀ i, IdentDistrib (X i) (X 0) μ μ := fun i ↦
    ⟨(hX i).aemeasurable, (hX 0).aemeasurable, by rw [(hX i).map_eq, (hX 0).map_eq]⟩
  have hmem0 : MemLp (fun ω ↦ importanceWeight h f g (X 0 ω)) 2 μ := by
    rw [← Function.comp_def, ← memLp_map_measure_iff hw_meas.aestronglyMeasurable
      (hX 0).aemeasurable, (hX 0).map_eq]
    exact hmem
  have hmean0 : μ[fun ω ↦ importanceWeight h f g (X 0 ω)] = ∫ x, h x * f x ∂ν := by
    change ∫ ω, importanceWeight h f g (X 0 ω) ∂μ = ∫ x, h x * f x ∂ν
    rw [← integral_map (hX 0).aemeasurable hw_meas.aestronglyMeasurable, (hX 0).map_eq]
    exact importanceSampling_integral_eq hg h_supp
  have hvar0 : Var[fun ω ↦ importanceWeight h f g (X 0 ω); μ] =
      Var[importanceWeight h f g; μ_g] := by
    rw [← (hX 0).map_eq, variance_map hw_meas.aemeasurable (hX 0).aemeasurable]
    rfl
  rw [← hvar0] at hZ
  have hclt := mcEstimate_clt hw_meas hindep hident hmem0 hZ
  simpa only [importanceEstimate, hmean0] using hclt

end ImportanceSampling

section MetropolisHastings

/-- **Markov Property of General Metropolis–Hastings Kernel** (Wasserman, Section 24.4):
If `Q` is a Markov proposal kernel and acceptance probabilities satisfy `a x y ≤ 1`, then
`Q.metropolisHastings a` is a Markov kernel. -/
theorem metropolisHastings_isMarkovKernel {X : Type*} [MeasurableSpace X]
    (Q : Kernel X X) [IsMarkovKernel Q] {a : X → X → ℝ≥0∞} (ha : ∀ x y, a x y ≤ 1) :
    IsMarkovKernel (Q.metropolisHastings a) :=
  Kernel.isMarkovKernel_metropolisHastings Q ha

/-- **Reversibility of General Metropolis–Hastings Kernel** (Wasserman, Section 24.4):
`Q.metropolisHastings a` is reversible with respect to `π` if and only if its accepted proposal
part `Q.withDensity a` is reversible with respect to `π`. -/
theorem metropolisHastings_isReversible_iff {X : Type*} [MeasurableSpace X]
    (Q : Kernel X X) [IsSFiniteKernel Q] (a : X → X → ℝ≥0∞) (π : Measure X) :
    (Q.metropolisHastings a).IsReversible π ↔ (Q.withDensity a).IsReversible π :=
  Kernel.isReversible_metropolisHastings_iff Q a π

/-- **Stationarity of Reversible Metropolis–Hastings Kernel** (Wasserman, Section 24.4):
Whenever `Q` is Markov, `a ≤ 1`, and the accepted proposal part `Q.withDensity a` satisfies
detailed balance with respect to `π`, `π` is invariant (stationary) for
`Q.metropolisHastings a`. -/
theorem metropolisHastings_invariant_of_reversible {X : Type*} [MeasurableSpace X]
    (Q : Kernel X X) [IsMarkovKernel Q] {a : X → X → ℝ≥0∞} (ha : ∀ x y, a x y ≤ 1)
    {π : Measure X} (hrev : (Q.withDensity a).IsReversible π) :
    (Q.metropolisHastings a).Invariant π := by
  have : IsMarkovKernel (Q.metropolisHastings a) :=
    Kernel.isMarkovKernel_metropolisHastings Q ha
  exact ((Kernel.isReversible_metropolisHastings_iff Q a π).2 hrev).invariant

/-- **Nonnegativity of Metropolis–Hastings Acceptance Probability** (Wasserman, Section 24.4):
For nonnegative target weights `π` and proposal entries `q`,
`0 ≤ TauCeti.metropolisAcceptance π q x y ≤ 1`. -/
theorem mh_acceptance_bounds {ι : Type*} {π : ι → ℝ} {q : Matrix ι ι ℝ} {x y : ι}
    (hx : 0 ≤ π x) (hy : 0 ≤ π y) (hxy : 0 ≤ q x y) (hyx : 0 ≤ q y x) :
    0 ≤ TauCeti.metropolisAcceptance π q x y ∧ TauCeti.metropolisAcceptance π q x y ≤ 1 :=
  ⟨TauCeti.metropolisAcceptance_nonneg hx hy hxy hyx,
    TauCeti.metropolisAcceptance_le_one π q x y⟩

/-- **Detailed Balance for Finite-State Metropolis–Hastings** (Wasserman, Section 24.4):
For nonnegative target weights `π` and proposal matrix `q`, the Metropolis–Hastings transition
matrix satisfies `π(x) P(x, y) = π(y) P(y, x)`. -/
theorem mh_detailed_balance {ι : Type*} [Fintype ι] [DecidableEq ι]
    {π : ι → ℝ} {q : Matrix ι ι ℝ} {x y : ι}
    (hx : 0 ≤ π x) (hy : 0 ≤ π y) (hxy : 0 ≤ q x y) (hyx : 0 ≤ q y x) :
    π x * TauCeti.metropolisHastingsMatrix π q x y =
      π y * TauCeti.metropolisHastingsMatrix π q y x :=
  TauCeti.mul_metropolisHastingsMatrix_comm hx hy hxy hyx

/-- **Finite-State Metropolis–Hastings Kernel is Markov** (Wasserman, Section 24.4). -/
theorem mh_kernel_isMarkov {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {π : ι → ℝ} {q : Matrix ι ι ℝ} (hπ : 0 ≤ π)
    (hq : ∀ x y, 0 ≤ q x y) (hq₁ : ∀ x, ∑ y, q x y ≤ 1) :
    IsMarkovKernel (TauCeti.metropolisHastingsKernel π q) :=
  TauCeti.isMarkovKernel_metropolisHastingsKernel hπ hq hq₁

/-- **Reversibility of Finite-State Metropolis–Hastings Kernel** (Wasserman, Section 24.4):
The Metropolis–Hastings kernel satisfies detailed balance with respect to the weighted measure
`∑ x, ofReal (π x) • δ_x`. -/
theorem mh_kernel_isReversible {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {π : ι → ℝ} {q : Matrix ι ι ℝ} (hq : ∀ x y, 0 ≤ q x y) :
    (TauCeti.metropolisHastingsKernel π q).IsReversible
      (∑ x, ENNReal.ofReal (π x) • Measure.dirac x) :=
  TauCeti.isReversible_metropolisHastingsKernel hq

/-- **Stationarity of Finite-State Metropolis–Hastings Kernel** (Wasserman, Section 24.4):
For nonnegative weights `π` and a nonnegative proposal whose rows sum to at most `1`, the
target weight measure `∑ x, ofReal (π x) • δ_x` is stationary (invariant) for
`TauCeti.metropolisHastingsKernel π q`. -/
theorem mh_kernel_invariant {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {π : ι → ℝ} {q : Matrix ι ι ℝ} (hπ : 0 ≤ π)
    (hq : ∀ x y, 0 ≤ q x y) (hq₁ : ∀ x, ∑ y, q x y ≤ 1) :
    (TauCeti.metropolisHastingsKernel π q).Invariant
      (∑ x, ENNReal.ofReal (π x) • Measure.dirac x) := by
  have : IsMarkovKernel (TauCeti.metropolisHastingsKernel π q) :=
    TauCeti.isMarkovKernel_metropolisHastingsKernel hπ hq hq₁
  exact (TauCeti.isReversible_metropolisHastingsKernel hq).invariant

/-- **Continuous-Density Metropolis–Hastings Acceptance Probability** (Wasserman, Section 24.4):
for target density `f` and proposal density `q(x, y)`,
`α(x, y) = min 1 ((f y * q y x) / (f x * q x y))` (taking `0` when `f x * q x y = 0`). -/
noncomputable def mhDensityAcceptance {X : Type*} (f : X → ℝ) (q : X → X → ℝ) (x y : X) : ℝ :=
  min 1 ((f y * q y x) / (f x * q x y))

/-- For nonnegative densities `f` and `q`, `0 ≤ mhDensityAcceptance f q x y ≤ 1`. -/
theorem mhDensityAcceptance_bounds {X : Type*} {f : X → ℝ} {q : X → X → ℝ} {x y : X}
    (hfx : 0 ≤ f x) (hfy : 0 ≤ f y) (hqxy : 0 ≤ q x y) (hqyx : 0 ≤ q y x) :
    0 ≤ mhDensityAcceptance f q x y ∧ mhDensityAcceptance f q x y ≤ 1 :=
  ⟨le_min zero_le_one (div_nonneg (mul_nonneg hfy hqyx) (mul_nonneg hfx hqxy)), min_le_left _ _⟩

/-- **Detailed-Balance Flux Identity for Continuous Densities** (Wasserman, Section 24.4):
for nonnegative `f, q`, `f(x) q(x, y) α(x, y) = min (f(x) q(x, y)) (f(y) q(y, x))`. -/
theorem mhDensity_flux_eq_min {X : Type*} {f : X → ℝ} {q : X → X → ℝ} {x y : X}
    (hfx : 0 ≤ f x) (hfy : 0 ≤ f y) (hqxy : 0 ≤ q x y) (hqyx : 0 ≤ q y x) :
    f x * q x y * mhDensityAcceptance f q x y = min (f x * q x y) (f y * q y x) := by
  by_cases h0 : f x * q x y = 0
  · simp [mhDensityAcceptance, h0, min_eq_left (mul_nonneg hfy hqyx)]
  · have hpos : 0 ≤ f x * q x y := mul_nonneg hfx hqxy
    simp only [mhDensityAcceptance, mul_min_of_nonneg _ _ hpos, mul_one, mul_div_cancel₀ _ h0]

/-- **Symmetry of the Accepted Continuous-Density Flux** (Wasserman, Section 24.4):
`f(x) q(x, y) α(x, y) = f(y) q(y, x) α(y, x)`. -/
theorem mhDensity_flux_symm {X : Type*} {f : X → ℝ} {q : X → X → ℝ} {x y : X}
    (hfx : 0 ≤ f x) (hfy : 0 ≤ f y) (hqxy : 0 ≤ q x y) (hqyx : 0 ≤ q y x) :
    f x * q x y * mhDensityAcceptance f q x y = f y * q y x * mhDensityAcceptance f q y x := by
  rw [mhDensity_flux_eq_min hfx hfy hqxy hqyx, mhDensity_flux_eq_min hfy hfx hqyx hqxy, min_comm]

/-- **Proposal Kernel with Transition Density `q(x, ·)` wrt Reference Measure `ν`**
(Wasserman, Section 24.4). -/
noncomputable def mhDensityProposalKernel {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [SFinite ν] (q : X → X → ℝ) : Kernel X X :=
  (Kernel.const X ν).withDensity fun x y ↦ ENNReal.ofReal (q x y)

instance isSFiniteKernel_mhDensityProposalKernel {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [SFinite ν] (q : X → X → ℝ) :
    IsSFiniteKernel (mhDensityProposalKernel ν q) :=
  Kernel.IsSFiniteKernel.withDensity _ fun _ _ ↦ ENNReal.ofReal_ne_top

/-- When `y ↦ ENNReal.ofReal (q x y)` integrates to `1` wrt `ν` for every `x`,
`mhDensityProposalKernel ν q` is a Markov kernel. -/
theorem isMarkovKernel_mhDensityProposalKernel {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [SFinite ν] {q : X → X → ℝ}
    (hq_meas : Measurable (Function.uncurry q))
    (hq_int : ∀ x, ∫⁻ y, ENNReal.ofReal (q x y) ∂ν = 1) :
    IsMarkovKernel (mhDensityProposalKernel ν q) := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  have hq_enn : Measurable (Function.uncurry fun x y ↦ ENNReal.ofReal (q x y)) :=
    ENNReal.measurable_ofReal.comp hq_meas
  rw [mhDensityProposalKernel, Kernel.withDensity_apply' _ hq_enn]
  simpa using hq_int x

/-- **Continuous-Density Metropolis–Hastings Kernel** (Wasserman, Section 24.4):
proposal density `q(x, y)` wrt `ν` paired with acceptance probability `mhDensityAcceptance f q`. -/
noncomputable def mhDensityKernel {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [SFinite ν] (f : X → ℝ) (q : X → X → ℝ) : Kernel X X :=
  (mhDensityProposalKernel ν q).metropolisHastings
    fun x y ↦ ENNReal.ofReal (mhDensityAcceptance f q x y)

/-- **Markov Property of Continuous-Density Metropolis–Hastings** (Wasserman, Section 24.4):
whenever `q(x, ·)` is a valid Markov density wrt `ν`, `mhDensityKernel ν f q` is Markov. -/
theorem mhDensityKernel_isMarkov {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [SFinite ν] (f : X → ℝ) {q : X → X → ℝ}
    (hq_meas : Measurable (Function.uncurry q))
    (hq_int : ∀ x, ∫⁻ y, ENNReal.ofReal (q x y) ∂ν = 1) :
    IsMarkovKernel (mhDensityKernel ν f q) := by
  let : IsMarkovKernel (mhDensityProposalKernel ν q) :=
    isMarkovKernel_mhDensityProposalKernel ν hq_meas hq_int
  exact Kernel.isMarkovKernel_metropolisHastings _
    fun x y ↦ ENNReal.ofReal_le_one.mpr (min_le_left _ _)

/-- **Detailed Balance of Continuous-Density Metropolis–Hastings** (Wasserman, Section 24.4):
for any reference `σ`-finite measure `ν` (including Lebesgue measure on `ℝᵈ`), nonnegative
measurable target density `f`, and nonnegative jointly measurable proposal density `q`,
`mhDensityKernel ν f q` is reversible with respect to `ν.withDensity (ofReal ∘ f)`.
-/
theorem mhDensityKernel_isReversible {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [SigmaFinite ν] {f : X → ℝ} {q : X → X → ℝ}
    (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x)
    (hq_meas : Measurable (Function.uncurry q)) (hq_nn : ∀ x y, 0 ≤ q x y) :
    (mhDensityKernel ν f q).IsReversible (ν.withDensity fun x ↦ ENNReal.ofReal (f x)) := by
  classical
  rw [mhDensityKernel, Kernel.isReversible_metropolisHastings_iff]
  intro A B hA hB
  let a : X → X → ℝ≥0∞ := fun x y ↦ ENNReal.ofReal (mhDensityAcceptance f q x y)
  let q_enn : X → X → ℝ≥0∞ := fun x y ↦ ENNReal.ofReal (q x y)
  let f_enn : X → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (f x)
  have hf_enn : Measurable f_enn := ENNReal.measurable_ofReal.comp hf_meas
  have hq_enn : Measurable (Function.uncurry q_enn) := ENNReal.measurable_ofReal.comp hq_meas
  have ha_real : Measurable (Function.uncurry (mhDensityAcceptance f q)) := by
    have hnum : Measurable fun p : X × X ↦ f p.2 * q p.2 p.1 :=
      (hf_meas.comp measurable_snd).mul (hq_meas.comp measurable_swap)
    have hden : Measurable fun p : X × X ↦ f p.1 * q p.1 p.2 :=
      (hf_meas.comp measurable_fst).mul hq_meas
    exact measurable_const.min (hnum.div hden)
  have ha_enn : Measurable (Function.uncurry a) := ENNReal.measurable_ofReal.comp ha_real
  have hflux_meas : Measurable fun p : X × X ↦
      ENNReal.ofReal (min (f p.1 * q p.1 p.2) (f p.2 * q p.2 p.1)) :=
    ENNReal.measurable_ofReal.comp
      (((hf_meas.comp measurable_fst).mul hq_meas).min
        ((hf_meas.comp measurable_snd).mul (hq_meas.comp measurable_swap)))
  have hdouble (S T : Set X) (hS : MeasurableSet S) (hT : MeasurableSet T) :
      ∫⁻ x in S, ((mhDensityProposalKernel ν q).withDensity a) x T ∂(ν.withDensity f_enn) =
        ∫⁻ x, ∫⁻ y, (S ×ˢ T).indicator
          (fun p : X × X ↦ ENNReal.ofReal (min (f p.1 * q p.1 p.2) (f p.2 * q p.2 p.1)))
          (x, y) ∂ν ∂ν := by
    have hinner_eq (x : X) :
        ((mhDensityProposalKernel ν q).withDensity a) x T =
          ∫⁻ y, T.indicator (fun y ↦ q_enn x y * a x y) y ∂ν := by
      rw [Kernel.withDensity_apply' _ ha_enn, mhDensityProposalKernel,
        Kernel.withDensity_apply _ hq_enn, Kernel.const_apply,
        setLIntegral_withDensity_eq_setLIntegral_mul _
          (Measurable.of_uncurry_left hq_enn) (Measurable.of_uncurry_left ha_enn) hT,
        ← lintegral_indicator hT]
      rfl
    simp_rw [hinner_eq]
    have hinner_meas : Measurable fun x ↦ ∫⁻ y, T.indicator (fun y ↦ q_enn x y * a x y) y ∂ν := by
      have hprod : Measurable fun p : X × X ↦
          if p.2 ∈ T then q_enn p.1 p.2 * a p.1 p.2 else 0 :=
        Measurable.ite (measurable_snd hT) (hq_enn.mul ha_enn) measurable_const
      simpa [Set.indicator] using hprod.lintegral_prod_right'
    rw [setLIntegral_withDensity_eq_setLIntegral_mul _ hf_enn hinner_meas hS,
      ← lintegral_indicator hS]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ S
    · have hmul_meas : Measurable fun y ↦ q_enn x y * a x y :=
        (Measurable.of_uncurry_left hq_enn).mul (Measurable.of_uncurry_left ha_enn)
      rw [Set.indicator_of_mem hx, Pi.mul_apply,
        ← lintegral_const_mul (f_enn x) (hmul_meas.indicator hT)]
      refine lintegral_congr fun y ↦ ?_
      by_cases hy : y ∈ T
      · have hxy : (x, y) ∈ S ×ˢ T := ⟨hx, hy⟩
        rw [Set.indicator_of_mem hy, Set.indicator_of_mem hxy]
        dsimp only [f_enn, q_enn, a]
        rw [← ENNReal.ofReal_mul (hq_nn x y), ← ENNReal.ofReal_mul (hf_nn x), ← mul_assoc,
          mhDensity_flux_eq_min (hf_nn x) (hf_nn y) (hq_nn x y) (hq_nn y x)]
      · simp [hy]
    · simp [hx]
  rw [hdouble A B hA hB, hdouble B A hB hA]
  have hprod_meas : Measurable fun p : X × X ↦
      (A ×ˢ B).indicator
        (fun p : X × X ↦ ENNReal.ofReal (min (f p.1 * q p.1 p.2) (f p.2 * q p.2 p.1))) p :=
    hflux_meas.indicator (hA.prod hB)
  rw [lintegral_lintegral_swap hprod_meas.aemeasurable]
  refine lintegral_congr fun x ↦ lintegral_congr fun y ↦ ?_
  by_cases hx : x ∈ B <;> by_cases hy : y ∈ A <;> simp [hx, hy, min_comm]

/-- **Stationarity of Continuous-Density Metropolis–Hastings** (Wasserman, Section 24.4):
whenever `q(x, ·)` integrates to `1` wrt `σ`-finite `ν`, the target measure `f dν` is invariant
under `mhDensityKernel ν f q`. -/
theorem mhDensityKernel_invariant {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [SigmaFinite ν] {f : X → ℝ} {q : X → X → ℝ}
    (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x)
    (hq_meas : Measurable (Function.uncurry q)) (hq_nn : ∀ x y, 0 ≤ q x y)
    (hq_int : ∀ x, ∫⁻ y, ENNReal.ofReal (q x y) ∂ν = 1) :
    (mhDensityKernel ν f q).Invariant (ν.withDensity fun x ↦ ENNReal.ofReal (f x)) := by
  let : IsMarkovKernel (mhDensityKernel ν f q) := mhDensityKernel_isMarkov ν f hq_meas hq_int
  exact (mhDensityKernel_isReversible ν hf_meas hf_nn hq_meas hq_nn).invariant

/-- **Symmetric-Proposal Specialization (Random-Walk Metropolis)** (Wasserman, Section 24.4):
if `q x y = q y x` and `0 < q x y`, then `α(x, y) = min 1 (f y / f x)`. -/
theorem mhDensityAcceptance_symmetric {X : Type*} {f : X → ℝ} {q : X → X → ℝ} {x y : X}
    (hq_sym : q x y = q y x) (hq_pos : 0 < q x y) :
    mhDensityAcceptance f q x y = min 1 (f y / f x) := by
  simp only [mhDensityAcceptance, ← hq_sym]
  rw [mul_div_mul_right _ _ hq_pos.ne']

/-- **Independence-Proposal Specialization** (Wasserman, Section 24.4):
if `q x y = g y`, then `α(x, y) = min 1 ((f y * g x) / (f x * g y))`. -/
theorem mhDensityAcceptance_independence {X : Type*} {f g : X → ℝ} (x y : X) :
    mhDensityAcceptance f (fun _ y' ↦ g y') x y = min 1 ((f y * g x) / (f x * g y)) :=
  rfl

/-- **MCMC Ergodic Convergence for Finite-State Metropolis–Hastings** (Wasserman, Section 24.4):
pairing `mh_kernel_invariant` with `Ch23.ergodic_markov_chain_convergence`, an irreducible
ergodic Metropolis–Hastings chain targeting normalized weights `π` converges to
`μ_π = ∑ x, ofReal (π x) • δ_x` in total variation from any initial law, and sample averages
`N⁻¹ ∑ g(X_n)` converge almost surely to `∫ g dμ_π`. -/
theorem mh_ergodic_convergence {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {π : ι → ℝ} {q : Matrix ι ι ℝ} (hπ : 0 ≤ π) (hπ_sum : ∑ x, π x = 1)
    (hq : ∀ x y, 0 ≤ q x y) (hq₁ : ∀ x, ∑ y, q x y ≤ 1)
    (hirr : let : IsMarkovKernel (TauCeti.metropolisHastingsKernel π q) :=
        mh_kernel_isMarkov hπ hq hq₁
      Kernel.IsIrreducible Measure.count (TauCeti.metropolisHastingsKernel π q))
    (herg : let : IsMarkovKernel (TauCeti.metropolisHastingsKernel π q) :=
        mh_kernel_isMarkov hπ hq hq₁
      Ch23.IsErgodicChain (TauCeti.metropolisHastingsKernel π q)) :
    let κ := TauCeti.metropolisHastingsKernel π q
    let : IsMarkovKernel κ := mh_kernel_isMarkov hπ hq hq₁
    let μ_π : Measure ι := ∑ x, ENNReal.ofReal (π x) • Measure.dirac x
    IsProbabilityMeasure μ_π ∧
      κ.Invariant μ_π ∧
      Ch23.HasLimitingDistribution κ μ_π ∧
      (∀ (ν : Measure ι) [IsProbabilityMeasure ν],
        Tendsto (fun n : ℕ ↦ tvDist ((κ ^ n) ∘ₘ ν) μ_π) atTop (𝓝 0)) ∧
      (∀ (ν : Measure ι) [IsFiniteMeasure ν] (g : ι → ℝ),
        ∀ᵐ ω ∂TauCeti.Probability.markovChainLaw ν κ,
          Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.range N, g (ω (n + 1))) / (N : ℝ))
            atTop (𝓝 (∫ x, g x ∂μ_π))) := by
  intro κ _ μ_π
  have hprob : IsProbabilityMeasure μ_π := by
    refine ⟨?_⟩
    change (∑ x, ENNReal.ofReal (π x) • Measure.dirac x) univ = 1
    rw [_root_.sum_apply]
    simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hπ x), hπ_sum, ENNReal.ofReal_one]
  have hinv : κ.Invariant μ_π := mh_kernel_invariant hπ hq hq₁
  obtain ⟨π', hπ'_prob, hπ'_inv, hπ'_uniq, hlim, htv, herg_avg⟩ :=
    Ch23.ergodic_markov_chain_convergence κ herg
  have huniq : μ_π = π' := hπ'_uniq μ_π hprob hinv
  subst huniq
  refine ⟨hprob, hinv, hlim, htv, fun ν _ g ↦ ?_⟩
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun x ↦ |g x|)
  exact herg_avg ν g M fun x ↦ Finset.le_sup' (fun y ↦ |g y|) (Finset.mem_univ x)

/-- **Normalized Continuous-Density Stationarity** (Wasserman, Section 24.4):
when `f` integrates to `1` under `σ`-finite `ν` and `q(x, ·)` integrates to `1`,
`π = ν.withDensity (ofReal ∘ f)` is an invariant probability measure for `mhDensityKernel ν f q`.
-/
theorem mhDensityKernel_invariant_prob {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [SigmaFinite ν] {f : X → ℝ} {q : X → X → ℝ}
    (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x)
    (hf_int : ∫⁻ x, ENNReal.ofReal (f x) ∂ν = 1)
    (hq_meas : Measurable (Function.uncurry q)) (hq_nn : ∀ x y, 0 ≤ q x y)
    (hq_int : ∀ x, ∫⁻ y, ENNReal.ofReal (q x y) ∂ν = 1) :
    let π := ν.withDensity fun x ↦ ENNReal.ofReal (f x)
    IsProbabilityMeasure π ∧ (mhDensityKernel ν f q).Invariant π := by
  intro π
  refine ⟨⟨?_⟩, mhDensityKernel_invariant ν hf_meas hf_nn hq_meas hq_nn hq_int⟩
  change (ν.withDensity fun x ↦ ENNReal.ofReal (f x)) univ = 1
  rw [withDensity_apply _ .univ, Measure.restrict_univ, hf_int]

/-- **Normalized Continuous-Density Stationary Distribution** (Wasserman, Section 24.4):
packages `mhDensityKernel_invariant_prob` as `Ch23.IsStationaryDistribution`. -/
theorem mhDensityKernel_isStationaryDistribution {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [SigmaFinite ν] {f : X → ℝ} {q : X → X → ℝ}
    (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x)
    (hf_int : ∫⁻ x, ENNReal.ofReal (f x) ∂ν = 1)
    (hq_meas : Measurable (Function.uncurry q)) (hq_nn : ∀ x y, 0 ≤ q x y)
    (hq_int : ∀ x, ∫⁻ y, ENNReal.ofReal (q x y) ∂ν = 1) :
    Ch23.IsStationaryDistribution (mhDensityKernel ν f q)
      (ν.withDensity fun x ↦ ENNReal.ofReal (f x)) :=
  mhDensityKernel_invariant_prob ν hf_meas hf_nn hf_int hq_meas hq_nn hq_int

private theorem measureReal_comp_apply {X : Type*} [MeasurableSpace X]
    (κ : Kernel X X) [IsMarkovKernel κ] (μ : Measure X) [IsProbabilityMeasure μ]
    {A : Set X} (hA : MeasurableSet A) :
    (κ ∘ₘ μ).real A = ∫ x, (κ x).real A ∂μ := by
  rw [measureReal_def, Measure.bind_apply hA κ.aemeasurable]
  simp only [measureReal_def]
  symm
  exact integral_toReal (κ.measurable_coe hA).aemeasurable (ae_of_all _ fun x ↦ measure_lt_top _ _)

/-- **One-Step Total-Variation Contraction under Doeblin Minorization** (Wasserman, §24.4):
if a Markov kernel `κ` satisfies `κ(x, A) ≥ ε · ψ(A)` for every `x` and measurable `A` (with
probability measure `ψ` and `0 < ε ≤ 1`), then
`tvDist (κ ∘ₘ μ₁) (κ ∘ₘ μ₂) ≤ (1 - ε) * tvDist μ₁ μ₂`. -/
theorem tvDist_comp_le_of_minorization {X : Type*} [MeasurableSpace X]
    (κ : Kernel X X) [IsMarkovKernel κ] {μ₁ μ₂ ψ : Measure X}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ψ]
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1)
    (hmin : ∀ x A, MeasurableSet A → ENNReal.ofReal ε * ψ A ≤ κ x A) :
    tvDist (κ ∘ₘ μ₁) (κ ∘ₘ μ₂) ≤ (1 - ε) * tvDist μ₁ μ₂ := by
  let d : ℝ := ((1 - ε) / 2) * tvDist μ₁ μ₂
  have hd_nn : 0 ≤ d := mul_nonneg (div_nonneg (sub_nonneg.mpr hε_le) zero_le_two) tvDist_nonneg
  have hset : ∀ A : Set X, MeasurableSet A →
      |(κ ∘ₘ μ₁).real A - (κ ∘ₘ μ₂).real A| ≤ d := by
    intro A hA
    have hlow (x : X) : ε * ψ.real A ≤ (κ x).real A := by
      have h1 := ENNReal.toReal_mono (measure_ne_top (κ x) A) (hmin x A hA)
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hε_pos.le,
        ← measureReal_def, ← measureReal_def] at h1
    have hlow_compl (x : X) : ε * ψ.real Aᶜ ≤ (κ x).real Aᶜ := by
      have h1 := ENNReal.toReal_mono (measure_ne_top (κ x) Aᶜ) (hmin x Aᶜ hA.compl)
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hε_pos.le,
        ← measureReal_def, ← measureReal_def] at h1
    have hhigh (x : X) : (κ x).real A ≤ 1 - ε + ε * ψ.real A := by
      have hck : (κ x).real Aᶜ = 1 - (κ x).real A := by
        simpa [measureReal_def] using measureReal_compl (μ := κ x) hA
      have hcψ : ψ.real Aᶜ = 1 - ψ.real A := by
        simpa [measureReal_def] using measureReal_compl (μ := ψ) hA
      have h2 := hlow_compl x
      rw [hck, hcψ] at h2
      linarith
    let c : ℝ := ε * ψ.real A + (1 - ε) / 2
    let f : X → ℝ := fun x ↦ (κ x).real A - c
    have hf_meas : Measurable f := (κ.measurable_coe hA).ennreal_toReal.sub_const c
    have hbound : ∀ x, ‖f x‖ ≤ (1 - ε) / 2 := fun x ↦ by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by dsimp only [f, c]; linarith [hlow x], by dsimp only [f, c]; linarith [hhigh x]⟩
    have hint1 : Integrable (fun x ↦ (κ x).real A) μ₁ :=
      Integrable.of_bound (κ.measurable_coe hA).ennreal_toReal.aestronglyMeasurable 1
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
          exact measureReal_le_one)
    have hint2 : Integrable (fun x ↦ (κ x).real A) μ₂ :=
      Integrable.of_bound (κ.measurable_coe hA).ennreal_toReal.aestronglyMeasurable 1
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
          exact measureReal_le_one)
    have heq1 : ∫ x, f x ∂μ₁ = (κ ∘ₘ μ₁).real A - c := by
      dsimp only [f]
      rw [integral_sub hint1 (integrable_const c), measureReal_comp_apply κ μ₁ hA,
        integral_const, smul_eq_mul, (by simp [measureReal_def] : μ₁.real univ = 1), one_mul]
    have heq2 : ∫ x, f x ∂μ₂ = (κ ∘ₘ μ₂).real A - c := by
      dsimp only [f]
      rw [integral_sub hint2 (integrable_const c), measureReal_comp_apply κ μ₂ hA,
        integral_const, smul_eq_mul, (by simp [measureReal_def] : μ₂.real univ = 1), one_mul]
    have htv := norm_integral_sub_integral_le_mul_tvDist
      (μ := μ₁) (ν := μ₂) (f := f) (C := (1 - ε) / 2)
      hf_meas.aestronglyMeasurable hf_meas.aestronglyMeasurable
      (ae_of_all _ hbound) (ae_of_all _ hbound)
    rw [heq1, heq2, sub_sub_sub_cancel_right, Real.norm_eq_abs] at htv
    exact htv
  have hetv : etvDist (κ ∘ₘ μ₁) (κ ∘ₘ μ₂) ≤ 2 * ENNReal.ofReal d := by
    refine (etvDist_le_two_mul_iff (by simp)).2 fun A hA ↦ ?_
    have hle : (κ ∘ₘ μ₁).real A ≤ (κ ∘ₘ μ₂).real A + d := by
      linarith [(abs_le.mp (hset A hA)).2]
    have hof := ENNReal.ofReal_le_ofReal hle
    rwa [ENNReal.ofReal_add measureReal_nonneg hd_nn,
      MeasureTheory.ofReal_measureReal, MeasureTheory.ofReal_measureReal] at hof
  have htop : (2 : ℝ≥0∞) * ENNReal.ofReal d ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top
  have hreal : tvDist (κ ∘ₘ μ₁) (κ ∘ₘ μ₂) ≤ ((2 : ℝ≥0∞) * ENNReal.ofReal d).toReal := by
    rw [tvDist]
    exact ENNReal.toReal_mono htop hetv
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hd_nn] at hreal
  exact hreal.trans_eq (by dsimp only [d]; ring)

/-- **Geometric Total-Variation Decay under Doeblin Minorization** (Wasserman, §24.4):
if `κ(x, A) ≥ ε · ψ(A)` (`0 < ε ≤ 1`), then
`tvDist ((κ ^ n) ∘ₘ μ₁) ((κ ^ n) ∘ₘ μ₂) ≤ (1 - ε) ^ n * tvDist μ₁ μ₂`. -/
theorem tvDist_pow_comp_le_of_minorization {X : Type*} [MeasurableSpace X]
    (κ : Kernel X X) [IsMarkovKernel κ] {μ₁ μ₂ ψ : Measure X}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ψ]
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1)
    (hmin : ∀ x A, MeasurableSet A → ENNReal.ofReal ε * ψ A ≤ κ x A) (n : ℕ) :
    tvDist ((κ ^ n : Kernel X X) ∘ₘ μ₁) ((κ ^ n : Kernel X X) ∘ₘ μ₂) ≤
      (1 - ε) ^ n * tvDist μ₁ μ₂ := by
  induction n with
  | zero =>
    simp only [pow_zero, Kernel.one_def, Measure.id_comp, one_mul, le_refl]
  | succ n ih =>
    rw [pow_succ', Kernel.mul_def, ← Measure.comp_assoc, ← Measure.comp_assoc]
    calc tvDist (κ ∘ₘ ((κ ^ n : Kernel X X) ∘ₘ μ₁)) (κ ∘ₘ ((κ ^ n : Kernel X X) ∘ₘ μ₂))
        ≤ (1 - ε) * tvDist ((κ ^ n : Kernel X X) ∘ₘ μ₁) ((κ ^ n : Kernel X X) ∘ₘ μ₂) :=
          tvDist_comp_le_of_minorization κ hε_pos hε_le hmin
      _ ≤ (1 - ε) * ((1 - ε) ^ n * tvDist μ₁ μ₂) :=
          mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hε_le)
      _ = (1 - ε) ^ (n + 1) * tvDist μ₁ μ₂ := by ring

/-- **Total-Variation Convergence to Stationarity under Doeblin Minorization**
(Wasserman, §24.4): if `π` is invariant for a uniformly minorized Markov kernel `κ`
(`κ(x, A) ≥ ε · ψ(A)`, `0 < ε ≤ 1`), then for every initial probability measure `ν`,
`tvDist ((κ ^ n) ∘ₘ ν) π ≤ 2 * (1 - ε) ^ n → 0`. -/
theorem tendsto_tvDist_pow_comp_of_minorization {X : Type*} [MeasurableSpace X]
    (κ : Kernel X X) [IsMarkovKernel κ] {π ψ : Measure X}
    [IsProbabilityMeasure π] [IsProbabilityMeasure ψ]
    (hπ : κ.Invariant π) {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1)
    (hmin : ∀ x A, MeasurableSet A → ENNReal.ofReal ε * ψ A ≤ κ x A)
    (ν : Measure X) [IsProbabilityMeasure ν] :
    (∀ n : ℕ, tvDist ((κ ^ n : Kernel X X) ∘ₘ ν) π ≤ 2 * (1 - ε) ^ n) ∧
      Tendsto (fun n : ℕ ↦ tvDist ((κ ^ n : Kernel X X) ∘ₘ ν) π) atTop (𝓝 0) := by
  have hbound (n : ℕ) : tvDist ((κ ^ n : Kernel X X) ∘ₘ ν) π ≤ 2 * (1 - ε) ^ n := by
    have h1 := tvDist_pow_comp_le_of_minorization κ hε_pos hε_le hmin (μ₁ := ν) (μ₂ := π) n
    rw [hπ.pow_comp n] at h1
    have h2 : tvDist ν π ≤ 2 := by linarith [tvDist_div_two_le_one (μ := ν) (ν := π)]
    exact h1.trans (calc (1 - ε) ^ n * tvDist ν π
        ≤ (1 - ε) ^ n * 2 := mul_le_mul_of_nonneg_left h2 (pow_nonneg (sub_nonneg.mpr hε_le) n)
      _ = 2 * (1 - ε) ^ n := mul_comm _ _)
  refine ⟨hbound, ?_⟩
  have hlim : Tendsto (fun n : ℕ ↦ 2 * (1 - ε) ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hε_le) (by linarith))
  exact squeeze_zero (fun _ ↦ tvDist_nonneg) hbound hlim

/-- **Ergodic SLLN for Markov Chains under Doeblin Minorization** (Wasserman, §24.4):
on an arbitrary measurable state space `X`, if a Markov kernel `κ` with invariant probability
measure `π` satisfies uniform minorization `κ(x, A) ≥ ε · ψ(A)` (`0 < ε ≤ 1`), then for every
bounded measurable observable `g : X → ℝ` and initial probability measure `ν`,
`N⁻¹ ∑_{n < N} g(ω n) → ∫ g dπ` almost surely under `markovChainLaw ν κ`. -/
theorem ergodic_average_tendsto_ae_of_minorization {X : Type*} [MeasurableSpace X]
    (κ : Kernel X X) [IsMarkovKernel κ] {π ψ : Measure X}
    [IsProbabilityMeasure π] [IsProbabilityMeasure ψ]
    (hπ : κ.Invariant π) {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1)
    (hmin : ∀ x A, MeasurableSet A → ENNReal.ofReal ε * ψ A ≤ κ x A)
    (ν : Measure X) [IsProbabilityMeasure ν]
    {g : X → ℝ} (hg_meas : Measurable g) {M : ℝ} (hM : ∀ x, |g x| ≤ M) :
    ∀ᵐ ω ∂TauCeti.Probability.markovChainLaw ν κ,
      Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.range N, g (ω n)) / (N : ℝ))
        atTop (𝓝 (∫ x, g x ∂π)) := by
  let P := TauCeti.Probability.markovChainLaw ν κ
  have hX : Nonempty X := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h0 : (1 : ℝ≥0∞) = 0 := by
      simpa [univ_eq_empty_iff.mpr h] using (IsProbabilityMeasure.measure_univ (μ := π))
    exact one_ne_zero h0
  obtain ⟨x₀⟩ := hX
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x₀)
  let m₀ : ℝ := ∫ x, g x ∂π
  let g₀ : X → ℝ := fun x ↦ g x - m₀
  let B : ℝ := 2 * M
  have hB0 : 0 ≤ B := by positivity
  have hg_int : Integrable g π :=
    Integrable.of_bound hg_meas.aestronglyMeasurable M
      (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hM x)
  have hm₀_le : |m₀| ≤ M :=
    abs_integral_le_integral_abs.trans
      ((integral_mono hg_int.abs (integrable_const M) hM).trans (by simp))
  have hg₀_meas : Measurable g₀ := hg_meas.sub_const m₀
  have hg₀_bound (x : X) : |g₀ x| ≤ B :=
    (abs_sub _ _).trans (by dsimp only [B]; linarith [hM x, hm₀_le])
  have hg₀_int0 : ∫ x, g₀ x ∂π = 0 := by
    simp [g₀, integral_sub hg_int (integrable_const m₀), measureReal_def, m₀]
  have hpair_law (n k : ℕ) :
      P.map (fun ω ↦ (ω n, ω (n + k))) = ((κ ^ n : Kernel X X) ∘ₘ ν) ⊗ₘ (κ ^ k) := by
    let pre : (ℕ → X) → Fin (n + 1) → X := fun x i ↦ x i.val
    let last : (Fin (n + 1) → X) → X := fun w ↦ w (Fin.last n)
    have hpre : Measurable pre := by fun_prop
    have hlast : Measurable last := measurable_pi_apply _
    have heq_fn : (fun ω : ℕ → X ↦ (ω n, ω (n + k))) =
        Prod.map last id ∘ (fun ω ↦ (pre ω, ω (n + k))) := by
      ext ω <;> rfl
    rw [heq_fn, ← Measure.map_map (hlast.prodMap measurable_id)
        (hpre.prodMk (measurable_pi_apply _)),
      Measure.markovChainLaw_map_prefix_eval_add_eq_compProd ν κ n k,
      Measure.map_prodMap_compProd_comap _ (κ ^ k) hlast]
    congr 1
    rw [Measure.map_map hlast hpre]
    exact Measure.markovChainLaw_map_eval ν κ n
  have hcov (n k : ℕ) :
      |∫ ω, g₀ (ω n) * g₀ (ω (n + k)) ∂P| ≤ 2 * B ^ 2 * (1 - ε) ^ k := by
    let pfn : (ℕ → X) → X × X := fun ω ↦ (ω n, ω (n + k))
    have hp_meas : Measurable pfn :=
      (measurable_pi_apply n).prodMk (measurable_pi_apply (n + k))
    let f2 : X × X → ℝ := fun p ↦ g₀ p.1 * g₀ p.2
    have hf2_meas : Measurable f2 :=
      (hg₀_meas.comp measurable_fst).mul (hg₀_meas.comp measurable_snd)
    have hf2_int : Integrable f2 (((κ ^ n : Kernel X X) ∘ₘ ν) ⊗ₘ (κ ^ k)) :=
      Integrable.of_bound hf2_meas.aestronglyMeasurable (B ^ 2) (ae_of_all _ fun p ↦ by
        rw [Real.norm_eq_abs, abs_mul, sq]
        exact mul_le_mul (hg₀_bound p.1) (hg₀_bound p.2) (abs_nonneg _) hB0)
    have heq_map : ∫ ω, g₀ (ω n) * g₀ (ω (n + k)) ∂P =
        ∫ a, g₀ a * ∫ b, g₀ b ∂((κ ^ k) a) ∂((κ ^ n : Kernel X X) ∘ₘ ν) := by
      change ∫ ω, f2 (pfn ω) ∂P = _
      rw [← integral_map hp_meas.aemeasurable hf2_meas.aestronglyMeasurable, hpair_law n k,
        Measure.integral_compProd hf2_int]
      refine integral_congr_ae (ae_of_all _ fun a ↦ ?_)
      exact integral_const_mul (g₀ a) g₀
    rw [heq_map]
    have hfib_int :
        Integrable (fun a ↦ ∫ b, g₀ a * g₀ b ∂((κ ^ k) a)) ((κ ^ n : Kernel X X) ∘ₘ ν) :=
      hf2_int.integral_measure_compProd
    have hfib_eq : (fun a ↦ g₀ a * ∫ b, g₀ b ∂((κ ^ k) a)) =
        fun a ↦ ∫ b, g₀ a * g₀ b ∂((κ ^ k) a) :=
      funext fun a ↦ (integral_const_mul _ _).symm
    have hfib_bound (a : X) : |g₀ a * ∫ b, g₀ b ∂((κ ^ k) a)| ≤ 2 * B ^ 2 * (1 - ε) ^ k := by
      have hinner : |∫ b, g₀ b ∂((κ ^ k) a)| ≤ 2 * B * (1 - ε) ^ k := by
        have hdirac : ((κ ^ k : Kernel X X) ∘ₘ Measure.dirac a) = (κ ^ k) a :=
          Measure.dirac_bind (κ ^ k).measurable a
        have htv1 := norm_integral_sub_integral_le_mul_tvDist
          (μ := (κ ^ k : Kernel X X) ∘ₘ Measure.dirac a) (ν := π) (f := g₀) (C := B)
          hg₀_meas.aestronglyMeasurable hg₀_meas.aestronglyMeasurable
          (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hg₀_bound y)
          (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hg₀_bound y)
        rw [hg₀_int0, sub_zero, Real.norm_eq_abs, hdirac] at htv1
        have htv2 := tvDist_pow_comp_le_of_minorization κ hε_pos hε_le hmin
          (μ₁ := Measure.dirac a) (μ₂ := π) k
        rw [hπ.pow_comp k] at htv2
        have htv3 : tvDist (Measure.dirac a) π ≤ 2 := by
          linarith [tvDist_div_two_le_one (μ := Measure.dirac a) (ν := π)]
        calc |∫ b, g₀ b ∂((κ ^ k) a)|
            ≤ B * tvDist ((κ ^ k : Kernel X X) ∘ₘ Measure.dirac a) π := by
              simpa [hdirac] using htv1
          _ ≤ B * ((1 - ε) ^ k * tvDist (Measure.dirac a) π) :=
              mul_le_mul_of_nonneg_left htv2 hB0
          _ ≤ B * ((1 - ε) ^ k * 2) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left htv3 (pow_nonneg (sub_nonneg.mpr hε_le) k)) hB0
          _ = 2 * B * (1 - ε) ^ k := by ring
      rw [abs_mul]
      calc |g₀ a| * |∫ b, g₀ b ∂((κ ^ k) a)|
          ≤ B * (2 * B * (1 - ε) ^ k) :=
            mul_le_mul (hg₀_bound a) hinner (abs_nonneg _) hB0
        _ = 2 * B ^ 2 * (1 - ε) ^ k := by ring
    refine abs_integral_le_integral_abs.trans ?_
    have hint_abs :
        Integrable (fun a ↦ |g₀ a * ∫ b, g₀ b ∂((κ ^ k) a)|) ((κ ^ n : Kernel X X) ∘ₘ ν) := by
      have hint_eq : (fun a ↦ |g₀ a * ∫ b, g₀ b ∂((κ ^ k) a)|) =
          fun a ↦ |∫ b, g₀ a * g₀ b ∂((κ ^ k) a)| := by
        ext a
        rw [integral_const_mul]
      rw [hint_eq]
      exact hfib_int.abs
    calc ∫ a, |g₀ a * ∫ b, g₀ b ∂((κ ^ k) a)| ∂((κ ^ n : Kernel X X) ∘ₘ ν)
        ≤ ∫ _ : X, 2 * B ^ 2 * (1 - ε) ^ k ∂((κ ^ n : Kernel X X) ∘ₘ ν) :=
          integral_mono hint_abs (integrable_const _) hfib_bound
      _ = 2 * B ^ 2 * (1 - ε) ^ k := by simp
  have hgeom (K : ℕ) : ∑ k ∈ Finset.range K, (1 - ε) ^ k ≤ 1 / ε := by
    have htel : ε * ∑ k ∈ Finset.range K, (1 - ε) ^ k = 1 - (1 - ε) ^ K := by
      rw [Finset.mul_sum]
      have hterm (k : ℕ) : ε * (1 - ε) ^ k = (1 - ε) ^ k - (1 - ε) ^ (k + 1) := by ring
      simp_rw [hterm]
      exact Finset.sum_range_sub' (fun k ↦ (1 - ε) ^ k) K
    have hpow_nn : 0 ≤ (1 - ε) ^ K := pow_nonneg (sub_nonneg.mpr hε_le) K
    exact (le_div_iff₀' hε_pos).mpr (by linarith)
  let S : ℕ → (ℕ → X) → ℝ := fun N ω ↦ ∑ n ∈ Finset.range N, g₀ (ω n)
  let C : ℝ := 4 * B ^ 2 / ε
  have hC0 : 0 ≤ C := by positivity
  have hint_ij (i j : ℕ) : Integrable (fun ω ↦ g₀ (ω i) * g₀ (ω j)) P :=
    Integrable.of_bound (((hg₀_meas.comp (measurable_pi_apply i)).mul
      (hg₀_meas.comp (measurable_pi_apply j))).aestronglyMeasurable) (B ^ 2)
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, sq]
        exact mul_le_mul (hg₀_bound _) (hg₀_bound _) (abs_nonneg _) hB0)
  have hS_meas (N : ℕ) : Measurable (S N) :=
    Finset.measurable_sum _ fun n _ ↦ hg₀_meas.comp (measurable_pi_apply n)
  have hS_mem (N : ℕ) : MemLp (S N) 2 P :=
    memLp_finsetSum _ fun n _ ↦ MemLp.of_bound
      (hg₀_meas.comp (measurable_pi_apply n)).aestronglyMeasurable B
      (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hg₀_bound (ω n))
  have hS_sq (N : ℕ) : ∫ ω, S N ω ^ 2 ∂P ≤ C * (N : ℝ) := by
    have hsq_eq : (fun ω ↦ S N ω ^ 2) =
        fun ω ↦ ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, g₀ (ω i) * g₀ (ω j) := by
      ext ω
      dsimp only [S]
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
    rw [hsq_eq, integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_ij i j)]
    calc ∑ i ∈ Finset.range N, ∫ ω, ∑ j ∈ Finset.range N, g₀ (ω i) * g₀ (ω j) ∂P
        = ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, ∫ ω, g₀ (ω i) * g₀ (ω j) ∂P :=
          Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ hint_ij i j
      _ ≤ ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, |∫ ω, g₀ (ω i) * g₀ (ω j) ∂P| :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ le_abs_self _
      _ ≤ ∑ _i ∈ Finset.range N, C := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hi_lt : i < N := Finset.mem_range.mp hi
          rw [← Finset.sum_range_add_sum_Ico
            (fun j ↦ |∫ ω, g₀ (ω i) * g₀ (ω j) ∂P|) hi_lt.le]
          have hleft :
              ∑ j ∈ Finset.range i, |∫ ω, g₀ (ω i) * g₀ (ω j) ∂P| ≤ 2 * B ^ 2 * (1 / ε) := by
            calc ∑ j ∈ Finset.range i, |∫ ω, g₀ (ω i) * g₀ (ω j) ∂P|
                ≤ ∑ j ∈ Finset.range i, 2 * B ^ 2 * (1 - ε) ^ (i - j) := by
                  refine Finset.sum_le_sum fun j hj ↦ ?_
                  have hj_lt : j < i := Finset.mem_range.mp hj
                  have heq (ω : ℕ → X) : g₀ (ω i) * g₀ (ω j) =
                      g₀ (ω j) * g₀ (ω (j + (i - j))) := by
                    rw [Nat.add_sub_cancel' hj_lt.le, mul_comm]
                  simp_rw [heq]
                  exact hcov j (i - j)
              _ = 2 * B ^ 2 * ∑ j ∈ Finset.range i, (1 - ε) ^ (i - j) := by
                  rw [Finset.mul_sum]
              _ = 2 * B ^ 2 * ∑ k ∈ Finset.range i, (1 - ε) ^ (k + 1) := by
                  congr 1
                  rw [← Finset.sum_range_reflect (fun k ↦ (1 - ε) ^ (k + 1)) i]
                  refine Finset.sum_congr rfl fun j hj ↦ ?_
                  have hj_lt : j < i := Finset.mem_range.mp hj
                  have hidx : i - 1 - j + 1 = i - j := by omega
                  rw [hidx]
              _ ≤ 2 * B ^ 2 * ∑ k ∈ Finset.range i, (1 - ε) ^ k := by
                  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_)
                    (by positivity)
                  rw [pow_succ]
                  exact mul_le_of_le_one_right (pow_nonneg (sub_nonneg.mpr hε_le) k) (by linarith)
              _ ≤ 2 * B ^ 2 * (1 / ε) :=
                  mul_le_mul_of_nonneg_left (hgeom i) (by positivity)
          have hright :
              ∑ j ∈ Finset.Ico i N, |∫ ω, g₀ (ω i) * g₀ (ω j) ∂P| ≤ 2 * B ^ 2 * (1 / ε) := by
            calc ∑ j ∈ Finset.Ico i N, |∫ ω, g₀ (ω i) * g₀ (ω j) ∂P|
                ≤ ∑ j ∈ Finset.Ico i N, 2 * B ^ 2 * (1 - ε) ^ (j - i) := by
                  refine Finset.sum_le_sum fun j hj ↦ ?_
                  have hj_ge : i ≤ j := (Finset.mem_Ico.mp hj).1
                  have heq (ω : ℕ → X) : g₀ (ω i) * g₀ (ω j) =
                      g₀ (ω i) * g₀ (ω (i + (j - i))) := by
                    rw [Nat.add_sub_cancel' hj_ge]
                  simp_rw [heq]
                  exact hcov i (j - i)
              _ = 2 * B ^ 2 * ∑ j ∈ Finset.Ico i N, (1 - ε) ^ (j - i) := by
                  rw [Finset.mul_sum]
              _ = 2 * B ^ 2 * ∑ k ∈ Finset.range (N - i), (1 - ε) ^ k := by
                  congr 1
                  rw [Finset.sum_Ico_eq_sum_range]
                  simp only [add_tsub_cancel_left]
              _ ≤ 2 * B ^ 2 * (1 / ε) :=
                  mul_le_mul_of_nonneg_left (hgeom (N - i)) (by positivity)
          have hsum_c : 2 * B ^ 2 * (1 / ε) + 2 * B ^ 2 * (1 / ε) = C := by
            dsimp only [C]
            ring
          linarith
      _ = C * (N : ℝ) := by simp [mul_comm]
  have hsq_ae :
      ∀ᵐ ω ∂P, Tendsto (fun k : ℕ ↦ S (k ^ 2) ω / (k ^ 2 : ℝ)) atTop (𝓝 0) := by
    have h_eps : ∀ m : ℕ, ∀ᵐ ω ∂P,
        ∀ᶠ k in atTop, |S (k ^ 2) ω / (k ^ 2 : ℝ)| < ((m : ℝ) + 1)⁻¹ := by
      intro m
      let δ : ℝ := ((m : ℝ) + 1)⁻¹
      have hδ : 0 < δ := by positivity
      let A : ℕ → Set (ℕ → X) := fun k ↦ {ω | δ ≤ |S (k ^ 2) ω / (k ^ 2 : ℝ)|}
      have hA_le (k : ℕ) :
          P.real (A k) ≤ (C / δ ^ 2) * ((k : ℝ) ^ 2)⁻¹ := by
        by_cases hk : k = 0
        · simp [A, hk, S, hδ.not_ge]
        · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
          have h_int : Integrable (fun ω ↦ (S (k ^ 2) ω / (k ^ 2 : ℝ)) ^ 2) P := by
            have h_eq : (fun ω ↦ (S (k ^ 2) ω / (k ^ 2 : ℝ)) ^ 2) =
                fun ω ↦ S (k ^ 2) ω ^ 2 / ((k : ℝ) ^ 4) := by
              ext ω
              ring
            rw [h_eq]
            exact (hS_mem (k ^ 2)).integrable_sq.div_const _
          have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
            h_int (δ ^ 2)
          have hset : A k ⊆ {ω | δ ^ 2 ≤ (S (k ^ 2) ω / (k ^ 2 : ℝ)) ^ 2} := fun ω hω ↦ by
            simp only [A, Set.mem_ofPred_eq] at hω ⊢
            rw [← sq_abs (S (k ^ 2) ω / (k ^ 2 : ℝ))]
            exact pow_le_pow_left₀ hδ.le hω 2
          have h_le1 : δ ^ 2 * P.real (A k) ≤ ∫ ω, (S (k ^ 2) ω / (k ^ 2 : ℝ)) ^ 2 ∂P :=
            (mul_le_mul_of_nonneg_left (measureReal_mono hset) (sq_nonneg δ)).trans hmarkov
          have h_int_eq : ∫ ω, (S (k ^ 2) ω / (k ^ 2 : ℝ)) ^ 2 ∂P =
              (∫ ω, S (k ^ 2) ω ^ 2 ∂P) / ((k : ℝ) ^ 4) := by
            have hfun : (fun ω ↦ (S (k ^ 2) ω / (k ^ 2 : ℝ)) ^ 2) =
                fun ω ↦ S (k ^ 2) ω ^ 2 / ((k : ℝ) ^ 4) := by
              ext ω
              ring
            rw [hfun, integral_div]
          rw [h_int_eq] at h_le1
          have h_le2 : (∫ ω, S (k ^ 2) ω ^ 2 ∂P) / ((k : ℝ) ^ 4) ≤
              (C * (k : ℝ) ^ 2) / ((k : ℝ) ^ 4) := by
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            have h2 := hS_sq (k ^ 2)
            rw [Nat.cast_pow] at h2
            exact h2
          have h_le3 : P.real (A k) ≤ (C * (k : ℝ) ^ 2) / ((k : ℝ) ^ 4) / δ ^ 2 :=
            (le_div_iff₀' (sq_pos_of_pos hδ)).2 (h_le1.trans h_le2)
          refine h_le3.trans_eq ?_
          field_simp [hk_pos.ne', hδ.ne']
      have hsumm : Summable (fun k : ℕ ↦ (C / δ ^ 2) * ((k : ℝ) ^ 2)⁻¹) :=
        (Real.summable_nat_pow_inv.mpr one_lt_two).mul_left _
      have htsum_ne_top : ∑' k : ℕ, P (A k) ≠ ∞ := by
        have hle : ∑' k : ℕ, P (A k) ≤
            ∑' k : ℕ, ENNReal.ofReal ((C / δ ^ 2) * ((k : ℝ) ^ 2)⁻¹) := by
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
  have hbound : ∀ N : ℕ, 1 ≤ N →
      |S N ω / (N : ℝ)| ≤
        |S ((Nat.sqrt N) ^ 2) ω / ((Nat.sqrt N : ℝ) ^ 2)| + (2 * B) / (Nat.sqrt N : ℝ) := by
    intro N hN
    set k := Nat.sqrt N
    have hk_pos : 1 ≤ k := Nat.sqrt_pos.mpr hN
    have hkR_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
    have hk_le : k ^ 2 ≤ N := by simpa only [sq] using Nat.sqrt_le N
    have hN_lt : N < (k + 1) ^ 2 := by
      simpa only [sq, Nat.succ_eq_add_one] using Nat.lt_succ_sqrt N
    have hdiff_S : |S N ω - S (k ^ 2) ω| ≤ (N - k ^ 2 : ℝ) * B := by
      have hsplit : S N ω - S (k ^ 2) ω = ∑ t ∈ Finset.Ico (k ^ 2) N, g₀ (ω t) := by
        dsimp only [S]
        have := Finset.sum_range_add_sum_Ico (fun t ↦ g₀ (ω t)) hk_le
        linarith
      rw [hsplit]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ t ∈ Finset.Ico (k ^ 2) N, |g₀ (ω t)|
          ≤ ∑ _t ∈ Finset.Ico (k ^ 2) N, B := Finset.sum_le_sum fun t _ ↦ hg₀_bound (ω t)
        _ = ((N - k ^ 2 : ℕ) : ℝ) * B := by simp [nsmul_eq_mul]
        _ = ((N : ℝ) - (k : ℝ) ^ 2) * B := by rw [Nat.cast_sub hk_le, Nat.cast_pow]
    have hdiff_le : (N : ℝ) - (k : ℝ) ^ 2 ≤ 2 * (k : ℝ) := by
      have h1 : N ≤ k ^ 2 + 2 * k := by
        have hpow : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
        omega
      have h1R : (N : ℝ) ≤ (k : ℝ) ^ 2 + 2 * (k : ℝ) := by exact_mod_cast h1
      linarith
    have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hk2_le_N : (k : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast hk_le
    have hpart1 : |S (k ^ 2) ω / (N : ℝ)| ≤ |S (k ^ 2) ω / ((k : ℝ) ^ 2)| := by
      rw [abs_div, abs_div, abs_of_pos hNR_pos, abs_of_pos (sq_pos_of_pos hkR_pos)]
      exact div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hkR_pos) hk2_le_N
    have hpart2 : |(S N ω - S (k ^ 2) ω) / (N : ℝ)| ≤ (2 * B) / (k : ℝ) := by
      rw [abs_div, abs_of_pos hNR_pos]
      calc |S N ω - S (k ^ 2) ω| / (N : ℝ)
          ≤ (2 * (k : ℝ) * B) / (N : ℝ) :=
            div_le_div_of_nonneg_right
              (hdiff_S.trans (mul_le_mul_of_nonneg_right hdiff_le hB0)) hNR_pos.le
        _ ≤ (2 * (k : ℝ) * B) / ((k : ℝ) ^ 2) :=
            div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hkR_pos) hk2_le_N
        _ = (2 * B) / (k : ℝ) := by field_simp [hkR_pos.ne']
    have htri : |S N ω / (N : ℝ)| ≤
        |S (k ^ 2) ω / (N : ℝ)| + |(S N ω - S (k ^ 2) ω) / (N : ℝ)| := by
      have heq : S N ω / (N : ℝ) = S (k ^ 2) ω / (N : ℝ) + (S N ω - S (k ^ 2) ω) / (N : ℝ) := by
        ring
      rw [heq]
      exact abs_add_le _ _
    linarith
  have hsqrt_tendsto : Tendsto Nat.sqrt atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦
      ⟨b ^ 2, fun n hn ↦ Nat.le_sqrt.mpr (by simpa only [sq] using hn)⟩
  have h1 : Tendsto (fun n : ℕ ↦
      |S ((Nat.sqrt n) ^ 2) ω / ((Nat.sqrt n : ℝ) ^ 2)|) atTop (𝓝 0) := by
    have hnorm := hω.abs
    simpa only [Function.comp_def, abs_zero, Nat.cast_pow] using hnorm.comp hsqrt_tendsto
  have h2 : Tendsto (fun n : ℕ ↦ (2 * B) / (Nat.sqrt n : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).comp hsqrt_tendsto
  have hsum : Tendsto (fun n : ℕ ↦
      |S ((Nat.sqrt n) ^ 2) ω / ((Nat.sqrt n : ℝ) ^ 2)| + (2 * B) / (Nat.sqrt n : ℝ))
      atTop (𝓝 0) := by
    simpa only [add_zero] using h1.add h2
  have hS_tendsto : Tendsto (fun N : ℕ ↦ S N ω / (N : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hsum
    filter_upwards [eventually_ge_atTop 1] with N hN
    simpa only [Real.norm_eq_abs] using hbound N hN
  have hg_tendsto : Tendsto (fun N : ℕ ↦ S N ω / (N : ℝ) + m₀) atTop (𝓝 m₀) := by
    simpa only [zero_add] using hS_tendsto.add_const m₀
  refine hg_tendsto.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNR_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  dsimp only [S, g₀]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, sub_div,
    mul_div_cancel_left₀ _ hNR_ne, sub_add_cancel]

/-- **Continuous-Space Metropolis–Hastings Ergodic Convergence** (Wasserman, §24.4):
for a `σ`-finite reference measure `ν`, normalized target density `f`, Markov proposal density
`q`, and minorizing probability measure `ψ` with `mhDensityKernel ν f q x A ≥ ε · ψ(A)`
(`0 < ε ≤ 1`), the chain converges geometrically in total variation to `π = f dν` from every
initial probability law `ν₀`, and sample averages of bounded measurable observables converge
almost surely to `∫ g dπ`. -/
theorem mhDensityKernel_ergodic_of_minorization {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [SigmaFinite ν] {f : X → ℝ} {q : X → X → ℝ}
    (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x)
    (hf_int : ∫⁻ x, ENNReal.ofReal (f x) ∂ν = 1)
    (hq_meas : Measurable (Function.uncurry q)) (hq_nn : ∀ x y, 0 ≤ q x y)
    (hq_int : ∀ x, ∫⁻ y, ENNReal.ofReal (q x y) ∂ν = 1)
    {ψ : Measure X} [IsProbabilityMeasure ψ] {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1)
    (hmin : ∀ x A, MeasurableSet A → ENNReal.ofReal ε * ψ A ≤ mhDensityKernel ν f q x A) :
    let κ := mhDensityKernel ν f q
    let : IsMarkovKernel κ := mhDensityKernel_isMarkov ν f hq_meas hq_int
    let π := ν.withDensity fun x ↦ ENNReal.ofReal (f x)
    IsProbabilityMeasure π ∧
      κ.Invariant π ∧
      (∀ (ν₀ : Measure X) [IsProbabilityMeasure ν₀],
        (∀ n : ℕ, tvDist ((κ ^ n : Kernel X X) ∘ₘ ν₀) π ≤ 2 * (1 - ε) ^ n) ∧
          Tendsto (fun n : ℕ ↦ tvDist ((κ ^ n : Kernel X X) ∘ₘ ν₀) π) atTop (𝓝 0)) ∧
      (∀ (ν₀ : Measure X) [IsProbabilityMeasure ν₀] {g : X → ℝ} {M : ℝ},
        Measurable g → (∀ x, |g x| ≤ M) →
          ∀ᵐ ω ∂TauCeti.Probability.markovChainLaw ν₀ κ,
            Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.range N, g (ω n)) / (N : ℝ))
              atTop (𝓝 (∫ x, g x ∂π))) := by
  intro κ _ π
  obtain ⟨hprob, hinv⟩ :=
    mhDensityKernel_invariant_prob ν hf_meas hf_nn hf_int hq_meas hq_nn hq_int
  refine ⟨hprob, hinv, fun ν₀ _ ↦
    tendsto_tvDist_pow_comp_of_minorization κ hinv hε_pos hε_le hmin ν₀,
    fun ν₀ _ g M hg hM ↦
      ergodic_average_tendsto_ae_of_minorization κ hinv hε_pos hε_le hmin ν₀ hg hM⟩

/-- **Doeblin Minorization for Independence Metropolis–Hastings** (Wasserman, §24.4;
Mengersen–Tweedie 1996): when an independence proposal `g` dominates a positive target
density `f` globally (`f ≤ M · g`), `1 ≤ M` and the independence Metropolis–Hastings kernel
satisfies `mhDensityKernel ν f (fun _ y ↦ g y) x A ≥ M⁻¹ · π(A)` everywhere. -/
theorem mhDensityKernel_independence_minorization {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [SigmaFinite ν] {f g : X → ℝ}
    (hf_meas : Measurable f) (hf_pos : ∀ x, 0 < f x)
    (hf_int : ∫⁻ x, ENNReal.ofReal (f x) ∂ν = 1)
    (hq_meas : Measurable g) (hq_int : ∫⁻ y, ENNReal.ofReal (g y) ∂ν = 1)
    {M : ℝ} (hM_pos : 0 < M) (hdom : ∀ x, f x ≤ M * g x) :
    1 ≤ M ∧
      ∀ x A, MeasurableSet A →
        ENNReal.ofReal M⁻¹ * (ν.withDensity fun y ↦ ENNReal.ofReal (f y)) A ≤
          mhDensityKernel ν f (fun _ y ↦ g y) x A := by
  have hg_pos (y : X) : 0 < g y := by
    by_contra hle
    push Not at hle
    have : f y ≤ 0 := (hdom y).trans (mul_nonpos_of_nonneg_of_nonpos hM_pos.le hle)
    linarith [hf_pos y]
  have hf_enn : Measurable fun x ↦ ENNReal.ofReal (f x) := ENNReal.measurable_ofReal.comp hf_meas
  have hq_enn_1d : Measurable fun x ↦ ENNReal.ofReal (g x) :=
    ENNReal.measurable_ofReal.comp hq_meas
  have hM_ge : 1 ≤ M := by
    have hmono : ∫⁻ x, ENNReal.ofReal (f x) ∂ν ≤
        ∫⁻ x, ENNReal.ofReal M * ENNReal.ofReal (g x) ∂ν := by
      refine lintegral_mono fun x ↦ ?_
      rw [← ENNReal.ofReal_mul hM_pos.le]
      exact ENNReal.ofReal_le_ofReal (hdom x)
    rw [hf_int, lintegral_const_mul _ hq_enn_1d, hq_int, mul_one] at hmono
    exact ENNReal.one_le_ofReal.mp hmono
  refine ⟨hM_ge, fun x A hA ↦ ?_⟩
  let q : X → X → ℝ := fun _ y ↦ g y
  let a : X → X → ℝ≥0∞ := fun u v ↦ ENNReal.ofReal (mhDensityAcceptance f q u v)
  have hq_unc : Measurable (Function.uncurry q) := hq_meas.comp measurable_snd
  have hq_enn : Measurable (Function.uncurry fun u v ↦ ENNReal.ofReal (q u v)) :=
    ENNReal.measurable_ofReal.comp hq_unc
  have ha_real : Measurable (Function.uncurry (mhDensityAcceptance f q)) :=
    measurable_const.min (((hf_meas.comp measurable_snd).mul
      (hq_unc.comp measurable_swap)).div ((hf_meas.comp measurable_fst).mul hq_unc))
  have ha_enn : Measurable (Function.uncurry a) := ENNReal.measurable_ofReal.comp ha_real
  have hpt (y : X) : ENNReal.ofReal M⁻¹ * ENNReal.ofReal (f y) ≤
      ENNReal.ofReal (g y) * a x y := by
    have hreal : M⁻¹ * f y ≤ g y * mhDensityAcceptance f q x y := by
      have h1 : M⁻¹ * f y ≤ g y := by
        calc M⁻¹ * f y ≤ M⁻¹ * (M * g y) :=
              mul_le_mul_of_nonneg_left (hdom y) (inv_nonneg.mpr hM_pos.le)
          _ = g y := by rw [← mul_assoc, inv_mul_cancel₀ hM_pos.ne', one_mul]
      have h2 : M⁻¹ * f y ≤ f y * (g x / f x) := by
        have hinv : M⁻¹ ≤ g x / f x := by
          rw [inv_eq_one_div, div_le_div_iff₀ hM_pos (hf_pos x)]
          linarith [hdom x]
        simpa [mul_comm] using mul_le_mul_of_nonneg_left hinv (hf_pos y).le
      have hac : g y * mhDensityAcceptance f q x y = min (g y) (f y * (g x / f x)) := by
        rw [mhDensityAcceptance, mul_min_of_nonneg _ _ (hg_pos y).le, mul_one]
        congr 1
        dsimp only [q]
        field_simp [(hg_pos y).ne', (hf_pos x).ne']
      exact hac ▸ le_min h1 h2
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hM_pos.le), ← ENNReal.ofReal_mul (hg_pos y).le]
    exact ENNReal.ofReal_le_ofReal hreal
  calc ENNReal.ofReal M⁻¹ * (ν.withDensity fun y ↦ ENNReal.ofReal (f y)) A
      = ENNReal.ofReal M⁻¹ * ∫⁻ y in A, ENNReal.ofReal (f y) ∂ν := by
        rw [withDensity_apply _ hA]
    _ = ∫⁻ y in A, ENNReal.ofReal M⁻¹ * ENNReal.ofReal (f y) ∂ν := by
        rw [← lintegral_const_mul _ hf_enn]
    _ ≤ ∫⁻ y in A, ENNReal.ofReal (g y) * a x y ∂ν :=
        lintegral_mono fun y ↦ hpt y
    _ = ((mhDensityProposalKernel ν q).withDensity a) x A := by
        rw [Kernel.withDensity_apply' _ ha_enn, mhDensityProposalKernel,
          Kernel.withDensity_apply _ hq_enn, Kernel.const_apply,
          setLIntegral_withDensity_eq_setLIntegral_mul _
            (Measurable.of_uncurry_left hq_enn (x := x))
            (Measurable.of_uncurry_left ha_enn (x := x)) hA]
        rfl
    _ ≤ mhDensityKernel ν f q x A := by
        rw [mhDensityKernel, Kernel.metropolisHastings_apply]
        exact le_self_add

/-- **Geometric Ergodicity of Independence Metropolis–Hastings** (Wasserman, §24.4):
whenever a positive target probability density `f` satisfies `f ≤ M · g` (`M > 0`), the
independence Metropolis–Hastings kernel `mhDensityKernel ν f (fun _ y ↦ g y)` converges in
total variation at geometric rate `(1 - M⁻¹) ^ n` to `π = f dν` and obeys the ergodic SLLN. -/
theorem mhDensityKernel_independence_ergodic {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [SigmaFinite ν] {f g : X → ℝ}
    (hf_meas : Measurable f) (hf_pos : ∀ x, 0 < f x)
    (hf_int : ∫⁻ x, ENNReal.ofReal (f x) ∂ν = 1)
    (hq_meas : Measurable g) (hq_int : ∫⁻ y, ENNReal.ofReal (g y) ∂ν = 1)
    {M : ℝ} (hM_pos : 0 < M) (hdom : ∀ x, f x ≤ M * g x) :
    let q : X → X → ℝ := fun _ y ↦ g y
    let κ := mhDensityKernel ν f q
    let hq_unc : Measurable (Function.uncurry q) := hq_meas.comp measurable_snd
    let : IsMarkovKernel κ := mhDensityKernel_isMarkov ν f hq_unc (fun _ ↦ hq_int)
    let π := ν.withDensity fun x ↦ ENNReal.ofReal (f x)
    IsProbabilityMeasure π ∧
      κ.Invariant π ∧
      (∀ (ν₀ : Measure X) [IsProbabilityMeasure ν₀],
        (∀ n : ℕ, tvDist ((κ ^ n : Kernel X X) ∘ₘ ν₀) π ≤ 2 * (1 - M⁻¹) ^ n) ∧
          Tendsto (fun n : ℕ ↦ tvDist ((κ ^ n : Kernel X X) ∘ₘ ν₀) π) atTop (𝓝 0)) ∧
      (∀ (ν₀ : Measure X) [IsProbabilityMeasure ν₀] {φ : X → ℝ} {B : ℝ},
        Measurable φ → (∀ x, |φ x| ≤ B) →
          ∀ᵐ ω ∂TauCeti.Probability.markovChainLaw ν₀ κ,
            Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.range N, φ (ω n)) / (N : ℝ))
              atTop (𝓝 (∫ x, φ x ∂π))) := by
  intro q κ hq_unc _ π
  have hf_nn (x : X) : 0 ≤ f x := (hf_pos x).le
  have hq_nn (x y : X) : 0 ≤ q x y := by
    by_contra hle
    push Not at hle
    dsimp only [q] at hle
    have : f y ≤ 0 := (hdom y).trans (mul_nonpos_of_nonneg_of_nonpos hM_pos.le hle.le)
    linarith [hf_pos y]
  obtain ⟨hprob, _⟩ := mhDensityKernel_invariant_prob ν hf_meas hf_nn hf_int hq_unc hq_nn
    (fun _ ↦ hq_int)
  obtain ⟨hM_ge, hmin⟩ :=
    mhDensityKernel_independence_minorization ν hf_meas hf_pos hf_int hq_meas hq_int hM_pos hdom
  exact mhDensityKernel_ergodic_of_minorization ν hf_meas hf_nn hf_int hq_unc hq_nn
    (fun _ ↦ hq_int) (ψ := π) (ε := M⁻¹) (inv_pos.mpr hM_pos)
    (inv_le_one_of_one_le₀ hM_ge) hmin

/-- **Countable-State Discrete `L¹(π)` Ergodicity of Metropolis–Hastings** (Wasserman, §24.4):
on any countable discrete state space `ι`, pairing `mhDensityKernel_isStationaryDistribution` with
`Ch23.ergodic_markov_chain_convergence_integrable`, an irreducible ergodic Metropolis–Hastings
chain targeting normalized PMF `f` has `π = Measure.count.withDensity (ofReal ∘ f)` as its unique
stationary distribution (with `π.real {j} = f j`), converges to `π` in total variation from every
initial probability measure, and obeys `(1 / N) ∑_{n=1}^N g(X_n) → ∫ g dπ` almost surely for every
`π`-integrable observable `g ∈ L¹(π)`. -/
theorem mhDensityKernel_countable_ergodic_integrable {ι : Type*} [Countable ι] [Nonempty ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {f : ι → ℝ} {q : ι → ι → ℝ}
    (hf_nn : ∀ x, 0 ≤ f x) (hf_int : ∫⁻ x, ENNReal.ofReal (f x) ∂Measure.count = 1)
    (hq_nn : ∀ x y, 0 ≤ q x y)
    (hq_int : ∀ x, ∫⁻ y, ENNReal.ofReal (q x y) ∂Measure.count = 1)
    (hirr : let : IsMarkovKernel (mhDensityKernel Measure.count f q) :=
        mhDensityKernel_isMarkov Measure.count f .of_discrete hq_int
      Kernel.IsIrreducible Measure.count (mhDensityKernel Measure.count f q))
    (herg : let : IsMarkovKernel (mhDensityKernel Measure.count f q) :=
        mhDensityKernel_isMarkov Measure.count f .of_discrete hq_int
      Ch23.IsErgodicChain (mhDensityKernel Measure.count f q)) :
    let κ := mhDensityKernel Measure.count f q
    let : IsMarkovKernel κ := mhDensityKernel_isMarkov Measure.count f .of_discrete hq_int
    let π := Measure.count.withDensity fun x ↦ ENNReal.ofReal (f x)
    Ch23.IsStationaryDistribution κ π ∧
      (∀ π' : Measure ι, Ch23.IsStationaryDistribution κ π' → π' = π) ∧
      (∀ j : ι, π.real {j} = f j) ∧
      (∀ j : ι, π.real {j} = (κ.meanReturnTime j)⁻¹.toReal) ∧
      Ch23.HasLimitingDistribution κ π ∧
      (∀ (ν : Measure ι) [IsProbabilityMeasure ν],
        Tendsto (fun n : ℕ ↦ tvDist ((κ ^ n) ∘ₘ ν) π) atTop (𝓝 0)) ∧
      (∀ (ν : Measure ι) [IsFiniteMeasure ν] {g : ι → ℝ},
        Integrable g π →
          ∀ᵐ ω ∂TauCeti.Probability.markovChainLaw ν κ,
            Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.range N, g (ω (n + 1))) / (N : ℝ))
              atTop (𝓝 (∫ x, g x ∂π))) := by
  intro κ _ π
  have hstat : Ch23.IsStationaryDistribution κ π :=
    mhDensityKernel_isStationaryDistribution Measure.count .of_discrete hf_nn hf_int
      .of_discrete hq_nn hq_int
  have : Kernel.IsIrreducible Measure.count κ := hirr
  obtain ⟨π', _, hπ'_uniq, hret, hlim, htv, herg_avg⟩ :=
    Ch23.ergodic_markov_chain_convergence_integrable κ herg
  have huniq : π = π' := hπ'_uniq π hstat
  subst huniq
  refine ⟨hstat, hπ'_uniq, fun j ↦ ?_, hret, hlim, htv, herg_avg⟩
  rw [measureReal_def, withDensity_apply _ (measurableSet_singleton j), lintegral_singleton,
    Measure.count_singleton, mul_one, ENNReal.toReal_ofReal (hf_nn j)]

end MetropolisHastings

end AllOfStatistics.Ch24
