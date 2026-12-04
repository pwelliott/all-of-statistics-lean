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

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Chapter 24: Simulation Methods

Formalization of foundational Monte Carlo and MCMC results from Chapter 24 of Larry Wasserman's
*All of Statistics*:

* **Basic Monte Carlo** (Wasserman, Section 24.2): sample mean estimator `mcEstimate`,
  unbiasedness, variance reduction `Var(Î) = σ² / n`, almost sure convergence via SLLN, and
  asymptotic normality via the CLT.
* **Importance Sampling** (Wasserman, Section 24.3 & Theorem 24.5): importance-weighted estimator,
  unbiasedness under support domination, and optimality of the proposal density
  `g*(x) = |h(x)| f(x) / ∫ |h(s)| f(s) dν` minimizing both second moment and variance.
* **Metropolis–Hastings MCMC** (Wasserman, Section 24.4): general-kernel acceptance and
  reversibility (`ProbabilityTheory.Kernel.metropolisHastings`), continuous-density MH kernels
  (`mhDensityKernel`, detailed balance & stationarity w.r.t. density `f dν`, symmetric and
  independence proposal specializations), and finite-state MH acceptance, detailed balance,
  Markovicity, stationarity (`TauCeti.metropolisHastingsKernel`), and ergodic convergence
  (`mh_ergodic_convergence`).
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

end MetropolisHastings

end AllOfStatistics.Ch24
