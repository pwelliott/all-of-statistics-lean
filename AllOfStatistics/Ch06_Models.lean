/-
Copyright (c) 2026 All of Statistics Formalization Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: All of Statistics Formalization Contributors
-/
module

public import AllOfStatistics.Ch05_Convergence
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Kernel.Defs
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import TauCeti.Probability.Distributions.Gaussian.Quantile
public import TauCeti.Statistics.Experiments.ConfidenceSets
public import TauCeti.Statistics.Experiments.Risk
public import TauCeti.Statistics.Experiments.Tests

import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Chapter 6: Models, Statistical Inference and Learning

Core abstractions for statistical inference from Chapter 6 of Larry Wasserman's
*All of Statistics*.

## Design Notes

* **Parametric statistical models**: Standardized directly on bare functions
  `P : Θ → Measure Ω` for frequentist APIs (matching Tau Ceti's `risk`, `testPower`,
  `HasTestLevel`, `HasConfidenceCoverage`, and `fisherInformation`), and Markov kernels
  `ProbabilityTheory.Kernel Θ Ω` (which coerce automatically to `Θ → Measure Ω`) when
  measurability in `θ` is needed (e.g., Bayesian integration).
* **Bias, Variance, and MSE**: Defined for real-valued estimators `θ_hat : Ω → ℝ`
  using Mathlib's Bochner integral `μ[θ_hat]` and variance `Var[θ_hat; μ]`, and
  linked directly to `TauCeti.risk` under squared-error loss.
* **Asymptotic inference**: Weak consistency (`IsWeaklyConsistent`), asymptotic
  confidence coverage (`HasAsymptoticCoverage`), asymptotic test level
  (`HasAsymptoticLevel`), consistency from `MSE → 0` (Wasserman, Theorem 6.10),
  asymptotic normality (Wasserman, Definition 6.12), and asymptotic `1 - α` coverage
  of the Normal-based confidence interval (Wasserman, Theorem 6.16).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped MeasureTheory ProbabilityTheory Topology

namespace AllOfStatistics.Ch06

section PointEstimation

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The **bias** of a real-valued estimator `θ_hat` of a scalar parameter `θ`
under a measure `μ` (Wasserman, Section 6.3.1):
`Bias(θ_hat) = 𝔼[θ_hat] - θ`. -/
noncomputable def bias (μ : Measure Ω) (θ_hat : Ω → ℝ) (θ : ℝ) : ℝ :=
  μ[θ_hat] - θ

/-- The **mean squared error (MSE)** of a real-valued estimator `θ_hat` of `θ`
under a measure `μ` (Wasserman, Section 6.3.1):
`MSE(θ_hat) = 𝔼[(θ_hat - θ)^2]`. -/
noncomputable def mse (μ : Measure Ω) (θ_hat : Ω → ℝ) (θ : ℝ) : ℝ :=
  ∫ ω, (θ_hat ω - θ) ^ 2 ∂μ

/-- **Bridge to Tau Ceti's decision-theoretic risk**:
Under a model `P : ℝ → Measure Ω`, the MSE of a measurable estimator `θ_hat`
coincides with `TauCeti.risk` for squared-error loss `L(θ, a) = (a - θ)^2`
applied to the deterministic decision rule `Kernel.deterministic θ_hat`. -/
theorem mse_eq_tauceti_risk {P : ℝ → Measure Ω} {θ_hat : Ω → ℝ}
    (hmeas : Measurable θ_hat) (θ : ℝ) :
    mse (P θ) θ_hat θ =
      TauCeti.risk P (fun t a => (a - t) ^ 2) (Kernel.deterministic θ_hat hmeas) θ := by
  rw [mse, TauCeti.risk_def, Measure.deterministic_comp_eq_map]
  symm
  exact integral_map hmeas.aemeasurable (by fun_prop)

/-- **Bias–Variance Decomposition** (Wasserman, Theorem 6.9):
For any square-integrable (`MemLp θ_hat 2 μ`) real-valued estimator `θ_hat` of `θ`
under a probability measure `μ`,
`MSE(θ_hat) = Bias(θ_hat)^2 + Var(θ_hat)`. -/
theorem mse_eq_bias_sq_add_variance {μ : Measure Ω} [IsProbabilityMeasure μ]
    {θ_hat : Ω → ℝ} (hθ : MemLp θ_hat 2 μ) (θ : ℝ) :
    mse μ θ_hat θ = (bias μ θ_hat θ) ^ 2 + Var[θ_hat; μ] := by
  have h1 : Integrable θ_hat μ := hθ.integrable one_le_two
  have h2 : Integrable (fun ω => (θ_hat ω - μ[θ_hat]) ^ 2) μ := by
    simpa [pow_two] using (hθ.sub (memLp_const μ[θ_hat])).integrable_sq
  have h_cross : Integrable (fun ω => 2 * (θ_hat ω - μ[θ_hat]) * (μ[θ_hat] - θ)) μ := by
    have hsub : Integrable (fun ω => θ_hat ω - μ[θ_hat]) μ := h1.sub (integrable_const _)
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      hsub.const_mul (2 * (μ[θ_hat] - θ))
  have h2_cross :
      Integrable (fun ω => (θ_hat ω - μ[θ_hat]) ^ 2 +
        2 * (θ_hat ω - μ[θ_hat]) * (μ[θ_hat] - θ)) μ :=
    h2.add h_cross
  have h_const : Integrable (fun _ : Ω => (μ[θ_hat] - θ) ^ 2) μ := integrable_const _
  have h_decomp : (fun ω => (θ_hat ω - θ) ^ 2) =
      fun ω => ((θ_hat ω - μ[θ_hat]) ^ 2 + 2 * (θ_hat ω - μ[θ_hat]) * (μ[θ_hat] - θ)) +
        (μ[θ_hat] - θ) ^ 2 := by
    ext ω
    ring
  rw [mse, h_decomp, integral_add h2_cross h_const, integral_add h2 h_cross]
  have h_zero : ∫ ω, 2 * (θ_hat ω - μ[θ_hat]) * (μ[θ_hat] - θ) ∂μ = 0 := by
    have h_rewrite : (fun ω => 2 * (θ_hat ω - μ[θ_hat]) * (μ[θ_hat] - θ)) =
        fun ω => (2 * (μ[θ_hat] - θ)) * (θ_hat ω - μ[θ_hat]) := by
      ext ω
      ring
    rw [h_rewrite, integral_const_mul, integral_sub h1 (integrable_const _)]
    simp
  rw [h_zero, add_zero, integral_const, probReal_univ, one_smul,
    ← ProbabilityTheory.variance_eq_integral hθ.aestronglyMeasurable.aemeasurable, bias]
  ring

end PointEstimation

section Asymptotics

/-- **Weak consistency** of a sequence of estimators `T` for a parameter `θ` under
measure `μ` (Wasserman, Definition 6.7): `T_n → θ` in probability (`TendstoInMeasure`). -/
def IsWeaklyConsistent {Ω E : Type*} [MeasurableSpace Ω] [PseudoMetricSpace E]
    (μ : Measure Ω) (T : ℕ → Ω → E) (θ : E) : Prop :=
  TendstoInMeasure μ T Filter.atTop (fun _ ↦ θ)

/-- **Asymptotic confidence coverage** `1 - α` for a sequence of confidence sets `C n`
under sampling models `P n` on observation spaces `X n` (Wasserman, Section 6.3.2):
each `P n θ` is a probability measure, each `{x | θ ∈ C n x}` is measurable, and for every `θ`
and `ε > 0`, eventually `1 - α - ε ≤ (P n θ).real {x | θ ∈ C n x}`. -/
def HasAsymptoticCoverage {Θ : Type*} {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    (P : ∀ n, Θ → Measure (X n)) (C : ∀ n, X n → Set Θ) (α : ℝ) : Prop :=
  (∀ n θ, IsProbabilityMeasure (P n θ)) ∧
    (∀ n θ, MeasurableSet {x | θ ∈ C n x}) ∧
      ∀ θ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop,
        1 - α - ε ≤ (P n θ).real {x | θ ∈ C n x}

/-- **Asymptotic test level** `α` for a sequence of randomized tests `φ n` on null
hypothesis `H₀` under sampling models `P n` on observation spaces `X n`:
each `P n θ` is a probability measure, each `φ n` is a statistical test, and for every
`θ ∈ H₀` and `ε > 0`, eventually `TauCeti.testPower (P n) (φ n) θ ≤ α + ε`. -/
def HasAsymptoticLevel {Θ : Type*} {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    (P : ∀ n, Θ → Measure (X n)) (H₀ : Set Θ) (α : ℝ) (φ : ∀ n, X n → ℝ) : Prop :=
  (∀ n θ, IsProbabilityMeasure (P n θ)) ∧
    (∀ n, TauCeti.IsStatisticalTest (φ n)) ∧
      ∀ θ ∈ H₀, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop,
        TauCeti.testPower (P n) (φ n) θ ≤ α + ε

/-- Exact `(1 - α)` finite-sample confidence coverage at every `n` implies asymptotic
coverage `1 - α`. -/
theorem hasAsymptoticCoverage_of_forall_hasConfidenceCoverage {Θ : Type*} {X : ℕ → Type*}
    [∀ n, MeasurableSpace (X n)] {P : ∀ n, Θ → Measure (X n)}
    [∀ n θ, IsProbabilityMeasure (P n θ)] {C : ∀ n, X n → Set Θ} {α : ℝ}
    (h : ∀ n, TauCeti.HasConfidenceCoverage (P n) (C n) α) :
    HasAsymptoticCoverage P C α :=
  ⟨inferInstance, fun n θ ↦ (h n).measurableSet θ, fun θ _ _ ↦
    Eventually.of_forall fun n ↦ by linarith [(h n).le_measureReal θ]⟩

/-- Exact finite-sample level `α` at every `n` implies asymptotic level `α`. -/
theorem hasAsymptoticLevel_of_forall_hasTestLevel {Θ : Type*} {X : ℕ → Type*}
    [∀ n, MeasurableSpace (X n)] {P : ∀ n, Θ → Measure (X n)}
    [∀ n θ, IsProbabilityMeasure (P n θ)] {H₀ : Set Θ} {α : ℝ} {φ : ∀ n, X n → ℝ}
    (h : ∀ n, TauCeti.HasTestLevel (P n) H₀ α (φ n)) :
    HasAsymptoticLevel P H₀ α φ :=
  ⟨inferInstance, fun n ↦ (h n).isStatisticalTest, fun θ hθ _ _ ↦
    Eventually.of_forall fun n ↦ by linarith [(h n).testPower_le hθ]⟩

/-- **Consistency from vanishing MSE** (Wasserman, Theorem 6.10):
If `T_n` is square-integrable under probability measure `μ` for every `n` and
`MSE(T_n) → 0` as `n → ∞`, then `T_n` is weakly consistent for `θ`. -/
theorem isWeaklyConsistent_of_mse_tendsto_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T : ℕ → Ω → ℝ} {θ : ℝ}
    (hT : ∀ n, MemLp (T n) 2 μ)
    (hmse : Tendsto (fun n ↦ mse μ (T n) θ) Filter.atTop (𝓝 0)) :
    IsWeaklyConsistent μ T θ := by
  rw [IsWeaklyConsistent, tendstoInMeasure_iff_measureReal_dist]
  intro ε hε
  have hbound : ∀ n, μ.real {ω | ε ≤ dist (T n ω) θ} ≤ mse μ (T n) θ / ε ^ 2 := by
    intro n
    have h_int : Integrable (fun ω ↦ (T n ω - θ) ^ 2) μ := by
      simpa [pow_two] using ((hT n).sub (memLp_const θ)).integrable_sq
    have h_nonneg : 0 ≤ᵐ[μ] fun ω ↦ (T n ω - θ) ^ 2 :=
      Eventually.of_forall fun _ ↦ sq_nonneg _
    have h_markov := mul_meas_ge_le_integral_of_nonneg h_nonneg h_int (ε ^ 2)
    have h_set : {ω | ε ≤ dist (T n ω) θ} = {ω | ε ^ 2 ≤ (T n ω - θ) ^ 2} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Real.dist_eq]
      rw [sq_le_sq, abs_of_pos hε]
    rw [h_set, mse]
    exact (le_div_iff₀' (sq_pos_of_pos hε)).2 h_markov
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun _ ↦ measureReal_nonneg) hbound
  simpa using hmse.div_const (ε ^ 2)

/-- **Asymptotic Normality of an Estimator** (Wasserman, Definition 6.12):
`θ_hat` is asymptotically Normal with standard error `se` under `μ` if
`(θ_hat n - θ) / se n →ᵈ N(0, 1)`. -/
def IsAsymptoticallyNormal {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (θ_hat se : ℕ → Ω → ℝ) (θ : ℝ) : Prop :=
  TendstoInDistribution (fun n ω ↦ (θ_hat n ω - θ) / se n ω) Filter.atTop (id : ℝ → ℝ)
    (fun _ ↦ μ) (gaussianReal 0 1)

/-- **Standard Normal Quantile `z_u = Φ⁻¹(u)`** (Wasserman, Section 6.3.2 & 10.2). -/
noncomputable def normalQuantile (u : ℝ) : ℝ :=
  (gaussianReal 0 1).quantile u

/-- **Normal-Based `(1 - α)` Confidence Interval** (Wasserman, Theorem 6.16):
`C_n = (θ_hat - z_{α/2} se, θ_hat + z_{α/2} se)`, where `z_{α/2} = Φ⁻¹(1 - α/2)`. -/
noncomputable def normalConfidenceInterval (θ_hat se α : ℝ) : Set ℝ :=
  Set.Ioo (θ_hat - normalQuantile (1 - α / 2) * se)
    (θ_hat + normalQuantile (1 - α / 2) * se)

/-- **Portmanteau Convergence on `gaussianReal 0 1`-Continuity Sets**:
if `Z n →ᵈ N(0, 1)` under probability measures `μ n` and `(gaussianReal 0 1) (frontier s) = 0`
for measurable `s`, then `(μ n).real {ω | Z n ω ∈ s} → (gaussianReal 0 1).real s`. -/
theorem tendsto_measureReal_of_null_frontier_gaussianReal {X : ℕ → Type*}
    [∀ n, MeasurableSpace (X n)] {μ : ∀ n, Measure (X n)} [∀ n, IsProbabilityMeasure (μ n)]
    {Z : ∀ n, X n → ℝ}
    (h : TendstoInDistribution Z Filter.atTop (id : ℝ → ℝ) μ (gaussianReal 0 1))
    {s : Set ℝ} (hs : MeasurableSet s) (hfront : gaussianReal 0 1 (frontier s) = 0) :
    Tendsto (fun n ↦ (μ n).real {ω | Z n ω ∈ s}) Filter.atTop
      (𝓝 ((gaussianReal 0 1).real s)) := by
  have hlim := MeasureTheory.ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    h.tendsto (by simpa [Measure.map_id] using hfront)
  have hreal := (ENNReal.tendsto_toReal (measure_ne_top (gaussianReal 0 1) s)).comp
    (by simpa [Measure.map_id] using hlim)
  refine hreal.congr fun n ↦ ?_
  dsimp only [Function.comp_apply]
  rw [measureReal_def, Measure.map_apply_of_aemeasurable (h.forall_aemeasurable n) hs]
  rfl

/-- **Standard Normal Quantile Positivity** for upper-tail levels `u ∈ (1/2, 1)`. -/
theorem normalQuantile_pos {u : ℝ} (hu₁ : (1 : ℝ) / 2 < u) (hu₂ : u < 1) :
    0 < normalQuantile u := by
  have hcdf : cdf (gaussianReal 0 1) 0 < cdf (gaussianReal 0 1) (normalQuantile u) := by
    rw [TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero, normalQuantile,
      TauCeti.Probability.cdf_quantile_gaussianReal 0 one_ne_zero ⟨by linarith, hu₂⟩]
    exact hu₁
  exact (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).lt_iff_lt.mp hcdf

/-- **Standard Normal Central Interval Mass**:
for `α ∈ (0, 1)` and `z = Φ⁻¹(1 - α/2)`, `(gaussianReal 0 1).real (Ioo (-z) z) = 1 - α`. -/
theorem measureReal_gaussianReal_Ioo_quantile {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    (gaussianReal 0 1).real (Set.Ioo (-normalQuantile (1 - α / 2)) (normalQuantile (1 - α / 2))) =
      1 - α := by
  let z := normalQuantile (1 - α / 2)
  have hu : 1 - α / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
  have hz_pos : 0 < z := normalQuantile_pos (by linarith [hα.2]) (by linarith [hα.1])
  change (gaussianReal 0 1).real (Set.Ioo (-z) z) = 1 - α
  rw [TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one 0 one_ne_zero
    (by linarith : -z ≤ z) Subset.rfl Ioo_subset_Icc_self]
  simp only [sub_zero, NNReal.coe_one, Real.sqrt_one, div_one,
    TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
  dsimp only [z]
  rw [normalQuantile, TauCeti.Probability.cdf_quantile_gaussianReal 0 one_ne_zero hu]
  ring

private lemma gaussianReal_frontier_Ioo_eq_zero {a b : ℝ} (hab : a < b) :
    gaussianReal 0 1 (frontier (Set.Ioo a b)) = 0 := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  rw [frontier_Ioo hab, ← Set.singleton_union]
  exact measure_union_null (measure_singleton a) (measure_singleton b)

private lemma mem_normalCI_iff_div_mem_Ioo {θ θ_hat se α : ℝ} (hse : 0 < se) :
    θ ∈ normalConfidenceInterval θ_hat se α ↔
      (θ_hat - θ) / se ∈ Set.Ioo (-normalQuantile (1 - α / 2)) (normalQuantile (1 - α / 2)) := by
  simp only [normalConfidenceInterval, Set.mem_Ioo]
  rw [lt_div_iff₀ hse, div_lt_iff₀ hse]
  constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- **Asymptotic Coverage of the Normal-Based Confidence Interval** (Wasserman, Theorem 6.16):
if `θ_hat` is asymptotically Normal with positive standard error `se`, and `α ∈ (0, 1)`, then
`ℙ(θ ∈ (θ_hatₙ - z_{α/2} seₙ, θ_hatₙ + z_{α/2} seₙ)) → 1 - α` as `n → ∞`. -/
theorem normalConfidenceInterval_asymptotic_coverage {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {θ_hat se : ℕ → Ω → ℝ} {θ α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hse : ∀ n ω, 0 < se n ω)
    (hnorm : IsAsymptoticallyNormal μ θ_hat se θ) :
    Tendsto (fun n ↦ μ.real {ω | θ ∈ normalConfidenceInterval (θ_hat n ω) (se n ω) α})
      Filter.atTop (𝓝 (1 - α)) := by
  let z := normalQuantile (1 - α / 2)
  have hz_pos : 0 < z := normalQuantile_pos (by linarith [hα.2]) (by linarith [hα.1])
  have hfront : gaussianReal 0 1 (frontier (Set.Ioo (-z) z)) = 0 :=
    gaussianReal_frontier_Ioo_eq_zero (by linarith)
  have hlim := tendsto_measureReal_of_null_frontier_gaussianReal (X := fun _ ↦ Ω)
    (μ := fun _ ↦ μ) hnorm measurableSet_Ioo hfront
  rw [measureReal_gaussianReal_Ioo_quantile hα] at hlim
  refine hlim.congr fun n ↦ ?_
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq]
  exact (mem_normalCI_iff_div_mem_Ioo (hse n ω)).symm

/-- **Normal-Based Confidence Interval Has Asymptotic Coverage `1 - α`** (Wasserman, Theorem 6.16):
packaged version matching `AllOfStatistics.Ch06.HasAsymptoticCoverage`. -/
theorem hasAsymptoticCoverage_normalConfidenceInterval {X : ℕ → Type*}
    [∀ n, MeasurableSpace (X n)] {P : ∀ n, ℝ → Measure (X n)}
    [∀ n θ, IsProbabilityMeasure (P n θ)] {θ_hat se : ∀ n, X n → ℝ} {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hse_pos : ∀ n x, 0 < se n x)
    (hmeas_hat : ∀ n, Measurable (θ_hat n)) (hmeas_se : ∀ n, Measurable (se n))
    (hnorm : ∀ θ : ℝ, TendstoInDistribution (fun n x ↦ (θ_hat n x - θ) / se n x) Filter.atTop
      (id : ℝ → ℝ) (fun n ↦ P n θ) (gaussianReal 0 1)) :
    HasAsymptoticCoverage P (fun n x ↦ normalConfidenceInterval (θ_hat n x) (se n x) α) α := by
  refine ⟨inferInstance, fun n θ ↦ ?_, fun θ ε hε ↦ ?_⟩
  · have hm_lo : Measurable fun x ↦ θ_hat n x - normalQuantile (1 - α / 2) * se n x :=
      (hmeas_hat n).sub (measurable_const.mul (hmeas_se n))
    have hm_hi : Measurable fun x ↦ θ_hat n x + normalQuantile (1 - α / 2) * se n x :=
      (hmeas_hat n).add (measurable_const.mul (hmeas_se n))
    change MeasurableSet {x | θ_hat n x - normalQuantile (1 - α / 2) * se n x < θ ∧
      θ < θ_hat n x + normalQuantile (1 - α / 2) * se n x}
    exact (measurableSet_lt hm_lo measurable_const).inter
      (measurableSet_lt measurable_const hm_hi)
  · let z := normalQuantile (1 - α / 2)
    have hz_pos : 0 < z := normalQuantile_pos (by linarith [hα.2]) (by linarith [hα.1])
    have hfront : gaussianReal 0 1 (frontier (Set.Ioo (-z) z)) = 0 :=
      gaussianReal_frontier_Ioo_eq_zero (by linarith)
    have hlim := tendsto_measureReal_of_null_frontier_gaussianReal (X := X)
      (hnorm θ) measurableSet_Ioo hfront
    rw [measureReal_gaussianReal_Ioo_quantile hα] at hlim
    have hcov : Tendsto (fun n ↦ (P n θ).real {x | θ ∈ normalConfidenceInterval (θ_hat n x)
        (se n x) α}) Filter.atTop (𝓝 (1 - α)) := by
      refine hlim.congr fun n ↦ ?_
      congr 1
      ext x
      simp only [Set.mem_ofPred_eq]
      exact (mem_normalCI_iff_div_mem_Ioo (hse_pos n x)).symm
    exact ((tendsto_order.1 hcov).1 (1 - α - ε) (by linarith)).mono fun _ h ↦ h.le

end Asymptotics

end AllOfStatistics.Ch06
