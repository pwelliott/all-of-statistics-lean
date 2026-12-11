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

/-- **Consistency from Vanishing Bias and Variance** (Wasserman, Theorem 6.10):
if `T_n` is square-integrable under probability measure `μ` for every `n`,
`Bias(T_n) → 0`, and `Var(T_n) → 0` as `n → ∞`, then `T_n` is weakly consistent for `θ`. -/
theorem isWeaklyConsistent_of_bias_and_variance_tendsto_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T : ℕ → Ω → ℝ} {θ : ℝ}
    (hT : ∀ n, MemLp (T n) 2 μ)
    (hbias : Tendsto (fun n ↦ bias μ (T n) θ) Filter.atTop (𝓝 0))
    (hvar : Tendsto (fun n ↦ Var[T n; μ]) Filter.atTop (𝓝 0)) :
    IsWeaklyConsistent μ T θ := by
  refine isWeaklyConsistent_of_mse_tendsto_zero hT ?_
  have h_eq : (fun n ↦ mse μ (T n) θ) = fun n ↦ (bias μ (T n) θ) ^ 2 + Var[T n; μ] :=
    funext fun n ↦ mse_eq_bias_sq_add_variance (hT n) θ
  rw [h_eq]
  simpa using (hbias.pow 2).add hvar

/-- **Consistency from Vanishing Bias and Standard Error** (Wasserman, Theorem 6.10):
if `T_n` is square-integrable under probability measure `μ` for every `n`,
`Bias(T_n) → 0`, and `se(T_n) = √Var(T_n) → 0` as `n → ∞`, then `T_n` is weakly consistent
for `θ`. -/
theorem isWeaklyConsistent_of_bias_and_se_tendsto_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T : ℕ → Ω → ℝ} {θ : ℝ}
    (hT : ∀ n, MemLp (T n) 2 μ)
    (hbias : Tendsto (fun n ↦ bias μ (T n) θ) Filter.atTop (𝓝 0))
    (hse : Tendsto (fun n ↦ √Var[T n; μ]) Filter.atTop (𝓝 0)) :
    IsWeaklyConsistent μ T θ := by
  have hvar : Tendsto (fun n ↦ Var[T n; μ]) Filter.atTop (𝓝 0) := by
    have hsq : (fun n ↦ Var[T n; μ]) = fun n ↦ (√Var[T n; μ]) ^ 2 :=
      funext fun n ↦ (Real.sq_sqrt (variance_nonneg (T n) μ)).symm
    rw [hsq]
    simpa using hse.pow 2
  exact isWeaklyConsistent_of_bias_and_variance_tendsto_zero hT hbias hvar

/-- **Asymptotic Normality of an Estimator** (Wasserman, Definition 6.12):
`θ_hat` is asymptotically Normal with standard error `se` under `μ` if
`(θ_hat n - θ) / se n →ᵈ N(0, 1)`. -/
def IsAsymptoticallyNormal {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (θ_hat se : ℕ → Ω → ℝ) (θ : ℝ) : Prop :=
  TendstoInDistribution (fun n ω ↦ (θ_hat n ω - θ) / se n ω) Filter.atTop (id : ℝ → ℝ)
    (fun _ ↦ μ) (gaussianReal 0 1)

/-- **Asymptotic Normality on `ℕ`-Indexed Sample Spaces** (Wasserman, Definition 6.12):
`θ_hat n : X n → ℝ` is asymptotically Normal with standard error `se n : X n → ℝ` under
sample-size-indexed probability measures `P n : Measure (X n)` if
`(θ_hat n - θ) / se n →ᵈ N(0, 1)`. -/
def IsAsymptoticallyNormalIndexed {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    (P : ∀ n, Measure (X n)) [∀ n, IsProbabilityMeasure (P n)]
    (θ_hat se : ∀ n, X n → ℝ) (θ : ℝ) : Prop :=
  TendstoInDistribution (fun n x ↦ (θ_hat n x - θ) / se n x) Filter.atTop (id : ℝ → ℝ)
    P (gaussianReal 0 1)

/-- Fixed-space `IsAsymptoticallyNormal` coincides with the constant-space specialization of
`IsAsymptoticallyNormalIndexed`. -/
theorem isAsymptoticallyNormal_iff_indexed {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (θ_hat se : ℕ → Ω → ℝ) (θ : ℝ) :
    IsAsymptoticallyNormal μ θ_hat se θ ↔
      IsAsymptoticallyNormalIndexed (fun _ ↦ μ) θ_hat se θ :=
  Iff.rfl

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

/-- **Indexed-Space Asymptotic Coverage of the Normal-Based CI** (Wasserman, Theorem 6.16):
under sample-size-indexed probability spaces `(X n, P n)`, if `θ_hat` is asymptotically Normal
with positive standard error `se`, and `α ∈ (0, 1)`, then
`(P n).real {x | θ ∈ normalConfidenceInterval (θ_hat n x) (se n x) α} → 1 - α`. -/
theorem normalConfidenceInterval_asymptotic_coverage_indexed {X : ℕ → Type*}
    [∀ n, MeasurableSpace (X n)] {P : ∀ n, Measure (X n)}
    [∀ n, IsProbabilityMeasure (P n)] {θ_hat se : ∀ n, X n → ℝ} {θ α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hse : ∀ n x, 0 < se n x)
    (hnorm : IsAsymptoticallyNormalIndexed P θ_hat se θ) :
    Tendsto (fun n ↦ (P n).real {x | θ ∈ normalConfidenceInterval (θ_hat n x) (se n x) α})
      Filter.atTop (𝓝 (1 - α)) := by
  let z := normalQuantile (1 - α / 2)
  have hz_pos : 0 < z := normalQuantile_pos (by linarith [hα.2]) (by linarith [hα.1])
  have hfront : gaussianReal 0 1 (frontier (Set.Ioo (-z) z)) = 0 :=
    gaussianReal_frontier_Ioo_eq_zero (by linarith)
  have hlim := tendsto_measureReal_of_null_frontier_gaussianReal (X := X)
    (μ := P) hnorm measurableSet_Ioo hfront
  rw [measureReal_gaussianReal_Ioo_quantile hα] at hlim
  refine hlim.congr fun n ↦ ?_
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq]
  exact (mem_normalCI_iff_div_mem_Ioo (hse n x)).symm

/-- **Asymptotic Coverage of the Normal-Based Confidence Interval** (Wasserman, Theorem 6.16):
if `θ_hat` is asymptotically Normal with positive standard error `se`, and `α ∈ (0, 1)`, then
`ℙ(θ ∈ (θ_hatₙ - z_{α/2} seₙ, θ_hatₙ + z_{α/2} seₙ)) → 1 - α` as `n → ∞`. -/
theorem normalConfidenceInterval_asymptotic_coverage {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {θ_hat se : ℕ → Ω → ℝ} {θ α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hse : ∀ n ω, 0 < se n ω)
    (hnorm : IsAsymptoticallyNormal μ θ_hat se θ) :
    Tendsto (fun n ↦ μ.real {ω | θ ∈ normalConfidenceInterval (θ_hat n ω) (se n ω) α})
      Filter.atTop (𝓝 (1 - α)) :=
  normalConfidenceInterval_asymptotic_coverage_indexed hα hse hnorm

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
  · have hcov := normalConfidenceInterval_asymptotic_coverage_indexed hα hse_pos (hnorm θ)
    exact ((tendsto_order.1 hcov).1 (1 - α - ε) (by linarith)).mono fun _ h ↦ h.le

/-- Slutsky-style indexed transfer: if `Aₙ →ᵈ Z` and `‖Bₙ - Aₙ‖ →ᵖ 0`, then `Bₙ →ᵈ Z`. -/
theorem tendstoInDistribution_of_sub_tendsto_zero_indexed {X : ℕ → Type*}
    [∀ n, MeasurableSpace (X n)] {P : ∀ n, Measure (X n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' E : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    [MeasurableSpace E] [SeminormedAddCommGroup E] [SecondCountableTopology E] [BorelSpace E]
    [Nonempty E] {A B : ∀ n, X n → E} {Z : Ω' → E}
    (hAZ : TendstoInDistribution A Filter.atTop Z P μ')
    (hsub : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {x | ε ≤ ‖B n x - A n x‖}) Filter.atTop (𝓝 0))
    (hB : ∀ n, AEMeasurable (B n) (P n)) :
    TendstoInDistribution B Filter.atTop Z P μ' := by
  have hZ : AEMeasurable Z μ' := hAZ.aemeasurable_limit
  have hA : ∀ n, AEMeasurable (A n) (P n) := hAZ.forall_aemeasurable
  let x₀ : E := Classical.arbitrary E
  let μB : ℕ → ProbabilityMeasure E := fun n ↦
    ⟨(P n).map (B n), (Measure.isProbabilityMeasure_map_iff (hB n)).mpr inferInstance⟩
  let μZ : ProbabilityMeasure E :=
    ⟨μ'.map Z, (Measure.isProbabilityMeasure_map_iff hZ).mpr inferInstance⟩
  suffices hlim : Tendsto μB Filter.atTop (𝓝 μZ) from ⟨hB, hZ, hlim⟩
  rw [tendsto_iff_forall_lipschitz_integral_tendsto]
  rintro F ⟨M, hF_bd⟩ ⟨L, hF_lip⟩
  change Tendsto (fun n ↦ ∫ ω, F ω ∂((P n).map (B n))) Filter.atTop (𝓝 (∫ ω, F ω ∂(μ'.map Z)))
  have hF_cont : Continuous F := hF_lip.continuous
  obtain rfl | hL := eq_zero_or_pos L
  · simp only [LipschitzWith.zero_iff] at hF_lip
    have hconst : F = fun _ ↦ F x₀ := funext fun y ↦ hF_lip y x₀
    rw [hconst]
    simp only [integral_const, probReal_univ, one_smul, tendsto_const_nhds]
  simp_rw [Metric.tendsto_nhds, Real.dist_eq]
  suffices ∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop,
      |∫ ω, F ω ∂((P n).map (B n)) - ∫ ω, F ω ∂(μ'.map Z)| < L * ε by
    intro ε hε
    convert this (ε / L) (by positivity) using 2
    field_simp
  intro ε hε
  have h_bd_val : ∀ y : E, ‖F y‖ ≤ ‖F x₀‖ + M := fun y ↦ by
    have h1 := hF_bd y x₀
    rw [Real.dist_eq] at h1
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    linarith [abs_sub_abs_le_abs_sub (F y) (F x₀)]
  have h_le : ∀ n, |∫ ω, F ω ∂((P n).map (B n)) - ∫ ω, F ω ∂(μ'.map Z)| ≤
      (L : ℝ) * (ε / 2) + M * (P n).real {x | ε / 2 ≤ ‖B n x - A n x‖} +
        |∫ ω, F ω ∂((P n).map (A n)) - ∫ ω, F ω ∂(μ'.map Z)| := by
    intro n
    refine (abs_sub_le (∫ ω, F ω ∂((P n).map (B n))) (∫ ω, F ω ∂((P n).map (A n)))
      (∫ ω, F ω ∂(μ'.map Z))).trans ?_
    gcongr
    have h_int_B : Integrable (fun x ↦ F (B n x)) (P n) :=
      Integrable.of_bound (hF_cont.measurable.comp_aemeasurable (hB n)).aestronglyMeasurable
        (‖F x₀‖ + M) (ae_of_all _ fun a ↦ h_bd_val (B n a))
    have h_int_A : Integrable (fun x ↦ F (A n x)) (P n) :=
      Integrable.of_bound (hF_cont.measurable.comp_aemeasurable (hA n)).aestronglyMeasurable
        (‖F x₀‖ + M) (ae_of_all _ fun a ↦ h_bd_val (A n a))
    have h_int_sub : Integrable (fun a ↦ ‖F (B n a) - F (A n a)‖) (P n) :=
      (h_int_B.sub h_int_A).norm
    have hS : NullMeasurableSet {x | ‖B n x - A n x‖ < ε / 2} (P n) :=
      nullMeasurableSet_lt (continuous_norm.measurable.comp_aemeasurable ((hB n).sub (hA n)))
        aemeasurable_const
    rw [integral_map (hB n) hF_cont.aestronglyMeasurable,
      integral_map (hA n) hF_cont.aestronglyMeasurable,
      ← integral_sub h_int_B h_int_A, ← Real.norm_eq_abs]
    calc ‖∫ a, (F (B n a) - F (A n a)) ∂(P n)‖
        ≤ ∫ a, ‖F (B n a) - F (A n a)‖ ∂(P n) := norm_integral_le_integral_norm _
      _ = ∫ a in {x | ‖B n x - A n x‖ < ε / 2}, ‖F (B n a) - F (A n a)‖ ∂(P n) +
            ∫ a in {x | ε / 2 ≤ ‖B n x - A n x‖}, ‖F (B n a) - F (A n a)‖ ∂(P n) := by
          symm
          simp_rw [← not_lt]
          exact integral_add_compl₀ hS h_int_sub
      _ ≤ ∫ _ in {x | ‖B n x - A n x‖ < ε / 2}, (L : ℝ) * (ε / 2) ∂(P n) +
            ∫ _ in {x | ε / 2 ≤ ‖B n x - A n x‖}, M ∂(P n) := by
          refine add_le_add ?_ ?_
          · refine setIntegral_mono_on₀ h_int_sub.integrableOn integrableOn_const hS fun x hx ↦ ?_
            exact hF_lip.norm_sub_le_of_le hx.le
          · refine setIntegral_mono h_int_sub.integrableOn integrableOn_const fun a ↦ ?_
            rw [Real.norm_eq_abs, ← Real.dist_eq]
            exact hF_bd (B n a) (A n a)
      _ = (L : ℝ) * (ε / 2) * (P n).real {x | ‖B n x - A n x‖ < ε / 2} +
            M * (P n).real {x | ε / 2 ≤ ‖B n x - A n x‖} := by
          simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply,
            Set.univ_inter, smul_eq_mul]
          ring
      _ ≤ (L : ℝ) * (ε / 2) + M * (P n).real {x | ε / 2 ≤ ‖B n x - A n x‖} := by
          have hle1 : (P n).real {x | ‖B n x - A n x‖ < ε / 2} ≤ 1 := measureReal_le_one
          have hnn : (0 : ℝ) ≤ (L : ℝ) * (ε / 2) := by positivity
          exact add_le_add (mul_le_of_le_one_right hnn hle1) le_rfl
  let μA : ℕ → ProbabilityMeasure E := fun n ↦
    ⟨(P n).map (A n), (Measure.isProbabilityMeasure_map_iff (hA n)).mpr inferInstance⟩
  have hXZ_tend : Tendsto μA Filter.atTop (𝓝 μZ) := hAZ.tendsto
  rw [tendsto_iff_forall_lipschitz_integral_tendsto] at hXZ_tend
  have hF_tend : Tendsto
      (fun n ↦ |∫ ω, F ω ∂((P n).map (A n)) - ∫ ω, F ω ∂(μ'.map Z)|) Filter.atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp (hXZ_tend F ⟨M, hF_bd⟩ ⟨L, hF_lip⟩)
  have h_tend : Tendsto (fun n ↦ (L : ℝ) * (ε / 2) +
      M * (P n).real {x | ε / 2 ≤ ‖B n x - A n x‖} +
        |∫ ω, F ω ∂((P n).map (A n)) - ∫ ω, F ω ∂(μ'.map Z)|)
      Filter.atTop (𝓝 ((L : ℝ) * ε / 2)) := by
    have hlim_eq : (L : ℝ) * (ε / 2) + M * 0 + 0 = (L : ℝ) * ε / 2 := by ring
    rw [← hlim_eq]
    exact (tendsto_const_nhds.add ((hsub (ε / 2) (half_pos hε)).const_mul M)).add hF_tend
  have hlt : (L : ℝ) * ε / 2 < L * ε := half_lt_self (by positivity)
  filter_upwards [h_tend.eventually_lt_const hlt] with n hn using (h_le n).trans_lt hn

private lemma tendstoInDistribution_div_of_tendsto_one_indexed {X : ℕ → Type*}
    [∀ n, MeasurableSpace (X n)] {P : ∀ n, Measure (X n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {A R : ∀ n, X n → ℝ} {Z : Ω' → ℝ}
    (hAZ : TendstoInDistribution A Filter.atTop Z P μ')
    (hR_meas : ∀ n, AEMeasurable (R n) (P n))
    (hR_one : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {x | ε ≤ dist (R n x) 1}) Filter.atTop (𝓝 0)) :
    TendstoInDistribution (fun n x ↦ A n x / R n x) Filter.atTop Z P μ' := by
  have hA₁ : TendstoInDistribution (fun n x ↦ (A n x, (1 : ℝ))) Filter.atTop
      (fun ω ↦ (Z ω, (1 : ℝ))) P μ' :=
    hAZ.continuous_comp (g := fun a : ℝ ↦ (a, (1 : ℝ))) (by fun_prop)
  have hR_inv : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {x | ε ≤ dist (R n x)⁻¹ 1}) Filter.atTop (𝓝 0) := by
    intro ε hε
    obtain ⟨δ, hδ, hδ_cont⟩ :=
      Metric.continuousAt_iff.mp (continuousAt_inv₀ (one_ne_zero : (1 : ℝ) ≠ 0)) ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hR_one δ hδ)
      (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono fun x hx ↦ ?_)
    simp only [Set.mem_ofPred_eq] at hx ⊢
    by_contra! hlt
    exact hx.not_gt (by simpa using hδ_cont hlt)
  have h_pair : TendstoInDistribution (fun n x ↦ (A n x, (R n x)⁻¹)) Filter.atTop
      (fun ω ↦ (Z ω, (1 : ℝ))) P μ' := by
    refine tendstoInDistribution_of_sub_tendsto_zero_indexed hA₁ ?_
      (fun n ↦ (hAZ.forall_aemeasurable n).prodMk (hR_meas n).inv)
    intro ε hε
    refine (hR_inv ε hε).congr fun n ↦ ?_
    congr 1
    ext x
    simp [Prod.norm_def, Real.dist_eq, Real.norm_eq_abs]
  have hmul : TendstoInDistribution (fun n x ↦ A n x * (R n x)⁻¹) Filter.atTop
      (fun ω ↦ Z ω * (1 : ℝ)) P μ' :=
    h_pair.continuous_comp (g := fun p : ℝ × ℝ ↦ p.1 * p.2) (by fun_prop)
  simpa only [div_eq_mul_inv, mul_one] using hmul

/-- **Indexed-Space Slutsky Transfer for Estimated Standard Errors** (Wasserman, Theorem 6.16):
if `θ_hat` is asymptotically Normal with standard error `se > 0` on indexed spaces `(X n, P n)`,
and an estimated standard error `se_hat` satisfies `se_hat n / se n →^P 1`, then
`θ_hat` is also asymptotically Normal with standard error `se_hat`. -/
theorem isAsymptoticallyNormalIndexed_of_slutsky {X : ℕ → Type*}
    [∀ n, MeasurableSpace (X n)] {P : ∀ n, Measure (X n)}
    [∀ n, IsProbabilityMeasure (P n)] {θ_hat se se_hat : ∀ n, X n → ℝ} {θ : ℝ}
    (hnorm : IsAsymptoticallyNormalIndexed P θ_hat se θ)
    (hse_pos : ∀ n x, 0 < se n x)
    (hse_meas : ∀ n, AEMeasurable (se n) (P n))
    (hse_hat_meas : ∀ n, AEMeasurable (se_hat n) (P n))
    (hratio : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {x | ε ≤ dist (se_hat n x / se n x) 1}) Filter.atTop (𝓝 0)) :
    IsAsymptoticallyNormalIndexed P θ_hat se_hat θ := by
  have hdiv := tendstoInDistribution_div_of_tendsto_one_indexed
    (R := fun n x ↦ se_hat n x / se n x) hnorm
    (fun n ↦ (hse_hat_meas n).div (hse_meas n)) hratio
  refine hdiv.congr (fun n ↦ ae_of_all _ fun x ↦ ?_) (EventuallyEq.refl _ _)
  exact div_div_div_cancel_right₀ (hse_pos n x).ne' (θ_hat n x - θ) (se_hat n x)

/-- **Fixed-Space Slutsky Transfer for Estimated Standard Errors** (Wasserman, Theorem 6.16):
if `(θ_hat n - θ) / se n →ᵈ N(0, 1)` and `se_hat n / se n →^P 1`, then
`(θ_hat n - θ) / se_hat n →ᵈ N(0, 1)`. -/
theorem isAsymptoticallyNormal_of_slutsky {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {θ_hat se se_hat : ℕ → Ω → ℝ} {θ : ℝ}
    (hnorm : IsAsymptoticallyNormal μ θ_hat se θ)
    (hse_pos : ∀ n ω, 0 < se n ω)
    (hse_meas : ∀ n, AEMeasurable (se n) μ)
    (hse_hat_meas : ∀ n, AEMeasurable (se_hat n) μ)
    (hratio : TendstoInMeasure μ (fun n ω ↦ se_hat n ω / se n ω) Filter.atTop (fun _ ↦ (1 : ℝ))) :
    IsAsymptoticallyNormal μ θ_hat se_hat θ :=
  isAsymptoticallyNormalIndexed_of_slutsky hnorm hse_pos hse_meas hse_hat_meas
    fun ε hε ↦ (tendstoInMeasure_iff_measureReal_dist.mp hratio) ε hε

/-- **Indexed-Space Asymptotic Coverage under Eventual Positivity of `se`**
(Wasserman, Theorem 6.16): relaxes global `∀ n x, 0 < se n x` to
`(P n).real {x | se n x ≤ 0} → 0`. -/
theorem normalConfidenceInterval_asymptotic_coverage_of_eventually_pos_indexed {X : ℕ → Type*}
    [∀ n, MeasurableSpace (X n)] {P : ∀ n, Measure (X n)} [∀ n, IsProbabilityMeasure (P n)]
    {θ_hat se : ∀ n, X n → ℝ} {θ α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hnorm : IsAsymptoticallyNormalIndexed P θ_hat se θ)
    (hse_pos : Tendsto (fun n ↦ (P n).real {x | se n x ≤ 0}) Filter.atTop (𝓝 0)) :
    Tendsto (fun n ↦ (P n).real {x | θ ∈ normalConfidenceInterval (θ_hat n x) (se n x) α})
      Filter.atTop (𝓝 (1 - α)) := by
  let z := normalQuantile (1 - α / 2)
  have hz_pos : 0 < z := normalQuantile_pos (by linarith [hα.2]) (by linarith [hα.1])
  have hfront : gaussianReal 0 1 (frontier (Set.Ioo (-z) z)) = 0 :=
    gaussianReal_frontier_Ioo_eq_zero (by linarith)
  have hlim := tendsto_measureReal_of_null_frontier_gaussianReal (X := X) (μ := P) hnorm
    measurableSet_Ioo hfront
  rw [measureReal_gaussianReal_Ioo_quantile hα] at hlim
  let A : ∀ n, Set (X n) := fun n ↦ {x | θ ∈ normalConfidenceInterval (θ_hat n x) (se n x) α}
  let B : ∀ n, Set (X n) := fun n ↦ {x | (θ_hat n x - θ) / se n x ∈ Set.Ioo (-z) z}
  let E : ∀ n, Set (X n) := fun n ↦ {x | se n x ≤ 0}
  have hmem_iff : ∀ n x, 0 < se n x → (x ∈ A n ↔ x ∈ B n) :=
    fun n x hse ↦ mem_normalCI_iff_div_mem_Ioo hse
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
  have hlo : Tendsto (fun n ↦ (P n).real (B n) - (P n).real (E n)) Filter.atTop (𝓝 (1 - α)) := by
    simpa only [sub_zero] using hlim.sub hse_pos
  have hhi : Tendsto (fun n ↦ (P n).real (B n) + (P n).real (E n)) Filter.atTop (𝓝 (1 - α)) := by
    simpa only [add_zero] using hlim.add hse_pos
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi hle_BA hle_AB

private lemma tendsto_measureReal_nonpos_of_ratio_tendsto_one_indexed {X : ℕ → Type*}
    [∀ n, MeasurableSpace (X n)] {P : ∀ n, Measure (X n)} [∀ n, IsProbabilityMeasure (P n)]
    {se se_hat : ∀ n, X n → ℝ} (hse_pos : ∀ n x, 0 < se n x)
    (hratio : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {x | ε ≤ dist (se_hat n x / se n x) 1}) Filter.atTop (𝓝 0)) :
    Tendsto (fun n ↦ (P n).real {x | se_hat n x ≤ 0}) Filter.atTop (𝓝 0) := by
  have hsub : ∀ n, {x | se_hat n x ≤ 0} ⊆ {x | (1 / 2 : ℝ) ≤ dist (se_hat n x / se n x) 1} := by
    intro n x hx
    change se_hat n x ≤ 0 at hx
    change (1 / 2 : ℝ) ≤ dist (se_hat n x / se n x) 1
    rw [Real.dist_eq]
    have hneg : se_hat n x / se n x ≤ 0 := div_nonpos_of_nonpos_of_nonneg hx (hse_pos n x).le
    have h1 : 1 ≤ |se_hat n x / se n x - 1| := by
      rw [abs_of_nonpos (by linarith)]
      linarith
    linarith
  exact squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono (hsub n))
    (hratio (1 / 2) (by norm_num))

/-- **Indexed-Space Slutsky Normal Confidence Interval Coverage** (Wasserman, Theorem 6.16):
derives coverage from `(θ_hat - θ)/se →ᵈ N(0, 1)` and `se_hat / se →^P 1` without requiring
global pointwise positivity of `se_hat`. -/
theorem normalConfidenceInterval_asymptotic_coverage_of_slutsky_indexed {X : ℕ → Type*}
    [∀ n, MeasurableSpace (X n)] {P : ∀ n, Measure (X n)} [∀ n, IsProbabilityMeasure (P n)]
    {θ_hat se se_hat : ∀ n, X n → ℝ} {θ α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hse_pos : ∀ n x, 0 < se n x)
    (hse_meas : ∀ n, AEMeasurable (se n) (P n))
    (hse_hat_meas : ∀ n, AEMeasurable (se_hat n) (P n))
    (hnorm : IsAsymptoticallyNormalIndexed P θ_hat se θ)
    (hratio : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {x | ε ≤ dist (se_hat n x / se n x) 1}) Filter.atTop (𝓝 0)) :
    Tendsto (fun n ↦ (P n).real {x | θ ∈ normalConfidenceInterval (θ_hat n x) (se_hat n x) α})
      Filter.atTop (𝓝 (1 - α)) :=
  normalConfidenceInterval_asymptotic_coverage_of_eventually_pos_indexed hα
    (isAsymptoticallyNormalIndexed_of_slutsky hnorm hse_pos hse_meas hse_hat_meas hratio)
    (tendsto_measureReal_nonpos_of_ratio_tendsto_one_indexed hse_pos hratio)

/-- **Slutsky Normal Confidence Interval Coverage (Fixed Space)** (Wasserman, Theorem 6.16):
given asymptotic normality with standard error `se > 0` and consistent ratio `se_hat / se →^P 1`,
the plug-in interval `(θ_hat - z_{α/2} se_hat, θ_hat + z_{α/2} se_hat)` has asymptotic coverage
`1 - α` (without requiring global positivity of `se_hat`). -/
theorem normalConfidenceInterval_asymptotic_coverage_of_slutsky {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {θ_hat se se_hat : ℕ → Ω → ℝ} {θ α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hse_pos : ∀ n ω, 0 < se n ω)
    (hse_meas : ∀ n, AEMeasurable (se n) μ) (hse_hat_meas : ∀ n, AEMeasurable (se_hat n) μ)
    (hnorm : IsAsymptoticallyNormal μ θ_hat se θ)
    (hratio : TendstoInMeasure μ (fun n ω ↦ se_hat n ω / se n ω) Filter.atTop (fun _ ↦ (1 : ℝ))) :
    Tendsto (fun n ↦ μ.real {ω | θ ∈ normalConfidenceInterval (θ_hat n ω) (se_hat n ω) α})
      Filter.atTop (𝓝 (1 - α)) :=
  normalConfidenceInterval_asymptotic_coverage_of_slutsky_indexed hα hse_pos hse_meas hse_hat_meas
    hnorm (fun ε hε ↦ (tendstoInMeasure_iff_measureReal_dist.mp hratio) ε hε)

/-- **Slutsky Normal Confidence Interval Has Asymptotic Coverage `1 - α`**
(Wasserman, Theorem 6.16): packaged `HasAsymptoticCoverage` statement deriving coverage of the
plug-in interval `θ_hat ± z_{α/2} se_hat` via Slutsky's theorem from `(θ_hat - θ)/se →ᵈ N(0,1)`
and consistent `se_hat / se →^P 1` on `ℕ`-indexed sample spaces `(X n, P n)` (without requiring
global positivity of `se_hat`). -/
theorem hasAsymptoticCoverage_normalConfidenceInterval_of_slutsky {X : ℕ → Type*}
    [∀ n, MeasurableSpace (X n)] {P : ∀ n, ℝ → Measure (X n)}
    [∀ n θ, IsProbabilityMeasure (P n θ)] {θ_hat se se_hat : ∀ n, X n → ℝ} {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hse_pos : ∀ n x, 0 < se n x)
    (hmeas_hat : ∀ n, Measurable (θ_hat n)) (hmeas_se : ∀ n, Measurable (se n))
    (hmeas_se_hat : ∀ n, Measurable (se_hat n))
    (hnorm : ∀ θ : ℝ, IsAsymptoticallyNormalIndexed (fun n ↦ P n θ) θ_hat se θ)
    (hratio : ∀ θ : ℝ, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n θ).real {x | ε ≤ dist (se_hat n x / se n x) 1})
        Filter.atTop (𝓝 0)) :
    HasAsymptoticCoverage P (fun n x ↦ normalConfidenceInterval (θ_hat n x) (se_hat n x) α) α := by
  refine ⟨inferInstance, fun n θ ↦ ?_, fun θ ε hε ↦ ?_⟩
  · have hm_lo : Measurable fun x ↦ θ_hat n x - normalQuantile (1 - α / 2) * se_hat n x :=
      (hmeas_hat n).sub (measurable_const.mul (hmeas_se_hat n))
    have hm_hi : Measurable fun x ↦ θ_hat n x + normalQuantile (1 - α / 2) * se_hat n x :=
      (hmeas_hat n).add (measurable_const.mul (hmeas_se_hat n))
    change MeasurableSet {x | θ_hat n x - normalQuantile (1 - α / 2) * se_hat n x < θ ∧
      θ < θ_hat n x + normalQuantile (1 - α / 2) * se_hat n x}
    exact (measurableSet_lt hm_lo measurable_const).inter
      (measurableSet_lt measurable_const hm_hi)
  · have hcov := normalConfidenceInterval_asymptotic_coverage_of_slutsky_indexed hα hse_pos
      (fun n ↦ (hmeas_se n).aemeasurable) (fun n ↦ (hmeas_se_hat n).aemeasurable)
      (hnorm θ) (hratio θ)
    exact ((tendsto_order.1 hcov).1 (1 - α - ε) (by linarith)).mono fun _ h ↦ h.le

/-- **Slutsky Normal Confidence Interval Coverage with Parameter-Dependent `se`**
(Wasserman, Theorem 6.16): generalizes `hasAsymptoticCoverage_normalConfidenceInterval_of_slutsky`
to allow the true standard error `se θ n x` to depend on `θ : ℝ`. -/
theorem hasAsymptoticCoverage_normalConfidenceInterval_of_slutsky_param {X : ℕ → Type*}
    [∀ n, MeasurableSpace (X n)] {P : ∀ n, ℝ → Measure (X n)}
    [∀ n θ, IsProbabilityMeasure (P n θ)] {θ_hat : ∀ n, X n → ℝ}
    {se : ℝ → ∀ n, X n → ℝ} {se_hat : ∀ n, X n → ℝ} {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hse_pos : ∀ θ n x, 0 < se θ n x)
    (hmeas_hat : ∀ n, Measurable (θ_hat n)) (hmeas_se : ∀ θ n, Measurable (se θ n))
    (hmeas_se_hat : ∀ n, Measurable (se_hat n))
    (hnorm : ∀ θ : ℝ, IsAsymptoticallyNormalIndexed (fun n ↦ P n θ) θ_hat (se θ) θ)
    (hratio : ∀ θ : ℝ, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n θ).real {x | ε ≤ dist (se_hat n x / se θ n x) 1})
        Filter.atTop (𝓝 0)) :
    HasAsymptoticCoverage P (fun n x ↦ normalConfidenceInterval (θ_hat n x) (se_hat n x) α) α := by
  refine ⟨inferInstance, fun n θ ↦ ?_, fun θ ε hε ↦ ?_⟩
  · have hm_lo : Measurable fun x ↦ θ_hat n x - normalQuantile (1 - α / 2) * se_hat n x :=
      (hmeas_hat n).sub (measurable_const.mul (hmeas_se_hat n))
    have hm_hi : Measurable fun x ↦ θ_hat n x + normalQuantile (1 - α / 2) * se_hat n x :=
      (hmeas_hat n).add (measurable_const.mul (hmeas_se_hat n))
    change MeasurableSet {x | θ_hat n x - normalQuantile (1 - α / 2) * se_hat n x < θ ∧
      θ < θ_hat n x + normalQuantile (1 - α / 2) * se_hat n x}
    exact (measurableSet_lt hm_lo measurable_const).inter
      (measurableSet_lt measurable_const hm_hi)
  · have hcov := normalConfidenceInterval_asymptotic_coverage_of_slutsky_indexed hα (hse_pos θ)
      (fun n ↦ (hmeas_se θ n).aemeasurable) (fun n ↦ (hmeas_se_hat n).aemeasurable)
      (hnorm θ) (hratio θ)
    exact ((tendsto_order.1 hcov).1 (1 - α - ε) (by linarith)).mono fun _ h ↦ h.le

end Asymptotics

end AllOfStatistics.Ch06
