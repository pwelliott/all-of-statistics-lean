/-
Copyright (c) 2026 All of Statistics Formalization Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: All of Statistics Formalization Contributors
-/
module

public import Mathlib.Probability.Kernel.Defs
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Statistics.Experiments.Risk

/-!
# Chapter 6: Models, Statistical Inference and Learning

Core abstractions for statistical inference from Chapter 6 of Larry Wasserman's
*All of Statistics*.

## Design Notes

* **Parametric statistical models**: A family `{P_θ : θ ∈ Θ}` of probability
  distributions on a sample space `Ω` is modeled using Mathlib's Markov kernel
  (`ProbabilityTheory.Kernel Θ Ω` with `[ProbabilityTheory.IsMarkovKernel P]`).
  Using kernels ensures measurability in `θ`, which integrates cleanly with
  both Mathlib (`Mathlib.Probability.Kernel.Posterior`, `Mathlib.Probability.Decision`)
  and Tau Ceti (`TauCeti.Statistics.Experiments.*`).
* **Bias, Variance, and MSE**: Defined for real-valued estimators `θ_hat : Ω → ℝ`
  using Mathlib's Bochner integral `μ[θ_hat]` and variance `Var[θ_hat; μ]`, and
  linked directly to `TauCeti.risk` under squared-error loss.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped MeasureTheory ProbabilityTheory

namespace AllOfStatistics.Ch06

/-- A **parametric statistical model** indexed by a measurable parameter space `Θ`
on a sample space `Ω` is a Markov kernel assigning to each `θ : Θ` a probability
measure `P θ` on `Ω`. -/
structure ParametricModel (Θ Ω : Type*) [MeasurableSpace Θ] [MeasurableSpace Ω] where
  /-- The family of sampling distributions `θ ↦ P_θ`. -/
  kernel : Kernel Θ Ω
  /-- Each `P_θ` is a probability measure. -/
  isMarkov : IsMarkovKernel kernel := by infer_instance

attribute [instance] ParametricModel.isMarkov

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

/-- **Bias–Variance Decomposition** (Wasserman, Theorem 6.13):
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

end AllOfStatistics.Ch06
