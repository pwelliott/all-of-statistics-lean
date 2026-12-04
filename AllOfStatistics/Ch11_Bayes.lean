/-
Copyright (c) 2026 All of Statistics Formalization Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: All of Statistics Formalization Contributors
-/
module

public import AllOfStatistics.Ch05_Convergence
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Kernel.Posterior
public import TauCeti.Probability.Cdf.KolmogorovDist
public import TauCeti.Statistics.Bayes.NormalPosterior
public import TauCeti.Statistics.Decision.Criteria
public import TauCeti.Statistics.Estimation.Information
public import TauCeti.Statistics.Experiments.Risk
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.Probability.Distributions.Affine
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.MeanVariance
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PDF

/-!
# Chapter 11: Bayesian Inference

Formalization of foundational Bayesian inference from Chapter 11 (and Def. 12.6 / Thm. 12.8)
of Larry Wasserman's *All of Statistics*:
- Posterior mean `posteriorMean P π x = ∫ θ, θ ∂((P†π) x)` and its measurability
- Excess squared-error Bayes risk identity (Pythagorean decomposition under the posterior)
- Optimality of the posterior mean under squared-error loss (`integral_risk_posteriorMean_le` and
  `posteriorMean_isBayesRule`), plus `(P ∘ₘ π)`-a.e. uniqueness among squared-integrable rules
- Conjugate Normal–Normal posterior closed form, shrinkage weight convergence, and likelihood
  factorization (`normalPosterior_eq_gaussianReal`, `normalPosteriorWeight_tendsto_one`)
- **Bernstein–von Mises Theorem** (Wasserman, Theorem 11.5): almost-sure and in-probability
  posterior contraction (`posterior_contracts_to_truth_ae`, `posterior_contracts_to_truth_inProb`),
  rescaled Gaussian posterior convergence in KL, total variation, Kolmogorov distance, and weak
  distribution to `N(0, I(θ₀)⁻¹)`, plus Scheffé's theorem and a general Laplace bridge
  (`laplace_bernstein_von_mises_bridge`)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace AllOfStatistics.Ch11

section PosteriorMean

/-- The **posterior mean** of a real-valued parameter `θ` given observation `x` under a Markov
sampling kernel `P : Kernel ℝ X` and finite prior `π : Measure ℝ` (Wasserman, Chapter 11):
`δ*(x) = 𝔼[θ | X = x] = ∫ θ, θ ∂((P†π) x)`. -/
noncomputable def posteriorMean {X : Type*} [MeasurableSpace X]
    (P : Kernel ℝ X) (π : Measure ℝ) [IsFiniteMeasure π] [IsMarkovKernel P] (x : X) : ℝ :=
  ∫ θ, θ ∂((P†π) x)

/-- The posterior mean `x ↦ ∫ θ, θ ∂((P†π) x)` is measurable. -/
theorem measurable_posteriorMean {X : Type*} [MeasurableSpace X]
    (P : Kernel ℝ X) (π : Measure ℝ) [IsFiniteMeasure π] [IsMarkovKernel P] :
    Measurable (posteriorMean P π) :=
  (continuous_id.stronglyMeasurable.integral_kernel (κ := P†π)).measurable

/-- Under squared-error loss `L(θ, a) = (a - θ)²`, the risk of a deterministic measurable
estimator `f : X → ℝ` at parameter `θ` is `∫ x, (f x - θ)² ∂(P θ)`. -/
theorem risk_deterministic_sq {X : Type*} [MeasurableSpace X]
    (P : ℝ → Measure X) {f : X → ℝ} (hf : Measurable f) (θ : ℝ) :
    TauCeti.risk P (fun t a ↦ (a - t) ^ 2) (Kernel.deterministic f hf) θ =
      ∫ x, (f x - θ) ^ 2 ∂P θ := by
  rw [TauCeti.risk_def, Measure.deterministic_comp_eq_map]
  exact integral_map hf.aemeasurable (by fun_prop)

end PosteriorMean

section BayesOptimality

private lemma integral_sub_sq_eq_sq_add_integral_sub_mean_sq
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : Integrable (fun θ : ℝ ↦ θ ^ 2) ν) (a : ℝ) :
    ∫ θ, (a - θ) ^ 2 ∂ν =
      (a - ∫ θ, θ ∂ν) ^ 2 + ∫ θ, (∫ t, t ∂ν - θ) ^ 2 ∂ν := by
  set m : ℝ := ∫ θ, θ ∂ν
  have hLp : MemLp (fun θ : ℝ ↦ θ) 2 ν :=
    (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).2 hν
  have h1 : Integrable (fun θ : ℝ ↦ θ) ν := hLp.integrable one_le_two
  have hsub_sq (c : ℝ) : Integrable (fun θ : ℝ ↦ (c - θ) ^ 2) ν := by
    simpa only [Pi.sub_apply] using ((memLp_const c).sub hLp).integrable_sq
  have hcross : Integrable (fun θ : ℝ ↦ 2 * (a - m) * (m - θ)) ν :=
    ((integrable_const m).sub h1).const_mul (2 * (a - m))
  have h12 : Integrable (fun θ : ℝ ↦ (a - m) ^ 2 + 2 * (a - m) * (m - θ)) ν :=
    (integrable_const _).add hcross
  have h_decomp : (fun θ : ℝ ↦ (a - θ) ^ 2) =
      fun θ ↦ ((a - m) ^ 2 + 2 * (a - m) * (m - θ)) + (m - θ) ^ 2 := by
    ext θ
    ring
  rw [h_decomp, integral_add h12 (hsub_sq m), integral_add (integrable_const _) hcross,
    integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_sub (integrable_const m) h1, integral_const, probReal_univ, one_smul]
  change (a - m) ^ 2 + 2 * (a - m) * (m - m) + ∫ θ, (m - θ) ^ 2 ∂ν = _
  ring

private lemma integrable_swap_compProd_posterior_iff {X : Type*} [MeasurableSpace X]
    (P : Kernel ℝ X) (π : Measure ℝ) [IsFiniteMeasure π] [IsMarkovKernel P]
    {g : X × ℝ → ℝ} (hg : AEStronglyMeasurable g ((P ∘ₘ π) ⊗ₘ P†π)) :
    Integrable g ((P ∘ₘ π) ⊗ₘ P†π) ↔
      Integrable (fun z : ℝ × X ↦ g z.swap) (π ⊗ₘ P) := by
  rw [ProbabilityTheory.compProd_posterior_eq_map_swap] at hg ⊢
  exact integrable_map_measure hg measurable_swap.aemeasurable

/-- The parameter second moment `θ ↦ θ²` is integrable under the joint law `π ⊗ₘ P` if and
only if it is integrable under the prior `π`. -/
theorem integrable_fst_sq_compProd_iff {X : Type*} [MeasurableSpace X]
    (P : Kernel ℝ X) (π : Measure ℝ) [IsFiniteMeasure π] [IsMarkovKernel P] :
    Integrable (fun z : ℝ × X ↦ z.1 ^ 2) (π ⊗ₘ P) ↔
      Integrable (fun θ : ℝ ↦ θ ^ 2) π := by
  have hfst : (π ⊗ₘ P).map Prod.fst = π := by
    rw [← Measure.fst, Measure.fst_compProd]
  have h : Integrable (fun θ : ℝ ↦ θ ^ 2) ((π ⊗ₘ P).map Prod.fst) ↔
      Integrable (fun z : ℝ × X ↦ z.1 ^ 2) (π ⊗ₘ P) :=
    integrable_map_measure (by fun_prop) measurable_fst.aemeasurable
  rw [hfst] at h
  exact h.symm

/-- If the prior has finite second moment (`∫ z, z.1² ∂(π ⊗ₘ P) < ∞`), then for
`(P ∘ₘ π)`-a.e. observation `x`, the posterior `(P†π) x` has finite second moment. -/
theorem ae_integrable_sq_posterior {X : Type*} [MeasurableSpace X]
    (P : Kernel ℝ X) (π : Measure ℝ) [IsFiniteMeasure π] [IsMarkovKernel P]
    (hπ : Integrable (fun z : ℝ × X ↦ z.1 ^ 2) (π ⊗ₘ P)) :
    ∀ᵐ x ∂(P ∘ₘ π), Integrable (fun θ : ℝ ↦ θ ^ 2) ((P†π) x) := by
  have hswap : Integrable (fun p : X × ℝ ↦ p.2 ^ 2) ((P ∘ₘ π) ⊗ₘ P†π) :=
    (integrable_swap_compProd_posterior_iff P π (by fun_prop)).2 hπ
  exact ((Measure.integrable_compProd_iff hswap.1).1 hswap).1

/-- If the prior has finite second moment under `π ⊗ₘ P`, then the posterior mean is square
integrable under the marginal data distribution `P ∘ₘ π`. -/
theorem integrable_posteriorMean_sq {X : Type*} [MeasurableSpace X]
    (P : Kernel ℝ X) (π : Measure ℝ) [IsFiniteMeasure π] [IsMarkovKernel P]
    (hπ : Integrable (fun z : ℝ × X ↦ z.1 ^ 2) (π ⊗ₘ P)) :
    Integrable (fun x : X ↦ posteriorMean P π x ^ 2) (P ∘ₘ π) := by
  have hswap : Integrable (fun p : X × ℝ ↦ p.2 ^ 2) ((P ∘ₘ π) ⊗ₘ P†π) :=
    (integrable_swap_compProd_posterior_iff P π (by fun_prop)).2 hπ
  have hcomp := (Measure.integrable_compProd_iff hswap.1).1 hswap
  have hmeas : AEStronglyMeasurable (fun x : X ↦ posteriorMean P π x ^ 2) (P ∘ₘ π) :=
    ((measurable_posteriorMean P π).pow_const 2).aestronglyMeasurable
  refine hcomp.2.mono' hmeas ?_
  filter_upwards [hcomp.1] with x hx
  have h0 := integral_sub_sq_eq_sq_add_integral_sub_mean_sq hx 0
  have hnonneg : 0 ≤ ∫ θ, (∫ t, t ∂((P†π) x) - θ) ^ 2 ∂((P†π) x) :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hle : posteriorMean P π x ^ 2 ≤ ∫ θ, θ ^ 2 ∂((P†π) x) := by
    rw [posteriorMean]
    linarith [show (0 - ∫ θ, θ ∂((P†π) x)) ^ 2 = (∫ θ, θ ∂((P†π) x)) ^ 2 by ring,
      show ∫ θ, (0 - θ) ^ 2 ∂((P†π) x) = ∫ θ, θ ^ 2 ∂((P†π) x) by
        simp only [zero_sub, neg_sq]]
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  refine hle.trans (integral_mono hx (hx.mono (by fun_prop) (ae_of_all _ fun θ ↦ ?_))
    (fun θ ↦ le_abs_self _))
  simp [Real.norm_of_nonneg (sq_nonneg _)]

/-- If the prior has finite second moment under `π ⊗ₘ P`, then the posterior mean has finite
joint squared error `(posteriorMean P π x - θ)²` under `π ⊗ₘ P`. -/
theorem integrable_posteriorMean_sub_sq_compProd {X : Type*} [MeasurableSpace X]
    (P : Kernel ℝ X) (π : Measure ℝ) [IsFiniteMeasure π] [IsMarkovKernel P]
    (hπ : Integrable (fun z : ℝ × X ↦ z.1 ^ 2) (π ⊗ₘ P)) :
    Integrable (fun z : ℝ × X ↦ (posteriorMean P π z.2 - z.1) ^ 2) (π ⊗ₘ P) := by
  have hpm := measurable_posteriorMean P π
  have hfst : ((P ∘ₘ π) ⊗ₘ P†π).map Prod.fst = P ∘ₘ π := by
    rw [← Measure.fst, Measure.fst_compProd]
  have h1 : Integrable (fun p : X × ℝ ↦ posteriorMean P π p.1 ^ 2)
      ((P ∘ₘ π) ⊗ₘ P†π) := by
    have hpm_sq := integrable_posteriorMean_sq P π hπ
    rw [← hfst] at hpm_sq
    exact (integrable_map_measure hpm_sq.1 measurable_fst.aemeasurable).1 hpm_sq
  have h2 : Integrable (fun p : X × ℝ ↦ p.2 ^ 2) ((P ∘ₘ π) ⊗ₘ P†π) :=
    (integrable_swap_compProd_posterior_iff P π (by fun_prop)).2 hπ
  have hdom : Integrable (fun p : X × ℝ ↦ (posteriorMean P π p.1 - p.2) ^ 2)
      ((P ∘ₘ π) ⊗ₘ P†π) := by
    refine ((h1.const_mul 2).add (h2.const_mul 2)).mono'
      (((hpm.comp measurable_fst).sub measurable_snd).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (posteriorMean P π p.1 + p.2)]
  exact (integrable_swap_compProd_posterior_iff P π
    (((hpm.comp measurable_fst).sub measurable_snd).pow_const 2).aestronglyMeasurable).1 hdom

private lemma integrable_and_integral_risk_deterministic_sq {X : Type*} [MeasurableSpace X]
    (P : Kernel ℝ X) (π : Measure ℝ) [IsFiniteMeasure π] [IsMarkovKernel P]
    {f : X → ℝ} (hf : Measurable f)
    (hf_int : Integrable (fun z : ℝ × X ↦ (f z.2 - z.1) ^ 2) (π ⊗ₘ P)) :
    Integrable (fun θ ↦ TauCeti.risk P (fun t a ↦ (a - t) ^ 2)
        (Kernel.deterministic f hf) θ) π ∧
      ∫ θ, TauCeti.risk P (fun t a ↦ (a - t) ^ 2) (Kernel.deterministic f hf) θ ∂π =
        ∫ x, ∫ θ, (f x - θ) ^ 2 ∂((P†π) x) ∂(P ∘ₘ π) := by
  have hswap : Integrable (fun p : X × ℝ ↦ (f p.1 - p.2) ^ 2) ((P ∘ₘ π) ⊗ₘ P†π) :=
    (integrable_swap_compProd_posterior_iff P π
      (((hf.comp measurable_fst).sub measurable_snd).pow_const 2).aestronglyMeasurable).2 hf_int
  have hcomp := (Measure.integrable_compProd_iff hf_int.1).1 hf_int
  refine ⟨?_, ?_⟩
  · simpa only [risk_deterministic_sq P hf, Real.norm_of_nonneg (sq_nonneg _)] using hcomp.2
  · calc ∫ θ, TauCeti.risk P (fun t a ↦ (a - t) ^ 2) (Kernel.deterministic f hf) θ ∂π
      _ = ∫ θ, ∫ x, (f x - θ) ^ 2 ∂P θ ∂π := by
            simp_rw [risk_deterministic_sq P hf]
      _ = ∫ z, (f z.2 - z.1) ^ 2 ∂(π ⊗ₘ P) :=
            (Measure.integral_compProd hf_int).symm
      _ = ∫ p, (f p.1 - p.2) ^ 2 ∂((P ∘ₘ π) ⊗ₘ P†π) := by
            rw [ProbabilityTheory.compProd_posterior_eq_map_swap]
            symm
            exact integral_map measurable_swap.aemeasurable
              (((hf.comp measurable_fst).sub measurable_snd).pow_const 2).aestronglyMeasurable
      _ = ∫ x, ∫ θ, (f x - θ) ^ 2 ∂((P†π) x) ∂(P ∘ₘ π) :=
            Measure.integral_compProd hswap

private lemma integrable_posterior_sub_sq {X : Type*} [MeasurableSpace X]
    (P : Kernel ℝ X) (π : Measure ℝ) [IsFiniteMeasure π] [IsMarkovKernel P]
    {f : X → ℝ} (hf : Measurable f)
    (hf_int : Integrable (fun z : ℝ × X ↦ (f z.2 - z.1) ^ 2) (π ⊗ₘ P)) :
    Integrable (fun x ↦ ∫ θ, (f x - θ) ^ 2 ∂((P†π) x)) (P ∘ₘ π) := by
  have hswap : Integrable (fun p : X × ℝ ↦ (f p.1 - p.2) ^ 2) ((P ∘ₘ π) ⊗ₘ P†π) :=
    (integrable_swap_compProd_posterior_iff P π
      (((hf.comp measurable_fst).sub measurable_snd).pow_const 2).aestronglyMeasurable).2 hf_int
  simpa only [Measure.compProd, Kernel.prodMkLeft_apply, Kernel.const_apply] using
    hswap.integral_compProd

private lemma integrable_sub_posteriorMean_sq {X : Type*} [MeasurableSpace X]
    (P : Kernel ℝ X) (π : Measure ℝ) [IsFiniteMeasure π] [IsMarkovKernel P]
    (hπ : Integrable (fun z : ℝ × X ↦ z.1 ^ 2) (π ⊗ₘ P))
    {δ : X → ℝ} (hδ : Measurable δ)
    (hδ_int : Integrable (fun z : ℝ × X ↦ (δ z.2 - z.1) ^ 2) (π ⊗ₘ P)) :
    Integrable (fun x ↦ (δ x - posteriorMean P π x) ^ 2) (P ∘ₘ π) := by
  have hint_δ := integrable_posterior_sub_sq P π hδ hδ_int
  have hint_pm := integrable_posterior_sub_sq P π (measurable_posteriorMean P π)
    (integrable_posteriorMean_sub_sq_compProd P π hπ)
  refine (hint_δ.sub hint_pm).congr ?_
  filter_upwards [ae_integrable_sq_posterior P π hπ] with x hx
  have hpt := integral_sub_sq_eq_sq_add_integral_sub_mean_sq hx (δ x)
  rw [← posteriorMean] at hpt
  simp only [Pi.sub_apply]
  linarith

/-- **Pythagorean Excess Squared-Error Bayes Risk Identity** (Wasserman, Chapter 11):
For any measurable estimator `δ : X → ℝ` with finite joint squared-error risk under
`π ⊗ₘ P`, `∫ R(δ, θ) dπ = ∫ (δ(x) - δ*(x))² d(P ∘ₘ π) + ∫ R(δ*, θ) dπ`,
where `δ* = posteriorMean P π`. -/
theorem integral_risk_posteriorMean_eq_add {X : Type*} [MeasurableSpace X]
    (P : Kernel ℝ X) (π : Measure ℝ) [IsFiniteMeasure π] [IsMarkovKernel P]
    (hπ : Integrable (fun z : ℝ × X ↦ z.1 ^ 2) (π ⊗ₘ P))
    {δ : X → ℝ} (hδ : Measurable δ)
    (hδ_int : Integrable (fun z : ℝ × X ↦ (δ z.2 - z.1) ^ 2) (π ⊗ₘ P)) :
    ∫ θ, TauCeti.risk P (fun t a ↦ (a - t) ^ 2) (Kernel.deterministic δ hδ) θ ∂π =
      ∫ x, (δ x - posteriorMean P π x) ^ 2 ∂(P ∘ₘ π) +
        ∫ θ, TauCeti.risk P (fun t a ↦ (a - t) ^ 2)
          (Kernel.deterministic (posteriorMean P π) (measurable_posteriorMean P π)) θ ∂π := by
  have hpm := measurable_posteriorMean P π
  have hpm_int := integrable_posteriorMean_sub_sq_compProd P π hπ
  have hδ_eq := (integrable_and_integral_risk_deterministic_sq P π hδ hδ_int).2
  have hpm_eq := (integrable_and_integral_risk_deterministic_sq P π hpm hpm_int).2
  have hint_pm := integrable_posterior_sub_sq P π hpm hpm_int
  have hint_diff := integrable_sub_posteriorMean_sq P π hπ hδ hδ_int
  rw [hδ_eq, hpm_eq, ← integral_add hint_diff hint_pm]
  refine integral_congr_ae ?_
  filter_upwards [ae_integrable_sq_posterior P π hπ] with x hx
  have hpt := integral_sub_sq_eq_sq_add_integral_sub_mean_sq hx (δ x)
  rw [← posteriorMean] at hpt
  exact hpt

/-- **Posterior Mean Minimizes Squared-Error Bayes Risk** (Wasserman, Chapter 11 /
Def. 12.6 & Theorem 12.8): for any measurable estimator `δ : X → ℝ` with finite joint
squared-error risk under `π ⊗ₘ P`, the posterior mean has no greater Bayes risk than `δ`. -/
theorem integral_risk_posteriorMean_le {X : Type*} [MeasurableSpace X]
    (P : Kernel ℝ X) (π : Measure ℝ) [IsFiniteMeasure π] [IsMarkovKernel P]
    (hπ : Integrable (fun z : ℝ × X ↦ z.1 ^ 2) (π ⊗ₘ P))
    {δ : X → ℝ} (hδ : Measurable δ)
    (hδ_int : Integrable (fun z : ℝ × X ↦ (δ z.2 - z.1) ^ 2) (π ⊗ₘ P)) :
    ∫ θ, TauCeti.risk P (fun t a ↦ (a - t) ^ 2)
        (Kernel.deterministic (posteriorMean P π) (measurable_posteriorMean P π)) θ ∂π ≤
      ∫ θ, TauCeti.risk P (fun t a ↦ (a - t) ^ 2)
        (Kernel.deterministic δ hδ) θ ∂π := by
  rw [integral_risk_posteriorMean_eq_add P π hπ hδ hδ_int]
  have hnonneg : 0 ≤ ∫ x, (δ x - posteriorMean P π x) ^ 2 ∂(P ∘ₘ π) :=
    integral_nonneg fun _ ↦ sq_nonneg _
  linarith

/-- **Posterior Mean is a Bayes Rule** (Wasserman, Ch. 11 / Def. 12.6 & Theorem 12.8):
packaged as `TauCeti.IsBayesRule` over the class of measurable estimators with finite joint
squared-error risk under `π ⊗ₘ P`. -/
theorem posteriorMean_isBayesRule {X : Type*} [MeasurableSpace X]
    (P : Kernel ℝ X) (π : Measure ℝ) [IsFiniteMeasure π] [IsMarkovKernel P]
    (hπ : Integrable (fun z : ℝ × X ↦ z.1 ^ 2) (π ⊗ₘ P)) :
    TauCeti.IsBayesRule
      (fun (δ : { f : X → ℝ //
          Measurable f ∧
            Integrable (fun z : ℝ × X ↦ (f z.2 - z.1) ^ 2) (π ⊗ₘ P) }) θ ↦
        TauCeti.risk P (fun t a ↦ (a - t) ^ 2) (Kernel.deterministic δ.val δ.property.1) θ)
      π
      ⟨posteriorMean P π, measurable_posteriorMean P π,
        integrable_posteriorMean_sub_sq_compProd P π hπ⟩ := by
  refine ⟨?_, fun δ' _ ↦ ?_⟩
  · exact (integrable_and_integral_risk_deterministic_sq P π
      (measurable_posteriorMean P π)
      (integrable_posteriorMean_sub_sq_compProd P π hπ)).1
  · exact integral_risk_posteriorMean_le P π hπ δ'.property.1 δ'.property.2

/-- **Uniqueness of the Posterior Mean as Bayes Estimator**: any measurable estimator with
finite joint squared-error risk whose Bayes risk is at most that of the posterior mean agrees
with the posterior mean `(P ∘ₘ π)`-almost everywhere. -/
theorem ae_eq_posteriorMean_of_integral_risk_le {X : Type*} [MeasurableSpace X]
    (P : Kernel ℝ X) (π : Measure ℝ) [IsFiniteMeasure π] [IsMarkovKernel P]
    (hπ : Integrable (fun z : ℝ × X ↦ z.1 ^ 2) (π ⊗ₘ P))
    {δ : X → ℝ} (hδ : Measurable δ)
    (hδ_int : Integrable (fun z : ℝ × X ↦ (δ z.2 - z.1) ^ 2) (π ⊗ₘ P))
    (hle : ∫ θ, TauCeti.risk P (fun t a ↦ (a - t) ^ 2)
        (Kernel.deterministic δ hδ) θ ∂π ≤
      ∫ θ, TauCeti.risk P (fun t a ↦ (a - t) ^ 2)
        (Kernel.deterministic (posteriorMean P π) (measurable_posteriorMean P π)) θ ∂π) :
    δ =ᵐ[P ∘ₘ π] posteriorMean P π := by
  have hpyth := integral_risk_posteriorMean_eq_add P π hπ hδ hδ_int
  have hnonneg : 0 ≤ ∫ x, (δ x - posteriorMean P π x) ^ 2 ∂(P ∘ₘ π) :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hzero : ∫ x, (δ x - posteriorMean P π x) ^ 2 ∂(P ∘ₘ π) = 0 := by linarith
  have hint_diff := integrable_sub_posteriorMean_sq P π hπ hδ hδ_int
  have hae_sq_zero : (fun x ↦ (δ x - posteriorMean P π x) ^ 2) =ᵐ[P ∘ₘ π] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint_diff).1 hzero
  filter_upwards [hae_sq_zero] with x hx
  exact sub_eq_zero.1 (sq_eq_zero_iff.1 hx)

end BayesOptimality

section ConjugateNormalPosterior

open Filter Real Set
open scoped ENNReal NNReal Topology

/-- The conjugate Gaussian posterior variance `τₙ² = (v₀⁻¹ + n v⁻¹)⁻¹` under prior
variance `v₀` and `n` i.i.d. observations with known variance `v` (Wasserman, Section 11.2). -/
noncomputable def normalPosteriorVar (v₀ v : ℝ≥0) (n : ℕ) : ℝ≥0 :=
  ((n : ℝ≥0) / v + v₀⁻¹)⁻¹

/-- The conjugate Gaussian posterior mean
`μₙ = (v₀⁻¹ μ₀ + n v⁻¹ m) / (v₀⁻¹ + n v⁻¹)` given prior `N(μ₀, v₀)` and
`n` observations of variance `v` with sample mean `m` (Wasserman, Section 11.2). -/
noncomputable def normalPosteriorMean (μ₀ : ℝ) (v₀ v : ℝ≥0) (n : ℕ) (m : ℝ) : ℝ :=
  ((n : ℝ) / v * m + μ₀ / v₀) / ((n : ℝ) / v + (v₀ : ℝ)⁻¹)

/-- The **posterior shrinkage weight** `wₙ = (n v⁻¹) / (v₀⁻¹ + n v⁻¹)` placed on the
sample mean `m` in the Normal–Normal conjugate posterior (Wasserman, Section 11.2). -/
noncomputable def normalPosteriorWeight (v₀ v : ℝ≥0) (n : ℕ) : ℝ :=
  ((n : ℝ) / v) / ((n : ℝ) / v + (v₀ : ℝ)⁻¹)

lemma normalPosteriorVar_ne_zero {v₀ : ℝ≥0} (hv₀ : v₀ ≠ 0) (v : ℝ≥0) (n : ℕ) :
    normalPosteriorVar v₀ v n ≠ 0 := by
  have hv₀_pos : (0 : ℝ≥0) < v₀⁻¹ := inv_pos.mpr (pos_iff_ne_zero.mpr hv₀)
  exact inv_ne_zero (add_pos_of_nonneg_of_pos bot_le hv₀_pos).ne'

lemma normalPosteriorVar_pos {v₀ : ℝ≥0} (hv₀ : v₀ ≠ 0) (v : ℝ≥0) (n : ℕ) :
    0 < (normalPosteriorVar v₀ v n : ℝ) :=
  NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (normalPosteriorVar_ne_zero hv₀ v n))

/-- **Exact Conjugate Normal–Normal Posterior** (Wasserman, Section 11.2):
Under prior `N(μ₀, v₀)` (`v₀ ≠ 0`) and `n` observations `N(θ, v)` with sample mean `m`,
the normal location posterior equals
`N(normalPosteriorMean μ₀ v₀ v n m, normalPosteriorVar v₀ v n)`. -/
theorem normalPosterior_eq_gaussianReal (μ₀ m : ℝ) {v₀ : ℝ≥0} (hv₀ : v₀ ≠ 0)
    (v : ℝ≥0) (n : ℕ) :
    TauCeti.normalPosterior (gaussianPDFReal μ₀ v₀) v n m =
      gaussianReal (normalPosteriorMean μ₀ v₀ v n m) (normalPosteriorVar v₀ v n) :=
  TauCeti.normalPosterior_gaussianPDFReal μ₀ m hv₀ v n

/-- Under a nondegenerate Gaussian prior `N(μ₀, v₀)` (`v₀ ≠ 0`), the normal location
posterior is always a probability measure. -/
theorem isProbabilityMeasure_normalPosterior_gaussianPDFReal (μ₀ m : ℝ) {v₀ : ℝ≥0}
    (hv₀ : v₀ ≠ 0) (v : ℝ≥0) (n : ℕ) :
    IsProbabilityMeasure (TauCeti.normalPosterior (gaussianPDFReal μ₀ v₀) v n m) := by
  rw [normalPosterior_eq_gaussianReal μ₀ m hv₀ v n]
  infer_instance

/-- The Normal–Normal conjugate posterior is Lebesgue measure weighted by the exact
Gaussian posterior density `gaussianPDF μₙ τₙ²`. -/
theorem normalPosterior_eq_withDensity_gaussianPDF (μ₀ m : ℝ) {v₀ : ℝ≥0}
    (hv₀ : v₀ ≠ 0) (v : ℝ≥0) (n : ℕ) :
    TauCeti.normalPosterior (gaussianPDFReal μ₀ v₀) v n m =
      volume.withDensity
        (gaussianPDF (normalPosteriorMean μ₀ v₀ v n m) (normalPosteriorVar v₀ v n)) := by
  rw [normalPosterior_eq_gaussianReal μ₀ m hv₀ v n,
    gaussianReal_of_var_ne_zero _ (normalPosteriorVar_ne_zero hv₀ v n)]

/-- The Radon–Nikodym derivative of the Normal–Normal conjugate posterior with respect to
Lebesgue measure is almost everywhere the Gaussian posterior density `gaussianPDF μₙ τₙ²`.
-/
theorem rnDeriv_normalPosterior_gaussianPDFReal (μ₀ m : ℝ) {v₀ : ℝ≥0}
    (hv₀ : v₀ ≠ 0) (v : ℝ≥0) (n : ℕ) :
    ∂(TauCeti.normalPosterior (gaussianPDFReal μ₀ v₀) v n m)/∂volume =ₐₛ
      gaussianPDF (normalPosteriorMean μ₀ v₀ v n m) (normalPosteriorVar v₀ v n) := by
  rw [normalPosterior_eq_gaussianReal μ₀ m hv₀ v n]
  exact rnDeriv_gaussianReal _ _

/-- **Convex-Combination Shrinkage Form of the Posterior Mean** (Wasserman, Section 11.2):
`μₙ = wₙ m + (1 - wₙ) μ₀`. -/
theorem normalPosteriorMean_eq_convexCombo (μ₀ m : ℝ) {v₀ : ℝ≥0} (hv₀ : v₀ ≠ 0)
    (v : ℝ≥0) (n : ℕ) :
    normalPosteriorMean μ₀ v₀ v n m =
      normalPosteriorWeight v₀ v n * m + (1 - normalPosteriorWeight v₀ v n) * μ₀ := by
  have hv₀' : (v₀ : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv₀
  have hden : (n : ℝ) / v + (v₀ : ℝ)⁻¹ ≠ 0 := by positivity
  simp only [normalPosteriorMean, normalPosteriorWeight]
  field_simp [hv₀', hden]
  ring

/-- The posterior shrinkage weight lies in `[0, 1)`. -/
theorem normalPosteriorWeight_mem_Ico {v₀ : ℝ≥0} (hv₀ : v₀ ≠ 0) (v : ℝ≥0)
    (n : ℕ) :
    normalPosteriorWeight v₀ v n ∈ Set.Ico (0 : ℝ) 1 := by
  have hv₀_pos : (0 : ℝ) < (v₀ : ℝ)⁻¹ :=
    inv_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₀))
  have ha_nonneg : (0 : ℝ) ≤ (n : ℝ) / v := by positivity
  have hden_pos : (0 : ℝ) < (n : ℝ) / v + (v₀ : ℝ)⁻¹ :=
    add_pos_of_nonneg_of_pos ha_nonneg hv₀_pos
  refine ⟨div_nonneg ha_nonneg hden_pos.le, ?_⟩
  rw [normalPosteriorWeight, div_lt_one hden_pos]
  linarith

/-- **Asymptotic Weight Convergence**: for `v₀ ≠ 0` and `v ≠ 0`, `wₙ → 1` as
`n → ∞`. -/
theorem normalPosteriorWeight_tendsto_one {v₀ v : ℝ≥0} (hv₀ : v₀ ≠ 0) (hv : v ≠ 0) :
    Tendsto (fun n : ℕ ↦ normalPosteriorWeight v₀ v n) atTop (𝓝 1) := by
  have hv' : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have h_eq : (fun n : ℕ ↦ normalPosteriorWeight v₀ v n) =ᶠ[atTop]
      fun n : ℕ ↦ (v : ℝ)⁻¹ / ((v : ℝ)⁻¹ + (v₀ : ℝ)⁻¹ / (n : ℝ)) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    simp only [normalPosteriorWeight]
    field_simp [hn', hv'.ne']
  refine Tendsto.congr' h_eq.symm ?_
  have hden : Tendsto (fun n : ℕ ↦ (v : ℝ)⁻¹ + (v₀ : ℝ)⁻¹ / (n : ℝ))
      atTop (𝓝 ((v : ℝ)⁻¹ + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  have hdiv := (tendsto_const_nhds (x := (v : ℝ)⁻¹)).div hden (by simp [hv'.ne'])
  simpa [Pi.div_def, div_self (inv_ne_zero hv'.ne')] using hdiv

/-- **Posterior Variance Contraction**: for `v ≠ 0`, `τₙ² → 0` as `n → ∞`. -/
theorem normalPosteriorVar_tendsto_zero (v₀ : ℝ≥0) {v : ℝ≥0} (hv : v ≠ 0) :
    Tendsto (fun n : ℕ ↦ (normalPosteriorVar v₀ v n : ℝ)) atTop (𝓝 0) := by
  have hv' : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hcoe : (fun n : ℕ ↦ (normalPosteriorVar v₀ v n : ℝ)) =
      fun n : ℕ ↦ ((n : ℝ) / (v : ℝ) + (v₀ : ℝ)⁻¹)⁻¹ := by
    ext n
    simp [normalPosteriorVar]
  rw [hcoe]
  have htop : Tendsto (fun n : ℕ ↦ (n : ℝ) / (v : ℝ) + (v₀ : ℝ)⁻¹) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_div_const hv').atTop_add tendsto_const_nhds
  exact tendsto_inv_atTop_zero.comp htop

/-- **Rescaled Posterior Variance Convergence**: for `v ≠ 0`, `n * τₙ² → v` as
`n → ∞`. -/
theorem mul_normalPosteriorVar_tendsto (v₀ : ℝ≥0) {v : ℝ≥0} (hv : v ≠ 0) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (normalPosteriorVar v₀ v n : ℝ))
      atTop (𝓝 (v : ℝ)) := by
  have hv' : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have h_eq : (fun n : ℕ ↦ (n : ℝ) * (normalPosteriorVar v₀ v n : ℝ)) =ᶠ[atTop]
      fun n : ℕ ↦ ((v : ℝ)⁻¹ + (v₀ : ℝ)⁻¹ / (n : ℝ))⁻¹ := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    simp only [normalPosteriorVar, NNReal.coe_inv, NNReal.coe_add, NNReal.coe_div,
      NNReal.coe_natCast]
    field_simp [hn', hv'.ne']
  refine Tendsto.congr' h_eq.symm ?_
  have hden : Tendsto (fun n : ℕ ↦ (v : ℝ)⁻¹ + (v₀ : ℝ)⁻¹ / (n : ℝ))
      atTop (𝓝 ((v : ℝ)⁻¹ + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  have hinv := hden.inv₀ (by simp [hv'.ne'])
  simpa [inv_inv] using hinv

/-- **Fisher Information of the Normal Location Model**: for `N(θ, v)` with `v ≠ 0`,
`I(θ₀) = v⁻¹`. -/
theorem gaussian_fisherInformation (θ₀ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    TauCeti.fisherInformation (fun θ ↦ gaussianReal θ v)
      (fun θ x ↦ gaussianPDFReal θ v x) θ₀ = (v : ℝ)⁻¹ := by
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hscore (x : ℝ) :
      TauCeti.likelihoodScore (fun θ y ↦ gaussianPDFReal θ v y) θ₀ x =
        (x - θ₀) / (v : ℝ) := by
    rw [TauCeti.likelihoodScore_def]
    have hlog_eq : (fun t ↦ Real.log (gaussianPDFReal t v x)) =
        fun t ↦ -Real.log (2 * π * v) / 2 - (x - t) ^ 2 / (2 * v) := by
      ext t
      exact TauCeti.Probability.log_gaussianPDFReal t v x
    rw [hlog_eq]
    have hd1 : HasDerivAt (fun t : ℝ ↦ x - t) (-1) θ₀ := (hasDerivAt_id' θ₀).const_sub x
    have hd2 : HasDerivAt (fun t : ℝ ↦ (x - t) ^ 2) (2 * (x - θ₀) * (-1)) θ₀ := by
      simpa using hd1.fun_pow 2
    have hd3 : HasDerivAt (fun t : ℝ ↦ -Real.log (2 * π * v) / 2 - (x - t) ^ 2 / (2 * v))
        (-(2 * (x - θ₀) * (-1) / (2 * v))) θ₀ := by
      simpa using (hasDerivAt_const θ₀ (-Real.log (2 * π * v) / 2)).fun_sub
        (hd2.div_const (2 * (v : ℝ)))
    rw [hd3.deriv]
    field_simp [hv_pos.ne']
  rw [TauCeti.fisherInformation_def]
  simp_rw [hscore]
  have hsq : (fun x : ℝ ↦ ((x - θ₀) / (v : ℝ)) ^ 2) =
      fun x ↦ (v : ℝ)⁻¹ ^ 2 * (x - θ₀) ^ 2 := by
    ext x
    ring
  rw [hsq, integral_const_mul]
  have hm2 : ∫ x : ℝ, (x - θ₀) ^ 2 ∂gaussianReal θ₀ v = (v : ℝ) := by
    simpa using TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal θ₀ v 1
  rw [hm2]
  field_simp [hv_pos.ne']

/-- The inverse Fisher information `(I(θ₀))⁻¹` of the normal location model `N(θ, v)` equals
the observation variance `v`. -/
theorem gaussian_fisherInformation_inv (θ₀ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    (TauCeti.fisherInformation (fun θ ↦ gaussianReal θ v)
      (fun θ x ↦ gaussianPDFReal θ v x) θ₀)⁻¹ = (v : ℝ) := by
  rw [gaussian_fisherInformation θ₀ hv, inv_inv]

/-- **I.I.D. Gaussian Likelihood Factorization**:
For `n > 0` observations `x : Fin n → ℝ` from `N(θ, v)` (`v ≠ 0`) under prior
`N(μ₀, v₀)` (`v₀ ≠ 0`), normalizing the unnormalized posterior density
`θ ↦ gaussianPDFReal μ₀ v₀ θ * ∏ i, gaussianPDFReal θ v (x i)` yields
`TauCeti.normalPosterior (gaussianPDFReal μ₀ v₀) v n (n⁻¹ ∑ i, x i)`. -/
theorem normalLikelihood_prod_posterior_eq {n : ℕ} (hn : 0 < n) (μ₀ : ℝ) {v₀ v : ℝ≥0}
    (hv₀ : v₀ ≠ 0) (hv : v ≠ 0) (x : Fin n → ℝ) :
    let m : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, x i
    let ν := volume.withDensity fun θ ↦
      ENNReal.ofReal (gaussianPDFReal μ₀ v₀ θ * ∏ i : Fin n, gaussianPDFReal θ v (x i))
    (ν Set.univ)⁻¹ • ν = TauCeti.normalPosterior (gaussianPDFReal μ₀ v₀) v n m := by
  intro m ν
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let s : ℝ := ∑ i : Fin n, (x i - m) ^ 2
  let K : ℝ := (√(2 * π * v))⁻¹ ^ n * exp (-s / (2 * v))
  have hK_pos : 0 < K := by positivity
  have hsum_zero : ∑ i : Fin n, (x i - m) = 0 := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, m]
    rw [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul, sub_self]
  have hquad (θ : ℝ) : ∑ i : Fin n, (x i - θ) ^ 2 = s + (n : ℝ) * (θ - m) ^ 2 := by
    have hpt (i : Fin n) : (x i - θ) ^ 2 =
        (x i - m) ^ 2 - 2 * (θ - m) * (x i - m) + (θ - m) ^ 2 := by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hsum_zero, mul_zero, sub_zero, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, s]
  have hprod (θ : ℝ) :
      ∏ i : Fin n, gaussianPDFReal θ v (x i) =
        K * exp (-(n : ℝ) * (θ - m) ^ 2 / (2 * v)) := by
    simp only [gaussianPDFReal_def, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin,
      ← exp_sum, K]
    rw [← Finset.sum_div]
    have hneg : (∑ i : Fin n, -(x i - θ) ^ 2) / (2 * v) =
        (-s / (2 * v)) + (-(n : ℝ) * (θ - m) ^ 2 / (2 * v)) := by
      rw [Finset.sum_neg_distrib, hquad θ]
      ring
    rw [hneg, exp_add]
    ring
  let ν₀ := volume.withDensity fun θ ↦
    ENNReal.ofReal (gaussianPDFReal μ₀ v₀ θ * exp (-(n : ℝ) * (θ - m) ^ 2 / (2 * v)))
  have hν_eq : ν = ENNReal.ofReal K • ν₀ := by
    have hpt (θ : ℝ) :
        ENNReal.ofReal (gaussianPDFReal μ₀ v₀ θ * ∏ i : Fin n, gaussianPDFReal θ v (x i)) =
          ENNReal.ofReal K *
            ENNReal.ofReal
              (gaussianPDFReal μ₀ v₀ θ * exp (-(n : ℝ) * (θ - m) ^ 2 / (2 * v))) := by
      rw [hprod θ, ← ENNReal.ofReal_mul hK_pos.le]
      congr 1
      ring
    have hmeas₀ : Measurable fun θ ↦
        ENNReal.ofReal
          (gaussianPDFReal μ₀ v₀ θ * exp (-(n : ℝ) * (θ - m) ^ 2 / (2 * v))) := by
      fun_prop
    simp only [ν, ν₀]
    rw [withDensity_congr_ae (ae_of_all _ hpt)]
    exact withDensity_smul _ hmeas₀
  have hν₀_ne_zero : ν₀ Set.univ ≠ 0 := by
    have hmeas_g : Measurable fun θ ↦ ENNReal.ofReal
        (gaussianPDFReal μ₀ v₀ θ * exp (-(n : ℝ) * (θ - m) ^ 2 / (2 * v))) := by
      fun_prop
    have hpt : 0 < ∫⁻ θ, ENNReal.ofReal
        (gaussianPDFReal μ₀ v₀ θ * exp (-(n : ℝ) * (θ - m) ^ 2 / (2 * v))) := by
      refine (lintegral_pos_iff_support hmeas_g).mpr ?_
      have hsupp : Function.support (fun θ ↦ ENNReal.ofReal
          (gaussianPDFReal μ₀ v₀ θ *
            exp (-(n : ℝ) * (θ - m) ^ 2 / (2 * v)))) = Set.univ := by
        ext θ
        simp only [Function.mem_support, Set.mem_univ, iff_true, ne_eq, ENNReal.ofReal_eq_zero,
          not_le]
        exact mul_pos (gaussianPDFReal_pos μ₀ v₀ θ hv₀) (exp_pos _)
      rw [hsupp]
      simp
    simpa only [ν₀, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] using hpt.ne'
  have hν₀_ne_top : ν₀ Set.univ ≠ ∞ := by
    have hle : (fun θ ↦ ENNReal.ofReal
        (gaussianPDFReal μ₀ v₀ θ * exp (-(n : ℝ) * (θ - m) ^ 2 / (2 * v)))) ≤
        gaussianPDF μ₀ v₀ := fun θ ↦ by
      refine ENNReal.ofReal_le_ofReal ?_
      refine mul_le_of_le_one_right (gaussianPDFReal_nonneg μ₀ v₀ θ) ?_
      exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr n.cast_nonneg) (sq_nonneg _))
        (mul_nonneg two_pos.le hv_pos.le))
    have hfin : ∫⁻ θ, gaussianPDF μ₀ v₀ θ < ∞ := by
      rw [lintegral_gaussianPDF_eq_one μ₀ hv₀]
      exact ENNReal.one_lt_top
    simpa only [ν₀, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] using
      ((lintegral_mono hle).trans_lt hfin).ne
  rw [hν_eq, smul_apply, smul_eq_mul,
    ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr hK_pos).ne') (Or.inl ENNReal.ofReal_ne_top),
    smul_smul, mul_comm (ENNReal.ofReal K)⁻¹ (ν₀ Set.univ)⁻¹,
    mul_assoc (ν₀ Set.univ)⁻¹,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hK_pos).ne' ENNReal.ofReal_ne_top, mul_one,
    normalPosterior_eq_gaussianReal μ₀ m hv₀ v n]
  set μn : ℝ := normalPosteriorMean μ₀ v₀ v n m
  set τn : ℝ≥0 := normalPosteriorVar v₀ v n
  have hτn_ne : τn ≠ 0 := normalPosteriorVar_ne_zero hv₀ v n
  have hτn_pos : (0 : ℝ) < τn := normalPosteriorVar_pos hv₀ v n
  have hv₀_pos : (0 : ℝ) < v₀ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₀)
  let R : ℝ := ((μ₀ ^ 2 / v₀ + (n : ℝ) * m ^ 2 / v) - μn ^ 2 / τn) / 2
  let C₀ : ℝ := (√(2 * π * v₀))⁻¹ * √(2 * π * τn) * exp (-R)
  have hC₀_pos : 0 < C₀ := by positivity
  have hpt₀ (θ : ℝ) :
      ENNReal.ofReal
          (gaussianPDFReal μ₀ v₀ θ * exp (-(n : ℝ) * (θ - m) ^ 2 / (2 * v))) =
        ENNReal.ofReal C₀ * gaussianPDF μn τn θ := by
    rw [gaussianPDF, ← ENNReal.ofReal_mul hC₀_pos.le]
    congr 1
    simp only [gaussianPDFReal_def, C₀]
    have hsq_τ : √(2 * π * τn) ≠ 0 := by positivity
    have hden : (n : ℝ) / v + (v₀ : ℝ)⁻¹ ≠ 0 := by positivity
    have hτn_coe : (τn : ℝ) = ((n : ℝ) / v + (v₀ : ℝ)⁻¹)⁻¹ := by
      simp [τn, normalPosteriorVar]
    have hexp :
        -(θ - μ₀) ^ 2 / (2 * v₀) + -(n : ℝ) * (θ - m) ^ 2 / (2 * v) =
          -R + -(θ - μn) ^ 2 / (2 * τn) := by
      simp only [R, μn, normalPosteriorMean, hτn_coe]
      field_simp [hv₀_pos.ne', hv_pos.ne', hden]
      ring
    calc (√(2 * π * v₀))⁻¹ * exp (-(θ - μ₀) ^ 2 / (2 * v₀)) *
          exp (-(n : ℝ) * (θ - m) ^ 2 / (2 * v))
        = (√(2 * π * v₀))⁻¹ *
            (exp (-(θ - μ₀) ^ 2 / (2 * v₀) + -(n : ℝ) * (θ - m) ^ 2 / (2 * v))) := by
          rw [mul_assoc, ← exp_add]
      _ = (√(2 * π * v₀))⁻¹ * (exp (-R) * exp (-(θ - μn) ^ 2 / (2 * τn))) := by
          rw [hexp, exp_add]
      _ = (√(2 * π * v₀))⁻¹ * (√(2 * π * τn) * (√(2 * π * τn))⁻¹) *
            (exp (-R) * exp (-(θ - μn) ^ 2 / (2 * τn))) := by
          rw [mul_inv_cancel₀ hsq_τ, mul_one]
      _ = (√(2 * π * v₀))⁻¹ * √(2 * π * τn) * exp (-R) *
            ((√(2 * π * τn))⁻¹ * exp (-(θ - μn) ^ 2 / (2 * τn))) := by ring
  have hν₀_eq : ν₀ = ENNReal.ofReal C₀ • gaussianReal μn τn := by
    rw [gaussianReal_of_var_ne_zero μn hτn_ne]
    dsimp only [ν₀]
    rw [withDensity_congr_ae (ae_of_all _ hpt₀)]
    exact withDensity_smul' (ENNReal.ofReal C₀) (gaussianPDF μn τn) ENNReal.ofReal_ne_top
  rw [hν₀_eq, smul_apply, smul_eq_mul, measure_univ, mul_one, smul_smul,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hC₀_pos).ne' ENNReal.ofReal_ne_top, one_smul]

end ConjugateNormalPosterior

section ScheffeAndTotalVariation

open Filter Real Set
open scoped ENNReal NNReal Topology

/-- Total variation distance between two probability-normalized (equal-mass) nonnegative densities
with respect to `μ` is bounded above by their `L¹(μ)` distance `∫ x, |p x - q x| ∂μ`. -/
theorem tvDist_withDensity_ofReal_le_integral_abs {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p q : α → ℝ} (hp0 : ∀ x, 0 ≤ p x) (hq0 : ∀ x, 0 ≤ q x)
    (hp : Integrable p μ) (hq : Integrable q μ) (heq : ∫ x, p x ∂μ = ∫ x, q x ∂μ) :
    tvDist (μ.withDensity fun x ↦ ENNReal.ofReal (p x))
      (μ.withDensity fun x ↦ ENNReal.ofReal (q x)) ≤ ∫ x, |p x - q x| ∂μ := by
  let P := μ.withDensity fun x ↦ ENNReal.ofReal (p x)
  let Q := μ.withDensity fun x ↦ ENNReal.ofReal (q x)
  have hP_fin : IsFiniteMeasure P := by
    refine isFiniteMeasure_withDensity ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hp (ae_of_all _ hp0)]
    exact ENNReal.ofReal_ne_top
  have hQ_fin : IsFiniteMeasure Q := by
    refine isFiniteMeasure_withDensity ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hq (ae_of_all _ hq0)]
    exact ENNReal.ofReal_ne_top
  have hP_univ : P Set.univ = ENNReal.ofReal (∫ x, p x ∂μ) := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hp (ae_of_all _ hp0)]
  have hQ_univ : Q Set.univ = ENNReal.ofReal (∫ x, q x ∂μ) := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hq (ae_of_all _ hq0)]
  have hmass : P Set.univ = Q Set.univ := by rw [hP_univ, hQ_univ, heq]
  have h_pos_part : ∫ x, max (p x - q x) 0 ∂μ = (1 / 2 : ℝ) * ∫ x, |p x - q x| ∂μ := by
    have hdiff : Integrable (fun x ↦ p x - q x) μ := hp.sub hq
    have h_abs : (fun x ↦ max (p x - q x) 0) =
        fun x ↦ (1 / 2 : ℝ) * (|p x - q x| + (p x - q x)) := by
      ext x
      rcases le_total 0 (p x - q x) with h | h
      · rw [max_eq_left h, abs_of_nonneg h]; ring
      · rw [max_eq_right h, abs_of_nonpos h]; ring
    rw [h_abs, integral_const_mul, integral_add hdiff.abs hdiff, integral_sub hp hq, heq,
      sub_self, add_zero]
  have hle_etv : etvDist P Q ≤ ENNReal.ofReal (∫ x, |p x - q x| ∂μ) := by
    have htwo : 2 * ENNReal.ofReal ((1 / 2 : ℝ) * ∫ x, |p x - q x| ∂μ) =
        ENNReal.ofReal (∫ x, |p x - q x| ∂μ) := by
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      ring
    rw [← htwo]
    refine (etvDist_le_two_mul_iff hmass).2 fun s hs ↦ ?_
    have hPs : P s = ENNReal.ofReal (∫ x in s, p x ∂μ) := by
      rw [withDensity_apply _ hs, ← ofReal_integral_eq_lintegral_ofReal hp.integrableOn
        (ae_restrict_of_ae (ae_of_all _ hp0))]
    have hQs : Q s = ENNReal.ofReal (∫ x in s, q x ∂μ) := by
      rw [withDensity_apply _ hs, ← ofReal_integral_eq_lintegral_ofReal hq.integrableOn
        (ae_restrict_of_ae (ae_of_all _ hq0))]
    rw [hPs, hQs, ← ENNReal.ofReal_add (setIntegral_nonneg hs fun x _ ↦ hq0 x) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hdiff_s : ∫ x in s, p x ∂μ - ∫ x in s, q x ∂μ ≤
        (1 / 2 : ℝ) * ∫ x, |p x - q x| ∂μ := by
      rw [← integral_sub hp.integrableOn hq.integrableOn, ← h_pos_part]
      refine (integral_mono (hp.sub hq).integrableOn (hp.sub hq).pos_part.integrableOn
        fun x ↦ le_max_left _ _).trans ?_
      exact setIntegral_le_integral (hp.sub hq).pos_part (ae_of_all _ fun x ↦ le_max_right _ _)
    linarith
  rw [tvDist]
  exact ENNReal.toReal_le_of_le_ofReal (integral_nonneg fun _ ↦ abs_nonneg _) hle_etv

/-- **Scheffé's Theorem**: if nonnegative integrable densities `pₙ` and `q` satisfy
`∫ pₙ = ∫ q` and `pₙ → q` almost everywhere, then `∫ |pₙ - q| → 0` and hence
`tvDist (μ.withDensity (ofReal ∘ pₙ)) (μ.withDensity (ofReal ∘ q)) → 0`. -/
theorem scheffe_theorem {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℕ → α → ℝ} {q : α → ℝ} (hp0 : ∀ n x, 0 ≤ p n x) (hq0 : ∀ x, 0 ≤ q x)
    (hp : ∀ n, Integrable (p n) μ) (hq : Integrable q μ)
    (heq : ∀ n, ∫ x, p n x ∂μ = ∫ x, q x ∂μ)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ p n x) atTop (𝓝 (q x))) :
    Tendsto (fun n ↦ ∫ x, |p n x - q x| ∂μ) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ tvDist (μ.withDensity fun x ↦ ENNReal.ofReal (p n x))
        (μ.withDensity fun x ↦ ENNReal.ofReal (q x))) atTop (𝓝 0) := by
  have hpos_eq (n : ℕ) : ∫ x, |p n x - q x| ∂μ = 2 * ∫ x, max (q x - p n x) 0 ∂μ := by
    have hdiff : Integrable (fun x ↦ q x - p n x) μ := hq.sub (hp n)
    have h_abs : (fun x ↦ |p n x - q x|) =
        fun x ↦ 2 * max (q x - p n x) 0 - (q x - p n x) := by
      ext x
      rcases le_total (p n x) (q x) with h | h
      · have h0 : 0 ≤ q x - p n x := sub_nonneg.mpr h
        rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_left h0]
        ring
      · have h0 : q x - p n x ≤ 0 := sub_nonpos.mpr h
        rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_right h0]
        ring
    rw [h_abs, integral_sub (hdiff.pos_part.const_mul 2) hdiff, integral_const_mul,
      integral_sub hq (hp n), heq n, sub_self, sub_zero]
  have h_pos_zero : Tendsto (fun n ↦ ∫ x, max (q x - p n x) 0 ∂μ) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _ : α, (0 : ℝ) ∂μ := by simp
    nth_rw 2 [h0]
    refine tendsto_integral_of_dominated_convergence q
      (fun n ↦ (hq.sub (hp n)).pos_part.aestronglyMeasurable) hq
      (fun n ↦ ae_of_all _ fun x ↦ ?_) ?_
    · rw [Real.norm_of_nonneg (le_max_right _ _), max_le_iff]
      exact ⟨sub_le_self (q x) (hp0 n x), hq0 x⟩
    · filter_upwards [hlim] with x hx
      simpa using ((tendsto_const_nhds (x := q x)).sub hx).max
        (tendsto_const_nhds (x := (0 : ℝ)))
  have hL1 : Tendsto (fun n ↦ ∫ x, |p n x - q x| ∂μ) atTop (𝓝 0) := by
    simp_rw [hpos_eq]
    simpa using h_pos_zero.const_mul 2
  refine ⟨hL1, ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hL1
    (fun _ ↦ tvDist_nonneg)
    (fun n ↦ tvDist_withDensity_ofReal_le_integral_abs (hp0 n) hq0 (hp n) hq (heq n))

end ScheffeAndTotalVariation

section BernsteinVonMises

open Filter Real Set
open scoped ENNReal NNReal Topology

/-- Sample mean `(n⁻¹) ∑_{k < n} Xₖ(ω)` of the first `n` observations of `X`. -/
noncomputable def normalSampleMean {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    ℝ :=
  (∑ k ∈ Finset.range n, X k ω) / (n : ℝ)

/-- The **rescaled conjugate Gaussian posterior** `Law(√n (θ - m) | Xⁿ)` under prior
`N(μ₀, v₀)`, observation variance `v`, sample size `n`, and sample mean `m`. -/
noncomputable def rescaledNormalPosterior (μ₀ : ℝ) (v₀ v : ℝ≥0) (n : ℕ) (m : ℝ) :
    Measure ℝ :=
  (TauCeti.normalPosterior (gaussianPDFReal μ₀ v₀) v n m).map
    (fun θ ↦ √(n : ℝ) * (θ - m))

/-- Closed form of the rescaled posterior `Law(√n (θ - m) | Xⁿ)`:
`N(√n (μₙ - m), n τₙ²)`. -/
theorem rescaledNormalPosterior_eq_gaussianReal (μ₀ m : ℝ) {v₀ : ℝ≥0}
    (hv₀ : v₀ ≠ 0) (v : ℝ≥0) (n : ℕ) :
    rescaledNormalPosterior μ₀ v₀ v n m =
      gaussianReal (√(n : ℝ) * (normalPosteriorMean μ₀ v₀ v n m - m))
        ((n : ℝ≥0) * normalPosteriorVar v₀ v n) := by
  rw [rescaledNormalPosterior, normalPosterior_eq_gaussianReal μ₀ m hv₀ v n]
  have hfun : (fun θ : ℝ ↦ √(n : ℝ) * (θ - m)) =
      fun θ ↦ (-√(n : ℝ) * m) + √(n : ℝ) * θ := by
    ext θ
    ring
  rw [hfun, TauCeti.Probability.gaussianReal_map_const_add_const_mul]
  congr 1
  · ring
  · congr 1
    apply NNReal.eq
    simp [Real.sq_sqrt n.cast_nonneg]

/-- For `v₀ ≠ 0`, `v ≠ 0`, and any convergent sequence `m n → θ₀`, the rescaled posterior
mean `√n (μₙ(mₙ) - mₙ)` converges to `0`. -/
theorem rescaledNormalPosterior_mean_tendsto_zero (μ₀ θ₀ : ℝ) {v₀ v : ℝ≥0}
    (hv₀ : v₀ ≠ 0) (hv : v ≠ 0) {m : ℕ → ℝ} (hm : Tendsto m atTop (𝓝 θ₀)) :
    Tendsto (fun n : ℕ ↦ √(n : ℝ) * (normalPosteriorMean μ₀ v₀ v n (m n) - m n))
      atTop (𝓝 0) := by
  have hv' : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have h_eq :
      (fun n : ℕ ↦ √(n : ℝ) * (normalPosteriorMean μ₀ v₀ v n (m n) - m n)) =ᶠ[atTop]
      fun n : ℕ ↦
        ((v₀ : ℝ)⁻¹ / ((n : ℝ) / (v : ℝ) + (v₀ : ℝ)⁻¹) * √(n : ℝ)) *
          (μ₀ - m n) := by
    filter_upwards with n
    rw [normalPosteriorMean_eq_convexCombo μ₀ (m n) hv₀ v n]
    have h1w : 1 - normalPosteriorWeight v₀ v n =
        (v₀ : ℝ)⁻¹ / ((n : ℝ) / (v : ℝ) + (v₀ : ℝ)⁻¹) := by
      have hden : (n : ℝ) / v + (v₀ : ℝ)⁻¹ ≠ 0 := by
        have hv₀_pos : (0 : ℝ) < (v₀ : ℝ)⁻¹ :=
          inv_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₀))
        positivity
      rw [normalPosteriorWeight]
      field_simp [hden]
      ring
    calc √(n : ℝ) *
          (normalPosteriorWeight v₀ v n * m n +
            (1 - normalPosteriorWeight v₀ v n) * μ₀ - m n)
        = √(n : ℝ) * ((1 - normalPosteriorWeight v₀ v n) * (μ₀ - m n)) := by ring
      _ = ((v₀ : ℝ)⁻¹ / ((n : ℝ) / (v : ℝ) + (v₀ : ℝ)⁻¹) * √(n : ℝ)) *
          (μ₀ - m n) := by rw [h1w]; ring
  refine Tendsto.congr' h_eq.symm ?_
  have hcoeff_eq :
      (fun n : ℕ ↦
        (v₀ : ℝ)⁻¹ / ((n : ℝ) / (v : ℝ) + (v₀ : ℝ)⁻¹) * √(n : ℝ)) =ᶠ[atTop]
      fun n : ℕ ↦
        ((v₀ : ℝ)⁻¹ / √(n : ℝ)) / ((v : ℝ)⁻¹ + (v₀ : ℝ)⁻¹ / (n : ℝ)) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsq : √(n : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hn_pos
    have hden1 : (n : ℝ) / (v : ℝ) + (v₀ : ℝ)⁻¹ ≠ 0 := by
      have hv₀_pos : (0 : ℝ) < (v₀ : ℝ)⁻¹ :=
        inv_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₀))
      positivity
    have hden2 : (v : ℝ)⁻¹ + (v₀ : ℝ)⁻¹ / (n : ℝ) ≠ 0 := by positivity
    field_simp [hsq, hden1, hden2, hv'.ne']
    rw [Real.sq_sqrt hn_pos.le]
  have hnum : Tendsto (fun n : ℕ ↦ (v₀ : ℝ)⁻¹ / √(n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr
        (fun n ↦ (Real.sqrt_eq_rpow (n : ℝ)).symm) |>.comp tendsto_natCast_atTop_atTop)
  have hden : Tendsto (fun n : ℕ ↦ (v : ℝ)⁻¹ + (v₀ : ℝ)⁻¹ / (n : ℝ))
      atTop (𝓝 ((v : ℝ)⁻¹ + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  have hcoeff :
      Tendsto (fun n : ℕ ↦
        (v₀ : ℝ)⁻¹ / ((n : ℝ) / (v : ℝ) + (v₀ : ℝ)⁻¹) * √(n : ℝ))
        atTop (𝓝 0) := by
    refine Tendsto.congr' hcoeff_eq.symm ?_
    simpa [Pi.div_def, zero_div] using hnum.div hden (by simp [hv'.ne'])
  have hdiff : Tendsto (fun n : ℕ ↦ μ₀ - m n) atTop (𝓝 (μ₀ - θ₀)) :=
    tendsto_const_nhds.sub hm
  simpa [zero_mul] using hcoeff.mul hdiff

private lemma slln_gaussian {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {θ₀ : ℝ} {v : ℝ≥0} {X : ℕ → Ω → ℝ}
    (hX : ∀ i, HasLaw (X i) (gaussianReal θ₀ v) μ)
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ normalSampleMean X n ω) atTop (𝓝 θ₀) := by
  have hint0 : Integrable (X 0) μ := by
    have hlaw : Integrable id (gaussianReal θ₀ v) :=
      (memLp_id_gaussianReal 2).integrable one_le_two
    rw [← (hX 0).map_eq] at hlaw
    exact (integrable_map_measure aestronglyMeasurable_id (hX 0).aemeasurable).mp hlaw
  have hident : ∀ i, IdentDistrib (X i) (X 0) μ μ := fun i ↦
    ⟨(hX i).aemeasurable, (hX 0).aemeasurable, (hX i).map_eq.trans (hX 0).map_eq.symm⟩
  have hae := ProbabilityTheory.strong_law_ae_real X hint0 hindep hident
  rwa [(hX 0).integral_gaussianReal] at hae

/-- **Posterior Contraction / Consistency (Almost Sure Form)** (Wasserman, Theorem 11.5):
Under i.i.d. observations `Xᵢ ~ N(θ₀, v)` (`v ≠ 0`) and prior `N(μ₀, v₀)`
(`v₀ ≠ 0`), for every `ε > 0`, the posterior probability of `{θ | |θ - θ₀| ≥ ε}`
converges to `0` almost surely. -/
theorem posterior_contracts_to_truth_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (μ₀ θ₀ : ℝ) {v₀ v : ℝ≥0}
    (hv₀ : v₀ ≠ 0) (hv : v ≠ 0)
    {X : ℕ → Ω → ℝ} (hX : ∀ i, HasLaw (X i) (gaussianReal θ₀ v) μ)
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ ↦
        (TauCeti.normalPosterior (gaussianPDFReal μ₀ v₀) v n
          (normalSampleMean X n ω)).real {θ : ℝ | ε ≤ |θ - θ₀|}) atTop (𝓝 0) := by
  filter_upwards [slln_gaussian hX hindep] with ω hω
  have hmean :
      Tendsto (fun n : ℕ ↦ normalPosteriorMean μ₀ v₀ v n (normalSampleMean X n ω))
        atTop (𝓝 θ₀) := by
    have heq : (fun n : ℕ ↦ normalPosteriorMean μ₀ v₀ v n (normalSampleMean X n ω)) =
        fun n ↦ normalPosteriorWeight v₀ v n * normalSampleMean X n ω +
          (1 - normalPosteriorWeight v₀ v n) * μ₀ := by
      ext n
      exact normalPosteriorMean_eq_convexCombo μ₀ (normalSampleMean X n ω) hv₀ v n
    rw [heq]
    have hlim := ((normalPosteriorWeight_tendsto_one hv₀ hv).mul hω).add
      (((tendsto_const_nhds (x := (1 : ℝ))).sub
        (normalPosteriorWeight_tendsto_one hv₀ hv)).mul_const μ₀)
    simpa using hlim
  have hevent : ∀ᶠ n in atTop,
      |normalPosteriorMean μ₀ v₀ v n (normalSampleMean X n ω) - θ₀| ≤ ε / 2 := by
    have hdist :
        Tendsto (fun n ↦ |normalPosteriorMean μ₀ v₀ v n (normalSampleMean X n ω) - θ₀|)
          atTop (𝓝 0) := by
      simpa using (hmean.sub (tendsto_const_nhds (x := θ₀))).abs
    exact hdist.eventually (Iic_mem_nhds (half_pos hε))
  have hle : ∀ᶠ n in atTop,
      (TauCeti.normalPosterior (gaussianPDFReal μ₀ v₀) v n (normalSampleMean X n ω)).real
        {θ : ℝ | ε ≤ |θ - θ₀|} ≤
        Real.exp (-(ε / 2) ^ 2 / (2 * (normalPosteriorVar v₀ v n : ℝ))) := by
    filter_upwards [hevent] with n hn
    set μn := normalPosteriorMean μ₀ v₀ v n (normalSampleMean X n ω)
    have hsub :
        {θ : ℝ | ε ≤ |θ - θ₀|} ⊆ {θ : ℝ | ε / 2 ≤ |θ - μn|} := fun θ hθ ↦ by
      simp only [Set.mem_ofPred_eq] at hθ ⊢
      have htri : |θ - θ₀| ≤ |θ - μn| + |μn - θ₀| := by
        simpa [sub_eq_add_neg, add_assoc] using abs_sub_le θ μn θ₀
      linarith
    rw [normalPosterior_eq_gaussianReal μ₀ (normalSampleMean X n ω) hv₀ v n]
    exact (measureReal_mono hsub).trans
      (TauCeti.Probability.measureReal_gaussianReal_abs_sub_ge_le μn
        (normalPosteriorVar v₀ v n) (half_pos hε).le)
  have hexp_zero : Tendsto
      (fun n : ℕ ↦ Real.exp (-(ε / 2) ^ 2 / (2 * (normalPosteriorVar v₀ v n : ℝ))))
      atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    have hden_pos : ∀ n : ℕ, 0 < 2 * (normalPosteriorVar v₀ v n : ℝ) := fun n ↦
      mul_pos two_pos (normalPosteriorVar_pos hv₀ v n)
    have hden_zero : Tendsto (fun n : ℕ ↦ 2 * (normalPosteriorVar v₀ v n : ℝ))
        atTop (𝓝 0) := by
      simpa using (normalPosteriorVar_tendsto_zero v₀ hv).const_mul 2
    have hinv : Tendsto (fun n : ℕ ↦ (2 * (normalPosteriorVar v₀ v n : ℝ))⁻¹)
        atTop atTop :=
      tendsto_inv_nhdsGT_zero.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hden_zero
          (Eventually.of_forall hden_pos))
    have hpos_div :
        Tendsto (fun n : ℕ ↦ (ε / 2) ^ 2 / (2 * (normalPosteriorVar v₀ v n : ℝ)))
          atTop atTop := by
      simpa only [div_eq_mul_inv] using hinv.const_mul_atTop (sq_pos_of_pos (half_pos hε))
    have hneg : (fun n : ℕ ↦ -(ε / 2) ^ 2 / (2 * (normalPosteriorVar v₀ v n : ℝ))) =
        fun n ↦ -((ε / 2) ^ 2 / (2 * (normalPosteriorVar v₀ v n : ℝ))) := by
      ext n; ring
    rw [hneg]
    exact tendsto_neg_atTop_atBot.comp hpos_div
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_zero
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) hle

/-- **Posterior Contraction / Consistency (In-Probability Form)** (Wasserman, Theorem 11.5):
Under i.i.d. observations `Xᵢ ~ N(θ₀, v)` (`v ≠ 0`) and prior `N(μ₀, v₀)`
(`v₀ ≠ 0`), for every `ε > 0`, the posterior probability of `{θ | |θ - θ₀| ≥ ε}`
converges to `0` in probability. -/
theorem posterior_contracts_to_truth_inProb {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (μ₀ θ₀ : ℝ) {v₀ v : ℝ≥0}
    (hv₀ : v₀ ≠ 0) (hv : v ≠ 0)
    {X : ℕ → Ω → ℝ} (hX : ∀ i, HasLaw (X i) (gaussianReal θ₀ v) μ)
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    {ε : ℝ} (hε : 0 < ε) :
    TendstoInMeasure μ
      (fun n ω ↦
        (TauCeti.normalPosterior (gaussianPDFReal μ₀ v₀) v n
          (normalSampleMean X n ω)).real {θ : ℝ | ε ≤ |θ - θ₀|})
      atTop (fun _ ↦ 0) := by
  refine AllOfStatistics.Ch05.tendstoInMeasure_of_tendsto_ae (fun n ↦ ?_)
    (posterior_contracts_to_truth_ae μ₀ θ₀ hv₀ hv hX hindep hε)
  have hX_meas : ∀ k, AEMeasurable (X k) μ := fun k ↦ (hX k).aemeasurable
  have hmean_meas : AEMeasurable (normalSampleMean X n) μ := by
    unfold normalSampleMean
    simp_rw [div_eq_mul_inv]
    simpa only [Finset.sum_apply] using
      (Finset.aemeasurable_sum _ fun k _ ↦ hX_meas k).mul_const _
  have hgauss_meas : Measurable (fun m : ℝ ↦
      (gaussianReal (normalPosteriorMean μ₀ v₀ v n m) (normalPosteriorVar v₀ v n)).real
        {θ : ℝ | ε ≤ |θ - θ₀|}) := by
    have hset : MeasurableSet {θ : ℝ | ε ≤ |θ - θ₀|} :=
      measurableSet_le measurable_const (by fun_prop)
    have hm1 : Measurable (fun m : ℝ ↦ normalPosteriorMean μ₀ v₀ v n m) := by
      unfold normalPosteriorMean; fun_prop
    have hm2 : Measurable (fun m : ℝ ↦
        (gaussianReal (normalPosteriorMean μ₀ v₀ v n m) (normalPosteriorVar v₀ v n))
          {θ : ℝ | ε ≤ |θ - θ₀|}) :=
      (Measure.measurable_coe hset).comp
        (measurable_gaussianReal.comp (hm1.prodMk measurable_const))
    exact hm2.ennreal_toReal
  have heq : (fun ω ↦ (TauCeti.normalPosterior (gaussianPDFReal μ₀ v₀) v n
      (normalSampleMean X n ω)).real {θ : ℝ | ε ≤ |θ - θ₀|}) =
      fun ω ↦ (gaussianReal (normalPosteriorMean μ₀ v₀ v n (normalSampleMean X n ω))
        (normalPosteriorVar v₀ v n)).real {θ : ℝ | ε ≤ |θ - θ₀|} := by
    ext ω
    rw [normalPosterior_eq_gaussianReal μ₀ (normalSampleMean X n ω) hv₀ v n]
  rw [heq]
  exact (hgauss_meas.comp_aemeasurable hmean_meas).aestronglyMeasurable

private lemma llr_gaussianReal_ae_eq (a b : ℝ) {u v : ℝ≥0} (hu : u ≠ 0) (hv : v ≠ 0) :
    MeasureTheory.llr (gaussianReal a u) (gaussianReal b v) =ᵐ[gaussianReal a u]
      fun x ↦ Real.log (gaussianPDFReal a u x) - Real.log (gaussianPDFReal b v x) := by
  set μ := gaussianReal a u
  set ν := gaussianReal b v
  have hμ := gaussianReal_absolutelyContinuous a hu
  have hμν : μ ≪ ν := hμ.trans (gaussianReal_absolutelyContinuous' b hv)
  filter_upwards [hμ.ae_le (Measure.rnDeriv_mul_rnDeriv (κ := volume) hμν),
    hμ.ae_le (rnDeriv_gaussianReal a u), hμ.ae_le (rnDeriv_gaussianReal b v),
    hμν.ae_le (Measure.rnDeriv_lt_top μ ν)] with x hmul hxa hxb hlt
  have htoReal :
      (μ.rnDeriv ν x).toReal * gaussianPDFReal b v x = gaussianPDFReal a u x := by
    have hmul' := congrArg ENNReal.toReal hmul
    simp only [Pi.mul_apply, ENNReal.toReal_mul] at hmul'
    rw [hxa, hxb, gaussianPDF, gaussianPDF,
      ENNReal.toReal_ofReal (gaussianPDFReal_nonneg a u x),
      ENNReal.toReal_ofReal (gaussianPDFReal_nonneg b v x)] at hmul'
    exact hmul'
  have hpos_a : 0 < gaussianPDFReal a u x := gaussianPDFReal_pos a u x hu
  have hpos_b : 0 < gaussianPDFReal b v x := gaussianPDFReal_pos b v x hv
  have hne_rn : (μ.rnDeriv ν x).toReal ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at htoReal
    exact hpos_a.ne htoReal
  rw [MeasureTheory.llr_def, ← htoReal, Real.log_mul hne_rn hpos_b.ne', add_sub_cancel_right]

private lemma klDiv_gaussianReal_gaussianReal (a b : ℝ) {u v : ℝ≥0} (hu : u ≠ 0)
    (hv : v ≠ 0) :
    InformationTheory.klDiv (gaussianReal a u) (gaussianReal b v) =
      ENNReal.ofReal
        (((u : ℝ) / v - 1 - Real.log ((u : ℝ) / v)) / 2 + (a - b) ^ 2 / (2 * v)) := by
  set μ := gaussianReal a u
  have huR : (0 : ℝ) < u := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hu)
  have hvR : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hμν : μ ≪ gaussianReal b v :=
    (gaussianReal_absolutelyContinuous a hu).trans (gaussianReal_absolutelyContinuous' b hv)
  set c₁ : ℝ := (a - b) / v
  set c₂ : ℝ := 1 / (2 * v) - 1 / (2 * u)
  set K : ℝ := (Real.log v - Real.log u) / 2 + (a - b) ^ 2 / (2 * v)
  have hpoly : (fun x ↦ Real.log (gaussianPDFReal a u x) - Real.log (gaussianPDFReal b v x)) =
      fun x ↦ c₂ * (x - a) ^ 2 + (c₁ * (x - a) + K) := by
    ext x
    simp only [TauCeti.Probability.log_gaussianPDFReal,
      Real.log_mul (by positivity : (2 * π : ℝ) ≠ 0) huR.ne',
      Real.log_mul (by positivity : (2 * π : ℝ) ≠ 0) hvR.ne', c₁, c₂, K]
    field_simp
    ring
  have hllr := (llr_gaussianReal_ae_eq a b hu hv).trans (EventuallyEq.of_eq hpoly)
  have hmem : MemLp (fun x ↦ x - a) 2 μ := (memLp_id_gaussianReal 2).sub (memLp_const a)
  have hsq : Integrable (fun x ↦ c₂ * (x - a) ^ 2) μ := hmem.integrable_sq.const_mul c₂
  have hlin : Integrable (fun x ↦ c₁ * (x - a)) μ :=
    (hmem.integrable one_le_two).const_mul c₁
  have hlinK : Integrable (fun x ↦ c₁ * (x - a) + K) μ := hlin.add (integrable_const K)
  have hint : Integrable (MeasureTheory.llr μ (gaussianReal b v)) μ :=
    (integrable_congr hllr).2 (hsq.add hlinK)
  have hm₁ : ∫ x, (x - a) ∂μ = 0 := by
    simpa using TauCeti.Probability.integral_sub_pow_two_mul_add_one_gaussianReal a u 0
  have hm₂ : ∫ x, (x - a) ^ 2 ∂μ = u := by
    simpa using TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal a u 1
  rw [InformationTheory.klDiv_of_ac_of_integrable hμν hint, integral_congr_ae hllr,
    integral_add hsq hlinK, integral_add hlin (integrable_const K), integral_const_mul,
    integral_const_mul, hm₁, hm₂]
  simp only [probReal_univ, integral_const, smul_eq_mul, one_mul, c₁, c₂, K]
  congr 1
  rw [Real.log_div huR.ne' hvR.ne']
  field_simp
  ring

private lemma klDiv_rescaledNormalPosterior_tendsto_zero (μ₀ θ₀ : ℝ) {v₀ v : ℝ≥0}
    (hv₀ : v₀ ≠ 0) (hv : v ≠ 0) {m : ℕ → ℝ} (hm : Tendsto m atTop (𝓝 θ₀)) :
    Tendsto (fun n : ℕ ↦
      InformationTheory.klDiv (rescaledNormalPosterior μ₀ v₀ v n (m n)) (gaussianReal 0 v))
      atTop (𝓝 0) := by
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  let a : ℕ → ℝ := fun n ↦ √(n : ℝ) * (normalPosteriorMean μ₀ v₀ v n (m n) - m n)
  let u : ℕ → ℝ≥0 := fun n ↦ (n : ℝ≥0) * normalPosteriorVar v₀ v n
  have ha_lim : Tendsto a atTop (𝓝 0) :=
    rescaledNormalPosterior_mean_tendsto_zero μ₀ θ₀ hv₀ hv hm
  have hu_lim : Tendsto (fun n : ℕ ↦ (u n : ℝ)) atTop (𝓝 (v : ℝ)) := by
    dsimp only [u]
    simpa [NNReal.coe_mul, NNReal.coe_natCast] using mul_normalPosteriorVar_tendsto v₀ hv
  have h_eq : (fun n : ℕ ↦
      InformationTheory.klDiv (rescaledNormalPosterior μ₀ v₀ v n (m n))
        (gaussianReal 0 v)) =ᶠ[atTop]
      fun n : ℕ ↦ ENNReal.ofReal
        (((u n : ℝ) / v - 1 - Real.log ((u n : ℝ) / v)) / 2 + (a n) ^ 2 / (2 * v)) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn_ne : (n : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hu_ne : u n ≠ 0 := mul_ne_zero hn_ne (normalPosteriorVar_ne_zero hv₀ v n)
    rw [rescaledNormalPosterior_eq_gaussianReal μ₀ (m n) hv₀ v n]
    exact klDiv_gaussianReal_gaussianReal (a n) 0 hu_ne hv |>.trans (by simp [a, u])
  refine Tendsto.congr' h_eq.symm ?_
  have hratio : Tendsto (fun n : ℕ ↦ (u n : ℝ) / v) atTop (𝓝 1) := by
    simpa [div_self hv_pos.ne'] using hu_lim.div_const (v : ℝ)
  have hlog : Tendsto (fun n : ℕ ↦ Real.log ((u n : ℝ) / v)) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp hratio
  have hterm1 : Tendsto (fun n : ℕ ↦ ((u n : ℝ) / v - 1 - Real.log ((u n : ℝ) / v)) / 2)
      atTop (𝓝 0) := by
    simpa using ((hratio.sub (tendsto_const_nhds (x := (1 : ℝ)))).sub hlog).div_const 2
  have hterm2 : Tendsto (fun n : ℕ ↦ (a n) ^ 2 / (2 * v)) atTop (𝓝 0) := by
    simpa using (ha_lim.pow 2).div_const (2 * (v : ℝ))
  simpa [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal (hterm1.add hterm2)

/-- **Bernstein–von Mises Theorem — KL Divergence Convergence** (Wasserman, Theorem 11.5):
Under i.i.d. `Xᵢ ~ N(θ₀, v)` (`v ≠ 0`) and prior `N(μ₀, v₀)` (`v₀ ≠ 0`), the
Kullback–Leibler divergence from the rescaled posterior `Law(√n (θ - X̄ₙ) | Xⁿ)` to
`N(0, v)` converges to `0` almost surely. -/
theorem bernstein_von_mises_kl_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (μ₀ θ₀ : ℝ) {v₀ v : ℝ≥0}
    (hv₀ : v₀ ≠ 0) (hv : v ≠ 0)
    {X : ℕ → Ω → ℝ} (hX : ∀ i, HasLaw (X i) (gaussianReal θ₀ v) μ)
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦
      InformationTheory.klDiv
        (rescaledNormalPosterior μ₀ v₀ v n (normalSampleMean X n ω)) (gaussianReal 0 v))
      atTop (𝓝 0) := by
  filter_upwards [slln_gaussian hX hindep] with ω hω
  exact klDiv_rescaledNormalPosterior_tendsto_zero μ₀ θ₀ hv₀ hv hω

/-- **Bernstein–von Mises Theorem — Total Variation Convergence** (Wasserman, Theorem 11.5):
Under i.i.d. `Xᵢ ~ N(θ₀, v)` (`v ≠ 0`) and prior `N(μ₀, v₀)` (`v₀ ≠ 0`), the total
variation distance between the rescaled posterior `Law(√n (θ - X̄ₙ) | Xⁿ)` and `N(0, v)`
converges to `0` almost surely. -/
theorem bernstein_von_mises_tvDist_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (μ₀ θ₀ : ℝ) {v₀ v : ℝ≥0}
    (hv₀ : v₀ ≠ 0) (hv : v ≠ 0)
    {X : ℕ → Ω → ℝ} (hX : ∀ i, HasLaw (X i) (gaussianReal θ₀ v) μ)
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦
      tvDist (rescaledNormalPosterior μ₀ v₀ v n (normalSampleMean X n ω))
        (gaussianReal 0 v))
      atTop (𝓝 0) := by
  filter_upwards [slln_gaussian hX hindep] with ω hω
  let a : ℕ → ℝ := fun n ↦
    √(n : ℝ) * (normalPosteriorMean μ₀ v₀ v n (normalSampleMean X n ω) -
      normalSampleMean X n ω)
  let u : ℕ → ℝ≥0 := fun n ↦ (n : ℝ≥0) * normalPosteriorVar v₀ v n
  have ha_lim : Tendsto a atTop (𝓝 0) :=
    rescaledNormalPosterior_mean_tendsto_zero μ₀ θ₀ hv₀ hv hω
  have hu_lim : Tendsto (fun n : ℕ ↦ (u n : ℝ)) atTop (𝓝 (v : ℝ)) := by
    dsimp only [u]
    simpa [NNReal.coe_mul, NNReal.coe_natCast] using mul_normalPosteriorVar_tendsto v₀ hv
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  let p_tail : ℕ → ℝ → ℝ := fun k x ↦ gaussianPDFReal (a (k + 1)) (u (k + 1)) x
  have hu_ne (k : ℕ) : u (k + 1) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))
      (normalPosteriorVar_ne_zero hv₀ v (k + 1))
  have hscheffe := scheffe_theorem
    (p := p_tail) (q := gaussianPDFReal 0 v)
    (fun k x ↦ gaussianPDFReal_nonneg _ _ x) (gaussianPDFReal_nonneg 0 v)
    (fun k ↦ integrable_gaussianPDFReal _ _) (integrable_gaussianPDFReal 0 v)
    (fun k ↦ by
      rw [integral_gaussianPDFReal_eq_one _ (hu_ne k),
        integral_gaussianPDFReal_eq_one 0 hv])
    (ae_of_all _ fun x ↦ by
      have hcont : ContinuousAt (fun p : ℝ × ℝ ↦ (√(2 * π * p.2))⁻¹ *
          Real.exp (-(x - p.1) ^ 2 / (2 * p.2))) (0, (v : ℝ)) := by
        refine ContinuousAt.mul ?_ ?_
        · exact (Real.continuous_sqrt.continuousAt.comp (by fun_prop)).inv₀
            (Real.sqrt_ne_zero'.mpr (mul_pos (mul_pos two_pos Real.pi_pos) hv_pos))
        · exact Real.continuous_exp.continuousAt.comp
            ((ContinuousAt.neg (by fun_prop)).div (by fun_prop)
              (mul_pos two_pos hv_pos).ne')
      have hlim_pair : Tendsto (fun k : ℕ ↦ (a (k + 1), (u (k + 1) : ℝ)))
          atTop (𝓝 (0, (v : ℝ))) :=
        (ha_lim.comp (tendsto_add_atTop_nat 1)).prodMk_nhds
          (hu_lim.comp (tendsto_add_atTop_nat 1))
      simpa [Function.comp_def, p_tail, gaussianPDFReal_def] using
        hcont.tendsto.comp hlim_pair)
  have htv_tail : Tendsto (fun k : ℕ ↦
      tvDist (rescaledNormalPosterior μ₀ v₀ v (k + 1) (normalSampleMean X (k + 1) ω))
        (gaussianReal 0 v)) atTop (𝓝 0) := by
    refine hscheffe.2.congr fun k ↦ ?_
    rw [rescaledNormalPosterior_eq_gaussianReal
        μ₀ (normalSampleMean X (k + 1) ω) hv₀ v (k + 1),
      gaussianReal_of_var_ne_zero _ (hu_ne k), gaussianReal_of_var_ne_zero _ hv]
    rfl
  exact (tendsto_add_atTop_iff_nat 1).1 htv_tail

/-- **Bernstein–von Mises Theorem — Kolmogorov Distance Convergence**
(Wasserman, Theorem 11.5): the Kolmogorov distance between the rescaled posterior
`Law(√n (θ - X̄ₙ) | Xⁿ)` and `N(0, v)` converges to `0` almost surely. -/
theorem bernstein_von_mises_kolmogorov_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (μ₀ θ₀ : ℝ) {v₀ v : ℝ≥0}
    (hv₀ : v₀ ≠ 0) (hv : v ≠ 0)
    {X : ℕ → Ω → ℝ} (hX : ∀ i, HasLaw (X i) (gaussianReal θ₀ v) μ)
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦
      ProbabilityTheory.kolmogorovDist
        (rescaledNormalPosterior μ₀ v₀ v n (normalSampleMean X n ω)) (gaussianReal 0 v))
      atTop (𝓝 0) := by
  filter_upwards [bernstein_von_mises_tvDist_ae μ₀ θ₀ hv₀ hv hX hindep] with ω htv
  have hdiv2 : Tendsto (fun n : ℕ ↦
      tvDist (rescaledNormalPosterior μ₀ v₀ v n (normalSampleMean X n ω))
        (gaussianReal 0 v) / 2)
      atTop (𝓝 0) := by
    simpa using htv.div_const 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiv2
    (fun _ ↦ ProbabilityTheory.kolmogorovDist_nonneg _ _) (fun n ↦ ?_)
  rw [rescaledNormalPosterior_eq_gaussianReal μ₀ (normalSampleMean X n ω) hv₀ v n]
  exact ProbabilityTheory.kolmogorovDist_le_tvDist_div_two _ _

/-- **Bernstein–von Mises Theorem — Weak Convergence (`TendstoInDistribution`)**
(Wasserman, Theorem 11.5): almost surely under the i.i.d. data law, the rescaled posterior
`Law(√n (θ - X̄ₙ) | Xⁿ)` converges weakly to `N(0, v) = N(0, I(θ₀)⁻¹)`. -/
theorem bernstein_von_mises_weak_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (μ₀ θ₀ : ℝ) {v₀ v : ℝ≥0}
    (hv₀ : v₀ ≠ 0) (hv : v ≠ 0)
    {X : ℕ → Ω → ℝ} (hX : ∀ i, HasLaw (X i) (gaussianReal θ₀ v) μ)
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ) :
    ∀ᵐ ω ∂μ, TendstoInDistribution
      (fun (n : ℕ) (θ : ℝ) ↦ √(n : ℝ) * (θ - normalSampleMean X n ω))
      atTop (id : ℝ → ℝ)
      (fun n ↦ gaussianReal (normalPosteriorMean μ₀ v₀ v n (normalSampleMean X n ω))
        (normalPosteriorVar v₀ v n))
      (gaussianReal 0 v) := by
  filter_upwards [slln_gaussian hX hindep] with ω hω
  refine TendstoInDistribution.of_tendsto_charFun
    (fun _ ↦ by fun_prop) aemeasurable_id fun t ↦ ?_
  have ha_lim : Tendsto (fun n : ℕ ↦
      √(n : ℝ) * (normalPosteriorMean μ₀ v₀ v n (normalSampleMean X n ω) -
        normalSampleMean X n ω)) atTop (𝓝 0) :=
    rescaledNormalPosterior_mean_tendsto_zero μ₀ θ₀ hv₀ hv hω
  have hu_lim : Tendsto (fun n : ℕ ↦
      ((n : ℝ≥0) * normalPosteriorVar v₀ v n : ℝ≥0)) atTop (𝓝 v) := by
    rw [← NNReal.tendsto_coe]
    simpa [NNReal.coe_mul, NNReal.coe_natCast] using mul_normalPosteriorVar_tendsto v₀ hv
  have hcont : Continuous (fun p : ℝ × ℝ≥0 ↦
      Complex.exp ((t : ℂ) * p.1 * Complex.I - (p.2 : ℂ) * (t : ℂ) ^ 2 / 2)) := by
    fun_prop
  have hcf := (hcont.tendsto (0, v)).comp (ha_lim.prodMk_nhds hu_lim)
  have hmap (n : ℕ) :
      (gaussianReal (normalPosteriorMean μ₀ v₀ v n (normalSampleMean X n ω))
        (normalPosteriorVar v₀ v n)).map
          (fun θ : ℝ ↦ √(n : ℝ) * (θ - normalSampleMean X n ω)) =
        gaussianReal
          (√(n : ℝ) * (normalPosteriorMean μ₀ v₀ v n (normalSampleMean X n ω) -
            normalSampleMean X n ω))
          ((n : ℝ≥0) * normalPosteriorVar v₀ v n) := by
    rw [← normalPosterior_eq_gaussianReal μ₀ (normalSampleMean X n ω) hv₀ v n,
      ← rescaledNormalPosterior,
      rescaledNormalPosterior_eq_gaussianReal μ₀ (normalSampleMean X n ω) hv₀ v n]
  simpa only [Function.comp_def, Measure.map_id, hmap, charFun_gaussianReal] using hcf

/-- **Bernstein–von Mises Theorem for the Conjugate Gaussian Model**
(Wasserman, Theorem 11.5):
For i.i.d. observations `Xᵢ ~ N(θ₀, v)` (`v ≠ 0`) and prior `N(μ₀, v₀)` (`v₀ ≠ 0`),
almost surely:
1. Posterior mass outside every `ε`-ball around `θ₀` vanishes
   (`posterior_contracts_to_truth_ae`).
2. The rescaled posterior `Law(√n (θ - X̄ₙ) | Xⁿ)` converges to `N(0, v)` in KL divergence,
   total variation distance, Kolmogorov distance, and weak distribution.
3. The asymptotic posterior variance `v` equals the inverse Fisher information `(I(θ₀))⁻¹`. -/
theorem bernstein_von_mises_gaussian {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (μ₀ θ₀ : ℝ) {v₀ v : ℝ≥0}
    (hv₀ : v₀ ≠ 0) (hv : v ≠ 0)
    {X : ℕ → Ω → ℝ} (hX : ∀ i, HasLaw (X i) (gaussianReal θ₀ v) μ)
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ) :
    (∀ {ε : ℝ}, 0 < ε → ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦
      (TauCeti.normalPosterior (gaussianPDFReal μ₀ v₀) v n
        (normalSampleMean X n ω)).real {θ : ℝ | ε ≤ |θ - θ₀|}) atTop (𝓝 0)) ∧
    (∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ ↦ InformationTheory.klDiv
        (rescaledNormalPosterior μ₀ v₀ v n (normalSampleMean X n ω)) (gaussianReal 0 v))
        atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ tvDist
        (rescaledNormalPosterior μ₀ v₀ v n (normalSampleMean X n ω)) (gaussianReal 0 v))
        atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ ProbabilityTheory.kolmogorovDist
        (rescaledNormalPosterior μ₀ v₀ v n (normalSampleMean X n ω)) (gaussianReal 0 v))
        atTop (𝓝 0) ∧
      TendstoInDistribution
        (fun (n : ℕ) (θ : ℝ) ↦ √(n : ℝ) * (θ - normalSampleMean X n ω))
        atTop (id : ℝ → ℝ)
        (fun n ↦ gaussianReal (normalPosteriorMean μ₀ v₀ v n (normalSampleMean X n ω))
          (normalPosteriorVar v₀ v n))
        (gaussianReal 0 v)) ∧
    (TauCeti.fisherInformation (fun θ ↦ gaussianReal θ v)
      (fun θ x ↦ gaussianPDFReal θ v x) θ₀)⁻¹ = (v : ℝ) := by
  refine ⟨fun hε ↦ posterior_contracts_to_truth_ae μ₀ θ₀ hv₀ hv hX hindep hε, ?_,
    gaussian_fisherInformation_inv θ₀ hv⟩
  filter_upwards [bernstein_von_mises_kl_ae μ₀ θ₀ hv₀ hv hX hindep,
    bernstein_von_mises_tvDist_ae μ₀ θ₀ hv₀ hv hX hindep,
    bernstein_von_mises_kolmogorov_ae μ₀ θ₀ hv₀ hv hX hindep,
    bernstein_von_mises_weak_ae μ₀ θ₀ hv₀ hv hX hindep] with ω h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

end BernsteinVonMises

section LaplaceBernsteinVonMisesBridge

open Filter Real Set
open scoped ENNReal NNReal Topology

/-- **Laplace / Quadratic-Log-Posterior Bernstein–von Mises Bridge** (Wasserman, Section 11.4 /
Theorem 11.5):
Given a continuous prior `prior` positive at `θ₀`, consistent center `θ̂ₙ → θ₀`, and
local log-likelihood ratio `rₙ(u) → -I u² / 2` (`I > 0`) dominated by an integrable
envelope `g`, the normalized local posterior `Pₙ` converges in `L¹` density, total
variation distance, and Kolmogorov distance to `N(0, I⁻¹)`. -/
theorem laplace_bernstein_von_mises_bridge {prior : ℝ → ℝ} {θ₀ I : ℝ} (hI : 0 < I)
    (hprior_cont : ContinuousAt prior θ₀) (hprior_pos : 0 < prior θ₀)
    {θ_hat : ℕ → ℝ} (hθ_hat : Tendsto θ_hat atTop (𝓝 θ₀))
    {r : ℕ → ℝ → ℝ}
    (hr_lim : ∀ u : ℝ, Tendsto (fun n ↦ r n u) atTop (𝓝 (-I * u ^ 2 / 2)))
    (hq_meas : ∀ᶠ n : ℕ in atTop, AEMeasurable
      (fun u : ℝ ↦ prior (θ_hat n + u / √(n : ℝ)) * Real.exp (r n u)) volume)
    {g : ℝ → ℝ} (hg_int : Integrable g volume)
    (hdom : ∀ᶠ n : ℕ in atTop, ∀ u : ℝ,
      0 ≤ prior (θ_hat n + u / √(n : ℝ)) * Real.exp (r n u) ∧
        prior (θ_hat n + u / √(n : ℝ)) * Real.exp (r n u) ≤ g u) :
    let q : ℕ → ℝ → ℝ :=
      fun n u ↦ prior (θ_hat n + u / √(n : ℝ)) * Real.exp (r n u)
    let Z : ℕ → ℝ := fun n ↦ ∫ u : ℝ, q n u
    let P : ℕ → Measure ℝ := fun n ↦
      (∫⁻ u, ENNReal.ofReal (q n u))⁻¹ •
        volume.withDensity (fun u ↦ ENNReal.ofReal (q n u))
    let vI : ℝ≥0 := ⟨I⁻¹, (inv_pos.mpr hI).le⟩
    Tendsto Z atTop (𝓝 (prior θ₀ * √(2 * Real.pi / I))) ∧
      (∀ u : ℝ, Tendsto (fun n ↦ q n u / Z n) atTop (𝓝 (gaussianPDFReal 0 vI u))) ∧
      Tendsto (fun n ↦ ∫ u : ℝ, |q n u / Z n - gaussianPDFReal 0 vI u|) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ tvDist (P n) (gaussianReal 0 vI)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ProbabilityTheory.kolmogorovDist (P n) (gaussianReal 0 vI))
        atTop (𝓝 0) := by
  intro q Z P vI
  have hvI_coe : (vI : ℝ) = I⁻¹ := rfl
  have hvI_ne : vI ≠ 0 := by
    intro hzero
    have hcoe : (vI : ℝ) = 0 := congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) hzero
    rw [hvI_coe] at hcoe
    exact (inv_pos.mpr hI).ne' hcoe
  have hq_int : ∀ᶠ n in atTop, Integrable (q n) volume := by
    filter_upwards [hq_meas, hdom] with n hmn hdn
    refine hg_int.mono' hmn.aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_of_nonneg (hdn u).1]
    exact (hdn u).2
  have hq_lim (u : ℝ) :
      Tendsto (fun n ↦ q n u) atTop (𝓝 (prior θ₀ * Real.exp (-I * u ^ 2 / 2))) := by
    have hshift : Tendsto (fun n : ℕ ↦ θ_hat n + u / √(n : ℝ)) atTop (𝓝 θ₀) := by
      have hu_zero : Tendsto (fun n : ℕ ↦ u / √(n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr
            (fun n ↦ (Real.sqrt_eq_rpow (n : ℝ)).symm) |>.comp tendsto_natCast_atTop_atTop)
      simpa using hθ_hat.add hu_zero
    exact (hprior_cont.tendsto.comp hshift).mul (Real.continuous_exp.continuousAt.tendsto.comp
      (hr_lim u))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hq_meas.and hdom)
  have hZ_lim_int :
      Tendsto Z atTop (𝓝 (∫ u : ℝ, prior θ₀ * Real.exp (-I * u ^ 2 / 2))) := by
    rw [← tendsto_add_atTop_iff_nat N₀]
    refine tendsto_integral_of_dominated_convergence g
      (fun k ↦ ((hN₀ (k + N₀) (Nat.le_add_left N₀ k)).1).aestronglyMeasurable) hg_int
      (fun k ↦ ae_of_all _ fun u ↦ ?_)
      (ae_of_all _ fun u ↦ (hq_lim u).comp (tendsto_add_atTop_nat N₀))
    rw [Real.norm_of_nonneg ((hN₀ (k + N₀) (Nat.le_add_left N₀ k)).2 u).1]
    exact ((hN₀ (k + N₀) (Nat.le_add_left N₀ k)).2 u).2
  have hgauss_int :
      ∫ u : ℝ, prior θ₀ * Real.exp (-I * u ^ 2 / 2) =
        prior θ₀ * √(2 * Real.pi / I) := by
    have h_eq : (fun u : ℝ ↦ Real.exp (-I * u ^ 2 / 2)) =
        fun u ↦ √(2 * Real.pi * (vI : ℝ)) * gaussianPDFReal 0 vI u := by
      ext u
      rw [gaussianPDFReal_def]
      dsimp only
      have hsq : √(2 * Real.pi * (vI : ℝ)) ≠ 0 := by
        rw [hvI_coe]
        positivity
      have hexp : -(u - 0) ^ 2 / (2 * (vI : ℝ)) = -I * u ^ 2 / 2 := by
        rw [sub_zero, hvI_coe]
        field_simp [hI.ne']
      rw [hexp, ← mul_assoc, mul_inv_cancel₀ hsq, one_mul]
    rw [integral_const_mul, h_eq, integral_const_mul, integral_gaussianPDFReal_eq_one 0 hvI_ne,
      mul_one]
    congr 1
  have hZ_lim : Tendsto Z atTop (𝓝 (prior θ₀ * √(2 * Real.pi / I))) := by
    rwa [hgauss_int] at hZ_lim_int
  have hZ_lim_pos : 0 < prior θ₀ * √(2 * Real.pi / I) := by positivity
  have hZ_pos : ∀ᶠ n in atTop, 0 < Z n := hZ_lim.eventually (Ioi_mem_nhds hZ_lim_pos)
  have hratio_lim (u : ℝ) :
      Tendsto (fun n ↦ q n u / Z n) atTop (𝓝 (gaussianPDFReal 0 vI u)) := by
    have hdiv := (hq_lim u).div hZ_lim hZ_lim_pos.ne'
    have hval :
        prior θ₀ * Real.exp (-I * u ^ 2 / 2) / (prior θ₀ * √(2 * Real.pi / I)) =
          gaussianPDFReal 0 vI u := by
      rw [gaussianPDFReal_def]
      dsimp only
      have hpi : √(2 * Real.pi / I) = √(2 * Real.pi * (vI : ℝ)) := by
        rw [hvI_coe, div_eq_mul_inv]
      have hsq : √(2 * Real.pi * (vI : ℝ)) ≠ 0 := by
        rw [hvI_coe]
        positivity
      have hexp : -(u - 0) ^ 2 / (2 * (vI : ℝ)) = -I * u ^ 2 / 2 := by
        rw [sub_zero, hvI_coe]
        field_simp [hI.ne']
      rw [hpi, hexp]
      field_simp [hprior_pos.ne', hsq]
    rwa [hval] at hdiv
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hZ_pos.and (hq_int.and hdom))
  let p_tail : ℕ → ℝ → ℝ := fun k u ↦ q (k + N) u / Z (k + N)
  have hp_tail_0 (k : ℕ) (u : ℝ) : 0 ≤ p_tail k u :=
    div_nonneg ((hN (k + N) (Nat.le_add_left N k)).2.2 u).1
      (hN (k + N) (Nat.le_add_left N k)).1.le
  have hp_tail_int (k : ℕ) : Integrable (p_tail k) volume :=
    ((hN (k + N) (Nat.le_add_left N k)).2.1).div_const _
  have hp_tail_mass (k : ℕ) : ∫ u : ℝ, p_tail k u = ∫ u : ℝ, gaussianPDFReal 0 vI u := by
    have hZk : Z (k + N) ≠ 0 := (hN (k + N) (Nat.le_add_left N k)).1.ne'
    simp only [p_tail, integral_div]
    rw [div_self hZk, integral_gaussianPDFReal_eq_one 0 hvI_ne]
  have hscheffe := scheffe_theorem hp_tail_0 (gaussianPDFReal_nonneg 0 vI)
    hp_tail_int (integrable_gaussianPDFReal 0 vI) hp_tail_mass
    (ae_of_all _ fun u ↦ (hratio_lim u).comp (tendsto_add_atTop_nat N))
  have hL1 :
      Tendsto (fun n ↦ ∫ u : ℝ, |q n u / Z n - gaussianPDFReal 0 vI u|) atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat N]
    exact hscheffe.1
  have hP_eq : ∀ᶠ n in atTop,
      P n = volume.withDensity fun u ↦ ENNReal.ofReal (q n u / Z n) := by
    filter_upwards [hZ_pos, hq_int, hdom] with n hn hqn hdn
    have hlin : ∫⁻ u, ENNReal.ofReal (q n u) = ENNReal.ofReal (Z n) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hqn (ae_of_all _ fun u ↦ (hdn u).1)]
    have hpt (u : ℝ) : (ENNReal.ofReal (Z n))⁻¹ * ENNReal.ofReal (q n u) =
        ENNReal.ofReal (q n u / Z n) := by
      rw [← ENNReal.ofReal_inv_of_pos hn, ← ENNReal.ofReal_mul (inv_nonneg.mpr hn.le),
        div_eq_inv_mul]
    simp only [P, hlin]
    rw [← withDensity_smul' (ENNReal.ofReal (Z n))⁻¹ _
      (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hn).ne')]
    refine withDensity_congr_ae (ae_of_all _ fun u ↦ ?_)
    exact hpt u
  have hG_eq : gaussianReal 0 vI =
      volume.withDensity fun u ↦ ENNReal.ofReal (gaussianPDFReal 0 vI u) :=
    gaussianReal_of_var_ne_zero 0 hvI_ne
  have htv : Tendsto (fun n ↦ tvDist (P n) (gaussianReal 0 vI)) atTop (𝓝 0) := by
    have htv_tail : Tendsto (fun n ↦ tvDist
        (volume.withDensity fun u ↦ ENNReal.ofReal (q n u / Z n)) (gaussianReal 0 vI))
        atTop (𝓝 0) := by
      rw [← tendsto_add_atTop_iff_nat N, hG_eq]
      exact hscheffe.2
    refine htv_tail.congr' ?_
    filter_upwards [hP_eq] with n hn
    rw [hn]
  have hks : Tendsto (fun n ↦ ProbabilityTheory.kolmogorovDist (P n) (gaussianReal 0 vI))
      atTop (𝓝 0) := by
    have hdiv2 : Tendsto (fun n ↦ tvDist (P n) (gaussianReal 0 vI) / 2) atTop (𝓝 0) := by
      simpa using htv.div_const 2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiv2
      (Eventually.of_forall fun _ ↦ ProbabilityTheory.kolmogorovDist_nonneg _ _) ?_
    filter_upwards [hP_eq, hZ_pos, hq_int, hdom] with n hn hZn hqn hdn
    have hP_prob : IsProbabilityMeasure (P n) := by
      rw [hn]
      refine ⟨?_⟩
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal (hqn.div_const _)
          (ae_of_all _ fun u ↦ div_nonneg (hdn u).1 hZn.le),
        integral_div, div_self hZn.ne', ENNReal.ofReal_one]
    exact ProbabilityTheory.kolmogorovDist_le_tvDist_div_two (P n) (gaussianReal 0 vI)
  exact ⟨hZ_lim, hratio_lim, hL1, htv, hks⟩

private lemma taylor_second_order_lagrange_01
    {φ φ' φ'' : ℝ → ℝ}
    (h1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t)
    (h2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ' (φ'' t) t) :
    ∃ ξ ∈ Set.Ioo (0 : ℝ) 1, φ 1 - φ 0 - φ' 0 = 1 / 2 * φ'' ξ := by
  let F : ℝ → ℝ := fun t ↦ φ 1 - φ t - φ' t * (1 - t)
  let F' : ℝ → ℝ := fun t ↦ -φ'' t * (1 - t)
  let G : ℝ → ℝ := fun t ↦ (1 - t) ^ 2
  let G' : ℝ → ℝ := fun t ↦ -2 * (1 - t)
  have hF_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (F' t) t := fun t ht ↦ by
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self ht
    have hmul : HasDerivAt (fun s ↦ φ' s * (1 - s)) (φ'' t * (1 - t) + φ' t * (-1)) t :=
      (h2 t ht').mul ((hasDerivAt_id t).const_sub (1 : ℝ))
    have hsub := ((hasDerivAt_const t (φ 1)).sub (h1 t ht')).sub hmul
    convert hsub using 1
    dsimp only [F']
    ring
  have hG_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt G (G' t) t := fun t _ ↦ by
    have hp := ((hasDerivAt_id' t).const_sub (1 : ℝ)).pow 2
    exact hp.congr_deriv (by dsimp only [G']; norm_num)
  have hF_cont : ContinuousOn F (Set.Icc (0 : ℝ) 1) := by
    have h1c : ContinuousOn φ (Set.Icc (0 : ℝ) 1) := fun t ht ↦
      (h1 t ht).continuousAt.continuousWithinAt
    have h2c : ContinuousOn φ' (Set.Icc (0 : ℝ) 1) := fun t ht ↦
      (h2 t ht).continuousAt.continuousWithinAt
    exact (continuousOn_const.sub h1c).sub (h2c.mul (continuousOn_const.sub continuousOn_id))
  have hG_cont : ContinuousOn G (Set.Icc (0 : ℝ) 1) := by
    dsimp only [G]
    fun_prop
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope F F'
    (by norm_num : (0 : ℝ) < 1) hF_cont hF_deriv G G' hG_cont hG_deriv
  refine ⟨ξ, hξ_mem, ?_⟩
  have h1ξ : 1 - ξ ≠ 0 := sub_ne_zero.mpr hξ_mem.2.ne'
  have heq1 : ((1 - (1 : ℝ)) ^ 2 - (1 - (0 : ℝ)) ^ 2) * (-φ'' ξ * (1 - ξ)) =
      (1 - ξ) * φ'' ξ := by ring
  have heq2 : ((φ 1 - φ 1 - φ' 1 * (1 - (1 : ℝ))) -
      (φ 1 - φ 0 - φ' 0 * (1 - (0 : ℝ)))) * (-2 * (1 - ξ)) =
      2 * (1 - ξ) * (φ 1 - φ 0 - φ' 0) := by ring
  have heq : 2 * (1 - ξ) * (φ 1 - φ 0 - φ' 0) = (1 - ξ) * φ'' ξ := by
    dsimp only [F, F', G, G'] at hξ_eq
    rw [← heq1, ← heq2]
    exact hξ_eq.symm
  calc φ 1 - φ 0 - φ' 0
      = (2 * (1 - ξ))⁻¹ * (2 * (1 - ξ) * (φ 1 - φ 0 - φ' 0)) := by field_simp [h1ξ]
    _ = (2 * (1 - ξ))⁻¹ * ((1 - ξ) * φ'' ξ) := by rw [heq]
    _ = 1 / 2 * φ'' ξ := by field_simp [h1ξ]

private lemma slln_average_ae_of_hasLaw {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {P₀ : Measure α}
    {X : ℕ → Ω → α} (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (hX : ∀ i, HasLaw (X i) P₀ μ) {ψ : α → ℝ} (hψ_int : Integrable ψ P₀) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, ψ (X i ω)) / (n : ℝ))
      atTop (𝓝 (∫ a, ψ a ∂P₀)) := by
  have hXψ_int : Integrable (fun ω ↦ ψ (X 0 ω)) μ := (hX 0).integrable_comp hψ_int
  have hmean : μ[fun ω ↦ ψ (X 0 ω)] = ∫ a, ψ a ∂P₀ := by
    have hm : AEStronglyMeasurable ψ (μ.map (X 0)) := by
      rw [(hX 0).map_eq]
      exact hψ_int.aestronglyMeasurable
    rw [← integral_map (hX 0).aemeasurable hm, (hX 0).map_eq]
  let ψm : α → ℝ := hψ_int.aemeasurable.mk ψ
  have hψm_meas : Measurable ψm := hψ_int.aemeasurable.measurable_mk
  have hψ_ae : ψ =ᵐ[P₀] ψm := hψ_int.aemeasurable.ae_eq_mk
  have hqmp : ∀ i, QuasiMeasurePreserving (X i) μ P₀ := fun i ↦
    ⟨(hX i).aemeasurable, (hX i).map_eq ▸ Measure.AbsolutelyContinuous.rfl⟩
  have hXψ_ae : ∀ i, (fun ω ↦ ψ (X i ω)) =ᵐ[μ] fun ω ↦ ψm (X i ω) := fun i ↦
    (hqmp i).ae hψ_ae
  have hXψ_indep : Pairwise fun i₁ i₂ ↦
      IndepFun (fun ω ↦ ψ (X i₁ ω)) (fun ω ↦ ψ (X i₂ ω)) μ := fun i₁ i₂ hij ↦
    ((hindep hij).comp hψm_meas hψm_meas).congr (hXψ_ae i₁).symm (hXψ_ae i₂).symm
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
  have hslln := ProbabilityTheory.strong_law_ae_real (fun i ω ↦ ψ (X i ω)) hXψ_int hXψ_indep
    hXψ_ident
  simpa only [hmean] using hslln

/-- **Local-plus-Tail Laplace / Bernstein–von Mises Bridge** (Wasserman, Section 11.4 /
Theorem 11.5): weakens global envelope dominance to a local integrable envelope `g` on
`|u| ≤ δ √n` plus exponential log-likelihood decay `-c_tail * n` on `|u| > δ √n` with an
integrable nonnegative prior. Yields `L¹`, TV, Kolmogorov, and weak convergence (`BCF`) to
`N(0, I⁻¹)`. -/
theorem laplace_bernstein_von_mises_local_tail {prior : ℝ → ℝ}
    {θ₀ I : ℝ} (hI : 0 < I) (hprior_nonneg : ∀ θ : ℝ, 0 ≤ prior θ)
    (hprior_int : Integrable prior volume)
    (hprior_cont : ContinuousAt prior θ₀) (hprior_pos : 0 < prior θ₀)
    {θ_hat : ℕ → ℝ} (hθ_hat : Tendsto θ_hat atTop (𝓝 θ₀))
    {r : ℕ → ℝ → ℝ}
    (hr_lim : ∀ u : ℝ, Tendsto (fun n ↦ r n u) atTop (𝓝 (-I * u ^ 2 / 2)))
    (hq_meas : ∀ᶠ n : ℕ in atTop, AEMeasurable
      (fun u : ℝ ↦ prior (θ_hat n + u / √(n : ℝ)) * Real.exp (r n u)) volume)
    {δ : ℝ} (hδ : 0 < δ) {g : ℝ → ℝ} (hg_int : Integrable g volume)
    (hlocal_dom : ∀ᶠ (n : ℕ) in atTop, ∀ u : ℝ,
      |u| ≤ δ * √(n : ℝ) → prior (θ_hat n + u / √(n : ℝ)) * Real.exp (r n u) ≤ g u)
    {c_tail : ℝ} (hc_tail : 0 < c_tail)
    (htail_dom : ∀ᶠ (n : ℕ) in atTop, ∀ u : ℝ,
      δ * √(n : ℝ) < |u| → r n u ≤ -c_tail * (n : ℝ)) :
    let q : ℕ → ℝ → ℝ :=
      fun n u ↦ prior (θ_hat n + u / √(n : ℝ)) * Real.exp (r n u)
    let Z : ℕ → ℝ := fun n ↦ ∫ u : ℝ, q n u
    let P : ℕ → Measure ℝ := fun n ↦
      (∫⁻ u, ENNReal.ofReal (q n u))⁻¹ •
        volume.withDensity (fun u ↦ ENNReal.ofReal (q n u))
    let vI : ℝ≥0 := ⟨I⁻¹, (inv_pos.mpr hI).le⟩
    Tendsto Z atTop (𝓝 (prior θ₀ * √(2 * Real.pi / I))) ∧
      (∀ u : ℝ, Tendsto (fun n ↦ q n u / Z n) atTop (𝓝 (gaussianPDFReal 0 vI u))) ∧
      Tendsto (fun n ↦ ∫ u : ℝ, |q n u / Z n - gaussianPDFReal 0 vI u|) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ tvDist (P n) (gaussianReal 0 vI)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ProbabilityTheory.kolmogorovDist (P n) (gaussianReal 0 vI))
        atTop (𝓝 0) ∧
      (∀ h : BoundedContinuousFunction ℝ ℝ,
        Tendsto (fun n ↦ ∫ u, h u ∂(P n)) atTop (𝓝 (∫ u, h u ∂gaussianReal 0 vI))) := by
  intro q Z P vI
  have hvI_coe : (vI : ℝ) = I⁻¹ := rfl
  have hvI_ne : vI ≠ 0 := by
    intro hzero
    have hcoe : (vI : ℝ) = 0 := congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) hzero
    rw [hvI_coe] at hcoe
    exact (inv_pos.mpr hI).ne' hcoe
  let S : ℕ → Set ℝ := fun n ↦ {u : ℝ | |u| ≤ δ * √(n : ℝ)}
  have hS_meas (n : ℕ) : MeasurableSet (S n) :=
    measurableSet_le continuous_abs.measurable measurable_const
  let q_loc : ℕ → ℝ → ℝ := fun n ↦ (S n).indicator (q n)
  let q_tail : ℕ → ℝ → ℝ := fun n ↦ (S n)ᶜ.indicator (q n)
  have hq_nonneg (n : ℕ) (u : ℝ) : 0 ≤ q n u :=
    mul_nonneg (hprior_nonneg _) (Real.exp_pos _).le
  have hq_split (n : ℕ) : q n = fun u ↦ q_loc n u + q_tail n u := by
    ext u
    exact congrFun (Set.indicator_self_add_compl (S n) (q n)).symm u
  have hprior_rescaled_int (n : ℕ) (hn : 1 ≤ n) :
      Integrable (fun u : ℝ ↦ prior (θ_hat n + u / √(n : ℝ))) volume := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    exact (hprior_int.comp_add_left (θ_hat n)).comp_div (Real.sqrt_ne_zero'.mpr hn_pos)
  have hq_loc_int : ∀ᶠ n in atTop, Integrable (q_loc n) volume := by
    filter_upwards [hq_meas, hlocal_dom] with n hmn hdn
    refine hg_int.abs.mono' (hmn.aestronglyMeasurable.indicator (hS_meas n))
      (ae_of_all _ fun u ↦ ?_)
    dsimp only [q_loc]
    rw [Set.indicator_apply]
    split_ifs with hu
    · rw [Real.norm_of_nonneg (hq_nonneg n u)]
      exact (hdn u hu).trans (le_abs_self _)
    · simp only [norm_zero, abs_nonneg]
  have hq_tail_dom : ∀ᶠ n in atTop, ∀ u : ℝ,
      ‖q_tail n u‖ ≤ Real.exp (-c_tail * (n : ℝ)) * prior (θ_hat n + u / √(n : ℝ)) := by
    filter_upwards [htail_dom] with n htn u
    dsimp only [q_tail]
    rw [Set.indicator_apply]
    split_ifs with hu
    · have hu' : δ * √(n : ℝ) < |u| := lt_of_not_ge (by simpa [S] using hu)
      rw [Real.norm_of_nonneg (hq_nonneg n u)]
      calc prior (θ_hat n + u / √(n : ℝ)) * Real.exp (r n u)
          ≤ prior (θ_hat n + u / √(n : ℝ)) * Real.exp (-c_tail * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (htn u hu')) (hprior_nonneg _)
        _ = Real.exp (-c_tail * (n : ℝ)) * prior (θ_hat n + u / √(n : ℝ)) := mul_comm _ _
    · simp only [norm_zero]
      exact mul_nonneg (Real.exp_pos _).le (hprior_nonneg _)
  have hq_tail_int : ∀ᶠ n in atTop, Integrable (q_tail n) volume := by
    filter_upwards [eventually_ge_atTop 1, hq_meas, hq_tail_dom] with n hn1 hmn hdn
    exact ((hprior_rescaled_int n hn1).const_mul _).mono'
      (hmn.aestronglyMeasurable.indicator (hS_meas n).compl) (ae_of_all _ hdn)
  have hq_int : ∀ᶠ n in atTop, Integrable (q n) volume := by
    filter_upwards [hq_loc_int, hq_tail_int] with n hloc htl
    rw [hq_split n]
    exact hloc.add htl
  have hq_lim (u : ℝ) :
      Tendsto (fun n ↦ q n u) atTop (𝓝 (prior θ₀ * Real.exp (-I * u ^ 2 / 2))) := by
    have hshift : Tendsto (fun n : ℕ ↦ θ_hat n + u / √(n : ℝ)) atTop (𝓝 θ₀) := by
      have hu_zero : Tendsto (fun n : ℕ ↦ u / √(n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr
            (fun n ↦ (Real.sqrt_eq_rpow (n : ℝ)).symm) |>.comp tendsto_natCast_atTop_atTop)
      simpa using hθ_hat.add hu_zero
    exact (hprior_cont.tendsto.comp hshift).mul (Real.continuous_exp.continuousAt.tendsto.comp
      (hr_lim u))
  have hq_loc_lim (u : ℝ) :
      Tendsto (fun n ↦ q_loc n u) atTop (𝓝 (prior θ₀ * Real.exp (-I * u ^ 2 / 2))) := by
    obtain ⟨N_u, hN_u⟩ := exists_nat_ge ((|u| / δ) ^ 2)
    refine (hq_lim u).congr' ?_
    filter_upwards [eventually_ge_atTop N_u] with n hn
    have hsqrt : |u| / δ ≤ √(n : ℝ) :=
      Real.le_sqrt_of_sq_le (hN_u.trans (Nat.cast_le.mpr hn))
    have hmem : u ∈ S n := by
      dsimp only [S]
      rw [Set.mem_ofPred_eq]
      calc |u| = δ * (|u| / δ) := by field_simp [hδ.ne']
        _ ≤ δ * √(n : ℝ) := mul_le_mul_of_nonneg_left hsqrt hδ.le
    exact (Set.indicator_of_mem hmem (q n)).symm
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hq_meas.and hlocal_dom)
  have hZ_loc_lim_int :
      Tendsto (fun n ↦ ∫ u : ℝ, q_loc n u) atTop
        (𝓝 (∫ u : ℝ, prior θ₀ * Real.exp (-I * u ^ 2 / 2))) := by
    rw [← tendsto_add_atTop_iff_nat N₀]
    refine tendsto_integral_of_dominated_convergence (fun u ↦ |g u|)
      (fun k ↦ ((hN₀ (k + N₀) (Nat.le_add_left N₀ k)).1).aestronglyMeasurable.indicator
        (hS_meas (k + N₀)))
      hg_int.abs (fun k ↦ ae_of_all _ fun u ↦ ?_)
      (ae_of_all _ fun u ↦ (hq_loc_lim u).comp (tendsto_add_atTop_nat N₀))
    dsimp only [q_loc]
    rw [Set.indicator_apply]
    split_ifs with hu
    · rw [Real.norm_of_nonneg (hq_nonneg _ u)]
      exact ((hN₀ (k + N₀) (Nat.le_add_left N₀ k)).2 u hu).trans (le_abs_self _)
    · simp only [norm_zero, abs_nonneg]
  have hgauss_int :
      ∫ u : ℝ, prior θ₀ * Real.exp (-I * u ^ 2 / 2) =
        prior θ₀ * √(2 * Real.pi / I) := by
    have h_eq : (fun u : ℝ ↦ Real.exp (-I * u ^ 2 / 2)) =
        fun u ↦ √(2 * Real.pi * (vI : ℝ)) * gaussianPDFReal 0 vI u := by
      ext u
      rw [gaussianPDFReal_def]
      dsimp only
      have hsq : √(2 * Real.pi * (vI : ℝ)) ≠ 0 := by
        rw [hvI_coe]
        positivity
      have hexp : -(u - 0) ^ 2 / (2 * (vI : ℝ)) = -I * u ^ 2 / 2 := by
        rw [sub_zero, hvI_coe]
        field_simp [hI.ne']
      rw [hexp, ← mul_assoc, mul_inv_cancel₀ hsq, one_mul]
    rw [integral_const_mul, h_eq, integral_const_mul, integral_gaussianPDFReal_eq_one 0 hvI_ne,
      mul_one]
    congr 1
  have hZ_loc_lim :
      Tendsto (fun n ↦ ∫ u : ℝ, q_loc n u) atTop (𝓝 (prior θ₀ * √(2 * Real.pi / I))) := by
    rwa [hgauss_int] at hZ_loc_lim_int
  have hZ_tail_zero : Tendsto (fun n ↦ ∫ u : ℝ, q_tail n u) atTop (𝓝 0) := by
    have hbound : Tendsto
        (fun n : ℕ ↦ Real.exp (-c_tail * (n : ℝ)) * √(n : ℝ) * ∫ θ : ℝ, prior θ)
        atTop (𝓝 0) := by
      have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / 2) c_tail
        hc_tail).comp tendsto_natCast_atTop_atTop
      have hmul := ht.mul_const (∫ θ : ℝ, prior θ)
      rw [zero_mul] at hmul
      refine hmul.congr fun n ↦ ?_
      dsimp only [Function.comp_def]
      rw [Real.sqrt_eq_rpow, mul_comm (Real.exp _)]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
      (Eventually.of_forall fun n ↦ integral_nonneg fun u ↦ ?_) ?_
    · exact Set.indicator_nonneg (fun _ _ ↦ hq_nonneg n _) u
    · filter_upwards [eventually_ge_atTop 1, hq_tail_int, hq_tail_dom] with n hn1 htl hdn
      have hdom_int : Integrable
          (fun u : ℝ ↦ Real.exp (-c_tail * (n : ℝ)) * prior (θ_hat n + u / √(n : ℝ))) volume :=
        (hprior_rescaled_int n hn1).const_mul _
      have hle_int := integral_mono htl hdom_int fun u ↦ by
        exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hdn u)
      have hcalc : ∫ u : ℝ, Real.exp (-c_tail * (n : ℝ)) * prior (θ_hat n + u / √(n : ℝ)) =
          Real.exp (-c_tail * (n : ℝ)) * √(n : ℝ) * ∫ θ : ℝ, prior θ := by
        rw [integral_const_mul, Measure.integral_comp_div (fun y ↦ prior (θ_hat n + y)) √(n : ℝ),
          smul_eq_mul, abs_of_nonneg (Real.sqrt_nonneg _), integral_add_left_eq_self]
        ring
      rwa [hcalc] at hle_int
  have hZ_lim : Tendsto Z atTop (𝓝 (prior θ₀ * √(2 * Real.pi / I))) := by
    have hadd : Tendsto (fun n ↦ (∫ u : ℝ, q_loc n u) + ∫ u : ℝ, q_tail n u) atTop
        (𝓝 (prior θ₀ * √(2 * Real.pi / I) + 0)) := hZ_loc_lim.add hZ_tail_zero
    rw [add_zero] at hadd
    refine hadd.congr' ?_
    filter_upwards [hq_loc_int, hq_tail_int] with n hloc htl
    dsimp only [Z]
    rw [hq_split n]
    change (∫ u : ℝ, q_loc n u) + ∫ u : ℝ, q_tail n u = ∫ u : ℝ, q_loc n u + q_tail n u
    exact (integral_add hloc htl).symm
  have hZ_lim_pos : 0 < prior θ₀ * √(2 * Real.pi / I) := by positivity
  have hZ_pos : ∀ᶠ n in atTop, 0 < Z n := hZ_lim.eventually (Ioi_mem_nhds hZ_lim_pos)
  have hratio_lim (u : ℝ) :
      Tendsto (fun n ↦ q n u / Z n) atTop (𝓝 (gaussianPDFReal 0 vI u)) := by
    have hdiv := (hq_lim u).div hZ_lim hZ_lim_pos.ne'
    have hval :
        prior θ₀ * Real.exp (-I * u ^ 2 / 2) / (prior θ₀ * √(2 * Real.pi / I)) =
          gaussianPDFReal 0 vI u := by
      rw [gaussianPDFReal_def]
      dsimp only
      have hexp : -(u - 0) ^ 2 / (2 * (vI : ℝ)) = -I * u ^ 2 / 2 := by
        rw [sub_zero, hvI_coe]
        field_simp [hI.ne']
      have hsq_2pi : √(2 * Real.pi) ≠ 0 := by positivity
      have hsq_I : √I ≠ 0 := by positivity
      rw [hexp, hvI_coe, ← div_eq_mul_inv (2 * Real.pi) I, Real.sqrt_div (by positivity)]
      field_simp [hprior_pos.ne', hsq_2pi, hsq_I]
    rwa [hval] at hdiv
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hq_int.and hZ_pos)
  let p_tail : ℕ → ℝ → ℝ := fun k u ↦ q (k + N₁) u / Z (k + N₁)
  have hp0 : ∀ k u, 0 ≤ p_tail k u := fun k u ↦
    div_nonneg (hq_nonneg _ u) (hN₁ (k + N₁) (Nat.le_add_left N₁ k)).2.le
  have hq0 : ∀ u, 0 ≤ gaussianPDFReal 0 vI u := gaussianPDFReal_nonneg 0 vI
  have hp_int : ∀ k, Integrable (p_tail k) volume := fun k ↦
    (hN₁ (k + N₁) (Nat.le_add_left N₁ k)).1.div_const _
  have hgauss_norm_int : Integrable (gaussianPDFReal 0 vI) volume :=
    integrable_gaussianPDFReal 0 vI
  have heq : ∀ k, ∫ u, p_tail k u = ∫ u, gaussianPDFReal 0 vI u := fun k ↦ by
    have hZk : Z (k + N₁) ≠ 0 := (hN₁ (k + N₁) (Nat.le_add_left N₁ k)).2.ne'
    dsimp only [p_tail]
    rw [integral_div]
    change Z (k + N₁) / Z (k + N₁) = _
    rw [div_self hZk, integral_gaussianPDFReal_eq_one 0 hvI_ne]
  have hp_lim : ∀ᵐ u ∂volume, Tendsto (fun k ↦ p_tail k u) atTop (𝓝 (gaussianPDFReal 0 vI u)) :=
    ae_of_all _ fun u ↦ (hratio_lim u).comp (tendsto_add_atTop_nat N₁)
  obtain ⟨hL1_tail, htv_tail⟩ := scheffe_theorem hp0 hq0 hp_int hgauss_norm_int heq hp_lim
  have hL1 : Tendsto (fun n ↦ ∫ u : ℝ, |q n u / Z n - gaussianPDFReal 0 vI u|) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat N₁).mp hL1_tail
  have hP_eq : ∀ᶠ n in atTop, P n = volume.withDensity fun u ↦ ENNReal.ofReal (q n u / Z n) := by
    filter_upwards [hq_int, hZ_pos] with n hqn hZn
    have hlint : ∫⁻ u, ENNReal.ofReal (q n u) = ENNReal.ofReal (Z n) :=
      (ofReal_integral_eq_lintegral_ofReal hqn (ae_of_all _ (hq_nonneg n))).symm
    have hc_top : (ENNReal.ofReal (Z n))⁻¹ ≠ ⊤ :=
      ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hZn).ne'
    ext s _
    dsimp only [P]
    rw [hlint, smul_apply, smul_eq_mul, withDensity_apply' _ s, withDensity_apply' _ s,
      ← lintegral_const_mul' _ _ hc_top]
    refine lintegral_congr fun u ↦ ?_
    rw [← ENNReal.ofReal_inv_of_pos hZn, ← ENNReal.ofReal_mul (inv_nonneg.mpr hZn.le),
      div_eq_inv_mul]
  have htv : Tendsto (fun n ↦ tvDist (P n) (gaussianReal 0 vI)) atTop (𝓝 0) := by
    have htv' : Tendsto
        (fun k ↦ tvDist (volume.withDensity fun u ↦ ENNReal.ofReal (q (k + N₁) u / Z (k + N₁)))
          (gaussianReal 0 vI)) atTop (𝓝 0) := by
      simpa only [gaussianReal_of_var_ne_zero 0 hvI_ne, gaussianPDF_def] using htv_tail
    have htv_all : Tendsto (fun n ↦ tvDist
        (volume.withDensity fun u ↦ ENNReal.ofReal (q n u / Z n))
        (gaussianReal 0 vI)) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat N₁).mp htv'
    refine htv_all.congr' ?_
    filter_upwards [hP_eq] with n hn
    rw [hn]
  have hks : Tendsto (fun n ↦ ProbabilityTheory.kolmogorovDist (P n) (gaussianReal 0 vI))
      atTop (𝓝 0) := by
    have hdiv2 : Tendsto (fun n ↦ tvDist (P n) (gaussianReal 0 vI) / 2) atTop (𝓝 (0 / 2)) :=
      htv.div_const 2
    rw [zero_div] at hdiv2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiv2
      (Eventually.of_forall fun _ ↦ ProbabilityTheory.kolmogorovDist_nonneg _ _) ?_
    filter_upwards [hP_eq, hZ_pos, hq_int] with n hn hZn hqn
    have hP_prob : IsProbabilityMeasure (P n) := by
      rw [hn]
      refine ⟨?_⟩
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal (hqn.div_const _)
          (ae_of_all _ fun u ↦ div_nonneg (hq_nonneg n u) hZn.le),
        integral_div, div_self hZn.ne', ENNReal.ofReal_one]
    exact ProbabilityTheory.kolmogorovDist_le_tvDist_div_two (P n) (gaussianReal 0 vI)
  have hweak : ∀ h : BoundedContinuousFunction ℝ ℝ,
      Tendsto (fun n ↦ ∫ u, h u ∂(P n)) atTop (𝓝 (∫ u, h u ∂gaussianReal 0 vI)) := by
    intro h
    have hG_int : ∫ u, h u ∂gaussianReal 0 vI = ∫ u, gaussianPDFReal 0 vI u * h u := by
      rw [gaussianReal_of_var_ne_zero 0 hvI_ne, integral_withDensity_eq_integral_toReal_smul
        (measurable_gaussianPDF 0 vI) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      change (ENNReal.ofReal (gaussianPDFReal 0 vI u)).toReal • h u = _
      rw [ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 vI u), smul_eq_mul]
    have h_bdd_mul_G : Integrable (fun u ↦ gaussianPDFReal 0 vI u * h u) volume :=
      hgauss_norm_int.mul_bdd h.continuous.aestronglyMeasurable
        (ae_of_all _ fun u ↦ h.norm_coe_le_norm u)
    have hlim_zero : Tendsto (fun n ↦ (∫ u, |q n u / Z n - gaussianPDFReal 0 vI u|) * ‖h‖)
        atTop (𝓝 0) := by
      simpa only [zero_mul] using hL1.mul_const ‖h‖
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_zero
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [hP_eq, hZ_pos, hq_int] with n hn hZn hqn
    have hPn_int : ∫ u, h u ∂(P n) = ∫ u, (q n u / Z n) * h u := by
      rw [hn, integral_withDensity_eq_integral_toReal_smul₀
        (hqn.aemeasurable.div_const _).ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (div_nonneg (hq_nonneg n u) hZn.le), smul_eq_mul]
    have h_bdd_mul_P : Integrable (fun u ↦ (q n u / Z n) * h u) volume :=
      (hqn.div_const _).mul_bdd h.continuous.aestronglyMeasurable
        (ae_of_all _ fun u ↦ h.norm_coe_le_norm u)
    have h_abs_int : Integrable (fun u ↦ |q n u / Z n - gaussianPDFReal 0 vI u| * ‖h‖) volume := by
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using
        ((hqn.div_const _).sub hgauss_norm_int).norm.mul_const ‖h‖
    rw [hPn_int, hG_int, ← integral_sub h_bdd_mul_P h_bdd_mul_G]
    calc ‖∫ u, (q n u / Z n) * h u - gaussianPDFReal 0 vI u * h u‖
        ≤ ∫ u, ‖(q n u / Z n) * h u - gaussianPDFReal 0 vI u * h u‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ u, |q n u / Z n - gaussianPDFReal 0 vI u| * ‖h‖ := by
          refine integral_mono (h_bdd_mul_P.sub h_bdd_mul_G).norm h_abs_int fun u ↦ ?_
          rw [← sub_mul, Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left
            (by simpa only [Real.norm_eq_abs] using h.norm_coe_le_norm u) (abs_nonneg _)
      _ = (∫ u, |q n u / Z n - gaussianPDFReal 0 vI u|) * ‖h‖ := integral_mul_const _ _
  exact ⟨hZ_lim, hratio_lim, hL1, htv, hks, hweak⟩

/-- **Bayesian Posterior Measure from Prior Density & Product Likelihood**:
normalized Lebesgue density proportional to `θ ↦ prior θ * ∏ i ∈ range n, f θ (x i)`. -/
noncomputable def bayesPosteriorDensityMeasure {α : Type*}
    (prior : ℝ → ℝ) (f : ℝ → α → ℝ) (x : ℕ → α) (n : ℕ) : Measure ℝ :=
  let g : ℝ → ℝ := fun θ ↦ prior θ * ∏ i ∈ Finset.range n, f θ (x i)
  (∫⁻ θ, ENNReal.ofReal (g θ))⁻¹ • volume.withDensity (fun θ ↦ ENNReal.ofReal (g θ))

/-- **Exact Rescaling of the Bayesian Posterior Measure** around an arbitrary center `c`:
pushing `bayesPosteriorDensityMeasure prior f x n` forward by `θ ↦ √n * (θ - c)` yields the
normalized `withDensity` measure of the local likelihood-ratio density
`u ↦ prior (c + u / √n) * exp (∑ i ∈ range n, (log (f (c + u / √n) (x i)) - log (f c (x i))))`.
-/
theorem rescaled_bayesPosterior_eq {α : Type*}
    {prior : ℝ → ℝ} (hprior_nonneg : ∀ θ : ℝ, 0 ≤ prior θ)
    {f : ℝ → α → ℝ} (hpos : ∀ θ a, 0 < f θ a)
    (x : ℕ → α) {n : ℕ} (hn : 1 ≤ n) (c : ℝ) :
    let q : ℝ → ℝ := fun u ↦ prior (c + u / √(n : ℝ)) *
      Real.exp (∑ i ∈ Finset.range n,
        (Real.log (f (c + u / √(n : ℝ)) (x i)) - Real.log (f c (x i))))
    (bayesPosteriorDensityMeasure prior f x n).map (fun θ ↦ √(n : ℝ) * (θ - c)) =
      (∫⁻ u, ENNReal.ofReal (q u))⁻¹ •
        volume.withDensity (fun u ↦ ENNReal.ofReal (q u)) := by
  intro q
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsq_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsq_ne : √(n : ℝ) ≠ 0 := hsq_pos.ne'
  let g : ℝ → ℝ := fun θ ↦ prior θ * ∏ i ∈ Finset.range n, f θ (x i)
  let L₀ : ℝ := ∏ i ∈ Finset.range n, f c (x i)
  have hL₀_pos : 0 < L₀ := Finset.prod_pos fun _ _ ↦ hpos _ _
  let a_sc : ℝ≥0∞ := ENNReal.ofReal |√(n : ℝ)|⁻¹ * ENNReal.ofReal L₀
  have ha_ne0 : a_sc ≠ 0 := mul_ne_zero
    (ENNReal.ofReal_pos.mpr (inv_pos.mpr (abs_pos.mpr hsq_ne))).ne'
    (ENNReal.ofReal_pos.mpr hL₀_pos).ne'
  have ha_top : a_sc ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have haff_fun : (fun θ : ℝ ↦ √(n : ℝ) * (θ - c)) = fun θ ↦ -√(n : ℝ) * c + √(n : ℝ) * θ := by
    ext θ
    ring
  have haff_meas : Measurable (fun θ : ℝ ↦ -√(n : ℝ) * c + √(n : ℝ) * θ) := by fun_prop
  have hg_lik (u : ℝ) :
      g (c + u / √(n : ℝ)) = L₀ * q u := by
    dsimp only [g, q, L₀]
    rw [Real.exp_sum]
    have hprod : ∏ i ∈ Finset.range n, f (c + u / √(n : ℝ)) (x i) =
        (∏ i ∈ Finset.range n, f c (x i)) *
          ∏ i ∈ Finset.range n,
            Real.exp (Real.log (f (c + u / √(n : ℝ)) (x i)) - Real.log (f c (x i))) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Real.exp_sub, Real.exp_log (hpos _ _), Real.exp_log (hpos _ _),
        mul_div_cancel₀ _ (hpos _ _).ne']
    rw [hprod]
    ring
  have haff_dens :
      TauCeti.Probability.affineDensity (-√(n : ℝ) * c) √(n : ℝ) (fun θ ↦ ENNReal.ofReal (g θ)) =
        fun u ↦ a_sc * ENNReal.ofReal (q u) := by
    ext u
    rw [TauCeti.Probability.affineDensity_apply]
    have hshift : (u - -√(n : ℝ) * c) / √(n : ℝ) = c + u / √(n : ℝ) := by
      field_simp [hsq_ne]
      ring
    have hq_nn : 0 ≤ q u := mul_nonneg (hprior_nonneg _) (Real.exp_pos _).le
    rw [hshift, hg_lik u, ENNReal.ofReal_mul hL₀_pos.le, ← mul_assoc]
  have hmap_wd :
      (volume.withDensity (fun θ ↦ ENNReal.ofReal (g θ))).map
          (fun θ ↦ -√(n : ℝ) * c + √(n : ℝ) * θ) =
        volume.withDensity (fun u ↦ a_sc * ENNReal.ofReal (q u)) := by
    rw [TauCeti.Probability.map_affine_withDensity_volume _ hsq_ne, haff_dens]
  have hZ_eq : ∫⁻ θ, ENNReal.ofReal (g θ) = a_sc * ∫⁻ u, ENNReal.ofReal (q u) := by
    calc ∫⁻ θ, ENNReal.ofReal (g θ)
        = (volume.withDensity (fun θ ↦ ENNReal.ofReal (g θ))) Set.univ := by
          rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      _ = ((volume.withDensity (fun θ ↦ ENNReal.ofReal (g θ))).map
            (fun θ ↦ -√(n : ℝ) * c + √(n : ℝ) * θ)) Set.univ := by
          rw [Measure.map_apply haff_meas MeasurableSet.univ, Set.preimage_univ]
      _ = (volume.withDensity (fun u ↦ a_sc * ENNReal.ofReal (q u))) Set.univ := by rw [hmap_wd]
      _ = ∫⁻ u, a_sc * ENNReal.ofReal (q u) := by
          rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      _ = a_sc * ∫⁻ u, ENNReal.ofReal (q u) := lintegral_const_mul' _ _ ha_top
  rw [bayesPosteriorDensityMeasure, haff_fun,
    Measure.map_smul (∫⁻ θ, ENNReal.ofReal (g θ))⁻¹ haff_meas.aemeasurable, hmap_wd, hZ_eq]
  ext s _
  rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    withDensity_apply' _ s, withDensity_apply' _ s,
    lintegral_const_mul' _ _ ha_top,
    ENNReal.mul_inv (Or.inl ha_ne0) (Or.inl ha_top), mul_comm a_sc⁻¹,
    ← mul_assoc, mul_assoc (∫⁻ u, ENNReal.ofReal (q u))⁻¹,
    ENNReal.inv_mul_cancel ha_ne0 ha_top, mul_one]

private lemma local_taylor_logLik_of_foc {α : Type*}
    {f : ℝ → α → ℝ} {θ₀ r_ball : ℝ}
    (hdiff1 : ∀ θ ∈ Metric.ball θ₀ r_ball, ∀ a, DifferentiableAt ℝ (fun w ↦ Real.log (f w a)) θ)
    (hdiff2 : ∀ θ ∈ Metric.ball θ₀ r_ball, ∀ a,
      DifferentiableAt ℝ (deriv fun w ↦ Real.log (f w a)) θ)
    (x : ℕ → α) (n : ℕ) {c y : ℝ}
    (hc : c ∈ Metric.ball θ₀ r_ball) (hcy : c + y ∈ Metric.ball θ₀ r_ball)
    (hfoc : ∑ i ∈ Finset.range n, deriv (fun w ↦ Real.log (f w (x i))) c = 0) :
    ∃ ξ ∈ Set.Ioo (0 : ℝ) 1,
      ∑ i ∈ Finset.range n,
          (Real.log (f (c + y) (x i)) - Real.log (f c (x i))) =
        (1 / 2) * (∑ i ∈ Finset.range n,
          deriv (deriv fun w ↦ Real.log (f w (x i))) (c + ξ * y)) * y ^ 2 := by
  have hseg (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : c + t * y ∈ Metric.ball θ₀ r_ball := by
    have hconv := (convex_ball θ₀ r_ball) hc hcy (sub_nonneg.mpr ht.2) ht.1 (by ring)
    simpa only [smul_eq_mul, mul_add] using by convert hconv using 1; ring
  let φ : ℝ → ℝ := fun t ↦ ∑ i ∈ Finset.range n, Real.log (f (c + t * y) (x i))
  let φ' : ℝ → ℝ := fun t ↦
    (∑ i ∈ Finset.range n, deriv (fun w ↦ Real.log (f w (x i))) (c + t * y)) * y
  let φ'' : ℝ → ℝ := fun t ↦
    (∑ i ∈ Finset.range n, deriv (deriv fun w ↦ Real.log (f w (x i))) (c + t * y)) * y ^ 2
  have h_lin (t : ℝ) : HasDerivAt (fun s : ℝ ↦ c + s * y) y t :=
    (((hasDerivAt_id' t).mul (hasDerivAt_const t y)).congr_deriv (by ring)).const_add c
  have h1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := fun t ht ↦ by
    have ht_i (i : ℕ) (_ : i ∈ Finset.range n) :
        HasDerivAt (fun s ↦ Real.log (f (c + s * y) (x i)))
          (deriv (fun w ↦ Real.log (f w (x i))) (c + t * y) * y) t := by
      simpa only [Function.comp_def] using
        (hdiff1 (c + t * y) (hseg t ht) (x i)).hasDerivAt.comp t (h_lin t)
    simpa only [φ, φ', Finset.sum_mul] using HasDerivAt.fun_sum ht_i
  have h2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ' (φ'' t) t := fun t ht ↦ by
    have ht_i (i : ℕ) (_ : i ∈ Finset.range n) :
        HasDerivAt (fun s ↦ deriv (fun w ↦ Real.log (f w (x i))) (c + s * y))
          (deriv (deriv fun w ↦ Real.log (f w (x i))) (c + t * y) * y) t := by
      simpa only [Function.comp_def] using
        (hdiff2 (c + t * y) (hseg t ht) (x i)).hasDerivAt.comp t (h_lin t)
    have hsum := (HasDerivAt.fun_sum ht_i).mul_const y
    convert hsum using 1
    dsimp only [φ'']
    rw [← Finset.sum_mul]
    ring
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := taylor_second_order_lagrange_01 h1 h2
  refine ⟨ξ, hξ_mem, ?_⟩
  have hφ10 : φ 1 - φ 0 =
      ∑ i ∈ Finset.range n, (Real.log (f (c + y) (x i)) - Real.log (f c (x i))) := by
    dsimp only [φ]
    rw [← Finset.sum_sub_distrib]
    simp only [one_mul, zero_mul, add_zero]
  have hφ'0 : φ' 0 = 0 := by
    dsimp only [φ']
    simp only [zero_mul, add_zero, hfoc]
  rw [← hφ10]
  calc φ 1 - φ 0 = φ 1 - φ 0 - φ' 0 := by rw [hφ'0, sub_zero]
    _ = 1 / 2 * φ'' ξ := hξ_eq
    _ = (1 / 2) * (∑ i ∈ Finset.range n,
          deriv (deriv fun w ↦ Real.log (f w (x i))) (c + ξ * y)) * y ^ 2 := by
        dsimp only [φ'']
        ring

/-- **General Non-Gaussian Bernstein–von Mises Theorem from Hessian-Lipschitz** (Wasserman,
Theorem 11.5): given a continuous integrable prior positive at `θ₀`, consistent estimators `θ̂ₙ`
satisfying the first-order score equation a.s., local differentiability with integrable Hessian
(mean `-I < 0`) and integrable Hessian-Lipschitz dominance around `θ₀`, and uniform exponential
likelihood separation outside every neighborhood of `θ₀`, the rescaled posterior around `θ̂ₙ`
converges a.s. in TV, Kolmogorov distance, and weakly (`BCF`) to `N(0, I⁻¹)`. -/
theorem bernstein_von_mises_of_hessian_lipschitz_ae {Ω α : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P₀ : Measure α} {θ₀ I : ℝ} (hI : 0 < I)
    {prior : ℝ → ℝ} (hprior_nonneg : ∀ θ : ℝ, 0 ≤ prior θ)
    (hprior_int : Integrable prior volume)
    (hprior_cont : ContinuousAt prior θ₀) (hprior_pos : 0 < prior θ₀)
    {f : ℝ → α → ℝ} (hpos : ∀ θ a, 0 < f θ a) (hmeas_f : ∀ a, Measurable (fun θ ↦ f θ a))
    {X : ℕ → Ω → α} (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (hX : ∀ i, HasLaw (X i) P₀ μ)
    {θ_hat : ℕ → Ω → ℝ}
    (hθ_hat_ae : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ θ_hat n ω) atTop (𝓝 θ₀))
    (hfoc_ae : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
      ∑ i ∈ Finset.range n, deriv (fun θ ↦ Real.log (f θ (X i ω))) (θ_hat n ω) = 0)
    {r_ball : ℝ} (hr_ball : 0 < r_ball)
    (hdiff1 : ∀ θ ∈ Metric.ball θ₀ r_ball, ∀ a, DifferentiableAt ℝ (fun w ↦ Real.log (f w a)) θ)
    (hdiff2 : ∀ θ ∈ Metric.ball θ₀ r_ball, ∀ a,
      DifferentiableAt ℝ (deriv fun w ↦ Real.log (f w a)) θ)
    (hhess_int : Integrable (fun a ↦ deriv (deriv fun w ↦ Real.log (f w a)) θ₀) P₀)
    (hhess_mean : ∫ a, deriv (deriv fun w ↦ Real.log (f w a)) θ₀ ∂P₀ = -I)
    {M : α → ℝ} (hM_int : Integrable M P₀)
    (hM_lip : ∀ θ ∈ Metric.ball θ₀ r_ball, ∀ a,
      |deriv (deriv fun w ↦ Real.log (f w a)) θ -
        deriv (deriv fun w ↦ Real.log (f w a)) θ₀| ≤ M a * |θ - θ₀|)
    (hsep : ∀ ε > 0, ∃ c > 0, ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ∀ θ : ℝ, ε ≤ |θ - θ₀| →
      ∑ i ∈ Finset.range n, (Real.log (f θ (X i ω)) - Real.log (f θ₀ (X i ω))) ≤
        -c * (n : ℝ)) :
    let vI : ℝ≥0 := ⟨I⁻¹, (inv_pos.mpr hI).le⟩
    ∀ᵐ ω ∂μ,
      let P_rescaled : ℕ → Measure ℝ := fun n ↦
        (bayesPosteriorDensityMeasure prior f (fun i ↦ X i ω) n).map
          (fun θ ↦ √(n : ℝ) * (θ - θ_hat n ω))
      Tendsto (fun n ↦ tvDist (P_rescaled n) (gaussianReal 0 vI)) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ ProbabilityTheory.kolmogorovDist (P_rescaled n) (gaussianReal 0 vI))
          atTop (𝓝 0) ∧
        (∀ h : BoundedContinuousFunction ℝ ℝ,
          Tendsto (fun n ↦ ∫ u, h u ∂(P_rescaled n)) atTop (𝓝 (∫ u, h u ∂gaussianReal 0 vI))) := by
  intro vI
  obtain ⟨r_prior, hr_prior, hprior_ball⟩ := Metric.continuousAt_iff.mp hprior_cont 1 zero_lt_one
  let μ_M : ℝ := ∫ a, |M a| ∂P₀
  have hμ_M_nn : 0 ≤ μ_M := integral_nonneg fun _ ↦ abs_nonneg _
  let δ : ℝ := min (min r_ball r_prior / 4) (I / (8 * (μ_M + 1)))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have h2δ_ball : 2 * δ < r_ball := by
    have hle : δ ≤ r_ball / 4 := (min_le_left _ _).trans (div_le_div_of_nonneg_right
      (min_le_left _ _) (by norm_num))
    linarith
  have h2δ_prior : 2 * δ < r_prior := by
    have hle : δ ≤ r_prior / 4 := (min_le_left _ _).trans (div_le_div_of_nonneg_right
      (min_le_right _ _) (by norm_num))
    linarith
  have hδ_lip : (μ_M + 1) * (2 * δ) ≤ I / 4 := by
    have hle : δ ≤ I / (8 * (μ_M + 1)) := min_le_right _ _
    have hmul := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ μ_M + 1)
    have h_eq : (μ_M + 1) * (I / (8 * (μ_M + 1))) = I / 8 := by
      field_simp [(by positivity : (0 : ℝ) < μ_M + 1).ne']
    linarith
  obtain ⟨c_tail, hc_tail, hsep_ae⟩ := hsep (δ / 2) (half_pos hδ)
  have hhess_slln := slln_average_ae_of_hasLaw hindep hX hhess_int
  have hM_slln := slln_average_ae_of_hasLaw hindep hX hM_int.abs
  filter_upwards [hθ_hat_ae, hfoc_ae, hhess_slln, hM_slln, hsep_ae] with
      ω hθ_hat hfoc hhess hM_abs hsep_ω
  dsimp only
  let x : ℕ → α := fun i ↦ X i ω
  let r : ℕ → ℝ → ℝ := fun n u ↦ ∑ i ∈ Finset.range n,
    (Real.log (f (θ_hat n ω + u / √(n : ℝ)) (x i)) - Real.log (f (θ_hat n ω) (x i)))
  let g_env : ℝ → ℝ := fun u ↦ (prior θ₀ + 1) * Real.exp (-(I / 4) * u ^ 2)
  have hg_int : Integrable g_env volume :=
    (integrable_exp_neg_mul_sq (by positivity : 0 < I / 4)).const_mul _
  have hq_meas : ∀ᶠ n : ℕ in atTop, AEMeasurable
      (fun u : ℝ ↦ prior (θ_hat n ω + u / √(n : ℝ)) * Real.exp (r n u)) volume := by
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hsq_ne : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn1)).ne'
    have hpr := ((hprior_int.comp_add_left (θ_hat n ω)).comp_div hsq_ne).aemeasurable
    have hr_m : Measurable (fun u : ℝ ↦ Real.exp (r n u)) := by
      refine Real.measurable_exp.comp (Finset.measurable_sum _ fun i _ ↦ ?_)
      exact ((Real.measurable_log.comp ((hmeas_f (x i)).comp
        (measurable_const.add (measurable_id.div_const _)))).sub measurable_const)
    exact hpr.mul hr_m.aemeasurable
  have hθ_close : ∀ᶠ n : ℕ in atTop, |θ_hat n ω - θ₀| ≤ δ / 2 :=
    (hθ_hat.eventually (Metric.ball_mem_nhds θ₀ (half_pos hδ))).mono fun n hn ↦ by
      rw [Real.dist_eq] at hn
      exact hn.le
  rw [hhess_mean] at hhess
  have hhess_close : ∀ᶠ n : ℕ in atTop,
      |(∑ i ∈ Finset.range n, deriv (deriv fun w ↦ Real.log (f w (x i))) θ₀) / (n : ℝ) -
        (-I)| ≤ I / 8 :=
    (hhess.eventually (Metric.ball_mem_nhds (-I) (by positivity : 0 < I / 8))).mono fun n hn ↦ by
      rw [Real.dist_eq] at hn
      exact hn.le
  have hM_close : ∀ᶠ n : ℕ in atTop, (∑ i ∈ Finset.range n, |M (x i)|) / (n : ℝ) ≤ μ_M + 1 :=
    (hM_abs.eventually (Iio_mem_nhds (lt_add_one μ_M))).mono fun n hn ↦ hn.le
  have havg_bound : ∀ᶠ n : ℕ in atTop, ∀ z : ℝ, |z - θ₀| ≤ 2 * δ →
      (∑ i ∈ Finset.range n, deriv (deriv fun w ↦ Real.log (f w (x i))) z) / (n : ℝ) ≤ -I / 2 := by
    filter_upwards [eventually_ge_atTop 1, hhess_close, hM_close] with n hn1 hhc hMc z hz
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hz_ball : z ∈ Metric.ball θ₀ r_ball := by
      rw [Metric.mem_ball, Real.dist_eq]
      exact hz.trans_lt h2δ_ball
    have hdiff_avg :
        |(∑ i ∈ Finset.range n, deriv (deriv fun w ↦ Real.log (f w (x i))) z) / (n : ℝ) -
          (∑ i ∈ Finset.range n, deriv (deriv fun w ↦ Real.log (f w (x i))) θ₀) / (n : ℝ)| ≤
          ((∑ i ∈ Finset.range n, |M (x i)|) / (n : ℝ)) * (2 * δ) := by
      rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hn_pos, div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ hn_pos.le
      calc |∑ i ∈ Finset.range n, (deriv (deriv fun w ↦ Real.log (f w (x i))) z -
              deriv (deriv fun w ↦ Real.log (f w (x i))) θ₀)|
          ≤ ∑ i ∈ Finset.range n, |deriv (deriv fun w ↦ Real.log (f w (x i))) z -
              deriv (deriv fun w ↦ Real.log (f w (x i))) θ₀| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.range n, |M (x i)| * (2 * δ) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            exact (hM_lip z hz_ball (x i)).trans (mul_le_mul (le_abs_self _) hz
              (abs_nonneg _) (abs_nonneg _))
        _ = (∑ i ∈ Finset.range n, |M (x i)|) * (2 * δ) := (Finset.sum_mul _ _ _).symm
    have hM_mul : ((∑ i ∈ Finset.range n, |M (x i)|) / (n : ℝ)) * (2 * δ) ≤ I / 4 :=
      (mul_le_mul_of_nonneg_right hMc (by positivity)).trans hδ_lip
    have hhess_le :
        (∑ i ∈ Finset.range n, deriv (deriv fun w ↦ Real.log (f w (x i))) θ₀) / (n : ℝ) ≤
          -I + I / 8 := by
      linarith [(abs_le.mp hhc).2]
    have hdiff_le := (abs_le.mp hdiff_avg).2
    linarith
  have hlocal_dom : ∀ᶠ (n : ℕ) in atTop, ∀ u : ℝ, |u| ≤ δ * √(n : ℝ) →
      prior (θ_hat n ω + u / √(n : ℝ)) * Real.exp (r n u) ≤ g_env u := by
    filter_upwards [eventually_ge_atTop 1, hθ_close, hfoc, havg_bound] with
        n hn1 hc hfn havg u hu
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hsq_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hu_div : |u / √(n : ℝ)| ≤ δ := by
      rw [abs_div, abs_of_pos hsq_pos, div_le_iff₀ hsq_pos]
      exact hu
    have hdist_u : |θ_hat n ω + u / √(n : ℝ) - θ₀| ≤ 2 * δ := by
      calc |θ_hat n ω + u / √(n : ℝ) - θ₀|
          = |(θ_hat n ω - θ₀) + u / √(n : ℝ)| := by ring_nf
        _ ≤ |θ_hat n ω - θ₀| + |u / √(n : ℝ)| := abs_add_le _ _
        _ ≤ δ / 2 + δ := add_le_add hc hu_div
        _ ≤ 2 * δ := by linarith
    have hc_ball : θ_hat n ω ∈ Metric.ball θ₀ r_ball := by
      rw [Metric.mem_ball, Real.dist_eq]
      linarith [hc.trans (by linarith : δ / 2 ≤ 2 * δ), h2δ_ball]
    have hcy_ball : θ_hat n ω + u / √(n : ℝ) ∈ Metric.ball θ₀ r_ball := by
      rw [Metric.mem_ball, Real.dist_eq]
      exact hdist_u.trans_lt h2δ_ball
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := local_taylor_logLik_of_foc hdiff1 hdiff2 x n hc_ball
      hcy_ball hfn
    have hdist_ξ : |θ_hat n ω + ξ * (u / √(n : ℝ)) - θ₀| ≤ 2 * δ := by
      calc |θ_hat n ω + ξ * (u / √(n : ℝ)) - θ₀|
          = |(θ_hat n ω - θ₀) + ξ * (u / √(n : ℝ))| := by ring_nf
        _ ≤ |θ_hat n ω - θ₀| + |ξ * (u / √(n : ℝ))| := abs_add_le _ _
        _ = |θ_hat n ω - θ₀| + ξ * |u / √(n : ℝ)| := by
            rw [abs_mul, abs_of_nonneg hξ_mem.1.le]
        _ ≤ δ / 2 + 1 * δ := add_le_add hc (mul_le_mul hξ_mem.2.le hu_div (abs_nonneg _)
            zero_le_one)
        _ ≤ 2 * δ := by linarith
    have havg_ξ := havg _ hdist_ξ
    have hr_le : r n u ≤ -(I / 4) * u ^ 2 := by
      have hr_eq : r n u = (1 / 2) *
          ((∑ i ∈ Finset.range n, deriv (deriv fun w ↦ Real.log (f w (x i)))
            (θ_hat n ω + ξ * (u / √(n : ℝ)))) / (n : ℝ)) * u ^ 2 := by
        dsimp only [r]
        rw [hξ_eq]
        have hsqn : √(n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
        field_simp [hn_pos.ne', hsq_pos.ne']
        rw [hsqn]
        ring
      rw [hr_eq]
      have hmul_le : (1 / 2) * ((∑ i ∈ Finset.range n,
            deriv (deriv fun w ↦ Real.log (f w (x i)))
              (θ_hat n ω + ξ * (u / √(n : ℝ)))) / (n : ℝ)) ≤ -(I / 4) := by
        linarith
      exact mul_le_mul_of_nonneg_right hmul_le (sq_nonneg u)
    have hprior_le : prior (θ_hat n ω + u / √(n : ℝ)) ≤ prior θ₀ + 1 := by
      have hp_dist := hprior_ball (hdist_u.trans_lt h2δ_prior)
      rw [Real.dist_eq] at hp_dist
      linarith [(abs_lt.mp hp_dist).2]
    dsimp only [g_env]
    exact mul_le_mul hprior_le (Real.exp_le_exp.mpr hr_le) (Real.exp_pos _).le (by positivity)
  have htail_dom : ∀ᶠ (n : ℕ) in atTop, ∀ u : ℝ, δ * √(n : ℝ) < |u| →
      r n u ≤ -c_tail * (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 1, hθ_close, hfoc, havg_bound, hsep_ω] with
        n hn1 hc hfn havg hsn u hu
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hsq_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hc_ball : θ_hat n ω ∈ Metric.ball θ₀ r_ball := by
      rw [Metric.mem_ball, Real.dist_eq]
      linarith [hc.trans (by linarith : δ / 2 ≤ 2 * δ), h2δ_ball]
    have h0_ball : θ₀ ∈ Metric.ball θ₀ r_ball := Metric.mem_ball_self hr_ball
    have hcy_0 : θ_hat n ω + (θ₀ - θ_hat n ω) = θ₀ := by ring
    have hcy_0_ball : θ_hat n ω + (θ₀ - θ_hat n ω) ∈ Metric.ball θ₀ r_ball := by
      rwa [hcy_0]
    obtain ⟨ξ₀, hξ₀_mem, hξ₀_eq⟩ := local_taylor_logLik_of_foc hdiff1 hdiff2 x n hc_ball
      hcy_0_ball hfn
    have hdist_ξ₀ : |θ_hat n ω + ξ₀ * (θ₀ - θ_hat n ω) - θ₀| ≤ 2 * δ := by
      have heq : θ_hat n ω + ξ₀ * (θ₀ - θ_hat n ω) - θ₀ = (1 - ξ₀) * (θ_hat n ω - θ₀) := by ring
      rw [heq, abs_mul, abs_of_nonneg (sub_nonneg.mpr hξ₀_mem.2.le)]
      calc (1 - ξ₀) * |θ_hat n ω - θ₀| ≤ 1 * (δ / 2) :=
            mul_le_mul (by linarith [hξ₀_mem.1]) hc (abs_nonneg _) zero_le_one
        _ ≤ 2 * δ := by linarith
    have havg_ξ₀ := havg _ hdist_ξ₀
    have h0_le : ∑ i ∈ Finset.range n,
        (Real.log (f θ₀ (x i)) - Real.log (f (θ_hat n ω) (x i))) ≤ 0 := by
      have heq : ∑ i ∈ Finset.range n, (Real.log (f θ₀ (x i)) - Real.log (f (θ_hat n ω) (x i))) =
          ((1 / 2) * (n : ℝ) * (θ₀ - θ_hat n ω) ^ 2) *
            ((∑ i ∈ Finset.range n, deriv (deriv fun w ↦ Real.log (f w (x i)))
              (θ_hat n ω + ξ₀ * (θ₀ - θ_hat n ω))) / (n : ℝ)) := by
        rw [hcy_0] at hξ₀_eq
        rw [hξ₀_eq]
        field_simp [hn_pos.ne']
      rw [heq]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (havg_ξ₀.trans (by linarith))
    have hsep_u : δ / 2 ≤ |θ_hat n ω + u / √(n : ℝ) - θ₀| := by
      have hu_div : δ < |u / √(n : ℝ)| := by
        rw [abs_div, abs_of_pos hsq_pos, lt_div_iff₀ hsq_pos]
        exact hu
      have htri := abs_sub_abs_le_abs_sub (u / √(n : ℝ)) (θ₀ - θ_hat n ω)
      have heq : u / √(n : ℝ) - (θ₀ - θ_hat n ω) = θ_hat n ω + u / √(n : ℝ) - θ₀ := by ring
      rw [heq] at htri
      linarith [abs_sub_comm θ₀ (θ_hat n ω)]
    have hr_sep := hsn (θ_hat n ω + u / √(n : ℝ)) hsep_u
    have hr_split : r n u =
        (∑ i ∈ Finset.range n,
          (Real.log (f (θ_hat n ω + u / √(n : ℝ)) (x i)) - Real.log (f θ₀ (x i)))) +
        (∑ i ∈ Finset.range n,
          (Real.log (f θ₀ (x i)) - Real.log (f (θ_hat n ω) (x i)))) := by
      dsimp only [r]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    linarith
  have hr_lim (u : ℝ) : Tendsto (fun n ↦ r n u) atTop (𝓝 (-I * u ^ 2 / 2)) := by
    obtain ⟨N_u, hN_u⟩ := exists_nat_ge ((|u| / δ) ^ 2)
    have hbound_lim : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * u ^ 2 * (
        |(∑ i ∈ Finset.range n, deriv (deriv fun w ↦ Real.log (f w (x i))) θ₀) / (n : ℝ) -
          (-I)| +
        ((∑ i ∈ Finset.range n, |M (x i)|) / (n : ℝ)) *
          (|θ_hat n ω - θ₀| + |u| / √(n : ℝ)))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦
          |(∑ i ∈ Finset.range n, deriv (deriv fun w ↦ Real.log (f w (x i))) θ₀) / (n : ℝ) -
            (-I)|) atTop (𝓝 0) := by
        simpa only [Real.norm_eq_abs] using tendsto_iff_norm_sub_tendsto_zero.mp hhess
      have h2 : Tendsto (fun n : ℕ ↦ |θ_hat n ω - θ₀|) atTop (𝓝 0) := by
        simpa only [Real.norm_eq_abs] using tendsto_iff_norm_sub_tendsto_zero.mp hθ_hat
      have h3 : Tendsto (fun n : ℕ ↦ |u| / √(n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr
            (fun n ↦ (Real.sqrt_eq_rpow (n : ℝ)).symm) |>.comp tendsto_natCast_atTop_atTop)
      have hprod := hM_abs.mul (h2.add h3)
      rw [add_zero, mul_zero] at hprod
      have hsum := h1.add hprod
      rw [add_zero] at hsum
      simpa only [mul_zero] using (tendsto_const_nhds (x := (1 / 2 : ℝ) * u ^ 2)).mul hsum
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_lim
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [eventually_ge_atTop (max 1 N_u), hθ_close, hfoc] with n hn hc hfn
    have hn1 : 1 ≤ n := (le_max_left 1 N_u).trans hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hsq_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hsqrt_le : |u| / δ ≤ √(n : ℝ) :=
      Real.le_sqrt_of_sq_le (hN_u.trans (Nat.cast_le.mpr ((le_max_right 1 N_u).trans hn)))
    have hu_div : |u / √(n : ℝ)| ≤ δ := by
      rw [abs_div, abs_of_pos hsq_pos, div_le_iff₀ hsq_pos]
      calc |u| = δ * (|u| / δ) := by field_simp [hδ.ne']
        _ ≤ δ * √(n : ℝ) := mul_le_mul_of_nonneg_left hsqrt_le hδ.le
    have hdist_u : |θ_hat n ω + u / √(n : ℝ) - θ₀| ≤ 2 * δ := by
      calc |θ_hat n ω + u / √(n : ℝ) - θ₀|
          = |(θ_hat n ω - θ₀) + u / √(n : ℝ)| := by ring_nf
        _ ≤ |θ_hat n ω - θ₀| + |u / √(n : ℝ)| := abs_add_le _ _
        _ ≤ δ / 2 + δ := add_le_add hc hu_div
        _ ≤ 2 * δ := by linarith
    have hc_ball : θ_hat n ω ∈ Metric.ball θ₀ r_ball := by
      rw [Metric.mem_ball, Real.dist_eq]
      linarith [hc.trans (by linarith : δ / 2 ≤ 2 * δ), h2δ_ball]
    have hcy_ball : θ_hat n ω + u / √(n : ℝ) ∈ Metric.ball θ₀ r_ball := by
      rw [Metric.mem_ball, Real.dist_eq]
      exact hdist_u.trans_lt h2δ_ball
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := local_taylor_logLik_of_foc hdiff1 hdiff2 x n hc_ball
      hcy_ball hfn
    have hdist_ξ : |θ_hat n ω + ξ * (u / √(n : ℝ)) - θ₀| ≤ 2 * δ := by
      calc |θ_hat n ω + ξ * (u / √(n : ℝ)) - θ₀|
          = |(θ_hat n ω - θ₀) + ξ * (u / √(n : ℝ))| := by ring_nf
        _ ≤ |θ_hat n ω - θ₀| + |ξ * (u / √(n : ℝ))| := abs_add_le _ _
        _ = |θ_hat n ω - θ₀| + ξ * |u / √(n : ℝ)| := by
            rw [abs_mul, abs_of_nonneg hξ_mem.1.le]
        _ ≤ δ / 2 + 1 * δ := add_le_add hc (mul_le_mul hξ_mem.2.le hu_div (abs_nonneg _)
            zero_le_one)
        _ ≤ 2 * δ := by linarith
    have hz_ball : θ_hat n ω + ξ * (u / √(n : ℝ)) ∈ Metric.ball θ₀ r_ball := by
      rw [Metric.mem_ball, Real.dist_eq]
      exact hdist_ξ.trans_lt h2δ_ball
    have hr_eq : r n u = (1 / 2) *
        ((∑ i ∈ Finset.range n, deriv (deriv fun w ↦ Real.log (f w (x i)))
          (θ_hat n ω + ξ * (u / √(n : ℝ)))) / (n : ℝ)) * u ^ 2 := by
      dsimp only [r]
      rw [hξ_eq]
      have hsqn : √(n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
      field_simp [hn_pos.ne', hsq_pos.ne']
      rw [hsqn]
      ring
    have h_avg_sub :
        |(∑ i ∈ Finset.range n, deriv (deriv fun w ↦ Real.log (f w (x i)))
            (θ_hat n ω + ξ * (u / √(n : ℝ)))) / (n : ℝ) - (-I)| ≤
          |(∑ i ∈ Finset.range n, deriv (deriv fun w ↦ Real.log (f w (x i))) θ₀) / (n : ℝ) -
            (-I)| +
          ((∑ i ∈ Finset.range n, |M (x i)|) / (n : ℝ)) *
            (|θ_hat n ω - θ₀| + |u| / √(n : ℝ)) := by
      let A := (∑ i ∈ Finset.range n, deriv (deriv fun w ↦ Real.log (f w (x i)))
        (θ_hat n ω + ξ * (u / √(n : ℝ)))) / (n : ℝ)
      let B := (∑ i ∈ Finset.range n, deriv (deriv fun w ↦ Real.log (f w (x i))) θ₀) / (n : ℝ)
      have hA_B : |A - B| ≤ ((∑ i ∈ Finset.range n, |M (x i)|) / (n : ℝ)) *
          (|θ_hat n ω - θ₀| + |u| / √(n : ℝ)) := by
        dsimp only [A, B]
        rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hn_pos, div_mul_eq_mul_div]
        refine div_le_div_of_nonneg_right ?_ hn_pos.le
        have hpt_bd : |θ_hat n ω + ξ * (u / √(n : ℝ)) - θ₀| ≤
            |θ_hat n ω - θ₀| + |u| / √(n : ℝ) := by
          calc |θ_hat n ω + ξ * (u / √(n : ℝ)) - θ₀|
              = |(θ_hat n ω - θ₀) + ξ * (u / √(n : ℝ))| := by ring_nf
            _ ≤ |θ_hat n ω - θ₀| + |ξ * (u / √(n : ℝ))| := abs_add_le _ _
            _ = |θ_hat n ω - θ₀| + ξ * (|u| / √(n : ℝ)) := by
                rw [abs_mul, abs_of_nonneg hξ_mem.1.le, abs_div, abs_of_pos hsq_pos]
            _ ≤ |θ_hat n ω - θ₀| + 1 * (|u| / √(n : ℝ)) := by gcongr; exact hξ_mem.2.le
            _ = |θ_hat n ω - θ₀| + |u| / √(n : ℝ) := by ring
        calc |∑ i ∈ Finset.range n,
                (deriv (deriv fun w ↦ Real.log (f w (x i))) (θ_hat n ω + ξ * (u / √(n : ℝ))) -
                  deriv (deriv fun w ↦ Real.log (f w (x i))) θ₀)|
            ≤ ∑ i ∈ Finset.range n,
                |deriv (deriv fun w ↦ Real.log (f w (x i))) (θ_hat n ω + ξ * (u / √(n : ℝ))) -
                  deriv (deriv fun w ↦ Real.log (f w (x i))) θ₀| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i ∈ Finset.range n, |M (x i)| * (|θ_hat n ω - θ₀| + |u| / √(n : ℝ)) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              exact (hM_lip _ hz_ball (x i)).trans (mul_le_mul (le_abs_self _) hpt_bd
                (abs_nonneg _) (abs_nonneg _))
          _ = (∑ i ∈ Finset.range n, |M (x i)|) * (|θ_hat n ω - θ₀| + |u| / √(n : ℝ)) :=
              (Finset.sum_mul _ _ _).symm
      calc |A - (-I)| = |(B - (-I)) + (A - B)| := by ring_nf
        _ ≤ |B - (-I)| + |A - B| := abs_add_le _ _
        _ ≤ |B - (-I)| + ((∑ i ∈ Finset.range n, |M (x i)|) / (n : ℝ)) *
              (|θ_hat n ω - θ₀| + |u| / √(n : ℝ)) := add_le_add le_rfl hA_B
    rw [Real.norm_eq_abs, hr_eq,
      show -I * u ^ 2 / 2 = (1 / 2) * (-I) * u ^ 2 by ring,
      show (1 / 2) * ((∑ i ∈ Finset.range n, deriv (deriv fun w ↦ Real.log (f w (x i)))
          (θ_hat n ω + ξ * (u / √(n : ℝ)))) / (n : ℝ)) * u ^ 2 - (1 / 2) * (-I) * u ^ 2 =
        (1 / 2) * u ^ 2 * ((∑ i ∈ Finset.range n, deriv (deriv fun w ↦ Real.log (f w (x i)))
          (θ_hat n ω + ξ * (u / √(n : ℝ)))) / (n : ℝ) - (-I)) by ring,
      abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2) * u ^ 2)]
    exact mul_le_mul_of_nonneg_left h_avg_sub (by positivity)
  have hbridge := laplace_bernstein_von_mises_local_tail hI hprior_nonneg hprior_int hprior_cont
    hprior_pos hθ_hat hr_lim hq_meas hδ hg_int hlocal_dom hc_tail htail_dom
  have hev_eq : ∀ᶠ n in atTop,
      (bayesPosteriorDensityMeasure prior f (fun i ↦ X i ω) n).map
          (fun θ ↦ √(n : ℝ) * (θ - θ_hat n ω)) =
        (∫⁻ u, ENNReal.ofReal (prior (θ_hat n ω + u / √(n : ℝ)) * Real.exp (r n u)))⁻¹ •
          volume.withDensity
            (fun u ↦ ENNReal.ofReal (prior (θ_hat n ω + u / √(n : ℝ)) * Real.exp (r n u))) := by
    filter_upwards [eventually_ge_atTop 1] with n hn1
    exact rescaled_bayesPosterior_eq hprior_nonneg hpos (fun i ↦ X i ω) hn1 (θ_hat n ω)
  refine ⟨?_, ?_, ?_⟩
  · exact hbridge.2.2.2.1.congr' (hev_eq.mono fun _ hn ↦ congrArg (fun ν ↦ tvDist ν _) hn.symm)
  · exact hbridge.2.2.2.2.1.congr'
      (hev_eq.mono fun _ hn ↦ congrArg (fun ν ↦ ProbabilityTheory.kolmogorovDist ν _) hn.symm)
  · intro h
    exact (hbridge.2.2.2.2.2 h).congr'
      (hev_eq.mono fun _ hn ↦ congrArg (fun ν ↦ ∫ u, h u ∂ν) hn.symm)

/-- **General Non-Gaussian Bernstein–von Mises Theorem from MLE & Third-Derivative Bounds**
(Wasserman, Theorem 11.5): derives both the score first-order condition and local
Hessian-Lipschitz dominance from MLE optimality and uniform third-derivative bounds on a ball
around `θ₀`, concluding a.s. TV, Kolmogorov, and weak (`BCF`) posterior convergence to
`N(0, I⁻¹)`. -/
theorem bernstein_von_mises_of_third_deriv_ae {Ω α : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P₀ : Measure α} {θ₀ I : ℝ} (hI : 0 < I)
    {prior : ℝ → ℝ} (hprior_nonneg : ∀ θ : ℝ, 0 ≤ prior θ)
    (hprior_int : Integrable prior volume)
    (hprior_cont : ContinuousAt prior θ₀) (hprior_pos : 0 < prior θ₀)
    {f : ℝ → α → ℝ} (hpos : ∀ θ a, 0 < f θ a) (hmeas_f : ∀ a, Measurable (fun θ ↦ f θ a))
    {X : ℕ → Ω → α} (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (hX : ∀ i, HasLaw (X i) P₀ μ)
    {θ_hat : ℕ → Ω → ℝ}
    (hθ_hat_ae : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ θ_hat n ω) atTop (𝓝 θ₀))
    (hmax_ae : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ∀ θ : ℝ,
      ∏ i ∈ Finset.range n, f θ (X i ω) ≤ ∏ i ∈ Finset.range n, f (θ_hat n ω) (X i ω))
    {r_ball : ℝ} (hr_ball : 0 < r_ball)
    (hdiff1 : ∀ θ ∈ Metric.ball θ₀ r_ball, ∀ a, DifferentiableAt ℝ (fun w ↦ Real.log (f w a)) θ)
    (hdiff2 : ∀ θ ∈ Metric.ball θ₀ r_ball, ∀ a,
      DifferentiableAt ℝ (deriv fun w ↦ Real.log (f w a)) θ)
    (hdiff3 : ∀ θ ∈ Metric.ball θ₀ r_ball, ∀ a,
      DifferentiableAt ℝ (deriv (deriv fun w ↦ Real.log (f w a))) θ)
    (hhess_int : Integrable (fun a ↦ deriv (deriv fun w ↦ Real.log (f w a)) θ₀) P₀)
    (hhess_mean : ∫ a, deriv (deriv fun w ↦ Real.log (f w a)) θ₀ ∂P₀ = -I)
    {M : α → ℝ} (hM_int : Integrable M P₀)
    (hd3 : ∀ θ ∈ Metric.ball θ₀ r_ball, ∀ a,
      |deriv (deriv (deriv fun w ↦ Real.log (f w a))) θ| ≤ M a)
    (hsep : ∀ ε > 0, ∃ c > 0, ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ∀ θ : ℝ, ε ≤ |θ - θ₀| →
      ∑ i ∈ Finset.range n, (Real.log (f θ (X i ω)) - Real.log (f θ₀ (X i ω))) ≤
        -c * (n : ℝ)) :
    let vI : ℝ≥0 := ⟨I⁻¹, (inv_pos.mpr hI).le⟩
    ∀ᵐ ω ∂μ,
      let P_rescaled : ℕ → Measure ℝ := fun n ↦
        (bayesPosteriorDensityMeasure prior f (fun i ↦ X i ω) n).map
          (fun θ ↦ √(n : ℝ) * (θ - θ_hat n ω))
      Tendsto (fun n ↦ tvDist (P_rescaled n) (gaussianReal 0 vI)) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ ProbabilityTheory.kolmogorovDist (P_rescaled n) (gaussianReal 0 vI))
          atTop (𝓝 0) ∧
        (∀ h : BoundedContinuousFunction ℝ ℝ,
          Tendsto (fun n ↦ ∫ u, h u ∂(P_rescaled n)) atTop (𝓝 (∫ u, h u ∂gaussianReal 0 vI))) := by
  have hfoc_ae : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
      ∑ i ∈ Finset.range n, deriv (fun θ ↦ Real.log (f θ (X i ω))) (θ_hat n ω) = 0 := by
    filter_upwards [hθ_hat_ae, hmax_ae] with ω hθ_hat hmax
    filter_upwards [hθ_hat.eventually (Metric.ball_mem_nhds θ₀ hr_ball), hmax] with n hball hmax_n
    let φ : ℝ → ℝ := fun θ ↦ ∑ i ∈ Finset.range n, Real.log (f θ (X i ω))
    have hloc_max : IsLocalMax φ (θ_hat n ω) := by
      refine Filter.Eventually.of_forall fun θ ↦ ?_
      dsimp only [φ]
      rw [← Real.log_prod (fun i _ ↦ (hpos θ (X i ω)).ne'),
        ← Real.log_prod (fun i _ ↦ (hpos (θ_hat n ω) (X i ω)).ne')]
      exact Real.log_le_log (Finset.prod_pos fun i _ ↦ hpos θ (X i ω)) (hmax_n θ)
    have hderiv : HasDerivAt φ
        (∑ i ∈ Finset.range n, deriv (fun θ ↦ Real.log (f θ (X i ω))) (θ_hat n ω))
        (θ_hat n ω) :=
      HasDerivAt.fun_sum fun i _ ↦ (hdiff1 (θ_hat n ω) hball (X i ω)).hasDerivAt
    exact hderiv.deriv.symm.trans hloc_max.deriv_eq_zero
  have hM_lip : ∀ θ ∈ Metric.ball θ₀ r_ball, ∀ a,
      |deriv (deriv fun w ↦ Real.log (f w a)) θ -
        deriv (deriv fun w ↦ Real.log (f w a)) θ₀| ≤ M a * |θ - θ₀| := by
    intro θ hθ a
    have hmvt := (convex_ball θ₀ r_ball).norm_image_sub_le_of_norm_deriv_le
      (f := fun w ↦ deriv (deriv fun u ↦ Real.log (f u a)) w)
      (fun w hw ↦ hdiff3 w hw a)
      (fun w hw ↦ by simpa only [Real.norm_eq_abs] using hd3 w hw a)
      (Metric.mem_ball_self hr_ball) hθ
    simpa only [Real.norm_eq_abs] using hmvt
  exact bernstein_von_mises_of_hessian_lipschitz_ae hI hprior_nonneg hprior_int hprior_cont
    hprior_pos hpos hmeas_f hindep hX hθ_hat_ae hfoc_ae hr_ball hdiff1 hdiff2 hhess_int
    hhess_mean hM_int hM_lip hsep

end LaplaceBernsteinVonMisesBridge

end AllOfStatistics.Ch11
