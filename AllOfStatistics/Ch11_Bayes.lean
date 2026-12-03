/-
Copyright (c) 2026 All of Statistics Formalization Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: All of Statistics Formalization Contributors
-/
module

public import Mathlib.Probability.Kernel.Posterior
public import TauCeti.Statistics.Experiments.Risk
public import TauCeti.Statistics.Decision.Criteria
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Chapter 11: Bayesian Inference

Formalization of foundational Bayesian inference from Chapter 11 (and Def. 12.6 / Thm. 12.8)
of Larry Wasserman's *All of Statistics*:
- Posterior mean `posteriorMean P π x = ∫ θ, θ ∂((P†π) x)` and its measurability
- Excess squared-error Bayes risk identity (Pythagorean decomposition under the posterior)
- Optimality of the posterior mean under squared-error loss (`integral_risk_posteriorMean_le` and
  `posteriorMean_isBayesRule`), plus `(P ∘ₘ π)`-a.e. uniqueness among squared-integrable rules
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

end AllOfStatistics.Ch11
