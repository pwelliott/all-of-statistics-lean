/-
Copyright (c) 2026 All of Statistics Formalization Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: All of Statistics Formalization Contributors
-/
module

public import AllOfStatistics.Ch02_RandomVariables
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.CondVar
public import Mathlib.Probability.Moments.Basic
public import TauCeti.Analysis.Convex.FiniteMean
public import TauCeti.Probability.Moments.Covariance
public import TauCeti.Statistics.Experiments.Density

import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.MGFAnalytic
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.Probability.Moments.CondVar
import TauCeti.Probability.Moments.Determinacy
import TauCeti.Probability.Moments.SampleMean

/-!
# Chapter 3: Expectation

Formalization of foundational results on expectation, variance, covariance, correlation,
sample mean and sample variance, conditional expectation, conditional variance, moment
generating functions, and covariance matrices from Chapter 3 of Larry Wasserman's
*All of Statistics: A Concise Course in Statistical Inference*.

## Main definitions

* `AllOfStatistics.Ch03.correlation`: Pearson correlation
  `cov[X, Y; μ] / √(Var[X; μ] * Var[Y; μ])`.
* `AllOfStatistics.Ch03.sampleVariance`: Bessel-corrected sample variance
  `(|κ| - 1)⁻¹ * ∑ i, (x i - x̄)²` using `TauCeti.finiteMean ℝ x`.

## Main results

* **LOTUS & Linearity** (Theorems 3.6, 3.11, 3.13): `lotus_pushforward`, `lotus_hasDensity`,
  `lotus_hasDensity_mul`, `expectation_indicator`, `expectation_affine`,
  `expectation_finset_sum`, `expectation_mul_of_indepFun`,
  `expectation_finset_prod_of_iIndepFun`, `expectation_prod_of_iIndepFun`.
* **Variance, Covariance & Correlation** (Theorems 3.15, 3.19, 3.20): `variance_eq_sub_sq`,
  `variance_affine`, `covariance_eq_sub`, `covariance_eq_zero_of_indepFun`, `variance_add`,
  `variance_finset_sum_of_indep`, `abs_covariance_le_sqrt_mul`, `abs_correlation_le_one`.
* **Sample Mean & Sample Variance** (Theorem 3.17): `integral_sampleMean_pi`,
  `variance_sampleMean_pi`, `integral_sampleVariance_pi`.
* **Conditional Expectation & Variance** (Theorems 3.24, 3.27):
  `law_of_iterated_expectations`, `condExp_condExp_tower`, `law_of_total_variance`,
  `conditional_law_of_total_variance`.
* **MGF & Multivariate Covariance** (Lemma 3.31 & §3.4): `mgf_affine`, `mgf_add_of_indepFun`,
  `mgf_finset_sum_of_iIndepFun`, `mgf_finset_sum_of_identDistrib`, `posSemidef_covMatrix_map`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal ProbabilityTheory Topology

namespace AllOfStatistics.Ch03

section LOTUSAndLinearity

/-- **Law of the Unconscious Statistician (Pushforward Form)** (Wasserman, Theorem 3.6):
For a random variable `X` and `g` a.e. strongly measurable under `μ.map X`,
`𝔼[g(X)] = ∫ g d(μ.map X)`. -/
theorem lotus_pushforward {Ω E F : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure Ω} {X : Ω → E} {g : E → F}
    (hX : AEMeasurable X μ) (hg : AEStronglyMeasurable g (μ.map X)) :
    ∫ ω, g (X ω) ∂μ = ∫ x, g x ∂(μ.map X) :=
  (integral_map hX hg).symm

/-- **Law of the Unconscious Statistician (Density Form)** (Wasserman, Theorem 3.6):
If the law `μ.map X` has density `f` with respect to `ν`, and `g` is a.e. strongly measurable
under `μ.map X`, then `𝔼[g(X)] = ∫ x, f x • g x ∂ν`. -/
theorem lotus_hasDensity {Ω E F : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure Ω} {ν : Measure E}
    {X : Ω → E} {f : E → ℝ} {g : E → F}
    (hf : TauCeti.HasDensity (μ.map X) ν f) (hX : AEMeasurable X μ)
    (hg : AEStronglyMeasurable g (μ.map X)) :
    ∫ ω, g (X ω) ∂μ = ∫ x, f x • g x ∂ν := by
  rw [lotus_pushforward hX hg, hf.integral_eq g]

/-- **Law of the Unconscious Statistician (Real-Valued Density Form)** (Wasserman, Theorem 3.6):
If the law `μ.map X` has density `f` with respect to `ν`, and `g : E → ℝ` is a.e. strongly
measurable under `μ.map X`, then `𝔼[g(X)] = ∫ x, g x * f x ∂ν`. -/
theorem lotus_hasDensity_mul {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} {ν : Measure E} {X : Ω → E} {f g : E → ℝ}
    (hf : TauCeti.HasDensity (μ.map X) ν f) (hX : AEMeasurable X μ)
    (hg : AEStronglyMeasurable g (μ.map X)) :
    ∫ ω, g (X ω) ∂μ = ∫ x, g x * f x ∂ν := by
  rw [lotus_pushforward hX hg, hf.integral_mul_eq g]

/-- **Expectation of an Indicator** (Wasserman, §3.1):
For a measurable event `A` on a probability space, `𝔼[1_A] = ℙ(A)`. -/
theorem expectation_indicator {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A : Set Ω} (hA : MeasurableSet A) :
    ∫ ω, A.indicator (1 : Ω → ℝ) ω ∂μ = μ.real A :=
  integral_indicator_one hA

/-- **Linearity of Expectation (Affine Map)** (Wasserman, Theorem 3.11):
For an integrable real random variable `X` on a probability space,
`𝔼[a * X + b] = a * 𝔼[X] + b`. -/
theorem expectation_affine {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Integrable X μ) (a b : ℝ) :
    μ[fun ω ↦ a * X ω + b] = a * μ[X] + b := by
  rw [integral_add (hX.const_mul a) (integrable_const b), integral_const_mul, integral_const,
    probReal_univ, smul_eq_mul, one_mul]

/-- **Linearity of Expectation (Finite Sums)** (Wasserman, Theorem 3.11):
For finitely many integrable random variables `X i`,
`𝔼[∑ i ∈ s, X i] = ∑ i ∈ s, 𝔼[X i]`. -/
theorem expectation_finset_sum {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {s : Finset ι} {X : ι → Ω → ℝ} (hX : ∀ i ∈ s, Integrable (X i) μ) :
    μ[fun ω ↦ ∑ i ∈ s, X i ω] = ∑ i ∈ s, μ[X i] :=
  integral_finsetSum s hX

/-- **Expectation of a Product of Independent Random Variables** (Wasserman, Theorem 3.13):
If `X` and `Y` are independent and a.e. strongly measurable, then `𝔼[X * Y] = 𝔼[X] * 𝔼[Y]`.
Both sides also agree at the Bochner junk value `0` when a factor fails integrability
(unless a factor is `0` a.e., when both sides are `0`). -/
theorem expectation_mul_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω → ℝ} (hXY : X ⟂ᵢ[μ] Y) (hX : AEStronglyMeasurable X μ)
    (hY : AEStronglyMeasurable Y μ) :
    μ[fun ω ↦ X ω * Y ω] = μ[X] * μ[Y] :=
  hXY.integral_fun_mul_eq_mul_integral hX hY

/-- **Expectation of a Finite Product of Mutually Independent Random Variables**
(Wasserman, Theorem 3.13):
If `(X i)` is mutually independent (`iIndepFun X μ`) and `X i` is a.e. strongly measurable
for every `i ∈ s`, then `𝔼[∏ i ∈ s, X i] = ∏ i ∈ s, 𝔼[X i]`. -/
theorem expectation_finset_prod_of_iIndepFun {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {s : Finset ι} {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ)
    (hX : ∀ i ∈ s, AEStronglyMeasurable (X i) μ) :
    μ[fun ω ↦ ∏ i ∈ s, X i ω] = ∏ i ∈ s, μ[X i] := by
  have hsub : iIndepFun (fun i : s ↦ X i.val) μ := h_indep.precomp Subtype.val_injective
  have h := hsub.integral_fun_prod_eq_prod_integral (fun i ↦ hX i.val i.prop)
  have hlhs : (fun ω ↦ ∏ i : s, X i.val ω) = fun ω ↦ ∏ i ∈ s, X i ω := by
    ext ω
    simp only [Finset.univ_eq_attach]
    exact Finset.prod_attach s (fun i ↦ X i ω)
  have hrhs : (∏ i : s, μ[fun ω ↦ X i.val ω]) = ∏ i ∈ s, μ[X i] := by
    simp only [Finset.univ_eq_attach]
    exact Finset.prod_attach s (fun i ↦ μ[X i])
  rwa [hlhs, hrhs] at h

/-- **Expectation of a Product of Finitely Many Independent Random Variables**
(Wasserman, Theorem 3.13):
If `(X i)_{i : ι}` is mutually independent (`iIndepFun X μ`) over a `Fintype ι` and each
`X i` is a.e. strongly measurable, then `𝔼[∏ i, X i] = ∏ i, 𝔼[X i]`. -/
theorem expectation_prod_of_iIndepFun {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ)
    (hX : ∀ i, AEStronglyMeasurable (X i) μ) :
    μ[fun ω ↦ ∏ i, X i ω] = ∏ i, μ[X i] :=
  h_indep.integral_fun_prod_eq_prod_integral hX

end LOTUSAndLinearity

section VarianceAndCovariance

/-- **Computational Formula for Variance** (Wasserman, Theorem 3.15):
For a square-integrable real random variable `X` on a probability space,
`Var(X) = 𝔼[X²] - (𝔼[X])²`. -/
theorem variance_eq_sub_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ) :
    Var[X; μ] = μ[X ^ 2] - (μ[X]) ^ 2 :=
  variance_eq_sub hX

/-- **Variance of an Affine Transformation** (Wasserman, Theorem 3.15):
For an a.e. measurable real random variable `X` on a probability space,
`Var(a * X + b) = a² * Var(X)`.
When `¬ MemLp X 2 μ`, both sides agree at Mathlib's `0` default for `Var`. -/
theorem variance_affine {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : AEMeasurable X μ) (a b : ℝ) :
    Var[fun ω ↦ a * X ω + b; μ] = a ^ 2 * Var[X; μ] := by
  rw [variance_add_const (hX.aestronglyMeasurable.const_mul a) b, variance_const_mul]

/-- **Computational Formula for Covariance** (Wasserman, Theorem 3.19):
For square-integrable real random variables `X` and `Y` on a probability space,
`Cov(X, Y) = 𝔼[X * Y] - 𝔼[X] * 𝔼[Y]`. -/
theorem covariance_eq_sub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    cov[X, Y; μ] = μ[fun ω ↦ X ω * Y ω] - μ[X] * μ[Y] :=
  ProbabilityTheory.covariance_eq_sub hX hY

/-- **Independent Random Variables Have Zero Covariance** (Wasserman, Theorems 3.13 & 3.19):
If `X` and `Y` are independent and square-integrable on a probability space, `Cov(X, Y) = 0`. -/
theorem covariance_eq_zero_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ} (hXY : X ⟂ᵢ[μ] Y)
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    cov[X, Y; μ] = 0 :=
  hXY.covariance_eq_zero hX hY

/-- **Variance of a Sum** (Wasserman, Theorem 3.20):
For square-integrable random variables `X` and `Y` on a probability space,
`Var(X + Y) = Var(X) + 2 * Cov(X, Y) + Var(Y)`. -/
theorem variance_add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    Var[X + Y; μ] = Var[X; μ] + 2 * cov[X, Y; μ] + Var[Y; μ] :=
  ProbabilityTheory.variance_add hX hY

/-- **Variance of a Sum of Pairwise Independent Variables** (Wasserman, Theorems 3.15 & 3.20):
If `{X i | i ∈ s}` are pairwise independent and square-integrable on a probability space,
`Var(∑ i ∈ s, X i) = ∑ i ∈ s, Var(X i)`. -/
theorem variance_finset_sum_of_indep {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {s : Finset ι} {X : ι → Ω → ℝ}
    (hind : (s : Set ι).Pairwise fun i j ↦ X i ⟂ᵢ[μ] X j)
    (hX : ∀ i ∈ s, MemLp (X i) 2 μ) :
    Var[∑ i ∈ s, X i; μ] = ∑ i ∈ s, Var[X i; μ] :=
  IndepFun.variance_sum hX hind

/-- **Cauchy–Schwarz Inequality for Covariance** (Wasserman, Section 3.3 / Theorem 4.8):
For square-integrable random variables `X` and `Y` on a finite measure space,
`|Cov(X, Y)| ≤ √(Var(X) * Var(Y))`.
Finiteness of `μ` ensures centered variables `X - 𝔼[X]` remain in `L²(μ)`. -/
theorem abs_covariance_le_sqrt_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    |cov[X, Y; μ]| ≤ √(Var[X; μ] * Var[Y; μ]) := by
  have hXc : MemLp (fun ω ↦ X ω - μ[X]) 2 μ := hX.sub (memLp_const _)
  have hYc : MemLp (fun ω ↦ Y ω - μ[Y]) 2 μ := hY.sub (memLp_const _)
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hXc hYc
  rw [← covariance, ← variance_eq_integral hX.aemeasurable,
    ← variance_eq_integral hY.aemeasurable] at hcs
  exact Real.abs_le_sqrt hcs

/-- **Pearson Correlation Coefficient** (Wasserman, Definition 3.18):
`ρ(X, Y) = Cov(X, Y) / √(Var(X) * Var(Y))`.
Takes the junk value `0` when either variance is `0`. -/
noncomputable def correlation {Ω : Type*} [MeasurableSpace Ω] (X Y : Ω → ℝ)
    (μ : Measure Ω) : ℝ :=
  cov[X, Y; μ] / √(Var[X; μ] * Var[Y; μ])

/-- **Cauchy–Schwarz Bound on Correlation** (Wasserman, Section 3.3 / Theorem 4.8):
For square-integrable random variables `X` and `Y` on a probability space with strictly
positive variances `0 < Var(X)` and `0 < Var(Y)`, `|ρ(X, Y)| ≤ 1`.
Positive variance guards prevent division by `0` vacuity. -/
theorem abs_correlation_le_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (hVX : 0 < Var[X; μ]) (hVY : 0 < Var[Y; μ]) :
    |correlation X Y μ| ≤ 1 := by
  have hpos : 0 < √(Var[X; μ] * Var[Y; μ]) := Real.sqrt_pos.mpr (mul_pos hVX hVY)
  rw [correlation, abs_div, abs_of_pos hpos, div_le_one hpos]
  exact abs_covariance_le_sqrt_mul hX hY

end VarianceAndCovariance

section SampleMoments

/-- **Bessel-Corrected Sample Variance** (Wasserman, Section 3.3, eq. (3.10)):
`S² = (|κ| - 1)⁻¹ * ∑ i, (x i - x̄)²`, where `x̄ = TauCeti.finiteMean ℝ x`.
Takes the junk value `0` when `|κ| ≤ 1`. -/
noncomputable def sampleVariance {κ : Type*} [Fintype κ] (x : κ → ℝ) : ℝ :=
  ((Fintype.card κ : ℝ) - 1)⁻¹ * ∑ i, (x i - TauCeti.finiteMean ℝ x) ^ 2

/-- **Unbiasedness of the Sample Mean** (Wasserman, Theorem 3.17):
For an i.i.d. nonempty sample from a probability law `ν` and an integrable `f`,
`𝔼[X̄] = ∫ f dν`. -/
theorem integral_sampleMean_pi {κ α : Type*} [Fintype κ] [Nonempty κ] [MeasurableSpace α]
    {ν : Measure α} [IsProbabilityMeasure ν] {f : α → ℝ} (hf : Integrable f ν) :
    ∫ x : κ → α, TauCeti.finiteMean ℝ (f ∘ x) ∂Measure.pi (fun _ ↦ ν) =
      ∫ y, f y ∂ν :=
  TauCeti.integral_finiteMean_pi hf

/-- **Variance of the Sample Mean** (Wasserman, Theorem 3.17):
For an i.i.d. nonempty sample of size `|κ|` from `ν` and square-integrable `f`,
`Var(X̄) = |κ|⁻¹ * Var_ν(f)`. -/
theorem variance_sampleMean_pi {κ α : Type*} [Fintype κ] [Nonempty κ] [MeasurableSpace α]
    {ν : Measure α} [IsProbabilityMeasure ν] {f : α → ℝ} (hf : MemLp f 2 ν) :
    Var[fun x : κ → α ↦ TauCeti.finiteMean ℝ (f ∘ x); Measure.pi (fun _ ↦ ν)] =
      (Fintype.card κ : ℝ)⁻¹ * Var[f; ν] :=
  TauCeti.variance_finiteMean_pi hf

/-- **Unbiasedness of the Sample Variance** (Wasserman, Theorem 3.17):
For an i.i.d. sample of size `|κ| ≥ 2` from `ν` and square-integrable `f`,
`𝔼[S²] = Var_ν(f)`.
The guard `2 ≤ Fintype.card κ` excludes the `0⁻¹ * 0 = 0` junk case. -/
theorem integral_sampleVariance_pi {κ α : Type*} [Fintype κ] (hcard : 2 ≤ Fintype.card κ)
    [MeasurableSpace α] {ν : Measure α} [IsProbabilityMeasure ν] {f : α → ℝ}
    (hf : MemLp f 2 ν) :
    ∫ x : κ → α, sampleVariance (f ∘ x) ∂Measure.pi (fun _ ↦ ν) = Var[f; ν] := by
  have : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
  have hne : (Fintype.card κ : ℝ) - 1 ≠ 0 := by
    have h2 : (2 : ℝ) ≤ Fintype.card κ := by exact_mod_cast hcard
    linarith
  simp only [sampleVariance, Function.comp_def, integral_const_mul,
    TauCeti.integral_sum_sub_finiteMean_sq_pi hf]
  exact inv_mul_cancel_left₀ hne _

end SampleMoments

section ConditionalExpectationAndVariance

/-- **Law of Iterated Expectations** (Wasserman, Theorem 3.24):
For an integrable random variable `X` on a probability space and a sub-σ-algebra `m ≤ m₀`,
`𝔼[𝔼[X | m]] = 𝔼[X]`. -/
theorem law_of_iterated_expectations {Ω : Type*} {m m₀ : MeasurableSpace Ω}
    {μ : Measure[m₀] Ω} [IsProbabilityMeasure μ] (hm : m ≤ m₀) {X : Ω → ℝ}
    (hX : Integrable X μ) :
    ∫ ω, (μ[X | m]) ω ∂μ = ∫ ω, X ω ∂μ := by
  simpa only [setIntegral_univ] using setIntegral_condExp hm hX .univ

/-- **Tower Property of Conditional Expectation**:
For nested sub-σ-algebras `m₁ ≤ m₂ ≤ m₀` and an integrable random variable `X` on a
probability space, `𝔼[𝔼[X | m₂] | m₁] = 𝔼[X | m₁]` almost surely. -/
theorem condExp_condExp_tower {Ω : Type*} {m₁ m₂ m₀ : MeasurableSpace Ω}
    {μ : Measure[m₀] Ω} [IsProbabilityMeasure μ] (hm₁₂ : m₁ ≤ m₂)
    (hm₂ : m₂ ≤ m₀) {X : Ω → ℝ} (hX : Integrable X μ) :
    μ[μ[X | m₂] | m₁] =ᵐ[μ] μ[X | m₁] := by
  refine ae_eq_condExp_of_forall_setIntegral_eq (hm₁₂.trans hm₂) hX
    (fun _ _ _ ↦ integrable_condExp.integrableOn) (fun s hs _ ↦ ?_)
    stronglyMeasurable_condExp.aestronglyMeasurable
  rw [setIntegral_condExp (hm₁₂.trans hm₂) integrable_condExp hs,
    setIntegral_condExp hm₂ hX (hm₁₂ s hs)]

/-- **Law of Total Variance (Eve's Law)** (Wasserman, Theorem 3.27):
For a square-integrable random variable `X` on a probability space and `m ≤ m₀`,
`Var(X) = 𝔼[Var(X | m)] + Var(𝔼[X | m])`. -/
theorem law_of_total_variance {Ω : Type*} {m m₀ : MeasurableSpace Ω}
    {μ : Measure[m₀] Ω} [IsProbabilityMeasure μ] (hm : m ≤ m₀) {X : Ω → ℝ}
    (hX : MemLp X 2 μ) :
    Var[X; μ] = μ[Var[X; μ | m]] + Var[μ[X | m]; μ] :=
  (integral_condVar_add_variance_condExp hm hX).symm

/-- **Conditional Law of Total Variance**:
For nested sub-σ-algebras `m₁ ≤ m₂ ≤ m₀` and a square-integrable random variable `X` on a
probability space,
`Var(X | m₁) = 𝔼[Var(X | m₂) | m₁] + Var(𝔼[X | m₂] | m₁)` almost surely. -/
theorem conditional_law_of_total_variance {Ω : Type*} {m₁ m₂ m₀ : MeasurableSpace Ω}
    {μ : Measure[m₀] Ω} [IsProbabilityMeasure μ] (hm₁₂ : m₁ ≤ m₂)
    (hm₂ : m₂ ≤ m₀) {X : Ω → ℝ} (hX : MemLp X 2 μ) :
    Var[X; μ | m₁] =ᵐ[μ] μ[Var[X; μ | m₂] | m₁] + Var[μ[X | m₂]; μ | m₁] :=
  condVar_ae_eq_condExp_condVar_add_condVar_condExp hm₁₂ hm₂ hX

end ConditionalExpectationAndVariance

section MGFAndMultivariate

/-- **MGF of an Affine Transformation** (Wasserman, Lemma 3.31):
`M_{a * X + b}(t) = exp(t * b) * M_X(a * t)`.
When the exponential moment diverges (or off probability spaces), both sides agree via
Mathlib's Bochner integral `0` totalization. -/
theorem mgf_affine {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (μ : Measure Ω)
    (a b t : ℝ) :
    mgf (fun ω ↦ a * X ω + b) μ t = Real.exp (t * b) * mgf X μ (a * t) := by
  rw [mgf_add_const, mgf_const_mul, mul_comm]

/-- **MGF of a Sum of Independent Random Variables** (Wasserman, Lemma 3.31):
If `X` and `Y` are independent and both MGFs exist (as integrable exponential moments) at `t`,
then `M_{X + Y}(t) = M_X(t) * M_Y(t)`. -/
theorem mgf_add_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω → ℝ} {t : ℝ} (hXY : X ⟂ᵢ[μ] Y)
    (hX : Integrable (fun ω ↦ Real.exp (t * X ω)) μ)
    (hY : Integrable (fun ω ↦ Real.exp (t * Y ω)) μ) :
    mgf (X + Y) μ t = mgf X μ t * mgf Y μ t :=
  hXY.mgf_add hX.aestronglyMeasurable hY.aestronglyMeasurable

/-- **MGF of a Finite Sum of Mutually Independent Random Variables** (Wasserman, Lemma 3.31):
If `(X i)` is mutually independent (`iIndepFun X μ`) and a.e. measurable on `s : Finset ι`,
then `M_{∑ i ∈ s, X i}(t) = ∏ i ∈ s, M_{X i}(t)` (with Mathlib's totalized MGF convention). -/
theorem mgf_finset_sum_of_iIndepFun {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {s : Finset ι} {X : ι → Ω → ℝ} {t : ℝ} (h_indep : iIndepFun X μ)
    (hX : ∀ i ∈ s, AEMeasurable (X i) μ) :
    mgf (fun ω ↦ ∑ i ∈ s, X i ω) μ t = ∏ i ∈ s, mgf (X i) μ t := by
  have hsub : iIndepFun (fun i : s ↦ X i.val) μ := h_indep.precomp Subtype.val_injective
  have h := hsub.mgf_sum₀ (t := t) (fun i ↦ hX i.val i.prop) Finset.univ
  have hfun : (∑ i : s, fun ω ↦ X i.val ω) = fun ω ↦ ∑ i ∈ s, X i ω := by
    ext ω
    simp only [Finset.sum_apply, Finset.univ_eq_attach]
    exact Finset.sum_attach s (fun i ↦ X i ω)
  have hprod : (∏ i : s, mgf (X i.val) μ t) = ∏ i ∈ s, mgf (X i) μ t := by
    simp only [Finset.univ_eq_attach]
    exact Finset.prod_attach s (fun i ↦ mgf (X i) μ t)
  rw [hfun] at h
  simpa only [hprod] using h

/-- **MGF of a Finite Sum of I.I.D. Random Variables** (Wasserman, Lemma 3.31):
If `(X i)_{i ∈ s}` are mutually independent and each `X i` has the same distribution as
`X i₀`, then `M_{∑ i ∈ s, X i}(t) = (M_{X i₀}(t)) ^ s.card`. -/
theorem mgf_finset_sum_of_identDistrib {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {s : Finset ι} {X : ι → Ω → ℝ} {i₀ : ι} {t : ℝ} (h_indep : iIndepFun X μ)
    (hX : ∀ i ∈ s, AEMeasurable (X i) μ)
    (hident : ∀ i ∈ s, IdentDistrib (X i) (X i₀) μ μ) :
    mgf (fun ω ↦ ∑ i ∈ s, X i ω) μ t = (mgf (X i₀) μ t) ^ s.card := by
  rw [mgf_finset_sum_of_iIndepFun h_indep hX]
  have hterm (i : ι) (hi : i ∈ s) : mgf (X i) μ t = mgf (X i₀) μ t := by
    simp only [mgf]
    rw [← integral_map (φ := X i) (f := fun x : ℝ ↦ Real.exp (t * x)) (hX i hi) (by fun_prop),
      ← integral_map (φ := X i₀) (f := fun x : ℝ ↦ Real.exp (t * x))
        (hident i hi).aemeasurable_snd (by fun_prop),
      (hident i hi).map_eq]
  rw [Finset.prod_congr rfl hterm, Finset.prod_const]

/-- **Positive Semidefiniteness of the Covariance Matrix** (Wasserman, Section 3.4 / Lemma 3.21):
For a square-integrable random vector `X : Ω → EuclideanSpace ℝ ι` on a finite measure space,
the covariance matrix of its law `μ.map X` is positive semidefinite. -/
theorem posSemidef_covMatrix_map {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → EuclideanSpace ℝ ι} (hX : MemLp X 2 μ) :
    (TauCeti.covMatrix (μ.map X)).PosSemidef :=
  TauCeti.posSemidef_covMatrix_map hX

end MGFAndMultivariate

section Wave5ACompletion

/-- **Expected Value (Mean / First Moment)** (Wasserman, Definition 3.1):
the expectation `𝔼[X]` of a real-valued random variable `X` under `μ`. -/
noncomputable def expectation {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Ω → ℝ) : ℝ :=
  ∫ ω, X ω ∂μ

theorem expectation_eq_integral {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Ω → ℝ) :
    expectation μ X = ∫ ω, X ω ∂μ :=
  rfl

/-- **Continuous Expectation Formula** (Wasserman, Definition 3.1):
if `X` has density `f` with respect to Lebesgue measure `volume`, then `𝔼[X] = ∫ x, x * f x`. -/
theorem expectation_continuous_eq_integral {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} {f : ℝ → ℝ}
    (hf : TauCeti.HasDensity (μ.map X) volume f) (hX : AEMeasurable X μ) :
    expectation μ X = ∫ x, x * f x :=
  lotus_hasDensity_mul hf hX measurable_id.aestronglyMeasurable

/-- **Discrete Expectation Formula** (Wasserman, Definition 3.1):
for an integrable random variable `X` supported on a countable set `s : Set ℝ`
with `(μ.map X) sᶜ = 0`, `𝔼[X] = ∑' x : s, x.val * Ch02.pmf μ X x.val`. -/
theorem expectation_discrete_eq_tsum {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : AEMeasurable X μ) (hInt : Integrable X μ)
    {s : Set ℝ} (hs_count : s.Countable) (hs_null : (μ.map X) sᶜ = 0) :
    expectation μ X = ∑' x : s, x.val * Ch02.pmf μ X x.val := by
  have _ : Countable s := hs_count.to_subtype
  have hInt_map : Integrable (fun x : ℝ ↦ x) (μ.map X) :=
    (integrable_map_measure measurable_id.aestronglyMeasurable hX).mpr hInt
  have hmap : expectation μ X = ∫ x : ℝ, x ∂(μ.map X) :=
    lotus_pushforward hX measurable_id.aestronglyMeasurable
  have hu : (⋃ x : s, ({x.val} : Set ℝ)) = s := by
    ext a
    simp
  have hdisj : Pairwise fun x y : s ↦ Disjoint ({x.val} : Set ℝ) {y.val} := by
    intro x y hxy
    rw [Set.disjoint_singleton]
    exact fun h ↦ hxy (Subtype.ext h)
  have hsc : ∫ x in sᶜ, x ∂(μ.map X) = 0 := by
    rw [Measure.restrict_eq_zero.mpr hs_null, integral_zero_measure]
  calc expectation μ X = ∫ x : ℝ, x ∂(μ.map X) := hmap
    _ = ∫ x in Set.univ, x ∂(μ.map X) := setIntegral_univ.symm
    _ = ∫ x in s ∪ sᶜ, x ∂(μ.map X) := by rw [Set.union_compl_self]
    _ = (∫ x in s, x ∂(μ.map X)) + ∫ x in sᶜ, x ∂(μ.map X) :=
          setIntegral_union disjoint_compl_right hs_count.measurableSet.compl
            hInt_map.integrableOn hInt_map.integrableOn
    _ = ∫ x in s, x ∂(μ.map X) := by rw [hsc, add_zero]
    _ = ∫ x in ⋃ x : s, ({x.val} : Set ℝ), x ∂(μ.map X) := by rw [hu]
    _ = ∑' x : s, ∫ y in ({x.val} : Set ℝ), y ∂(μ.map X) :=
          integral_iUnion (fun x ↦ measurableSet_singleton x.val) hdisj
            (by rw [hu]; exact hInt_map.integrableOn)
    _ = ∑' x : s, x.val * Ch02.pmf μ X x.val := by
          refine tsum_congr fun x ↦ ?_
          rw [integral_singleton (fun y : ℝ ↦ y) x.val, smul_eq_mul, mul_comm]
          rfl

/-- **Monotonicity of `Lᵖ` Moments on Probability Spaces** (Wasserman, Theorem 3.10):
if `p ≤ q` and `X ∈ L^q(μ)`, then `X ∈ L^p(μ)`. -/
theorem memLp_of_memLp_ge {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X : Ω → ℝ} {p q : ℝ≥0∞} (hpq : p ≤ q) (hX : MemLp X q μ) :
    MemLp X p μ :=
  hX.mono_exponent hpq

/-- **Lower Moments Exist Whenever Higher Moments Exist** (Wasserman, Theorem 3.10):
on a probability space, if `j ≤ k` and `𝔼[|X|^k] < ∞`, then `𝔼[|X|^j] < ∞`. -/
theorem integrable_abs_pow_of_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {j k : ℕ} (hjk : j ≤ k)
    (hX : AEMeasurable X μ) (hk : Integrable (fun ω ↦ |X ω| ^ k) μ) :
    Integrable (fun ω ↦ |X ω| ^ j) μ := by
  have hdom : Integrable (fun ω ↦ (1 : ℝ) + |X ω| ^ k) μ :=
    (integrable_const 1).add hk
  refine hdom.mono'
    ((continuous_abs.measurable.pow_const j).comp_aemeasurable hX).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) j)]
  rcases le_or_gt |X ω| 1 with hle | hgt
  · exact (pow_le_one₀ (abs_nonneg _) hle).trans
      (le_add_of_nonneg_right (pow_nonneg (abs_nonneg _) k))
  · exact (pow_le_pow_right₀ hgt.le hjk).trans (le_add_of_nonneg_left zero_le_one)

/-- **Standard Deviation** `σ(X) = √(Var(X))` (Wasserman, Definition 3.14). -/
noncomputable def stdDev {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Ω → ℝ) : ℝ :=
  √(Var[X; μ])

theorem stdDev_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → ℝ) :
    0 ≤ stdDev μ X :=
  Real.sqrt_nonneg _

theorem stdDev_sq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → ℝ) :
    (stdDev μ X) ^ 2 = Var[X; μ] :=
  Real.sq_sqrt (variance_nonneg X μ)

theorem stdDev_affine {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : AEMeasurable X μ) (a b : ℝ) :
    stdDev μ (fun ω ↦ a * X ω + b) = |a| * stdDev μ X := by
  rw [stdDev, variance_affine hX a b, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs, stdDev]

theorem variance_eq_integral_sq_sub_mean {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : AEMeasurable X μ) :
    Var[X; μ] = ∫ ω, (X ω - μ[X]) ^ 2 ∂μ :=
  variance_eq_integral hX

private theorem correlation_eq_of_ae_eq_affine {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    (hX : MemLp X 2 μ) (hVX : 0 < Var[X; μ]) {a b : ℝ}
    (hXY : Y =ᵐ[μ] fun ω ↦ a * X ω + b) :
    correlation X Y μ = a / |a| := by
  have hXint : Integrable X μ := hX.integrable one_le_two
  have hcov_ae : cov[X, Y; μ] = cov[X, fun ω ↦ a * X ω + b; μ] := by
    simp only [covariance]
    refine integral_congr_ae ?_
    filter_upwards [hXY] with ω hω
    rw [hω, integral_congr_ae hXY]
  have hcov : cov[X, Y; μ] = a * Var[X; μ] := by
    calc cov[X, Y; μ]
        = cov[X, fun ω ↦ a * X ω + b; μ] := hcov_ae
      _ = cov[X, fun ω ↦ a * X ω; μ] := covariance_add_const_right (hXint.const_mul a) b
      _ = a * cov[X, X; μ] := covariance_const_mul_right a
      _ = a * Var[X; μ] := by rw [covariance_self hX.aemeasurable]
  have hVY : Var[Y; μ] = a ^ 2 * Var[X; μ] := by
    rw [variance_congr hXY, variance_affine hX.aemeasurable a b]
  have hsqrt : √(Var[X; μ] * Var[Y; μ]) = |a| * Var[X; μ] := by
    rw [hVY, show Var[X; μ] * (a ^ 2 * Var[X; μ]) = (a * Var[X; μ]) ^ 2 by ring,
      Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos hVX]
  rw [correlation, hcov, hsqrt, mul_div_mul_right _ _ hVX.ne']

/-- **Exact Affine Characterization of `|ρ(X, Y)| = 1`** (Wasserman, Theorem 3.19):
for square-integrable `X, Y` with positive variances, `|ρ(X, Y)| = 1` iff `Y = a * X + b`
almost surely for some `a ≠ 0` and `b : ℝ`. -/
theorem abs_correlation_eq_one_iff {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (hVX : 0 < Var[X; μ]) (hVY : 0 < Var[Y; μ]) :
    |correlation X Y μ| = 1 ↔ ∃ a b : ℝ, a ≠ 0 ∧ Y =ᵐ[μ] fun ω ↦ a * X ω + b := by
  constructor
  · intro hcor
    have hpos : 0 < √(Var[X; μ] * Var[Y; μ]) := Real.sqrt_pos.mpr (mul_pos hVX hVY)
    rw [correlation, abs_div, abs_of_pos hpos, div_eq_one_iff_eq hpos.ne'] at hcor
    have hsq : cov[X, Y; μ] ^ 2 = Var[X; μ] * Var[Y; μ] := by
      have hsq' := congrArg (· ^ 2) hcor
      rwa [sq_abs, Real.sq_sqrt (mul_pos hVX hVY).le] at hsq'
    have hcov_ne : cov[X, Y; μ] ≠ 0 := by
      intro h0
      rw [h0, zero_pow two_ne_zero] at hsq
      exact (mul_pos hVX hVY).ne' hsq.symm
    let c : ℝ := cov[X, Y; μ] / Var[X; μ]
    have hc : c ≠ 0 := div_ne_zero hcov_ne hVX.ne'
    have hcX : MemLp (fun ω ↦ c * X ω) 2 μ := hX.const_mul c
    have hvar0 : Var[fun ω ↦ Y ω - c * X ω; μ] = 0 := by
      rw [variance_fun_sub hY hcX, variance_const_mul, covariance_const_mul_right,
        covariance_comm Y X]
      have h_eq : Var[Y; μ] - 2 * (c * cov[X, Y; μ]) + c ^ 2 * Var[X; μ] =
          (Var[X; μ] * Var[Y; μ] - cov[X, Y; μ] ^ 2) / Var[X; μ] := by
        dsimp [c]
        field_simp [hVX.ne']
        ring
      rw [h_eq, hsq, sub_self, zero_div]
    have hae := ae_eq_integral_of_variance_eq_zero (hY.sub hcX) hvar0
    refine ⟨c, μ[fun ω ↦ Y ω - c * X ω], hc, ?_⟩
    filter_upwards [hae] with ω hω
    dsimp only [Pi.sub_apply] at hω
    linarith
  · rintro ⟨a, b, ha, hXY⟩
    rw [correlation_eq_of_ae_eq_affine hX hVX hXY, abs_div, abs_abs,
      div_self (abs_pos.mpr ha).ne']

/-- **Correlation `+1` Characterization** (Wasserman, Theorem 3.19):
`ρ(X, Y) = 1` iff `Y = a * X + b` a.s. with `a > 0`. -/
theorem correlation_eq_one_iff {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (hVX : 0 < Var[X; μ]) (hVY : 0 < Var[Y; μ]) :
    correlation X Y μ = 1 ↔ ∃ a b : ℝ, 0 < a ∧ Y =ᵐ[μ] fun ω ↦ a * X ω + b := by
  constructor
  · intro hcor
    have habs : |correlation X Y μ| = 1 := by rw [hcor, abs_one]
    obtain ⟨a, b, ha, hXY⟩ := (abs_correlation_eq_one_iff hX hY hVX hVY).mp habs
    have hdiv := correlation_eq_of_ae_eq_affine hX hVX hXY
    rw [hcor] at hdiv
    have h_abs_eq : |a| = a := (div_eq_one_iff_eq (abs_pos.mpr ha).ne').mp hdiv.symm |>.symm
    have ha_pos : 0 < a := lt_of_le_of_ne (by linarith [abs_nonneg a]) ha.symm
    exact ⟨a, b, ha_pos, hXY⟩
  · rintro ⟨a, b, ha, hXY⟩
    rw [correlation_eq_of_ae_eq_affine hX hVX hXY, abs_of_pos ha, div_self ha.ne']

/-- **Correlation `-1` Characterization** (Wasserman, Theorem 3.19):
`ρ(X, Y) = -1` iff `Y = a * X + b` a.s. with `a < 0`. -/
theorem correlation_eq_neg_one_iff {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (hVX : 0 < Var[X; μ]) (hVY : 0 < Var[Y; μ]) :
    correlation X Y μ = -1 ↔ ∃ a b : ℝ, a < 0 ∧ Y =ᵐ[μ] fun ω ↦ a * X ω + b := by
  constructor
  · intro hcor
    have habs : |correlation X Y μ| = 1 := by rw [hcor, abs_neg, abs_one]
    obtain ⟨a, b, ha, hXY⟩ := (abs_correlation_eq_one_iff hX hY hVX hVY).mp habs
    have hdiv := correlation_eq_of_ae_eq_affine hX hVX hXY
    rw [hcor] at hdiv
    have ha_neg : a < 0 := by
      rcases lt_or_gt_of_ne ha with hlt | hgt
      · exact hlt
      · exfalso
        rw [abs_of_pos hgt, div_self hgt.ne'] at hdiv
        linarith
    exact ⟨a, b, ha_neg, hXY⟩
  · rintro ⟨a, b, ha, hXY⟩
    rw [correlation_eq_of_ae_eq_affine hX hVX hXY, abs_of_neg ha, div_neg,
      div_self ha.ne]

/-- **Variance of a Difference** (Wasserman, Theorem 3.20):
`Var(X - Y) = Var(X) - 2 * Cov(X, Y) + Var(Y)`. -/
theorem variance_sub_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    Var[X - Y; μ] = Var[X; μ] - 2 * cov[X, Y; μ] + Var[Y; μ] :=
  ProbabilityTheory.variance_sub hX hY

/-- **Variance of a Weighted Linear Combination** (Wasserman, Theorem 3.20):
`Var(∑ i ∈ s, a i * X i) = ∑ i ∈ s, ∑ j ∈ s, a i * a j * Cov(X i, X j)`. -/
theorem variance_weighted_sum {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {s : Finset ι} (a : ι → ℝ) {X : ι → Ω → ℝ}
    (hX : ∀ i ∈ s, MemLp (X i) 2 μ) :
    Var[fun ω ↦ ∑ i ∈ s, a i * X i ω; μ] =
      ∑ i ∈ s, ∑ j ∈ s, a i * a j * cov[X i, X j; μ] := by
  rw [variance_fun_sum' fun i hi ↦ (hX i hi).const_mul (a i)]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [covariance_const_mul_left, covariance_const_mul_right]
  ring

/-- **Variance of a Weighted Linear Combination (Diagonal + Off-Diagonal Form)**
(Wasserman, Theorem 3.20):
`Var(∑ i ∈ s, a i * X i) = ∑ i ∈ s, a i ^ 2 * Var(X i) + 2 * ∑ i ∈ s, ∑ j ∈ s with i < j, ...`. -/
theorem variance_weighted_sum_split {Ω ι : Type*} [MeasurableSpace Ω] [LinearOrder ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {s : Finset ι} (a : ι → ℝ) {X : ι → Ω → ℝ}
    (hX : ∀ i ∈ s, MemLp (X i) 2 μ) :
    Var[fun ω ↦ ∑ i ∈ s, a i * X i ω; μ] =
      ∑ i ∈ s, a i ^ 2 * Var[X i; μ] +
        2 * ∑ i ∈ s, ∑ j ∈ s with i < j, a i * a j * cov[X i, X j; μ] := by
  rw [variance_weighted_sum a hX]
  let f : ι → ι → ℝ := fun i j ↦ a i * a j * cov[X i, X j; μ]
  have hsymm : ∀ i j, f i j = f j i := fun i j ↦ by
    dsimp [f]
    rw [covariance_comm, mul_comm (a i) (a j)]
  have hpart : ∀ i ∈ s, (∑ j ∈ s, f i j) =
      (∑ j ∈ s with i < j, f i j) + f i i + ∑ j ∈ s with j < i, f i j := by
    intro i hi
    have hsplit := Finset.sum_filter_add_sum_filter_not s (fun j ↦ i < j) (f i)
    have hnot : (s.filter fun j ↦ ¬ i < j) = insert i (s.filter fun j ↦ j < i) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_insert, not_lt]
      constructor
      · rintro ⟨hj, hji⟩
        rcases lt_or_eq_of_le hji with hlt | rfl
        · exact Or.inr ⟨hj, hlt⟩
        · exact Or.inl rfl
      · rintro (rfl | ⟨hj, hlt⟩)
        · exact ⟨hi, le_rfl⟩
        · exact ⟨hj, hlt.le⟩
    have hin : i ∉ s.filter fun j ↦ j < i := by simp
    rw [← hsplit, hnot, Finset.sum_insert hin]
    ring
  rw [Finset.sum_congr rfl hpart]
  simp only [Finset.sum_add_distrib]
  have hdiag : (∑ i ∈ s, f i i) = ∑ i ∈ s, a i ^ 2 * Var[X i; μ] := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    dsimp [f]
    rw [covariance_self (hX i hi).aemeasurable, sq]
  have hswap : (∑ i ∈ s, ∑ j ∈ s with j < i, f i j) =
      ∑ i ∈ s, ∑ j ∈ s with i < j, f i j := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp [hsymm]
  rw [hdiag, hswap]
  ring

/-- **Conditional Expectation** `𝔼[X | m]` (Wasserman, Definition 3.22). -/
noncomputable def condExpectation {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (μ : Measure[m₀] Ω) (m : MeasurableSpace Ω) (X : Ω → ℝ) : Ω → ℝ :=
  μ[X | m]

theorem condExpectation_stronglyMeasurable {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (μ : Measure[m₀] Ω) (m : MeasurableSpace Ω) (X : Ω → ℝ) :
    StronglyMeasurable[m] (condExpectation μ m X) :=
  stronglyMeasurable_condExp

theorem condExpectation_integrable {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (μ : Measure[m₀] Ω) (m : MeasurableSpace Ω) (X : Ω → ℝ) :
    Integrable (condExpectation μ m X) μ :=
  integrable_condExp

/-- **Conditional Expectation for Continuous Joint Density** (Wasserman, Definition 3.22):
`𝔼[X | Y = y] = ∫ x, x * f_{X|Y}(x | y) dx`. -/
noncomputable def condExpectationContinuous (f : ℝ × ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ x, x * Ch02.condPDF f x y

/-- **Tower / Law of Iterated Expectations for Continuous Joint Density** (Wasserman, Def. 3.22 &
Thm. 3.24): `∫ y, 𝔼[X | Y = y] * f_Y(y) dy = ∫ (x, y), x * f(x, y) d(x, y)`. -/
theorem integral_condExpectationContinuous_mul_marginalPDF {f : ℝ × ℝ → ℝ}
    (hf_nn : ∀ x y, 0 ≤ f (x, y))
    (hf_int : Integrable f (volume.prod volume))
    (hx_int : Integrable (fun z : ℝ × ℝ ↦ z.1 * f z) (volume.prod volume)) :
    ∫ y, condExpectationContinuous f y * Ch02.marginalPDF_snd f y =
      ∫ z : ℝ × ℝ, z.1 * f z := by
  have hf_ae_int : ∀ᵐ y ∂volume, Integrable (fun x ↦ f (x, y)) volume :=
    hf_int.prod_left_ae
  have hx_ae_int : ∀ᵐ y ∂volume, Integrable (fun x ↦ x * f (x, y)) volume :=
    hx_int.prod_left_ae
  calc ∫ y, condExpectationContinuous f y * Ch02.marginalPDF_snd f y
      = ∫ y, ∫ x, x * f (x, y) := by
          refine integral_congr_ae ?_
          filter_upwards [hf_ae_int, hx_ae_int] with y hyf hyx
          by_cases hm : Ch02.marginalPDF_snd f y = 0
          · have hae : (fun x ↦ f (x, y)) =ᵐ[volume] fun _ ↦ (0 : ℝ) :=
              (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun x ↦ hf_nn x y) hyf).mp hm
            have hx0 : (fun x ↦ x * f (x, y)) =ᵐ[volume] fun _ ↦ (0 : ℝ) := by
              filter_upwards [hae] with x hx
              simp [hx]
            rw [hm, mul_zero, integral_congr_ae hx0, integral_zero]
          · simp only [condExpectationContinuous, Ch02.condPDF]
            rw [← integral_mul_const]
            refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
            dsimp only
            field_simp [hm]
    _ = ∫ z : ℝ × ℝ, z.1 * f z := (integral_prod_symm _ hx_int).symm

/-- **Conditional Variance** `Var(X | m) = 𝔼[(X - 𝔼[X | m])² | m]` (Wasserman, Definition 3.26). -/
noncomputable def condVariance {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (μ : Measure[m₀] Ω) (m : MeasurableSpace Ω) (X : Ω → ℝ) : Ω → ℝ :=
  Var[X; μ | m]

theorem condVariance_nonneg_ae {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {μ : Measure[m₀] Ω} (m : MeasurableSpace Ω) (X : Ω → ℝ) :
    0 ≤ᵐ[μ] condVariance μ m X :=
  condExp_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)

theorem condVariance_eq_sub_sq {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {μ : Measure[m₀] Ω} [IsFiniteMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    {X : Ω → ℝ} (hX : MemLp X 2 μ) :
    condVariance μ m X =ᵐ[μ] μ[X ^ 2 | m] - μ[X | m] ^ 2 :=
  condVar_ae_eq_condExp_sq_sub_sq_condExp hm hX

/-- **Moment Generating Function (MGF)** `ψ_X(t) = 𝔼[e^{tX}]` (Wasserman, Definition 3.29). -/
noncomputable def mgfFun {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Ω → ℝ) (t : ℝ) : ℝ :=
  mgf X μ t

theorem mgfFun_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (X : Ω → ℝ) :
    mgfFun μ X 0 = 1 :=
  mgf_zero

theorem deriv_mgfFun_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} (h : (0 : ℝ) ∈ interior (integrableExpSet X μ)) :
    deriv (mgfFun μ X) 0 = μ[X] :=
  deriv_mgf_zero h

theorem iteratedDeriv_mgfFun_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} (h : (0 : ℝ) ∈ interior (integrableExpSet X μ)) (n : ℕ) :
    iteratedDeriv n (mgfFun μ X) 0 = μ[X ^ n] :=
  iteratedDeriv_mgf_zero h n

/-- **MGF Uniqueness Theorem (Measure Form)** (Wasserman, Theorem 3.33):
two finite measures on `ℝ` whose MGFs agree on a neighborhood of `0` (with `0` in the interior of
the exponential integrability set of the first measure) are equal. -/
theorem measure_eq_of_mgf_eventuallyEq {μ ν : Measure ℝ} [IsFiniteMeasure ν]
    (hμ : (0 : ℝ) ∈ interior (integrableExpSet id μ))
    (hmgf : mgf id μ =ᶠ[𝓝 0] mgf id ν) :
    μ = ν :=
  TauCeti.Measure.ext_of_mgf hμ hmgf

/-- **MGF Uniqueness Theorem (Random Variable Form)** (Wasserman, Theorem 3.33):
if `X` under `μ` and `Y` under `ν` have MGFs agreeing in a neighborhood of `0`, and `X` has finite
exponential moments in a neighborhood of `0`, then `X` and `Y` are identically distributed. -/
theorem identDistrib_of_mgf_eventuallyEq {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ : Measure Ω₁} [IsProbabilityMeasure μ] {ν : Measure Ω₂} [IsProbabilityMeasure ν]
    {X : Ω₁ → ℝ} {Y : Ω₂ → ℝ} (hX : AEMeasurable X μ) (hY : AEMeasurable Y ν)
    (h_exp : (0 : ℝ) ∈ interior (integrableExpSet X μ))
    (hmgf : mgf X μ =ᶠ[𝓝 0] mgf Y ν) :
    IdentDistrib X Y μ ν := by
  have h_exp_map : (0 : ℝ) ∈ interior (integrableExpSet id (μ.map X)) := by
    have heq : integrableExpSet id (μ.map X) = integrableExpSet X μ := by
      ext t
      exact integrable_map_measure (measurable_const_mul t).exp.aestronglyMeasurable hX
    rwa [heq]
  have hmgf_map : mgf id (μ.map X) =ᶠ[𝓝 0] mgf id (ν.map Y) := by
    rwa [mgf_id_map hX, mgf_id_map hY]
  have hmap : μ.map X = ν.map Y := TauCeti.Measure.ext_of_mgf h_exp_map hmgf_map
  exact ⟨hX, hY, hmap⟩

/-- **MGF Uniqueness on an Open Interval `(-δ, δ)`** (Wasserman, Theorem 3.33):
if `M_X(t) = M_Y(t) < ∞` for all `|t| < δ` with `δ > 0`, then `X` and `Y` have the same
distribution. -/
theorem identDistrib_of_mgf_eq_on_Ioo {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ : Measure Ω₁} [IsProbabilityMeasure μ] {ν : Measure Ω₂} [IsProbabilityMeasure ν]
    {X : Ω₁ → ℝ} {Y : Ω₂ → ℝ} (hX : AEMeasurable X μ) (hY : AEMeasurable Y ν)
    {δ : ℝ} (hδ : 0 < δ)
    (h_exp : ∀ t ∈ Set.Ioo (-δ) δ, Integrable (fun ω ↦ Real.exp (t * X ω)) μ)
    (h_eq : ∀ t ∈ Set.Ioo (-δ) δ, mgf X μ t = mgf Y ν t) :
    IdentDistrib X Y μ ν := by
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ, hδ⟩
  have hsub : Set.Ioo (-δ) δ ⊆ integrableExpSet X μ := fun t ht ↦ h_exp t ht
  have hint0 : (0 : ℝ) ∈ interior (integrableExpSet X μ) :=
    interior_mono hsub (by rwa [isOpen_Ioo.interior_eq])
  have hev : mgf X μ =ᶠ[𝓝 0] mgf Y ν :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds h0_mem) h_eq
  exact identDistrib_of_mgf_eventuallyEq hX hY hint0 hev

end Wave5ACompletion

end AllOfStatistics.Ch03
