/-
Copyright (c) 2026 All of Statistics Formalization Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: All of Statistics Formalization Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.CondVar
public import Mathlib.Probability.Moments.Basic
public import TauCeti.Analysis.Convex.FiniteMean
public import TauCeti.Probability.Moments.Covariance
public import TauCeti.Statistics.Experiments.Density

import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.Probability.Moments.CondVar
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
  `expectation_finset_sum`, `expectation_mul_of_indepFun`.
* **Variance, Covariance & Correlation** (Theorems 3.15, 3.19, 3.20): `variance_eq_sub_sq`,
  `variance_affine`, `covariance_eq_sub`, `covariance_eq_zero_of_indepFun`, `variance_add`,
  `variance_finset_sum_of_indep`, `abs_covariance_le_sqrt_mul`, `abs_correlation_le_one`.
* **Sample Mean & Sample Variance** (Theorem 3.17): `integral_sampleMean_pi`,
  `variance_sampleMean_pi`, `integral_sampleVariance_pi`.
* **Conditional Expectation & Variance** (Theorems 3.24, 3.27):
  `law_of_iterated_expectations`, `condExp_condExp_tower`, `law_of_total_variance`,
  `conditional_law_of_total_variance`.
* **MGF & Multivariate Covariance** (Lemma 3.31 & §3.4): `mgf_affine`, `mgf_add_of_indepFun`,
  `posSemidef_covMatrix_map`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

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

/-- **Positive Semidefiniteness of the Covariance Matrix** (Wasserman, Section 3.4 / Lemma 3.21):
For a square-integrable random vector `X : Ω → EuclideanSpace ℝ ι` on a finite measure space,
the covariance matrix of its law `μ.map X` is positive semidefinite. -/
theorem posSemidef_covMatrix_map {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → EuclideanSpace ℝ ι} (hX : MemLp X 2 μ) :
    (TauCeti.covMatrix (μ.map X)).PosSemidef :=
  TauCeti.posSemidef_covMatrix_map hX

end MGFAndMultivariate

end AllOfStatistics.Ch03
