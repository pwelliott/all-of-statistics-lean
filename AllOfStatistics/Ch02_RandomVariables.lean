/-
Copyright (c) 2026 All of Statistics Formalization Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: All of Statistics Formalization Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Quantile
public import TauCeti.Statistics.Experiments.Density
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Cdf.Density
import TauCeti.Probability.Distributions.Affine
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Chapter 2: Random Variables

Formalization of foundational results on random variables, distributions, quantiles,
independence, and transformations from Chapter 2 of Larry Wasserman's *All of Statistics*:

- **CDF characterization & interval/point probabilities** (Wasserman, Definition 2.5,
  Theorems 2.7–2.8 & Lemma 2.15): monotonicity, right-continuity, boundary limits `0` and `1`,
  interval/tail/atom probabilities, and CDF–density integral/derivative bridges.
- **Quantile function & inverse transform sampling** (Wasserman, Definition 2.16):
  Galois equivalence `μ.quantile q ≤ x ↔ q ≤ cdf μ x` for `q ∈ (0, 1)`, inverse transform
  sampling from `Uniform(0, 1)`, and the probability integral transform.
- **Closure properties of named distributions**: affine invariance and additive closure for
  Gaussian laws, plus additive closure (convolution) for Poisson and Binomial laws.
- **Joint distributions, independence & transformations** (Wasserman, Definition 2.29,
  Theorem 2.30 & §2.11): product factorization of joint laws and joint CDFs, product densities
  under independence, CDFs under strictly monotone transforms, and change of variables for
  densities under affine and differentiable invertible transforms.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace AllOfStatistics.Ch02

section CDF

/-! ### Definition 2.5, Theorems 2.7–2.8 & Lemma 2.15: Cumulative Distribution Functions -/

/-- **CDF evaluation** (Wasserman, Definition 2.5):
For a probability measure `μ` on `ℝ`, `cdf μ x = μ.real (-∞, x]`. -/
theorem cdf_eq_real (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) :
    cdf μ x = μ.real (Set.Iic x) :=
  ProbabilityTheory.cdf_eq_real μ x

/-- **Uniqueness of distribution by CDF** (Wasserman, Theorem 2.7):
Two real probability measures with the same CDF are equal. -/
theorem eq_of_cdf {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : cdf μ = cdf ν) : μ = ν :=
  Measure.eq_of_cdf μ ν h

/-- **CDF monotonicity** (Wasserman, Theorem 2.8 (1)):
The CDF of a real probability measure is nondecreasing. -/
theorem cdf_mono (μ : Measure ℝ) [IsProbabilityMeasure μ] : Monotone (cdf μ) :=
  ProbabilityTheory.monotone_cdf μ

/-- **CDF right-continuity** (Wasserman, Theorem 2.8 (3)):
The CDF of a real probability measure is right-continuous at every `x : ℝ`. -/
theorem cdf_right_continuous (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) :
    ContinuousWithinAt (cdf μ) (Set.Ici x) x :=
  (cdf μ).right_continuous x

/-- **CDF lower tail limit** (Wasserman, Theorem 2.8 (2)):
As `x → -∞`, `cdf μ x → 0`. -/
theorem cdf_tendsto_atBot (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Tendsto (cdf μ) atBot (𝓝 0) :=
  ProbabilityTheory.tendsto_cdf_atBot μ

/-- **CDF upper tail limit** (Wasserman, Theorem 2.8 (2)):
As `x → +∞`, `cdf μ x → 1`. -/
theorem cdf_tendsto_atTop (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Tendsto (cdf μ) atTop (𝓝 1) :=
  ProbabilityTheory.tendsto_cdf_atTop μ

/-- **Half-open interval probability via CDF** (Wasserman, Lemma 2.15 (i)):
For `a ≤ b`, `ℙ(a < X ≤ b) = F(b) - F(a)`. -/
theorem prob_Ioc_eq_cdf_sub (μ : Measure ℝ) [IsProbabilityMeasure μ] {a b : ℝ}
    (hab : a ≤ b) :
    μ.real (Set.Ioc a b) = cdf μ b - cdf μ a :=
  Measure.measureReal_Ioc_eq_cdf_sub μ hab

/-- **Upper tail probability via CDF** (Wasserman, Lemma 2.15 (ii)):
`ℙ(X > x) = 1 - F(x)`. -/
theorem prob_Ioi_eq_one_sub_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) :
    μ.real (Set.Ioi x) = 1 - cdf μ x :=
  Measure.measureReal_Ioi_eq_one_sub_cdf μ x

/-- **Point mass via CDF jump** (Wasserman, Lemma 2.15 (iii)):
`ℙ(X = x) = F(x) - F(x⁻)`. -/
theorem prob_singleton_eq_cdf_sub_leftLim (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) :
    μ.real {x} = cdf μ x - Function.leftLim (cdf μ) x :=
  Measure.measureReal_singleton_eq_cdf_sub_leftLim μ x

/-- A probability measure on `ℝ` admitting a Lebesgue density has a globally continuous CDF. -/
theorem cdf_continuous_of_hasDensity {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hf : TauCeti.HasDensity μ volume f) : Continuous (cdf μ) := by
  have : NullSingletonClass μ := ⟨fun x ↦ hf.absolutelyContinuous (measure_singleton x)⟩
  exact Measure.continuous_cdf_of_noAtoms μ

/-- **CDF increment as density integral**:
If a real probability measure `μ` has Lebesgue density `f`, then for all `a b : ℝ`,
`cdf μ b - cdf μ a = ∫ t in a..b, f t`. -/
theorem cdf_sub_eq_integral_of_hasDensity {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hf : TauCeti.HasDensity μ volume f) (a b : ℝ) :
    cdf μ b - cdf μ a = ∫ t in a..b, f t :=
  TauCeti.Probability.cdf_sub_cdf_eq_integral_of_eq_withDensity
    hf.eq_withDensity hf.measurable.aemeasurable hf.ae_nonneg a b

/-- **Interval probability as density integral**:
If a real probability measure `μ` has Lebesgue density `f` and `a ≤ b`, then
`μ.real (Set.Ioc a b) = ∫ t in a..b, f t`. -/
theorem prob_Ioc_eq_integral_of_hasDensity {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hf : TauCeti.HasDensity μ volume f) {a b : ℝ} (hab : a ≤ b) :
    μ.real (Set.Ioc a b) = ∫ t in a..b, f t := by
  rw [prob_Ioc_eq_cdf_sub μ hab, cdf_sub_eq_integral_of_hasDensity hf a b]

/-- **Fundamental theorem of calculus for CDFs**:
If a real probability measure `μ` has Lebesgue density `f` that is continuous at `x`, then
`cdf μ` is differentiable at `x` with derivative `f x`. -/
theorem hasDerivAt_cdf_of_hasDensity {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hf : TauCeti.HasDensity μ volume f) {x : ℝ} (hfx : ContinuousAt f x) :
    HasDerivAt (cdf μ) (f x) x :=
  TauCeti.Probability.hasDerivAt_cdf_of_eq_withDensity
    hf.eq_withDensity hf.measurable.aemeasurable hf.ae_nonneg hfx

end CDF

section Quantile

/-! ### Definition 2.16: Quantiles & Inverse Transform Sampling -/

/-- **Galois characterization of the quantile function** (Wasserman, Definition 2.16):
For any probability measure `μ` on `ℝ` and interior level `q ∈ (0, 1)`,
`μ.quantile q ≤ x ↔ q ≤ cdf μ x`. -/
theorem quantile_le_iff_le_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) (x : ℝ) :
    μ.quantile q ≤ x ↔ q ≤ cdf μ x :=
  Measure.quantile_le_iff μ hq.1 hq.2

/-- **Inverse Transform Sampling**:
Pushing forward the uniform distribution on `(0, 1)` along `μ.quantile` recovers `μ`. -/
theorem inverse_transform_sampling (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (volume.restrict (Set.Ioo (0 : ℝ) 1)).map μ.quantile = μ :=
  Measure.map_quantile_volume_Ioo μ

/-- **Inverse Transform Sampling for random variables**:
If `U` is uniformly distributed on `(0, 1)`, then `μ.quantile ∘ U` has law `μ`. -/
theorem hasLaw_quantile_of_isUniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {U : Ω → ℝ}
    (hU : pdf.IsUniform U (Set.Ioo (0 : ℝ) 1) P) :
    HasLaw (fun ω ↦ μ.quantile (U ω)) μ P := by
  have hcond : ProbabilityTheory.cond (volume : Measure ℝ) (Set.Ioo 0 1) =
      volume.restrict (Set.Ioo 0 1) := by
    rw [ProbabilityTheory.cond, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, inv_one, one_smul]
  have hU' : HasLaw U (volume.restrict (Set.Ioo (0 : ℝ) 1)) P := by
    simpa only [pdf.IsUniform, hcond] using hU
  have hq : HasLaw μ.quantile μ (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    ⟨(Measure.measurable_quantile μ).aemeasurable, inverse_transform_sampling μ⟩
  exact hq.fun_comp hU'

/-- **Probability Integral Transform**:
If `μ` is an atomless probability measure on `ℝ`, then `cdf μ` pushes `μ` forward to the
uniform distribution on `[0, 1]`. -/
theorem probability_integral_transform (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] :
    μ.map (cdf μ) = volume.restrict (Set.Icc (0 : ℝ) 1) :=
  Measure.cdf_map_eq_volume_restrict μ

end Quantile

section NamedDistributions

/-! ### Named Distribution Closure Properties -/

/-- **Affine invariance of Gaussian distributions**:
If `X ~ N(m, v)`, then `a * X + b ~ N(a * m + b, a² * v)`. -/
theorem gaussianReal_map_affine (m : ℝ) (v : ℝ≥0) (a b : ℝ) :
    (gaussianReal m v).map (fun x ↦ a * x + b) =
      gaussianReal (a * m + b) (⟨a ^ 2, sq_nonneg a⟩ * v) := by
  have hcomp : (fun x : ℝ ↦ a * x + b) = (· + b) ∘ (a * ·) := rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    gaussianReal_map_const_mul, gaussianReal_map_add_const]
  rfl

/-- **Additive closure of independent Gaussians**:
If `X ~ N(m₁, v₁)` and `Y ~ N(m₂, v₂)` are independent under `μ`, then
`X + Y ~ N(m₁ + m₂, v₁ + v₂)`. -/
theorem hasLaw_add_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m₁ m₂ : ℝ} {v₁ v₂ : ℝ≥0} {X Y : Ω → ℝ}
    (hXY : IndepFun X Y μ)
    (hX : HasLaw X (gaussianReal m₁ v₁) μ)
    (hY : HasLaw Y (gaussianReal m₂ v₂) μ) :
    HasLaw (X + Y) (gaussianReal (m₁ + m₂) (v₁ + v₂)) μ := by
  rw [← gaussianReal_conv_gaussianReal]
  exact hXY.hasLaw_add hX hY

/-- **Convolution of Poisson distributions**: `Po(r₁) ∗ Po(r₂) = Po(r₁ + r₂)`. -/
theorem poissonMeasure_conv (r₁ r₂ : ℝ≥0) :
    Po(r₁) ∗ Po(r₂) = Po(r₁ + r₂) :=
  poissonMeasure_conv_poissonMeasure r₁ r₂

/-- **Additive closure of independent Poisson random variables** (over `ℕ`):
If `X ~ Po(r₁)` and `Y ~ Po(r₂)` are independent, then `X + Y ~ Po(r₁ + r₂)`. -/
theorem hasLaw_add_poissonMeasure {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {r₁ r₂ : ℝ≥0} {X Y : Ω → ℕ}
    (hXY : IndepFun X Y μ) (hX : HasLaw X Po(r₁) μ) (hY : HasLaw Y Po(r₂) μ) :
    HasLaw (X + Y) Po(r₁ + r₂) μ :=
  hXY.hasLaw_add_poissonMeasure hX hY

/-- **Additive closure of independent Poisson random variables** (cast to a semiring `R`):
If `X ~ Po(R, r₁)` and `Y ~ Po(R, r₂)` are independent, then `X + Y ~ Po(R, r₁ + r₂)`. -/
theorem hasLaw_add_map_cast_poissonMeasure {Ω R : Type*} [MeasurableSpace Ω]
    [MeasurableSpace R] [AddMonoidWithOne R] [MeasurableAdd₂ R]
    {μ : Measure Ω} {r₁ r₂ : ℝ≥0} {X Y : Ω → R}
    (hXY : IndepFun X Y μ) (hX : HasLaw X Po(R, r₁) μ) (hY : HasLaw Y Po(R, r₂) μ) :
    HasLaw (X + Y) Po(R, r₁ + r₂) μ :=
  hXY.hasLaw_add_map_cast_poissonMeasure hX hY

/-- **Convolution of Binomial distributions**:
`Bin(n₁, p) ∗ Bin(n₂, p) = Bin(n₁ + n₂, p)`. -/
theorem binomial_conv (n₁ n₂ : ℕ) (p : unitInterval) :
    Bin(n₁, p) ∗ Bin(n₂, p) = Bin(n₁ + n₂, p) :=
  TauCeti.Probability.binomial_conv_binomial n₁ n₂ p

/-- **Additive closure of independent Binomial random variables** (over `ℕ`):
If `X ~ Bin(n₁, p)` and `Y ~ Bin(n₂, p)` are independent, then `X + Y ~ Bin(n₁ + n₂, p)`. -/
theorem hasLaw_add_binomial {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n₁ n₂ : ℕ} {p : unitInterval} {X Y : Ω → ℕ}
    (hXY : IndepFun X Y μ) (hX : HasLaw X Bin(n₁, p) μ) (hY : HasLaw Y Bin(n₂, p) μ) :
    HasLaw (X + Y) Bin(n₁ + n₂, p) μ := by
  rw [← TauCeti.Probability.binomial_conv_binomial]
  exact hXY.hasLaw_add hX hY

/-- **Additive closure of independent Binomial random variables** (cast to a semiring `R`):
If `X ~ Bin(R, n₁, p)` and `Y ~ Bin(R, n₂, p)` are independent, then
`X + Y ~ Bin(R, n₁ + n₂, p)`. -/
theorem hasLaw_add_map_cast_binomial {Ω R : Type*} [MeasurableSpace Ω]
    [MeasurableSpace R] [AddMonoidWithOne R] [MeasurableAdd₂ R]
    {μ : Measure Ω} {n₁ n₂ : ℕ} {p : unitInterval} {X Y : Ω → R}
    (hXY : IndepFun X Y μ) (hX : HasLaw X Bin(R, n₁, p) μ) (hY : HasLaw Y Bin(R, n₂, p) μ) :
    HasLaw (X + Y) Bin(R, n₁ + n₂, p) μ := by
  have hcast1 : IsProbabilityMeasure Bin(R, n₁, p) :=
    (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance
  have hcast2 : IsProbabilityMeasure Bin(R, n₂, p) :=
    (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance
  have hconv : Bin(R, n₁, p) ∗ Bin(R, n₂, p) = Bin(R, n₁ + n₂, p) := by
    rw [← Nat.coe_castAddMonoidHom, ← Measure.map_conv_addMonoidHom _ (by fun_prop),
      TauCeti.Probability.binomial_conv_binomial]
  rw [← hconv]
  exact hXY.hasLaw_add hX hY

end NamedDistributions

section JointAndTransformations

/-! ### Definition 2.29, Theorem 2.30 & §2.11: Joint Distributions, Independence & Transforms -/

/-- **Product characterization of independence** (Wasserman, Definition 2.29):
For a.e.-measurable random variables `X` and `Y` on a probability space, `X` and `Y` are
independent iff their joint law equals the product of their marginal laws. -/
theorem indepFun_iff_map_prod_eq_prod_map {Ω α β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → α} {Y : Ω → β} (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ) :
    IndepFun X Y μ ↔ μ.map (fun ω ↦ (X ω, Y ω)) = (μ.map X).prod (μ.map Y) :=
  ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map hX hY

/-- **Joint CDF factorization under independence** (Wasserman, Definition 2.29):
If `X, Y : Ω → ℝ` are independent and a.e.-measurable under a probability measure `μ`, then
`ℙ(X ≤ x, Y ≤ y) = F_X(x) * F_Y(y)`. -/
theorem cdf_joint_eq_mul_of_indepFun {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ} (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    (hXY : IndepFun X Y μ) (x y : ℝ) :
    (μ.map (fun ω ↦ (X ω, Y ω))).real (Set.Iic x ×ˢ Set.Iic y) =
      cdf (μ.map X) x * cdf (μ.map Y) y := by
  have : IsProbabilityMeasure (μ.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
  have : IsProbabilityMeasure (μ.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY).mpr inferInstance
  rw [(indepFun_iff_map_prod_eq_prod_map hX hY).mp hXY, measureReal_def,
    Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
    ProbabilityTheory.cdf_eq_real, ProbabilityTheory.cdf_eq_real]

/-- **Joint density factorization under independence** (Wasserman, Theorem 2.30):
If `X` and `Y` are independent a.e.-measurable random variables with densities `f` wrt `μX`
and `g` wrt `μY` (`[SFinite μY]`), then `(X, Y)` has product density `z ↦ f z.1 * g z.2`
with respect to `μX.prod μY`. -/
theorem hasDensity_prod_of_indepFun {Ω α β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {μX : Measure α} {μY : Measure β} [SFinite μY]
    {X : Ω → α} {Y : Ω → β} {f : α → ℝ} {g : β → ℝ}
    (hXm : AEMeasurable X μ) (hYm : AEMeasurable Y μ)
    (hXY : IndepFun X Y μ)
    (hXf : TauCeti.HasDensity (μ.map X) μX f)
    (hYg : TauCeti.HasDensity (μ.map Y) μY g) :
    TauCeti.HasDensity (μ.map fun ω ↦ (X ω, Y ω)) (μX.prod μY)
      (fun z ↦ f z.1 * g z.2) := by
  have hf_nn : ∀ᵐ z ∂(μX.prod μY), 0 ≤ f z.1 :=
    Measure.quasiMeasurePreserving_fst.ae hXf.ae_nonneg
  have hg_nn : ∀ᵐ z ∂(μX.prod μY), 0 ≤ g z.2 :=
    Measure.quasiMeasurePreserving_snd.ae hYg.ae_nonneg
  refine ⟨(hXf.measurable.comp measurable_fst).mul (hYg.measurable.comp measurable_snd), ?_, ?_⟩
  · filter_upwards [hf_nn, hg_nn] with z hfz hgz
    exact mul_nonneg hfz hgz
  · rw [hXY.map_prod_eq_prod_map_map hXm hYm, hXf.eq_withDensity, hYg.eq_withDensity,
      prod_withDensity₀ hXf.measurable.ennreal_ofReal.aemeasurable
        hYg.measurable.ennreal_ofReal.aemeasurable]
    refine withDensity_congr_ae ?_
    filter_upwards [hf_nn] with z hfz
    exact (ENNReal.ofReal_mul hfz).symm

/-- **Joint density of finitely many independent random variables**:
If `(X i)` are mutually independent a.e.-measurable random variables with densities `f i`
with respect to σ-finite reference measures `μ₀ i`, then `ω ↦ (fun i ↦ X i ω)` has product
density `x ↦ ∏ i, f i (x i)` with respect to `Measure.pi μ₀`. -/
theorem hasDensity_pi_of_iIndepFun {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {μ₀ : ∀ i, Measure (α i)} [∀ i, SigmaFinite (μ₀ i)]
    {X : ∀ i, Ω → α i} {f : ∀ i, α i → ℝ}
    (hXm : ∀ i, AEMeasurable (X i) μ)
    (hX : iIndepFun X μ)
    (hXf : ∀ i, TauCeti.HasDensity (μ.map (X i)) (μ₀ i) (f i)) :
    TauCeti.HasDensity (μ.map fun ω i ↦ X i ω) (Measure.pi μ₀)
      (fun x ↦ ∏ i, f i (x i)) := by
  rw [hX.map_fun_eq_pi_map hXm]
  exact TauCeti.HasDensity.pi hXf

/-- **CDF under a strictly increasing transformation** (Wasserman, Section 2.11):
For any strictly monotone map `g : ℝ → ℝ` (automatically Borel measurable),
`cdf (μ.map g) (g x) = cdf μ x`. -/
theorem cdf_strictMono_transform (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {g : ℝ → ℝ} (hg : StrictMono g) (x : ℝ) :
    cdf (μ.map g) (g x) = cdf μ x := by
  have hgm : AEMeasurable g μ := hg.monotone.measurable.aemeasurable
  have hpre : g ⁻¹' Set.Iic (g x) = Set.Iic x := by
    ext y
    exact hg.le_iff_le
  rw [Measure.cdf_map μ g hgm, hpre, ProbabilityTheory.cdf_eq_real]

/-- **Lower boundary value of CDF under a strictly monotone transform**:
If `g : ℝ → ℝ` is strictly monotone and `y` lies strictly below the range of `g`, then
`cdf (μ.map g) y = 0`. -/
theorem cdf_strictMono_eq_zero_of_forall_lt (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {g : ℝ → ℝ} (hg : StrictMono g) {y : ℝ} (hy : ∀ x, y < g x) :
    cdf (μ.map g) y = 0 := by
  have hgm : AEMeasurable g μ := hg.monotone.measurable.aemeasurable
  have hpre : g ⁻¹' Set.Iic y = ∅ :=
    Set.eq_empty_of_forall_notMem fun x hx ↦ (hy x).not_ge hx
  rw [Measure.cdf_map μ g hgm, hpre, measureReal_empty]

/-- **Upper boundary value of CDF under a strictly monotone transform**:
If `g : ℝ → ℝ` is strictly monotone and `y` bounds the range of `g` from above, then
`cdf (μ.map g) y = 1`. -/
theorem cdf_strictMono_eq_one_of_forall_le (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {g : ℝ → ℝ} (hg : StrictMono g) {y : ℝ} (hy : ∀ x, g x ≤ y) :
    cdf (μ.map g) y = 1 := by
  have hgm : AEMeasurable g μ := hg.monotone.measurable.aemeasurable
  have hpre : g ⁻¹' Set.Iic y = Set.univ := Set.eq_univ_of_forall hy
  rw [Measure.cdf_map μ g hgm, hpre, probReal_univ]

/-- **CDF under an order isomorphism of `ℝ`**:
For any `e : ℝ ≃o ℝ`, `cdf (μ.map e) y = cdf μ (e.symm y)`. -/
theorem cdf_orderIso_transform (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (e : ℝ ≃o ℝ) (y : ℝ) :
    cdf (μ.map e) y = cdf μ (e.symm y) :=
  Measure.cdf_map_orderIso μ e y

/-- **Affine change of variables for real densities** (Wasserman, Section 2.11):
If `ν` has Lebesgue density `f`, `a ≠ 0`, and `b : ℝ`, then pushing `ν` forward along
`x ↦ a * x + b` yields the Lebesgue density `y ↦ |a|⁻¹ * f ((y - b) / a)`. -/
theorem hasDensity_affine_of_hasDensity {ν : Measure ℝ} {f : ℝ → ℝ}
    (hf : TauCeti.HasDensity ν volume f) {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    TauCeti.HasDensity (ν.map (fun x ↦ a * x + b)) volume
      (fun y ↦ |a|⁻¹ * f ((y - b) / a)) := by
  have hqmp : QuasiMeasurePreserving (fun y : ℝ ↦ (y - b) / a) volume volume := by
    have hfun : (fun y : ℝ ↦ (y - b) / a) = (a⁻¹ • ·) ∘ (· + (-b)) := by
      ext y
      simp only [Function.comp_apply, smul_eq_mul]
      ring
    rw [hfun]
    have hadd : QuasiMeasurePreserving (fun y : ℝ ↦ y + (-b)) volume volume :=
      ⟨(measurable_id.add_const (-b)).aemeasurable,
        by rw [map_add_right_eq_self (volume : Measure ℝ) (-b)]⟩
    exact (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (inv_ne_zero ha)).comp hadd
  refine ⟨measurable_const.mul (hf.measurable.comp ((measurable_id.sub_const b).div_const a)),
    ?_, ?_⟩
  · filter_upwards [hqmp.ae hf.ae_nonneg] with y hy
    exact mul_nonneg (inv_nonneg.mpr (abs_nonneg a)) hy
  · have haff : (fun x : ℝ ↦ a * x + b) = fun x ↦ b + a * x := by
      ext x
      ring
    rw [haff, hf.eq_withDensity, TauCeti.Probability.map_affine_withDensity_volume _ ha]
    refine withDensity_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp only [TauCeti.Probability.affineDensity_apply,
      ENNReal.ofReal_mul (inv_nonneg.mpr (abs_nonneg a))]

/-- **Smooth 1D change of variables for real densities** (Wasserman, Section 2.11):
If `ν` has Lebesgue density `f` and `e : ℝ ≃ᵐ ℝ` has inverse `e.symm` with measurable
everywhere-defined derivative `h'`, then `ν.map e` has Lebesgue density
`y ↦ |h' y| * f (e.symm y)`. -/
theorem hasDensity_map_equiv_of_hasDerivAt {ν : Measure ℝ} {f : ℝ → ℝ}
    (hf : TauCeti.HasDensity ν volume f) (e : ℝ ≃ᵐ ℝ) {h' : ℝ → ℝ}
    (hh'm : Measurable h') (hh' : ∀ y, HasDerivAt e.symm (h' y) y) :
    TauCeti.HasDensity (ν.map e) volume (fun y ↦ |h' y| * f (e.symm y)) := by
  let N : Set ℝ := {x | f x < 0}
  have hNm : MeasurableSet N := hf.measurable measurableSet_Iio
  have hN0 : volume N = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hf.ae_nonneg] with x hx
    exact not_lt.mpr hx
  have hpre_zero : ∀ᵐ y ∂volume, y ∈ e.symm ⁻¹' N → h' y = 0 := by
    have hlint : ∫⁻ y in e.symm ⁻¹' N, ENNReal.ofReal |h' y| = 0 := by
      have himg : e.symm '' (e.symm ⁻¹' N) = N := e.symm.surjective.image_preimage N
      rw [← hN0, ← setLIntegral_one, ← himg, lintegral_image_eq_lintegral_abs_deriv_mul
        (e.symm.measurable hNm) (fun y _ ↦ (hh' y).hasDerivWithinAt) e.symm.injective.injOn]
      simp
    have hlin_zero : (fun y ↦ ENNReal.ofReal |h' y|) =ᵐ[volume.restrict (e.symm ⁻¹' N)] 0 :=
      (lintegral_eq_zero_iff (continuous_abs.measurable.comp hh'm).ennreal_ofReal).mp hlint
    have hlin_mem : ∀ᵐ y ∂volume.restrict (e.symm ⁻¹' N), ENNReal.ofReal |h' y| = 0 :=
      hlin_zero
    rw [ae_restrict_iff' (e.symm.measurable hNm)] at hlin_mem
    filter_upwards [hlin_mem] with y hy hyN
    have hof : ENNReal.ofReal |h' y| = 0 := hy hyN
    rwa [ENNReal.ofReal_eq_zero, abs_nonpos_iff] at hof
  refine ⟨(continuous_abs.measurable.comp hh'm).mul
    (hf.measurable.comp e.symm.measurable), ?_, ?_⟩
  · filter_upwards [hpre_zero] with y hy
    by_cases hyN : y ∈ e.symm ⁻¹' N
    · simp [hy hyN]
    · have hfy : 0 ≤ f (e.symm y) := not_lt.mp hyN
      exact mul_nonneg (abs_nonneg _) hfy
  · have hmap := TauCeti.MeasureTheory.map_withDensity_abs_deriv_mul
      (s := Set.univ) (f := fun x ↦ ENNReal.ofReal (f x)) (φ := e.symm) (φ' := h')
      MeasurableSet.univ (fun y _ ↦ (hh' y).hasDerivWithinAt) e.symm.injective.injOn
    rw [Measure.restrict_univ, Set.image_univ, e.symm.surjective.range_eq,
      Measure.restrict_univ] at hmap
    have hpush := congrArg (Measure.map e) hmap
    rw [Measure.map_map e.measurable e.symm.measurable] at hpush
    have hid : (e : ℝ → ℝ) ∘ e.symm = id := by
      ext y
      exact e.apply_symm_apply y
    rw [hid, Measure.map_id] at hpush
    rw [hf.eq_withDensity, ← hpush]
    refine withDensity_congr_ae (ae_of_all _ fun y ↦ ?_)
    exact (ENNReal.ofReal_mul (abs_nonneg _)).symm

end JointAndTransformations

end AllOfStatistics.Ch02
