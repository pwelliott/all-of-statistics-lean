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
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Quantile
public import TauCeti.Statistics.Experiments.Density
import Mathlib.MeasureTheory.Integral.Prod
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

/-- **Open interval probability under continuous CDF** (Wasserman, Lemma 2.15 (iv)):
When `cdf μ` is continuous, `ℙ(a < X < b) = F(b) - F(a)` for all `a ≤ b`. -/
theorem prob_Ioo_eq_cdf_sub_of_continuous_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ)) {a b : ℝ} (hab : a ≤ b) :
    μ.real (Set.Ioo a b) = cdf μ b - cdf μ a := by
  have : NullSingletonClass μ := (Measure.continuous_cdf_iff μ).mp hcont
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  · have hunion : Set.Ioc a b = Set.Ioo a b ∪ {b} := by
      ext x
      simp only [Set.mem_Ioc, Set.mem_union, Set.mem_Ioo, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hx1, hx2⟩
        rcases hx2.lt_or_eq with hx2' | rfl
        · exact Or.inl ⟨hx1, hx2'⟩
        · exact Or.inr rfl
      · rintro (⟨hx1, hx2⟩ | rfl)
        · exact ⟨hx1, hx2.le⟩
        · exact ⟨hlt, le_rfl⟩
    have hdisj : Disjoint (Set.Ioo a b) {b} :=
      Set.disjoint_singleton_right.mpr (Set.notMem_Ioo_of_ge le_rfl)
    have hsing : μ.real {b} = 0 := by simp [measureReal_def, measure_singleton b]
    rw [← prob_Ioc_eq_cdf_sub μ hab, hunion,
      measureReal_union hdisj (measurableSet_singleton b), hsing, add_zero]

/-- **Left-closed, right-open interval probability under continuous CDF**
(Wasserman, Lemma 2.15 (iv)): when `cdf μ` is continuous, `ℙ(a ≤ X < b) = F(b) - F(a)`
for all `a ≤ b`. -/
theorem prob_Ico_eq_cdf_sub_of_continuous_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ)) {a b : ℝ} (hab : a ≤ b) :
    μ.real (Set.Ico a b) = cdf μ b - cdf μ a := by
  have : NullSingletonClass μ := (Measure.continuous_cdf_iff μ).mp hcont
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  · have hunion : Set.Ico a b = {a} ∪ Set.Ioo a b := by
      ext x
      simp only [Set.mem_Ico, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioo]
      constructor
      · rintro ⟨hx1, hx2⟩
        rcases hx1.eq_or_lt with rfl | hx1'
        · exact Or.inl rfl
        · exact Or.inr ⟨hx1', hx2⟩
      · rintro (rfl | ⟨hx1, hx2⟩)
        · exact ⟨le_rfl, hlt⟩
        · exact ⟨hx1.le, hx2⟩
    have hdisj : Disjoint {a} (Set.Ioo a b) :=
      Set.disjoint_singleton_left.mpr (Set.notMem_Ioo_of_le le_rfl)
    have hsing : μ.real {a} = 0 := by simp [measureReal_def, measure_singleton a]
    rw [hunion, measureReal_union hdisj measurableSet_Ioo, hsing, zero_add,
      prob_Ioo_eq_cdf_sub_of_continuous_cdf μ hcont hab]

/-- **Closed interval probability under continuous CDF** (Wasserman, Lemma 2.15 (iv)):
When `cdf μ` is continuous, `ℙ(a ≤ X ≤ b) = F(b) - F(a)` for all `a ≤ b`. -/
theorem prob_Icc_eq_cdf_sub_of_continuous_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ)) {a b : ℝ} (hab : a ≤ b) :
    μ.real (Set.Icc a b) = cdf μ b - cdf μ a := by
  have : NullSingletonClass μ := (Measure.continuous_cdf_iff μ).mp hcont
  have hsing : μ.real {a} = 0 := by simp [measureReal_def, measure_singleton a]
  rcases hab.eq_or_lt with rfl | hlt
  · simpa using hsing
  · have hunion : Set.Icc a b = {a} ∪ Set.Ioc a b := by
      ext x
      simp only [Set.mem_Icc, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioc]
      constructor
      · rintro ⟨hx1, hx2⟩
        rcases hx1.eq_or_lt with rfl | hx1'
        · exact Or.inl rfl
        · exact Or.inr ⟨hx1', hx2⟩
      · rintro (rfl | ⟨hx1, hx2⟩)
        · exact ⟨le_rfl, hlt.le⟩
        · exact ⟨hx1.le, hx2⟩
    have hdisj : Disjoint {a} (Set.Ioc a b) :=
      Set.disjoint_singleton_left.mpr (Set.notMem_Ioc_of_le le_rfl)
    rw [hunion, measureReal_union hdisj measurableSet_Ioc, hsing, zero_add,
      prob_Ioc_eq_cdf_sub μ hab]

/-- **All four interval probabilities coincide under continuous CDF**
(Wasserman, Lemma 2.15 (iv)): for continuous `cdf μ` and `a ≤ b`,
`ℙ(a < X < b) = ℙ(a ≤ X < b) = ℙ(a < X ≤ b) = ℙ(a ≤ X ≤ b) = F(b) - F(a)`. -/
theorem prob_intervals_eq_cdf_sub_of_continuous_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ)) {a b : ℝ} (hab : a ≤ b) :
    μ.real (Set.Ioo a b) = cdf μ b - cdf μ a ∧
      μ.real (Set.Ico a b) = cdf μ b - cdf μ a ∧
      μ.real (Set.Ioc a b) = cdf μ b - cdf μ a ∧
      μ.real (Set.Icc a b) = cdf μ b - cdf μ a :=
  ⟨prob_Ioo_eq_cdf_sub_of_continuous_cdf μ hcont hab,
    prob_Ico_eq_cdf_sub_of_continuous_cdf μ hcont hab,
    prob_Ioc_eq_cdf_sub μ hab,
    prob_Icc_eq_cdf_sub_of_continuous_cdf μ hcont hab⟩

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

/-- **Random Variable** (Wasserman, Definition 2.1):
a real-valued function `X : Ω → ℝ` is a random variable iff it is measurable. -/
def IsRandomVariable {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) : Prop :=
  Measurable X

/-- **Measurability Characterization of a Random Variable** (Wasserman, Definition 2.1):
`X : Ω → ℝ` is measurable iff every sublevel set `{ω | X ω ≤ x}` (`X ⁻¹' (-∞, x]`) is
measurable. -/
theorem isRandomVariable_iff_preimage_Iic {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) :
    IsRandomVariable X ↔ ∀ x : ℝ, MeasurableSet {ω | X ω ≤ x} := by
  constructor
  · intro h x
    exact h measurableSet_Iic
  · intro h
    have hborel : (inferInstance : MeasurableSpace ℝ) =
        MeasurableSpace.generateFrom (Set.range Set.Iic) :=
      (BorelSpace.measurable_eq (α := ℝ)).trans (borel_eq_generateFrom_Iic ℝ)
    have hm : @Measurable Ω ℝ inferInstance
        (MeasurableSpace.generateFrom (Set.range Set.Iic)) X := by
      refine measurable_generateFrom ?_
      rintro _ ⟨x, rfl⟩
      exact h x
    rwa [← hborel] at hm

/-- **Stieltjes Converse / CDF Existence & Uniqueness** (Wasserman, Theorem 2.8 sufficiency):
any monotone, right-continuous function `F : ℝ → ℝ` with limits `0` at `-∞` and `1` at `+∞`
is the CDF of a unique probability measure on `ℝ`. -/
theorem exists_unique_measure_cdf_eq {F : ℝ → ℝ}
    (hmono : Monotone F)
    (hrc : ∀ x, ContinuousWithinAt F (Set.Ici x) x)
    (hbot : Tendsto F atBot (𝓝 0))
    (htop : Tendsto F atTop (𝓝 1)) :
    ∃! μ : Measure ℝ, IsProbabilityMeasure μ ∧ ∀ x, cdf μ x = F x := by
  let f : StieltjesFunction ℝ := ⟨F, hmono, hrc⟩
  have hprob : IsProbabilityMeasure f.measure :=
    ⟨by rw [f.measure_univ hbot htop, sub_zero, ENNReal.ofReal_one]⟩
  have hcdf : cdf f.measure = f :=
    ProbabilityTheory.cdf_measure_stieltjesFunction f hbot htop
  refine ⟨f.measure, ⟨hprob, fun x ↦ congrArg (· x) hcdf⟩, fun ν ⟨hν, hνF⟩ ↦ ?_⟩
  exact Measure.eq_of_cdf ν f.measure
    (StieltjesFunction.ext fun x ↦ (hνF x).trans (congrArg (· x) hcdf).symm)

/-- **Full Characterization of a CDF** (Wasserman, Theorem 2.8):
`F : ℝ → ℝ` is the CDF of some probability measure on `ℝ` iff `F` is monotone nondecreasing,
right-continuous everywhere, tends to `0` at `-∞`, and tends to `1` at `+∞`. -/
theorem cdf_characterization (F : ℝ → ℝ) :
    (∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ ∀ x, cdf μ x = F x) ↔
      Monotone F ∧ (∀ x, ContinuousWithinAt F (Set.Ici x) x) ∧
        Tendsto F atBot (𝓝 0) ∧ Tendsto F atTop (𝓝 1) := by
  constructor
  · rintro ⟨μ, _, hμF⟩
    rw [show F = cdf μ from funext fun x ↦ (hμF x).symm]
    exact ⟨cdf_mono μ, cdf_right_continuous μ, cdf_tendsto_atBot μ, cdf_tendsto_atTop μ⟩
  · rintro ⟨hmono, hrc, hbot, htop⟩
    obtain ⟨μ, hμ, _⟩ := exists_unique_measure_cdf_eq hmono hrc hbot htop
    exact ⟨μ, hμ⟩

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

section DiscretePMFAndConditional

/-! ### Definitions 2.9, 2.23, 2.35 & Theorem 2.41: Discrete RVs, PMFs, Conditionals & IID -/

/-- **Probability Mass Function (PMF)** of a random variable `X : Ω → α` under `μ`
(Wasserman, Definition 2.9): `f_X(x) = ℙ(X = x)`. -/
noncomputable def pmf {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (μ : Measure Ω) (X : Ω → α) (x : α) : ℝ :=
  (μ.map X).real {x}

/-- **Discrete Random Variable** (Wasserman, Definition 2.9):
`X` is discrete under `μ` if `μ` is a probability measure, `X` is `μ`-a.e. measurable,
and its pushforward law `μ.map X` is concentrated on a countable set `s`. -/
def IsDiscreteRV {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (μ : Measure Ω) (X : Ω → α) : Prop :=
  IsProbabilityMeasure μ ∧ AEMeasurable X μ ∧ ∃ s : Set α, s.Countable ∧ (μ.map X) sᶜ = 0

theorem pmf_nonneg {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (μ : Measure Ω) (X : Ω → α) (x : α) : 0 ≤ pmf μ X x :=
  measureReal_nonneg

theorem pmf_le_one {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → α)
    (hX : AEMeasurable X μ) (x : α) : pmf μ X x ≤ 1 := by
  have hprob : IsProbabilityMeasure (μ.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
  exact measureReal_le_one

theorem pmf_eq_measureReal {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure Ω) {X : Ω → α}
    (hX : AEMeasurable X μ) (x : α) :
    pmf μ X x = μ.real {ω | X ω = x} := by
  rw [pmf, measureReal_def, Measure.map_apply_of_aemeasurable hX (measurableSet_singleton x)]
  rfl

/-- **Normalization of a PMF on a Countable Support** (Wasserman, Definition 2.9):
the PMF of a discrete random variable sums to `1` over any countable support `s`. -/
theorem hasSum_pmf_of_countable_support {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → α} (hX : AEMeasurable X μ) {s : Set α} (hs_count : s.Countable)
    (hs_null : (μ.map X) sᶜ = 0) :
    HasSum (fun x : s ↦ pmf μ X x.val) 1 := by
  have hprob : IsProbabilityMeasure (μ.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
  have hsc : Countable s := hs_count.to_subtype
  have hm_s : (μ.map X) s = 1 := by
    have hcomp := measure_compl hs_count.measurableSet (measure_ne_top (μ.map X) s)
    rw [hs_null, measure_univ] at hcomp
    exact le_antisymm ((measure_mono (Set.subset_univ _)).trans_eq measure_univ)
      (tsub_eq_zero_iff_le.mp hcomp.symm)
  have hu : s = ⋃ x : s, ({x.val} : Set α) := by
    ext a
    simp
  have hdisj : Pairwise (fun x y : s ↦ Disjoint ({x.val} : Set α) {y.val}) := by
    intro x y hxy
    rw [Set.disjoint_singleton]
    exact fun h ↦ hxy (Subtype.ext h)
  have h_eq : (μ.map X) (⋃ x : s, ({x.val} : Set α)) = ∑' x : s, (μ.map X) {x.val} :=
    measure_iUnion hdisj fun x ↦ measurableSet_singleton x.val
  have htsum_eq : ∑' x : s, (μ.map X) {x.val} = 1 := by
    rw [← h_eq, ← hu, hm_s]
  have htsum_real : ∑' x : s, ((μ.map X) {x.val}).toReal = 1 := by
    have htr := ENNReal.tsum_toReal_eq (f := fun x : s ↦ (μ.map X) {x.val})
      fun x ↦ measure_ne_top (μ.map X) {x.val}
    rw [← htr, htsum_eq, ENNReal.toReal_one]
  have hhas := ENNReal.hasSum_toReal (by rw [htsum_eq]; exact ENNReal.one_ne_top)
  rwa [htsum_real] at hhas

theorem tsum_pmf_of_countable_support {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → α} (hX : AEMeasurable X μ) {s : Set α} (hs_count : s.Countable)
    (hs_null : (μ.map X) sᶜ = 0) :
    (∑' x : s, pmf μ X x.val) = 1 :=
  (hasSum_pmf_of_countable_support hX hs_count hs_null).tsum_eq

theorem IsDiscreteRV.isProbabilityMeasure {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} {X : Ω → α} (h : IsDiscreteRV μ X) : IsProbabilityMeasure μ :=
  h.1

theorem IsDiscreteRV.aemeasurable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} {X : Ω → α} (h : IsDiscreteRV μ X) : AEMeasurable X μ :=
  h.2.1

/-- **PMF Normalization Directly from `IsDiscreteRV`** (Wasserman, Definition 2.9):
For any discrete random variable `X`, `HasSum (fun x : α ↦ pmf μ X x) 1`. -/
theorem hasSum_pmf_of_isDiscreteRV {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ : Measure Ω} {X : Ω → α} (h : IsDiscreteRV μ X) :
    HasSum (fun x : α ↦ pmf μ X x) 1 := by
  obtain ⟨hprob, hX, s, hs_count, hs_null⟩ := h
  have : IsProbabilityMeasure μ := hprob
  have hsub := hasSum_pmf_of_countable_support hX hs_count hs_null
  refine (hasSum_subtype_iff_of_support_subset ?_).mp hsub
  intro x hx
  by_contra hxs
  have h0 : (μ.map X) {x} = 0 :=
    measure_mono_null (Set.singleton_subset_iff.mpr hxs) hs_null
  exact hx (by simp [pmf, measureReal_def, h0])

/-- **PMF Total Mass One Directly from `IsDiscreteRV`** (Wasserman, Definition 2.9):
For any discrete random variable `X`, `∑' x : α, pmf μ X x = 1`. -/
theorem tsum_pmf_of_isDiscreteRV {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ : Measure Ω} {X : Ω → α} (h : IsDiscreteRV μ X) :
    (∑' x : α, pmf μ X x) = 1 :=
  (hasSum_pmf_of_isDiscreteRV h).tsum_eq

/-- A function that is not `μ`-a.e. measurable is not a discrete random variable. -/
theorem not_isDiscreteRV_of_not_aemeasurable {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {μ : Measure Ω} {X : Ω → α} (hX : ¬ AEMeasurable X μ) :
    ¬ IsDiscreteRV μ X :=
  fun h ↦ hX h.2.1

/-- A random variable whose law has no atoms is not discrete. -/
theorem not_isDiscreteRV_of_noAtoms {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} {X : Ω → α} [NullSingletonClass (μ.map X)] :
    ¬ IsDiscreteRV μ X := by
  rintro ⟨hprob, hX, s, hs_count, hs_null⟩
  have : IsProbabilityMeasure μ := hprob
  have : IsProbabilityMeasure (μ.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX).mpr hprob
  have hs_zero : (μ.map X) s = 0 := hs_count.measure_zero (μ.map X)
  have h1 : (1 : ℝ≥0∞) ≤ (μ.map X) s + (μ.map X) sᶜ := by
    calc (1 : ℝ≥0∞) = (μ.map X) Set.univ := measure_univ.symm
      _ ≤ (μ.map X) (s ∪ sᶜ) := measure_mono (Set.union_compl_self s).symm.subset
      _ ≤ (μ.map X) s + (μ.map X) sᶜ := measure_union_le s sᶜ
  simp [hs_zero, hs_null] at h1

/-- **Joint PMF** of `(X, Y)` under `μ` (Wasserman, Definition 2.22). -/
noncomputable def jointPMF {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure Ω) (X : Ω → α) (Y : Ω → β) (x : α) (y : β) : ℝ :=
  (μ.map fun ω ↦ (X ω, Y ω)).real {(x, y)}

/-- **Marginal PMF via Summing Out `Y`** (Wasserman, Definition 2.23):
for countable codomain `β`, `f_X(x) = ∑' y, f_{X,Y}(x, y)`. -/
theorem marginalPMF_fst_eq_tsum {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [Countable β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → α} {Y : Ω → β}
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ) (x : α) :
    pmf μ X x = ∑' y : β, jointPMF μ X Y x y := by
  have hXY : AEMeasurable (fun ω ↦ (X ω, Y ω)) μ := hX.prodMk hY
  have hprobXY : IsProbabilityMeasure (μ.map fun ω ↦ (X ω, Y ω)) :=
    (Measure.isProbabilityMeasure_map_iff hXY).mpr inferInstance
  have hset : ({x} : Set α) ×ˢ (Set.univ : Set β) = ⋃ y : β, ({(x, y)} : Set (α × β)) := by
    ext ⟨a, b⟩
    simp only [Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, and_true,
      Set.mem_iUnion, Prod.mk.injEq]
    exact ⟨fun h ↦ ⟨b, h, rfl⟩, fun ⟨_, ha, _⟩ ↦ ha⟩
  have hdisj : Pairwise (fun y₁ y₂ : β ↦ Disjoint ({(x, y₁)} : Set (α × β)) {(x, y₂)}) := by
    intro y₁ y₂ hy
    rw [Set.disjoint_singleton]
    exact fun h ↦ hy (congrArg Prod.snd h)
  have hpre : (fun ω ↦ (X ω, Y ω)) ⁻¹' (({x} : Set α) ×ˢ Set.univ) = X ⁻¹' {x} := by
    ext ω
    simp
  have h_enn : (μ.map X) {x} = ∑' y : β, (μ.map fun ω ↦ (X ω, Y ω)) {(x, y)} := by
    rw [Measure.map_apply_of_aemeasurable hX (measurableSet_singleton x), ← hpre,
      ← Measure.map_apply_of_aemeasurable hXY ((measurableSet_singleton x).prod .univ), hset]
    exact measure_iUnion hdisj fun y ↦ measurableSet_singleton (x, y)
  have hfin : ∀ y : β, (μ.map fun ω ↦ (X ω, Y ω)) {(x, y)} ≠ ⊤ := fun y ↦
    measure_ne_top _ _
  rw [pmf, measureReal_def, h_enn, ENNReal.tsum_toReal_eq hfin]
  rfl

/-- **Marginal PMF via Summing Out `X`** (Wasserman, Definition 2.23):
for countable codomain `α`, `f_Y(y) = ∑' x, f_{X,Y}(x, y)`. -/
theorem marginalPMF_snd_eq_tsum {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [Countable α]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → α} {Y : Ω → β}
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ) (y : β) :
    pmf μ Y y = ∑' x : α, jointPMF μ X Y x y := by
  have hXY : AEMeasurable (fun ω ↦ (X ω, Y ω)) μ := hX.prodMk hY
  have hprobXY : IsProbabilityMeasure (μ.map fun ω ↦ (X ω, Y ω)) :=
    (Measure.isProbabilityMeasure_map_iff hXY).mpr inferInstance
  have hset : (Set.univ : Set α) ×ˢ ({y} : Set β) = ⋃ x : α, ({(x, y)} : Set (α × β)) := by
    ext ⟨a, b⟩
    simp only [Set.mem_prod, Set.mem_univ, Set.mem_singleton_iff, true_and,
      Set.mem_iUnion, Prod.mk.injEq]
    exact ⟨fun h ↦ ⟨a, rfl, h⟩, fun ⟨_, _, hb⟩ ↦ hb⟩
  have hdisj : Pairwise (fun x₁ x₂ : α ↦ Disjoint ({(x₁, y)} : Set (α × β)) {(x₂, y)}) := by
    intro x₁ x₂ hx
    rw [Set.disjoint_singleton]
    exact fun h ↦ hx (congrArg Prod.fst h)
  have hpre : (fun ω ↦ (X ω, Y ω)) ⁻¹' (Set.univ ×ˢ ({y} : Set β)) = Y ⁻¹' {y} := by
    ext ω
    simp
  have h_enn : (μ.map Y) {y} = ∑' x : α, (μ.map fun ω ↦ (X ω, Y ω)) {(x, y)} := by
    rw [Measure.map_apply_of_aemeasurable hY (measurableSet_singleton y), ← hpre,
      ← Measure.map_apply_of_aemeasurable hXY (MeasurableSet.univ.prod (measurableSet_singleton y)),
      hset]
    exact measure_iUnion hdisj fun x ↦ measurableSet_singleton (x, y)
  have hfin : ∀ x : α, (μ.map fun ω ↦ (X ω, Y ω)) {(x, y)} ≠ ⊤ := fun x ↦
    measure_ne_top _ _
  rw [pmf, measureReal_def, h_enn, ENNReal.tsum_toReal_eq hfin]
  rfl

/-- **Conditional PMF** `f_{X|Y}(x | y) = f_{X,Y}(x, y) / f_Y(y)` (Wasserman, Definition 2.35).
Takes the junk value `0` when `f_Y(y) = 0`. -/
noncomputable def condPMF {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure Ω) (X : Ω → α) (Y : Ω → β) (x : α) (y : β) : ℝ :=
  jointPMF μ X Y x y / pmf μ Y y

theorem condPMF_nonneg {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure Ω) (X : Ω → α) (Y : Ω → β) (x : α) (y : β) :
    0 ≤ condPMF μ X Y x y :=
  div_nonneg measureReal_nonneg measureReal_nonneg

/-- **Conditional PMF Sums to `1`** (Wasserman, Definition 2.35):
for countable codomain `α` and `y` with `pmf μ Y y > 0`, `∑' x, f_{X|Y}(x | y) = 1`. -/
theorem tsum_condPMF_eq_one {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [Countable α]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → α} {Y : Ω → β}
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ) {y : β} (hy : 0 < pmf μ Y y) :
    (∑' x : α, condPMF μ X Y x y) = 1 := by
  simp_rw [condPMF, div_eq_mul_inv]
  rw [tsum_mul_right, ← marginalPMF_snd_eq_tsum hX hY y, mul_inv_cancel₀ hy.ne']

/-- **Joint Probability Density Function (PDF)** predicate for `(X, Y)`
(Wasserman, Definition 2.19): `f : ℝ × ℝ → ℝ` is a density of `(X, Y)` with respect to
Lebesgue product measure `volume.prod volume`. -/
def HasJointPDF {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X Y : Ω → ℝ) (f : ℝ × ℝ → ℝ) : Prop :=
  TauCeti.HasDensity (μ.map fun ω ↦ (X ω, Y ω)) (volume.prod volume) f

/-- **Probability of a Product Set via Joint PDF** (Wasserman, Definition 2.19):
if `(X, Y)` has joint PDF `f`, then `ℙ(X ∈ A, Y ∈ B) = ∫ x in A, ∫ y in B, f (x, y)`. -/
theorem prob_mem_prod_eq_integral_jointPDF {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ℝ} {f : ℝ × ℝ → ℝ}
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ) (hf : HasJointPDF μ X Y f)
    {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (μ.map fun ω ↦ (X ω, Y ω)).real (A ×ˢ B) = ∫ x in A, ∫ y in B, f (x, y) := by
  have hprobXY : IsProbabilityMeasure (μ.map fun ω ↦ (X ω, Y ω)) :=
    (Measure.isProbabilityMeasure_map_iff (hX.prodMk hY)).mpr inferInstance
  have hf_int : Integrable f (volume.prod volume) := hf.integrable
  rw [hf.measureReal_apply (hA.prod hB).nullMeasurableSet, setIntegral_prod f hf_int.integrableOn]

/-- **First Marginal PDF** `f_X(x) = ∫ y, f(x, y)` (Wasserman, Definition 2.25). -/
noncomputable def marginalPDF_fst (f : ℝ × ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y, f (x, y)

/-- **Second Marginal PDF** `f_Y(y) = ∫ x, f(x, y)` (Wasserman, Definition 2.25). -/
noncomputable def marginalPDF_snd (f : ℝ × ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ x, f (x, y)

/-- **First Marginal Has Density `marginalPDF_fst f`** (Wasserman, Definition 2.25). -/
theorem hasDensity_fst_marginalPDF {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ℝ} {f : ℝ × ℝ → ℝ}
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ) (hf : HasJointPDF μ X Y f) :
    TauCeti.HasDensity (μ.map X) volume (marginalPDF_fst f) := by
  have hprobXY : IsProbabilityMeasure (μ.map fun ω ↦ (X ω, Y ω)) :=
    (Measure.isProbabilityMeasure_map_iff (hX.prodMk hY)).mpr inferInstance
  have hf_int : Integrable f (volume.prod volume) := hf.integrable
  have h_ae_int : ∀ᵐ x ∂volume, Integrable (fun y ↦ f (x, y)) volume := hf_int.prod_right_ae
  have h_ae_nn : ∀ᵐ x ∂volume, ∀ᵐ y ∂volume, 0 ≤ f (x, y) := Measure.ae_ae_of_ae_prod hf.ae_nonneg
  have h_meas : Measurable (marginalPDF_fst f) :=
    hf.measurable.stronglyMeasurable.integral_prod_right'.measurable
  refine TauCeti.hasDensity_of_measure_apply_eq_setLIntegral h_meas ?_ fun {A} hA ↦ ?_
  · filter_upwards [h_ae_nn] with x hx
    exact integral_nonneg_of_ae hx
  · have hXY_m : AEMeasurable (fun ω ↦ (X ω, Y ω)) μ := hX.prodMk hY
    have hpre : (fun ω ↦ (X ω, Y ω)) ⁻¹' (A ×ˢ Set.univ) = X ⁻¹' A := by
      ext ω; simp
    have hprod : ∫⁻ z in A ×ˢ Set.univ, ENNReal.ofReal (f z) ∂(volume.prod volume) =
        ∫⁻ x in A, ∫⁻ y, ENNReal.ofReal (f (x, y)) ∂volume ∂volume := by
      have hp := lintegral_prod (μ := volume.restrict A) (ν := volume.restrict Set.univ)
        (fun z ↦ ENNReal.ofReal (f z)) hf.measurable.ennreal_ofReal.aemeasurable
      rw [Measure.prod_restrict, Measure.restrict_univ] at hp
      exact hp
    calc (μ.map X) A = μ (X ⁻¹' A) := Measure.map_apply_of_aemeasurable hX hA
      _ = μ ((fun ω ↦ (X ω, Y ω)) ⁻¹' (A ×ˢ Set.univ)) := by rw [hpre]
      _ = (μ.map fun ω ↦ (X ω, Y ω)) (A ×ˢ Set.univ) :=
            (Measure.map_apply_of_aemeasurable hXY_m (hA.prod .univ)).symm
      _ = ∫⁻ z in A ×ˢ Set.univ, ENNReal.ofReal (f z) ∂(volume.prod volume) :=
            hf.measure_apply (hA.prod .univ)
      _ = ∫⁻ x in A, ∫⁻ y, ENNReal.ofReal (f (x, y)) ∂volume ∂volume := hprod
      _ = ∫⁻ x in A, ENNReal.ofReal (marginalPDF_fst f x) ∂volume := by
            refine setLIntegral_congr_fun_ae hA ?_
            filter_upwards [h_ae_int, h_ae_nn] with x hxi hxnn _
            rw [← ofReal_integral_eq_lintegral_ofReal hxi hxnn, marginalPDF_fst]

/-- **Second Marginal Has Density `marginalPDF_snd f`** (Wasserman, Definition 2.25). -/
theorem hasDensity_snd_marginalPDF {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ℝ} {f : ℝ × ℝ → ℝ}
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ) (hf : HasJointPDF μ X Y f) :
    TauCeti.HasDensity (μ.map Y) volume (marginalPDF_snd f) := by
  have hprobXY : IsProbabilityMeasure (μ.map fun ω ↦ (X ω, Y ω)) :=
    (Measure.isProbabilityMeasure_map_iff (hX.prodMk hY)).mpr inferInstance
  have hf_int : Integrable f (volume.prod volume) := hf.integrable
  have h_ae_int : ∀ᵐ y ∂volume, Integrable (fun x ↦ f (x, y)) volume := hf_int.prod_left_ae
  have h_ae_nn : ∀ᵐ y ∂volume, ∀ᵐ x ∂volume, 0 ≤ f (x, y) := by
    have hsw : ∀ᵐ z : ℝ × ℝ ∂(volume.prod volume), 0 ≤ f z.swap :=
      (Measure.measurePreserving_swap (μ := volume) (ν := volume)).quasiMeasurePreserving.ae
        (p := fun z : ℝ × ℝ ↦ 0 ≤ f z) hf.ae_nonneg
    exact Measure.ae_ae_of_ae_prod hsw
  have h_meas : Measurable (marginalPDF_snd f) :=
    hf.measurable.stronglyMeasurable.integral_prod_left'.measurable
  refine TauCeti.hasDensity_of_measure_apply_eq_setLIntegral h_meas ?_ fun {B} hB ↦ ?_
  · filter_upwards [h_ae_nn] with y hy
    exact integral_nonneg_of_ae hy
  · have hXY_m : AEMeasurable (fun ω ↦ (X ω, Y ω)) μ := hX.prodMk hY
    have hpre : (fun ω ↦ (X ω, Y ω)) ⁻¹' (Set.univ ×ˢ B) = Y ⁻¹' B := by
      ext ω; simp
    have hprod : ∫⁻ z in Set.univ ×ˢ B, ENNReal.ofReal (f z) ∂(volume.prod volume) =
        ∫⁻ y in B, ∫⁻ x, ENNReal.ofReal (f (x, y)) ∂volume ∂volume := by
      have hp := lintegral_prod_symm (μ := volume.restrict Set.univ) (ν := volume.restrict B)
        (fun z ↦ ENNReal.ofReal (f z)) hf.measurable.ennreal_ofReal.aemeasurable
      rw [Measure.prod_restrict, Measure.restrict_univ] at hp
      exact hp
    calc (μ.map Y) B = μ (Y ⁻¹' B) := Measure.map_apply_of_aemeasurable hY hB
      _ = μ ((fun ω ↦ (X ω, Y ω)) ⁻¹' (Set.univ ×ˢ B)) := by rw [hpre]
      _ = (μ.map fun ω ↦ (X ω, Y ω)) (Set.univ ×ˢ B) :=
            (Measure.map_apply_of_aemeasurable hXY_m (MeasurableSet.univ.prod hB)).symm
      _ = ∫⁻ z in Set.univ ×ˢ B, ENNReal.ofReal (f z) ∂(volume.prod volume) :=
            hf.measure_apply (MeasurableSet.univ.prod hB)
      _ = ∫⁻ y in B, ∫⁻ x, ENNReal.ofReal (f (x, y)) ∂volume ∂volume := hprod
      _ = ∫⁻ y in B, ENNReal.ofReal (marginalPDF_snd f y) ∂volume := by
            refine setLIntegral_congr_fun_ae hB ?_
            filter_upwards [h_ae_int, h_ae_nn] with y hyi hynn _
            rw [← ofReal_integral_eq_lintegral_ofReal hyi hynn, marginalPDF_snd]

/-- **Conditional PDF** `f_{X|Y}(x | y) = f(x, y) / f_Y(y)` (Wasserman, Definition 2.36).
Takes the junk value `0` when `f_Y(y) = 0`. -/
noncomputable def condPDF (f : ℝ × ℝ → ℝ) (x y : ℝ) : ℝ :=
  f (x, y) / marginalPDF_snd f y

theorem condPDF_nonneg {f : ℝ × ℝ → ℝ} (hf : ∀ x y, 0 ≤ f (x, y)) (x y : ℝ) :
    0 ≤ condPDF f x y :=
  div_nonneg (hf x y) (integral_nonneg fun x' ↦ hf x' y)

theorem integral_condPDF_eq_one {f : ℝ × ℝ → ℝ} {y : ℝ}
    (hy : 0 < marginalPDF_snd f y) :
    (∫ x, condPDF f x y) = 1 := by
  simp_rw [condPDF, div_eq_mul_inv]
  rw [integral_mul_const, ← marginalPDF_snd, mul_inv_cancel₀ hy.ne']

/-- **Factored Joint Density Implies Independence** (Wasserman, Theorem 2.30 converse):
if `(X, Y)` has product density `z ↦ f z.1 * g z.2` wrt `μX.prod μY`, and `X`, `Y` have
marginal densities `f`, `g` wrt `μX`, `μY`, then `X` and `Y` are independent. -/
theorem indepFun_of_hasDensity_prod {Ω α β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {μX : Measure α} {μY : Measure β} [SFinite μY]
    {X : Ω → α} {Y : Ω → β} {f : α → ℝ} {g : β → ℝ}
    (hXm : AEMeasurable X μ) (hYm : AEMeasurable Y μ)
    (hXf : TauCeti.HasDensity (μ.map X) μX f)
    (hYg : TauCeti.HasDensity (μ.map Y) μY g)
    (hXYf : TauCeti.HasDensity (μ.map fun ω ↦ (X ω, Y ω)) (μX.prod μY)
      (fun z ↦ f z.1 * g z.2)) :
    IndepFun X Y μ := by
  rw [indepFun_iff_map_prod_eq_prod_map hXm hYm, hXYf.eq_withDensity,
    hXf.eq_withDensity, hYg.eq_withDensity,
    prod_withDensity₀ hXf.measurable.ennreal_ofReal.aemeasurable
      hYg.measurable.ennreal_ofReal.aemeasurable]
  refine withDensity_congr_ae ?_
  have hf_nn : ∀ᵐ z ∂(μX.prod μY), 0 ≤ f z.1 :=
    Measure.quasiMeasurePreserving_fst.ae hXf.ae_nonneg
  filter_upwards [hf_nn] with z hfz
  exact ENNReal.ofReal_mul hfz

/-- **Joint Density Factorization Characterization of Independence** (Wasserman, Theorem 2.30):
two random variables `X`, `Y` with densities `f`, `g` are independent iff `(X, Y)` has joint
density `f(x) g(y)`. -/
theorem indepFun_iff_hasDensity_prod {Ω α β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {μX : Measure α} {μY : Measure β} [SFinite μY]
    {X : Ω → α} {Y : Ω → β} {f : α → ℝ} {g : β → ℝ}
    (hXm : AEMeasurable X μ) (hYm : AEMeasurable Y μ)
    (hXf : TauCeti.HasDensity (μ.map X) μX f)
    (hYg : TauCeti.HasDensity (μ.map Y) μY g) :
    IndepFun X Y μ ↔
      TauCeti.HasDensity (μ.map fun ω ↦ (X ω, Y ω)) (μX.prod μY) (fun z ↦ f z.1 * g z.2) :=
  ⟨fun h ↦ hasDensity_prod_of_indepFun hXm hYm h hXf hYg,
    fun h ↦ indepFun_of_hasDensity_prod hXm hYm hXf hYg h⟩

/-- **Product Factorization of Joint Density Implies Independence** (Wasserman, Theorem 2.33):
if `(X, Y)` has density `(x, y) ↦ g x * h y` wrt `μX.prod μY` with measurable nonnegative factors
`g` and `h` (`[SFinite μX] [SFinite μY]`), then `X` and `Y` are independent. -/
theorem indepFun_of_hasDensity_mul {Ω α β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {μX : Measure α} {μY : Measure β} [SFinite μX] [SFinite μY]
    {X : Ω → α} {Y : Ω → β} {g : α → ℝ} {h : β → ℝ}
    (hXm : AEMeasurable X μ) (hYm : AEMeasurable Y μ)
    (hgm : Measurable g) (hgnn : ∀ x, 0 ≤ g x)
    (hhm : Measurable h) (hhnn : ∀ y, 0 ≤ h y)
    (hXYf : TauCeti.HasDensity (μ.map fun ω ↦ (X ω, Y ω)) (μX.prod μY)
      (fun z ↦ g z.1 * h z.2)) :
    IndepFun X Y μ := by
  let IG : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (g x) ∂μX
  let IH : ℝ≥0∞ := ∫⁻ y, ENNReal.ofReal (h y) ∂μY
  have hXYm : AEMeasurable (fun ω ↦ (X ω, Y ω)) μ := hXm.prodMk hYm
  have hprobXY : IsProbabilityMeasure (μ.map fun ω ↦ (X ω, Y ω)) :=
    (Measure.isProbabilityMeasure_map_iff hXYm).mpr inferInstance
  have h_prod_one : IG * IH = 1 := by
    have h_univ := hXYf.measure_apply (MeasurableSet.univ (α := α × β))
    rw [measure_univ, Measure.restrict_univ] at h_univ
    simp_rw [ENNReal.ofReal_mul (hgnn _)] at h_univ
    rw [lintegral_prod_mul hgm.ennreal_ofReal.aemeasurable
      hhm.ennreal_ofReal.aemeasurable] at h_univ
    exact h_univ.symm
  have hIG_ne_top : IG ≠ ⊤ := by
    intro htop
    have hIH0 : IH ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at h_prod_one
      exact zero_ne_one h_prod_one
    rw [htop, ENNReal.top_mul hIH0] at h_prod_one
    exact ENNReal.top_ne_one h_prod_one
  have hIH_ne_top : IH ≠ ⊤ := by
    intro htop
    have hIG0 : IG ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at h_prod_one
      exact zero_ne_one h_prod_one
    rw [htop, ENNReal.mul_top hIG0] at h_prod_one
    exact ENNReal.top_ne_one h_prod_one
  let cG : ℝ := IG.toReal
  let cH : ℝ := IH.toReal
  have hcG_eq : ENNReal.ofReal cG = IG := ENNReal.ofReal_toReal hIG_ne_top
  have hcH_eq : ENNReal.ofReal cH = IH := ENNReal.ofReal_toReal hIH_ne_top
  have hcGH : cG * cH = 1 := by
    rw [← ENNReal.toReal_mul, h_prod_one, ENNReal.toReal_one]
  have hXf : TauCeti.HasDensity (μ.map X) μX (fun x ↦ cH * g x) := by
    refine TauCeti.hasDensity_of_measure_apply_eq_setLIntegral (measurable_const.mul hgm)
      (ae_of_all _ fun x ↦ mul_nonneg ENNReal.toReal_nonneg (hgnn x)) fun {A} hA ↦ ?_
    have hpre : (fun ω ↦ (X ω, Y ω)) ⁻¹' (A ×ˢ Set.univ) = X ⁻¹' A := by
      ext ω; simp
    have hprod : ∫⁻ z in A ×ˢ Set.univ, ENNReal.ofReal (g z.1 * h z.2) ∂(μX.prod μY) =
        ∫⁻ x in A, ∫⁻ y, ENNReal.ofReal (g x * h y) ∂μY ∂μX := by
      have hp := lintegral_prod (μ := μX.restrict A) (ν := μY.restrict Set.univ)
        (fun z : α × β ↦ ENNReal.ofReal (g z.1 * h z.2))
        ((hgm.comp measurable_fst).mul (hhm.comp measurable_snd)).ennreal_ofReal.aemeasurable
      rw [Measure.prod_restrict, Measure.restrict_univ] at hp
      exact hp
    calc (μ.map X) A = μ (X ⁻¹' A) := Measure.map_apply_of_aemeasurable hXm hA
      _ = μ ((fun ω ↦ (X ω, Y ω)) ⁻¹' (A ×ˢ Set.univ)) := by rw [hpre]
      _ = (μ.map fun ω ↦ (X ω, Y ω)) (A ×ˢ Set.univ) :=
            (Measure.map_apply_of_aemeasurable hXYm (hA.prod .univ)).symm
      _ = ∫⁻ z in A ×ˢ Set.univ, ENNReal.ofReal (g z.1 * h z.2) ∂(μX.prod μY) :=
            hXYf.measure_apply (hA.prod .univ)
      _ = ∫⁻ x in A, ∫⁻ y, ENNReal.ofReal (g x * h y) ∂μY ∂μX := hprod
      _ = ∫⁻ x in A, ENNReal.ofReal (cH * g x) ∂μX := by
            refine setLIntegral_congr_fun hA fun x _ ↦ ?_
            have hx1 : (fun y ↦ ENNReal.ofReal (g x * h y)) =
                fun y ↦ ENNReal.ofReal (g x) * ENNReal.ofReal (h y) := by
              ext y; exact ENNReal.ofReal_mul (hgnn x)
            rw [hx1, lintegral_const_mul _ hhm.ennreal_ofReal,
              show (∫⁻ y, ENNReal.ofReal (h y) ∂μY) = IH from rfl, ← hcH_eq,
              ← ENNReal.ofReal_mul (hgnn x), mul_comm (g x) cH]
  have hYg : TauCeti.HasDensity (μ.map Y) μY (fun y ↦ cG * h y) := by
    refine TauCeti.hasDensity_of_measure_apply_eq_setLIntegral (measurable_const.mul hhm)
      (ae_of_all _ fun y ↦ mul_nonneg ENNReal.toReal_nonneg (hhnn y)) fun {B} hB ↦ ?_
    have hpre : (fun ω ↦ (X ω, Y ω)) ⁻¹' (Set.univ ×ˢ B) = Y ⁻¹' B := by
      ext ω; simp
    have hprod : ∫⁻ z in Set.univ ×ˢ B, ENNReal.ofReal (g z.1 * h z.2) ∂(μX.prod μY) =
        ∫⁻ y in B, ∫⁻ x, ENNReal.ofReal (g x * h y) ∂μX ∂μY := by
      have hp := lintegral_prod_symm (μ := μX.restrict Set.univ) (ν := μY.restrict B)
        (fun z : α × β ↦ ENNReal.ofReal (g z.1 * h z.2))
        ((hgm.comp measurable_fst).mul (hhm.comp measurable_snd)).ennreal_ofReal.aemeasurable
      rw [Measure.prod_restrict, Measure.restrict_univ] at hp
      exact hp
    calc (μ.map Y) B = μ (Y ⁻¹' B) := Measure.map_apply_of_aemeasurable hYm hB
      _ = μ ((fun ω ↦ (X ω, Y ω)) ⁻¹' (Set.univ ×ˢ B)) := by rw [hpre]
      _ = (μ.map fun ω ↦ (X ω, Y ω)) (Set.univ ×ˢ B) :=
            (Measure.map_apply_of_aemeasurable hXYm (MeasurableSet.univ.prod hB)).symm
      _ = ∫⁻ z in Set.univ ×ˢ B, ENNReal.ofReal (g z.1 * h z.2) ∂(μX.prod μY) :=
            hXYf.measure_apply (MeasurableSet.univ.prod hB)
      _ = ∫⁻ y in B, ∫⁻ x, ENNReal.ofReal (g x * h y) ∂μX ∂μY := hprod
      _ = ∫⁻ y in B, ENNReal.ofReal (cG * h y) ∂μY := by
            refine setLIntegral_congr_fun hB fun y _ ↦ ?_
            have hy1 : (fun x ↦ ENNReal.ofReal (g x * h y)) =
                fun x ↦ ENNReal.ofReal (g x) * ENNReal.ofReal (h y) := by
              ext x; exact ENNReal.ofReal_mul (hgnn x)
            rw [hy1, lintegral_mul_const _ hgm.ennreal_ofReal,
              show (∫⁻ x, ENNReal.ofReal (g x) ∂μX) = IG from rfl, ← hcG_eq,
              ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  have hXY_fg : TauCeti.HasDensity (μ.map fun ω ↦ (X ω, Y ω)) (μX.prod μY)
      (fun z ↦ (cH * g z.1) * (cG * h z.2)) := by
    refine ⟨((measurable_const.mul hgm).comp measurable_fst).mul
      ((measurable_const.mul hhm).comp measurable_snd),
      ae_of_all _ fun z ↦ mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (hgnn z.1))
        (mul_nonneg ENNReal.toReal_nonneg (hhnn z.2)), ?_⟩
    rw [hXYf.eq_withDensity]
    refine withDensity_congr_ae (ae_of_all _ fun z ↦ ?_)
    have hmul : (cH * g z.1) * (cG * h z.2) = g z.1 * h z.2 := by
      calc (cH * g z.1) * (cG * h z.2) = (cG * cH) * (g z.1 * h z.2) := by ring
        _ = 1 * (g z.1 * h z.2) := by rw [hcGH]
        _ = g z.1 * h z.2 := one_mul _
    simp_rw [hmul]
  exact indepFun_of_hasDensity_prod hXm hYm hXf hYg hXY_fg

/-- **Rectangle Factorization Implies Independence** (Wasserman, Theorem 2.33):
if `(X, Y)` has density `(A ×ˢ B).indicator (fun z ↦ g z.1 * h z.2)` on a product
rectangle `A ×ˢ B`, then `X` and `Y` are independent. -/
theorem indepFun_of_hasDensity_mul_on_rect {Ω α β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {μX : Measure α} {μY : Measure β} [SFinite μX] [SFinite μY]
    {X : Ω → α} {Y : Ω → β} {A : Set α} {B : Set β} (hA : MeasurableSet A) (hB : MeasurableSet B)
    {g : α → ℝ} {h : β → ℝ} (hXm : AEMeasurable X μ) (hYm : AEMeasurable Y μ)
    (hgm : Measurable g) (hgnn : ∀ x, 0 ≤ g x)
    (hhm : Measurable h) (hhnn : ∀ y, 0 ≤ h y)
    (hXYf : TauCeti.HasDensity (μ.map fun ω ↦ (X ω, Y ω)) (μX.prod μY)
      ((A ×ˢ B).indicator (fun z ↦ g z.1 * h z.2))) :
    IndepFun X Y μ := by
  classical
  have hfact : (A ×ˢ B).indicator (fun z ↦ g z.1 * h z.2) =
      fun z ↦ A.indicator g z.1 * B.indicator h z.2 := by
    ext ⟨x, y⟩
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ B <;> simp [hx, hy]
  rw [hfact] at hXYf
  exact indepFun_of_hasDensity_mul hXm hYm (hgm.indicator hA)
    (Set.indicator_nonneg fun x _ ↦ hgnn x) (hhm.indicator hB)
    (Set.indicator_nonneg fun y _ ↦ hhnn y) hXYf

/-- **Independent and Identically Distributed (i.i.d.) Random Sample**
(Wasserman, Definition 2.41): the coordinates `(Xᵢ)` are mutually independent under `μ` and
pairwise identically distributed. -/
def IsIIDSample {Ω α ι : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (μ : Measure Ω) (X : ι → Ω → α) : Prop :=
  iIndepFun X μ ∧ ∀ i j, IdentDistrib (X i) (X j) μ μ

theorem IsIIDSample.indepFun {Ω α ι : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} {X : ι → Ω → α} (h : IsIIDSample μ X) : iIndepFun X μ :=
  h.1

theorem IsIIDSample.identDistrib {Ω α ι : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} {X : ι → Ω → α} (h : IsIIDSample μ X) (i j : ι) :
    IdentDistrib (X i) (X j) μ μ :=
  h.2 i j

theorem isIIDSample_iff_identDistrib {Ω α ι : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} {X : ι → Ω → α} (i₀ : ι) :
    IsIIDSample μ X ↔ iIndepFun X μ ∧ ∀ i, IdentDistrib (X i) (X i₀) μ μ := by
  refine ⟨fun h ↦ ⟨h.1, fun i ↦ h.2 i i₀⟩, fun h ↦ ⟨h.1, fun i j ↦ ?_⟩⟩
  exact (h.2 i).trans (h.2 j).symm

theorem IsIIDSample.map_fun_eq_pi {Ω α ι : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [Fintype ι] {μ : Measure Ω} {X : ι → Ω → α} (h : IsIIDSample μ X)
    (hX : ∀ i, AEMeasurable (X i) μ) :
    μ.map (fun ω i ↦ X i ω) = Measure.pi (fun i ↦ μ.map (X i)) :=
  h.1.map_fun_eq_pi_map hX

end DiscretePMFAndConditional

end AllOfStatistics.Ch02
