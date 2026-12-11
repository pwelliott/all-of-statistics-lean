/-
Copyright (c) 2026 All of Statistics Formalization Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: All of Statistics Formalization Contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.HasLaw
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Measure.Tail
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.McDiarmid.Independent
import TauCeti.Probability.Moments.Bernstein
import TauCeti.Probability.Moments.Chebyshev

/-!
# Chapter 4: Inequalities

Formalization of probability and expectation inequalities from Chapter 4 of Larry Wasserman's
*All of Statistics: A Concise Course in Statistical Inference*:

* **Markov's Inequality** (`markov_inequality`, Wasserman Theorem 4.1)
* **Chebyshev's Inequality & Second-Moment Bound** (`chebyshev_inequality` and
  `chebyshev_second_moment`, Wasserman Theorem 4.2)
* **Chernoff Bounds** (`chernoff_upper_bound`, `chernoff_lower_bound`, Wasserman Section 4.1 /
  Appendix 4.4)
* **Hoeffding's Lemma and Hoeffding's Inequality** (`hoeffding_lemma`,
  `hoeffding_inequality_sum_upper`, `hoeffding_inequality_sum_two_sided`,
  `hoeffding_inequality_mean`, `hoeffding_inequality_mean_const_mean`,
  `hoeffding_inequality_bernoulli`, `hoeffding_confidence_interval`,
  `hoeffding_confidence_interval_bernoulli`, Wasserman Theorems 4.4–4.5)
* **Bernstein's Inequality** (`bernstein_inequality_upper`, `bernstein_inequality_two_sided`,
  supplementary concentration inequality bridged to Tau Ceti)
* **McDiarmid's Bounded-Differences Inequality** (`mcdiarmid_inequality_upper`,
  `mcdiarmid_inequality_two_sided`)
* **Cauchy–Schwarz Inequality for Random Variables** (`cauchy_schwarz_rv_sq`, `cauchy_schwarz_rv`,
  Wasserman Theorem 4.8)
* **Jensen's Inequality** (`jensen_inequality`, `jensen_inequality_concave`,
  `jensen_inequality_real`, `jensen_inequality_concave_real`,
  `expectation_log_le_log_expectation`, `inv_expectation_le_expectation_inv`,
  `sq_expectation_le_expectation_sq`, Wasserman Theorem 4.9)
* **Nonnegativity and Zero Characterization of KL Divergence** (`klDiv_nonneg`,
  `integral_llr_nonneg`, `klDiv_eq_zero_iff`, Gibbs' inequality / §9.5 eq. (9.6))
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace AllOfStatistics.Ch04

section MarkovAndChebyshev

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **Markov's Inequality** (Wasserman, Theorem 4.1):
For an integrable, almost surely nonnegative random variable `X` and `t > 0`,
`ℙ(X ≥ t) ≤ 𝔼[X] / t`. -/
theorem markov_inequality {X : Ω → ℝ} {t : ℝ} (hX_nonneg : 0 ≤ᵐ[μ] X)
    (hX_int : Integrable X μ) (ht : 0 < t) :
    μ.real {ω | t ≤ X ω} ≤ μ[X] / t :=
  (le_div_iff₀' ht).mpr (mul_meas_ge_le_integral_of_nonneg hX_nonneg hX_int t)

/-- **Chebyshev's Inequality** (Wasserman, Theorem 4.2):
For a square-integrable random variable `X` under a probability measure `μ` and `t > 0`,
`ℙ(|X - 𝔼[X]| ≥ t) ≤ Var(X) / t^2`. -/
theorem chebyshev_inequality [IsProbabilityMeasure μ] {X : Ω → ℝ} {t : ℝ}
    (hX : MemLp X 2 μ) (ht : 0 < t) :
    μ.real {ω | t ≤ |X ω - μ[X]|} ≤ Var[X; μ] / t ^ 2 :=
  ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg X μ) (sq_nonneg t))
    (meas_ge_le_variance_div_sq hX ht)

/-- **Chebyshev's Second-Moment Bound** (uncentered `L²` Markov inequality, bridged to
`TauCeti.meas_ge_le_integral_sq_div_sq`):
For any measure `μ`, any real function `Y` with `Y^2` integrable, and `c > 0`,
`μ {ω | c ≤ Y ω} ≤ ENNReal.ofReal ((∫ ω, Y ω ^ 2 ∂μ) / c ^ 2)`. -/
theorem chebyshev_second_moment {Y : Ω → ℝ} {c : ℝ}
    (hY : Integrable (fun ω ↦ Y ω ^ 2) μ) (hc : 0 < c) :
    μ {ω | c ≤ Y ω} ≤ ENNReal.ofReal ((∫ ω, Y ω ^ 2 ∂μ) / c ^ 2) :=
  TauCeti.meas_ge_le_integral_sq_div_sq hY hc

end MarkovAndChebyshev

section ChernoffAndHoeffding

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **Chernoff Upper-Tail Bound** (Wasserman, Section 4.1 / Appendix 4.4):
For a probability measure `μ`, `t ≥ 0` with `𝔼[exp(t X)] < ∞`, and any threshold `a : ℝ`,
`ℙ(X ≥ a) ≤ exp(-t a) * M_X(t)`. -/
theorem chernoff_upper_bound [IsProbabilityMeasure μ] {X : Ω → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (h_int : Integrable (fun ω ↦ Real.exp (t * X ω)) μ) (a : ℝ) :
    μ.real {ω | a ≤ X ω} ≤ Real.exp (-t * a) * mgf X μ t :=
  measure_ge_le_exp_mul_mgf a ht h_int

/-- **Chernoff Lower-Tail Bound** (Wasserman, Section 4.1 / Appendix 4.4):
For a probability measure `μ`, `t ≤ 0` with `𝔼[exp(t X)] < ∞`, and any threshold `a : ℝ`,
`ℙ(X ≤ a) ≤ exp(-t a) * M_X(t)`. -/
theorem chernoff_lower_bound [IsProbabilityMeasure μ] {X : Ω → ℝ} {t : ℝ}
    (ht : t ≤ 0) (h_int : Integrable (fun ω ↦ Real.exp (t * X ω)) μ) (a : ℝ) :
    μ.real {ω | X ω ≤ a} ≤ Real.exp (-t * a) * mgf X μ t :=
  measure_le_le_exp_mul_mgf a ht h_int

/-- **Hoeffding's Lemma** (Wasserman, Theorem 4.4 ingredient):
If `X` is almost surely measurable under a probability measure `μ`, has mean `0`, and lies
almost surely in `[a, b]`, then `X` has sub-Gaussian MGF with variance proxy
`‖b - a‖₊ ^ 2 / 4`. -/
theorem hoeffding_lemma [IsProbabilityMeasure μ] {X : Ω → ℝ} {a b : ℝ}
    (hX : AEMeasurable X μ) (hmean : μ[X] = 0) (hb : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc a b) :
    HasSubgaussianMGF X (‖b - a‖₊ ^ 2 / 4) μ := by
  have h := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero hX hb hmean
  rwa [div_pow, show (2 : ℝ≥0) ^ 2 = 4 by norm_num] at h

private lemma hoeffding_exponent_eq {ι : Type*} (s : Finset ι) (a b : ι → ℝ) (ε : ℝ) :
    -ε ^ 2 / (2 * ((∑ i ∈ s, (‖b i - a i‖₊ / 2) ^ 2 : ℝ≥0) : ℝ)) =
      -2 * ε ^ 2 / ∑ i ∈ s, (b i - a i) ^ 2 := by
  have hden :
      2 * ((∑ i ∈ s, (‖b i - a i‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) =
        (∑ i ∈ s, (b i - a i) ^ 2) / 2 := by
    rw [NNReal.coe_sum, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnNorm,
      Real.norm_eq_abs, div_pow, sq_abs]
    ring
  rw [hden, div_div_eq_mul_div]
  ring

private lemma hasSubgaussianMGF_sum_sub_mean_of_mem_Icc {ι : Type*} {X : ι → Ω → ℝ}
    (h_indep : iIndepFun X μ) {s : Finset ι} (hX : ∀ i ∈ s, AEMeasurable (X i) μ)
    {a b : ι → ℝ} (hb : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (a i) (b i)) :
    HasSubgaussianMGF (fun ω ↦ ∑ i ∈ s, (X i ω - μ[X i]))
      (∑ i ∈ s, (‖b i - a i‖₊ / 2) ^ 2) μ := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  let m (i : ι) : ℝ := μ[X i]
  have h_indep_c : iIndepFun (fun i ω ↦ X i ω - m i) μ :=
    h_indep.comp (fun i x ↦ x - m i) (fun _ ↦ by fun_prop)
  have h_subG : ∀ i ∈ s,
      HasSubgaussianMGF (fun ω ↦ X i ω - m i) ((‖b i - a i‖₊ / 2) ^ 2) μ :=
    fun i hi ↦ hasSubgaussianMGF_of_mem_Icc (hX i hi) (hb i hi)
  exact HasSubgaussianMGF.sum_of_iIndepFun h_indep_c h_subG

/-- **Hoeffding's Inequality (Upper Tail for Bounded Independent Sums)** (Wasserman, Theorem 4.4):
If `Xᵢ` are independent, a.e. measurable, and satisfy `Xᵢ ∈ [aᵢ, bᵢ]` almost surely for
`i ∈ s`, then for every `ε ≥ 0`,
`ℙ(∑ i ∈ s, (Xᵢ - 𝔼[Xᵢ]) ≥ ε) ≤ exp(-2 ε² / ∑ i ∈ s, (bᵢ - aᵢ)²)`. -/
theorem hoeffding_inequality_sum_upper {ι : Type*} {X : ι → Ω → ℝ}
    (h_indep : iIndepFun X μ) {s : Finset ι} (hX : ∀ i ∈ s, AEMeasurable (X i) μ)
    {a b : ι → ℝ} (hb : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (a i) (b i))
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ ∑ i ∈ s, (X i ω - μ[X i])} ≤
      Real.exp (-2 * ε ^ 2 / ∑ i ∈ s, (b i - a i) ^ 2) := by
  have htail := (hasSubgaussianMGF_sum_sub_mean_of_mem_Icc h_indep hX hb).measure_ge_le hε
  rwa [hoeffding_exponent_eq] at htail

/-- **Hoeffding's Inequality (Two-Sided Tail for Bounded Independent Sums)**
(Wasserman, Theorem 4.4):
If `Xᵢ` are independent, a.e. measurable, and satisfy `Xᵢ ∈ [aᵢ, bᵢ]` almost surely for
`i ∈ s`, then for every `ε ≥ 0`,
`ℙ(|∑ i ∈ s, (Xᵢ - 𝔼[Xᵢ])| ≥ ε) ≤`
`2 * exp(-2 ε² / ∑ i ∈ s, (bᵢ - aᵢ)²)`. -/
theorem hoeffding_inequality_sum_two_sided {ι : Type*} {X : ι → Ω → ℝ}
    (h_indep : iIndepFun X μ) {s : Finset ι} (hX : ∀ i ∈ s, AEMeasurable (X i) μ)
    {a b : ι → ℝ} (hb : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (a i) (b i))
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ |∑ i ∈ s, (X i ω - μ[X i])|} ≤
      2 * Real.exp (-2 * ε ^ 2 / ∑ i ∈ s, (b i - a i) ^ 2) := by
  have hsum := hasSubgaussianMGF_sum_sub_mean_of_mem_Icc h_indep hX hb
  have hup := hsum.measure_ge_le hε
  have hlo := hsum.neg.measure_ge_le hε
  simp only [Pi.neg_apply] at hlo
  rw [hoeffding_exponent_eq] at hup hlo
  exact TauCeti.measureReal_le_abs_le_add.trans (by linarith)

/-- **Hoeffding's Inequality for Sample Means** (Wasserman, Theorem 4.4):
For `n > 0` independent, a.e. measurable random variables `X₀, …, Xₙ₋₁` bounded a.s.
in `[a, b]` and any `ε ≥ 0`,
`ℙ(|n⁻¹ ∑ᵢ Xᵢ - n⁻¹ ∑ᵢ 𝔼[Xᵢ]| ≥ ε) ≤ 2 * exp(-2 n ε² / (b - a)²)`. -/
theorem hoeffding_inequality_mean {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → ℝ}
    (h_indep : iIndepFun X μ) (hX : ∀ i, AEMeasurable (X i) μ)
    {a b : ℝ} (hb : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc a b) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ |(n : ℝ)⁻¹ * ∑ i, X i ω - (n : ℝ)⁻¹ * ∑ i, μ[X i]|} ≤
      2 * Real.exp (-2 * (n : ℝ) * ε ^ 2 / (b - a) ^ 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hset :
      {ω | ε ≤ |(n : ℝ)⁻¹ * ∑ i, X i ω - (n : ℝ)⁻¹ * ∑ i, μ[X i]|} =
        {ω | (n : ℝ) * ε ≤ |∑ i : Fin n, (X i ω - μ[X i])|} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (inv_nonneg.mpr hn_pos.le),
      inv_mul_eq_div, le_div_iff₀' hn_pos]
  rw [hset]
  have hbound := hoeffding_inequality_sum_two_sided h_indep (s := Finset.univ)
    (fun i _ ↦ hX i) (a := fun _ ↦ a) (b := fun _ ↦ b) (fun i _ ↦ hb i)
    (mul_nonneg hn_pos.le hε)
  have hexp :
      -2 * ((n : ℝ) * ε) ^ 2 / ∑ _i : Fin n, (b - a) ^ 2 =
        -2 * (n : ℝ) * ε ^ 2 / (b - a) ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show -2 * ((n : ℝ) * ε) ^ 2 = (n : ℝ) * (-2 * (n : ℝ) * ε ^ 2) by ring]
    exact mul_div_mul_left _ _ hn_pos.ne'
  rwa [hexp] at hbound

/-- **Hoeffding's Inequality for Sample Means with Common Mean** (Wasserman, Theorems 4.4–4.5):
Specialization of `hoeffding_inequality_mean` when all `Xᵢ` share mean `m` (e.g., i.i.d.
random variables). -/
theorem hoeffding_inequality_mean_const_mean {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → ℝ}
    (h_indep : iIndepFun X μ) (hX : ∀ i, AEMeasurable (X i) μ)
    {a b m : ℝ} (hb : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc a b)
    (hmean : ∀ i, μ[X i] = m) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ |(n : ℝ)⁻¹ * ∑ i, X i ω - m|} ≤
      2 * Real.exp (-2 * (n : ℝ) * ε ^ 2 / (b - a) ^ 2) := by
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hsum : (n : ℝ)⁻¹ * ∑ i : Fin n, μ[X i] = m := by
    simp [hmean, hn_ne]
  simpa only [hsum] using hoeffding_inequality_mean hn h_indep hX hb hε

/-- **Hoeffding's Inequality for Bernoulli Trials** (Wasserman, Theorem 4.5):
If `X₀, …, Xₙ₋₁` are independent `Bernoulli(p)` random variables (`n > 0`), then for any `ε ≥ 0`,
`ℙ(|n⁻¹ ∑ᵢ Xᵢ - p| ≥ ε) ≤ 2 * exp(-2 n ε²)`. -/
theorem hoeffding_inequality_bernoulli {n : ℕ} (hn : 0 < n) {p : unitInterval}
    {X : Fin n → Ω → ℝ} (h_indep : iIndepFun X μ)
    (h_law : ∀ i, HasLaw (X i) (bernoulliMeasure (1 : ℝ) 0 p) μ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ |(n : ℝ)⁻¹ * ∑ i, X i ω - (p : ℝ)|} ≤
      2 * Real.exp (-2 * (n : ℝ) * ε ^ 2) := by
  have hX : ∀ i, AEMeasurable (X i) μ := fun i ↦ (h_law i).aemeasurable
  have hb : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1 := by
    intro i
    rw [ae_iff]
    have hpre : {ω | ¬ X i ω ∈ Set.Icc (0 : ℝ) 1} = (X i) ⁻¹' (Set.Icc (0 : ℝ) 1)ᶜ := rfl
    rw [hpre, ← Measure.map_apply_of_aemeasurable (hX i) measurableSet_Icc.compl,
      (h_law i).map_eq]
    exact bernoulliMeasure_apply_of_notMem_of_notMem p measurableSet_Icc.compl
      (by simp) (by simp)
  have hmean : ∀ i, μ[X i] = (p : ℝ) := by
    intro i
    change ∫ ω, id (X i ω) ∂μ = (p : ℝ)
    rw [← integral_map (hX i) aestronglyMeasurable_id, (h_law i).map_eq]
    exact TauCeti.Probability.integral_id_bernoulliMeasure p
  simpa using hoeffding_inequality_mean_const_mean hn h_indep hX hb hmean hε

/-- **`(1 - α)` Hoeffding Confidence Interval** (Wasserman, Theorem 4.5):
For `n > 0` independent random variables bounded a.s. in `[a, b]` with common mean `m` and
`α ∈ (0, 1]`, putting `εₙ = (b - a) * √(log(2 / α) / (2 n))`,
`ℙ(|n⁻¹ ∑ᵢ Xᵢ - m| ≤ εₙ) ≥ 1 - α`. -/
theorem hoeffding_confidence_interval {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → ℝ}
    (h_indep : iIndepFun X μ) (hX : ∀ i, AEMeasurable (X i) μ)
    {a b m : ℝ} (hab : a ≤ b) (hb : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc a b)
    (hmean : ∀ i, μ[X i] = m) {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    1 - α ≤ μ.real {ω | |(n : ℝ)⁻¹ * ∑ i, X i ω - m| ≤
      (b - a) * √(Real.log (2 / α) / (2 * (n : ℝ)))} := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let ε : ℝ := (b - a) * √(Real.log (2 / α) / (2 * (n : ℝ)))
  let s : Set Ω := {ω | |(n : ℝ)⁻¹ * ∑ i, X i ω - m| ≤ ε}
  have hf_meas : AEMeasurable (fun ω ↦ |(n : ℝ)⁻¹ * ∑ i, X i ω - m|) μ := by
    have hsum : AEMeasurable (fun ω ↦ ∑ i : Fin n, X i ω) μ :=
      Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ hX i
    exact continuous_abs.aemeasurable.comp_aemeasurable
      ((hsum.const_mul (n : ℝ)⁻¹).sub aemeasurable_const)
  have hs_meas : NullMeasurableSet s μ :=
    hf_meas.nullMeasurable measurableSet_Iic
  have hcomp : μ.real s + μ.real sᶜ = 1 := by
    rw [measureReal_add_measureReal_compl₀ hs_meas, probReal_univ]
  rcases hab.eq_or_lt with rfl | hlt
  · have hXa : ∀ i, ∀ᵐ ω ∂μ, X i ω = a :=
      fun i ↦ (hb i).mono fun ω hω ↦ le_antisymm hω.2 hω.1
    have hma : m = a := by
      have hm0 := hmean ⟨0, hn⟩
      have hint_a : μ[X ⟨0, hn⟩] = a := by
        rw [integral_congr_ae (hXa ⟨0, hn⟩), integral_const, probReal_univ, smul_eq_mul, one_mul]
      linarith
    have hX_all : ∀ᵐ ω ∂μ, ∀ i, X i ω = a := ae_all_iff.mpr hXa
    have hs_ae : ∀ᵐ ω ∂μ, ω ∈ s := hX_all.mono fun ω hω ↦ by
      simp [s, ε, hma, Finset.sum_congr rfl fun i _ ↦ hω i, hn_pos.ne']
    have hsc_zero : μ sᶜ = 0 := ae_iff.mp hs_ae
    have hsc_real : μ.real sᶜ = 0 := by simp [measureReal_def, hsc_zero]
    linarith
  · have h_two_div : 1 < 2 / α := by
      rw [one_lt_div hα]
      linarith
    have hlog_nonneg : 0 ≤ Real.log (2 / α) := (Real.log_pos h_two_div).le
    have hε_nonneg : 0 ≤ ε := mul_nonneg (sub_nonneg.mpr hab) (Real.sqrt_nonneg _)
    have htail := hoeffding_inequality_mean_const_mean hn h_indep hX hb hmean hε_nonneg
    have hba : b - a ≠ 0 := sub_ne_zero.mpr hlt.ne'
    have hε_sq : ε ^ 2 = (b - a) ^ 2 * (Real.log (2 / α) / (2 * (n : ℝ))) := by
      rw [mul_pow, Real.sq_sqrt (div_nonneg hlog_nonneg (by positivity))]
    have hexp : 2 * Real.exp (-2 * (n : ℝ) * ε ^ 2 / (b - a) ^ 2) = α := by
      have harg : -2 * (n : ℝ) * ε ^ 2 / (b - a) ^ 2 = -Real.log (2 / α) := by
        rw [hε_sq]
        field_simp [hba, hn_pos.ne']
      rw [harg, Real.exp_neg, Real.exp_log (div_pos two_pos hα)]
      field_simp [hα.ne']
    have hsc_le : μ.real sᶜ ≤ μ.real {ω | ε ≤ |(n : ℝ)⁻¹ * ∑ i, X i ω - m|} :=
      measureReal_mono fun ω hω ↦
        (not_le.mp (show ¬ |(n : ℝ)⁻¹ * ∑ i, X i ω - m| ≤ ε from hω)).le
    linarith [hsc_le.trans (hexp ▸ htail)]

/-- **`(1 - α)` Hoeffding Confidence Interval for Bernoulli Trials** (Wasserman, Theorem 4.5):
If `X₀, …, Xₙ₋₁` are independent `Bernoulli(p)` random variables (`n > 0`) and `α ∈ (0, 1]`,
then `ℙ(|n⁻¹ ∑ᵢ Xᵢ - p| ≤ √(log(2 / α) / (2 n))) ≥ 1 - α`. -/
theorem hoeffding_confidence_interval_bernoulli {n : ℕ} (hn : 0 < n) {p : unitInterval}
    {X : Fin n → Ω → ℝ} (h_indep : iIndepFun X μ)
    (h_law : ∀ i, HasLaw (X i) (bernoulliMeasure (1 : ℝ) 0 p) μ)
    {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    1 - α ≤ μ.real {ω | |(n : ℝ)⁻¹ * ∑ i, X i ω - (p : ℝ)| ≤
      √(Real.log (2 / α) / (2 * (n : ℝ)))} := by
  have hX : ∀ i, AEMeasurable (X i) μ := fun i ↦ (h_law i).aemeasurable
  have hb : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1 := by
    intro i
    rw [ae_iff]
    have hpre : {ω | ¬ X i ω ∈ Set.Icc (0 : ℝ) 1} = (X i) ⁻¹' (Set.Icc (0 : ℝ) 1)ᶜ := rfl
    rw [hpre, ← Measure.map_apply_of_aemeasurable (hX i) measurableSet_Icc.compl,
      (h_law i).map_eq]
    exact bernoulliMeasure_apply_of_notMem_of_notMem p measurableSet_Icc.compl
      (by simp) (by simp)
  have hmean : ∀ i, μ[X i] = (p : ℝ) := by
    intro i
    change ∫ ω, id (X i ω) ∂μ = (p : ℝ)
    rw [← integral_map (hX i) aestronglyMeasurable_id, (h_law i).map_eq]
    exact TauCeti.Probability.integral_id_bernoulliMeasure p
  simpa using hoeffding_confidence_interval hn h_indep hX zero_le_one hb hmean hα hα1

end ChernoffAndHoeffding

section BernsteinAndMcDiarmid

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **Bernstein's Inequality (Upper Tail)** (supplementary concentration inequality bridged to
`ProbabilityTheory.iIndepFun.measureReal_sum_ge_le_of_ae_le`):
If `Xᵢ` (`i ∈ s`) are independent, square-integrable, mean-zero random variables bounded above
by `b` almost surely, then for every `ε ≥ 0`,
`ℙ(∑ i ∈ s, Xᵢ ≥ ε) ≤ exp(-ε² / (2 (∑ i ∈ s, 𝔼[Xᵢ²] + b ε / 3)))`. -/
theorem bernstein_inequality_upper {ι : Type*} {X : ι → Ω → ℝ}
    (h_indep : iIndepFun X μ) {s : Finset ι} {b ε : ℝ}
    (hX : ∀ i ∈ s, MemLp (X i) 2 μ) (hmean : ∀ i ∈ s, μ[X i] = 0)
    (hb : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ≤ b) (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ ∑ i ∈ s, X i ω} ≤
      Real.exp (-ε ^ 2 / (2 * ((∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ) + b * ε / 3))) :=
  h_indep.measureReal_sum_ge_le_of_ae_le hX hmean hb hε

/-- **Bernstein's Inequality (Two-Sided)** (supplementary concentration inequality bridged to
`ProbabilityTheory.iIndepFun.measureReal_abs_sum_ge_le_of_abs_le`):
If `Xᵢ` (`i ∈ s`) are independent, a.e. measurable, mean-zero random variables with
`|Xᵢ| ≤ b` almost surely, then for every `ε ≥ 0`,
`ℙ(|∑ i ∈ s, Xᵢ| ≥ ε)` is bounded above by
`2 * exp(-ε² / (2 (∑ i ∈ s, 𝔼[Xᵢ²] + b ε / 3)))`. -/
theorem bernstein_inequality_two_sided {ι : Type*} {X : ι → Ω → ℝ}
    (h_indep : iIndepFun X μ) {s : Finset ι} {b ε : ℝ}
    (hX : ∀ i ∈ s, AEMeasurable (X i) μ) (hmean : ∀ i ∈ s, μ[X i] = 0)
    (hb : ∀ i ∈ s, ∀ᵐ ω ∂μ, |X i ω| ≤ b) (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ |∑ i ∈ s, X i ω|} ≤
      2 * Real.exp (-ε ^ 2 / (2 * ((∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ) + b * ε / 3))) :=
  h_indep.measureReal_abs_sum_ge_le_of_abs_le hX hmean hb hε

/-- **McDiarmid's Bounded-Differences Inequality (Upper Tail)** (bridged to
`ProbabilityTheory.iIndepFun.measureReal_sub_integral_ge_le_of_bounded_differences`):
For independent a.e. measurable coordinates `Xᵢ` and a measurable function `f` with coordinate
oscillations bounded by `cᵢ`, for every `ε ≥ 0`,
`ℙ(f(X) - 𝔼[f(X)] ≥ ε) ≤ exp(-2 ε² / ∑ i, cᵢ²)`. -/
theorem mcdiarmid_inequality_upper {ι : Type*} [Fintype ι] {β : ι → Type*}
    [∀ i, MeasurableSpace (β i)] {X : ∀ i, Ω → β i}
    (h_indep : iIndepFun X μ) (hX : ∀ i, AEMeasurable (X i) μ)
    (f : (∀ i, β i) → ℝ) (hf : Measurable f) (c : ι → ℝ≥0)
    (hbd : ∀ (i : ι) (x x' : ∀ i, β i),
      (∀ l, l ≠ i → x l = x' l) → |f x - f x'| ≤ c i)
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ f (fun i ↦ X i ω) - ∫ ω', f (fun i ↦ X i ω') ∂μ} ≤
      Real.exp (-2 * ε ^ 2 / ∑ i, (c i : ℝ) ^ 2) :=
  h_indep.measureReal_sub_integral_ge_le_of_bounded_differences hX f hf c hbd hε

/-- **McDiarmid's Bounded-Differences Inequality (Two-Sided)** (bridged to
`ProbabilityTheory.iIndepFun.measureReal_abs_sub_integral_ge_le_of_bounded_differences`):
For independent a.e. measurable coordinates `Xᵢ` and a measurable function `f` with coordinate
oscillations bounded by `cᵢ`, for every `ε ≥ 0`,
`ℙ(|f(X) - 𝔼[f(X)]| ≥ ε) ≤ 2 * exp(-2 ε² / ∑ i, cᵢ²)`. -/
theorem mcdiarmid_inequality_two_sided {ι : Type*} [Fintype ι] {β : ι → Type*}
    [∀ i, MeasurableSpace (β i)] {X : ∀ i, Ω → β i}
    (h_indep : iIndepFun X μ) (hX : ∀ i, AEMeasurable (X i) μ)
    (f : (∀ i, β i) → ℝ) (hf : Measurable f) (c : ι → ℝ≥0)
    (hbd : ∀ (i : ι) (x x' : ∀ i, β i),
      (∀ l, l ≠ i → x l = x' l) → |f x - f x'| ≤ c i)
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ |f (fun i ↦ X i ω) - ∫ ω', f (fun i ↦ X i ω') ∂μ|} ≤
      2 * Real.exp (-2 * ε ^ 2 / ∑ i, (c i : ℝ) ^ 2) :=
  h_indep.measureReal_abs_sub_integral_ge_le_of_bounded_differences hX f hf c hbd hε

end BernsteinAndMcDiarmid

section CauchySchwarzJensenAndKL

variable {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}

/-- **Cauchy–Schwarz Inequality for Random Variables (Squared Form)** (Wasserman, Theorem 4.8;
bridged to `TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq`):
If `X` and `Y` lie in `L²(μ)`, then `(𝔼|XY|)² ≤ 𝔼[X²] 𝔼[Y²]`. -/
theorem cauchy_schwarz_rv_sq {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    (∫ ω, |X ω * Y ω| ∂μ) ^ 2 ≤ (∫ ω, X ω ^ 2 ∂μ) * (∫ ω, Y ω ^ 2 ∂μ) := by
  have h := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hX.abs hY.abs
  simpa only [Pi.abs_apply, abs_mul, sq_abs] using h

/-- **Cauchy–Schwarz Inequality for Random Variables** (Wasserman, Theorem 4.8):
If `X` and `Y` lie in `L²(μ)`, then `𝔼|XY| ≤ √(𝔼[X²]) * √(𝔼[Y²])`. -/
theorem cauchy_schwarz_rv {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    ∫ ω, |X ω * Y ω| ∂μ ≤ √(∫ ω, X ω ^ 2 ∂μ) * √(∫ ω, Y ω ^ 2 ∂μ) := by
  have hX2 : 0 ≤ ∫ ω, X ω ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hY2 : 0 ≤ ∫ ω, Y ω ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  rw [← Real.sqrt_mul hX2]
  exact Real.le_sqrt_of_sq_le (cauchy_schwarz_rv_sq hX hY)

/-- **Jensen's Inequality** (Wasserman, Theorem 4.9):
If `μ` is a probability measure, `g` is convex and continuous on a closed set `s`, `X ∈ s`
almost surely, and both `X` and `g ∘ X` are integrable, then `g(𝔼[X]) ≤ 𝔼[g(X)]`. -/
theorem jensen_inequality {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [IsProbabilityMeasure μ] {s : Set E} {g : E → ℝ} {X : Ω → E}
    (hg : ConvexOn ℝ s g) (hgc : ContinuousOn g s) (hsc : IsClosed s)
    (hX_mem : ∀ᵐ ω ∂μ, X ω ∈ s) (hX_int : Integrable X μ)
    (hgX_int : Integrable (g ∘ X) μ) :
    g (μ[X]) ≤ μ[g ∘ X] :=
  hg.map_integral_le hgc hsc hX_mem hX_int hgX_int

/-- **Jensen's Inequality (Concave Form)** (Wasserman, Theorem 4.9):
If `μ` is a probability measure, `g` is concave and continuous on a closed convex set `s`,
`X ∈ s` almost surely, and both `X` and `g ∘ X` are integrable, then
`𝔼[g(X)] ≤ g(𝔼[X])`. -/
theorem jensen_inequality_concave {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [IsProbabilityMeasure μ] {s : Set E} {g : E → ℝ} {X : Ω → E}
    (hg : ConcaveOn ℝ s g) (hgc : ContinuousOn g s) (hsc : IsClosed s)
    (hX_mem : ∀ᵐ ω ∂μ, X ω ∈ s) (hX_int : Integrable X μ)
    (hgX_int : Integrable (g ∘ X) μ) :
    μ[g ∘ X] ≤ g (μ[X]) :=
  hg.le_map_integral hgc hsc hX_mem hX_int hgX_int

/-- **One-Dimensional Jensen's Inequality (Arbitrary Convex Domain)** (Wasserman, Theorem 4.9):
If `μ` is a probability measure, `g : ℝ → ℝ` is convex on an arbitrary convex set `s : Set ℝ`
(including open or half-open intervals such as `(0, ∞)` — without assuming `IsClosed s` or
`ContinuousOn g s`), `X ∈ s` almost surely, and both `X` and `g ∘ X` are integrable, then
`g(𝔼[X]) ≤ 𝔼[g(X)]`. -/
theorem jensen_inequality_real [IsProbabilityMeasure μ] {s : Set ℝ} {g : ℝ → ℝ}
    {X : Ω → ℝ} (hg : ConvexOn ℝ s g) (hX_mem : ∀ᵐ ω ∂μ, X ω ∈ s)
    (hX_int : Integrable X μ) (hgX_int : Integrable (g ∘ X) μ) :
    g (μ[X]) ≤ μ[g ∘ X] := by
  set m : ℝ := μ[X]
  by_cases hconst : X =ᵐ[μ] fun _ ↦ m
  · have hg_ae : (g ∘ X) =ᵐ[μ] fun _ ↦ g m := hconst.mono fun ω hω ↦ by simp [hω]
    rw [integral_congr_ae hg_ae, integral_const, probReal_univ, smul_eq_mul, one_mul]
  · have ha_ex : ∃ a ∈ s, a < m := by
      by_contra hno
      push Not at hno
      have hnonneg : 0 ≤ᵐ[μ] fun ω ↦ X ω - m :=
        hX_mem.mono fun ω hω ↦ sub_nonneg.mpr (hno _ hω)
      have hint0 : ∫ ω, (X ω - m) ∂μ = 0 := by
        rw [integral_sub hX_int (integrable_const m), integral_const, probReal_univ,
          smul_eq_mul, one_mul]
        exact sub_self m
      have hzero : (fun ω ↦ X ω - m) =ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae hnonneg (hX_int.sub (integrable_const m))).mp hint0
      exact hconst (hzero.mono fun ω hω ↦ sub_eq_zero.mp hω)
    have hb_ex : ∃ b ∈ s, m < b := by
      by_contra hno
      push Not at hno
      have hnonneg : 0 ≤ᵐ[μ] fun ω ↦ m - X ω :=
        hX_mem.mono fun ω hω ↦ sub_nonneg.mpr (hno _ hω)
      have hint0 : ∫ ω, (m - X ω) ∂μ = 0 := by
        rw [integral_sub (integrable_const m) hX_int, integral_const, probReal_univ,
          smul_eq_mul, one_mul]
        exact sub_self m
      have hzero : (fun ω ↦ m - X ω) =ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae hnonneg ((integrable_const m).sub hX_int)).mp hint0
      exact hconst (hzero.mono fun ω hω ↦ (sub_eq_zero.mp hω).symm)
    obtain ⟨a, ha_mem, ham⟩ := ha_ex
    obtain ⟨b, hb_mem, hmb⟩ := hb_ex
    let SL : Set ℝ := (fun x ↦ (g m - g x) / (m - x)) '' {x ∈ s | x < m}
    have hSL_ne : SL.Nonempty := ⟨(g m - g a) / (m - a), a, ⟨ha_mem, ham⟩, rfl⟩
    have hSL_bdd : BddAbove SL := ⟨(g b - g m) / (b - m), by
      rintro _ ⟨x, ⟨hx, hxm⟩, rfl⟩
      exact hg.slope_mono_adjacent hx hb_mem hxm hmb⟩
    let c : ℝ := sSup SL
    have hsupp : ∀ y ∈ s, g m + c * (y - m) ≤ g y := by
      intro y hy
      rcases lt_trichotomy y m with hym | rfl | hmy
      · have hc : (g m - g y) / (m - y) ≤ c := le_csSup hSL_bdd ⟨y, ⟨hy, hym⟩, rfl⟩
        rw [div_le_iff₀ (sub_pos.mpr hym)] at hc
        linarith
      · simp
      · have hc : c ≤ (g y - g m) / (y - m) := csSup_le hSL_ne (by
          rintro _ ⟨x, ⟨hx, hxm⟩, rfl⟩
          exact hg.slope_mono_adjacent hx hy hxm hmy)
        rw [le_div_iff₀ (sub_pos.mpr hmy)] at hc
        linarith
    have h_ae : (fun ω ↦ g m + c * (X ω - m)) ≤ᵐ[μ] g ∘ X :=
      hX_mem.mono fun ω hω ↦ hsupp _ hω
    have hsub_int : Integrable (fun ω ↦ c * (X ω - m)) μ :=
      (hX_int.sub (integrable_const m)).const_mul c
    have hlhs_int : Integrable (fun ω ↦ g m + c * (X ω - m)) μ :=
      (integrable_const _).add hsub_int
    have hmono := integral_mono_ae hlhs_int hgX_int h_ae
    have hdiff_eq : ∫ ω, c * (X ω - m) ∂μ = 0 := by
      rw [integral_const_mul]
      have hxm : ∫ ω, (X ω - m) ∂μ = 0 := by
        change ∫ ω, (X ω - (fun _ ↦ m) ω) ∂μ = 0
        rw [integral_sub hX_int (integrable_const m), integral_const, probReal_univ,
          smul_eq_mul, one_mul]
        exact sub_self m
      rw [hxm, mul_zero]
    have hlhs_eq : ∫ ω, (g m + c * (X ω - m)) ∂μ = g m := by
      rw [integral_add (integrable_const (g m)) hsub_int, integral_const, probReal_univ,
        smul_eq_mul, one_mul, hdiff_eq, add_zero]
    linarith

/-- **One-Dimensional Concave Jensen's Inequality (Arbitrary Convex Domain)**
(Wasserman, Theorem 4.9): if `g : ℝ → ℝ` is concave on an arbitrary convex set `s : Set ℝ`,
`X ∈ s` almost surely, and `X` and `g ∘ X` are integrable, then `𝔼[g(X)] ≤ g(𝔼[X])`. -/
theorem jensen_inequality_concave_real [IsProbabilityMeasure μ] {s : Set ℝ} {g : ℝ → ℝ}
    {X : Ω → ℝ} (hg : ConcaveOn ℝ s g) (hX_mem : ∀ᵐ ω ∂μ, X ω ∈ s)
    (hX_int : Integrable X μ) (hgX_int : Integrable (g ∘ X) μ) :
    μ[g ∘ X] ≤ g (μ[X]) := by
  have h := jensen_inequality_real hg.neg hX_mem hX_int hgX_int.neg
  change -g (μ[X]) ≤ ∫ ω, -(g (X ω)) ∂μ at h
  rw [integral_neg] at h
  dsimp only [Function.comp_def] at *
  linarith

/-- **Jensen's Inequality for Logarithm** (Wasserman, Theorem 4.9 example on `(0, ∞)`):
If `0 < X` almost surely and both `X` and `log ∘ X` are integrable, then
`𝔼[log X] ≤ log(𝔼[X])`. -/
theorem expectation_log_le_log_expectation [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX_pos : ∀ᵐ ω ∂μ, 0 < X ω) (hX_int : Integrable X μ)
    (hlogX_int : Integrable (fun ω ↦ Real.log (X ω)) μ) :
    ∫ ω, Real.log (X ω) ∂μ ≤ Real.log (μ[X]) :=
  jensen_inequality_concave_real strictConcaveOn_log_Ioi.concaveOn hX_pos hX_int hlogX_int

/-- **Jensen's Inequality for Reciprocal** (Wasserman, Theorem 4.9 example on `(0, ∞)`):
If `0 < X` almost surely and both `X` and `X⁻¹` are integrable, then
`(𝔼[X])⁻¹ ≤ 𝔼[X⁻¹]`. -/
theorem inv_expectation_le_expectation_inv [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX_pos : ∀ᵐ ω ∂μ, 0 < X ω) (hX_int : Integrable X μ)
    (hinvX_int : Integrable (fun ω ↦ (X ω)⁻¹) μ) :
    (μ[X])⁻¹ ≤ ∫ ω, (X ω)⁻¹ ∂μ := by
  have hconv : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun x : ℝ ↦ x⁻¹) := by
    simpa [zpow_neg_one] using
      (strictConvexOn_zpow (m := (-1 : ℤ)) (by decide) (by decide)).convexOn
  exact jensen_inequality_real hconv hX_pos hX_int hinvX_int

/-- **Corollary of Jensen's Inequality** (Wasserman, Theorem 4.9):
For any square-integrable random variable `X` under a probability measure `μ`,
`(𝔼[X])² ≤ 𝔼[X²]`. -/
theorem sq_expectation_le_expectation_sq [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : MemLp X 2 μ) :
    (μ[X]) ^ 2 ≤ ∫ ω, X ω ^ 2 ∂μ :=
  jensen_inequality even_two.convexOn_pow (continuous_pow 2).continuousOn isClosed_univ
    (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _) (hX.integrable one_le_two)
    hX.integrable_sq

/-- **Nonnegativity of Kullback–Leibler Divergence** (Theorem 4.9 corollary / §9.5 eq. (9.6)):
`0 ≤ D_KL(μ ‖ ν)` in `ℝ≥0∞`. -/
theorem klDiv_nonneg : 0 ≤ InformationTheory.klDiv μ ν :=
  bot_le

/-- **Gibbs' Inequality (Real Integral Form for Probability Measures)**
(Theorem 4.9 corollary / §9.5 eq. (9.6)):
For probability measures `μ ≪ ν` whose log-likelihood ratio `llr μ ν` is `μ`-integrable,
`0 ≤ ∫ ω, llr μ ν ω ∂μ`. -/
theorem integral_llr_nonneg [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμν : μ ≪ ν) (h_int : Integrable (llr μ ν) μ) :
    0 ≤ ∫ ω, llr μ ν ω ∂μ := by
  simpa using InformationTheory.integral_llr_add_sub_measure_univ_nonneg hμν h_int

/-- **Zero Characterization of Kullback–Leibler Divergence**
(Theorem 4.9 corollary / §9.5 eq. (9.6)):
For probability measures `μ` and `ν`, `D_KL(μ ‖ ν) = 0` if and only if `μ = ν`. -/
theorem klDiv_eq_zero_iff [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    InformationTheory.klDiv μ ν = 0 ↔ μ = ν :=
  InformationTheory.klDiv_eq_zero_iff

end CauchySchwarzJensenAndKL

section MillsInequality

/-- **Mill's Inequality (Upper Tail)** (Wasserman, Theorem 4.7):
for `Z ~ N(0, 1)` and `t > 0`,
`ℙ(Z > t) < exp(-t² / 2) / (t * √(2 * π))`. -/
theorem mills_inequality_upper {t : ℝ} (ht : 0 < t) :
    (gaussianReal 0 1).real (Set.Ioi t) <
      Real.exp (-(t ^ 2 / 2)) / (t * √(2 * Real.pi)) := by
  have hc : (gaussianReal 0 1).real (Set.Ioi t) = 1 - cdf (gaussianReal 0 1) t := by
    rw [cdf_eq_real, ← Set.compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ]
  rw [hc]
  refine (TauCeti.Probability.one_sub_cdf_gaussianReal_lt_gaussianPDFReal_div ht).trans_eq ?_
  rw [gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero, neg_div]
  rw [inv_mul_eq_div, div_div, mul_comm √(2 * Real.pi) t]

/-- **Mill's Inequality (Two-Sided Standard Gaussian Form)** (Wasserman, Theorem 4.7):
for `Z ~ N(0, 1)` and `t > 0`,
`ℙ(|Z| > t) < √(2 / π) * (exp(-t² / 2) / t)`. -/
theorem mills_inequality_two_sided {t : ℝ} (ht : 0 < t) :
    (gaussianReal 0 1).real {x : ℝ | t < |x|} <
      √(2 / Real.pi) * (Real.exp (-(t ^ 2 / 2)) / t) := by
  have hset : {x : ℝ | t < |x|} = Set.Ioi t ∪ Set.Iio (-t) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ioi, Set.mem_Iio, lt_abs]
    constructor <;> rintro (h | h) <;> [exact Or.inl h; exact Or.inr (by linarith);
      exact Or.inl h; exact Or.inr (by linarith)]
  have hdisj : Disjoint (Set.Ioi t) (Set.Iio (-t)) :=
    Set.disjoint_left.mpr fun x hx1 hx2 ↦ by
      simp only [Set.mem_Ioi, Set.mem_Iio] at hx1 hx2
      linarith
  have hsymm : (gaussianReal 0 1).real (Set.Iio (-t)) =
      (gaussianReal 0 1).real (Set.Ioi t) := by
    have hpre : Set.Iio (-t) = (fun x : ℝ ↦ -x) ⁻¹' Set.Ioi t := by
      ext x
      simp
    have hmap : (gaussianReal 0 1).map (fun x : ℝ ↦ -x) = gaussianReal 0 1 := by
      rw [gaussianReal_map_neg, neg_zero]
    have hm : ((gaussianReal 0 1).map (fun x : ℝ ↦ -x)) (Set.Ioi t) =
        (gaussianReal 0 1) (Set.Iio (-t)) := by
      rw [Measure.map_apply measurable_neg measurableSet_Ioi, hpre]
    rw [hmap] at hm
    simpa only [measureReal_def] using congrArg ENNReal.toReal hm.symm
  rw [hset, measureReal_union hdisj measurableSet_Iio, hsymm, ← two_mul]
  have hlt := mul_lt_mul_of_pos_left (mills_inequality_upper ht) two_pos
  refine hlt.trans_eq ?_
  rw [Real.sqrt_div zero_le_two, Real.sqrt_mul zero_le_two]
  field_simp
  rw [Real.sq_sqrt zero_le_two]

/-- **Mill's Inequality** (Wasserman, Theorem 4.7):
if `Z` has standard normal law `N(0, 1)` under `μ`, then for every `t > 0`,
`ℙ(|Z| > t) ≤ √(2 / π) * (exp(-t² / 2) / t)`. -/
theorem mills_inequality {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Z : Ω → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) μ) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t < |Z ω|} ≤ √(2 / Real.pi) * (Real.exp (-(t ^ 2 / 2)) / t) := by
  have hm : MeasurableSet {x : ℝ | t < |x|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  rw [hZ.measureReal_eq hm]
  exact (mills_inequality_two_sided ht).le

end MillsInequality

end AllOfStatistics.Ch04
