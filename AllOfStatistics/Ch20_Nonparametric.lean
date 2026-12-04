/-
Copyright (c) 2026 All of Statistics Formalization Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: All of Statistics Formalization Contributors
-/
module

public import AllOfStatistics.Ch03_Expectation
public import AllOfStatistics.Ch04_Inequalities
public import AllOfStatistics.Ch05_Convergence
public import AllOfStatistics.Ch06_Models
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import TauCeti.Statistics.Nonparametric.KernelDensity

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Chapter 20: Nonparametric Curve Estimation

Formalization of nonparametric density estimation and kernel regression from Chapter 20
of Larry Wasserman's *All of Statistics*:

* **20.1 (`ise`, `mise`, `mise_eq_int_bias_sq_add_int_variance`)**: Integrated Squared Error
  and Mean Integrated Squared Error decomposition into integrated squared bias plus
  integrated variance via Fubini/Tonelli and `Ch06.mse_eq_bias_sq_add_variance`.
* **20.3 & 20.4 (`histogramEstimator`, `histogram_mean_and_variance`,
  `histogram_mise_optimal_binwidth`)**: Binwise mean and variance of the histogram density
  estimator on `[0, 1]`, exact MISE decomposition, Lipschitz and `C^{1,1}` bias bounds with
  the `1 / 12` factor, and unique optimality of `h_* = (6 / (n R(f')))^(1/3)` yielding
  the `O(n^(-2/3))` MISE rate.
* **20.5, 20.6, 20.7 (`histogramCV`, `histogram_cv_unbiased`, `histogram_cv_shortcut`)**:
  Histogram leave-one-out cross-validation score, exact unbiasedness for `MISE - ∫ f^2`,
  and Wasserman's exact `O(m)` algebraic shortcut formula.
* **20.9 & 20.10 (`IsDensityConfidenceBand`, `histogram_confidence_band`,
  `histogram_confidence_band_asymptotic`)**: Simultaneous confidence bands for density
  estimation, finite-sample Bonferroni bands, and asymptotic variance-stabilized square-root
  bands via CLT and the Delta method.
* **20.12, 20.14, 20.15, 20.16 (`KernelDensityEstimation`)**: Bridges to
  `TauCeti.finiteKernelDensityEstimator` and `TauCeti.kernelDensityEstimator`, expectation
  as convolution `K_h * f`, Taylor bias bound `(1/2) μ₂(K) M h^2`, variance bound
  `R(K) ‖f‖_∞ / (n h)`, unique optimality of `h_* = (c₂ / (4 c₁ n))^(1/5)` yielding
  `O(n^(-4/5))`, exact unbiasedness of KDE cross-validation, and Stone's oracle risk ratio
  bridge.
* **20.20, 20.21, 20.22 (`NadarayaWatsonRegression`)**: Nadaraya–Watson kernel regression
  estimator, linear smoother MSE decomposition, and exact LOOCV shortcut identity
  `∑ (Yᵢ - r̂^{(-i)}(xᵢ))^2 = ∑ ((Yᵢ - r̂(xᵢ)) / (1 - lᵢ(xᵢ)))^2`.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace AllOfStatistics.Ch20

section ISEAndMISE

/-- **Integrated Squared Error (ISE)** (Wasserman, Section 20.1):
`ISE(f_hat, f) = ∫ x, (f_hat x - f x)^2 dx`. -/
noncomputable def ise (f f_hat : ℝ → ℝ) : ℝ :=
  ∫ x, (f_hat x - f x) ^ 2

/-- **Mean Integrated Squared Error (MISE)** (Wasserman, Section 20.1):
`MISE(f_hat, f) = 𝔼[ISE(f_hat, f)] = ∫ ω, ∫ x, (f_hat ω x - f x)^2 dx dP(ω)`. -/
noncomputable def mise {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (f : ℝ → ℝ)
    (f_hat : Ω → ℝ → ℝ) : ℝ :=
  ∫ ω, ise f (f_hat ω) ∂P

/-- **Tonelli Interchange for `ℝ≥0∞`-Valued Squared Error**:
For any jointly a.e. strongly measurable estimator `f_hat : Ω → ℝ → ℝ` and target `f : ℝ → ℝ`,
`∫⁻ ω, ∫⁻ x, ofReal ((f_hat ω x - f x)^2) ∂volume ∂P =`
`∫⁻ x, ∫⁻ ω, ofReal ((f_hat ω x - f x)^2) ∂P ∂volume`. -/
theorem lintegral_ise_swap {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [SFinite P] {f : ℝ → ℝ} {f_hat : Ω → ℝ → ℝ}
    (hf : AEStronglyMeasurable f volume)
    (hf_hat : AEStronglyMeasurable (Function.uncurry f_hat) (P.prod volume)) :
    ∫⁻ ω, ∫⁻ x, ENNReal.ofReal ((f_hat ω x - f x) ^ 2) ∂volume ∂P =
      ∫⁻ x, ∫⁻ ω, ENNReal.ofReal ((f_hat ω x - f x) ^ 2) ∂P ∂volume := by
  have hmeas :
      AEMeasurable (fun p : Ω × ℝ ↦ ENNReal.ofReal ((f_hat p.1 p.2 - f p.2) ^ 2))
        (P.prod volume) := by
    have hsub : AEStronglyMeasurable (fun p : Ω × ℝ ↦ (f_hat p.1 p.2 - f p.2) ^ 2)
        (P.prod volume) :=
      (hf_hat.sub hf.comp_snd).pow 2
    exact hsub.aemeasurable.ennreal_ofReal
  exact lintegral_lintegral_swap hmeas

/-- **MISE Bias–Variance Decomposition** (Wasserman, Section 20.1 / Theorem 6.9):
If `(ω, x) ↦ (f_hat ω x - f x)^2` is `P × volume`-integrable under a probability measure `P`,
then both the pointwise squared bias and pointwise variance are `volume`-integrable, and
`MISE(f_hat, f) = ∫ x, Bias(f_hat(x))^2 dx + ∫ x, Var(f_hat(x)) dx`. -/
theorem mise_eq_int_bias_sq_add_int_variance {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : ℝ → ℝ} {f_hat : Ω → ℝ → ℝ}
    (hf : AEStronglyMeasurable f volume)
    (hf_hat : AEStronglyMeasurable (Function.uncurry f_hat) (P.prod volume))
    (hint : Integrable (fun p : Ω × ℝ ↦ (f_hat p.1 p.2 - f p.2) ^ 2) (P.prod volume)) :
    Integrable (fun x ↦ (Ch06.bias P (fun ω ↦ f_hat ω x) (f x)) ^ 2) volume ∧
      Integrable (fun x ↦ Var[fun ω ↦ f_hat ω x; P]) volume ∧
      mise P f f_hat =
        (∫ x, (Ch06.bias P (fun ω ↦ f_hat ω x) (f x)) ^ 2) +
          ∫ x, Var[fun ω ↦ f_hat ω x; P] := by
  have hswap : mise P f f_hat = ∫ x, ∫ ω, (f_hat ω x - f x) ^ 2 ∂P := by
    simpa only [mise, ise] using integral_integral_swap hint
  have hint_x : Integrable (fun x ↦ ∫ ω, (f_hat ω x - f x) ^ 2 ∂P) volume :=
    hint.integral_prod_right
  have hae_int : ∀ᵐ x ∂volume, Integrable (fun ω ↦ (f_hat ω x - f x) ^ 2) P :=
    hint.prod_left_ae
  have hae_meas : ∀ᵐ x ∂volume, AEStronglyMeasurable (fun ω ↦ f_hat ω x) P :=
    hf_hat.prodMk_right
  have hae_mse :
      (fun x ↦ ∫ ω, (f_hat ω x - f x) ^ 2 ∂P) =ᵐ[volume]
        fun x ↦ (Ch06.bias P (fun ω ↦ f_hat ω x) (f x)) ^ 2 +
          Var[fun ω ↦ f_hat ω x; P] := by
    filter_upwards [hae_int, hae_meas] with x hx_int hx_meas
    have hmem_sub : MemLp (fun ω ↦ f_hat ω x - f x) 2 P :=
      (memLp_two_iff_integrable_sq (hx_meas.sub aestronglyMeasurable_const)).mpr hx_int
    have hmem : MemLp (fun ω ↦ f_hat ω x) 2 P := by
      convert hmem_sub.add (memLp_const (f x)) using 1
      ext ω
      simp only [Pi.add_apply]
      ring
    exact Ch06.mse_eq_bias_sq_add_variance hmem (f x)
  have hmean_meas : AEStronglyMeasurable (fun x ↦ ∫ ω, f_hat ω x ∂P) volume :=
    hf_hat.prod_swap.integral_prod_right'
  have hbias_meas :
      AEStronglyMeasurable (fun x ↦ (Ch06.bias P (fun ω ↦ f_hat ω x) (f x)) ^ 2) volume :=
    ((hmean_meas.sub hf).pow 2)
  have hvar_meas : AEStronglyMeasurable (fun x ↦ Var[fun ω ↦ f_hat ω x; P]) volume := by
    have hdiff_meas :
        AEStronglyMeasurable (fun p : Ω × ℝ ↦ (f_hat p.1 p.2 - ∫ ω, f_hat ω p.2 ∂P) ^ 2)
          (P.prod volume) :=
      (hf_hat.sub hmean_meas.comp_snd).pow 2
    have hvar_ae : (fun x ↦ ∫ ω, (f_hat ω x - ∫ ω', f_hat ω' x ∂P) ^ 2 ∂P) =ᵐ[volume]
        fun x ↦ Var[fun ω ↦ f_hat ω x; P] := by
      filter_upwards [hae_meas] with x hx_meas
      exact (variance_eq_integral hx_meas.aemeasurable).symm
    exact hdiff_meas.prod_swap.integral_prod_right'.congr hvar_ae
  have hbias_int : Integrable (fun x ↦ (Ch06.bias P (fun ω ↦ f_hat ω x) (f x)) ^ 2) volume := by
    refine hint_x.mono' hbias_meas ?_
    filter_upwards [hae_mse] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hx]
    exact le_add_of_nonneg_right (variance_nonneg _ _)
  have hvar_int : Integrable (fun x ↦ Var[fun ω ↦ f_hat ω x; P]) volume := by
    refine hint_x.mono' hvar_meas ?_
    filter_upwards [hae_mse] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (variance_nonneg _ _), hx]
    exact le_add_of_nonneg_left (sq_nonneg _)
  refine ⟨hbias_int, hvar_int, ?_⟩
  rw [hswap, integral_congr_ae hae_mse, integral_add hbias_int hvar_int]

end ISEAndMISE

section HistogramEstimator

/-- The bin width `h = 1 / m` of an `m`-bin histogram on `[0, 1]` (Wasserman, §20.2). -/
noncomputable def binWidth (m : ℕ) : ℝ :=
  (m : ℝ)⁻¹

/-- The `j`-th bin `B_j` (`j : Fin m`) of the regular partition of `[0, 1]` into `m` bins
of width `h = 1 / m`: `B₀ = [0, 1/m]` and `B_j = (j/m, (j+1)/m]` for `j > 0`
(Wasserman, §20.2). -/
noncomputable def histBin (m : ℕ) (j : Fin m) : Set ℝ :=
  if j.val = 0 then Set.Icc 0 (binWidth m)
  else Set.Ioc ((j.val : ℝ) * binWidth m) (((j.val + 1 : ℕ) : ℝ) * binWidth m)

theorem measurableSet_histBin (m : ℕ) (j : Fin m) : MeasurableSet (histBin m j) := by
  unfold histBin
  split_ifs
  · exact measurableSet_Icc
  · exact measurableSet_Ioc

theorem histBin_subset_Icc {m : ℕ} (hm : 0 < m) (j : Fin m) :
    histBin m j ⊆ Set.Icc 0 1 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h_pos : 0 < binWidth m := inv_pos.mpr hm_pos
  have hj1 : ((j.val + 1 : ℕ) : ℝ) * binWidth m ≤ 1 := by
    have hle : ((j.val + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast j.isLt
    calc ((j.val + 1 : ℕ) : ℝ) * binWidth m
        ≤ (m : ℝ) * binWidth m := mul_le_mul_of_nonneg_right hle h_pos.le
      _ = 1 := mul_inv_cancel₀ hm_pos.ne'
  unfold histBin
  split_ifs with h0
  · exact fun t ht ↦ ⟨ht.1, ht.2.trans (by simpa [h0] using hj1)⟩
  · have hj0 : 0 ≤ (j.val : ℝ) * binWidth m := by positivity
    exact fun t ht ↦ ⟨hj0.trans ht.1.le, ht.2.trans hj1⟩

theorem pairwise_disjoint_histBin (m : ℕ) :
    Pairwise fun j k : Fin m ↦ Disjoint (histBin m j) (histBin m k) := by
  intro j k hjk
  wlog hlt : j.val < k.val generalizing j k
  · exact (this hjk.symm (lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_iff.mpr hjk.symm))).symm
  have h_nonneg : 0 ≤ binWidth m := inv_nonneg.mpr (Nat.cast_nonneg m)
  have hk0 : k.val ≠ 0 := Nat.ne_zero_of_lt hlt
  have hle : ((j.val + 1 : ℕ) : ℝ) * binWidth m ≤ (k.val : ℝ) * binWidth m := by
    have : ((j.val + 1 : ℕ) : ℝ) ≤ k.val := by exact_mod_cast hlt
    exact mul_le_mul_of_nonneg_right this h_nonneg
  rw [Set.disjoint_left]
  intro t htj htk
  have htk_lo : (k.val : ℝ) * binWidth m < t := by
    unfold histBin at htk
    simp only [hk0, ↓reduceIte] at htk
    exact htk.1
  have htj_hi : t ≤ ((j.val + 1 : ℕ) : ℝ) * binWidth m := by
    unfold histBin at htj
    split_ifs at htj with hj0
    · simpa [hj0] using htj.2
    · exact htj.2
  linarith

theorem iUnion_histBin_eq_Icc {m : ℕ} (hm : 0 < m) :
    (⋃ j : Fin m, histBin m j) = Set.Icc (0 : ℝ) 1 := by
  apply Set.Subset.antisymm
  · exact Set.iUnion_subset fun j ↦ histBin_subset_Icc hm j
  · intro t ht
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    by_cases ht0 : t ≤ binWidth m
    · refine Set.mem_iUnion.mpr ⟨⟨0, hm⟩, ?_⟩
      unfold histBin
      simp only [↓reduceIte]
      exact ⟨ht.1, ht0⟩
    · push Not at ht0
      have h1 : 1 < t * m := by
        rw [binWidth, inv_eq_one_div, div_lt_iff₀ hm_pos] at ht0
        linarith
      have hle : t * m ≤ m := by
        calc t * m ≤ 1 * m := mul_le_mul_of_nonneg_right ht.2 hm_pos.le
          _ = m := one_mul _
      set c := Nat.ceil (t * m)
      have hc1 : 1 < c := Nat.lt_ceil.mpr (by simpa using h1)
      have hcm : c ≤ m := Nat.ceil_le.mpr hle
      set k := c - 1
      have hk_pos : 0 < k := by omega
      have hk_lt : k < m := by omega
      have hkc : k + 1 = c := by omega
      have hk_lo : (k : ℝ) < t * m := by
        rw [← Nat.lt_ceil]
        omega
      have hk_hi : t * m ≤ ((k + 1 : ℕ) : ℝ) := by
        rw [hkc]
        exact Nat.le_ceil _
      refine Set.mem_iUnion.mpr ⟨⟨k, hk_lt⟩, ?_⟩
      unfold histBin
      simp only [hk_pos.ne', ↓reduceIte]
      refine ⟨?_, ?_⟩
      · calc (k : ℝ) * binWidth m = (k : ℝ) / m := by rw [binWidth, div_eq_mul_inv]
          _ < t := (div_lt_iff₀ hm_pos).mpr hk_lo
      · calc t = (t * m) * binWidth m := by
              rw [binWidth, mul_assoc, mul_inv_cancel₀ hm_pos.ne', mul_one]
          _ ≤ ((k + 1 : ℕ) : ℝ) * binWidth m :=
              mul_le_mul_of_nonneg_right hk_hi (inv_nonneg.mpr hm_pos.le)

theorem volume_histBin {m : ℕ} (j : Fin m) :
    volume (histBin m j) = ENNReal.ofReal (binWidth m) := by
  unfold histBin
  split_ifs
  · rw [Real.volume_Icc, sub_zero]
  · rw [Real.volume_Ioc]
    congr 1
    push_cast
    ring

theorem volume_real_histBin {m : ℕ} (j : Fin m) :
    volume.real (histBin m j) = binWidth m := by
  rw [measureReal_def, volume_histBin j, ENNReal.toReal_ofReal]
  exact inv_nonneg.mpr (Nat.cast_nonneg m)

/-- Number of observations in `x : Fin n → ℝ` falling into bin `histBin m j`. -/
noncomputable def histCount {n : ℕ} (m : ℕ) (x : Fin n → ℝ) (j : Fin m) : ℝ :=
  ∑ i : Fin n, (histBin m j).indicator (1 : ℝ → ℝ) (x i)

/-- Empirical bin proportion `p̂_j = ν_j / n` for bin `histBin m j`. -/
noncomputable def histBinProbHat {n : ℕ} (m : ℕ) (x : Fin n → ℝ) (j : Fin m) : ℝ :=
  (n : ℝ)⁻¹ * histCount m x j

/-- The **histogram density estimator** (Wasserman, Definition 20.2):
`f̂_n(t) = (n h)⁻¹ ∑_i 1_{x_i ∈ B_j} = p̂_j / h` for `t ∈ B_j`, and `0` outside `[0, 1]`. -/
noncomputable def histogramEstimator {n : ℕ} (m : ℕ) (x : Fin n → ℝ) (t : ℝ) : ℝ :=
  ∑ j : Fin m, (histBin m j).indicator (fun _ ↦ histBinProbHat m x j / binWidth m) t

/-- True probability `p_j = ν(B_j)` of bin `histBin m j` under measure `ν`. -/
noncomputable def histBinProb (ν : Measure ℝ) (m : ℕ) (j : Fin m) : ℝ :=
  ν.real (histBin m j)

/-- Mean histogram density `f_bar(t) = ∑_j 1_{B_j}(t) (p_j / h)` under law `ν`. -/
noncomputable def histMeanDensity (ν : Measure ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  ∑ j : Fin m, (histBin m j).indicator (fun _ ↦ histBinProb ν m j / binWidth m) t

theorem histogramEstimator_apply_of_mem {n : ℕ} (m : ℕ) (x : Fin n → ℝ) {j : Fin m} {t : ℝ}
    (ht : t ∈ histBin m j) :
    histogramEstimator m x t = histBinProbHat m x j / binWidth m := by
  unfold histogramEstimator
  rw [Finset.sum_eq_single j]
  · simp [ht]
  · intro k _ hkj
    have hdisj := pairwise_disjoint_histBin m hkj.symm
    have hnot : t ∉ histBin m k := Set.disjoint_left.mp hdisj ht
    simp [hnot]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

theorem histogramEstimator_apply_of_notMem {n m : ℕ} (hm : 0 < m) (x : Fin n → ℝ) {t : ℝ}
    (ht : t ∉ Set.Icc (0 : ℝ) 1) : histogramEstimator m x t = 0 := by
  unfold histogramEstimator
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hnot : t ∉ histBin m j := fun h ↦ ht (histBin_subset_Icc hm j h)
  simp [hnot]

theorem histMeanDensity_apply_of_mem {ν : Measure ℝ} {m : ℕ} {j : Fin m} {t : ℝ}
    (ht : t ∈ histBin m j) :
    histMeanDensity ν m t = histBinProb ν m j / binWidth m := by
  unfold histMeanDensity
  rw [Finset.sum_eq_single j]
  · simp [ht]
  · intro k _ hkj
    have hdisj := pairwise_disjoint_histBin m hkj.symm
    have hnot : t ∉ histBin m k := Set.disjoint_left.mp hdisj ht
    simp [hnot]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

theorem histMeanDensity_apply_of_notMem {ν : Measure ℝ} {m : ℕ} (hm : 0 < m) {t : ℝ}
    (ht : t ∉ Set.Icc (0 : ℝ) 1) : histMeanDensity ν m t = 0 := by
  unfold histMeanDensity
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hnot : t ∉ histBin m j := fun h ↦ ht (histBin_subset_Icc hm j h)
  simp [hnot]

theorem histogramEstimator_nonneg {n : ℕ} (m : ℕ) (x : Fin n → ℝ) (t : ℝ) :
    0 ≤ histogramEstimator m x t := by
  unfold histogramEstimator
  refine Finset.sum_nonneg fun j _ ↦ Set.indicator_nonneg (fun _ _ ↦ ?_) _
  unfold histBinProbHat histCount binWidth
  refine div_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg m))
  exact Finset.sum_nonneg fun i _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _

theorem histMeanDensity_nonneg (ν : Measure ℝ) (m : ℕ) (t : ℝ) :
    0 ≤ histMeanDensity ν m t := by
  unfold histMeanDensity
  refine Finset.sum_nonneg fun j _ ↦ Set.indicator_nonneg (fun _ _ ↦ ?_) _
  exact div_nonneg measureReal_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m))

theorem measurable_histogramEstimator_apply {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (m : ℕ)
    {X : Fin n → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (t : ℝ) :
    Measurable fun ω ↦ histogramEstimator m (fun i ↦ X i ω) t := by
  unfold histogramEstimator histBinProbHat histCount
  refine Finset.measurable_sum _ fun j _ ↦ ?_
  by_cases ht : t ∈ histBin m j
  · simp only [Set.indicator_of_mem ht]
    refine ((Finset.measurable_sum _ fun i _ ↦ ?_).const_mul _).div_const _
    exact (measurable_one.indicator (measurableSet_histBin m j)).comp (hX i)
  · simp [ht]

theorem measurable_histogramEstimator_uncurry {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (m : ℕ)
    {X : Fin n → Ω → ℝ} (hX : ∀ i, Measurable (X i)) :
    Measurable fun p : Ω × ℝ ↦ histogramEstimator m (fun i ↦ X i p.1) p.2 := by
  unfold histogramEstimator histBinProbHat histCount
  refine Finset.measurable_sum _ fun j _ ↦ ?_
  have h1 : Measurable fun p : Ω × ℝ ↦
      ((n : ℝ)⁻¹ * ∑ i : Fin n, (histBin m j).indicator (1 : ℝ → ℝ) (X i p.1)) / binWidth m := by
    refine ((Finset.measurable_sum _ fun i _ ↦ ?_).const_mul _).div_const _
    exact (measurable_one.indicator (measurableSet_histBin m j)).comp
      ((hX i).comp measurable_fst)
  exact Measurable.ite (measurable_snd (measurableSet_histBin m j)) h1 measurable_const

theorem sum_histCount_eq {n m : ℕ} (hm : 0 < m) {x : Fin n → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) :
    ∑ j : Fin m, histCount m x j = n := by
  unfold histCount
  rw [Finset.sum_comm]
  have hi (i : Fin n) : ∑ j : Fin m, (histBin m j).indicator (1 : ℝ → ℝ) (x i) = 1 := by
    have hmem : x i ∈ ⋃ j : Fin m, histBin m j := by
      rw [iUnion_histBin_eq_Icc hm]
      exact hx i
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hmem
    rw [Finset.sum_eq_single j]
    · simp [hj]
    · intro k _ hkj
      have hnot : x i ∉ histBin m k :=
        Set.disjoint_left.mp (pairwise_disjoint_histBin m hkj.symm) hj
      simp [hnot]
    · intro h
      exact absurd (Finset.mem_univ j) h
  simp [hi]

theorem sum_histBinProbHat_eq_one {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {x : Fin n → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) :
    ∑ j : Fin m, histBinProbHat m x j = 1 := by
  unfold histBinProbHat
  rw [← Finset.mul_sum, sum_histCount_eq hm hx, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne')]

theorem integral_histogramEstimator {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {x : Fin n → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) :
    ∫ t, histogramEstimator m x t = 1 := by
  unfold histogramEstimator
  have hint (j : Fin m) :
      Integrable ((histBin m j).indicator fun _ ↦ histBinProbHat m x j / binWidth m) := by
    rw [integrable_indicator_iff (measurableSet_histBin m j)]
    exact integrableOn_const (by rw [volume_histBin j]; exact ENNReal.ofReal_lt_top.ne)
  rw [integral_finsetSum _ fun j _ ↦ hint j]
  have hm_ne : binWidth m ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hm.ne')
  have hterm (j : Fin m) :
      ∫ t, (histBin m j).indicator (fun _ ↦ histBinProbHat m x j / binWidth m) t =
        histBinProbHat m x j := by
    rw [integral_indicator (measurableSet_histBin m j), setIntegral_const, smul_eq_mul,
      volume_real_histBin j, mul_div_cancel₀ _ hm_ne]
  simp_rw [hterm]
  exact sum_histBinProbHat_eq_one hn hm hx

theorem integral_sq_histogramEstimator {n m : ℕ} (hm : 0 < m) (x : Fin n → ℝ) :
    ∫ t, (histogramEstimator m x t) ^ 2 =
      ∑ j : Fin m, (histBinProbHat m x j) ^ 2 / binWidth m := by
  have hm_ne : binWidth m ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hm.ne')
  have hsq : (fun t ↦ (histogramEstimator m x t) ^ 2) =
      fun t ↦ ∑ j : Fin m, (histBin m j).indicator
        (fun _ ↦ (histBinProbHat m x j / binWidth m) ^ 2) t := by
    ext t
    by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
    · have hmem : t ∈ ⋃ j : Fin m, histBin m j := by rwa [iUnion_histBin_eq_Icc hm]
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hmem
      rw [histogramEstimator_apply_of_mem m x hj, Finset.sum_eq_single j]
      · simp [hj]
      · intro k _ hkj
        have hnot : t ∉ histBin m k :=
          Set.disjoint_left.mp (pairwise_disjoint_histBin m hkj.symm) hj
        simp [hnot]
      · intro h
        exact absurd (Finset.mem_univ j) h
    · rw [histogramEstimator_apply_of_notMem hm x ht]
      symm
      rw [zero_pow two_ne_zero]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hnot : t ∉ histBin m j := fun h ↦ ht (histBin_subset_Icc hm j h)
      simp [hnot]
  rw [hsq, integral_finsetSum]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_indicator (measurableSet_histBin m j), setIntegral_const, smul_eq_mul,
      volume_real_histBin j]
    field_simp [hm_ne]
  · intro j _
    rw [integrable_indicator_iff (measurableSet_histBin m j)]
    exact integrableOn_const (by rw [volume_histBin j]; exact ENNReal.ofReal_lt_top.ne)

/-- **Mean and Variance of the Histogram Estimator** (Wasserman, Theorem 20.3):
For i.i.d. observations `X : Fin n → Ω → ℝ` (`0 < n`, `0 < m`) with common law `ν` under `P`:
1. At `t ∈ histBin m j`, `𝔼[f̂_n(t)] = p_j / h` and `Var(f̂_n(t)) = p_j (1 - p_j) / (n h^2)`,
   where `p_j = ν.real (histBin m j)` and `h = 1 / m`.
2. Outside `[0, 1]`, both `𝔼[f̂_n(t)]` and `Var(f̂_n(t))` vanish. -/
theorem histogram_mean_and_variance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ν : Measure ℝ} {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {X : Fin n → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i))
    (hX_law : ∀ i, P.map (X i) = ν) (hX_indep : iIndepFun X P) :
    (∀ j : Fin m, ∀ t ∈ histBin m j,
      P[fun ω ↦ histogramEstimator m (fun i ↦ X i ω) t] =
        histBinProb ν m j / binWidth m ∧
      Var[fun ω ↦ histogramEstimator m (fun i ↦ X i ω) t; P] =
        histBinProb ν m j * (1 - histBinProb ν m j) / (n * binWidth m ^ 2)) ∧
    (∀ t ∉ Set.Icc (0 : ℝ) 1,
      P[fun ω ↦ histogramEstimator m (fun i ↦ X i ω) t] = 0 ∧
      Var[fun ω ↦ histogramEstimator m (fun i ↦ X i ω) t; P] = 0) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  constructor
  · intro j t ht
    have h_eq : (fun ω ↦ histogramEstimator m (fun i ↦ X i ω) t) =
        fun ω ↦ ((n : ℝ) * binWidth m)⁻¹ *
          ∑ i : Fin n, (histBin m j).indicator (1 : ℝ → ℝ) (X i ω) := by
      ext ω
      rw [histogramEstimator_apply_of_mem m _ ht]
      unfold histBinProbHat histCount
      ring
    have hind_meas : Measurable ((histBin m j).indicator (1 : ℝ → ℝ)) :=
      measurable_one.indicator (measurableSet_histBin m j)
    have hind_int (i : Fin n) :
        Integrable (fun ω ↦ (histBin m j).indicator (1 : ℝ → ℝ) (X i ω)) P := by
      refine Integrable.of_bound (hind_meas.comp (hX_meas i)).aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ ?_)
      by_cases hxi : X i ω ∈ histBin m j <;> simp [hxi]
    have hind_memLp (i : Fin n) :
        MemLp (fun ω ↦ (histBin m j).indicator (1 : ℝ → ℝ) (X i ω)) 2 P := by
      refine MemLp.of_bound (hind_meas.comp (hX_meas i)).aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ ?_)
      by_cases hxi : X i ω ∈ histBin m j <;> simp [hxi]
    have hmean_i (i : Fin n) :
        P[fun ω ↦ (histBin m j).indicator (1 : ℝ → ℝ) (X i ω)] = histBinProb ν m j := by
      rw [← integral_map (hX_meas i).aemeasurable hind_meas.aestronglyMeasurable, hX_law i,
        integral_indicator_one (measurableSet_histBin m j), histBinProb]
    have hvar_i (i : Fin n) :
        Var[fun ω ↦ (histBin m j).indicator (1 : ℝ → ℝ) (X i ω); P] =
          histBinProb ν m j * (1 - histBinProb ν m j) := by
      rw [Ch03.variance_eq_sub_sq (hind_memLp i), hmean_i i]
      have hsq : (fun ω ↦ ((histBin m j).indicator (1 : ℝ → ℝ) (X i ω)) ^ 2) =
          fun ω ↦ (histBin m j).indicator (1 : ℝ → ℝ) (X i ω) := by
        ext ω
        by_cases hxi : X i ω ∈ histBin m j <;> simp [hxi]
      change P[fun ω ↦ ((histBin m j).indicator (1 : ℝ → ℝ) (X i ω)) ^ 2] -
          (histBinProb ν m j) ^ 2 = _
      rw [hsq, hmean_i i]
      ring
    refine ⟨?_, ?_⟩
    · rw [h_eq, integral_const_mul, integral_finsetSum _ fun i _ ↦ hind_int i]
      simp_rw [hmean_i, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      field_simp [hn_ne]
    · have hindep_ind :
          iIndepFun (fun i ω ↦ (histBin m j).indicator (1 : ℝ → ℝ) (X i ω)) P :=
        hX_indep.comp (fun _ ↦ (histBin m j).indicator (1 : ℝ → ℝ)) (fun _ ↦ hind_meas)
      have hvar_sum :
          Var[∑ i : Fin n, fun ω ↦ (histBin m j).indicator (1 : ℝ → ℝ) (X i ω); P] =
            ∑ i : Fin n, Var[fun ω ↦ (histBin m j).indicator (1 : ℝ → ℝ) (X i ω); P] :=
        Ch03.variance_finset_sum_of_indep (fun _ _ _ _ hij ↦ hindep_ind.indepFun hij)
          (fun i _ ↦ hind_memLp i)
      rw [h_eq, variance_const_mul]
      have hsum_fn : (fun ω ↦ ∑ i : Fin n, (histBin m j).indicator (1 : ℝ → ℝ) (X i ω)) =
          ∑ i : Fin n, fun ω ↦ (histBin m j).indicator (1 : ℝ → ℝ) (X i ω) := by
        ext ω; simp
      rw [hsum_fn, hvar_sum]
      simp_rw [hvar_i, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      have hm_ne : binWidth m ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hm.ne')
      field_simp [hn_ne, hm_ne]
  · intro t ht
    have h0 : (fun ω ↦ histogramEstimator m (fun i ↦ X i ω) t) = 0 := by
      ext ω
      exact histogramEstimator_apply_of_notMem hm _ ht
    simp [h0]

/-- Exact MISE decomposition for the histogram estimator on `[0, 1]` (Wasserman, Theorem 20.4):
for i.i.d. draws from a density `f` supported on `[0, 1]` with `f ∈ L²(volume)`,
`MISE(f̂_n, f) = ∫_{[0,1]} (f_bar - f)^2 + ∑ j, p_j (1 - p_j) / (n h)`,
and the integrated variance term is bounded above by `(n h)⁻¹`. -/
theorem histogram_mise_decomp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ν : Measure ℝ} {f : ℝ → ℝ} {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {X : Fin n → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i))
    (hX_law : ∀ i, P.map (X i) = ν) (hX_indep : iIndepFun X P)
    (hf : TauCeti.HasDensity ν volume f) (hf_supp : ∀ t ∉ Set.Icc (0 : ℝ) 1, f t = 0)
    (hf_L2 : MemLp f 2 volume) :
    mise P f (fun ω ↦ histogramEstimator m (fun i ↦ X i ω)) =
        (∫ t in Set.Icc (0 : ℝ) 1, (histMeanDensity ν m t - f t) ^ 2) +
          ∑ j : Fin m, histBinProb ν m j * (1 - histBinProb ν m j) / (n * binWidth m) ∧
      ∑ j : Fin m, histBinProb ν m j * (1 - histBinProb ν m j) / (n * binWidth m) ≤
        ((n : ℝ) * binWidth m)⁻¹ := by
  have h_bound (ω : Ω) (t : ℝ) :
      histogramEstimator m (fun i ↦ X i ω) t ≤
        (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (m : ℝ)) t := by
    by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem ht]
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp ((iUnion_histBin_eq_Icc hm).symm ▸ ht)
      rw [histogramEstimator_apply_of_mem m _ hj]
      have hcnt : histCount m (fun i ↦ X i ω) j ≤ n := by
        unfold histCount
        calc ∑ i : Fin n, (histBin m j).indicator (1 : ℝ → ℝ) (X i ω)
            ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
              by_cases hxi : X i ω ∈ histBin m j <;> simp [hxi]
          _ = n := by simp
      have hprob : histBinProbHat m (fun i ↦ X i ω) j ≤ 1 := by
        unfold histBinProbHat
        calc (n : ℝ)⁻¹ * histCount m (fun i ↦ X i ω) j
            ≤ (n : ℝ)⁻¹ * n := mul_le_mul_of_nonneg_left hcnt (inv_nonneg.mpr (Nat.cast_nonneg n))
          _ = 1 := inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne')
      calc histBinProbHat m (fun i ↦ X i ω) j / binWidth m
          ≤ 1 / binWidth m := div_le_div_of_nonneg_right hprob
            (inv_nonneg.mpr (Nat.cast_nonneg m))
        _ = m := by simp [binWidth]
    · rw [Set.indicator_of_notMem ht, histogramEstimator_apply_of_notMem hm _ ht]
  have hmeas_uncurry :
      AEStronglyMeasurable (Function.uncurry fun ω t ↦ histogramEstimator m (fun i ↦ X i ω) t)
        (P.prod volume) :=
    (measurable_histogramEstimator_uncurry m hX_meas).aestronglyMeasurable
  have hint_prod :
      Integrable (fun p : Ω × ℝ ↦ (histogramEstimator m (fun i ↦ X i p.1) p.2 - f p.2) ^ 2)
        (P.prod volume) := by
    have hdom : Integrable (fun p : Ω × ℝ ↦
        2 * (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (m : ℝ) ^ 2) p.2 + 2 * f p.2 ^ 2)
        (P.prod volume) := by
      have hi1 : Integrable (fun t : ℝ ↦ (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (m : ℝ) ^ 2) t)
          volume := by
        rw [integrable_indicator_iff measurableSet_Icc]
        exact integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne)
      have hi2 : Integrable (fun t : ℝ ↦ f t ^ 2) volume := by
        simpa [pow_two] using hf_L2.integrable_sq
      exact ((hi1.const_mul 2).add (hi2.const_mul 2)).comp_snd P
    refine hdom.mono' ((hmeas_uncurry.sub hf.measurable.aestronglyMeasurable.comp_snd).pow 2)
      (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hnn := histogramEstimator_nonneg m (fun i ↦ X i p.1) p.2
    have hle := h_bound p.1 p.2
    have hsq_le : histogramEstimator m (fun i ↦ X i p.1) p.2 ^ 2 ≤
        (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (m : ℝ) ^ 2) p.2 := by
      by_cases hp : p.2 ∈ Set.Icc (0 : ℝ) 1
      · simp only [Set.indicator_of_mem hp] at hle ⊢
        exact pow_le_pow_left₀ hnn hle 2
      · simp only [Set.indicator_of_notMem hp] at hle ⊢
        have h0 : histogramEstimator m (fun i ↦ X i p.1) p.2 = 0 := le_antisymm hle hnn
        simp [h0]
    nlinarith [sq_nonneg (histogramEstimator m (fun i ↦ X i p.1) p.2 + f p.2)]
  obtain ⟨_, _, hdecomp⟩ :=
    mise_eq_int_bias_sq_add_int_variance hf.measurable.aestronglyMeasurable hmeas_uncurry hint_prod
  have hmv := histogram_mean_and_variance hn hm hX_meas hX_law hX_indep
  have hbias_eq :
      (fun t ↦ (Ch06.bias P (fun ω ↦ histogramEstimator m (fun i ↦ X i ω) t) (f t)) ^ 2) =
        (Set.Icc (0 : ℝ) 1).indicator (fun t ↦ (histMeanDensity ν m t - f t) ^ 2) := by
    ext t
    by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem ht]
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp ((iUnion_histBin_eq_Icc hm).symm ▸ ht)
      rw [Ch06.bias, (hmv.1 j t hj).1, histMeanDensity_apply_of_mem hj]
    · rw [Set.indicator_of_notMem ht, Ch06.bias, (hmv.2 t ht).1, hf_supp t ht]
      simp
  have hvar_eq :
      (fun t ↦ Var[fun ω ↦ histogramEstimator m (fun i ↦ X i ω) t; P]) =
        fun t ↦ ∑ j : Fin m, (histBin m j).indicator
          (fun _ ↦ histBinProb ν m j * (1 - histBinProb ν m j) / (n * binWidth m ^ 2)) t := by
    ext t
    by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp ((iUnion_histBin_eq_Icc hm).symm ▸ ht)
      rw [(hmv.1 j t hj).2, Finset.sum_eq_single j]
      · simp [hj]
      · intro k _ hkj
        have hnot : t ∉ histBin m k :=
          Set.disjoint_left.mp (pairwise_disjoint_histBin m hkj.symm) hj
        simp [hnot]
      · intro hj_mem
        exact absurd (Finset.mem_univ j) hj_mem
    · rw [(hmv.2 t ht).2]
      symm
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hnot : t ∉ histBin m j := fun h ↦ ht (histBin_subset_Icc hm j h)
      simp [hnot]
  have hvar_int :
      ∫ t, Var[fun ω ↦ histogramEstimator m (fun i ↦ X i ω) t; P] =
        ∑ j : Fin m, histBinProb ν m j * (1 - histBinProb ν m j) / (n * binWidth m) := by
    rw [hvar_eq, integral_finsetSum]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_indicator (measurableSet_histBin m j), setIntegral_const, smul_eq_mul,
        volume_real_histBin j]
      have hm_ne : binWidth m ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hm.ne')
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      field_simp [hm_ne, hn_ne]
    · intro j _
      rw [integrable_indicator_iff (measurableSet_histBin m j)]
      exact integrableOn_const (by rw [volume_histBin j]; exact ENNReal.ofReal_lt_top.ne)
  have h_prob_nu : IsProbabilityMeasure ν := by
    have hmap : IsProbabilityMeasure (P.map (X ⟨0, hn⟩)) := inferInstance
    rwa [hX_law ⟨0, hn⟩] at hmap
  have h_pj_le : ∀ j : Fin m, histBinProb ν m j ≤ 1 := fun _ ↦ measureReal_le_one
  have h_sum_pj : ∑ j : Fin m, histBinProb ν m j ≤ 1 := by
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin m)) : Set (Fin m))
        (histBin m) :=
      fun j _ k _ hjk ↦ pairwise_disjoint_histBin m hjk
    have hunion :
        (∑ j : Fin m, ν.real (histBin m j)) = ν.real (⋃ j ∈ (Finset.univ : Finset (Fin m)),
          histBin m j) :=
      (measureReal_biUnion_finset hdisj (fun j _ ↦ measurableSet_histBin m j)).symm
    change ∑ j : Fin m, ν.real (histBin m j) ≤ 1
    rw [hunion]
    exact measureReal_le_one
  have h_var_le :
      ∑ j : Fin m, histBinProb ν m j * (1 - histBinProb ν m j) / (n * binWidth m) ≤
        ((n : ℝ) * binWidth m)⁻¹ := by
    have hdenom : 0 < (n : ℝ) * binWidth m :=
      mul_pos (Nat.cast_pos.mpr hn) (inv_pos.mpr (Nat.cast_pos.mpr hm))
    calc ∑ j : Fin m, histBinProb ν m j * (1 - histBinProb ν m j) / (n * binWidth m)
        ≤ ∑ j : Fin m, histBinProb ν m j / (n * binWidth m) := by
          refine Finset.sum_le_sum fun j _ ↦ div_le_div_of_nonneg_right ?_ hdenom.le
          exact mul_le_of_le_one_right measureReal_nonneg (sub_le_self 1 measureReal_nonneg)
      _ = (∑ j : Fin m, histBinProb ν m j) / (n * binWidth m) := by
          rw [← Finset.sum_div]
      _ ≤ 1 / (n * binWidth m) := div_le_div_of_nonneg_right h_sum_pj hdenom.le
      _ = ((n : ℝ) * binWidth m)⁻¹ := one_div _
  refine ⟨?_, h_var_le⟩
  rw [hdecomp, hbias_eq, integral_indicator measurableSet_Icc, hvar_int]

private lemma intervalIntegral_sub_sq_eq {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) :
    ∫ x in a..b, ∫ y in a..b, (f x - f y) ^ 2 =
      2 * (b - a) * ∫ x in a..b, (f x - (b - a)⁻¹ * ∫ u in a..b, f u) ^ 2 := by
  set h := b - a
  set fbar := h⁻¹ * ∫ u in a..b, f u
  have hh : h ≠ 0 := (sub_pos.mpr hab).ne'
  have hi_f : IntervalIntegrable f volume a b := hf.intervalIntegrable_of_Icc hab.le
  have hi_f2 : IntervalIntegrable (fun u ↦ f u ^ 2) volume a b :=
    (hf.pow 2).intervalIntegrable_of_Icc hab.le
  have hint_f : ∫ u in a..b, f u = h * fbar := by
    simp only [fbar]
    field_simp [hh]
  have h_inner (x : ℝ) :
      ∫ y in a..b, (f x - f y) ^ 2 =
        h * f x ^ 2 - 2 * f x * (h * fbar) + ∫ y in a..b, f y ^ 2 := by
    have h_exp : (fun y ↦ (f x - f y) ^ 2) =
        fun y ↦ (f x ^ 2 - 2 * f x * f y) + f y ^ 2 := by
      ext y; ring
    rw [h_exp, intervalIntegral.integral_add ((intervalIntegrable_const).sub
      (hi_f.const_mul (2 * f x))) hi_f2]
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      (hi_f.const_mul (2 * f x))]
    rw [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
      hint_f]
  simp_rw [h_inner]
  have h1 : (fun x ↦ h * f x ^ 2 - 2 * f x * (h * fbar) + ∫ y in a..b, f y ^ 2) =
      fun x ↦ (h * f x ^ 2 - (2 * h * fbar) * f x) + ∫ y in a..b, f y ^ 2 := by
    ext x; ring
  rw [h1, intervalIntegral.integral_add ((hi_f2.const_mul h).sub (hi_f.const_mul (2 * h * fbar)))
    intervalIntegrable_const]
  rw [intervalIntegral.integral_sub (hi_f2.const_mul h) (hi_f.const_mul (2 * h * fbar))]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul, hint_f]
  have hrhs :
      ∫ x in a..b, (f x - fbar) ^ 2 = (∫ x in a..b, f x ^ 2) - h * fbar ^ 2 := by
    have h_exp : (fun x ↦ (f x - fbar) ^ 2) = fun x ↦ (f x ^ 2 - 2 * fbar * f x) + fbar ^ 2 := by
      ext x; ring
    rw [h_exp, intervalIntegral.integral_add (hi_f2.sub (hi_f.const_mul (2 * fbar)))
      intervalIntegrable_const]
    rw [intervalIntegral.integral_sub hi_f2 (hi_f.const_mul (2 * fbar)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, hint_f]
    ring
  rw [hrhs]
  ring

private lemma intervalIntegral_sq_sub_eq (a b : ℝ) :
    ∫ x in a..b, ∫ y in a..b, (x - y) ^ 2 = (b - a) ^ 4 / 6 := by
  have h_in (x : ℝ) :
      ∫ y in a..b, (x - y) ^ 2 = ((x - a) ^ 3 - (x - b) ^ 3) / 3 := by
    rw [intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ 2) x, integral_pow]
    norm_num
  simp_rw [h_in]
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) a b)
      (Continuous.intervalIntegrable (by fun_prop) a b),
    intervalIntegral.integral_comp_sub_right (fun u ↦ u ^ 3) a,
    intervalIntegral.integral_comp_sub_right (fun u ↦ u ^ 3) b,
    integral_pow, integral_pow]
  norm_num
  ring

/-- **Binwise Lipschitz Bias Bound** (Wasserman, Theorem 20.4):
On an interval `[a, b]` of width `h = b - a > 0`, if `f` is `L`-Lipschitz (`L ≥ 0`) on `[a, b]`,
then `∫ t in Ioc a b, (h⁻¹ ∫_{Ioc a b} f - f t)^2 ≤ L^2 h^3 / 12`. -/
theorem integral_sq_sub_mean_le_of_lipschitz {a b L : ℝ} (hab : a < b) (hL : 0 ≤ L)
    {f : ℝ → ℝ} (hf : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |f x - f y| ≤ L * |x - y|) :
    ∫ t in Set.Ioc a b, ((b - a)⁻¹ * (∫ u in Set.Ioc a b, f u) - f t) ^ 2 ≤
      L ^ 2 * (b - a) ^ 3 / 12 := by
  have hcont : ContinuousOn f (Set.Icc a b) := by
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    refine ⟨ε / (L + 1), div_pos hε (by linarith), fun y hy hxy ↦ ?_⟩
    rw [Real.dist_eq] at hxy ⊢
    calc |f y - f x| ≤ L * |y - x| := hf y hy x hx
      _ ≤ L * (ε / (L + 1)) := mul_le_mul_of_nonneg_left hxy.le hL
      _ < (L + 1) * (ε / (L + 1)) :=
          mul_lt_mul_of_pos_right (by linarith) (div_pos hε (by linarith))
      _ = ε := mul_div_cancel₀ ε (by linarith)
  have hh : 0 < b - a := sub_pos.mpr hab
  have h_eq :
      ∫ t in Set.Ioc a b, ((b - a)⁻¹ * (∫ u in Set.Ioc a b, f u) - f t) ^ 2 =
        (2 * (b - a))⁻¹ * ∫ x in a..b, ∫ y in a..b, (f x - f y) ^ 2 := by
    rw [intervalIntegral_sub_sq_eq hab hcont]
    have hlhs : ∫ t in Set.Ioc a b, ((b - a)⁻¹ * (∫ u in Set.Ioc a b, f u) - f t) ^ 2 =
        ∫ x in a..b, (f x - (b - a)⁻¹ * ∫ u in a..b, f u) ^ 2 := by
      rw [intervalIntegral.integral_of_le hab.le]
      refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
      rw [intervalIntegral.integral_of_le hab.le]
      ring
    rw [hlhs, ← mul_assoc, inv_mul_cancel₀ (mul_ne_zero two_ne_zero hh.ne'), one_mul]
  rw [h_eq]
  have h_mono_in (x : ℝ) (hx : x ∈ Set.Icc a b) :
      ∫ y in a..b, (f x - f y) ^ 2 ≤ ∫ y in a..b, L ^ 2 * (x - y) ^ 2 := by
    refine intervalIntegral.integral_mono_on hab.le
      (((continuousOn_const.sub hcont).pow 2).intervalIntegrable_of_Icc hab.le)
      (Continuous.intervalIntegrable (by fun_prop) a b) fun y hy ↦ ?_
    calc (f x - f y) ^ 2 = |f x - f y| ^ 2 := (sq_abs _).symm
      _ ≤ (L * |x - y|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hf x hx y hy) 2
      _ = L ^ 2 * (x - y) ^ 2 := by rw [mul_pow, sq_abs]
  have h_cont_outer : ContinuousOn (fun x ↦ ∫ y in a..b, (f x - f y) ^ 2) (Set.Icc a b) := by
    have h_fub : (fun x ↦ ∫ y in a..b, (f x - f y) ^ 2) =
        fun x ↦ (b - a) * f x ^ 2 - 2 * f x * (∫ y in a..b, f y) + ∫ y in a..b, f y ^ 2 := by
      ext x
      have hi_f : IntervalIntegrable f volume a b := hcont.intervalIntegrable_of_Icc hab.le
      have hi_f2 : IntervalIntegrable (fun u ↦ f u ^ 2) volume a b :=
        (hcont.pow 2).intervalIntegrable_of_Icc hab.le
      have h_exp : (fun y ↦ (f x - f y) ^ 2) = fun y ↦ (f x ^ 2 - 2 * f x * f y) + f y ^ 2 := by
        ext y; ring
      rw [h_exp, intervalIntegral.integral_add (intervalIntegrable_const.sub
        (hi_f.const_mul (2 * f x))) hi_f2]
      rw [intervalIntegral.integral_sub intervalIntegrable_const
        (hi_f.const_mul (2 * f x)), intervalIntegral.integral_const, smul_eq_mul,
        intervalIntegral.integral_const_mul]
    rw [h_fub]
    exact ((continuousOn_const.mul (hcont.pow 2)).sub
      ((continuousOn_const.mul hcont).mul continuousOn_const)).add continuousOn_const
  have h_outer :
      ∫ x in a..b, ∫ y in a..b, (f x - f y) ^ 2 ≤
        ∫ x in a..b, ∫ y in a..b, L ^ 2 * (x - y) ^ 2 :=
    intervalIntegral.integral_mono_on hab.le (h_cont_outer.intervalIntegrable_of_Icc hab.le)
      (by
        simp_rw [intervalIntegral.integral_const_mul]
        exact Continuous.intervalIntegrable (by fun_prop) a b)
      h_mono_in
  have h_rhs :
      ∫ x in a..b, ∫ y in a..b, L ^ 2 * (x - y) ^ 2 = L ^ 2 * ((b - a) ^ 4 / 6) := by
    simp_rw [intervalIntegral.integral_const_mul]
    rw [intervalIntegral_sq_sub_eq]
  calc (2 * (b - a))⁻¹ * ∫ x in a..b, ∫ y in a..b, (f x - f y) ^ 2
      ≤ (2 * (b - a))⁻¹ * (L ^ 2 * ((b - a) ^ 4 / 6)) := by
        gcongr
        exact h_outer.trans_eq h_rhs
    _ = L ^ 2 * (b - a) ^ 3 / 12 := by
        field_simp [hh.ne']
        ring

/-- **Histogram Integrated Squared Bias Bound under Binwise Lipschitz Smoothness**
(Wasserman, Theorem 20.4):
If `ν` has density `f` and on each bin `j : Fin m`, `f` is `L j`-Lipschitz on
`[(j/m), (j+1)/m]`, then
`∫ t in [0, 1], (histMeanDensity ν m t - f t)^2 ≤ (h^2 / 12) * ∑ j, (L j)^2 * h`. -/
theorem histogram_bias_sq_bound_of_lipschitz {ν : Measure ℝ} {f : ℝ → ℝ} {m : ℕ}
    (hm : 0 < m) (hf : TauCeti.HasDensity ν volume f) (L : Fin m → ℝ) (hL : ∀ j, 0 ≤ L j)
    (hLip : ∀ j : Fin m,
      ∀ x ∈ Set.Icc ((j.val : ℝ) * binWidth m) (((j.val + 1 : ℕ) : ℝ) * binWidth m),
      ∀ y ∈ Set.Icc ((j.val : ℝ) * binWidth m) (((j.val + 1 : ℕ) : ℝ) * binWidth m),
        |f x - f y| ≤ L j * |x - y|) :
    ∫ t in Set.Icc (0 : ℝ) 1, (histMeanDensity ν m t - f t) ^ 2 ≤
      (binWidth m ^ 2 / 12) * ∑ j : Fin m, L j ^ 2 * binWidth m := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hh_pos : 0 < binWidth m := inv_pos.mpr hm_pos
  have hbin_int (j : Fin m) :
      IntegrableOn (fun t ↦ (histMeanDensity ν m t - f t) ^ 2) (histBin m j) volume := by
    set ha : ℝ := (j.val : ℝ) * binWidth m
    set hb : ℝ := ((j.val + 1 : ℕ) : ℝ) * binWidth m
    have hcont : ContinuousOn f (Set.Icc ha hb) := by
      rw [Metric.continuousOn_iff]
      intro x hx ε hε
      refine ⟨ε / (L j + 1), div_pos hε (by linarith [hL j]), fun y hy hxy ↦ ?_⟩
      rw [Real.dist_eq] at hxy ⊢
      calc |f y - f x| ≤ L j * |y - x| := hLip j y hy x hx
        _ ≤ L j * (ε / (L j + 1)) := mul_le_mul_of_nonneg_left hxy.le (hL j)
        _ < (L j + 1) * (ε / (L j + 1)) :=
            mul_lt_mul_of_pos_right (by linarith [hL j]) (div_pos hε (by linarith [hL j]))
        _ = ε := mul_div_cancel₀ ε (by linarith [hL j])
    have hsub :
        Set.EqOn (fun t ↦ (histMeanDensity ν m t - f t) ^ 2)
          (fun t ↦ (histBinProb ν m j / binWidth m - f t) ^ 2) (histBin m j) :=
      fun t ht ↦ by dsimp only; rw [histMeanDensity_apply_of_mem ht]
    have hIcc : histBin m j ⊆ Set.Icc ha hb := by
      unfold histBin
      split_ifs with h0
      · simp [ha, hb, h0]
      · exact Set.Ioc_subset_Icc_self
    have h_on_Icc :
        IntegrableOn (fun t ↦ (histBinProb ν m j / binWidth m - f t) ^ 2) (Set.Icc ha hb) :=
      ((continuousOn_const.sub hcont).pow 2).integrableOn_Icc
    exact (h_on_Icc.mono_set hIcc).congr_fun (fun t ht ↦ (hsub ht).symm)
      (measurableSet_histBin m j)
  have hdisj : Set.Pairwise (↑(Finset.univ : Finset (Fin m)) : Set (Fin m))
      (fun j k ↦ Disjoint (histBin m j) (histBin m k)) :=
    fun j _ k _ hjk ↦ pairwise_disjoint_histBin m hjk
  have hunion :
      (⋃ j ∈ (Finset.univ : Finset (Fin m)), histBin m j) = Set.Icc (0 : ℝ) 1 := by
    simpa only [Finset.mem_univ, Set.iUnion_true] using iUnion_histBin_eq_Icc hm
  rw [← hunion, integral_biUnion_finset Finset.univ (fun j _ ↦ measurableSet_histBin m j)
    hdisj (fun j _ ↦ hbin_int j)]
  have hterm (j : Fin m) :
      ∫ t in histBin m j, (histMeanDensity ν m t - f t) ^ 2 ≤ L j ^ 2 * binWidth m ^ 3 / 12 := by
    let a : ℝ := (j.val : ℝ) * binWidth m
    let b : ℝ := ((j.val + 1 : ℕ) : ℝ) * binWidth m
    have hab : a < b := by
      have : (j.val : ℝ) < ((j.val + 1 : ℕ) : ℝ) := by push_cast; linarith
      exact mul_lt_mul_of_pos_right this hh_pos
    have hba : b - a = binWidth m := by
      simp only [a, b]
      push_cast
      ring
    have hprob : histBinProb ν m j = ∫ u in Set.Ioc a b, f u := by
      rw [histBinProb, hf.measureReal_apply (measurableSet_histBin m j).nullMeasurableSet]
      unfold histBin
      split_ifs with h0
      · rw [MeasureTheory.setIntegral_congr_set Ioc_ae_eq_Icc.symm]
        simp [a, b, h0]
      · rfl
    have hset :
        ∫ t in histBin m j, (histMeanDensity ν m t - f t) ^ 2 =
          ∫ t in Set.Ioc a b, ((b - a)⁻¹ * (∫ u in Set.Ioc a b, f u) - f t) ^ 2 := by
      have hcongr :
          ∫ t in histBin m j, (histMeanDensity ν m t - f t) ^ 2 =
            ∫ t in histBin m j, ((b - a)⁻¹ * (∫ u in Set.Ioc a b, f u) - f t) ^ 2 := by
        refine setIntegral_congr_fun (measurableSet_histBin m j) fun t ht ↦ ?_
        rw [histMeanDensity_apply_of_mem ht, hprob, hba, div_eq_inv_mul]
      rw [hcongr]
      unfold histBin
      split_ifs with h0
      · rw [MeasureTheory.setIntegral_congr_set Ioc_ae_eq_Icc.symm]
        simp [a, b, h0]
      · rfl
    rw [hset]
    simpa [hba] using integral_sq_sub_mean_le_of_lipschitz hab (hL j) (hLip j)
  calc ∑ j : Fin m, ∫ t in histBin m j, (histMeanDensity ν m t - f t) ^ 2
      ≤ ∑ j : Fin m, L j ^ 2 * binWidth m ^ 3 / 12 := Finset.sum_le_sum fun j _ ↦ hterm j
    _ = (binWidth m ^ 2 / 12) * ∑ j : Fin m, L j ^ 2 * binWidth m := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring

/-- **Asymptotic Histogram MISE Function** (Wasserman, Theorem 20.4):
`MISE_asymp(h) = h^2 R(f') / 12 + (n h)⁻¹`. -/
noncomputable def asympHistMISE (R_fp : ℝ) (n : ℕ) (h : ℝ) : ℝ :=
  h ^ 2 * R_fp / 12 + ((n : ℝ) * h)⁻¹

/-- **Optimal Histogram Bin Width** (Wasserman, Theorem 20.4):
`h_* = (6 / (n R(f')))^(1/3)`. -/
noncomputable def histOptimalBinWidth (R_fp : ℝ) (n : ℕ) : ℝ :=
  (6 / ((n : ℝ) * R_fp)) ^ ((1 : ℝ) / 3)

/-- **Optimal Binwidth and `O(n^(-2/3))` Rate for Histogram MISE** (Wasserman, Theorem 20.4):
For `0 < n` and `0 < R_fp`, `h_* = (6 / (n R_fp))^(1/3)` is positive, uniquely minimizes
`h ↦ h^2 R_fp / 12 + (n h)⁻¹` over all `h > 0`, and achieves the exact `O(n^(-2/3))` rate
`MISE_asymp(h_*) = (R_fp / 4) * (6 / R_fp)^(2/3) * n^(-2/3)`. -/
theorem histogram_mise_optimal_binwidth {R_fp : ℝ} {n : ℕ} (hn : 0 < n) (hR : 0 < R_fp) :
    0 < histOptimalBinWidth R_fp n ∧
      (∀ h : ℝ, 0 < h →
        asympHistMISE R_fp n (histOptimalBinWidth R_fp n) ≤ asympHistMISE R_fp n h ∧
        (asympHistMISE R_fp n h = asympHistMISE R_fp n (histOptimalBinWidth R_fp n) ↔
          h = histOptimalBinWidth R_fp n)) ∧
      asympHistMISE R_fp n (histOptimalBinWidth R_fp n) =
        ((R_fp / 4) * (6 / R_fp) ^ ((2 : ℝ) / 3)) * (n : ℝ) ^ (-(2 : ℝ) / 3) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set hs := histOptimalBinWidth R_fp n
  have hs_pos : 0 < hs := Real.rpow_pos_of_pos (div_pos (by norm_num) (mul_pos hn_pos hR)) _
  have hs_cubed : hs ^ 3 = 6 / ((n : ℝ) * R_fp) := by
    have hnn : (0 : ℝ) ≤ 6 / ((n : ℝ) * R_fp) := by positivity
    calc hs ^ 3 = ((6 / ((n : ℝ) * R_fp)) ^ ((1 : ℝ) / 3)) ^ (3 : ℝ) := by
          norm_cast
      _ = (6 / ((n : ℝ) * R_fp)) ^ (((1 : ℝ) / 3) * 3) := (Real.rpow_mul hnn _ _).symm
      _ = 6 / ((n : ℝ) * R_fp) := by norm_num
  have hinv_n : (n : ℝ)⁻¹ = (R_fp / 6) * hs ^ 3 := by
    rw [hs_cubed]
    field_simp [hn_pos.ne', hR.ne']
  have h_diff (h : ℝ) (hh : 0 < h) :
      asympHistMISE R_fp n h - asympHistMISE R_fp n hs =
        (R_fp / 12) * (h - hs) ^ 2 * (h + 2 * hs) / h := by
    unfold asympHistMISE
    simp_rw [mul_inv, hinv_n]
    field_simp [hh.ne', hs_pos.ne']
    ring
  refine ⟨hs_pos, fun h hh ↦ ⟨?_, ?_⟩, ?_⟩
  · have hpos : 0 ≤ (R_fp / 12) * (h - hs) ^ 2 * (h + 2 * hs) / h := by positivity
    linarith [h_diff h hh]
  · constructor
    · intro heq
      have h0 : (R_fp / 12) * (h - hs) ^ 2 * (h + 2 * hs) / h = 0 := by
        linarith [h_diff h hh]
      rw [div_eq_zero_iff] at h0
      rcases h0 with hmul | hzero
      · rcases mul_eq_zero.mp hmul with h1 | h2
        · rcases mul_eq_zero.mp h1 with hR0 | hsq
          · linarith
          · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
        · linarith
      · linarith
    · rintro rfl
      rfl
  · have hval : asympHistMISE R_fp n hs = (R_fp / 4) * hs ^ 2 := by
      unfold asympHistMISE
      rw [mul_inv, hinv_n]
      field_simp [hs_pos.ne']
      ring
    have hs_sq : hs ^ 2 = (6 / R_fp) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ (-(2 : ℝ) / 3) := by
      have h1 : 6 / ((n : ℝ) * R_fp) = (6 / R_fp) * (n : ℝ)⁻¹ := by ring
      have h_pow : hs ^ 2 = (6 / ((n : ℝ) * R_fp)) ^ ((2 : ℝ) / 3) := by
        have hnn : (0 : ℝ) ≤ 6 / ((n : ℝ) * R_fp) := by positivity
        calc hs ^ 2 = ((6 / ((n : ℝ) * R_fp)) ^ ((1 : ℝ) / 3)) ^ (2 : ℝ) := by
              norm_cast
          _ = (6 / ((n : ℝ) * R_fp)) ^ (((1 : ℝ) / 3) * 2) := (Real.rpow_mul hnn _ _).symm
          _ = (6 / ((n : ℝ) * R_fp)) ^ ((2 : ℝ) / 3) := by norm_num
      rw [h_pow, h1, Real.mul_rpow (by positivity) (by positivity)]
      congr 1
      rw [← Real.rpow_neg_one, ← Real.rpow_mul hn_pos.le]
      norm_num
    rw [hval, hs_sq]
    ring

/-- **Asymptotic Histogram Integrated Squared Bias under `C^{1,1}` Smoothness**
(Wasserman, Theorem 20.4):
If `ν` has density `f` whose derivative `f'` is continuous with `|f' x| ≤ B` and `M`-Lipschitz
on `[0, 1]`, then on bin width `h = 1 / m`, the integrated squared bias equals
`(h^2 / 12) ∫_[0, 1] (f')^2` up to an explicit `O(h^3)` error term:
`|∫ t in [0, 1], (histMeanDensity ν m t - f t)^2 - (h^2 / 12) * ∫ t in [0, 1], f' t ^ 2| ≤
  (7 * B * M / 12) * h^3 + (M^2 / 4) * h^4`. -/
theorem histogram_asymp_bias_of_lipschitz_deriv {ν : Measure ℝ} {f f' : ℝ → ℝ} {m : ℕ}
    (hm : 0 < m) (hf : TauCeti.HasDensity ν volume f) (hf' : ∀ x, HasDerivAt f (f' x) x)
    (hcont' : Continuous f') {B M : ℝ}
    (hB : ∀ x ∈ Set.Icc (0 : ℝ) 1, |f' x| ≤ B)
    (hM : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, |f' x - f' y| ≤ M * |x - y|) :
    |(∫ t in Set.Icc (0 : ℝ) 1, (histMeanDensity ν m t - f t) ^ 2) -
        (binWidth m ^ 2 / 12) * (∫ t in Set.Icc (0 : ℝ) 1, f' t ^ 2)| ≤
      (7 * B * M / 12) * binWidth m ^ 3 + (M ^ 2 / 4) * binWidth m ^ 4 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hh_pos : 0 < binWidth m := inv_pos.mpr hm_pos
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0 ⟨le_rfl, zero_le_one⟩)
  have hM0 : 0 ≤ M := by
    have h := hM 0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩
    have h01 : |(0 : ℝ) - 1| = 1 := by norm_num
    rw [h01, mul_one] at h
    exact le_trans (abs_nonneg _) h
  have hf_cont : Continuous f :=
    continuous_iff_continuousAt.mpr fun x ↦ (hf' x).continuousAt
  have hdisj : Set.Pairwise (↑(Finset.univ : Finset (Fin m)) : Set (Fin m))
      (fun j k ↦ Disjoint (histBin m j) (histBin m k)) :=
    fun j _ k _ hjk ↦ pairwise_disjoint_histBin m hjk
  have hunion : (⋃ j ∈ (Finset.univ : Finset (Fin m)), histBin m j) = Set.Icc (0 : ℝ) 1 := by
    simpa only [Finset.mem_univ, Set.iUnion_true] using iUnion_histBin_eq_Icc hm
  have hbin_int1 (j : Fin m) :
      IntegrableOn (fun t ↦ (histMeanDensity ν m t - f t) ^ 2) (histBin m j) volume := by
    have hsub :
        Set.EqOn (fun t ↦ (histMeanDensity ν m t - f t) ^ 2)
          (fun t ↦ (histBinProb ν m j / binWidth m - f t) ^ 2) (histBin m j) :=
      fun t ht ↦ by dsimp only; rw [histMeanDensity_apply_of_mem ht]
    have hIcc : IntegrableOn (fun t ↦ (histBinProb ν m j / binWidth m - f t) ^ 2)
        (Set.Icc (0 : ℝ) 1) :=
      (((continuous_const.sub hf_cont).pow 2).continuousOn).integrableOn_Icc
    exact (hIcc.mono_set (histBin_subset_Icc hm j)).congr_fun
      (fun t ht ↦ (hsub ht).symm) (measurableSet_histBin m j)
  have hbin_int2 (j : Fin m) : IntegrableOn (fun t ↦ f' t ^ 2) (histBin m j) volume :=
    ((hcont'.pow 2).continuousOn.integrableOn_Icc).mono_set (histBin_subset_Icc hm j)
  rw [← hunion,
    integral_biUnion_finset Finset.univ (fun j _ ↦ measurableSet_histBin m j)
      hdisj (fun j _ ↦ hbin_int1 j),
    integral_biUnion_finset Finset.univ (fun j _ ↦ measurableSet_histBin m j)
      hdisj (fun j _ ↦ hbin_int2 j),
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hbin_err (j : Fin m) :
      |(∫ t in histBin m j, (histMeanDensity ν m t - f t) ^ 2) -
          (binWidth m ^ 2 / 12) * (∫ t in histBin m j, f' t ^ 2)| ≤
        (7 * B * M / 12) * binWidth m ^ 4 + (M ^ 2 / 4) * binWidth m ^ 5 := by
    set h : ℝ := binWidth m
    set a : ℝ := (j.val : ℝ) * h
    set b : ℝ := ((j.val + 1 : ℕ) : ℝ) * h
    set c : ℝ := (a + b) / 2
    have hba : b - a = h := by simp only [a, b]; push_cast; ring
    have hab : a < b := by linarith
    have ha0 : 0 ≤ a := mul_nonneg (Nat.cast_nonneg _) hh_pos.le
    have hb1 : b ≤ 1 := by
      have hj1 : ((j.val + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast j.isLt
      calc b = ((j.val + 1 : ℕ) : ℝ) * (m : ℝ)⁻¹ := rfl
        _ ≤ (m : ℝ) * (m : ℝ)⁻¹ := mul_le_mul_of_nonneg_right hj1 (inv_nonneg.mpr hm_pos.le)
        _ = 1 := mul_inv_cancel₀ hm_pos.ne'
    have hIcc_sub : Set.Icc a b ⊆ Set.Icc (0 : ℝ) 1 :=
      fun x hx ↦ ⟨ha0.trans hx.1, hx.2.trans hb1⟩
    have hc_def : c = (a + b) / 2 := rfl
    have hc_mem : c ∈ Set.Icc a b := ⟨by linarith [hc_def], by linarith [hc_def]⟩
    have hc_sub (x : ℝ) (hx : x ∈ Set.Icc a b) : |x - c| ≤ h / 2 := by
      rw [abs_le]
      constructor <;> linarith [hx.1, hx.2, hc_def, hba]
    have h_taylor (x : ℝ) (hx : x ∈ Set.Icc a b) :
        |f x - f c - (x - c) * f' c| ≤ M * h ^ 2 / 4 := by
      have hftc : f x - f c = ∫ s in c..x, f' s :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hf' s)
          (hcont'.intervalIntegrable c x)).symm
      have hlin : (x - c) * f' c = ∫ _s in c..x, f' c := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
      have hdiff_eq : f x - f c - (x - c) * f' c = ∫ s in c..x, (f' s - f' c) := by
        rw [hftc, hlin, intervalIntegral.integral_sub (hcont'.intervalIntegrable c x)
          intervalIntegrable_const]
      rw [hdiff_eq]
      have hnorm : ‖∫ s in c..x, (f' s - f' c)‖ ≤ (M * (h / 2)) * |x - c| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
        have hs_mem : s ∈ Set.Icc a b :=
          (Set.uIcc_subset_Icc hc_mem hx) (Set.uIoc_subset_uIcc hs)
        rw [Real.norm_eq_abs]
        calc |f' s - f' c| ≤ M * |s - c| := hM s (hIcc_sub hs_mem) c (hIcc_sub hc_mem)
          _ ≤ M * (h / 2) := mul_le_mul_of_nonneg_left (hc_sub s hs_mem) hM0
      rw [Real.norm_eq_abs] at hnorm
      calc |∫ s in c..x, (f' s - f' c)| ≤ (M * (h / 2)) * |x - c| := hnorm
        _ ≤ (M * (h / 2)) * (h / 2) :=
            mul_le_mul_of_nonneg_left (hc_sub x hx) (mul_nonneg hM0 (by positivity))
        _ = M * h ^ 2 / 4 := by ring
    set f_bar : ℝ := histBinProb ν m j / h
    have hfbar_eq : f_bar = h⁻¹ * ∫ x in a..b, f x := by
      have hprob : histBinProb ν m j = ∫ u in Set.Ioc a b, f u := by
        rw [histBinProb, hf.measureReal_apply (measurableSet_histBin m j).nullMeasurableSet]
        unfold histBin
        split_ifs with h0
        · rw [MeasureTheory.setIntegral_congr_set Ioc_ae_eq_Icc.symm]
          simp [a, b, h, h0]
        · rfl
      rw [show f_bar = histBinProb ν m j / h from rfl, hprob, div_eq_inv_mul,
        ← intervalIntegral.integral_of_le hab.le]
    have hmean_lin : ∫ x in a..b, (f c + (x - c) * f' c) = h * f c := by
      have hx_int : IntervalIntegrable (fun x ↦ x - c) volume a b :=
        (continuous_id.sub continuous_const).intervalIntegrable a b
      have h_xc_zero : ∫ x in a..b, (x - c) = 0 := by
        rw [intervalIntegral.integral_comp_sub_right (fun u ↦ u) c, integral_id]
        simp only [hc_def]
        linarith
      rw [intervalIntegral.integral_add intervalIntegrable_const (hx_int.mul_const _),
        intervalIntegral.integral_mul_const, h_xc_zero, zero_mul, add_zero,
        intervalIntegral.integral_const, smul_eq_mul, hba]
    have hfbar_diff : f_bar - f c = h⁻¹ * ∫ x in a..b, (f x - f c - (x - c) * f' c) := by
      have h1 : f_bar - f c = h⁻¹ * ((∫ x in a..b, f x) - h * f c) := by
        rw [hfbar_eq]
        field_simp [hh_pos.ne']
      have h2 :
          (∫ x in a..b, f x) - ∫ x in a..b, (f c + (x - c) * f' c) =
            ∫ x in a..b, (f x - (f c + (x - c) * f' c)) :=
        (intervalIntegral.integral_sub (hf_cont.intervalIntegrable a b)
          (Continuous.intervalIntegrable (by fun_prop) a b)).symm
      have h3 :
          ∫ x in a..b, (f x - (f c + (x - c) * f' c)) =
            ∫ x in a..b, (f x - f c - (x - c) * f' c) := by
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        ring
      rw [h1, ← hmean_lin, h2, h3]
    have hfbar_err : |f_bar - f c| ≤ M * h ^ 2 / 4 := by
      rw [hfbar_diff, abs_mul, abs_of_pos (inv_pos.mpr hh_pos)]
      have hnorm : ‖∫ x in a..b, (f x - f c - (x - c) * f' c)‖ ≤ (M * h ^ 2 / 4) * |b - a| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ by
          rw [Real.norm_eq_abs]
          exact h_taylor x (Set.uIoc_subset_uIcc.trans (Set.uIcc_of_le hab.le).subset hx)
      rw [Real.norm_eq_abs, hba, abs_of_pos hh_pos] at hnorm
      calc h⁻¹ * |∫ x in a..b, (f x - f c - (x - c) * f' c)|
          ≤ h⁻¹ * ((M * h ^ 2 / 4) * h) :=
            mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hh_pos.le)
        _ = M * h ^ 2 / 4 := by field_simp [hh_pos.ne']
    let r : ℝ → ℝ := fun t ↦ (f_bar - f t) - (c - t) * f' c
    have hr_bound (t : ℝ) (ht : t ∈ Set.Icc a b) : |r t| ≤ M * h ^ 2 / 2 := by
      have hr_eq : r t = (f_bar - f c) - (f t - f c - (t - c) * f' c) := by
        dsimp only [r]; ring
      rw [hr_eq]
      calc |(f_bar - f c) - (f t - f c - (t - c) * f' c)|
          ≤ |f_bar - f c| + |f t - f c - (t - c) * f' c| := abs_sub _ _
        _ ≤ M * h ^ 2 / 4 + M * h ^ 2 / 4 := add_le_add hfbar_err (h_taylor t ht)
        _ = M * h ^ 2 / 2 := by ring
    have hr_cont : Continuous r :=
      (continuous_const.sub hf_cont).sub ((continuous_const.sub continuous_id).mul continuous_const)
    have h_quad_int : ∫ t in a..b, ((c - t) * f' c) ^ 2 = f' c ^ 2 * (h ^ 3 / 12) := by
      have h_lin :
          ∫ t in a..b, ((c - t) * f' c) ^ 2 = f' c ^ 2 * ∫ t in a..b, (t - c) ^ 2 := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        ring
      rw [h_lin, intervalIntegral.integral_comp_sub_right (fun u ↦ u ^ 2) c, integral_pow]
      have ha_eq : a - c = -(h / 2) := by simp only [c]; linarith [hba]
      have hb_eq : b - c = h / 2 := by simp only [c]; linarith [hba]
      rw [ha_eq, hb_eq]
      ring
    have h_bias_set :
        ∫ t in histBin m j, (histMeanDensity ν m t - f t) ^ 2 = ∫ t in a..b, (f_bar - f t) ^ 2 := by
      have h1 : ∫ t in histBin m j, (histMeanDensity ν m t - f t) ^ 2 =
          ∫ t in histBin m j, (f_bar - f t) ^ 2 :=
        setIntegral_congr_fun (measurableSet_histBin m j) fun t ht ↦ by
          rw [histMeanDensity_apply_of_mem ht]
      rw [h1]
      unfold histBin
      split_ifs with h0
      · rw [MeasureTheory.setIntegral_congr_set Ioc_ae_eq_Icc.symm,
          intervalIntegral.integral_of_le hab.le]
        simp [a, b, h, h0]
      · exact (intervalIntegral.integral_of_le hab.le).symm
    have h_bias_diff :
        |(∫ t in histBin m j, (histMeanDensity ν m t - f t) ^ 2) - f' c ^ 2 * (h ^ 3 / 12)| ≤
          (B * M / 2) * h ^ 4 + (M ^ 2 / 4) * h ^ 5 := by
      have h_sub_ii :
          (∫ t in a..b, (f_bar - f t) ^ 2) - ∫ t in a..b, ((c - t) * f' c) ^ 2 =
            ∫ t in a..b, ((f_bar - f t) ^ 2 - ((c - t) * f' c) ^ 2) :=
        (intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) a b)
          (Continuous.intervalIntegrable (by fun_prop) a b)).symm
      rw [h_bias_set, ← h_quad_int, h_sub_ii]
      have hnorm :
          ‖∫ t in a..b, ((f_bar - f t) ^ 2 - ((c - t) * f' c) ^ 2)‖ ≤
            ((B * M / 2) * h ^ 3 + (M ^ 2 / 4) * h ^ 4) * |b - a| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
        have ht_mem : t ∈ Set.Icc a b :=
          (Set.uIoc_subset_uIcc.trans (Set.uIcc_of_le hab.le).subset) ht
        have hexp : (f_bar - f t) ^ 2 - ((c - t) * f' c) ^ 2 =
            2 * ((c - t) * f' c) * r t + r t ^ 2 := by
          dsimp only [r]; ring
        rw [Real.norm_eq_abs, hexp]
        have htc : |c - t| ≤ h / 2 := by rw [abs_sub_comm]; exact hc_sub t ht_mem
        have hfcB : |f' c| ≤ B := hB c (hIcc_sub hc_mem)
        calc |2 * ((c - t) * f' c) * r t + r t ^ 2|
            ≤ |2 * ((c - t) * f' c) * r t| + |r t ^ 2| := abs_add_le _ _
          _ = 2 * |c - t| * |f' c| * |r t| + |r t| ^ 2 := by
              simp only [abs_mul, abs_pow, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]; ring
          _ ≤ 2 * (h / 2) * B * (M * h ^ 2 / 2) + (M * h ^ 2 / 2) ^ 2 :=
              add_le_add
                (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left htc two_pos.le)
                  hfcB (abs_nonneg _) (by positivity))
                  (hr_bound t ht_mem) (abs_nonneg _) (by positivity))
                (pow_le_pow_left₀ (abs_nonneg _) (hr_bound t ht_mem) 2)
          _ = (B * M / 2) * h ^ 3 + (M ^ 2 / 4) * h ^ 4 := by ring
      rw [Real.norm_eq_abs, hba, abs_of_pos hh_pos] at hnorm
      calc |∫ t in a..b, ((f_bar - f t) ^ 2 - ((c - t) * f' c) ^ 2)|
          ≤ ((B * M / 2) * h ^ 3 + (M ^ 2 / 4) * h ^ 4) * h := hnorm
        _ = (B * M / 2) * h ^ 4 + (M ^ 2 / 4) * h ^ 5 := by ring
    have h_fp_set : ∫ t in histBin m j, f' t ^ 2 = ∫ t in a..b, f' t ^ 2 := by
      unfold histBin
      split_ifs with h0
      · rw [MeasureTheory.setIntegral_congr_set Ioc_ae_eq_Icc.symm,
          intervalIntegral.integral_of_le hab.le]
        simp [a, b, h, h0]
      · exact (intervalIntegral.integral_of_le hab.le).symm
    have h_fp_diff :
        |(h ^ 2 / 12) * (∫ t in histBin m j, f' t ^ 2) - f' c ^ 2 * (h ^ 3 / 12)| ≤
          (B * M / 12) * h ^ 4 := by
      have h_eq :
          (h ^ 2 / 12) * (∫ t in histBin m j, f' t ^ 2) - f' c ^ 2 * (h ^ 3 / 12) =
            (h ^ 2 / 12) * ∫ t in a..b, (f' t ^ 2 - f' c ^ 2) := by
        have h_sub_ii :
            (∫ t in a..b, f' t ^ 2) - ∫ _t in a..b, f' c ^ 2 =
              ∫ t in a..b, (f' t ^ 2 - f' c ^ 2) :=
          (intervalIntegral.integral_sub ((hcont'.pow 2).intervalIntegrable a b)
            intervalIntegrable_const).symm
        calc (h ^ 2 / 12) * (∫ t in histBin m j, f' t ^ 2) - f' c ^ 2 * (h ^ 3 / 12)
            = (h ^ 2 / 12) * ((∫ t in a..b, f' t ^ 2) - ∫ _t in a..b, f' c ^ 2) := by
              rw [h_fp_set, intervalIntegral.integral_const, smul_eq_mul, hba]
              ring
          _ = (h ^ 2 / 12) * ∫ t in a..b, (f' t ^ 2 - f' c ^ 2) := by rw [h_sub_ii]
      have hnorm : ‖∫ t in a..b, (f' t ^ 2 - f' c ^ 2)‖ ≤ (B * M * h) * |b - a| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
        have ht_mem : t ∈ Set.Icc a b :=
          (Set.uIoc_subset_uIcc.trans (Set.uIcc_of_le hab.le).subset) ht
        rw [Real.norm_eq_abs, show f' t ^ 2 - f' c ^ 2 = (f' t - f' c) * (f' t + f' c) by ring,
          abs_mul]
        have h1 : |f' t - f' c| ≤ M * (h / 2) :=
          (hM t (hIcc_sub ht_mem) c (hIcc_sub hc_mem)).trans
            (mul_le_mul_of_nonneg_left (hc_sub t ht_mem) hM0)
        have h2 : |f' t + f' c| ≤ 2 * B :=
          (abs_add_le _ _).trans (by linarith [hB t (hIcc_sub ht_mem), hB c (hIcc_sub hc_mem)])
        calc |f' t - f' c| * |f' t + f' c| ≤ (M * (h / 2)) * (2 * B) :=
              mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg hM0 (by positivity))
          _ = B * M * h := by ring
      rw [Real.norm_eq_abs, hba, abs_of_pos hh_pos] at hnorm
      rw [h_eq, abs_mul, abs_of_nonneg (by positivity)]
      calc (h ^ 2 / 12) * |∫ t in a..b, (f' t ^ 2 - f' c ^ 2)|
          ≤ (h ^ 2 / 12) * ((B * M * h) * h) :=
            mul_le_mul_of_nonneg_left hnorm (by positivity)
        _ = (B * M / 12) * h ^ 4 := by ring
    calc |(∫ t in histBin m j, (histMeanDensity ν m t - f t) ^ 2) -
            (h ^ 2 / 12) * (∫ t in histBin m j, f' t ^ 2)|
        ≤ |(∫ t in histBin m j, (histMeanDensity ν m t - f t) ^ 2) - f' c ^ 2 * (h ^ 3 / 12)| +
            |(h ^ 2 / 12) * (∫ t in histBin m j, f' t ^ 2) - f' c ^ 2 * (h ^ 3 / 12)| := by
          have := abs_sub ((∫ t in histBin m j, (histMeanDensity ν m t - f t) ^ 2) -
              f' c ^ 2 * (h ^ 3 / 12))
            ((h ^ 2 / 12) * (∫ t in histBin m j, f' t ^ 2) - f' c ^ 2 * (h ^ 3 / 12))
          simpa only [sub_sub_sub_cancel_right] using this
      _ ≤ ((B * M / 2) * h ^ 4 + (M ^ 2 / 4) * h ^ 5) + (B * M / 12) * h ^ 4 :=
          add_le_add h_bias_diff h_fp_diff
      _ = (7 * B * M / 12) * h ^ 4 + (M ^ 2 / 4) * h ^ 5 := by ring
  calc |∑ j : Fin m, ((∫ t in histBin m j, (histMeanDensity ν m t - f t) ^ 2) -
          (binWidth m ^ 2 / 12) * (∫ t in histBin m j, f' t ^ 2))|
      ≤ ∑ j : Fin m, |(∫ t in histBin m j, (histMeanDensity ν m t - f t) ^ 2) -
          (binWidth m ^ 2 / 12) * (∫ t in histBin m j, f' t ^ 2)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin m, ((7 * B * M / 12) * binWidth m ^ 4 + (M ^ 2 / 4) * binWidth m ^ 5) :=
        Finset.sum_le_sum fun j _ ↦ hbin_err j
    _ = (7 * B * M / 12) * binWidth m ^ 3 + (M ^ 2 / 4) * binWidth m ^ 4 := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        unfold binWidth
        field_simp [hm_pos.ne']

end HistogramEstimator

section HistogramCV

/-- Leave-one-out histogram density estimator `f̂_n^{(-i)}(t)` omitting observation `i`
(Wasserman, Definition 20.5). -/
noncomputable def histogramLOO {n : ℕ} (m : ℕ) (x : Fin n → ℝ) (i : Fin n) (t : ℝ) : ℝ :=
  ∑ j : Fin m, (histBin m j).indicator
    (fun _ ↦ (((n : ℝ) - 1) * binWidth m)⁻¹ *
      ∑ k ∈ Finset.univ.erase i, (histBin m j).indicator (1 : ℝ → ℝ) (x k)) t

/-- Histogram leave-one-out cross-validation score `Ĵ(h)` (Wasserman, Definition 20.5):
`Ĵ(h) = ∫ f̂_n(t)^2 dt - (2 / n) ∑_i f̂_n^{(-i)}(X_i)`. -/
noncomputable def histogramCV {n : ℕ} (m : ℕ) (x : Fin n → ℝ) : ℝ :=
  (∫ t, (histogramEstimator m x t) ^ 2) -
    2 * (n : ℝ)⁻¹ * ∑ i : Fin n, histogramLOO m x i (x i)

theorem histogramLOO_apply_of_mem {n : ℕ} (m : ℕ) (x : Fin n → ℝ) (i : Fin n) {j : Fin m}
    {t : ℝ} (ht : t ∈ histBin m j) :
    histogramLOO m x i t =
      (((n : ℝ) - 1) * binWidth m)⁻¹ *
        ∑ k ∈ Finset.univ.erase i, (histBin m j).indicator (1 : ℝ → ℝ) (x k) := by
  unfold histogramLOO
  rw [Finset.sum_eq_single j]
  · simp [ht]
  · intro k _ hkj
    have hnot : t ∉ histBin m k := Set.disjoint_left.mp (pairwise_disjoint_histBin m hkj.symm) ht
    simp [hnot]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

theorem histogramLOO_apply_of_notMem {n m : ℕ} (hm : 0 < m) (x : Fin n → ℝ) (i : Fin n)
    {t : ℝ} (ht : t ∉ Set.Icc (0 : ℝ) 1) : histogramLOO m x i t = 0 := by
  unfold histogramLOO
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hnot : t ∉ histBin m j := fun h ↦ ht (histBin_subset_Icc hm j h)
  simp [hnot]

/-- **Unbiasedness of Histogram Cross-Validation** (Wasserman, Theorem 20.6):
For `2 ≤ n`, `0 < m`, and i.i.d. observations `X : Fin n → Ω → ℝ` from a density `f ∈ L²(volume)`,
`𝔼[Ĵ(h)] = MISE(f̂_n, f) - ∫ f^2`. -/
theorem histogram_cv_unbiased {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ν : Measure ℝ} {f : ℝ → ℝ} {n m : ℕ} (hn : 2 ≤ n) (hm : 0 < m)
    {X : Fin n → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i))
    (hX_law : ∀ i, P.map (X i) = ν) (hX_indep : iIndepFun X P)
    (hf : TauCeti.HasDensity ν volume f) (hf_L2 : MemLp f 2 volume) :
    P[fun ω ↦ histogramCV m (fun i ↦ X i ω)] =
      mise P f (fun ω ↦ histogramEstimator m (fun i ↦ X i ω)) - ∫ t, f t ^ 2 := by
  have hn_pos : 0 < n := by omega
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hm_ne : binWidth m ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hm.ne')
  have hprob_nu : IsProbabilityMeasure ν := by
    have hmap : IsProbabilityMeasure (P.map (X ⟨0, hn_pos⟩)) := inferInstance
    rwa [hX_law ⟨0, hn_pos⟩] at hmap
  have hbin_prob (j : Fin m) : histBinProb ν m j = ∫ t in histBin m j, f t := by
    rw [histBinProb, hf.measureReal_apply (measurableSet_histBin m j).nullMeasurableSet]
  have hind_meas (j : Fin m) : Measurable ((histBin m j).indicator (1 : ℝ → ℝ)) :=
    measurable_one.indicator (measurableSet_histBin m j)
  have hmean_ind (j : Fin m) (i : Fin n) :
      P[fun ω ↦ (histBin m j).indicator (1 : ℝ → ℝ) (X i ω)] = histBinProb ν m j := by
    rw [← integral_map (hX_meas i).aemeasurable (hind_meas j).aestronglyMeasurable, hX_law i,
      integral_indicator_one (measurableSet_histBin m j), histBinProb]
  have hint_ind (j : Fin m) (i : Fin n) :
      Integrable (fun ω ↦ (histBin m j).indicator (1 : ℝ → ℝ) (X i ω)) P := by
    refine Integrable.of_bound ((hind_meas j).comp (hX_meas i)).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ ?_)
    by_cases hxi : X i ω ∈ histBin m j <;> simp [hxi]
  have hmean_hat (j : Fin m) :
      P[fun ω ↦ histBinProbHat m (fun i ↦ X i ω) j] = histBinProb ν m j := by
    unfold histBinProbHat histCount
    rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hint_ind j i]
    simp_rw [hmean_ind, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp [hn_ne]
  have h_cross_exp :
      P[fun ω ↦ ∫ t, histogramEstimator m (fun i ↦ X i ω) t * f t] =
        ∑ j : Fin m, histBinProb ν m j ^ 2 / binWidth m := by
    have h_inner (ω : Ω) :
        ∫ t, histogramEstimator m (fun i ↦ X i ω) t * f t =
          ∑ j : Fin m, histBinProbHat m (fun i ↦ X i ω) j / binWidth m * histBinProb ν m j := by
      have hmul : (fun t ↦ histogramEstimator m (fun i ↦ X i ω) t * f t) =
          fun t ↦ ∑ j : Fin m, (histBin m j).indicator
            (fun t ↦ (histBinProbHat m (fun i ↦ X i ω) j / binWidth m) * f t) t := by
        ext t
        by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
        · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp ((iUnion_histBin_eq_Icc hm).symm ▸ ht)
          rw [histogramEstimator_apply_of_mem m _ hj, Finset.sum_eq_single j]
          · simp [hj]
          · intro k _ hkj
            have hnot : t ∉ histBin m k :=
              Set.disjoint_left.mp (pairwise_disjoint_histBin m hkj.symm) hj
            simp [hnot]
          · intro hj_mem
            exact absurd (Finset.mem_univ j) hj_mem
        · rw [histogramEstimator_apply_of_notMem hm _ ht, zero_mul]
          symm
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have hnot : t ∉ histBin m j := fun h ↦ ht (histBin_subset_Icc hm j h)
          simp [hnot]
      have hint_j (j : Fin m) :
          Integrable ((histBin m j).indicator
            fun t ↦ (histBinProbHat m (fun i ↦ X i ω) j / binWidth m) * f t) volume := by
        rw [integrable_indicator_iff (measurableSet_histBin m j)]
        exact (hf.integrable.integrableOn).const_mul _
      rw [hmul, integral_finsetSum _ fun j _ ↦ hint_j j]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_indicator (measurableSet_histBin m j), integral_const_mul, hbin_prob j]
    simp_rw [h_inner]
    have hint_j (j : Fin m) :
        Integrable (fun ω ↦ histBinProbHat m (fun i ↦ X i ω) j / binWidth m *
          histBinProb ν m j) P := by
      unfold histBinProbHat histCount
      exact (((integrable_finsetSum _ fun i _ ↦ hint_ind j i).const_mul _).div_const _).mul_const _
    rw [integral_finsetSum _ fun j _ ↦ hint_j j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_mul_const, integral_div, hmean_hat j]
    ring
  have h_loo_exp (i : Fin n) :
      P[fun ω ↦ histogramLOO m (fun k ↦ X k ω) i (X i ω)] =
        ∑ j : Fin m, histBinProb ν m j ^ 2 / binWidth m := by
    have h_rew (ω : Ω) :
        histogramLOO m (fun k ↦ X k ω) i (X i ω) =
          ∑ j : Fin m, (((n : ℝ) - 1) * binWidth m)⁻¹ *
            ∑ k ∈ Finset.univ.erase i,
              ((histBin m j).indicator (1 : ℝ → ℝ) (X i ω) *
                (histBin m j).indicator (1 : ℝ → ℝ) (X k ω)) := by
      unfold histogramLOO
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hxi : X i ω ∈ histBin m j
      · simp [hxi]
      · simp [hxi]
    simp_rw [h_rew]
    have hint_jk (j : Fin m) (k : Fin n) :
        Integrable (fun ω ↦ (histBin m j).indicator (1 : ℝ → ℝ) (X i ω) *
          (histBin m j).indicator (1 : ℝ → ℝ) (X k ω)) P := by
      refine Integrable.of_bound
        (((hind_meas j).comp (hX_meas i)).mul ((hind_meas j).comp (hX_meas k))).aestronglyMeasurable
        1 (ae_of_all _ fun ω ↦ ?_)
      by_cases h1 : X i ω ∈ histBin m j <;> by_cases h2 : X k ω ∈ histBin m j <;> simp [h1, h2]
    have h_prod (j : Fin m) {k : Fin n} (hk : k ≠ i) :
        P[fun ω ↦ (histBin m j).indicator (1 : ℝ → ℝ) (X i ω) *
          (histBin m j).indicator (1 : ℝ → ℝ) (X k ω)] = histBinProb ν m j ^ 2 := by
      have hind_ik :
          ((fun ω ↦ (histBin m j).indicator (1 : ℝ → ℝ) (X i ω)) ⟂ᵢ[P]
            fun ω ↦ (histBin m j).indicator (1 : ℝ → ℝ) (X k ω)) :=
        (hX_indep.indepFun hk.symm).comp (hind_meas j) (hind_meas j)
      rw [Ch03.expectation_mul_of_indepFun hind_ik
        ((hind_meas j).comp (hX_meas i)).aestronglyMeasurable
        ((hind_meas j).comp (hX_meas k)).aestronglyMeasurable,
        hmean_ind j i, hmean_ind j k, sq]
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_const_mul, integral_finsetSum _ fun k _ ↦ hint_jk j k]
      have hsum_k :
          ∑ k ∈ Finset.univ.erase i,
            P[fun ω ↦ (histBin m j).indicator (1 : ℝ → ℝ) (X i ω) *
              (histBin m j).indicator (1 : ℝ → ℝ) (X k ω)] =
            ((n : ℝ) - 1) * histBinProb ν m j ^ 2 := by
        rw [Finset.sum_congr rfl fun k hk ↦ h_prod j (Finset.ne_of_mem_erase hk)]
        simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_fin, nsmul_eq_mul]
        have : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          have : 1 ≤ n := by omega
          rw [Nat.cast_sub this, Nat.cast_one]
        rw [this]
      rw [hsum_k]
      field_simp [hn1_ne, hm_ne]
    · intro j _
      exact (integrable_finsetSum _ fun k _ ↦ hint_jk j k).const_mul _
  have hint_sq_est :
      Integrable (fun ω ↦ ∫ t, (histogramEstimator m (fun i ↦ X i ω) t) ^ 2) P := by
    simp_rw [integral_sq_histogramEstimator hm]
    refine integrable_finsetSum _ fun j _ ↦ ?_
    refine Integrable.of_bound ?_ (binWidth m)⁻¹ (ae_of_all _ fun ω ↦ ?_)
    · unfold histBinProbHat histCount
      exact ((((Finset.measurable_sum _ fun i _ ↦
        (hind_meas j).comp (hX_meas i)).const_mul _).pow_const 2).div_const _).aestronglyMeasurable
    · have hnn : 0 ≤ histBinProbHat m (fun i ↦ X i ω) j := by
        unfold histBinProbHat histCount
        exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
          (Finset.sum_nonneg fun i _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
      have hle1 : histBinProbHat m (fun i ↦ X i ω) j ≤ 1 := by
        unfold histBinProbHat histCount
        calc (n : ℝ)⁻¹ * ∑ i : Fin n, (histBin m j).indicator (1 : ℝ → ℝ) (X i ω)
            ≤ (n : ℝ)⁻¹ * n := by
              gcongr
              calc ∑ i : Fin n, (histBin m j).indicator (1 : ℝ → ℝ) (X i ω)
                  ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
                    by_cases hxi : X i ω ∈ histBin m j <;> simp [hxi]
                _ = n := by simp
          _ = 1 := inv_mul_cancel₀ hn_ne
      have hm_nn : 0 ≤ binWidth m := inv_nonneg.mpr (Nat.cast_nonneg m)
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) hm_nn)]
      calc (histBinProbHat m (fun i ↦ X i ω) j) ^ 2 / binWidth m
          ≤ 1 ^ 2 / binWidth m := div_le_div_of_nonneg_right
            (pow_le_pow_left₀ hnn hle1 2) hm_nn
        _ = (binWidth m)⁻¹ := by simp
  have hint_loo (i : Fin n) :
      Integrable (fun ω ↦ histogramLOO m (fun k ↦ X k ω) i (X i ω)) P := by
    have h_rew (ω : Ω) :
        histogramLOO m (fun k ↦ X k ω) i (X i ω) =
          ∑ j : Fin m, (((n : ℝ) - 1) * binWidth m)⁻¹ *
            ∑ k ∈ Finset.univ.erase i,
              ((histBin m j).indicator (1 : ℝ → ℝ) (X i ω) *
                (histBin m j).indicator (1 : ℝ → ℝ) (X k ω)) := by
      unfold histogramLOO
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hxi : X i ω ∈ histBin m j <;> simp [hxi, Finset.mul_sum]
    simp_rw [h_rew]
    refine integrable_finsetSum _ fun j _ ↦ (integrable_finsetSum _ fun k _ ↦ ?_).const_mul _
    refine Integrable.of_bound
      (((hind_meas j).comp (hX_meas i)).mul ((hind_meas j).comp (hX_meas k))).aestronglyMeasurable
      1 (ae_of_all _ fun ω ↦ ?_)
    by_cases h1 : X i ω ∈ histBin m j <;> by_cases h2 : X k ω ∈ histBin m j <;> simp [h1, h2]
  have hint_cross :
      Integrable (fun ω ↦ ∫ t, histogramEstimator m (fun i ↦ X i ω) t * f t) P := by
    have h_inner (ω : Ω) :
        ∫ t, histogramEstimator m (fun i ↦ X i ω) t * f t =
          ∑ j : Fin m, histBinProbHat m (fun i ↦ X i ω) j / binWidth m * histBinProb ν m j := by
      have hmul : (fun t ↦ histogramEstimator m (fun i ↦ X i ω) t * f t) =
          fun t ↦ ∑ j : Fin m, (histBin m j).indicator
            (fun t ↦ (histBinProbHat m (fun i ↦ X i ω) j / binWidth m) * f t) t := by
        ext t
        by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
        · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp ((iUnion_histBin_eq_Icc hm).symm ▸ ht)
          rw [histogramEstimator_apply_of_mem m _ hj, Finset.sum_eq_single j]
          · simp [hj]
          · intro k _ hkj
            have hnot : t ∉ histBin m k :=
              Set.disjoint_left.mp (pairwise_disjoint_histBin m hkj.symm) hj
            simp [hnot]
          · intro hj_mem
            exact absurd (Finset.mem_univ j) hj_mem
        · rw [histogramEstimator_apply_of_notMem hm _ ht, zero_mul]
          symm
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have hnot : t ∉ histBin m j := fun h ↦ ht (histBin_subset_Icc hm j h)
          simp [hnot]
      rw [hmul, integral_finsetSum]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [integral_indicator (measurableSet_histBin m j), integral_const_mul, hbin_prob j]
      · intro j _
        rw [integrable_indicator_iff (measurableSet_histBin m j)]
        exact (hf.integrable.integrableOn).const_mul _
    simp_rw [h_inner]
    refine integrable_finsetSum _ fun j _ ↦ ?_
    unfold histBinProbHat histCount
    exact (((integrable_finsetSum _ fun i _ ↦ hint_ind j i).const_mul _).div_const _).mul_const _
  have hmise_split :
      mise P f (fun ω ↦ histogramEstimator m (fun i ↦ X i ω)) - ∫ t, f t ^ 2 =
        P[fun ω ↦ ∫ t, (histogramEstimator m (fun i ↦ X i ω) t) ^ 2] -
          2 * P[fun ω ↦ ∫ t, histogramEstimator m (fun i ↦ X i ω) t * f t] := by
    have h_ise (ω : Ω) :
        ise f (histogramEstimator m (fun i ↦ X i ω)) =
          (∫ t, (histogramEstimator m (fun i ↦ X i ω) t) ^ 2) -
            2 * (∫ t, histogramEstimator m (fun i ↦ X i ω) t * f t) + ∫ t, f t ^ 2 := by
      have hf_est_L2 : MemLp (histogramEstimator m (fun i ↦ X i ω)) 2 volume := by
        unfold histogramEstimator
        simpa only [Finset.sum_fn] using memLp_finsetSum' Finset.univ fun j _ ↦ by
          rw [memLp_two_iff_integrable_sq
            (aestronglyMeasurable_const.indicator (measurableSet_histBin m j))]
          have hsq_ind :
              (fun t ↦ ((histBin m j).indicator
                (fun _ ↦ histBinProbHat m (fun i ↦ X i ω) j / binWidth m) t) ^ 2) =
                (histBin m j).indicator
                  (fun _ ↦ (histBinProbHat m (fun i ↦ X i ω) j / binWidth m) ^ 2) := by
            ext t
            by_cases ht : t ∈ histBin m j <;> simp [ht]
          rw [hsq_ind, integrable_indicator_iff (measurableSet_histBin m j)]
          exact integrableOn_const (by rw [volume_histBin j]; exact ENNReal.ofReal_lt_top.ne)
      have h1 : Integrable (fun t ↦ (histogramEstimator m (fun i ↦ X i ω) t) ^ 2) volume := by
        simpa [pow_two] using hf_est_L2.integrable_sq
      have h2 : Integrable (fun t ↦ 2 * (histogramEstimator m (fun i ↦ X i ω) t * f t)) volume :=
        (hf_est_L2.integrable_mul hf_L2).const_mul 2
      have h3 : Integrable (fun t ↦ f t ^ 2) volume := by
        simpa [pow_two] using hf_L2.integrable_sq
      have hexp : (fun t ↦ (histogramEstimator m (fun i ↦ X i ω) t - f t) ^ 2) =
          fun t ↦ (histogramEstimator m (fun i ↦ X i ω) t ^ 2 -
            2 * (histogramEstimator m (fun i ↦ X i ω) t * f t)) + f t ^ 2 := by
        ext t; ring
      have h12 : Integrable (fun t ↦ histogramEstimator m (fun i ↦ X i ω) t ^ 2 -
          2 * (histogramEstimator m (fun i ↦ X i ω) t * f t)) volume := h1.sub h2
      have hsub_int :
          ∫ t, (histogramEstimator m (fun i ↦ X i ω) t ^ 2 -
              2 * (histogramEstimator m (fun i ↦ X i ω) t * f t)) =
            (∫ t, histogramEstimator m (fun i ↦ X i ω) t ^ 2) -
              2 * ∫ t, histogramEstimator m (fun i ↦ X i ω) t * f t := by
        rw [← integral_const_mul]
        exact integral_sub h1 h2
      rw [ise, hexp, integral_add h12 h3, hsub_int]
    unfold mise
    simp_rw [h_ise]
    have h12 : Integrable (fun ω ↦ (∫ t, histogramEstimator m (fun i ↦ X i ω) t ^ 2) -
        2 * ∫ t, histogramEstimator m (fun i ↦ X i ω) t * f t) P :=
      hint_sq_est.sub (hint_cross.const_mul 2)
    rw [integral_add h12 (integrable_const _),
      integral_sub hint_sq_est (hint_cross.const_mul 2), integral_const_mul,
      integral_const, probReal_univ, smul_eq_mul, one_mul]
    ring
  rw [hmise_split, h_cross_exp]
  unfold histogramCV
  rw [integral_sub hint_sq_est ((integrable_finsetSum _ fun i _ ↦ hint_loo i).const_mul _),
    integral_const_mul, integral_finsetSum _ fun i _ ↦ hint_loo i]
  simp_rw [h_loo_exp, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  field_simp [hn_ne]

/-- **Exact Cross-Validation Shortcut Formula** (Wasserman, Theorem 20.7):
For `2 ≤ n`, `0 < m`, `h = 1 / m`, and data `x : Fin n → ℝ` lying in `[0, 1]`,
`Ĵ(h) = 2 / ((n - 1) h) - (n + 1) / ((n - 1) h) * ∑ j, p̂_j^2`. -/
theorem histogram_cv_shortcut {n m : ℕ} (hn : 2 ≤ n) (hm : 0 < m) {x : Fin n → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) :
    histogramCV m x =
      2 / (((n : ℝ) - 1) * binWidth m) -
        ((n : ℝ) + 1) / (((n : ℝ) - 1) * binWidth m) *
          ∑ j : Fin m, (histBinProbHat m x j) ^ 2 := by
  have hn_pos : 0 < n := by omega
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hm_ne : binWidth m ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hm.ne')
  have h_loo_sum :
      ∑ i : Fin n, histogramLOO m x i (x i) =
        (((n : ℝ) - 1) * binWidth m)⁻¹ *
          (∑ j : Fin m, (histCount m x j) ^ 2 - (n : ℝ)) := by
    have h_term (i : Fin n) :
        histogramLOO m x i (x i) =
          (((n : ℝ) - 1) * binWidth m)⁻¹ *
            ∑ j : Fin m, (histBin m j).indicator (1 : ℝ → ℝ) (x i) *
              (histCount m x j - (histBin m j).indicator (1 : ℝ → ℝ) (x i)) := by
      have hi_mem : x i ∈ ⋃ j : Fin m, histBin m j := by
        rw [iUnion_histBin_eq_Icc hm]
        exact hx i
      obtain ⟨j₀, hj₀⟩ := Set.mem_iUnion.mp hi_mem
      rw [histogramLOO_apply_of_mem m x i hj₀, Finset.sum_eq_single j₀]
      · simp only [Set.indicator_of_mem hj₀]
        congr 1
        unfold histCount
        rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i)]
        simp [hj₀]
      · intro k _ hkj
        have hnot : x i ∉ histBin m k :=
          Set.disjoint_left.mp (pairwise_disjoint_histBin m hkj.symm) hj₀
        simp [hnot]
      · intro hj₀_mem
        exact absurd (Finset.mem_univ j₀) hj₀_mem
    simp_rw [h_term, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    have h_inner (j : Fin m) :
        ∑ i : Fin n, (histBin m j).indicator (1 : ℝ → ℝ) (x i) *
            (histCount m x j - (histBin m j).indicator (1 : ℝ → ℝ) (x i)) =
          (histCount m x j) ^ 2 - histCount m x j := by
      have hsq : ∀ i : Fin n,
          ((histBin m j).indicator (1 : ℝ → ℝ) (x i)) ^ 2 =
            (histBin m j).indicator (1 : ℝ → ℝ) (x i) := fun i ↦ by
        by_cases hxi : x i ∈ histBin m j <;> simp [hxi]
      calc ∑ i : Fin n, (histBin m j).indicator (1 : ℝ → ℝ) (x i) *
              (histCount m x j - (histBin m j).indicator (1 : ℝ → ℝ) (x i))
          = ∑ i : Fin n, ((histBin m j).indicator (1 : ℝ → ℝ) (x i) * histCount m x j -
              ((histBin m j).indicator (1 : ℝ → ℝ) (x i)) ^ 2) := by
            refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = (∑ i : Fin n, (histBin m j).indicator (1 : ℝ → ℝ) (x i)) * histCount m x j -
              ∑ i : Fin n, ((histBin m j).indicator (1 : ℝ → ℝ) (x i)) ^ 2 := by
            rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
        _ = (histCount m x j) ^ 2 - histCount m x j := by
            simp_rw [hsq]
            unfold histCount
            ring
    simp_rw [h_inner, Finset.sum_sub_distrib, sum_histCount_eq hm hx]
  have h_prob_sq :
      ∑ j : Fin m, (histCount m x j) ^ 2 =
        (n : ℝ) ^ 2 * ∑ j : Fin m, (histBinProbHat m x j) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    unfold histBinProbHat
    field_simp [hn_ne]
  unfold histogramCV
  rw [integral_sq_histogramEstimator hm x, h_loo_sum, h_prob_sq]
  have h_lhs :
      ∑ j : Fin m, (histBinProbHat m x j) ^ 2 / binWidth m -
        2 * (n : ℝ)⁻¹ * ((((n : ℝ) - 1) * binWidth m)⁻¹ *
          ((n : ℝ) ^ 2 * ∑ j : Fin m, (histBinProbHat m x j) ^ 2 - (n : ℝ))) =
        2 / (((n : ℝ) - 1) * binWidth m) -
          ((n : ℝ) + 1) / (((n : ℝ) - 1) * binWidth m) *
            ∑ j : Fin m, (histBinProbHat m x j) ^ 2 := by
    rw [← Finset.sum_div]
    field_simp [hn_ne, hn1_ne, hm_ne]
    ring
  exact h_lhs

end HistogramCV

section HistogramConfidenceBands

/-- **Finite-Sample `(1 - α)` Density Confidence Band** (Wasserman, §20.2):
A random band `[lo ω t, hi ω t]` is a `(1 - α)` confidence band for `f` on `S` under `P`
if the coverage event `{ω | ∀ t ∈ S, f t ∈ Set.Icc (lo ω t) (hi ω t)}` is measurable and has
probability at least `1 - α`. -/
def IsDensityConfidenceBand {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (f : ℝ → ℝ) (S : Set ℝ) (lo hi : Ω → ℝ → ℝ) (α : ℝ) : Prop :=
  IsProbabilityMeasure P ∧
    MeasurableSet {ω | ∀ t ∈ S, f t ∈ Set.Icc (lo ω t) (hi ω t)} ∧
    1 - α ≤ P.real {ω | ∀ t ∈ S, f t ∈ Set.Icc (lo ω t) (hi ω t)}

/-- **Asymptotic `(1 - α)` Density Confidence Band** (Wasserman, Theorems 20.9–20.10):
A sequence of random bands `[lo n ω t, hi n ω t]` has asymptotic coverage `1 - α` on `S`
if `P` is a probability measure, for every `n` the coverage event is measurable, and for
every `ε > 0`, eventually
`1 - α - ε ≤ P.real {ω | ∀ t ∈ S, f t ∈ Set.Icc (lo n ω t) (hi n ω t)}`. -/
def HasAsymptoticDensityConfidenceBand {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (f : ℝ → ℝ) (S : Set ℝ) (lo hi : ℕ → Ω → ℝ → ℝ) (α : ℝ) : Prop :=
  IsProbabilityMeasure P ∧
    (∀ n, MeasurableSet {ω | ∀ t ∈ S, f t ∈ Set.Icc (lo n ω t) (hi n ω t)}) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop,
      1 - α - ε ≤ P.real {ω | ∀ t ∈ S, f t ∈ Set.Icc (lo n ω t) (hi n ω t)}

/-- Variance-stabilized square-root histogram half-width
`c = (z_{α/(2m)} / 2) * √(m / n) = z_{α/(2m)} / (2 √(n h))` (Wasserman, Theorem 20.9). -/
noncomputable def histConfidenceHalfWidth (m n : ℕ) (α : ℝ) : ℝ :=
  Ch06.normalQuantile (1 - α / (2 * m)) / (2 * √((n : ℝ) * binWidth m))

/-- Lower bound of the variance-stabilized histogram confidence band (Wasserman, eq. (20.17)):
`l(t) = (max (√(f̂_n(t)) - c) 0)^2`. -/
noncomputable def histBandLower {n : ℕ} (m : ℕ) (α : ℝ) (x : Fin n → ℝ) (t : ℝ) : ℝ :=
  (max (√(histogramEstimator m x t) - histConfidenceHalfWidth m n α) 0) ^ 2

/-- Upper bound of the variance-stabilized histogram confidence band (Wasserman, eq. (20.17)):
`u(t) = (√(f̂_n(t)) + c)^2`. -/
noncomputable def histBandUpper {n : ℕ} (m : ℕ) (α : ℝ) (x : Fin n → ℝ) (t : ℝ) : ℝ :=
  (√(histogramEstimator m x t) + histConfidenceHalfWidth m n α) ^ 2

/-- **Square-Root Pivoting Equivalence** (Wasserman, Theorem 20.9):
For nonnegative `f_bar`, `f̂`, and `c ≥ 0`,
`f_bar ∈ [(max (√f̂ - c) 0)^2, (√f̂ + c)^2] ↔ |√f̂ - √f_bar| ≤ c`. -/
theorem mem_histBand_iff_abs_sqrt_le {f_bar f_hat c : ℝ} (hfb : 0 ≤ f_bar) (_hfh : 0 ≤ f_hat)
    (hc : 0 ≤ c) :
    f_bar ∈ Set.Icc ((max (√f_hat - c) 0) ^ 2) ((√f_hat + c) ^ 2) ↔
      |√f_hat - √f_bar| ≤ c := by
  have hsqrt_nonneg : 0 ≤ √f_hat + c := add_nonneg (Real.sqrt_nonneg _) hc
  have hmax_nonneg : 0 ≤ max (√f_hat - c) 0 := le_max_right _ _
  rw [Set.mem_Icc, abs_sub_le_iff]
  constructor
  · intro ⟨hlo, hhi⟩
    have h1 : max (√f_hat - c) 0 ≤ √f_bar := by
      rw [← Real.sqrt_sq hmax_nonneg]
      exact Real.sqrt_le_sqrt hlo
    have h2 : √f_bar ≤ √f_hat + c := by
      rw [← Real.sqrt_sq hsqrt_nonneg]
      exact Real.sqrt_le_sqrt hhi
    exact ⟨by linarith [le_max_left (√f_hat - c) 0], by linarith⟩
  · intro ⟨h1, h2⟩
    have hsq_lo : max (√f_hat - c) 0 ≤ √f_bar := max_le (by linarith) (Real.sqrt_nonneg _)
    have hsq_hi : √f_bar ≤ √f_hat + c := by linarith
    refine ⟨?_, ?_⟩
    · calc (max (√f_hat - c) 0) ^ 2 ≤ (√f_bar) ^ 2 := pow_le_pow_left₀ hmax_nonneg hsq_lo 2
        _ = f_bar := Real.sq_sqrt hfb
    · calc f_bar = (√f_bar) ^ 2 := (Real.sq_sqrt hfb).symm
        _ ≤ (√f_hat + c) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq_hi 2

/-- **Finite-Sample Simultaneous Histogram Confidence Band via Hoeffding + Bonferroni**
(Wasserman, §20.2):
For `0 < n`, `0 < m`, `α ∈ (0, 1]`, and i.i.d. observations `X : Fin n → Ω → ℝ` with common
law `ν`, setting `ε_h = m * √(log (2 m / α) / (2 n))`, the uniform band
`[f̂_n(t) - ε_h, f̂_n(t) + ε_h]` is an exact finite-sample `(1 - α)` confidence band on
`[0, 1]` for the expected histogram density `histMeanDensity ν m`. -/
theorem histogram_confidence_band {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ν : Measure ℝ} {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {X : Fin n → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i)) (hX_law : ∀ i, P.map (X i) = ν)
    (hX_indep : iIndepFun X P) {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    let eps : ℝ := (m : ℝ) * √(Real.log (2 * (m : ℝ) / α) / (2 * (n : ℝ)))
    IsDensityConfidenceBand P (histMeanDensity ν m) (Set.Icc 0 1)
      (fun ω t ↦ histogramEstimator m (fun i ↦ X i ω) t - eps)
      (fun ω t ↦ histogramEstimator m (fun i ↦ X i ω) t + eps) α := by
  intro eps
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm_ge1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have hlog_ge : 1 ≤ 2 * (m : ℝ) / α := by
    rw [one_le_div hα.1]
    linarith [hα.2]
  have hlog_nn : 0 ≤ Real.log (2 * (m : ℝ) / α) := Real.log_nonneg hlog_ge
  have heps_nn : 0 ≤ eps := by positivity
  have hevent_eq :
      {ω | ∀ t ∈ Set.Icc (0 : ℝ) 1,
          histMeanDensity ν m t ∈ Set.Icc
            (histogramEstimator m (fun i ↦ X i ω) t - eps)
            (histogramEstimator m (fun i ↦ X i ω) t + eps)} =
        ⋂ j : Fin m, {ω | |histBinProbHat m (fun i ↦ X i ω) j - histBinProb ν m j| ≤
          √(Real.log (2 * (m : ℝ) / α) / (2 * (n : ℝ)))} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_Icc]
    constructor
    · intro h j
      have hm_ne : binWidth m ≠ 0 := inv_ne_zero hm_pos.ne'
      have ht_mem : ((j.val : ℝ) + 1 / 2) * binWidth m ∈ histBin m j := by
        unfold histBin
        have hj1 : (j.val : ℝ) + 1 / 2 ≤ (j.val + 1 : ℕ) := by push_cast; linarith
        split_ifs with h0
        · refine ⟨mul_nonneg (by positivity) (inv_nonneg.mpr hm_pos.le), ?_⟩
          have : (j.val : ℝ) + 1 / 2 ≤ 1 := by simp [h0]; norm_num
          exact mul_le_of_le_one_left (inv_nonneg.mpr hm_pos.le) this
        · refine ⟨?_, ?_⟩
          · exact mul_lt_mul_of_pos_right (by linarith) (inv_pos.mpr hm_pos)
          · exact mul_le_mul_of_nonneg_right hj1 (inv_nonneg.mpr hm_pos.le)
      have h_at := h (((j.val : ℝ) + 1 / 2) * binWidth m) (histBin_subset_Icc hm j ht_mem)
      rw [histMeanDensity_apply_of_mem ht_mem, histogramEstimator_apply_of_mem m _ ht_mem] at h_at
      have heps_eq : eps * binWidth m = √(Real.log (2 * (m : ℝ) / α) / (2 * (n : ℝ))) := by
        simp only [eps, binWidth]
        field_simp [hm_pos.ne']
      rw [← heps_eq, abs_sub_le_iff]
      have hmul1 : (histBinProbHat m (fun i ↦ X i ω) j / binWidth m - eps) * binWidth m ≤
          histBinProb ν m j := by
        calc (histBinProbHat m (fun i ↦ X i ω) j / binWidth m - eps) * binWidth m
            ≤ (histBinProb ν m j / binWidth m) * binWidth m :=
              mul_le_mul_of_nonneg_right h_at.1 (inv_nonneg.mpr hm_pos.le)
          _ = histBinProb ν m j := div_mul_cancel₀ _ hm_ne
      have hmul2 : histBinProb ν m j ≤
          (histBinProbHat m (fun i ↦ X i ω) j / binWidth m + eps) * binWidth m := by
        calc histBinProb ν m j
            = (histBinProb ν m j / binWidth m) * binWidth m := (div_mul_cancel₀ _ hm_ne).symm
          _ ≤ (histBinProbHat m (fun i ↦ X i ω) j / binWidth m + eps) * binWidth m :=
              mul_le_mul_of_nonneg_right h_at.2 (inv_nonneg.mpr hm_pos.le)
      rw [sub_mul, div_mul_cancel₀ _ hm_ne] at hmul1
      rw [add_mul, div_mul_cancel₀ _ hm_ne] at hmul2
      exact ⟨by linarith, by linarith⟩
    · intro hj t ht
      have ht_icc : t ∈ ⋃ j : Fin m, histBin m j := by
        rw [iUnion_histBin_eq_Icc hm]
        exact ht
      obtain ⟨j, htj⟩ := Set.mem_iUnion.mp ht_icc
      rw [histMeanDensity_apply_of_mem htj, histogramEstimator_apply_of_mem m _ htj]
      have hj_abs := (abs_sub_le_iff.mp (hj j))
      have heps_eq : eps = (√(Real.log (2 * (m : ℝ) / α) / (2 * (n : ℝ)))) / binWidth m := by
        simp only [eps, binWidth, div_eq_mul_inv, inv_inv, mul_comm]
      rw [heps_eq, ← sub_div, ← add_div]
      refine ⟨div_le_div_of_nonneg_right (by linarith) (inv_nonneg.mpr hm_pos.le),
        div_le_div_of_nonneg_right (by linarith) (inv_nonneg.mpr hm_pos.le)⟩
  have hmeas_j (j : Fin m) :
      MeasurableSet {ω | |histBinProbHat m (fun i ↦ X i ω) j - histBinProb ν m j| ≤
        √(Real.log (2 * (m : ℝ) / α) / (2 * (n : ℝ)))} := by
    have hm_hat : Measurable fun ω ↦ histBinProbHat m (fun i ↦ X i ω) j := by
      unfold histBinProbHat histCount
      refine (Finset.measurable_sum _ fun i _ ↦ ?_).const_mul _
      exact (measurable_one.indicator (measurableSet_histBin m j)).comp (hX_meas i)
    exact measurableSet_le (continuous_abs.measurable.comp (hm_hat.sub_const _)) measurable_const
  have hmeas_cov : MeasurableSet {ω | ∀ t ∈ Set.Icc (0 : ℝ) 1,
      histMeanDensity ν m t ∈ Set.Icc
        (histogramEstimator m (fun i ↦ X i ω) t - eps)
        (histogramEstimator m (fun i ↦ X i ω) t + eps)} := by
    rw [hevent_eq]
    exact MeasurableSet.iInter hmeas_j
  refine ⟨inferInstance, hmeas_cov, ?_⟩
  have hbad_j (j : Fin m) :
      P.real {ω | √(Real.log (2 * (m : ℝ) / α) / (2 * (n : ℝ))) <
          |histBinProbHat m (fun i ↦ X i ω) j - histBinProb ν m j|} ≤ α / m := by
    set δ := √(Real.log (2 * (m : ℝ) / α) / (2 * (n : ℝ)))
    have hind_meas : Measurable ((histBin m j).indicator (1 : ℝ → ℝ)) :=
      measurable_one.indicator (measurableSet_histBin m j)
    have hmean_i (i : Fin n) :
        P[fun ω ↦ (histBin m j).indicator (1 : ℝ → ℝ) (X i ω)] = histBinProb ν m j := by
      rw [← integral_map (hX_meas i).aemeasurable hind_meas.aestronglyMeasurable, hX_law i,
        integral_indicator_one (measurableSet_histBin m j), histBinProb]
    have hb (i : Fin n) :
        ∀ᵐ ω ∂P, (histBin m j).indicator (1 : ℝ → ℝ) (X i ω) ∈ Set.Icc (0 : ℝ) 1 :=
      ae_of_all _ fun ω ↦ by
        by_cases hxi : X i ω ∈ histBin m j <;> simp [hxi]
    have hhoeff := Ch04.hoeffding_inequality_mean_const_mean (μ := P) hn
      (hX_indep.comp (fun _ ↦ (histBin m j).indicator (1 : ℝ → ℝ)) (fun _ ↦ hind_meas))
      (fun i ↦ (hind_meas.comp (hX_meas i)).aemeasurable)
      (a := 0) (b := 1) hb hmean_i (ε := δ) (by positivity)
    have hsub :
        {ω | δ < |histBinProbHat m (fun i ↦ X i ω) j - histBinProb ν m j|} ⊆
          {ω | δ ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n,
            (histBin m j).indicator (1 : ℝ → ℝ) (X i ω) - histBinProb ν m j|} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      exact hω.le
    calc P.real {ω | δ < |histBinProbHat m (fun i ↦ X i ω) j - histBinProb ν m j|}
        ≤ P.real {ω | δ ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n,
            (histBin m j).indicator (1 : ℝ → ℝ) (X i ω) - histBinProb ν m j|} :=
          measureReal_mono hsub
      _ ≤ 2 * Real.exp (-2 * (n : ℝ) * δ ^ 2 / (1 - 0) ^ 2) := hhoeff
      _ = 2 * Real.exp (-Real.log (2 * (m : ℝ) / α)) := by
          congr 2
          have hsq : δ ^ 2 = Real.log (2 * (m : ℝ) / α) / (2 * (n : ℝ)) :=
            Real.sq_sqrt (div_nonneg hlog_nn (by positivity))
          rw [hsq]
          field_simp [hn_pos.ne']
          ring
      _ = α / m := by
          rw [Real.exp_neg, Real.exp_log (div_pos (by linarith) hα.1)]
          field_simp [hm_pos.ne', hα.1.ne']
  have hcompl :
      {ω | ∀ t ∈ Set.Icc (0 : ℝ) 1,
          histMeanDensity ν m t ∈ Set.Icc
            (histogramEstimator m (fun i ↦ X i ω) t - eps)
            (histogramEstimator m (fun i ↦ X i ω) t + eps)}ᶜ =
        ⋃ j : Fin m, {ω | √(Real.log (2 * (m : ℝ) / α) / (2 * (n : ℝ))) <
          |histBinProbHat m (fun i ↦ X i ω) j - histBinProb ν m j|} := by
    rw [hevent_eq, Set.compl_iInter]
    refine Set.iUnion_congr fun j ↦ ?_
    ext ω
    simp [not_le]
  have hfail :
      P.real {ω | ∀ t ∈ Set.Icc (0 : ℝ) 1,
          histMeanDensity ν m t ∈ Set.Icc
            (histogramEstimator m (fun i ↦ X i ω) t - eps)
            (histogramEstimator m (fun i ↦ X i ω) t + eps)}ᶜ ≤ α := by
    rw [hcompl]
    calc P.real (⋃ j : Fin m, {ω | √(Real.log (2 * (m : ℝ) / α) / (2 * (n : ℝ))) <
            |histBinProbHat m (fun i ↦ X i ω) j - histBinProb ν m j|})
        ≤ ∑ j : Fin m, P.real {ω | √(Real.log (2 * (m : ℝ) / α) / (2 * (n : ℝ))) <
            |histBinProbHat m (fun i ↦ X i ω) j - histBinProb ν m j|} :=
          measureReal_iUnion_fintype_le _
      _ ≤ ∑ _j : Fin m, α / m := Finset.sum_le_sum fun j _ ↦ hbad_j j
      _ = α := by
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          exact mul_div_cancel₀ α hm_pos.ne'
  rw [measureReal_compl hmeas_cov, probReal_univ] at hfail
  linarith

/-- **Finite-Sample Normal-Pivoted Simultaneous Histogram Confidence Band**
(Wasserman, Theorems 20.9–20.10):
If each bin estimator `histBinProbHat m (X · ω) j` has Normal-dominated tail probabilities
at threshold `z = Ch06.normalQuantile (1 - α / (2 m))`, i.e.
`P.real {ω | z < |f̂_j - f̄_j| / se_j} ≤ 2 * (1 - Φ(z)) = α / m`,
then the simultaneous normal band `[f̂_n(t) - z * se_j, f̂_n(t) + z * se_j]`
is an exact `(1 - α)` confidence band on `[0, 1]`. -/
theorem histogram_confidence_band_normal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ν : Measure ℝ} {n m : ℕ} (hm : 0 < m)
    {X : Fin n → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i))
    {se : Fin m → ℝ} (hse_pos : ∀ j, 0 < se j)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (h_tail : ∀ j : Fin m,
      P.real {ω | Ch06.normalQuantile (1 - α / (2 * m)) <
          |histBinProbHat m (fun i ↦ X i ω) j / binWidth m -
            histBinProb ν m j / binWidth m| / se j} ≤
        2 * (1 - cdf (gaussianReal 0 1) (Ch06.normalQuantile (1 - α / (2 * m))))) :
    let z : ℝ := Ch06.normalQuantile (1 - α / (2 * m))
    let se_fn : ℝ → ℝ := fun t ↦ ∑ j : Fin m, (histBin m j).indicator (fun _ ↦ se j) t
    IsDensityConfidenceBand P (histMeanDensity ν m) (Set.Icc 0 1)
      (fun ω t ↦ histogramEstimator m (fun i ↦ X i ω) t - z * se_fn t)
      (fun ω t ↦ histogramEstimator m (fun i ↦ X i ω) t + z * se_fn t) α := by
  intro z se_fn
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm_ge1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have hαm : α / m ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos hα.1 hm_pos, (div_le_self hα.1.le hm_ge1).trans_lt hα.2⟩
  have hcdf_eq : 1 - cdf (gaussianReal 0 1) z = α / (2 * m) := by
    have hu : 1 - α / (2 * m) ∈ Set.Ioo (0 : ℝ) 1 := by
      have : α / (2 * m) ≤ α / 2 :=
        div_le_div_of_nonneg_left hα.1.le two_pos (by linarith [hm_ge1])
      exact ⟨by linarith [hα.2], by linarith [div_pos hα.1 (by positivity : (0 : ℝ) < 2 * m)]⟩
    dsimp only [z]
    rw [Ch06.normalQuantile, TauCeti.Probability.cdf_quantile_gaussianReal 0 one_ne_zero hu]
    ring
  have hse_apply (j : Fin m) {t : ℝ} (ht : t ∈ histBin m j) : se_fn t = se j := by
    dsimp only [se_fn]
    rw [Finset.sum_eq_single j]
    · simp [ht]
    · intro k _ hkj
      have hnot : t ∉ histBin m k :=
        Set.disjoint_left.mp (pairwise_disjoint_histBin m hkj.symm) ht
      simp [hnot]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  have hevent_eq :
      {ω | ∀ t ∈ Set.Icc (0 : ℝ) 1,
          histMeanDensity ν m t ∈ Set.Icc
            (histogramEstimator m (fun i ↦ X i ω) t - z * se_fn t)
            (histogramEstimator m (fun i ↦ X i ω) t + z * se_fn t)} =
        ⋂ j : Fin m, {ω | |histBinProbHat m (fun i ↦ X i ω) j / binWidth m -
            histBinProb ν m j / binWidth m| / se j ≤ z} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_Icc]
    constructor
    · intro h j
      have ht_mem : ((j.val : ℝ) + 1 / 2) * binWidth m ∈ histBin m j := by
        unfold histBin
        have hj1 : (j.val : ℝ) + 1 / 2 ≤ (j.val + 1 : ℕ) := by push_cast; linarith
        split_ifs with h0
        · refine ⟨mul_nonneg (by positivity) (inv_nonneg.mpr hm_pos.le), ?_⟩
          have : (j.val : ℝ) + 1 / 2 ≤ 1 := by simp [h0]; norm_num
          exact mul_le_of_le_one_left (inv_nonneg.mpr hm_pos.le) this
        · refine ⟨?_, ?_⟩
          · exact mul_lt_mul_of_pos_right (by linarith) (inv_pos.mpr hm_pos)
          · exact mul_le_mul_of_nonneg_right hj1 (inv_nonneg.mpr hm_pos.le)
      have h_at := h (((j.val : ℝ) + 1 / 2) * binWidth m) (histBin_subset_Icc hm j ht_mem)
      rw [histMeanDensity_apply_of_mem ht_mem, histogramEstimator_apply_of_mem m _ ht_mem,
        hse_apply j ht_mem] at h_at
      rw [div_le_iff₀ (hse_pos j), abs_sub_le_iff]
      exact ⟨by linarith [h_at.1], by linarith [h_at.2]⟩
    · intro hj t ht
      have ht_icc : t ∈ ⋃ j : Fin m, histBin m j := by
        rw [iUnion_histBin_eq_Icc hm]
        exact ht
      obtain ⟨j, htj⟩ := Set.mem_iUnion.mp ht_icc
      rw [histMeanDensity_apply_of_mem htj, histogramEstimator_apply_of_mem m _ htj,
        hse_apply j htj]
      have hdiv := (div_le_iff₀ (hse_pos j)).mp (hj j)
      rw [abs_sub_le_iff] at hdiv
      exact ⟨by linarith [hdiv.1], by linarith [hdiv.2]⟩
  have hmeas_j (j : Fin m) :
      MeasurableSet {ω | |histBinProbHat m (fun i ↦ X i ω) j / binWidth m -
          histBinProb ν m j / binWidth m| / se j ≤ z} := by
    have hm_hat : Measurable fun ω ↦ histBinProbHat m (fun i ↦ X i ω) j := by
      unfold histBinProbHat histCount
      refine (Finset.measurable_sum _ fun i _ ↦ ?_).const_mul _
      exact (measurable_one.indicator (measurableSet_histBin m j)).comp (hX_meas i)
    exact measurableSet_le
      ((continuous_abs.measurable.comp ((hm_hat.div_const _).sub_const _)).div_const _)
      measurable_const
  have hmeas_cov :
      MeasurableSet {ω | ∀ t ∈ Set.Icc (0 : ℝ) 1,
        histMeanDensity ν m t ∈ Set.Icc
          (histogramEstimator m (fun i ↦ X i ω) t - z * se_fn t)
          (histogramEstimator m (fun i ↦ X i ω) t + z * se_fn t)} := by
    rw [hevent_eq]
    exact MeasurableSet.iInter hmeas_j
  refine ⟨inferInstance, hmeas_cov, ?_⟩
  have hcompl :
      {ω | ∀ t ∈ Set.Icc (0 : ℝ) 1,
          histMeanDensity ν m t ∈ Set.Icc
            (histogramEstimator m (fun i ↦ X i ω) t - z * se_fn t)
            (histogramEstimator m (fun i ↦ X i ω) t + z * se_fn t)}ᶜ =
        ⋃ j : Fin m, {ω | z < |histBinProbHat m (fun i ↦ X i ω) j / binWidth m -
            histBinProb ν m j / binWidth m| / se j} := by
    rw [hevent_eq, Set.compl_iInter]
    refine Set.iUnion_congr fun j ↦ ?_
    ext ω
    simp [not_le]
  have hfail :
      P.real {ω | ∀ t ∈ Set.Icc (0 : ℝ) 1,
          histMeanDensity ν m t ∈ Set.Icc
            (histogramEstimator m (fun i ↦ X i ω) t - z * se_fn t)
            (histogramEstimator m (fun i ↦ X i ω) t + z * se_fn t)}ᶜ ≤ α := by
    rw [hcompl]
    calc P.real (⋃ j : Fin m, {ω | z < |histBinProbHat m (fun i ↦ X i ω) j / binWidth m -
            histBinProb ν m j / binWidth m| / se j})
        ≤ ∑ j : Fin m, P.real {ω | z < |histBinProbHat m (fun i ↦ X i ω) j / binWidth m -
            histBinProb ν m j / binWidth m| / se j} := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _j : Fin m, 2 * (1 - cdf (gaussianReal 0 1) z) :=
          Finset.sum_le_sum fun j _ ↦ h_tail j
      _ = α := by
          rw [hcdf_eq, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          field_simp [hm_pos.ne']
  rw [measureReal_compl hmeas_cov, probReal_univ] at hfail
  linarith

/-- **Asymptotic Simultaneous Variance-Stabilized Histogram Confidence Band**
(Wasserman, Theorems 20.9 & 20.10):
For fixed `m ≥ 1`, `α ∈ (0, 1)`, and i.i.d. observations `X : ℕ → Ω → ℝ` with common law `ν`
such that every bin has interior probability `0 < histBinProb ν m j < 1`, the variance-stabilized
square-root band `[histBandLower m α (X · ω) t, histBandUpper m α (X · ω) t]` has asymptotic
simultaneous coverage `≥ 1 - α` on `[0, 1]` for `histMeanDensity ν m` as `n → ∞`, proved via
the univariate CLT (`Ch05.central_limit_theorem`), the univariate Delta method
(`Ch05.delta_method_real`) applied to `u ↦ √(m u)`, and Bonferroni union bound. -/
theorem histogram_confidence_band_asymptotic {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ν : Measure ℝ} {m : ℕ} (hm : 0 < m)
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i))
    (hX_law : ∀ i, P.map (X i) = ν) (hX_indep : iIndepFun X P)
    (hp_pos : ∀ j : Fin m, 0 < histBinProb ν m j)
    (hp_lt_one : ∀ j : Fin m, histBinProb ν m j < 1)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    HasAsymptoticDensityConfidenceBand P (histMeanDensity ν m) (Set.Icc 0 1)
      (fun n ω t ↦ histBandLower m α (fun i : Fin n ↦ X i ω) t)
      (fun n ω t ↦ histBandUpper m α (fun i : Fin n ↦ X i ω) t) α := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm_ge1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  set z : ℝ := Ch06.normalQuantile (1 - α / (2 * m))
  have hαm : α / m ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos hα.1 hm_pos, (div_le_self hα.1.le hm_ge1).trans_lt hα.2⟩
  have hz_pos : 0 < z := by
    refine Ch06.normalQuantile_pos ?_ ?_
    · have : α / (2 * m) ≤ α / 2 :=
        div_le_div_of_nonneg_left hα.1.le two_pos (by linarith [hm_ge1])
      linarith [hα.2]
    · have : 0 < α / (2 * m) := div_pos hα.1 (by positivity)
      linarith
  have hevent_eq (n : ℕ) :
      {ω | ∀ t ∈ Set.Icc (0 : ℝ) 1,
          histMeanDensity ν m t ∈ Set.Icc
            (histBandLower m α (fun i : Fin n ↦ X i ω) t)
            (histBandUpper m α (fun i : Fin n ↦ X i ω) t)} =
        ⋂ j : Fin m, {ω | |√(histBinProbHat m (fun i : Fin n ↦ X i ω) j / binWidth m) -
            √(histBinProb ν m j / binWidth m)| ≤ histConfidenceHalfWidth m n α} := by
    have hc_nn : 0 ≤ histConfidenceHalfWidth m n α := by
      unfold histConfidenceHalfWidth
      exact div_nonneg hz_pos.le (by positivity)
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro h j
      have ht_mem : ((j.val : ℝ) + 1 / 2) * binWidth m ∈ histBin m j := by
        unfold histBin
        have hj1 : (j.val : ℝ) + 1 / 2 ≤ (j.val + 1 : ℕ) := by push_cast; linarith
        split_ifs with h0
        · refine ⟨mul_nonneg (by positivity) (inv_nonneg.mpr hm_pos.le), ?_⟩
          have : (j.val : ℝ) + 1 / 2 ≤ 1 := by simp [h0]; norm_num
          exact mul_le_of_le_one_left (inv_nonneg.mpr hm_pos.le) this
        · refine ⟨?_, ?_⟩
          · exact mul_lt_mul_of_pos_right (by linarith) (inv_pos.mpr hm_pos)
          · exact mul_le_mul_of_nonneg_right hj1 (inv_nonneg.mpr hm_pos.le)
      have h_at := h (((j.val : ℝ) + 1 / 2) * binWidth m) (histBin_subset_Icc hm j ht_mem)
      dsimp only [histBandLower, histBandUpper] at h_at
      rw [histMeanDensity_apply_of_mem ht_mem, histogramEstimator_apply_of_mem m _ ht_mem] at h_at
      have hfb : 0 ≤ histBinProb ν m j / binWidth m :=
        div_nonneg measureReal_nonneg (inv_nonneg.mpr hm_pos.le)
      have hfh : 0 ≤ histBinProbHat m (fun i : Fin n ↦ X i ω) j / binWidth m := by
        have h_est := histogramEstimator_nonneg m (fun i : Fin n ↦ X i ω)
          (((j.val : ℝ) + 1 / 2) * binWidth m)
        rwa [histogramEstimator_apply_of_mem m _ ht_mem] at h_est
      exact (mem_histBand_iff_abs_sqrt_le hfb hfh hc_nn).mp h_at
    · intro hj t ht
      have ht_icc : t ∈ ⋃ j : Fin m, histBin m j := by
        rw [iUnion_histBin_eq_Icc hm]
        exact ht
      obtain ⟨j, htj⟩ := Set.mem_iUnion.mp ht_icc
      dsimp only [histBandLower, histBandUpper]
      rw [histMeanDensity_apply_of_mem htj, histogramEstimator_apply_of_mem m _ htj]
      have hfb : 0 ≤ histBinProb ν m j / binWidth m :=
        div_nonneg measureReal_nonneg (inv_nonneg.mpr hm_pos.le)
      have hfh : 0 ≤ histBinProbHat m (fun i : Fin n ↦ X i ω) j / binWidth m := by
        have := histogramEstimator_nonneg m (fun i : Fin n ↦ X i ω) t
        rwa [histogramEstimator_apply_of_mem m _ htj] at this
      exact (mem_histBand_iff_abs_sqrt_le hfb hfh hc_nn).mpr (hj j)
  have hmeas_j (n : ℕ) (j : Fin m) :
      MeasurableSet {ω | |√(histBinProbHat m (fun i : Fin n ↦ X i ω) j / binWidth m) -
          √(histBinProb ν m j / binWidth m)| ≤ histConfidenceHalfWidth m n α} := by
    have hm_hat : Measurable fun ω ↦ histBinProbHat m (fun i : Fin n ↦ X i ω) j := by
      unfold histBinProbHat histCount
      refine (Finset.measurable_sum _ fun i _ ↦ ?_).const_mul _
      exact (measurable_one.indicator (measurableSet_histBin m j)).comp (hX_meas i)
    exact measurableSet_le
      (continuous_abs.measurable.comp ((hm_hat.div_const _).sqrt.sub_const _))
      measurable_const
  have hmeas_all (n : ℕ) :
      MeasurableSet {ω | ∀ t ∈ Set.Icc (0 : ℝ) 1,
        histMeanDensity ν m t ∈ Set.Icc
          (histBandLower m α (fun i : Fin n ↦ X i ω) t)
          (histBandUpper m α (fun i : Fin n ↦ X i ω) t)} := by
    rw [hevent_eq n]
    exact MeasurableSet.iInter (hmeas_j n)
  refine ⟨inferInstance, hmeas_all, fun ε hε ↦ ?_⟩
  have hbin_lim (j : Fin m) :
      ∀ᶠ n in Filter.atTop,
        P.real {ω | histConfidenceHalfWidth m n α <
            |√(histBinProbHat m (fun i : Fin n ↦ X i ω) j / binWidth m) -
              √(histBinProb ν m j / binWidth m)|} ≤ α / m + ε / m := by
    set p_j := histBinProb ν m j
    set I_j : ℕ → Ω → ℝ := fun k ω ↦ (histBin m j).indicator (1 : ℝ → ℝ) (X k ω)
    have hind_meas : Measurable ((histBin m j).indicator (1 : ℝ → ℝ)) :=
      measurable_one.indicator (measurableSet_histBin m j)
    have hI_memLp : MemLp (I_j 0) 2 P := by
      refine MemLp.of_bound (hind_meas.comp (hX_meas 0)).aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ ?_)
      by_cases hxi : X 0 ω ∈ histBin m j <;> simp [I_j, hxi]
    have hI_indep : iIndepFun I_j P :=
      hX_indep.comp (fun _ ↦ (histBin m j).indicator (1 : ℝ → ℝ)) (fun _ ↦ hind_meas)
    have hI_ident (k : ℕ) : IdentDistrib (I_j k) (I_j 0) P P :=
      { aemeasurable_fst := (hind_meas.comp (hX_meas k)).aemeasurable
        aemeasurable_snd := (hind_meas.comp (hX_meas 0)).aemeasurable
        map_eq := by
          change Measure.map (((histBin m j).indicator 1) ∘ X k) P =
            Measure.map (((histBin m j).indicator 1) ∘ X 0) P
          rw [← Measure.map_map hind_meas (hX_meas k), ← Measure.map_map hind_meas (hX_meas 0),
            hX_law k, hX_law 0] }
    have hI_mean : P[I_j 0] = p_j := by
      rw [← integral_map (hX_meas 0).aemeasurable hind_meas.aestronglyMeasurable, hX_law 0,
        integral_indicator_one (measurableSet_histBin m j)]
      rfl
    have hI_var : Var[I_j 0; P] = p_j * (1 - p_j) := by
      rw [Ch03.variance_eq_sub_sq hI_memLp, hI_mean]
      have hsq : (fun ω ↦ (I_j 0 ω) ^ 2) = I_j 0 := by
        ext ω
        by_cases hxi : X 0 ω ∈ histBin m j <;> simp [I_j, hxi]
      change P[fun ω ↦ (I_j 0 ω) ^ 2] - p_j ^ 2 = _
      rw [hsq, hI_mean]
      ring
    have hv_pos : 0 < p_j * (1 - p_j) := mul_pos (hp_pos j) (sub_pos.mpr (hp_lt_one j))
    set v_j : ℝ≥0 := ⟨p_j * (1 - p_j), hv_pos.le⟩
    have hv_eq : Var[I_j 0; P].toNNReal = v_j := by
      ext
      simp only [v_j, hI_var]
      exact Real.coe_toNNReal _ hv_pos.le
    have hZ_law : HasLaw (fun x : ℝ ↦ x) (gaussianReal 0 v_j) (gaussianReal 0 v_j) :=
      ⟨aemeasurable_id, Measure.map_id⟩
    have hclt := Ch05.central_limit_theorem hI_memLp hI_indep hI_ident
      (hv_eq ▸ hZ_law)
    rw [hI_mean] at hclt
    have hg_deriv : HasDerivAt (fun u : ℝ ↦ √((m : ℝ) * u))
        ((m : ℝ) / (2 * √((m : ℝ) * p_j))) p_j := by
      have hm_d : HasDerivAt (fun u : ℝ ↦ (m : ℝ) * u) (m : ℝ) p_j := by
        simpa using (hasDerivAt_id p_j).const_mul (m : ℝ)
      have hsqrt_d : HasDerivAt (√·) (1 / (2 * √((m : ℝ) * p_j))) ((m : ℝ) * p_j) :=
        Real.hasDerivAt_sqrt (mul_pos hm_pos (hp_pos j)).ne'
      have hcomp := hsqrt_d.comp p_j hm_d
      change HasDerivAt (fun u : ℝ ↦ √((m : ℝ) * u))
        (1 / (2 * √((m : ℝ) * p_j)) * (m : ℝ)) p_j at hcomp
      rw [show (1 / (2 * √((m : ℝ) * p_j)) * (m : ℝ)) =
        (m : ℝ) / (2 * √((m : ℝ) * p_j)) by ring] at hcomp
      exact hcomp
    have h_sqrt_meas (n : ℕ) :
        AEMeasurable (fun ω ↦ √((m : ℝ) * ((∑ k ∈ Finset.range n, I_j k ω) / (n : ℝ)))) P := by
      refine AEMeasurable.sqrt ?_
      refine AEMeasurable.const_mul ?_ _
      exact ((Finset.measurable_sum _ fun k _ ↦
        hind_meas.comp (hX_meas k)).div_const _).aemeasurable
    have hdelta := Ch05.delta_method_real
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop) hclt hg_deriv h_sqrt_meas
    set c_scale : ℝ := (m : ℝ) / (2 * √((m : ℝ) * p_j))
    have hc_scale_pos : 0 < c_scale :=
      div_pos hm_pos (mul_pos two_pos (Real.sqrt_pos.mpr (mul_pos hm_pos (hp_pos j))))
    have hstd_norm :
        TendstoInDistribution
          (fun (n : ℕ) ω ↦
            (√(n : ℝ) * (√((m : ℝ) * ((∑ k ∈ Finset.range n, I_j k ω) / (n : ℝ))) -
              √((m : ℝ) * p_j))) / (c_scale * √(p_j * (1 - p_j))))
          Filter.atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 1) := by
      set g_norm : ℝ → ℝ := fun x ↦ x / (c_scale * √(p_j * (1 - p_j)))
      have hcont := hdelta.continuous_comp (g := g_norm) (by fun_prop)
      have h_law_id :
          (gaussianReal 0 Var[I_j 0; P].toNNReal).map
              (g_norm ∘ fun ω ↦ c_scale * ω) =
            gaussianReal 0 1 := by
        have h_rw : (g_norm ∘ fun ω ↦ c_scale * ω) =
            fun x ↦ (√(p_j * (1 - p_j)))⁻¹ * x := by
          ext x
          simp only [Function.comp_apply, g_norm]
          field_simp [hc_scale_pos.ne']
        rw [hv_eq, h_rw, gaussianReal_map_const_mul]
        simp only [mul_zero]
        refine congrArg (gaussianReal 0) (NNReal.eq ?_)
        simp only [NNReal.coe_one, v_j, inv_pow, Real.sq_sqrt hv_pos.le]
        exact inv_mul_cancel₀ hv_pos.ne'
      refine ⟨hcont.forall_aemeasurable, aemeasurable_id, ?_⟩
      have h_eq_pm :
          (⟨(gaussianReal 0 Var[I_j 0; P].toNNReal).map
              (g_norm ∘ fun ω ↦ c_scale * ω), inferInstance⟩ : ProbabilityMeasure ℝ) =
            ⟨(gaussianReal 0 1).map (id : ℝ → ℝ), inferInstance⟩ :=
        Subtype.ext (h_law_id.trans Measure.map_id.symm)
      exact hcont.tendsto.mono_right (le_of_eq (congrArg 𝓝 h_eq_pm))
    have hfront : gaussianReal 0 1 (frontier (Set.Ioo (-z) z)) = 0 := by
      have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
      rw [frontier_Ioo (by linarith : -z < z), ← Set.singleton_union]
      exact measure_union_null (measure_singleton (-z)) (measure_singleton z)
    have hlim := Ch06.tendsto_measureReal_of_null_frontier_gaussianReal (X := fun _ ↦ Ω)
      (μ := fun _ ↦ P) hstd_norm measurableSet_Ioo hfront
    have hz_eq : z = Ch06.normalQuantile (1 - α / m / 2) := by
      dsimp only [z]
      rw [show α / (2 * m) = α / m / 2 by ring]
    have h_quant : (gaussianReal 0 1).real (Set.Ioo (-z) z) = 1 - α / m := by
      rw [hz_eq]
      exact Ch06.measureReal_gaussianReal_Ioo_quantile hαm
    rw [h_quant] at hlim
    have h_upper : Tendsto (fun n : ℕ ↦ P.real {ω | z ≤
        |√(n : ℝ) * (√((m : ℝ) * ((∑ k ∈ Finset.range n, I_j k ω) / (n : ℝ))) -
          √((m : ℝ) * p_j)) / (c_scale * √(p_j * (1 - p_j)))|})
        Filter.atTop (𝓝 (α / m)) := by
      have h1 : Tendsto (fun n : ℕ ↦ 1 - P.real {ω |
          √(n : ℝ) * (√((m : ℝ) * ((∑ k ∈ Finset.range n, I_j k ω) / (n : ℝ))) -
            √((m : ℝ) * p_j)) / (c_scale * √(p_j * (1 - p_j))) ∈ Set.Ioo (-z) z})
          Filter.atTop (𝓝 (1 - (1 - α / m))) := tendsto_const_nhds.sub hlim
      rw [sub_sub_cancel] at h1
      refine h1.congr fun n ↦ ?_
      have hm_piv :
          MeasurableSet {ω | √(n : ℝ) * (√((m : ℝ) * ((∑ k ∈ Finset.range n, I_j k ω) / (n : ℝ))) -
            √((m : ℝ) * p_j)) / (c_scale * √(p_j * (1 - p_j))) ∈ Set.Ioo (-z) z} := by
        have hm1 : Measurable fun ω ↦
            √(n : ℝ) * (√((m : ℝ) * ((∑ k ∈ Finset.range n, I_j k ω) / (n : ℝ))) -
              √((m : ℝ) * p_j)) / (c_scale * √(p_j * (1 - p_j))) :=
          (((((Finset.measurable_sum _ fun k _ ↦
            hind_meas.comp (hX_meas k)).div_const _).const_mul _).sqrt.sub_const
              _).const_mul _).div_const _
        exact hm1 measurableSet_Ioo
      have hc :
          1 - P.real {ω | √(n : ℝ) * (√((m : ℝ) * ((∑ k ∈ Finset.range n, I_j k ω) / (n : ℝ))) -
            √((m : ℝ) * p_j)) / (c_scale * √(p_j * (1 - p_j))) ∈ Set.Ioo (-z) z} =
            P.real {ω | √(n : ℝ) * (√((m : ℝ) * ((∑ k ∈ Finset.range n, I_j k ω) / (n : ℝ))) -
              √((m : ℝ) * p_j)) / (c_scale * √(p_j * (1 - p_j))) ∈ Set.Ioo (-z) z}ᶜ := by
        rw [measureReal_compl hm_piv, probReal_univ]
      rw [hc]
      congr 1
      ext ω
      simp only [Set.mem_compl_iff, Set.mem_Ioo, Set.mem_ofPred_eq, not_and_or, not_lt, ← le_abs']
    have h_ev := ((tendsto_order.1 h_upper).2 (α / m + ε / m)
      (by linarith [div_pos hε hm_pos])).and (Ici_mem_atTop 1)
    filter_upwards [h_ev] with n ⟨hn_tail, hn1⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have h_sub :
        {ω | histConfidenceHalfWidth m n α <
            |√(histBinProbHat m (fun i : Fin n ↦ X i ω) j / binWidth m) -
              √(histBinProb ν m j / binWidth m)|} ⊆
          {ω | z ≤ |√(n : ℝ) * (√((m : ℝ) * ((∑ k ∈ Finset.range n, I_j k ω) / (n : ℝ))) -
            √((m : ℝ) * p_j)) / (c_scale * √(p_j * (1 - p_j)))|} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      have h_hat_eq : histBinProbHat m (fun i : Fin n ↦ X i ω) j / binWidth m =
          (m : ℝ) * ((∑ k ∈ Finset.range n, I_j k ω) / (n : ℝ)) := by
        unfold histBinProbHat histCount binWidth
        rw [Fin.sum_univ_eq_sum_range fun k ↦ (histBin m j).indicator (1 : ℝ → ℝ) (X k ω)]
        simp only [I_j, div_eq_mul_inv, inv_inv]
        ring
      have h_p_eq : histBinProb ν m j / binWidth m = (m : ℝ) * p_j := by
        simp only [p_j, binWidth, div_eq_mul_inv, inv_inv, mul_comm]
      have h_denom_eq :
          c_scale * √(p_j * (1 - p_j)) = √(m : ℝ) / 2 * √(1 - p_j) := by
        have hmp : (0 : ℝ) < √(m : ℝ) := Real.sqrt_pos.mpr hm_pos
        have hpp : (0 : ℝ) < √p_j := Real.sqrt_pos.mpr (hp_pos j)
        calc c_scale * √(p_j * (1 - p_j))
            = ((m : ℝ) / (2 * (√(m : ℝ) * √p_j))) * (√p_j * √(1 - p_j)) := by
              dsimp only [c_scale]
              rw [Real.sqrt_mul hm_pos.le, Real.sqrt_mul (hp_pos j).le]
          _ = (√(m : ℝ) ^ 2 / (2 * (√(m : ℝ) * √p_j))) * (√p_j * √(1 - p_j)) := by
              rw [Real.sq_sqrt hm_pos.le]
          _ = √(m : ℝ) / 2 * √(1 - p_j) := by
              field_simp [hmp.ne', hpp.ne']
      have h_hw_eq :
          histConfidenceHalfWidth m n α = z * (√(m : ℝ) / (2 * √(n : ℝ))) := by
        unfold histConfidenceHalfWidth binWidth
        rw [Real.sqrt_mul hn_pos.le, Real.sqrt_inv]
        change z / (2 * (√(n : ℝ) * (√(m : ℝ))⁻¹)) = z * (√(m : ℝ) / (2 * √(n : ℝ)))
        field_simp [(Real.sqrt_pos.mpr hm_pos).ne', (Real.sqrt_pos.mpr hn_pos).ne']
      rw [h_hat_eq, h_p_eq, h_hw_eq] at hω
      have h1pj_le : √(1 - p_j) ≤ 1 := by
        rw [Real.sqrt_le_one]
        linarith [(hp_pos j)]
      have h_abs_rewrite :
          |√(n : ℝ) * (√((m : ℝ) * ((∑ k ∈ Finset.range n, I_j k ω) / (n : ℝ))) -
              √((m : ℝ) * p_j)) / (c_scale * √(p_j * (1 - p_j)))| =
            (|√((m : ℝ) * ((∑ k ∈ Finset.range n, I_j k ω) / (n : ℝ))) - √((m : ℝ) * p_j)| /
              (√(m : ℝ) / (2 * √(n : ℝ)))) / √(1 - p_j) := by
        rw [h_denom_eq, abs_div, abs_mul, abs_of_pos (Real.sqrt_pos.mpr hn_pos),
          abs_of_pos (mul_pos (div_pos (Real.sqrt_pos.mpr hm_pos) two_pos)
            (Real.sqrt_pos.mpr (sub_pos.mpr (hp_lt_one j))))]
        dsimp only [p_j]
        field_simp
      rw [h_abs_rewrite]
      have h_ge_z : z ≤ |√((m : ℝ) * ((∑ k ∈ Finset.range n, I_j k ω) / (n : ℝ))) -
          √((m : ℝ) * p_j)| / (√(m : ℝ) / (2 * √(n : ℝ))) := by
        rw [le_div_iff₀ (div_pos (Real.sqrt_pos.mpr hm_pos) (mul_pos two_pos
          (Real.sqrt_pos.mpr hn_pos)))]
        exact hω.le
      calc z = z / 1 := (div_one z).symm
        _ ≤ z / √(1 - p_j) :=
            div_le_div_of_nonneg_left hz_pos.le (Real.sqrt_pos.mpr (sub_pos.mpr (hp_lt_one j)))
              h1pj_le
        _ ≤ (|√((m : ℝ) * ((∑ k ∈ Finset.range n, I_j k ω) / (n : ℝ))) - √((m : ℝ) * p_j)| /
              (√(m : ℝ) / (2 * √(n : ℝ)))) / √(1 - p_j) :=
            div_le_div_of_nonneg_right h_ge_z (Real.sqrt_nonneg _)
    exact (measureReal_mono h_sub).trans hn_tail.le
  have h_all : ∀ᶠ n in Filter.atTop,
      ∀ j : Fin m, P.real {ω | histConfidenceHalfWidth m n α <
        |√(histBinProbHat m (fun i : Fin n ↦ X i ω) j / binWidth m) -
          √(histBinProb ν m j / binWidth m)|} ≤ α / m + ε / m :=
    eventually_all.mpr hbin_lim
  filter_upwards [h_all] with n hn_all
  have hcompl :
      {ω | ∀ t ∈ Set.Icc (0 : ℝ) 1,
          histMeanDensity ν m t ∈ Set.Icc
            (histBandLower m α (fun i : Fin n ↦ X i ω) t)
            (histBandUpper m α (fun i : Fin n ↦ X i ω) t)}ᶜ =
        ⋃ j : Fin m, {ω | histConfidenceHalfWidth m n α <
          |√(histBinProbHat m (fun i : Fin n ↦ X i ω) j / binWidth m) -
            √(histBinProb ν m j / binWidth m)|} := by
    rw [hevent_eq n, Set.compl_iInter]
    refine Set.iUnion_congr fun j ↦ ?_
    ext ω
    simp [not_le]
  have hfail :
      P.real {ω | ∀ t ∈ Set.Icc (0 : ℝ) 1,
          histMeanDensity ν m t ∈ Set.Icc
            (histBandLower m α (fun i : Fin n ↦ X i ω) t)
            (histBandUpper m α (fun i : Fin n ↦ X i ω) t)}ᶜ ≤ α + ε := by
    rw [hcompl]
    calc P.real (⋃ j : Fin m, {ω | histConfidenceHalfWidth m n α <
            |√(histBinProbHat m (fun i : Fin n ↦ X i ω) j / binWidth m) -
              √(histBinProb ν m j / binWidth m)|})
        ≤ ∑ j : Fin m, P.real {ω | histConfidenceHalfWidth m n α <
            |√(histBinProbHat m (fun i : Fin n ↦ X i ω) j / binWidth m) -
              √(histBinProb ν m j / binWidth m)|} := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _j : Fin m, (α / m + ε / m) := Finset.sum_le_sum fun j _ ↦ hn_all j
      _ = α + ε := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          field_simp [hm_pos.ne']
  rw [measureReal_compl (hmeas_all n), probReal_univ] at hfail
  linarith

end HistogramConfidenceBands

section KernelDensityEstimation

/-- Rescaled kernel `K_h(u) = h⁻¹ * K(u / h)` (Wasserman, Definition 20.11). -/
noncomputable def scaledKernel (K : ℝ → ℝ) (h u : ℝ) : ℝ :=
  h⁻¹ * K (u / h)

/-- Kernel roughness / `L²` norm squared `R(K) = ∫ K(u)^2 du` (Wasserman, §20.3). -/
noncomputable def kernelL2NormSq (K : ℝ → ℝ) : ℝ :=
  ∫ u, K u ^ 2

/-- Second moment of a kernel `μ₂(K) = ∫ u^2 K(u) du` (Wasserman, Theorem 20.14). -/
noncomputable def kernelSecondMoment (K : ℝ → ℝ) : ℝ :=
  ∫ u, u ^ 2 * K u

/-- **Kernel Density Estimator Integrates to One** (Wasserman, §20.3):
bridge to `TauCeti.integral_kernelDensityEstimator`. -/
theorem kde_integral_eq_one {Ω : Type*} {K : ℝ → ℝ} (hK : Integrable K volume)
    (hK1 : ∫ u, K u = 1) {h : ℕ → ℝ} (X : ℕ → Ω → ℝ) {n : ℕ} (hn : n ≠ 0) (hh : 0 < h n)
    (ω : Ω) :
    ∫ t, TauCeti.kernelDensityEstimator K h X n ω t = 1 := by
  rw [TauCeti.integral_kernelDensityEstimator hK X hn hh ω, hK1]

/-- **Convolution Measure Bridge for Kernel Density Estimation** (Wasserman, §20.3):
bridge to `TauCeti.conv_withDensity_eq_withDensity_finiteKernelDensityEstimator`, identifying the
finite KDE measure with the convolution of the empirical measure and the rescaled kernel measure. -/
theorem kde_conv_measure_bridge {κ : Type*} [Fintype κ] [Nonempty κ] {K : ℝ → ℝ}
    (hK : ∀ᵐ u ∂volume, 0 ≤ K u) (hKm : AEMeasurable K volume) (h : ℝ) (x : κ → ℝ) :
    (TauCeti.Probability.empiricalFiniteMeasure x : Measure ℝ) ∗
        volume.withDensity (fun t ↦ ENNReal.ofReal (scaledKernel K h t)) =
      volume.withDensity fun t ↦ ENNReal.ofReal (TauCeti.finiteKernelDensityEstimator K h x t) :=
  TauCeti.conv_withDensity_eq_withDensity_finiteKernelDensityEstimator hK hKm h x

private lemma finiteKDE_integrable_kernel_vol {K : ℝ → ℝ} {t h : ℝ} (hh : 0 < h)
    (hK_int : Integrable K volume) :
    Integrable (fun u ↦ K ((t - u) / h)) volume := by
  have h1 : Integrable (fun v ↦ K (v / h)) volume := by
    have hm := (integrable_comp_mul_left_iff K (inv_ne_zero hh.ne')).mpr hK_int
    simpa only [div_eq_inv_mul, mul_comm] using hm
  exact h1.comp_sub_left t

private lemma finiteKDE_integrable_kernel_nu {ν : Measure ℝ} {f K : ℝ → ℝ} {B t h : ℝ}
    (hh : 0 < h) (hf : TauCeti.HasDensity ν volume f) (hK_meas : Measurable K)
    (hK_int : Integrable K volume) (hf_bdd : ∀ u, |f u| ≤ B) :
    Integrable (fun u ↦ K ((t - u) / h)) ν := by
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hf_bdd 0)
  rw [hf.integrable_iff]
  have hsub_int : Integrable (fun u ↦ K ((t - u) / h)) volume :=
    finiteKDE_integrable_kernel_vol hh hK_int
  have hmeas : AEStronglyMeasurable (fun u ↦ f u • K ((t - u) / h)) volume :=
    (hf.measurable.mul (hK_meas.comp ((measurable_const.sub measurable_id).div_const h))
      ).aestronglyMeasurable
  refine (hsub_int.abs.const_mul B).mono' hmeas (ae_of_all _ fun u ↦ ?_)
  rw [Real.norm_eq_abs, smul_eq_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right (hf_bdd u) (abs_nonneg _)

/-- **Expectation of Finite Kernel Density Estimator Equals Convolution** (Wasserman, Lemma 20.12):
for i.i.d. (or identically distributed) observations `X : Fin n → Ω → ℝ` from density `f`,
`𝔼[f̂_h(t)] = ∫ u, K_h(t - u) f(u) du = ∫ z, K(z) f(t - h z) dz`. -/
theorem finiteKDE_expectation_eq_conv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ν : Measure ℝ} {f K : ℝ → ℝ} {n : ℕ} (hn : 0 < n) {h : ℝ}
    (hh : 0 < h) (X : Fin n → Ω → ℝ) (hX_meas : ∀ i, Measurable (X i))
    (hX_law : ∀ i, P.map (X i) = ν) (hf : TauCeti.HasDensity ν volume f)
    (hK_meas : Measurable K) (t : ℝ) (hK_int_nu : Integrable (fun u ↦ K ((t - u) / h)) ν) :
    P[fun ω ↦ TauCeti.finiteKernelDensityEstimator K h (fun i ↦ X i ω) t] =
        ∫ u, scaledKernel K h (t - u) * f u ∧
      P[fun ω ↦ TauCeti.finiteKernelDensityEstimator K h (fun i ↦ X i ω) t] =
        ∫ z, K z * f (t - h * z) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  let k_fn : ℝ → ℝ := fun u ↦ K ((t - u) / h)
  have hk_meas : Measurable k_fn :=
    hK_meas.comp ((measurable_const.sub measurable_id).div_const h)
  have hint_i (i : Fin n) : Integrable (fun ω ↦ k_fn (X i ω)) P := by
    change Integrable (k_fn ∘ X i) P
    rw [← integrable_map_measure hk_meas.aestronglyMeasurable (hX_meas i).aemeasurable, hX_law i]
    exact hK_int_nu
  have hmean_i (i : Fin n) : P[fun ω ↦ k_fn (X i ω)] = ∫ u, K ((t - u) / h) * f u := by
    rw [← integral_map (hX_meas i).aemeasurable hk_meas.aestronglyMeasurable, hX_law i]
    exact hf.integral_mul_eq k_fn
  have hconv :
      P[fun ω ↦ TauCeti.finiteKernelDensityEstimator K h (fun i ↦ X i ω) t] =
        ∫ u, scaledKernel K h (t - u) * f u := by
    have hfun : (fun ω ↦ TauCeti.finiteKernelDensityEstimator K h (fun i ↦ X i ω) t) =
        fun ω ↦ ((n : ℝ) * h)⁻¹ * ∑ i : Fin n, k_fn (X i ω) := by
      ext ω
      rw [TauCeti.finiteKernelDensityEstimator_eq_mul_sum, Fintype.card_fin]
    rw [hfun, integral_const_mul, integral_finsetSum _ fun i _ ↦ hint_i i]
    simp_rw [hmean_i, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hlhs :
        ((n : ℝ) * h)⁻¹ * ((n : ℝ) * ∫ u, K ((t - u) / h) * f u) =
          h⁻¹ * ∫ u, K ((t - u) / h) * f u := by
      field_simp [hn_ne, hh.ne']
    rw [hlhs, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    simp only [scaledKernel, mul_assoc]
  refine ⟨hconv, ?_⟩
  rw [hconv]
  have hsub1 :
      ∫ u, scaledKernel K h (t - u) * f u = ∫ v, scaledKernel K h v * f (t - v) := by
    rw [← integral_sub_left_eq_self (fun u ↦ scaledKernel K h (t - u) * f u) volume t]
    refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    dsimp only
    rw [sub_sub_cancel]
  rw [hsub1]
  simp only [scaledKernel, mul_assoc]
  rw [integral_const_mul]
  have hc := Measure.integral_comp_mul_left (fun v ↦ K (v / h) * f (t - v)) h
  simp only [smul_eq_mul, abs_of_pos (inv_pos.mpr hh)] at hc
  rw [← hc]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only
  rw [mul_div_cancel_left₀ z hh.ne']

/-- **Expectation of Sequence Kernel Density Estimator Equals Convolution**
(Wasserman, Lemma 20.12):
for `TauCeti.kernelDensityEstimator`, `𝔼[f̂_{hₙ}(t)] = ∫ u, K_{hₙ}(t - u) f(u) du`. -/
theorem kde_expectation_eq_conv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ν : Measure ℝ} {f K : ℝ → ℝ} (h : ℕ → ℝ) (X : ℕ → Ω → ℝ)
    {n : ℕ} (hn : 0 < n) (hh : 0 < h n) (hX_meas : ∀ i, Measurable (X i))
    (hX_law : ∀ i, P.map (X i) = ν) (hf : TauCeti.HasDensity ν volume f)
    (hK_meas : Measurable K) (t : ℝ)
    (hK_int_nu : Integrable (fun u ↦ K ((t - u) / h n)) ν) :
    P[fun ω ↦ TauCeti.kernelDensityEstimator K h X n ω t] =
      ∫ u, scaledKernel K (h n) (t - u) * f u := by
  have hdef : (fun ω ↦ TauCeti.kernelDensityEstimator K h X n ω t) =
      fun ω ↦ TauCeti.finiteKernelDensityEstimator K (h n) (fun i : Fin n ↦ X i ω) t := by
    funext ω
    rw [TauCeti.kernelDensityEstimator_def]
  rw [hdef]
  exact (finiteKDE_expectation_eq_conv hn hh (fun i : Fin n ↦ X i) (fun i ↦ hX_meas i)
    (fun i ↦ hX_law i) hf hK_meas t hK_int_nu).1

/-- **KDE Second-Order Bias Bound** (Wasserman, Theorem 20.14):
If `K ≥ 0`, `∫ K = 1`, `∫ z K(z) dz = 0`, `μ₂(K) = ∫ z^2 K(z) dz < ∞`, and `f` is bounded and
twice continuously differentiable with `|f''(y)| ≤ M` for all `y ∈ ℝ`, then:
`|𝔼[f̂_h(x)] - f(x)| ≤ (1 / 2) * μ₂(K) * M * h^2`. -/
theorem kde_bias_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure ℝ} {f f' f'' K : ℝ → ℝ} {n : ℕ} (hn : 0 < n) {h : ℝ} (hh : 0 < h)
    (X : Fin n → Ω → ℝ) (hX_meas : ∀ i, Measurable (X i)) (hX_law : ∀ i, P.map (X i) = ν)
    (hf : TauCeti.HasDensity ν volume f) (hK_nonneg : ∀ z, 0 ≤ K z) (hK_meas : Measurable K)
    (hK_int : Integrable K volume) (hK1 : ∫ z, K z = 1)
    (hK_first : Integrable (fun z ↦ z * K z) volume) (hK_symm : ∫ z, z * K z = 0)
    (hK_second : Integrable (fun z ↦ z ^ 2 * K z) volume)
    (hf' : ∀ y, HasDerivAt f (f' y) y) (hf'' : ∀ y, HasDerivAt f' (f'' y) y)
    (hcont'' : Continuous f'') {M : ℝ} (hM : ∀ y, |f'' y| ≤ M)
    (hf_bdd : ∃ B, ∀ y, |f y| ≤ B) (x : ℝ) :
    |P[fun ω ↦ TauCeti.finiteKernelDensityEstimator K h (fun i ↦ X i ω) x] - f x| ≤
      (1 / 2) * kernelSecondMoment K * M * h ^ 2 := by
  obtain ⟨B, hfB⟩ := hf_bdd
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hfB 0)
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)
  have hK_int_nu : Integrable (fun u ↦ K ((x - u) / h)) ν :=
    finiteKDE_integrable_kernel_nu hh hf hK_meas hK_int hfB
  have hmean := (finiteKDE_expectation_eq_conv hn hh X hX_meas hX_law hf hK_meas x hK_int_nu).2
  rw [hmean]
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun y ↦ (hf' y).continuousAt
  have hf_meas : Measurable f := hf_cont.measurable
  have htaylor (z : ℝ) : |f (x - h * z) - f x + h * z * f' x| ≤ (1 / 2) * h ^ 2 * z ^ 2 * M := by
    set δ : ℝ := -(h * z)
    let F : ℝ → ℝ := fun s ↦ f (x + s * δ) + (1 - s) * δ * f' (x + s * δ)
    have hF_deriv (s : ℝ) : HasDerivAt F ((1 - s) * δ ^ 2 * f'' (x + s * δ)) s := by
      have harg : HasDerivAt (fun s ↦ x + s * δ) δ s := by
        convert ((hasDerivAt_id s).mul_const δ).const_add x using 1
        · ext u; simp only [id]
        · ring
      have hf1 : HasDerivAt (fun s ↦ f (x + s * δ)) (f' (x + s * δ) * δ) s :=
        (hf' (x + s * δ)).comp s harg
      have hf2 : HasDerivAt (fun s ↦ f' (x + s * δ)) (f'' (x + s * δ) * δ) s :=
        (hf'' (x + s * δ)).comp s harg
      have h1s : HasDerivAt (fun s ↦ (1 - s) * δ) (-δ) s := by
        convert (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).mul_const δ) using 1
        · ext u; simp
        · ring
      have hprod := h1s.mul hf2
      have hsum := hf1.add hprod
      convert hsum using 1
      ring
    have hF_cont : Continuous (fun s ↦ (1 - s) * δ ^ 2 * f'' (x + s * δ)) :=
      ((continuous_const.sub continuous_id).mul continuous_const).mul
        (hcont''.comp (continuous_const.add (continuous_id.mul continuous_const)))
    have hftc : F 1 - F 0 = ∫ s in (0 : ℝ)..1, (1 - s) * δ ^ 2 * f'' (x + s * δ) :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hF_deriv s)
        (hF_cont.intervalIntegrable 0 1)).symm
    have hF_eq : F 1 - F 0 = f (x - h * z) - f x + h * z * f' x := by
      simp only [F, sub_self, zero_mul, add_zero, one_mul, sub_zero, δ]
      rw [show x + -(h * z) = x - h * z by ring]
      ring
    rw [← hF_eq, hftc]
    have hle :
        ∫ s in (0 : ℝ)..1, |(1 - s) * δ ^ 2 * f'' (x + s * δ)| ≤
          ∫ s in (0 : ℝ)..1, (1 - s) * δ ^ 2 * M := by
      refine intervalIntegral.integral_mono_on zero_le_one (hF_cont.abs.intervalIntegrable 0 1)
        (Continuous.intervalIntegrable (by fun_prop) 0 1) fun s hs ↦ ?_
      have h1s_nn : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
      rw [abs_mul, abs_mul, abs_of_nonneg h1s_nn, abs_sq]
      exact mul_le_mul_of_nonneg_left (hM (x + s * δ)) (mul_nonneg h1s_nn (sq_nonneg δ))
    have h_int_rhs : ∫ s in (0 : ℝ)..1, (1 - s) * δ ^ 2 * M = (1 / 2) * h ^ 2 * z ^ 2 * M := by
      have h_lin :
          ∫ s in (0 : ℝ)..1, (1 - s) * δ ^ 2 * M = (δ ^ 2 * M) * ∫ s in (0 : ℝ)..1, (1 - s) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        ring
      have h_one_sub : ∫ s in (0 : ℝ)..1, (1 - s) = (1 : ℝ) / 2 := by
        have h_sub_id :
            ∫ s in (0 : ℝ)..1, (1 - s) = (∫ _s in (0 : ℝ)..1, (1 : ℝ)) - ∫ s in (0 : ℝ)..1, s :=
          intervalIntegral.integral_sub intervalIntegrable_const
            (continuous_id.intervalIntegrable 0 1)
        rw [h_sub_id, intervalIntegral.integral_const, integral_id, smul_eq_mul]
        norm_num
      rw [h_lin, h_one_sub]
      simp only [δ]
      ring
    calc |∫ s in (0 : ℝ)..1, (1 - s) * δ ^ 2 * f'' (x + s * δ)|
        ≤ ∫ s in (0 : ℝ)..1, |(1 - s) * δ ^ 2 * f'' (x + s * δ)| :=
          intervalIntegral.abs_integral_le_integral_abs zero_le_one
      _ ≤ ∫ s in (0 : ℝ)..1, (1 - s) * δ ^ 2 * M := hle
      _ = (1 / 2) * h ^ 2 * z ^ 2 * M := h_int_rhs
  have hint_prod : Integrable (fun z ↦ K z * f (x - h * z)) volume := by
    have hmeas : AEStronglyMeasurable (fun z ↦ K z * f (x - h * z)) volume :=
      (hK_meas.mul (hf_meas.comp (measurable_const.sub (measurable_const.mul measurable_id)))
        ).aestronglyMeasurable
    refine (hK_int.const_mul B).mono' hmeas (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nonneg z), mul_comm B]
    exact mul_le_mul_of_nonneg_left (hfB (x - h * z)) (hK_nonneg z)
  have hint_const : Integrable (fun z ↦ K z * f x) volume := hK_int.mul_const (f x)
  have hint_lin : Integrable (fun z ↦ K z * (h * z * f' x)) volume := by
    have : (fun z ↦ K z * (h * z * f' x)) = fun z ↦ (h * f' x) * (z * K z) := by
      ext z; ring
    rw [this]
    exact hK_first.const_mul (h * f' x)
  have hdiff_eq :
      (∫ z, K z * f (x - h * z)) - f x =
        ∫ z, K z * (f (x - h * z) - f x + h * z * f' x) := by
    have h_fub :
        (∫ z, K z * f (x - h * z)) - f x =
          ((∫ z, K z * f (x - h * z)) - ∫ z, K z * f x) + ∫ z, K z * (h * z * f' x) := by
      have h1 : ∫ z, K z * f x = f x := by
        rw [integral_mul_const, hK1, one_mul]
      have h2 : ∫ z, K z * (h * z * f' x) = 0 := by
        have h_rw : (fun z ↦ K z * (h * z * f' x)) = fun z ↦ (h * f' x) * (z * K z) := by
          ext z; ring
        rw [h_rw, integral_const_mul, hK_symm, mul_zero]
      rw [h1, h2, add_zero]
    have hsub_int :
        (∫ z, K z * f (x - h * z)) - ∫ z, K z * f x =
          ∫ z, (K z * f (x - h * z) - K z * f x) :=
      (integral_sub hint_prod hint_const).symm
    have hadd_int :
        (∫ z, (K z * f (x - h * z) - K z * f x)) + ∫ z, K z * (h * z * f' x) =
          ∫ z, ((K z * f (x - h * z) - K z * f x) + K z * (h * z * f' x)) :=
      (integral_add (hint_prod.sub hint_const) hint_lin).symm
    rw [h_fub, hsub_int, hadd_int]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only
    ring
  rw [hdiff_eq]
  have hint_abs : Integrable (fun z ↦ K z * |f (x - h * z) - f x + h * z * f' x|) volume := by
    have h_diff_meas : Measurable (fun z ↦ f (x - h * z) - f x + h * z * f' x) :=
      ((hf_cont.comp (by fun_prop)).measurable.sub measurable_const).add (by fun_prop)
    have hmeas : AEStronglyMeasurable (fun z ↦ K z * |f (x - h * z) - f x + h * z * f' x|) volume :=
      (hK_meas.mul (continuous_abs.measurable.comp h_diff_meas)).aestronglyMeasurable
    have hmaj : Integrable (fun z ↦ (1 / 2) * h ^ 2 * M * (z ^ 2 * K z)) volume :=
      hK_second.const_mul ((1 / 2) * h ^ 2 * M)
    refine hmaj.mono' hmeas (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hK_nonneg z) (abs_nonneg _))]
    calc K z * |f (x - h * z) - f x + h * z * f' x|
        ≤ K z * ((1 / 2) * h ^ 2 * z ^ 2 * M) :=
          mul_le_mul_of_nonneg_left (htaylor z) (hK_nonneg z)
      _ = (1 / 2) * h ^ 2 * M * (z ^ 2 * K z) := by ring
  have hbound :
      ∫ z, K z * |f (x - h * z) - f x + h * z * f' x| ≤
        ∫ z, (1 / 2) * h ^ 2 * M * (z ^ 2 * K z) := by
    refine integral_mono hint_abs (hK_second.const_mul _) fun z ↦ ?_
    calc K z * |f (x - h * z) - f x + h * z * f' x|
        ≤ K z * ((1 / 2) * h ^ 2 * z ^ 2 * M) :=
          mul_le_mul_of_nonneg_left (htaylor z) (hK_nonneg z)
      _ = (1 / 2) * h ^ 2 * M * (z ^ 2 * K z) := by ring
  calc |∫ z, K z * (f (x - h * z) - f x + h * z * f' x)|
      ≤ ∫ z, |K z * (f (x - h * z) - f x + h * z * f' x)| := abs_integral_le_integral_abs
    _ = ∫ z, K z * |f (x - h * z) - f x + h * z * f' x| := by
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        dsimp only
        rw [abs_mul, abs_of_nonneg (hK_nonneg z)]
    _ ≤ ∫ z, (1 / 2) * h ^ 2 * M * (z ^ 2 * K z) := hbound
    _ = (1 / 2) * kernelSecondMoment K * M * h ^ 2 := by
        rw [integral_const_mul, ← kernelSecondMoment]
        ring

private lemma finiteKDE_variance_le_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ν : Measure ℝ} {f K : ℝ → ℝ} {n : ℕ} (hn : 0 < n) {h : ℝ}
    (hh : 0 < h) (X : Fin n → Ω → ℝ) (hX_meas : ∀ i, Measurable (X i))
    (hX_law : ∀ i, P.map (X i) = ν) (hX_indep : iIndepFun X P)
    (hf : TauCeti.HasDensity ν volume f) (hK_meas : Measurable K)
    (hK_L2 : Integrable (fun u ↦ K u ^ 2) volume) {B : ℝ} (hf_bdd : ∀ u, |f u| ≤ B) (x : ℝ) :
    Var[fun ω ↦ TauCeti.finiteKernelDensityEstimator K h (fun i ↦ X i ω) x; P] ≤
      ((n : ℝ) * h)⁻¹ * ∫ z, K z ^ 2 * f (x - h * z) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  let k_fn : ℝ → ℝ := fun u ↦ K ((x - u) / h)
  have hk_meas : Measurable k_fn :=
    hK_meas.comp ((measurable_const.sub measurable_id).div_const h)
  have hK2_int_nu : Integrable (fun u ↦ k_fn u ^ 2) ν :=
    finiteKDE_integrable_kernel_nu hh hf (hK_meas.pow_const 2) hK_L2 hf_bdd
  have hmem_i (i : Fin n) : MemLp (fun ω ↦ k_fn (X i ω)) 2 P := by
    change MemLp (k_fn ∘ X i) 2 P
    rw [← memLp_map_measure_iff hk_meas.aestronglyMeasurable (hX_meas i).aemeasurable, hX_law i,
      memLp_two_iff_integrable_sq hk_meas.aestronglyMeasurable]
    exact hK2_int_nu
  have h_decomp :
      (fun ω ↦ TauCeti.finiteKernelDensityEstimator K h (fun i ↦ X i ω) x) =
        fun ω ↦ ((n : ℝ) * h)⁻¹ * ∑ i : Fin n, k_fn (X i ω) := by
    ext ω
    rw [TauCeti.finiteKernelDensityEstimator_eq_mul_sum, Fintype.card_fin]
  have hindep_K : iIndepFun (fun i ω ↦ k_fn (X i ω)) P :=
    hX_indep.comp (fun _ ↦ k_fn) (fun _ ↦ hk_meas)
  have hvar_sum :
      Var[∑ i : Fin n, fun ω ↦ k_fn (X i ω); P] =
        ∑ i : Fin n, Var[fun ω ↦ k_fn (X i ω); P] :=
    Ch03.variance_finset_sum_of_indep (fun _ _ _ _ hij ↦ hindep_K.indepFun hij)
      (fun i _ ↦ hmem_i i)
  have hsum_fn :
      (fun ω ↦ ∑ i : Fin n, k_fn (X i ω)) = ∑ i : Fin n, fun ω ↦ k_fn (X i ω) := by
    ext ω; simp
  have hvar_i (i : Fin n) :
      Var[fun ω ↦ k_fn (X i ω); P] ≤ ∫ u, K ((x - u) / h) ^ 2 * f u := by
    have h_v : Var[fun ω ↦ k_fn (X i ω); P] =
        P[fun ω ↦ k_fn (X i ω) ^ 2] - (P[fun ω ↦ k_fn (X i ω)]) ^ 2 :=
      variance_eq_sub (hmem_i i)
    have h_sq_ge : 0 ≤ (P[fun ω ↦ k_fn (X i ω)]) ^ 2 := sq_nonneg _
    have h_e2 : P[fun ω ↦ k_fn (X i ω) ^ 2] = ∫ u, K ((x - u) / h) ^ 2 * f u := by
      let k2_fn : ℝ → ℝ := fun u ↦ k_fn u ^ 2
      have hk2_meas : Measurable k2_fn := hk_meas.pow_const 2
      rw [← integral_map (hX_meas i).aemeasurable hk2_meas.aestronglyMeasurable, hX_law i]
      exact hf.integral_mul_eq k2_fn
    linarith
  have hsubst :
      ∫ u, K ((x - u) / h) ^ 2 * f u = h * ∫ z, K z ^ 2 * f (x - h * z) := by
    have h1 :
        ∫ u, K ((x - u) / h) ^ 2 * f u = ∫ v, K (v / h) ^ 2 * f (x - v) := by
      rw [← integral_sub_left_eq_self (fun u ↦ K ((x - u) / h) ^ 2 * f u) volume x]
      refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
      dsimp only
      rw [sub_sub_cancel]
    rw [h1]
    have hc := Measure.integral_comp_mul_left (fun v ↦ K (v / h) ^ 2 * f (x - v)) h
    simp only [smul_eq_mul, abs_of_pos (inv_pos.mpr hh)] at hc
    have hc' : h * ∫ z, K z ^ 2 * f (x - h * z) = ∫ v, K (v / h) ^ 2 * f (x - v) := by
      have : (∫ z, K (h * z / h) ^ 2 * f (x - h * z)) = ∫ z, K z ^ 2 * f (x - h * z) := by
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        dsimp only
        rw [mul_div_cancel_left₀ z hh.ne']
      rw [this] at hc
      rw [hc]
      field_simp [hh.ne']
    exact hc'.symm
  rw [h_decomp, variance_const_mul, hsum_fn, hvar_sum]
  calc (((n : ℝ) * h)⁻¹) ^ 2 * ∑ i : Fin n, Var[fun ω ↦ k_fn (X i ω); P]
      ≤ (((n : ℝ) * h)⁻¹) ^ 2 * ∑ _i : Fin n, ∫ u, K ((x - u) / h) ^ 2 * f u := by
        gcongr with i
        exact hvar_i i
    _ = (((n : ℝ) * h)⁻¹) ^ 2 * ((n : ℝ) * (h * ∫ z, K z ^ 2 * f (x - h * z))) := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hsubst]
    _ = ((n : ℝ) * h)⁻¹ * ∫ z, K z ^ 2 * f (x - h * z) := by
        field_simp [hn_ne, hh.ne']

/-- **Pointwise KDE Variance Bound** (Wasserman, Theorem 20.14):
If `‖f‖_∞ ≤ B` and `K ∈ L²`, then `Var(f̂_h(x)) ≤ B R(K) / (n h)`. -/
theorem kde_variance_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure ℝ} {f K : ℝ → ℝ} {n : ℕ} (hn : 0 < n) {h : ℝ} (hh : 0 < h)
    (X : Fin n → Ω → ℝ) (hX_meas : ∀ i, Measurable (X i)) (hX_law : ∀ i, P.map (X i) = ν)
    (hX_indep : iIndepFun X P) (hf : TauCeti.HasDensity ν volume f)
    (hK_meas : Measurable K) (hK_L2 : Integrable (fun u ↦ K u ^ 2) volume)
    {B : ℝ} (hf_bdd : ∀ u, |f u| ≤ B) (x : ℝ) :
    Var[fun ω ↦ TauCeti.finiteKernelDensityEstimator K h (fun i ↦ X i ω) x; P] ≤
      B * kernelL2NormSq K / ((n : ℝ) * h) := by
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hf_bdd 0)
  have h_le := finiteKDE_variance_le_integral hn hh X hX_meas hX_law hX_indep hf hK_meas hK_L2
    hf_bdd x
  have hint_prod : Integrable (fun z ↦ K z ^ 2 * f (x - h * z)) volume := by
    have hf_cont_meas : AEStronglyMeasurable (fun z ↦ K z ^ 2 * f (x - h * z)) volume :=
      ((hK_meas.pow_const 2).mul
        (hf.measurable.comp (measurable_const.sub (measurable_const.mul measurable_id)))
        ).aestronglyMeasurable
    refine (hK_L2.const_mul B).mono' hf_cont_meas (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_sq, mul_comm B]
    exact mul_le_mul_of_nonneg_left (hf_bdd (x - h * z)) (sq_nonneg _)
  have hint_mono : ∫ z, K z ^ 2 * f (x - h * z) ≤ ∫ z, K z ^ 2 * B := by
    refine integral_mono hint_prod (hK_L2.mul_const B) fun z ↦ ?_
    exact mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (hf_bdd (x - h * z))) (sq_nonneg _)
  rw [integral_mul_const] at hint_mono
  calc Var[fun ω ↦ TauCeti.finiteKernelDensityEstimator K h (fun i ↦ X i ω) x; P]
      ≤ ((n : ℝ) * h)⁻¹ * ∫ z, K z ^ 2 * f (x - h * z) := h_le
    _ ≤ ((n : ℝ) * h)⁻¹ * (kernelL2NormSq K * B) :=
        mul_le_mul_of_nonneg_left hint_mono
          (inv_nonneg.mpr (mul_pos (Nat.cast_pos.mpr hn) hh).le)
    _ = B * kernelL2NormSq K / ((n : ℝ) * h) := by ring

/-- **Integrated KDE Variance Bound** (Wasserman, Theorem 20.14):
If `ν` has bounded density `f` wrt Lebesgue measure and `K ∈ L²`, then
`∫ x, Var(f̂_h(x)) dx ≤ R(K) / (n h)`. -/
theorem kde_integrated_variance_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ν : Measure ℝ} {f K : ℝ → ℝ} {n : ℕ} (hn : 0 < n) {h : ℝ}
    (hh : 0 < h) (X : Fin n → Ω → ℝ) (hX_meas : ∀ i, Measurable (X i))
    (hX_law : ∀ i, P.map (X i) = ν) (hX_indep : iIndepFun X P)
    (hf : TauCeti.HasDensity ν volume f) (hK_meas : Measurable K)
    (hK_L2 : Integrable (fun u ↦ K u ^ 2) volume) {B : ℝ} (hf_bdd : ∀ u, |f u| ≤ B) :
    ∫ x, Var[fun ω ↦ TauCeti.finiteKernelDensityEstimator K h (fun i ↦ X i ω) x; P] ≤
      kernelL2NormSq K / ((n : ℝ) * h) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hprob_nu : IsProbabilityMeasure ν := by
    have hmap : IsProbabilityMeasure (P.map (X ⟨0, hn⟩)) := inferInstance
    rwa [hX_law ⟨0, hn⟩] at hmap
  have hf_int : Integrable f volume := hf.integrable
  have hf_one : ∫ x, f x = 1 := hf.integral_eq_one
  have hswap :
      Integrable (fun p : ℝ × ℝ ↦ K p.1 ^ 2 * f (p.2 - h * p.1)) (volume.prod volume) := by
    have hmeas' : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ K p.1 ^ 2 * f (p.2 - h * p.1))
        (volume.prod volume) :=
      (((hK_meas.pow_const 2).comp measurable_fst).mul
        (hf.measurable.comp (measurable_snd.sub (measurable_const.mul measurable_fst)))
        ).aestronglyMeasurable
    refine (integrable_prod_iff hmeas').mpr ⟨ae_of_all _ fun z ↦ ?_, ?_⟩
    · exact (hf_int.comp_sub_right (h * z)).const_mul (K z ^ 2)
    · have hnorm : (fun z ↦ ∫ x, ‖K z ^ 2 * f (x - h * z)‖) =
          fun z ↦ K z ^ 2 * ∫ x, ‖f x‖ := by
        ext z
        simp_rw [Real.norm_eq_abs, abs_mul, abs_sq]
        rw [integral_const_mul, integral_sub_right_eq_self (fun u ↦ |f u|) (h * z)]
      rw [hnorm]
      exact hK_L2.mul_const _
  have hint_g : Integrable (fun x ↦ ((n : ℝ) * h)⁻¹ * ∫ z, K z ^ 2 * f (x - h * z)) volume :=
    hswap.integral_prod_right.const_mul _
  have hswap_eq :
      (∫ x, ∫ z, K z ^ 2 * f (x - h * z)) = ∫ z, ∫ x, K z ^ 2 * f (x - h * z) :=
    (integral_integral_swap hswap).symm
  have h_rhs :
      (∫ x, ((n : ℝ) * h)⁻¹ * ∫ z, K z ^ 2 * f (x - h * z)) =
        kernelL2NormSq K / ((n : ℝ) * h) := by
    rw [integral_const_mul, hswap_eq]
    have h_inner : (∫ z, ∫ x, K z ^ 2 * f (x - h * z)) = kernelL2NormSq K := by
      have h_eq : (fun z ↦ ∫ x, K z ^ 2 * f (x - h * z)) = fun z ↦ K z ^ 2 := by
        ext z
        rw [integral_const_mul, integral_sub_right_eq_self f (h * z), hf_one, mul_one]
      rw [h_eq]
      rfl
    rw [h_inner, div_eq_inv_mul, mul_comm]
  have hY_meas :
      Measurable (fun p : ℝ × Ω ↦
        TauCeti.finiteKernelDensityEstimator K h (fun i : Fin n ↦ X i p.2) p.1) := by
    have heq :
        (fun p : ℝ × Ω ↦
          TauCeti.finiteKernelDensityEstimator K h (fun i : Fin n ↦ X i p.2) p.1) =
          fun p ↦ ((n : ℝ) * h)⁻¹ * ∑ i : Fin n, K ((p.1 - X i p.2) / h) := by
      ext p
      rw [TauCeti.finiteKernelDensityEstimator_eq_mul_sum, Fintype.card_fin]
    rw [heq]
    refine Measurable.const_mul (Finset.measurable_sum _ fun i _ ↦ ?_) _
    exact hK_meas.comp (((measurable_fst.sub ((hX_meas i).comp measurable_snd))).div_const h)
  have h_mem (x : ℝ) :
      MemLp (fun ω ↦ TauCeti.finiteKernelDensityEstimator K h (fun i ↦ X i ω) x) 2 P := by
    have heq :
        (fun ω ↦ TauCeti.finiteKernelDensityEstimator K h (fun i ↦ X i ω) x) =
          ((n : ℝ) * h)⁻¹ • ∑ i : Fin n, fun ω ↦ K ((x - X i ω) / h) := by
      ext ω
      rw [TauCeti.finiteKernelDensityEstimator_eq_mul_sum, Fintype.card_fin, Pi.smul_apply,
        Finset.sum_apply, smul_eq_mul]
    rw [heq]
    refine MemLp.const_smul (memLp_finsetSum' Finset.univ fun i _ ↦ ?_) _
    let k_fn : ℝ → ℝ := fun u ↦ K ((x - u) / h)
    have hk_meas : Measurable k_fn :=
      hK_meas.comp ((measurable_const.sub measurable_id).div_const h)
    have hK2_nu : Integrable (fun u ↦ k_fn u ^ 2) ν :=
      finiteKDE_integrable_kernel_nu hh hf (hK_meas.pow_const 2) hK_L2 hf_bdd
    change MemLp (k_fn ∘ X i) 2 P
    rw [← memLp_map_measure_iff hk_meas.aestronglyMeasurable (hX_meas i).aemeasurable, hX_law i]
    exact (memLp_two_iff_integrable_sq hk_meas.aestronglyMeasurable).mpr hK2_nu
  have hvar_eq (x : ℝ) :
      Var[fun ω ↦ TauCeti.finiteKernelDensityEstimator K h (fun i ↦ X i ω) x; P] =
        (∫ ω, (TauCeti.finiteKernelDensityEstimator K h (fun i ↦ X i ω) x) ^ 2 ∂P) -
          (∫ ω, TauCeti.finiteKernelDensityEstimator K h (fun i ↦ X i ω) x ∂P) ^ 2 :=
    variance_eq_sub (h_mem x)
  have hvar_aestr :
      AEStronglyMeasurable
        (fun x ↦ Var[fun ω ↦ TauCeti.finiteKernelDensityEstimator K h (fun i ↦ X i ω) x; P])
        volume := by
    have h_eq :
        (fun x ↦ Var[fun ω ↦ TauCeti.finiteKernelDensityEstimator K h (fun i ↦ X i ω) x; P]) =
          fun x ↦
            (∫ ω, (TauCeti.finiteKernelDensityEstimator K h (fun i ↦ X i ω) x) ^ 2 ∂P) -
              (∫ ω, TauCeti.finiteKernelDensityEstimator K h (fun i ↦ X i ω) x ∂P) ^ 2 := by
      ext x; exact hvar_eq x
    rw [h_eq]
    have h1 :
        AEStronglyMeasurable
          (fun x ↦ ∫ ω, (TauCeti.finiteKernelDensityEstimator K h (fun i ↦ X i ω) x) ^ 2 ∂P)
          volume :=
      ((hY_meas.pow_const 2).stronglyMeasurable.integral_prod_right').aestronglyMeasurable
    have h2 :
        AEStronglyMeasurable
          (fun x ↦ (∫ ω, TauCeti.finiteKernelDensityEstimator K h (fun i ↦ X i ω) x ∂P) ^ 2)
          volume :=
      (hY_meas.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable).pow 2
    exact h1.sub h2
  have hvar_int :
      Integrable
        (fun x ↦ Var[fun ω ↦ TauCeti.finiteKernelDensityEstimator K h (fun i ↦ X i ω) x; P])
        volume := by
    refine hint_g.mono' hvar_aestr (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (variance_nonneg _ P)]
    exact finiteKDE_variance_le_integral hn hh X hX_meas hX_law hX_indep hf hK_meas hK_L2 hf_bdd x
  calc ∫ x, Var[fun ω ↦ TauCeti.finiteKernelDensityEstimator K h (fun i ↦ X i ω) x; P]
      ≤ ∫ x, ((n : ℝ) * h)⁻¹ * ∫ z, K z ^ 2 * f (x - h * z) := by
        refine integral_mono hvar_int hint_g fun x ↦ ?_
        exact finiteKDE_variance_le_integral hn hh X hX_meas hX_law hX_indep hf hK_meas hK_L2
          hf_bdd x
    _ = kernelL2NormSq K / ((n : ℝ) * h) := h_rhs

/-- **Asymptotic KDE MISE Function** (Wasserman, Theorem 20.14):
`MISE_asymp(h) = c₁ h^4 + c₂ / (n h)` with `c₁ = (1/4) μ₂(K)^2 R(f'')` and `c₂ = R(K)`. -/
noncomputable def asympKDEMISE (c₁ c₂ : ℝ) (n : ℕ) (h : ℝ) : ℝ :=
  c₁ * h ^ 4 + c₂ / ((n : ℝ) * h)

/-- **Optimal KDE Bandwidth** (Wasserman, Theorem 20.14):
`h_* = (c₂ / (4 c₁ n))^(1/5)`. -/
noncomputable def kdeOptimalBandwidth (c₁ c₂ : ℝ) (n : ℕ) : ℝ :=
  (c₂ / (4 * c₁ * (n : ℝ))) ^ ((1 : ℝ) / 5)

/-- **Optimal Bandwidth and `O(n^(-4/5))` Rate for KDE MISE** (Wasserman, Theorem 20.14):
For `0 < n`, `0 < c₁`, `0 < c₂`, `h_* = (c₂ / (4 c₁ n))^(1/5)` is positive, uniquely minimizes
`h ↦ c₁ h^4 + c₂ / (n h)` over all `h > 0`, and achieves the exact `O(n^(-4/5))` rate:
`MISE_asymp(h_*) = 5 * c₁ * (c₂ / (4 c₁))^(4/5) * n^(-4/5)`. -/
theorem kde_mise_optimal_bandwidth {c₁ c₂ : ℝ} {n : ℕ} (hn : 0 < n) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    0 < kdeOptimalBandwidth c₁ c₂ n ∧
      (∀ h : ℝ, 0 < h →
        asympKDEMISE c₁ c₂ n (kdeOptimalBandwidth c₁ c₂ n) ≤ asympKDEMISE c₁ c₂ n h ∧
        (asympKDEMISE c₁ c₂ n h = asympKDEMISE c₁ c₂ n (kdeOptimalBandwidth c₁ c₂ n) ↔
          h = kdeOptimalBandwidth c₁ c₂ n)) ∧
      asympKDEMISE c₁ c₂ n (kdeOptimalBandwidth c₁ c₂ n) =
        (5 * c₁ * (c₂ / (4 * c₁)) ^ ((4 : ℝ) / 5)) * (n : ℝ) ^ (-(4 : ℝ) / 5) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set hs : ℝ := kdeOptimalBandwidth c₁ c₂ n
  have hs_pos : 0 < hs := Real.rpow_pos_of_pos (div_pos hc₂ (by positivity)) _
  have hs_fifth : hs ^ 5 = c₂ / (4 * c₁ * (n : ℝ)) := by
    have hnn : (0 : ℝ) ≤ c₂ / (4 * c₁ * (n : ℝ)) := by positivity
    calc hs ^ 5 = ((c₂ / (4 * c₁ * (n : ℝ))) ^ ((1 : ℝ) / 5)) ^ (5 : ℝ) := by norm_cast
      _ = (c₂ / (4 * c₁ * (n : ℝ))) ^ (((1 : ℝ) / 5) * 5) := (Real.rpow_mul hnn _ _).symm
      _ = c₂ / (4 * c₁ * (n : ℝ)) := by norm_num
  have hc2_n : c₂ / (n : ℝ) = 4 * c₁ * hs ^ 5 := by
    rw [hs_fifth]
    field_simp [hc₁.ne', hn_pos.ne']
  have h_diff (h : ℝ) (hh : 0 < h) :
      asympKDEMISE c₁ c₂ n h - asympKDEMISE c₁ c₂ n hs =
        c₁ * (h - hs) ^ 2 * (h ^ 3 + 2 * h ^ 2 * hs + 3 * h * hs ^ 2 + 4 * hs ^ 3) / h := by
    unfold asympKDEMISE
    rw [div_mul_eq_div_div, div_mul_eq_div_div c₂ _ hs, hc2_n]
    field_simp [hh.ne', hs_pos.ne']
    ring
  refine ⟨hs_pos, fun h hh ↦ ⟨?_, ?_⟩, ?_⟩
  · have hpos :
        0 ≤ c₁ * (h - hs) ^ 2 * (h ^ 3 + 2 * h ^ 2 * hs + 3 * h * hs ^ 2 + 4 * hs ^ 3) / h := by
      positivity
    linarith [h_diff h hh]
  · constructor
    · intro heq
      have h0 :
          c₁ * (h - hs) ^ 2 * (h ^ 3 + 2 * h ^ 2 * hs + 3 * h * hs ^ 2 + 4 * hs ^ 3) / h = 0 := by
        linarith [h_diff h hh]
      rw [div_eq_zero_iff] at h0
      rcases h0 with hmul | hzero
      · rcases mul_eq_zero.mp hmul with h1 | h2
        · rcases mul_eq_zero.mp h1 with hc | hsq
          · linarith
          · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
        · linarith [show 0 < h ^ 3 + 2 * h ^ 2 * hs + 3 * h * hs ^ 2 + 4 * hs ^ 3 by positivity]
      · linarith
    · rintro rfl; rfl
  · have hval : asympKDEMISE c₁ c₂ n hs = 5 * c₁ * hs ^ 4 := by
      unfold asympKDEMISE
      rw [div_mul_eq_div_div, hc2_n]
      field_simp [hs_pos.ne']
      ring
    have hs_pow4 : hs ^ 4 = (c₂ / (4 * c₁)) ^ ((4 : ℝ) / 5) * (n : ℝ) ^ (-(4 : ℝ) / 5) := by
      have hnn : (0 : ℝ) ≤ c₂ / (4 * c₁ * (n : ℝ)) := by positivity
      have h1 : c₂ / (4 * c₁ * (n : ℝ)) = (c₂ / (4 * c₁)) * (n : ℝ)⁻¹ := by ring
      calc hs ^ 4 = ((c₂ / (4 * c₁ * (n : ℝ))) ^ ((1 : ℝ) / 5)) ^ (4 : ℝ) := by norm_cast
        _ = (c₂ / (4 * c₁ * (n : ℝ))) ^ (((1 : ℝ) / 5) * 4) := (Real.rpow_mul hnn _ _).symm
        _ = ((c₂ / (4 * c₁)) * (n : ℝ)⁻¹) ^ ((4 : ℝ) / 5) := by rw [h1]; norm_num
        _ = (c₂ / (4 * c₁)) ^ ((4 : ℝ) / 5) * ((n : ℝ)⁻¹) ^ ((4 : ℝ) / 5) :=
            Real.mul_rpow (by positivity) (by positivity)
        _ = (c₂ / (4 * c₁)) ^ ((4 : ℝ) / 5) * (n : ℝ) ^ (-(4 : ℝ) / 5) := by
            congr 1
            rw [← Real.rpow_neg_one, ← Real.rpow_mul hn_pos.le]
            norm_num
    rw [hval, hs_pow4]
    ring

/-- Leave-one-out kernel density estimator `f̂_h^{(-i)}(t)` (Wasserman, Theorem 20.15). -/
noncomputable def kdeLOO {n : ℕ} (K : ℝ → ℝ) (h : ℝ) (x : Fin n → ℝ) (i : Fin n) (t : ℝ) : ℝ :=
  (((n : ℝ) - 1) * h)⁻¹ * ∑ j ∈ Finset.univ.erase i, K ((t - x j) / h)

/-- Kernel density leave-one-out cross-validation score
`Ĵ(h) = ∫ f̂_h(t)^2 dt - 2 n⁻¹ ∑_i f̂_h^{(-i)}(X_i)` (Wasserman, Theorem 20.15). -/
noncomputable def kdeCV {n : ℕ} (K : ℝ → ℝ) (h : ℝ) (x : Fin n → ℝ) : ℝ :=
  (∫ t, TauCeti.finiteKernelDensityEstimator K h x t ^ 2) -
    2 * (n : ℝ)⁻¹ * ∑ i : Fin n, kdeLOO K h x i (x i)

/-- **Unbiasedness of Kernel Density Cross-Validation** (Wasserman, Theorem 20.15):
For `1 < n`, `0 < h`, i.i.d. draws `X : Fin n → Ω → ℝ` from a bounded density `f`, and
measurable `K ∈ L¹ ∩ L²`, `𝔼[Ĵ(h)] = MISE(f̂_h, f) - ∫ f^2`. -/
theorem kdeCV_unbiased {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure ℝ} {f K : ℝ → ℝ} {n : ℕ} (hn : 1 < n) {h : ℝ} (hh : 0 < h)
    (X : Fin n → Ω → ℝ) (hX_meas : ∀ i, Measurable (X i)) (hX_law : ∀ i, P.map (X i) = ν)
    (hX_indep : iIndepFun X P) (hf : TauCeti.HasDensity ν volume f)
    (hK_meas : Measurable K) (hK_int : Integrable K volume)
    (hK_L2 : Integrable (fun u ↦ K u ^ 2) volume) {B : ℝ} (hf_bdd : ∀ u, |f u| ≤ B) :
    P[fun ω ↦ kdeCV K h (fun i ↦ X i ω)] =
      (mise P f (fun ω t ↦ TauCeti.finiteKernelDensityEstimator K h (fun i ↦ X i ω) t)) -
        ∫ t, f t ^ 2 := by
  have hn_pos : 0 < n := lt_trans Nat.zero_lt_one hn
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) < n := by exact_mod_cast hn
    linarith
  have hprob_nu : IsProbabilityMeasure ν := by
    have hmap : IsProbabilityMeasure (P.map (X ⟨0, hn_pos⟩)) := inferInstance
    rwa [hX_law ⟨0, hn_pos⟩] at hmap
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hf_bdd 0)
  have hf_int : Integrable f volume := hf.integrable
  have hf_sq_int : Integrable (fun t ↦ f t ^ 2) volume := by
    refine (hf_int.norm.const_mul B).mono' (hf.measurable.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_pow, sq, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hf_bdd t) (abs_nonneg _)
  let f_hat : Ω → ℝ → ℝ := fun ω t ↦ TauCeti.finiteKernelDensityEstimator K h (fun i ↦ X i ω) t
  have hf_hat_meas : Measurable (fun p : Ω × ℝ ↦ f_hat p.1 p.2) := by
    have heq : (fun p : Ω × ℝ ↦ f_hat p.1 p.2) =
        fun p ↦ ((n : ℝ) * h)⁻¹ * ∑ i : Fin n, K ((p.2 - X i p.1) / h) := by
      ext p
      simp only [f_hat, TauCeti.finiteKernelDensityEstimator_eq_mul_sum, Fintype.card_fin]
    rw [heq]
    refine Measurable.const_mul (Finset.measurable_sum _ fun i _ ↦ ?_) _
    exact hK_meas.comp ((measurable_snd.sub ((hX_meas i).comp measurable_fst)).div_const h)
  have h_sub_int (x : ℝ) : Integrable (fun u ↦ K ((u - x) / h)) volume := by
    have hm : Integrable (fun v ↦ K (v / h)) volume := by
      have hm0 := (integrable_comp_mul_left_iff K (inv_ne_zero hh.ne')).mpr hK_int
      simpa only [div_eq_inv_mul, mul_comm] using hm0
    exact hm.comp_sub_right x
  have h_sub_sq_int (x : ℝ) : Integrable (fun u ↦ K ((u - x) / h) ^ 2) volume := by
    have hm : Integrable (fun v ↦ K (v / h) ^ 2) volume := by
      have hm0 := (integrable_comp_mul_left_iff (fun u ↦ K u ^ 2) (inv_ne_zero hh.ne')).mpr hK_L2
      simpa only [div_eq_inv_mul, mul_comm] using hm0
    exact hm.comp_sub_right x
  have h_norm_k (x : ℝ) : ∫ t, ‖K ((t - x) / h)‖ = h * ∫ u, |K u| := by
    have h1 : ∫ t, |K ((t - x) / h)| = ∫ v, |K (v / h)| :=
      integral_sub_right_eq_self (fun v ↦ |K (v / h)|) x
    have hc := Measure.integral_comp_div (fun u ↦ |K u|) h
    simp only [smul_eq_mul, abs_of_pos hh] at hc
    simpa only [Real.norm_eq_abs, h1] using hc
  have h_norm_k2 (x : ℝ) : ∫ t, ‖K ((t - x) / h) ^ 2‖ = h * kernelL2NormSq K := by
    have h1 : ∫ t, K ((t - x) / h) ^ 2 = ∫ v, K (v / h) ^ 2 :=
      integral_sub_right_eq_self (fun v ↦ K (v / h) ^ 2) x
    have hc := Measure.integral_comp_div (fun u ↦ K u ^ 2) h
    simp only [smul_eq_mul, abs_of_pos hh] at hc
    have hnorm : (fun t ↦ ‖K ((t - x) / h) ^ 2‖) = fun t ↦ K ((t - x) / h) ^ 2 := by
      ext t; rw [Real.norm_eq_abs, abs_sq]
    rw [hnorm, h1, hc, kernelL2NormSq]
  have hf_hat_sq_int_prod : Integrable (fun p : Ω × ℝ ↦ f_hat p.1 p.2 ^ 2) (P.prod volume) := by
    refine (integrable_prod_iff (hf_hat_meas.pow_const 2).aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun ω ↦ ?_, ?_⟩
    · have h_pt (t : ℝ) :
          ‖f_hat ω t ^ 2‖ ≤ (n : ℝ)⁻¹ * h⁻¹ ^ 2 * ∑ i : Fin n, K ((t - X i ω) / h) ^ 2 := by
        rw [Real.norm_eq_abs, abs_sq]
        have heq : f_hat ω t = ((n : ℝ) * h)⁻¹ * ∑ i : Fin n, K ((t - X i ω) / h) := by
          simp only [f_hat, TauCeti.finiteKernelDensityEstimator_eq_mul_sum, Fintype.card_fin]
        rw [heq, mul_pow, mul_inv, mul_pow]
        have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n)))
          (f := fun i ↦ K ((t - X i ω) / h))
        rw [Finset.card_fin] at hcs
        calc ((n : ℝ)⁻¹ ^ 2 * h⁻¹ ^ 2) * (∑ i : Fin n, K ((t - X i ω) / h)) ^ 2
            ≤ ((n : ℝ)⁻¹ ^ 2 * h⁻¹ ^ 2) *
                ((n : ℝ) * ∑ i : Fin n, K ((t - X i ω) / h) ^ 2) := by gcongr
          _ = (n : ℝ)⁻¹ * h⁻¹ ^ 2 * ∑ i : Fin n, K ((t - X i ω) / h) ^ 2 := by
              field_simp [hn_ne]
      have hmaj : Integrable (fun t ↦ (n : ℝ)⁻¹ * h⁻¹ ^ 2 * ∑ i : Fin n, K ((t - X i ω) / h) ^ 2)
          volume :=
        (integrable_finsetSum _ fun i _ ↦ h_sub_sq_int (X i ω)).const_mul _
      exact hmaj.mono' ((hf_hat_meas.comp (measurable_const.prodMk measurable_id)).pow_const 2
        ).aestronglyMeasurable (ae_of_all _ h_pt)
    · have hbound (ω : Ω) : ‖∫ t, ‖f_hat ω t ^ 2‖‖ ≤ h⁻¹ * kernelL2NormSq K := by
        have h_pt (t : ℝ) :
            ‖f_hat ω t ^ 2‖ ≤ (n : ℝ)⁻¹ * h⁻¹ ^ 2 * ∑ i : Fin n, K ((t - X i ω) / h) ^ 2 := by
          rw [Real.norm_eq_abs, abs_sq]
          have heq : f_hat ω t = ((n : ℝ) * h)⁻¹ * ∑ i : Fin n, K ((t - X i ω) / h) := by
            simp only [f_hat, TauCeti.finiteKernelDensityEstimator_eq_mul_sum, Fintype.card_fin]
          rw [heq, mul_pow, mul_inv, mul_pow]
          have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n)))
            (f := fun i ↦ K ((t - X i ω) / h))
          rw [Finset.card_fin] at hcs
          calc ((n : ℝ)⁻¹ ^ 2 * h⁻¹ ^ 2) * (∑ i : Fin n, K ((t - X i ω) / h)) ^ 2
              ≤ ((n : ℝ)⁻¹ ^ 2 * h⁻¹ ^ 2) *
                  ((n : ℝ) * ∑ i : Fin n, K ((t - X i ω) / h) ^ 2) := by gcongr
            _ = (n : ℝ)⁻¹ * h⁻¹ ^ 2 * ∑ i : Fin n, K ((t - X i ω) / h) ^ 2 := by
                field_simp [hn_ne]
        have h_int_ω :
            Integrable (fun t ↦ ‖f_hat ω t ^ 2‖) volume := by
          refine ((integrable_finsetSum _ fun i _ ↦ h_sub_sq_int (X i ω)).const_mul _).mono'
            ((hf_hat_meas.comp (measurable_const.prodMk measurable_id)).pow_const 2
              ).norm.aestronglyMeasurable
            (ae_of_all _ fun t ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact h_pt t)
        have h_nonneg : 0 ≤ ∫ t, ‖f_hat ω t ^ 2‖ := integral_nonneg fun _ ↦ norm_nonneg _
        rw [Real.norm_eq_abs, abs_of_nonneg h_nonneg]
        calc ∫ t, ‖f_hat ω t ^ 2‖
            ≤ ∫ t, (n : ℝ)⁻¹ * h⁻¹ ^ 2 * ∑ i : Fin n, K ((t - X i ω) / h) ^ 2 :=
              integral_mono h_int_ω
                ((integrable_finsetSum _ fun i _ ↦ h_sub_sq_int (X i ω)).const_mul _) h_pt
          _ = (n : ℝ)⁻¹ * h⁻¹ ^ 2 * ∑ i : Fin n, ∫ t, K ((t - X i ω) / h) ^ 2 := by
              rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ h_sub_sq_int (X i ω)]
          _ = (n : ℝ)⁻¹ * h⁻¹ ^ 2 * ((n : ℝ) * (h * kernelL2NormSq K)) := by
              have h_each (i : Fin n) : ∫ t, K ((t - X i ω) / h) ^ 2 = h * kernelL2NormSq K := by
                have h := h_norm_k2 (X i ω)
                simpa only [Real.norm_eq_abs, abs_sq] using h
              simp_rw [h_each, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          _ = h⁻¹ * kernelL2NormSq K := by field_simp [hn_ne, hh.ne']
      refine (integrable_const (h⁻¹ * kernelL2NormSq K)).mono'
        (((hf_hat_meas.pow_const 2).norm.stronglyMeasurable.integral_prod_right'
          ).aestronglyMeasurable)
        (ae_of_all _ hbound)
  have hf_hat_f_int_prod :
      Integrable (fun p : Ω × ℝ ↦ f_hat p.1 p.2 * f p.2) (P.prod volume) := by
    have hmeas_m : Measurable (fun p : Ω × ℝ ↦ f_hat p.1 p.2 * f p.2) :=
      hf_hat_meas.mul (hf.measurable.comp measurable_snd)
    refine (integrable_prod_iff hmeas_m.aestronglyMeasurable).mpr ⟨ae_of_all _ fun ω ↦ ?_, ?_⟩
    · have hmaj : Integrable (fun t ↦ B * (n : ℝ)⁻¹ * h⁻¹ * ∑ i : Fin n, |K ((t - X i ω) / h)|)
          volume :=
        (integrable_finsetSum _ fun i _ ↦ (h_sub_int (X i ω)).abs).const_mul _
      refine hmaj.mono'
        ((hf_hat_meas.comp (measurable_const.prodMk measurable_id)).mul hf.measurable
          ).aestronglyMeasurable
        (ae_of_all _ fun t ↦ ?_)
      have heq : f_hat ω t = ((n : ℝ) * h)⁻¹ * ∑ i : Fin n, K ((t - X i ω) / h) := by
        simp only [f_hat, TauCeti.finiteKernelDensityEstimator_eq_mul_sum, Fintype.card_fin]
      rw [Real.norm_eq_abs, abs_mul, heq, abs_mul,
        abs_of_pos (inv_pos.mpr (mul_pos (Nat.cast_pos.mpr hn_pos) hh)), mul_inv]
      calc (n : ℝ)⁻¹ * h⁻¹ * |∑ i : Fin n, K ((t - X i ω) / h)| * |f t|
          ≤ (n : ℝ)⁻¹ * h⁻¹ * (∑ i : Fin n, |K ((t - X i ω) / h)|) * B := by
            gcongr
            · exact Finset.abs_sum_le_sum_abs _ _
            · exact hf_bdd t
        _ = B * (n : ℝ)⁻¹ * h⁻¹ * ∑ i : Fin n, |K ((t - X i ω) / h)| := by ring
    · have hbound (ω : Ω) : ‖∫ t, ‖f_hat ω t * f t‖‖ ≤ B * ∫ u, |K u| := by
        have h_nonneg : 0 ≤ ∫ t, ‖f_hat ω t * f t‖ := integral_nonneg fun _ ↦ norm_nonneg _
        rw [Real.norm_eq_abs, abs_of_nonneg h_nonneg]
        have h_pt (t : ℝ) :
            ‖f_hat ω t * f t‖ ≤ B * (n : ℝ)⁻¹ * h⁻¹ * ∑ i : Fin n, |K ((t - X i ω) / h)| := by
          have heq : f_hat ω t = ((n : ℝ) * h)⁻¹ * ∑ i : Fin n, K ((t - X i ω) / h) := by
            simp only [f_hat, TauCeti.finiteKernelDensityEstimator_eq_mul_sum, Fintype.card_fin]
          rw [Real.norm_eq_abs, abs_mul, heq, abs_mul, abs_of_pos (inv_pos.mpr (mul_pos
            (Nat.cast_pos.mpr hn_pos) hh)), mul_inv]
          calc (n : ℝ)⁻¹ * h⁻¹ * |∑ i : Fin n, K ((t - X i ω) / h)| * |f t|
              ≤ (n : ℝ)⁻¹ * h⁻¹ * (∑ i : Fin n, |K ((t - X i ω) / h)|) * B := by
                gcongr
                · exact Finset.abs_sum_le_sum_abs _ _
                · exact hf_bdd t
            _ = B * (n : ℝ)⁻¹ * h⁻¹ * ∑ i : Fin n, |K ((t - X i ω) / h)| := by ring
        have h_int_ω : Integrable (fun t ↦ ‖f_hat ω t * f t‖) volume := by
          refine ((integrable_finsetSum _ fun i _ ↦ (h_sub_int (X i ω)).abs).const_mul _).mono'
            ((hf_hat_meas.comp (measurable_const.prodMk measurable_id)).mul hf.measurable
              ).norm.aestronglyMeasurable
            (ae_of_all _ fun t ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
              exact h_pt t)
        calc ∫ t, ‖f_hat ω t * f t‖
            ≤ ∫ t, B * (n : ℝ)⁻¹ * h⁻¹ * ∑ i : Fin n, |K ((t - X i ω) / h)| :=
              integral_mono h_int_ω
                ((integrable_finsetSum _ fun i _ ↦ (h_sub_int (X i ω)).abs).const_mul _) h_pt
          _ = B * (n : ℝ)⁻¹ * h⁻¹ * ∑ i : Fin n, ∫ t, |K ((t - X i ω) / h)| := by
              rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ (h_sub_int (X i ω)).abs]
          _ = B * (n : ℝ)⁻¹ * h⁻¹ * ((n : ℝ) * (h * ∫ u, |K u|)) := by
              have h_each (i : Fin n) : ∫ t, |K ((t - X i ω) / h)| = h * ∫ u, |K u| := by
                simpa only [Real.norm_eq_abs] using h_norm_k (X i ω)
              simp_rw [h_each, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          _ = B * ∫ u, |K u| := by field_simp [hn_ne, hh.ne']
      refine (integrable_const (B * ∫ u, |K u|)).mono'
        ((hmeas_m.norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable)
        (ae_of_all _ hbound)
  have hmise_sub :
      mise P f f_hat - ∫ t, f t ^ 2 =
        P[fun ω ↦ ∫ t, f_hat ω t ^ 2] -
          2 * ∫ t, (∫ u, scaledKernel K h (t - u) * f u) * f t := by
    have h_inner_omega (ω : Ω) :
        ∫ t, (f_hat ω t - f t) ^ 2 =
          (∫ t, f_hat ω t ^ 2) - 2 * (∫ t, f_hat ω t * f t) + ∫ t, f t ^ 2 := by
      have hi1 : Integrable (fun t ↦ f_hat ω t ^ 2) volume := by
        have heq : f_hat ω = fun t ↦ ((n : ℝ) * h)⁻¹ * ∑ i : Fin n, K ((t - X i ω) / h) := by
          ext t
          simp only [f_hat, TauCeti.finiteKernelDensityEstimator_eq_mul_sum, Fintype.card_fin]
        have hmaj : Integrable (fun t ↦ (n : ℝ)⁻¹ * h⁻¹ ^ 2 * ∑ i : Fin n, K ((t - X i ω) / h) ^ 2)
            volume :=
          (integrable_finsetSum _ fun i _ ↦ h_sub_sq_int (X i ω)).const_mul _
        refine hmaj.mono' ((hf_hat_meas.comp (measurable_const.prodMk measurable_id)).pow_const 2
          ).aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
        rw [Real.norm_eq_abs, abs_sq, heq, mul_pow, mul_inv, mul_pow]
        have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n)))
          (f := fun i ↦ K ((t - X i ω) / h))
        rw [Finset.card_fin] at hcs
        calc ((n : ℝ)⁻¹ ^ 2 * h⁻¹ ^ 2) * (∑ i : Fin n, K ((t - X i ω) / h)) ^ 2
            ≤ ((n : ℝ)⁻¹ ^ 2 * h⁻¹ ^ 2) *
                ((n : ℝ) * ∑ i : Fin n, K ((t - X i ω) / h) ^ 2) := by gcongr
          _ = (n : ℝ)⁻¹ * h⁻¹ ^ 2 * ∑ i : Fin n, K ((t - X i ω) / h) ^ 2 := by
              field_simp [hn_ne]
      have hi2 : Integrable (fun t ↦ 2 * (f_hat ω t * f t)) volume := by
        have hmaj : Integrable (fun t ↦ B * (n : ℝ)⁻¹ * h⁻¹ * ∑ i : Fin n, |K ((t - X i ω) / h)|)
            volume :=
          (integrable_finsetSum _ fun i _ ↦ (h_sub_int (X i ω)).abs).const_mul _
        refine (hmaj.const_mul 2).mono'
          (((hf_hat_meas.comp (measurable_const.prodMk measurable_id)).mul hf.measurable
            ).const_mul 2).aestronglyMeasurable
          (ae_of_all _ fun t ↦ ?_)
        have heq : f_hat ω t = ((n : ℝ) * h)⁻¹ * ∑ i : Fin n, K ((t - X i ω) / h) := by
          simp only [f_hat, TauCeti.finiteKernelDensityEstimator_eq_mul_sum, Fintype.card_fin]
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos two_pos, abs_mul, heq, abs_mul,
          abs_of_pos (inv_pos.mpr (mul_pos (Nat.cast_pos.mpr hn_pos) hh)), mul_inv]
        have h1 : (n : ℝ)⁻¹ * h⁻¹ * |∑ i : Fin n, K ((t - X i ω) / h)| * |f t| ≤
            B * (n : ℝ)⁻¹ * h⁻¹ * ∑ i : Fin n, |K ((t - X i ω) / h)| := by
          calc (n : ℝ)⁻¹ * h⁻¹ * |∑ i : Fin n, K ((t - X i ω) / h)| * |f t|
              ≤ (n : ℝ)⁻¹ * h⁻¹ * (∑ i : Fin n, |K ((t - X i ω) / h)|) * B := by
                gcongr
                · exact Finset.abs_sum_le_sum_abs _ _
                · exact hf_bdd t
            _ = B * (n : ℝ)⁻¹ * h⁻¹ * ∑ i : Fin n, |K ((t - X i ω) / h)| := by ring
        exact mul_le_mul_of_nonneg_left h1 two_pos.le
      have hexp :
          ∫ t, (f_hat ω t - f t) ^ 2 =
            ∫ t, ((f_hat ω t ^ 2 - 2 * (f_hat ω t * f t)) + f t ^ 2) := by
        refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
        dsimp only
        ring
      have hsub12 :
          ∫ t, (f_hat ω t ^ 2 - 2 * (f_hat ω t * f t)) =
            (∫ t, f_hat ω t ^ 2) - ∫ t, 2 * (f_hat ω t * f t) :=
        integral_sub hi1 hi2
      have hadd123 :
          ∫ t, ((f_hat ω t ^ 2 - 2 * (f_hat ω t * f t)) + f t ^ 2) =
            (∫ t, (f_hat ω t ^ 2 - 2 * (f_hat ω t * f t))) + ∫ t, f t ^ 2 :=
        integral_add (hi1.sub hi2) hf_sq_int
      rw [hexp, hadd123, hsub12, integral_const_mul]
    have hmise_rw :
        mise P f f_hat =
          ∫ ω, ((∫ t, f_hat ω t ^ 2) - 2 * (∫ t, f_hat ω t * f t) + ∫ t, f t ^ 2) ∂P := by
      unfold mise ise
      refine integral_congr_ae (ae_of_all _ h_inner_omega)
    have h_int1 : Integrable (fun ω ↦ ∫ t, f_hat ω t ^ 2) P := hf_hat_sq_int_prod.integral_prod_left
    have h_int2 : Integrable (fun ω ↦ 2 * ∫ t, f_hat ω t * f t) P :=
      hf_hat_f_int_prod.integral_prod_left.const_mul 2
    have h_sub_o :
        (∫ ω, ((∫ t, f_hat ω t ^ 2) - 2 * (∫ t, f_hat ω t * f t)) ∂P) =
          (∫ ω, (∫ t, f_hat ω t ^ 2) ∂P) - ∫ ω, (2 * ∫ t, f_hat ω t * f t) ∂P :=
      integral_sub h_int1 h_int2
    have h_add_o :
        (∫ ω, (((∫ t, f_hat ω t ^ 2) - 2 * (∫ t, f_hat ω t * f t)) + ∫ t, f t ^ 2) ∂P) =
          (∫ ω, ((∫ t, f_hat ω t ^ 2) - 2 * (∫ t, f_hat ω t * f t)) ∂P) +
            ∫ _ω, (∫ t, f t ^ 2) ∂P :=
      integral_add (h_int1.sub h_int2) (integrable_const _)
    rw [hmise_rw, h_add_o, h_sub_o, integral_const, smul_eq_mul, probReal_univ, one_mul,
      integral_const_mul]
    have h_swap :
        (∫ ω, ∫ t, f_hat ω t * f t ∂volume ∂P) =
          ∫ t, (∫ u, scaledKernel K h (t - u) * f u) * f t := by
      rw [integral_integral_swap hf_hat_f_int_prod]
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      have hf_hat_int_t : Integrable (fun ω ↦ f_hat ω t) P := by
        let k_fn : ℝ → ℝ := fun u ↦ K ((t - u) / h)
        have hk_meas : Measurable k_fn :=
          hK_meas.comp ((measurable_const.sub measurable_id).div_const h)
        have heq : (fun ω ↦ f_hat ω t) = fun ω ↦ ((n : ℝ) * h)⁻¹ * ∑ i : Fin n, k_fn (X i ω) := by
          ext ω
          dsimp only [f_hat, k_fn]
          rw [TauCeti.finiteKernelDensityEstimator_eq_mul_sum, Fintype.card_fin]
        rw [heq]
        refine (integrable_finsetSum _ fun i _ ↦ ?_).const_mul _
        change Integrable (k_fn ∘ X i) P
        rw [← integrable_map_measure hk_meas.aestronglyMeasurable (hX_meas i).aemeasurable,
          hX_law i]
        exact finiteKDE_integrable_kernel_nu hh hf hK_meas hK_int hf_bdd
      dsimp only
      rw [integral_mul_const, (finiteKDE_expectation_eq_conv hn_pos hh X hX_meas hX_law hf hK_meas t
        (finiteKDE_integrable_kernel_nu hh hf hK_meas hK_int hf_bdd)).1]
    rw [h_swap]
    ring
  let g_pair : ℝ × ℝ → ℝ := fun p ↦ K ((p.1 - p.2) / h)
  have hg_pair_meas : Measurable g_pair :=
    hK_meas.comp ((measurable_fst.sub measurable_snd).div_const h)
  have h_pair_int : Integrable g_pair (ν.prod ν) := by
    refine (integrable_prod_iff hg_pair_meas.aestronglyMeasurable).mpr ⟨ae_of_all _ fun x ↦ ?_, ?_⟩
    · exact finiteKDE_integrable_kernel_nu hh hf hK_meas hK_int hf_bdd (t := x)
    · have hbound (x : ℝ) : ‖∫ y, ‖K ((x - y) / h)‖ ∂ν‖ ≤ B * (h * ∫ u, |K u|) := by
        have h_nonneg : 0 ≤ ∫ y, ‖K ((x - y) / h)‖ ∂ν := integral_nonneg fun _ ↦ norm_nonneg _
        rw [Real.norm_eq_abs, abs_of_nonneg h_nonneg]
        have h_eq : ∫ y, ‖K ((x - y) / h)‖ ∂ν = ∫ y, |K ((x - y) / h)| * f y := by
          simpa only [Real.norm_eq_abs] using hf.integral_mul_eq (fun y ↦ |K ((x - y) / h)|)
        have hk_vol : Integrable (fun y ↦ |K ((x - y) / h)|) volume :=
          (finiteKDE_integrable_kernel_vol hh hK_int (t := x)).abs
        have h_int_y : Integrable (fun y ↦ |K ((x - y) / h)| * f y) volume := by
          refine (hk_vol.const_mul B).mono'
            ((continuous_abs.measurable.comp
              (hK_meas.comp ((measurable_const.sub measurable_id).div_const h))).mul
              hf.measurable).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_abs, mul_comm B]
          exact mul_le_mul_of_nonneg_left (hf_bdd y) (abs_nonneg _)
        rw [h_eq]
        calc ∫ y, |K ((x - y) / h)| * f y
            ≤ ∫ y, |K ((x - y) / h)| * B :=
              integral_mono h_int_y (hk_vol.mul_const B) fun y ↦
                mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (hf_bdd y)) (abs_nonneg _)
          _ = B * (h * ∫ u, |K u|) := by
              rw [integral_mul_const, mul_comm _ B]
              congr 1
              have h1 : ∫ y, |K ((x - y) / h)| = ∫ v, |K (v / h)| := by
                rw [← integral_sub_left_eq_self (fun y ↦ |K ((x - y) / h)|) volume x]
                refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
                dsimp only
                rw [sub_sub_cancel]
              have hc := Measure.integral_comp_div (fun u ↦ |K u|) h
              simp only [smul_eq_mul, abs_of_pos hh] at hc
              rw [h1, hc]
      refine (integrable_const (B * (h * ∫ u, |K u|))).mono'
        ((hg_pair_meas.norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable)
        (ae_of_all _ hbound)
  have hloo_int (i : Fin n) :
      Integrable (fun ω ↦ kdeLOO K h (fun k ↦ X k ω) i (X i ω)) P := by
    change Integrable (fun ω ↦ (((n : ℝ) - 1) * h)⁻¹ *
      ∑ j ∈ Finset.univ.erase i, g_pair (X i ω, X j ω)) P
    refine (integrable_finsetSum _ fun j hj ↦ ?_).const_mul _
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    have hmap : P.map (fun ω ↦ (X i ω, X j ω)) = ν.prod ν := by
      rw [(hX_indep.indepFun hij).map_prod_eq_prod_map_map (hX_meas i).aemeasurable
        (hX_meas j).aemeasurable, hX_law i, hX_law j]
    change Integrable (g_pair ∘ fun ω ↦ (X i ω, X j ω)) P
    rw [← integrable_map_measure hg_pair_meas.aestronglyMeasurable
      ((hX_meas i).prodMk (hX_meas j)).aemeasurable, hmap]
    exact h_pair_int
  have hloo_mean (i : Fin n) :
      P[fun ω ↦ kdeLOO K h (fun k ↦ X k ω) i (X i ω)] =
        ∫ t, (∫ u, scaledKernel K h (t - u) * f u) * f t := by
    have h_term (j : Fin n) (hj : j ∈ Finset.univ.erase i) :
        P[fun ω ↦ g_pair (X i ω, X j ω)] = ∫ t, (∫ u, K ((t - u) / h) * f u) * f t := by
      have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      have hmap : P.map (fun ω ↦ (X i ω, X j ω)) = ν.prod ν := by
        rw [(hX_indep.indepFun hij).map_prod_eq_prod_map_map (hX_meas i).aemeasurable
          (hX_meas j).aemeasurable, hX_law i, hX_law j]
      rw [← integral_map ((hX_meas i).prodMk (hX_meas j)).aemeasurable
        hg_pair_meas.aestronglyMeasurable, hmap, integral_prod _ h_pair_int]
      have h_inner :
          (fun x ↦ ∫ y, K ((x - y) / h) ∂ν) = fun x ↦ ∫ u, K ((x - u) / h) * f u := by
        ext x
        exact hf.integral_mul_eq (fun y ↦ K ((x - y) / h))
      rw [h_inner]
      exact hf.integral_mul_eq (fun t ↦ ∫ u, K ((t - u) / h) * f u)
    have h_def :
        (fun ω ↦ kdeLOO K h (fun k ↦ X k ω) i (X i ω)) =
          fun ω ↦ (((n : ℝ) - 1) * h)⁻¹ *
            ∑ j ∈ Finset.univ.erase i, g_pair (X i ω, X j ω) := rfl
    rw [h_def, integral_const_mul, integral_finsetSum _ fun j hj ↦ ?_]
    · rw [Finset.sum_congr rfl fun j hj ↦ h_term j hj, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin, nsmul_eq_mul,
        Nat.cast_sub hn.le, Nat.cast_one]
      have hlhs :
          (((n : ℝ) - 1) * h)⁻¹ *
              (((n : ℝ) - 1) * ∫ t, (∫ u, K ((t - u) / h) * f u) * f t) =
            h⁻¹ * ∫ t, (∫ u, K ((t - u) / h) * f u) * f t := by
        field_simp [hn1_pos.ne', hh.ne']
      rw [hlhs, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      dsimp only
      rw [← mul_assoc, ← integral_const_mul]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      simp only [scaledKernel, mul_assoc]
    · have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      have hmap : P.map (fun ω ↦ (X i ω, X j ω)) = ν.prod ν := by
        rw [(hX_indep.indepFun hij).map_prod_eq_prod_map_map (hX_meas i).aemeasurable
          (hX_meas j).aemeasurable, hX_law i, hX_law j]
      change Integrable (g_pair ∘ fun ω ↦ (X i ω, X j ω)) P
      rw [← integrable_map_measure hg_pair_meas.aestronglyMeasurable
        ((hX_meas i).prodMk (hX_meas j)).aemeasurable, hmap]
      exact h_pair_int
  have hcv_rw :
      P[fun ω ↦ kdeCV K h (fun i ↦ X i ω)] =
        P[fun ω ↦ ∫ t, f_hat ω t ^ 2] -
          2 * ∫ t, (∫ u, scaledKernel K h (t - u) * f u) * f t := by
    have h_def :
        (fun ω ↦ kdeCV K h (fun i ↦ X i ω)) =
          fun ω ↦ (∫ t, f_hat ω t ^ 2) -
            2 * (n : ℝ)⁻¹ * ∑ i : Fin n, kdeLOO K h (fun k ↦ X k ω) i (X i ω) := rfl
    rw [h_def, integral_sub hf_hat_sq_int_prod.integral_prod_left
      ((integrable_finsetSum _ fun i _ ↦ hloo_int i).const_mul _),
      integral_const_mul, integral_finsetSum _ fun i _ ↦ hloo_int i]
    simp_rw [hloo_mean, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    congr 1
    field_simp [hn_ne]
  rw [hcv_rw, hmise_sub]

/-- **Deterministic Oracle Ratio Bound for Cross-Validation** (Wasserman, Theorem 20.16):
If `h_cv ∈ H` minimizes `Ĵ` over a finite nonempty grid `H`, and the relative CV and stochastic
ISE errors are bounded by `ε` and `δ` with `ε + δ < 1`, then for every `h ∈ H`:
`(1 - δ - ε) * ISE(h_cv) ≤ (1 - δ + ε) * ISE(h)` and hence
`ISE(h_cv) / inf_{h ∈ H} ISE(h) ≤ (1 - δ + ε) / (1 - δ - ε)`. -/
theorem stone_oracle_ratio_bound {H : Finset ℝ} (hH : H.Nonempty)
    {Jhat ISE MISE : ℝ → ℝ} {C ε δ : ℝ} (hε : 0 ≤ ε) (_hδ : 0 ≤ δ) (hsum : ε + δ < 1)
    {h_cv : ℝ} (hcv_mem : h_cv ∈ H) (hcv_min : ∀ h ∈ H, Jhat h_cv ≤ Jhat h)
    (_hMISE_pos : ∀ h ∈ H, 0 < MISE h) (hISE_pos : ∀ h ∈ H, 0 < ISE h)
    (hJ_err : ∀ h ∈ H, |Jhat h + C - ISE h| ≤ ε * MISE h)
    (hI_err : ∀ h ∈ H, |ISE h - MISE h| ≤ δ * MISE h) :
    ISE h_cv / H.inf' hH ISE ≤ (1 - δ + ε) / (1 - δ - ε) := by
  have h1δ_pos : 0 < 1 - δ := by linarith
  have hden_pos : 0 < 1 - δ - ε := by linarith
  have h_mise_le (h : ℝ) (hh : h ∈ H) : (1 - δ) * MISE h ≤ ISE h := by
    have habs := (abs_le.mp (hI_err h hh)).1
    linarith
  have h_key (h : ℝ) (hh : h ∈ H) : (1 - δ - ε) * ISE h_cv ≤ (1 - δ + ε) * ISE h := by
    have h1 : ISE h_cv ≤ Jhat h_cv + C + ε * MISE h_cv := by
      have habs := (abs_le.mp (hJ_err h_cv hcv_mem)).1
      linarith
    have h2 : Jhat h_cv + C ≤ Jhat h + C := by linarith [hcv_min h hh]
    have h3 : Jhat h + C ≤ ISE h + ε * MISE h := by
      have habs := (abs_le.mp (hJ_err h hh)).2
      linarith
    have h4 : (1 - δ) * MISE h_cv ≤ ISE h_cv := h_mise_le h_cv hcv_mem
    have h5 : (1 - δ) * MISE h ≤ ISE h := h_mise_le h hh
    nlinarith
  have h_ratio (h : ℝ) (hh : h ∈ H) : ISE h_cv ≤ ((1 - δ + ε) / (1 - δ - ε)) * ISE h := by
    have hk := h_key h hh
    calc ISE h_cv = (1 - δ - ε)⁻¹ * ((1 - δ - ε) * ISE h_cv) := by field_simp [hden_pos.ne']
      _ ≤ (1 - δ - ε)⁻¹ * ((1 - δ + ε) * ISE h) :=
          mul_le_mul_of_nonneg_left hk (inv_nonneg.mpr hden_pos.le)
      _ = ((1 - δ + ε) / (1 - δ - ε)) * ISE h := by ring
  obtain ⟨h_opt, hh_opt_mem, hh_opt_eq⟩ := H.exists_mem_eq_inf' hH ISE
  rw [hh_opt_eq]
  exact (div_le_iff₀ (hISE_pos h_opt hh_opt_mem)).mpr (h_ratio h_opt hh_opt_mem)

/-- **Abstract Oracle-Ratio Step for Stone's Asymptotic Optimality** (Wasserman, Theorem 20.16):
formalizes the deterministic-to-in-probability oracle-ratio reduction on finite grids `H n`.
Given that `h_cv n ω ∈ H n` minimizes `Ĵ n ω` and assuming uniform relative convergence
`sup_{h ∈ H n} |Ĵ n ω h + C - ISE n ω h| / MISE n h → 0` and
`sup_{h ∈ H n} |ISE n ω h - MISE n ω h| / MISE n h → 0` in probability, proves that
`ISE n ω (h_cv n ω) / inf_{h ∈ H n} ISE n ω h → 1` in probability. -/
theorem stone_cv_optimality {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (H : ℕ → Finset ℝ) (hH : ∀ n, (H n).Nonempty)
    (Jhat ISE : ℕ → Ω → ℝ → ℝ) (MISE : ℕ → ℝ → ℝ) (C : ℝ) (h_cv : ℕ → Ω → ℝ)
    (hcv_mem : ∀ n ω, h_cv n ω ∈ H n)
    (hcv_min : ∀ n ω, ∀ h ∈ H n, Jhat n ω (h_cv n ω) ≤ Jhat n ω h)
    (hMISE_pos : ∀ n, ∀ h ∈ H n, 0 < MISE n h)
    (hISE_pos : ∀ n ω, ∀ h ∈ H n, 0 < ISE n ω h)
    (hJ_unif : ∀ ε > 0, Tendsto
      (fun n ↦ P.real {ω | ∃ h ∈ H n, ε * MISE n h < |Jhat n ω h + C - ISE n ω h|})
      Filter.atTop (𝓝 0))
    (hI_unif : ∀ δ > 0, Tendsto
      (fun n ↦ P.real {ω | ∃ h ∈ H n, δ * MISE n h < |ISE n ω h - MISE n h|})
      Filter.atTop (𝓝 0)) :
    ∀ η > 0, Tendsto
      (fun n ↦ P.real {ω | η < |ISE n ω (h_cv n ω) / (H n).inf' (hH n) (ISE n ω) - 1|})
      Filter.atTop (𝓝 0) := by
  intro η hη
  have hη1 : 0 < min η (1 / 2) := lt_min hη (by norm_num)
  set τ : ℝ := min η (1 / 2)
  set ε : ℝ := τ / (4 + 2 * τ)
  have hε_pos : 0 < ε := div_pos hη1 (by linarith)
  have hsum : ε + ε < 1 := by
    have hτ1 : τ ≤ 1 / 2 := min_le_right _ _
    have h4 : 0 < 4 + 2 * τ := by linarith
    rw [← two_mul]
    calc 2 * (τ / (4 + 2 * τ)) = (2 * τ) / (4 + 2 * τ) := by ring
      _ < 1 := (div_lt_one h4).mpr (by linarith)
  have hbound_eta : (1 - ε + ε) / (1 - ε - ε) - 1 ≤ η := by
    have hden_pos : 0 < 1 - 2 * ε := by linarith
    have hτ_le : τ ≤ η := min_le_left _ _
    have h_eq : (1 - ε + ε) / (1 - ε - ε) - 1 = 2 * ε / (1 - 2 * ε) := by
      have h1 : 1 - ε + ε = 1 := by ring
      have h2 : 1 - ε - ε = 1 - 2 * ε := by ring
      rw [h1, h2]
      field_simp [hden_pos.ne']
      ring
    have h_val : 2 * ε / (1 - 2 * ε) = τ / 2 := by
      have h4 : 4 + 2 * τ ≠ 0 := by linarith
      simp only [ε]
      field_simp [h4]
      ring
    rw [h_eq, h_val]
    linarith
  have h_sub (n : ℕ) :
      {ω | η < |ISE n ω (h_cv n ω) / (H n).inf' (hH n) (ISE n ω) - 1|} ⊆
        {ω | ∃ h ∈ H n, ε * MISE n h < |Jhat n ω h + C - ISE n ω h|} ∪
          {ω | ∃ h ∈ H n, ε * MISE n h < |ISE n ω h - MISE n h|} := by
    intro ω hω
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    have hJ : ∀ h ∈ H n, |Jhat n ω h + C - ISE n ω h| ≤ ε * MISE n h := by
      intro h hh
      by_contra hgt
      exact hnot.1 ⟨h, hh, lt_of_not_ge hgt⟩
    have hI : ∀ h ∈ H n, |ISE n ω h - MISE n h| ≤ ε * MISE n h := by
      intro h hh
      by_contra hgt
      exact hnot.2 ⟨h, hh, lt_of_not_ge hgt⟩
    have hratio := stone_oracle_ratio_bound (hH n) hε_pos.le hε_pos.le hsum (hcv_mem n ω)
      (hcv_min n ω) (hMISE_pos n) (hISE_pos n ω) hJ hI
    have hinf_ge : (H n).inf' (hH n) (ISE n ω) ≤ ISE n ω (h_cv n ω) :=
      Finset.inf'_le (ISE n ω) (hcv_mem n ω)
    have hinf_pos : 0 < (H n).inf' (hH n) (ISE n ω) := by
      obtain ⟨h_opt, hh_mem, hh_eq⟩ := (H n).exists_mem_eq_inf' (hH n) (ISE n ω)
      rw [hh_eq]
      exact hISE_pos n ω h_opt hh_mem
    have hge1 : 1 ≤ ISE n ω (h_cv n ω) / (H n).inf' (hH n) (ISE n ω) :=
      (one_le_div hinf_pos).mpr hinf_ge
    rw [Set.mem_ofPred_eq, abs_of_nonneg (sub_nonneg.mpr hge1)] at hω
    linarith
  have hle_sum (n : ℕ) :
      P.real {ω | η < |ISE n ω (h_cv n ω) / (H n).inf' (hH n) (ISE n ω) - 1|} ≤
        P.real {ω | ∃ h ∈ H n, ε * MISE n h < |Jhat n ω h + C - ISE n ω h|} +
          P.real {ω | ∃ h ∈ H n, ε * MISE n h < |ISE n ω h - MISE n h|} :=
    (measureReal_mono (h_sub n)).trans (measureReal_union_le _ _)
  have hlim_sum : Tendsto
      (fun n ↦
        P.real {ω | ∃ h ∈ H n, ε * MISE n h < |Jhat n ω h + C - ISE n ω h|} +
          P.real {ω | ∃ h ∈ H n, ε * MISE n h < |ISE n ω h - MISE n h|})
      Filter.atTop (𝓝 0) := by
    simpa only [add_zero] using (hJ_unif ε hε_pos).add (hI_unif ε hε_pos)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_sum
    (fun _ ↦ measureReal_nonneg) hle_sum

end KernelDensityEstimation

section NadarayaWatsonRegression

/-- Nadaraya–Watson smoothing weights `l_i(t) = K((t - x_i) / h) / ∑_j K((t - x_j) / h)`
(Wasserman, Definition 20.20). -/
noncomputable def nwWeight {n : ℕ} (K : ℝ → ℝ) (h : ℝ) (x : Fin n → ℝ) (t : ℝ)
    (i : Fin n) : ℝ :=
  K ((t - x i) / h) / ∑ j : Fin n, K ((t - x j) / h)

/-- General linear smoother `r̂(t) = ∑_i l_i y_i` (Wasserman, §20.4). -/
noncomputable def linearSmoother {n : ℕ} (l : Fin n → ℝ) (y : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, l i * y i

/-- Nadaraya–Watson kernel regression estimator
`r̂(t) = (∑_i K((t - x_i) / h) y_i) / ∑_j K((t - x_j) / h)` (Wasserman, Definition 20.20). -/
noncomputable def nadarayaWatson {n : ℕ} (K : ℝ → ℝ) (h : ℝ) (x y : Fin n → ℝ)
    (t : ℝ) : ℝ :=
  (∑ i : Fin n, K ((t - x i) / h) * y i) / ∑ j : Fin n, K ((t - x j) / h)

/-- Nadaraya–Watson is a linear smoother with weights `nwWeight K h x t`. -/
theorem nadarayaWatson_eq_linearSmoother {n : ℕ} (K : ℝ → ℝ) (h : ℝ) (x y : Fin n → ℝ)
    (t : ℝ) :
    nadarayaWatson K h x y t = linearSmoother (nwWeight K h x t) y := by
  unfold nadarayaWatson linearSmoother nwWeight
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Nadaraya–Watson weights are nonnegative when `K ≥ 0`. -/
theorem nwWeight_nonneg {n : ℕ} (K : ℝ → ℝ) (hK : ∀ u, 0 ≤ K u) (h : ℝ) (x : Fin n → ℝ)
    (t : ℝ) (i : Fin n) : 0 ≤ nwWeight K h x t i :=
  div_nonneg (hK _) (Finset.sum_nonneg fun _j _ ↦ hK _)

/-- Nadaraya–Watson weights sum to `1` whenever the kernel denominator is nonzero. -/
theorem sum_nwWeight_eq_one {n : ℕ} {K : ℝ → ℝ} {h : ℝ} {x : Fin n → ℝ} {t : ℝ}
    (hden : ∑ j : Fin n, K ((t - x j) / h) ≠ 0) :
    ∑ i : Fin n, nwWeight K h x t i = 1 := by
  unfold nwWeight
  rw [← Finset.sum_div, div_self hden]

/-- **Mean, Variance, and MSE of Linear Smoothers** (Wasserman, Theorem 20.21):
Under fixed covariates `x` and regression observations `Y_i = r(x_i) + ε_i` with independent
zero-mean finite-variance errors `ε_i`:
1. `𝔼[r̂(t)] = ∑_i l_i r(x_i)`
2. `Var(r̂(t)) = ∑_i l_i^2 Var(ε_i)`
3. `MSE(r̂(t), r(t)) = (∑_i l_i r(x_i) - r(t))^2 + ∑_i l_i^2 Var(ε_i)`. -/
theorem mse_linearSmoother {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (l : Fin n → ℝ) (r : ℝ → ℝ) (x : Fin n → ℝ)
    (ε : Fin n → Ω → ℝ) (hε_mem : ∀ i, MemLp (ε i) 2 P) (hε_indep : iIndepFun ε P)
    (hε_mean : ∀ i, P[ε i] = 0) (r_t : ℝ) :
    P[fun ω ↦ linearSmoother l (fun i ↦ r (x i) + ε i ω)] = ∑ i : Fin n, l i * r (x i) ∧
      Var[fun ω ↦ linearSmoother l (fun i ↦ r (x i) + ε i ω); P] =
        ∑ i : Fin n, l i ^ 2 * Var[ε i; P] ∧
      Ch06.mse P (fun ω ↦ linearSmoother l (fun i ↦ r (x i) + ε i ω)) r_t =
        (∑ i : Fin n, l i * r (x i) - r_t) ^ 2 + ∑ i : Fin n, l i ^ 2 * Var[ε i; P] := by
  let Y : Fin n → Ω → ℝ := fun i ω ↦ r (x i) + ε i ω
  have hε_int (i : Fin n) : Integrable (ε i) P := (hε_mem i).integrable one_le_two
  have hY_mem (i : Fin n) : MemLp (Y i) 2 P := (memLp_const _).add (hε_mem i)
  have hY_int (i : Fin n) : Integrable (Y i) P := (hY_mem i).integrable one_le_two
  have hY_mean (i : Fin n) : P[Y i] = r (x i) := by
    simp only [Y]
    rw [integral_add (integrable_const _) (hε_int i), integral_const, smul_eq_mul,
      probReal_univ, one_mul, hε_mean i, add_zero]
  have hY_var (i : Fin n) : Var[Y i; P] = Var[ε i; P] :=
    variance_const_add (hε_mem i).aestronglyMeasurable (r (x i))
  have hS_eq :
      (fun ω ↦ linearSmoother l (fun i ↦ Y i ω)) = ∑ i : Fin n, fun ω ↦ l i * Y i ω := by
    ext ω
    simp [linearSmoother]
  have hS_mem : MemLp (fun ω ↦ linearSmoother l (fun i ↦ Y i ω)) 2 P := by
    rw [hS_eq]
    exact memLp_finsetSum' Finset.univ fun i _ ↦ (hY_mem i).const_mul (l i)
  have hmean :
      P[fun ω ↦ linearSmoother l (fun i ↦ Y i ω)] = ∑ i : Fin n, l i * r (x i) := by
    unfold linearSmoother
    rw [integral_finsetSum _ fun i _ ↦ (hY_int i).const_mul (l i)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_const_mul, hY_mean i]
  have hvar :
      Var[fun ω ↦ linearSmoother l (fun i ↦ Y i ω); P] = ∑ i : Fin n, l i ^ 2 * Var[ε i; P] := by
    have hmeas_i (i : Fin n) : Measurable fun y : ℝ ↦ l i * (r (x i) + y) := by fun_prop
    have hindep_lY : iIndepFun (fun i ω ↦ l i * Y i ω) P :=
      hε_indep.comp (fun i y ↦ l i * (r (x i) + y)) hmeas_i
    rw [hS_eq, Ch03.variance_finset_sum_of_indep (fun _ _ _ _ hij ↦ hindep_lY.indepFun hij)
      fun i _ ↦ (hY_mem i).const_mul (l i)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [variance_const_mul, hY_var i]
  have hmse :
      Ch06.mse P (fun ω ↦ linearSmoother l (fun i ↦ Y i ω)) r_t =
        (∑ i : Fin n, l i * r (x i) - r_t) ^ 2 + ∑ i : Fin n, l i ^ 2 * Var[ε i; P] := by
    rw [Ch06.mse_eq_bias_sq_add_variance hS_mem]
    unfold Ch06.bias
    rw [hmean, hvar]
  exact ⟨hmean, hvar, hmse⟩

/-- **MSE Decomposition for Nadaraya–Watson Kernel Regression** (Wasserman, Theorem 20.21). -/
theorem nadarayaWatson_mse {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (K : ℝ → ℝ) (h : ℝ) (r : ℝ → ℝ) (x : Fin n → ℝ) (t : ℝ)
    (ε : Fin n → Ω → ℝ) (hε_mem : ∀ i, MemLp (ε i) 2 P) (hε_indep : iIndepFun ε P)
    (hε_mean : ∀ i, P[ε i] = 0) :
    Ch06.mse P (fun ω ↦ nadarayaWatson K h x (fun i ↦ r (x i) + ε i ω) t) (r t) =
      (∑ i : Fin n, nwWeight K h x t i * r (x i) - r t) ^ 2 +
        ∑ i : Fin n, nwWeight K h x t i ^ 2 * Var[ε i; P] := by
  simp_rw [nadarayaWatson_eq_linearSmoother]
  exact (mse_linearSmoother (nwWeight K h x t) r x ε hε_mem hε_indep hε_mean (r t)).2.2

/-- **Bias Bound for Compactly Supported Nadaraya–Watson Regression**
(Wasserman, Theorem 20.21):
If `K ≥ 0` vanishes outside `[-1, 1]`, `∑_j K((t - x_j) / h) > 0`, and
`|r(x_i) - r(t)| ≤ L |x_i - t|`, then `|∑_i l_i(t) r(x_i) - r(t)| ≤ L h`. -/
theorem nadarayaWatson_bias_bound {n : ℕ} {K r : ℝ → ℝ} {h L t : ℝ} (hh : 0 < h) (hL : 0 ≤ L)
    (hK_nonneg : ∀ u, 0 ≤ K u) (hK_supp : ∀ u, 1 < |u| → K u = 0) {x : Fin n → ℝ}
    (hden : 0 < ∑ j : Fin n, K ((t - x j) / h))
    (hr_lip : ∀ i : Fin n, |r (x i) - r t| ≤ L * |x i - t|) :
    |∑ i : Fin n, nwWeight K h x t i * r (x i) - r t| ≤ L * h := by
  have hsum_w : ∑ i : Fin n, nwWeight K h x t i = 1 := sum_nwWeight_eq_one hden.ne'
  have h_eq :
      ∑ i : Fin n, nwWeight K h x t i * r (x i) - r t =
        ∑ i : Fin n, nwWeight K h x t i * (r (x i) - r t) := by
    calc ∑ i : Fin n, nwWeight K h x t i * r (x i) - r t
        = ∑ i : Fin n, nwWeight K h x t i * r (x i) -
            (∑ i : Fin n, nwWeight K h x t i) * r t := by rw [hsum_w, one_mul]
      _ = ∑ i : Fin n, nwWeight K h x t i * (r (x i) - r t) := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
  rw [h_eq]
  have hterm (i : Fin n) : nwWeight K h x t i * |r (x i) - r t| ≤ nwWeight K h x t i * (L * h) := by
    have hw_nn : 0 ≤ nwWeight K h x t i := nwWeight_nonneg K hK_nonneg h x t i
    by_cases hw0 : nwWeight K h x t i = 0
    · simp [hw0]
    · have hK_ne : K ((t - x i) / h) ≠ 0 := by
        intro h0
        apply hw0
        simp [nwWeight, h0]
      have h_in : |(t - x i) / h| ≤ 1 := by
        by_contra hgt
        exact hK_ne (hK_supp _ (lt_of_not_ge hgt))
      have h_dist : |x i - t| ≤ h := by
        rw [abs_div, abs_of_pos hh, div_le_one hh] at h_in
        rwa [abs_sub_comm]
      have h_bound : |r (x i) - r t| ≤ L * h :=
        (hr_lip i).trans (mul_le_mul_of_nonneg_left h_dist hL)
      exact mul_le_mul_of_nonneg_left h_bound hw_nn
  calc |∑ i : Fin n, nwWeight K h x t i * (r (x i) - r t)|
      ≤ ∑ i : Fin n, |nwWeight K h x t i * (r (x i) - r t)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin n, nwWeight K h x t i * |r (x i) - r t| := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (nwWeight_nonneg K hK_nonneg h x t i)]
    _ ≤ ∑ i : Fin n, nwWeight K h x t i * (L * h) := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = L * h := by rw [← Finset.sum_mul, hsum_w, one_mul]

/-- Leave-one-out linear smoother prediction at design point `x_i`
`r̂^{(-i)}(x_i) = (1 - l_i)⁻¹ ∑_{j ≠ i} l_j y_j`. -/
noncomputable def linearSmootherLOO {n : ℕ} (l : Fin n → ℝ) (y : Fin n → ℝ) (i : Fin n) : ℝ :=
  (1 - l i)⁻¹ * ∑ j ∈ Finset.univ.erase i, l j * y j

/-- Leave-one-out Nadaraya–Watson kernel regression prediction at design point `x_i`. -/
noncomputable def nadarayaWatsonLOO {n : ℕ} (K : ℝ → ℝ) (h : ℝ) (x y : Fin n → ℝ)
    (i : Fin n) : ℝ :=
  (∑ j ∈ Finset.univ.erase i, K ((x i - x j) / h) * y j) /
    ∑ j ∈ Finset.univ.erase i, K ((x i - x j) / h)

/-- **Exact Linear Smoother LOOCV Shortcut Identity** (Wasserman, Theorem 20.22):
Whenever `l i i ≠ 1` for every `i`, the leave-one-out prediction error satisfies
`∑_i (y_i - r̂^{(-i)}(x_i))^2 = ∑_i ((y_i - linearSmoother (l i) y) / (1 - l i i))^2`. -/
theorem linearSmoother_loocv_shortcut {n : ℕ} (l : Fin n → Fin n → ℝ) (y : Fin n → ℝ)
    (hl : ∀ i : Fin n, l i i ≠ 1) :
    ∑ i : Fin n, (y i - linearSmootherLOO (l i) y i) ^ 2 =
      ∑ i : Fin n, ((y i - linearSmoother (l i) y) / (1 - l i i)) ^ 2 := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1l : 1 - l i i ≠ 0 := sub_ne_zero.mpr (hl i).symm
  have hsum_split :
      linearSmoother (l i) y = l i i * y i + ∑ j ∈ Finset.univ.erase i, l i j * y j := by
    unfold linearSmoother
    exact (Finset.add_sum_erase Finset.univ (fun j ↦ l i j * y j) (Finset.mem_univ i)).symm
  have herase :
      ∑ j ∈ Finset.univ.erase i, l i j * y j = linearSmoother (l i) y - l i i * y i := by
    linarith
  have hid :
      y i - linearSmootherLOO (l i) y i = (y i - linearSmoother (l i) y) / (1 - l i i) := by
    unfold linearSmootherLOO
    rw [herase]
    field_simp [h1l]
    ring
  rw [hid]

/-- **Exact Nadaraya–Watson LOOCV Shortcut Identity** (Wasserman, Theorem 20.22):
Assuming nonzero denominators `∑_j K((x_i - x_j)/h) ≠ 0` and nondegenerate leave-one-out
denominators `∑_{j ≠ i} K((x_i - x_j)/h) ≠ 0` (equivalently `nwWeight K h x (x i) i ≠ 1`),
`∑_i (y_i - r̂^{(-i)}(x_i))^2 = ∑_i ((y_i - r̂(x_i)) / (1 - nwWeight K h x (x i) i))^2`. -/
theorem nadarayaWatson_loocv_shortcut {n : ℕ} (K : ℝ → ℝ) (h : ℝ) (x y : Fin n → ℝ)
    (hden : ∀ i : Fin n, ∑ j : Fin n, K ((x i - x j) / h) ≠ 0)
    (hden_loo : ∀ i : Fin n, ∑ j ∈ Finset.univ.erase i, K ((x i - x j) / h) ≠ 0) :
    ∑ i : Fin n, (y i - nadarayaWatsonLOO K h x y i) ^ 2 =
      ∑ i : Fin n, ((y i - nadarayaWatson K h x y (x i)) / (1 - nwWeight K h x (x i) i)) ^ 2 := by
  have hl (i : Fin n) : nwWeight K h x (x i) i ≠ 1 := by
    intro h1
    apply hden_loo i
    have hsplit :
        ∑ j : Fin n, K ((x i - x j) / h) =
          K ((x i - x i) / h) + ∑ j ∈ Finset.univ.erase i, K ((x i - x j) / h) :=
      (Finset.add_sum_erase Finset.univ (fun j ↦ K ((x i - x j) / h)) (Finset.mem_univ i)).symm
    have h_num : K ((x i - x i) / h) = ∑ j : Fin n, K ((x i - x j) / h) := by
      unfold nwWeight at h1
      exact (div_eq_one_iff_eq (hden i)).mp h1
    linarith
  have hloo_eq (i : Fin n) :
      nadarayaWatsonLOO K h x y i = linearSmootherLOO (nwWeight K h x (x i)) y i := by
    unfold nadarayaWatsonLOO linearSmootherLOO nwWeight
    have hsplit :
        ∑ j : Fin n, K ((x i - x j) / h) =
          K ((x i - x i) / h) + ∑ j ∈ Finset.univ.erase i, K ((x i - x j) / h) :=
      (Finset.add_sum_erase Finset.univ (fun j ↦ K ((x i - x j) / h)) (Finset.mem_univ i)).symm
    set S : ℝ := ∑ j : Fin n, K ((x i - x j) / h)
    set S_loo : ℝ := ∑ j ∈ Finset.univ.erase i, K ((x i - x j) / h)
    have h1l : 1 - K ((x i - x i) / h) / S = S_loo / S := by
      have hS_ne : S ≠ 0 := hden i
      have hdiff : S - K ((x i - x i) / h) = S_loo := by linarith
      rw [← hdiff]
      field_simp [hS_ne]
    have hsum_num :
        ∑ j ∈ Finset.univ.erase i, K ((x i - x j) / h) / S * y j =
          (∑ j ∈ Finset.univ.erase i, K ((x i - x j) / h) * y j) / S := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [h1l, hsum_num]
    have hS_ne : S ≠ 0 := hden i
    have hSL_ne : S_loo ≠ 0 := hden_loo i
    field_simp [hS_ne, hSL_ne]
  simp_rw [hloo_eq, nadarayaWatson_eq_linearSmoother]
  exact linearSmoother_loocv_shortcut (fun i ↦ nwWeight K h x (x i)) y hl

end NadarayaWatsonRegression

section HistogramMISEAndBandsComplete

private lemma memLp_two_of_hasDensity_continuous_supp {ν : Measure ℝ} {f : ℝ → ℝ}
    (hf : TauCeti.HasDensity ν volume f) (hf_cont : Continuous f)
    (hf_supp : ∀ t ∉ Set.Icc (0 : ℝ) 1, f t = 0) :
    MemLp f 2 volume := by
  have hsq_intOn : IntegrableOn (fun t ↦ f t ^ 2) (Set.Icc (0 : ℝ) 1) volume :=
    (hf_cont.pow 2).continuousOn.integrableOn_Icc
  have heq : (fun t ↦ f t ^ 2) = (Set.Icc (0 : ℝ) 1).indicator (fun t ↦ f t ^ 2) := by
    ext t
    by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
    · simp [ht]
    · simp [ht, hf_supp t ht]
  rw [memLp_two_iff_integrable_sq hf.measurable.aestronglyMeasurable, heq,
    integrable_indicator_iff measurableSet_Icc]
  exact hsq_intOn

/-- **Exact Variance-Excess Identity and Cauchy–Schwarz Bound** (Wasserman, Theorem 20.4):
For a probability density `f` supported on `[0, 1]` with `f ∈ L²(volume)`, `0 < n`, `0 < m`:
1. The bin probabilities sum to `1`: `∑ j, p_j = 1`.
2. `∑ j, p_j^2 / h = ∫_[0, 1] f̄_m(t)^2 dt ≤ ∫_[0, 1] f(t)^2 dt`.
3. `0 ≤ (n h)⁻¹ - ∑ j, p_j (1 - p_j) / (n h) ≤ n⁻¹ ∫_[0, 1] f(t)^2 dt`. -/
theorem histogram_variance_sub_inv_le {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {f : ℝ → ℝ} {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hf : TauCeti.HasDensity ν volume f) (hf_supp : ∀ t ∉ Set.Icc (0 : ℝ) 1, f t = 0)
    (hf_L2 : MemLp f 2 volume) :
    ∑ j : Fin m, histBinProb ν m j = 1 ∧
      (∑ j : Fin m, histBinProb ν m j ^ 2 / binWidth m =
          ∫ t in Set.Icc (0 : ℝ) 1, histMeanDensity ν m t ^ 2 ∧
        ∫ t in Set.Icc (0 : ℝ) 1, histMeanDensity ν m t ^ 2 ≤
          ∫ t in Set.Icc (0 : ℝ) 1, f t ^ 2) ∧
      (0 ≤ ((n : ℝ) * binWidth m)⁻¹ -
          ∑ j : Fin m, histBinProb ν m j * (1 - histBinProb ν m j) / ((n : ℝ) * binWidth m) ∧
        ((n : ℝ) * binWidth m)⁻¹ -
          ∑ j : Fin m, histBinProb ν m j * (1 - histBinProb ν m j) / ((n : ℝ) * binWidth m) ≤
          (n : ℝ)⁻¹ * ∫ t in Set.Icc (0 : ℝ) 1, f t ^ 2) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hh_pos : 0 < binWidth m := inv_pos.mpr hm_pos
  have hh_ne : binWidth m ≠ 0 := hh_pos.ne'
  have hdisj : Set.Pairwise (↑(Finset.univ : Finset (Fin m)) : Set (Fin m))
      (fun j k ↦ Disjoint (histBin m j) (histBin m k)) :=
    fun j _ k _ hjk ↦ pairwise_disjoint_histBin m hjk
  have hunion : (⋃ j ∈ (Finset.univ : Finset (Fin m)), histBin m j) = Set.Icc (0 : ℝ) 1 := by
    simpa only [Finset.mem_univ, Set.iUnion_true] using iUnion_histBin_eq_Icc hm
  have h_supp_ind : f = (Set.Icc (0 : ℝ) 1).indicator f := by
    ext t
    by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
    · simp [ht]
    · simp [ht, hf_supp t ht]
  have h_int_Icc : ∫ t in Set.Icc (0 : ℝ) 1, f t = 1 := by
    calc ∫ t in Set.Icc (0 : ℝ) 1, f t
        = ∫ t, (Set.Icc (0 : ℝ) 1).indicator f t := (integral_indicator measurableSet_Icc).symm
      _ = ∫ t, f t := by rw [← h_supp_ind]
      _ = 1 := hf.integral_eq_one
  have h_sum_one : ∑ j : Fin m, histBinProb ν m j = 1 := by
    have hunion_m :
        (∑ j : Fin m, ν.real (histBin m j)) =
          ν.real (⋃ j ∈ (Finset.univ : Finset (Fin m)), histBin m j) :=
      (measureReal_biUnion_finset hdisj (fun j _ ↦ measurableSet_histBin m j)).symm
    change ∑ j : Fin m, ν.real (histBin m j) = 1
    rw [hunion_m, hunion, hf.measureReal_apply measurableSet_Icc.nullMeasurableSet, h_int_Icc]
  have hmean_int (j : Fin m) :
      IntegrableOn (fun t ↦ histMeanDensity ν m t ^ 2) (histBin m j) volume := by
    have hsub : Set.EqOn (fun t ↦ histMeanDensity ν m t ^ 2)
        (fun _ ↦ (histBinProb ν m j / binWidth m) ^ 2) (histBin m j) :=
      fun t ht ↦ by dsimp only; rw [histMeanDensity_apply_of_mem ht]
    have hconst : IntegrableOn (fun _ : ℝ ↦ (histBinProb ν m j / binWidth m) ^ 2)
        (histBin m j) volume :=
      integrableOn_const (by rw [volume_histBin j]; exact ENNReal.ofReal_lt_top.ne)
    exact hconst.congr_fun (fun t ht ↦ (hsub ht).symm) (measurableSet_histBin m j)
  have hmean_sq_eq :
      ∑ j : Fin m, histBinProb ν m j ^ 2 / binWidth m =
        ∫ t in Set.Icc (0 : ℝ) 1, histMeanDensity ν m t ^ 2 := by
    rw [← hunion, integral_biUnion_finset Finset.univ (fun j _ ↦ measurableSet_histBin m j)
      hdisj (fun j _ ↦ hmean_int j)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcongr :
        ∫ t in histBin m j, histMeanDensity ν m t ^ 2 =
          ∫ _t in histBin m j, (histBinProb ν m j / binWidth m) ^ 2 :=
      setIntegral_congr_fun (measurableSet_histBin m j) fun t ht ↦ by
        rw [histMeanDensity_apply_of_mem ht]
    rw [hcongr, setIntegral_const, smul_eq_mul, volume_real_histBin j]
    field_simp [hh_ne]
  have hf_int : Integrable f volume := hf.integrable
  have hf2_int : Integrable (fun t ↦ f t ^ 2) volume := by
    simpa [pow_two] using hf_L2.integrable_sq
  have hbin_cs (j : Fin m) :
      histBinProb ν m j ^ 2 / binWidth m ≤ ∫ t in histBin m j, f t ^ 2 := by
    set c : ℝ := histBinProb ν m j / binWidth m
    have hc_int : IntegrableOn (fun _ : ℝ ↦ c) (histBin m j) volume :=
      integrableOn_const (by rw [volume_histBin j]; exact ENNReal.ofReal_lt_top.ne)
    have hc2_int : IntegrableOn (fun _ : ℝ ↦ c ^ 2) (histBin m j) volume :=
      integrableOn_const (by rw [volume_histBin j]; exact ENNReal.ofReal_lt_top.ne)
    have hf_on : IntegrableOn f (histBin m j) volume := hf_int.integrableOn
    have hf2_on : IntegrableOn (fun t ↦ f t ^ 2) (histBin m j) volume := hf2_int.integrableOn
    have hsq_nonneg : 0 ≤ ∫ t in histBin m j, (f t - c) ^ 2 :=
      setIntegral_nonneg (measurableSet_histBin m j) fun t _ ↦ sq_nonneg _
    have hexp :
        (fun t ↦ (f t - c) ^ 2) = fun t ↦ (f t ^ 2 - 2 * c * f t) + c ^ 2 := by
      ext t; ring
    have hlin1 :
        ∫ t in histBin m j, ((f t ^ 2 - 2 * c * f t) + c ^ 2) =
          (∫ t in histBin m j, (f t ^ 2 - 2 * c * f t)) + ∫ _t in histBin m j, c ^ 2 :=
      integral_add (hf2_on.sub (hf_on.const_mul (2 * c))) hc2_int
    have hlin2 :
        ∫ t in histBin m j, (f t ^ 2 - 2 * c * f t) =
          (∫ t in histBin m j, f t ^ 2) - ∫ t in histBin m j, (2 * c) * f t := by
      rw [integral_sub hf2_on (hf_on.const_mul (2 * c))]
    have hf_bin : ∫ t in histBin m j, f t = histBinProb ν m j := by
      rw [histBinProb, hf.measureReal_apply (measurableSet_histBin m j).nullMeasurableSet]
    rw [hexp, hlin1, hlin2, integral_const_mul, hf_bin, setIntegral_const, smul_eq_mul,
      volume_real_histBin j] at hsq_nonneg
    have hdiff_eq :
        (∫ t in histBin m j, f t ^ 2) - 2 * c * histBinProb ν m j + c ^ 2 * binWidth m =
          (∫ t in histBin m j, f t ^ 2) - histBinProb ν m j ^ 2 / binWidth m := by
      dsimp only [c]
      field_simp [hh_ne]
      ring
    linarith [hdiff_eq]
  have hmean_le :
      ∫ t in Set.Icc (0 : ℝ) 1, histMeanDensity ν m t ^ 2 ≤
        ∫ t in Set.Icc (0 : ℝ) 1, f t ^ 2 := by
    rw [← hmean_sq_eq, ← hunion,
      integral_biUnion_finset Finset.univ (fun j _ ↦ measurableSet_histBin m j)
        hdisj (fun j _ ↦ hf2_int.integrableOn)]
    exact Finset.sum_le_sum fun j _ ↦ hbin_cs j
  have h_var_diff_eq :
      ((n : ℝ) * binWidth m)⁻¹ -
          ∑ j : Fin m, histBinProb ν m j * (1 - histBinProb ν m j) / ((n : ℝ) * binWidth m) =
        (n : ℝ)⁻¹ * ∑ j : Fin m, histBinProb ν m j ^ 2 / binWidth m := by
    have h1 :
        ((n : ℝ) * binWidth m)⁻¹ =
          (∑ j : Fin m, histBinProb ν m j) / ((n : ℝ) * binWidth m) := by
      rw [h_sum_one, one_div]
    rw [h1, Finset.sum_div, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    field_simp [hn_pos.ne', hh_ne]
    ring
  have h_diff_nn :
      0 ≤ ((n : ℝ) * binWidth m)⁻¹ -
        ∑ j : Fin m, histBinProb ν m j * (1 - histBinProb ν m j) / ((n : ℝ) * binWidth m) := by
    rw [h_var_diff_eq]
    refine mul_nonneg (inv_nonneg.mpr hn_pos.le) (Finset.sum_nonneg fun j _ ↦ ?_)
    exact div_nonneg (sq_nonneg _) hh_pos.le
  have h_diff_le :
      ((n : ℝ) * binWidth m)⁻¹ -
          ∑ j : Fin m, histBinProb ν m j * (1 - histBinProb ν m j) / ((n : ℝ) * binWidth m) ≤
        (n : ℝ)⁻¹ * ∫ t in Set.Icc (0 : ℝ) 1, f t ^ 2 := by
    rw [h_var_diff_eq, hmean_sq_eq]
    exact mul_le_mul_of_nonneg_left hmean_le (inv_nonneg.mpr hn_pos.le)
  exact ⟨h_sum_one, ⟨hmean_sq_eq, hmean_le⟩, ⟨h_diff_nn, h_diff_le⟩⟩

/-- **Combined Histogram MISE Expansion with Explicit `O(h³ + n⁻¹)` Remainder**
(Wasserman, Theorem 20.4):
For `0 < n`, `0 < m`, i.i.d. observations from a `C^{1,1}` density `f` supported on `[0, 1]`
with `|f'| ≤ B` and `f'` `M`-Lipschitz on `[0, 1]`,
`|MISE(f̂_n, f) - (h^2 R(f') / 12 + (n h)⁻¹)| ≤`
`(7 B M / 12) h^3 + (M^2 / 4) h^4 + n⁻¹ ∫_[0,1] f^2`. -/
theorem histogram_mise_expansion {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ν : Measure ℝ} {f f' : ℝ → ℝ} {n m : ℕ}
    (hn : 0 < n) (hm : 0 < m) {X : Fin n → Ω → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hX_law : ∀ i, P.map (X i) = ν)
    (hX_indep : iIndepFun X P) (hf : TauCeti.HasDensity ν volume f)
    (hf_supp : ∀ t ∉ Set.Icc (0 : ℝ) 1, f t = 0)
    (hf' : ∀ x, HasDerivAt f (f' x) x) (hcont' : Continuous f') {B M : ℝ}
    (hB : ∀ x ∈ Set.Icc (0 : ℝ) 1, |f' x| ≤ B)
    (hM : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, |f' x - f' y| ≤ M * |x - y|) :
    |mise P f (fun ω ↦ histogramEstimator m (fun i ↦ X i ω)) -
        asympHistMISE (∫ t in Set.Icc (0 : ℝ) 1, f' t ^ 2) n (binWidth m)| ≤
      (7 * B * M / 12) * binWidth m ^ 3 + (M ^ 2 / 4) * binWidth m ^ 4 +
        (n : ℝ)⁻¹ * ∫ t in Set.Icc (0 : ℝ) 1, f t ^ 2 := by
  have hprob_nu : IsProbabilityMeasure ν := by
    have hmap : IsProbabilityMeasure (P.map (X ⟨0, hn⟩)) := inferInstance
    rwa [hX_law ⟨0, hn⟩] at hmap
  have hf_cont : Continuous f :=
    continuous_iff_continuousAt.mpr fun x ↦ (hf' x).continuousAt
  have hf_L2 : MemLp f 2 volume := memLp_two_of_hasDensity_continuous_supp hf hf_cont hf_supp
  obtain ⟨hmise_eq, _⟩ :=
    histogram_mise_decomp hn hm hX_meas hX_law hX_indep hf hf_supp hf_L2
  have hbias := histogram_asymp_bias_of_lipschitz_deriv hm hf hf' hcont' hB hM
  obtain ⟨_, _, hvar_lo, hvar_hi⟩ :=
    histogram_variance_sub_inv_le hn hm hf hf_supp hf_L2
  set biasTerm : ℝ := ∫ t in Set.Icc (0 : ℝ) 1, (histMeanDensity ν m t - f t) ^ 2
  set varTerm : ℝ :=
    ∑ j : Fin m, histBinProb ν m j * (1 - histBinProb ν m j) / ((n : ℝ) * binWidth m)
  set asympBias : ℝ := (binWidth m ^ 2 / 12) * ∫ t in Set.Icc (0 : ℝ) 1, f' t ^ 2
  set asympVar : ℝ := ((n : ℝ) * binWidth m)⁻¹
  have hdiff :
      mise P f (fun ω ↦ histogramEstimator m (fun i ↦ X i ω)) -
          asympHistMISE (∫ t in Set.Icc (0 : ℝ) 1, f' t ^ 2) n (binWidth m) =
        (biasTerm - asympBias) + (varTerm - asympVar) := by
    rw [hmise_eq]
    unfold asympHistMISE
    dsimp only [biasTerm, varTerm, asympBias, asympVar]
    ring
  have hvar_abs : |varTerm - asympVar| ≤ (n : ℝ)⁻¹ * ∫ t in Set.Icc (0 : ℝ) 1, f t ^ 2 := by
    rw [abs_sub_comm, abs_of_nonneg hvar_lo]
    exact hvar_hi
  calc |mise P f (fun ω ↦ histogramEstimator m (fun i ↦ X i ω)) -
          asympHistMISE (∫ t in Set.Icc (0 : ℝ) 1, f' t ^ 2) n (binWidth m)|
      = |(biasTerm - asympBias) + (varTerm - asympVar)| := by rw [hdiff]
    _ ≤ |biasTerm - asympBias| + |varTerm - asympVar| := abs_add_le _ _
    _ ≤ ((7 * B * M / 12) * binWidth m ^ 3 + (M ^ 2 / 4) * binWidth m ^ 4) +
          (n : ℝ)⁻¹ * ∫ t in Set.Icc (0 : ℝ) 1, f t ^ 2 := add_le_add hbias hvar_abs
    _ = (7 * B * M / 12) * binWidth m ^ 3 + (M ^ 2 / 4) * binWidth m ^ 4 +
          (n : ℝ)⁻¹ * ∫ t in Set.Icc (0 : ℝ) 1, f t ^ 2 := by ring

/-- **Asymptotic Histogram MISE Convergence** (Wasserman, Theorem 20.4):
For any bin schedule `m : ℕ → ℕ` satisfying `m n → ∞` and `m n / n → 0` and i.i.d. draws from
a `C^{1,1}` density `f` supported on `[0, 1]`,
1. `|MISE(f̂_n, f) - MISE_asymp(h_n)| / (h_n^2 + (n h_n)⁻¹) → 0` as `n → ∞`.
2. When `0 < R(f') := ∫_[0, 1] (f')^2`, `MISE(f̂_n, f) / MISE_asymp(h_n) → 1` as `n → ∞`. -/
theorem histogram_mise_asymptotic {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ν : Measure ℝ} {f f' : ℝ → ℝ} {X : ℕ → Ω → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hX_law : ∀ i, P.map (X i) = ν)
    (hX_indep : iIndepFun X P) (hf : TauCeti.HasDensity ν volume f)
    (hf_supp : ∀ t ∉ Set.Icc (0 : ℝ) 1, f t = 0)
    (hf' : ∀ x, HasDerivAt f (f' x) x) (hcont' : Continuous f') {B M : ℝ}
    (hB : ∀ x ∈ Set.Icc (0 : ℝ) 1, |f' x| ≤ B)
    (hM : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, |f' x - f' y| ≤ M * |x - y|)
    (m : ℕ → ℕ) (hm_tend : Tendsto m atTop atTop)
    (_hm_rate : Tendsto (fun n ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    let R_fp : ℝ := ∫ t in Set.Icc (0 : ℝ) 1, f' t ^ 2
    Tendsto (fun n ↦
        |mise P f (fun ω ↦ histogramEstimator (m n) (fun i : Fin n ↦ X i ω)) -
            asympHistMISE R_fp n (binWidth (m n))| /
          (binWidth (m n) ^ 2 + ((n : ℝ) * binWidth (m n))⁻¹)) atTop (𝓝 0) ∧
      (0 < R_fp →
        Tendsto (fun n ↦
          mise P f (fun ω ↦ histogramEstimator (m n) (fun i : Fin n ↦ X i ω)) /
            asympHistMISE R_fp n (binWidth (m n))) atTop (𝓝 1)) := by
  intro R_fp
  set I_f2 : ℝ := ∫ t in Set.Icc (0 : ℝ) 1, f t ^ 2
  have hI_nn : 0 ≤ I_f2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0 ⟨le_rfl, zero_le_one⟩)
  have hM0 : 0 ≤ M := by
    have h := hM 0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩
    have h01 : |(0 : ℝ) - 1| = 1 := by norm_num
    rw [h01, mul_one] at h
    exact le_trans (abs_nonneg _) h
  have hh_tend : Tendsto (fun n ↦ binWidth (m n)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hm_tend)
  have h_ev : ∀ᶠ n in atTop, 1 ≤ n ∧ 1 ≤ m n :=
    (eventually_ge_atTop 1).and (hm_tend.eventually (eventually_ge_atTop 1))
  have h_rel_bound :
      ∀ᶠ n in atTop,
        |mise P f (fun ω ↦ histogramEstimator (m n) (fun i : Fin n ↦ X i ω)) -
            asympHistMISE R_fp n (binWidth (m n))| /
          (binWidth (m n) ^ 2 + ((n : ℝ) * binWidth (m n))⁻¹) ≤
          (7 * B * M / 12) * binWidth (m n) + (M ^ 2 / 4) * binWidth (m n) ^ 2 +
            I_f2 * binWidth (m n) := by
    filter_upwards [h_ev] with n ⟨hn1, hm1⟩
    have hn : 0 < n := by omega
    have hm : 0 < m n := by omega
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hh_pos : 0 < binWidth (m n) := inv_pos.mpr (Nat.cast_pos.mpr hm)
    have hnh_pos : 0 < ((n : ℝ) * binWidth (m n))⁻¹ := inv_pos.mpr (mul_pos hn_pos hh_pos)
    have hD_pos : 0 < binWidth (m n) ^ 2 + ((n : ℝ) * binWidth (m n))⁻¹ := by positivity
    have hexp := histogram_mise_expansion hn hm (fun i : Fin n ↦ hX_meas i)
      (fun i : Fin n ↦ hX_law i) (hX_indep.precomp Fin.val_injective) hf hf_supp hf' hcont' hB hM
    have hD_ge_h2 : binWidth (m n) ^ 2 ≤ binWidth (m n) ^ 2 + ((n : ℝ) * binWidth (m n))⁻¹ :=
      le_add_of_nonneg_right hnh_pos.le
    have hD_ge_inv :
        ((n : ℝ) * binWidth (m n))⁻¹ ≤ binWidth (m n) ^ 2 + ((n : ℝ) * binWidth (m n))⁻¹ :=
      le_add_of_nonneg_left (sq_nonneg _)
    have h1 :
        (7 * B * M / 12) * binWidth (m n) ^ 3 /
            (binWidth (m n) ^ 2 + ((n : ℝ) * binWidth (m n))⁻¹) ≤
          (7 * B * M / 12) * binWidth (m n) := by
      calc (7 * B * M / 12) * binWidth (m n) ^ 3 /
              (binWidth (m n) ^ 2 + ((n : ℝ) * binWidth (m n))⁻¹)
          ≤ (7 * B * M / 12) * binWidth (m n) ^ 3 / binWidth (m n) ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hh_pos) hD_ge_h2
        _ = (7 * B * M / 12) * binWidth (m n) := by field_simp [hh_pos.ne']
    have h2 :
        (M ^ 2 / 4) * binWidth (m n) ^ 4 /
            (binWidth (m n) ^ 2 + ((n : ℝ) * binWidth (m n))⁻¹) ≤
          (M ^ 2 / 4) * binWidth (m n) ^ 2 := by
      calc (M ^ 2 / 4) * binWidth (m n) ^ 4 /
              (binWidth (m n) ^ 2 + ((n : ℝ) * binWidth (m n))⁻¹)
          ≤ (M ^ 2 / 4) * binWidth (m n) ^ 4 / binWidth (m n) ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hh_pos) hD_ge_h2
        _ = (M ^ 2 / 4) * binWidth (m n) ^ 2 := by field_simp [hh_pos.ne']
    have h3 :
        ((n : ℝ)⁻¹ * I_f2) / (binWidth (m n) ^ 2 + ((n : ℝ) * binWidth (m n))⁻¹) ≤
          I_f2 * binWidth (m n) := by
      calc ((n : ℝ)⁻¹ * I_f2) / (binWidth (m n) ^ 2 + ((n : ℝ) * binWidth (m n))⁻¹)
          ≤ ((n : ℝ)⁻¹ * I_f2) / ((n : ℝ) * binWidth (m n))⁻¹ :=
            div_le_div_of_nonneg_left (by positivity) hnh_pos hD_ge_inv
        _ = I_f2 * binWidth (m n) := by field_simp [hn_pos.ne', hh_pos.ne']
    calc |mise P f (fun ω ↦ histogramEstimator (m n) (fun i : Fin n ↦ X i ω)) -
            asympHistMISE R_fp n (binWidth (m n))| /
          (binWidth (m n) ^ 2 + ((n : ℝ) * binWidth (m n))⁻¹)
        ≤ ((7 * B * M / 12) * binWidth (m n) ^ 3 + (M ^ 2 / 4) * binWidth (m n) ^ 4 +
            (n : ℝ)⁻¹ * I_f2) / (binWidth (m n) ^ 2 + ((n : ℝ) * binWidth (m n))⁻¹) :=
          div_le_div_of_nonneg_right hexp hD_pos.le
      _ = (7 * B * M / 12) * binWidth (m n) ^ 3 /
              (binWidth (m n) ^ 2 + ((n : ℝ) * binWidth (m n))⁻¹) +
            (M ^ 2 / 4) * binWidth (m n) ^ 4 /
              (binWidth (m n) ^ 2 + ((n : ℝ) * binWidth (m n))⁻¹) +
            ((n : ℝ)⁻¹ * I_f2) / (binWidth (m n) ^ 2 + ((n : ℝ) * binWidth (m n))⁻¹) := by ring
      _ ≤ (7 * B * M / 12) * binWidth (m n) + (M ^ 2 / 4) * binWidth (m n) ^ 2 +
            I_f2 * binWidth (m n) := add_le_add (add_le_add h1 h2) h3
  have h_rhs_tend :
      Tendsto (fun n ↦ (7 * B * M / 12) * binWidth (m n) + (M ^ 2 / 4) * binWidth (m n) ^ 2 +
          I_f2 * binWidth (m n)) atTop (𝓝 0) := by
    have ht1 : Tendsto (fun n ↦ (7 * B * M / 12) * binWidth (m n)) atTop (𝓝 0) := by
      simpa using hh_tend.const_mul (7 * B * M / 12)
    have ht2 : Tendsto (fun n ↦ (M ^ 2 / 4) * binWidth (m n) ^ 2) atTop (𝓝 0) := by
      simpa using (hh_tend.pow 2).const_mul (M ^ 2 / 4)
    have ht3 : Tendsto (fun n ↦ I_f2 * binWidth (m n)) atTop (𝓝 0) := by
      simpa using hh_tend.const_mul I_f2
    simpa using (ht1.add ht2).add ht3
  have h_rel_tend :
      Tendsto (fun n ↦
        |mise P f (fun ω ↦ histogramEstimator (m n) (fun i : Fin n ↦ X i ω)) -
            asympHistMISE R_fp n (binWidth (m n))| /
          (binWidth (m n) ^ 2 + ((n : ℝ) * binWidth (m n))⁻¹)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_rhs_tend
      (Eventually.of_forall fun n ↦
        div_nonneg (abs_nonneg _)
          (add_nonneg (sq_nonneg _)
            (inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _)
              (inv_nonneg.mpr (Nat.cast_nonneg _))))))
      h_rel_bound
  refine ⟨h_rel_tend, fun hR ↦ ?_⟩
  set c : ℝ := min (R_fp / 12) 1
  have hc_pos : 0 < c := lt_min (by positivity) zero_lt_one
  have hc_le1 : c ≤ R_fp / 12 := min_le_left _ _
  have hc_le2 : c ≤ 1 := min_le_right _ _
  have h_ratio_bound :
      ∀ᶠ n in atTop,
        |mise P f (fun ω ↦ histogramEstimator (m n) (fun i : Fin n ↦ X i ω)) /
            asympHistMISE R_fp n (binWidth (m n)) - 1| ≤
          (|mise P f (fun ω ↦ histogramEstimator (m n) (fun i : Fin n ↦ X i ω)) -
              asympHistMISE R_fp n (binWidth (m n))| /
            (binWidth (m n) ^ 2 + ((n : ℝ) * binWidth (m n))⁻¹)) / c := by
    filter_upwards [h_ev] with n ⟨hn1, hm1⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hh_pos : 0 < binWidth (m n) := inv_pos.mpr (Nat.cast_pos.mpr (by omega))
    have hnh_pos : 0 < ((n : ℝ) * binWidth (m n))⁻¹ := inv_pos.mpr (mul_pos hn_pos hh_pos)
    have hD_pos : 0 < binWidth (m n) ^ 2 + ((n : ℝ) * binWidth (m n))⁻¹ := by positivity
    have h_asymp_ge :
        c * (binWidth (m n) ^ 2 + ((n : ℝ) * binWidth (m n))⁻¹) ≤
          asympHistMISE R_fp n (binWidth (m n)) := by
      unfold asympHistMISE
      calc c * (binWidth (m n) ^ 2 + ((n : ℝ) * binWidth (m n))⁻¹)
          = c * binWidth (m n) ^ 2 + c * ((n : ℝ) * binWidth (m n))⁻¹ := by ring
        _ ≤ (R_fp / 12) * binWidth (m n) ^ 2 + 1 * ((n : ℝ) * binWidth (m n))⁻¹ :=
            add_le_add (mul_le_mul_of_nonneg_right hc_le1 (sq_nonneg _))
              (mul_le_mul_of_nonneg_right hc_le2 hnh_pos.le)
        _ = binWidth (m n) ^ 2 * R_fp / 12 + ((n : ℝ) * binWidth (m n))⁻¹ := by ring
    have h_asymp_pos : 0 < asympHistMISE R_fp n (binWidth (m n)) :=
      lt_of_lt_of_le (mul_pos hc_pos hD_pos) h_asymp_ge
    rw [show mise P f (fun ω ↦ histogramEstimator (m n) (fun i : Fin n ↦ X i ω)) /
          asympHistMISE R_fp n (binWidth (m n)) - 1 =
        (mise P f (fun ω ↦ histogramEstimator (m n) (fun i : Fin n ↦ X i ω)) -
          asympHistMISE R_fp n (binWidth (m n))) /
            asympHistMISE R_fp n (binWidth (m n)) by field_simp [h_asymp_pos.ne']]
    rw [abs_div, abs_of_pos h_asymp_pos]
    calc |mise P f (fun ω ↦ histogramEstimator (m n) (fun i : Fin n ↦ X i ω)) -
            asympHistMISE R_fp n (binWidth (m n))| / asympHistMISE R_fp n (binWidth (m n))
        ≤ |mise P f (fun ω ↦ histogramEstimator (m n) (fun i : Fin n ↦ X i ω)) -
              asympHistMISE R_fp n (binWidth (m n))| /
            (c * (binWidth (m n) ^ 2 + ((n : ℝ) * binWidth (m n))⁻¹)) :=
          div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos hc_pos hD_pos) h_asymp_ge
      _ = (|mise P f (fun ω ↦ histogramEstimator (m n) (fun i : Fin n ↦ X i ω)) -
              asympHistMISE R_fp n (binWidth (m n))| /
            (binWidth (m n) ^ 2 + ((n : ℝ) * binWidth (m n))⁻¹)) / c := by
          rw [mul_comm c, div_mul_eq_div_div]
  have h_sub_tend :
      Tendsto (fun n ↦
        |mise P f (fun ω ↦ histogramEstimator (m n) (fun i : Fin n ↦ X i ω)) /
            asympHistMISE R_fp n (binWidth (m n)) - 1|) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using h_rel_tend.div_const c)
      (Eventually.of_forall fun _ ↦ abs_nonneg _) h_ratio_bound
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using h_sub_tend)

/-- **Achievable `n^{-2/3}` Optimal Histogram MISE Rate** (Wasserman, Theorem 20.4):
For a `C^{1,1}` density `f` supported on `[0, 1]` with `R(f') := ∫_[0, 1] (f')^2 > 0`, the
integer bin schedule `m_* n := max 1 ⌈(h_* n)⁻¹⌉` (with `h_* n = (6 / (n R(f')))^(1/3)`)
satisfies `MISE(f̂_n, f) / ((R(f') / 4) (6 / R(f'))^(2/3) n^(-2/3)) → 1`. -/
theorem histogram_mise_optimal_rate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ν : Measure ℝ} {f f' : ℝ → ℝ} {X : ℕ → Ω → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hX_law : ∀ i, P.map (X i) = ν)
    (hX_indep : iIndepFun X P) (hf : TauCeti.HasDensity ν volume f)
    (hf_supp : ∀ t ∉ Set.Icc (0 : ℝ) 1, f t = 0)
    (hf' : ∀ x, HasDerivAt f (f' x) x) (hcont' : Continuous f') {B M : ℝ}
    (hB : ∀ x ∈ Set.Icc (0 : ℝ) 1, |f' x| ≤ B)
    (hM : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, |f' x - f' y| ≤ M * |x - y|)
    (hR : 0 < ∫ t in Set.Icc (0 : ℝ) 1, f' t ^ 2) :
    let R_fp : ℝ := ∫ t in Set.Icc (0 : ℝ) 1, f' t ^ 2
    let m_opt : ℕ → ℕ := fun n ↦ max 1 (Nat.ceil ((histOptimalBinWidth R_fp n)⁻¹))
    Tendsto (fun n ↦
      mise P f (fun ω ↦ histogramEstimator (m_opt n) (fun i : Fin n ↦ X i ω)) /
        (((R_fp / 4) * (6 / R_fp) ^ ((2 : ℝ) / 3)) * (n : ℝ) ^ (-(2 : ℝ) / 3)))
      atTop (𝓝 1) := by
  intro R_fp m_opt
  set h_opt : ℕ → ℝ := histOptimalBinWidth R_fp
  have hR_ne : R_fp ≠ 0 := hR.ne'
  have h_inner_tend : Tendsto (fun n : ℕ ↦ 6 / ((n : ℝ) * R_fp)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Tendsto.atTop_mul_const hR tendsto_natCast_atTop_atTop)
  have hh_opt_tend : Tendsto h_opt atTop (𝓝 0) := by
    have hpow := h_inner_tend.rpow_const (p := (1 : ℝ) / 3) (Or.inr (by norm_num))
    rw [Real.zero_rpow (by norm_num)] at hpow
    exact hpow
  have hh_opt_pos : ∀ᶠ n in atTop, 0 < h_opt n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (histogram_mise_optimal_binwidth (by omega : 0 < n) hR).1
  have hh_inv_tend : Tendsto (fun n ↦ (h_opt n)⁻¹) atTop atTop := by
    refine tendsto_inv_nhdsGT_zero.comp ?_
    exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hh_opt_tend hh_opt_pos
  have hm_tend : Tendsto m_opt atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun K ↦ ?_
    have h_ev := hh_inv_tend.eventually (eventually_ge_atTop (K : ℝ))
    obtain ⟨N, hN⟩ := eventually_atTop.mp h_ev
    refine ⟨N, fun n hn ↦ ?_⟩
    have hceil : (K : ℝ) ≤ Nat.ceil ((h_opt n)⁻¹) := (hN n hn).trans (Nat.le_ceil _)
    have hle : K ≤ Nat.ceil ((h_opt n)⁻¹) := by exact_mod_cast hceil
    exact hle.trans (le_max_right _ _)
  have hnh_tend : Tendsto (fun n : ℕ ↦ (n : ℝ) * h_opt n) atTop atTop := by
    have hcube_tend : Tendsto (fun n : ℕ ↦ ((n : ℝ) * h_opt n) ^ 3) atTop atTop := by
      have h_eq : ∀ᶠ n : ℕ in atTop, ((n : ℝ) * h_opt n) ^ 3 = (6 / R_fp) * (n : ℝ) ^ 2 := by
        filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        have hnn : (0 : ℝ) ≤ 6 / ((n : ℝ) * R_fp) := by positivity
        have h_cubed : h_opt n ^ 3 = 6 / ((n : ℝ) * R_fp) := by
          calc h_opt n ^ 3 = ((6 / ((n : ℝ) * R_fp)) ^ ((1 : ℝ) / 3)) ^ (3 : ℝ) := by norm_cast
            _ = (6 / ((n : ℝ) * R_fp)) ^ (((1 : ℝ) / 3) * 3) := (Real.rpow_mul hnn _ _).symm
            _ = 6 / ((n : ℝ) * R_fp) := by norm_num
        rw [mul_pow, h_cubed]
        field_simp [hn_pos.ne', hR_ne]
      refine Tendsto.congr' (EventuallyEq.symm h_eq) ?_
      have hpow2 : Tendsto (fun x : ℝ ↦ x ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
      exact Tendsto.const_mul_atTop (div_pos (by norm_num) hR)
        (hpow2.comp tendsto_natCast_atTop_atTop)
    refine tendsto_atTop_atTop.mpr fun K ↦ ?_
    have h_ev := (hcube_tend.eventually (eventually_ge_atTop ((max K 0) ^ 3))).and
      (hh_opt_pos.and (eventually_ge_atTop 1))
    obtain ⟨N, hN⟩ := eventually_atTop.mp h_ev
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨hcube, hh_pos, hn1⟩ := hN n hn
    have hnn : 0 ≤ (n : ℝ) * h_opt n := mul_nonneg (Nat.cast_nonneg n) hh_pos.le
    have hle : max K 0 ≤ (n : ℝ) * h_opt n := by
      by_contra hlt
      push Not at hlt
      have : ((n : ℝ) * h_opt n) ^ 3 < (max K 0) ^ 3 := pow_lt_pow_left₀ hlt hnn (by norm_num)
      linarith
    exact (le_max_left K 0).trans hle
  have hm_ev_ceil : ∀ᶠ n in atTop, m_opt n = Nat.ceil ((h_opt n)⁻¹) := by
    filter_upwards [hh_inv_tend.eventually (eventually_ge_atTop (1 : ℝ))] with n hn
    have h1 : 1 ≤ Nat.ceil ((h_opt n)⁻¹) := Nat.one_le_cast.mp (hn.trans (Nat.le_ceil _))
    exact max_eq_right h1
  have hm_rate : Tendsto (fun n ↦ (m_opt n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    have h_ub :
        ∀ᶠ n in atTop,
          (m_opt n : ℝ) / (n : ℝ) ≤ ((n : ℝ) * h_opt n)⁻¹ + (n : ℝ)⁻¹ := by
      filter_upwards [hm_ev_ceil, hh_opt_pos, eventually_ge_atTop 1] with n hmeq hh_pos hn1
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hceil_lt : (m_opt n : ℝ) < (h_opt n)⁻¹ + 1 := by
        rw [hmeq]
        exact Nat.ceil_lt_add_one (inv_nonneg.mpr hh_pos.le)
      calc (m_opt n : ℝ) / (n : ℝ)
          ≤ ((h_opt n)⁻¹ + 1) / (n : ℝ) := div_le_div_of_nonneg_right hceil_lt.le hn_pos.le
        _ = ((n : ℝ) * h_opt n)⁻¹ + (n : ℝ)⁻¹ := by field_simp [hn_pos.ne', hh_pos.ne']
    have hrhs : Tendsto (fun n : ℕ ↦ ((n : ℝ) * h_opt n)⁻¹ + (n : ℝ)⁻¹) atTop (𝓝 0) := by
      have hinvn : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      simpa using (tendsto_inv_atTop_zero.comp hnh_tend).add hinvn
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
      (Eventually.of_forall fun n ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) h_ub
  have h_asymp := (histogram_mise_asymptotic hX_meas hX_law hX_indep hf hf_supp hf' hcont' hB hM
    m_opt hm_tend hm_rate).2 hR
  have hr_tend : Tendsto (fun n ↦ binWidth (m_opt n) / h_opt n) atTop (𝓝 1) := by
    have hprod_lo : ∀ᶠ n in atTop, 1 ≤ (m_opt n : ℝ) * h_opt n := by
      filter_upwards [hm_ev_ceil, hh_opt_pos] with n hmeq hh_pos
      have hm_ge : (h_opt n)⁻¹ ≤ (m_opt n : ℝ) := by
        rw [hmeq]
        exact Nat.le_ceil _
      calc (1 : ℝ) = (h_opt n)⁻¹ * h_opt n := (inv_mul_cancel₀ hh_pos.ne').symm
        _ ≤ (m_opt n : ℝ) * h_opt n := mul_le_mul_of_nonneg_right hm_ge hh_pos.le
    have hprod_hi : ∀ᶠ n in atTop, (m_opt n : ℝ) * h_opt n ≤ 1 + h_opt n := by
      filter_upwards [hm_ev_ceil, hh_opt_pos] with n hmeq hh_pos
      have hm_lt : (m_opt n : ℝ) < (h_opt n)⁻¹ + 1 := by
        rw [hmeq]
        exact Nat.ceil_lt_add_one (inv_nonneg.mpr hh_pos.le)
      calc (m_opt n : ℝ) * h_opt n
          ≤ ((h_opt n)⁻¹ + 1) * h_opt n := mul_le_mul_of_nonneg_right hm_lt.le hh_pos.le
        _ = 1 + h_opt n := by field_simp [hh_pos.ne']
    have hprod_tend : Tendsto (fun n ↦ (m_opt n : ℝ) * h_opt n) atTop (𝓝 1) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using tendsto_const_nhds.add hh_opt_tend) hprod_lo hprod_hi
    have hinv_tend := hprod_tend.inv₀ one_ne_zero
    rw [inv_one] at hinv_tend
    refine hinv_tend.congr fun n ↦ ?_
    unfold binWidth
    rw [mul_inv, div_eq_mul_inv]
  have h_ratio_asymp :
      Tendsto (fun n ↦ asympHistMISE R_fp n (binWidth (m_opt n)) /
        asympHistMISE R_fp n (h_opt n)) atTop (𝓝 1) := by
    have h_eq :
        ∀ᶠ n in atTop,
          asympHistMISE R_fp n (binWidth (m_opt n)) / asympHistMISE R_fp n (h_opt n) =
            (binWidth (m_opt n) / h_opt n) ^ 2 / 3 +
              2 / (3 * (binWidth (m_opt n) / h_opt n)) := by
      filter_upwards [eventually_ge_atTop 1, hh_opt_pos] with n hn1 hh_pos
      have hn : 0 < n := by omega
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hm_pos : 0 < (m_opt n : ℝ) := by positivity
      have hb_pos : 0 < binWidth (m_opt n) := inv_pos.mpr hm_pos
      have h_cubed : h_opt n ^ 3 = 6 / ((n : ℝ) * R_fp) := by
        have hnn : (0 : ℝ) ≤ 6 / ((n : ℝ) * R_fp) := by positivity
        calc h_opt n ^ 3 = ((6 / ((n : ℝ) * R_fp)) ^ ((1 : ℝ) / 3)) ^ (3 : ℝ) := by norm_cast
          _ = (6 / ((n : ℝ) * R_fp)) ^ (((1 : ℝ) / 3) * 3) := (Real.rpow_mul hnn _ _).symm
          _ = 6 / ((n : ℝ) * R_fp) := by norm_num
      have hn_inv : (n : ℝ)⁻¹ = (R_fp / 6) * h_opt n ^ 3 := by
        rw [h_cubed]
        field_simp [hn_pos.ne', hR_ne]
      have hopt_sq : asympHistMISE R_fp n (h_opt n) = (R_fp / 4) * h_opt n ^ 2 := by
        unfold asympHistMISE
        rw [mul_inv, hn_inv]
        field_simp [hh_pos.ne']
        ring
      have h_r : binWidth (m_opt n) = (binWidth (m_opt n) / h_opt n) * h_opt n := by
        field_simp [hh_pos.ne']
      rw [hopt_sq]
      unfold asympHistMISE
      rw [h_r, mul_inv, mul_inv, hn_inv]
      have hr_ne : binWidth (m_opt n) / h_opt n ≠ 0 := (div_pos hb_pos hh_pos).ne'
      field_simp [hh_pos.ne', hr_ne, hR_ne]
      ring
    have h_lim :
        Tendsto (fun n ↦ (binWidth (m_opt n) / h_opt n) ^ 2 / 3 +
          2 / (3 * (binWidth (m_opt n) / h_opt n))) atTop (𝓝 (1 ^ 2 / 3 + 2 / (3 * 1))) :=
      ((hr_tend.pow 2).div_const 3).add (tendsto_const_nhds.div (hr_tend.const_mul 3) (by norm_num))
    rw [show (1 : ℝ) ^ 2 / 3 + 2 / (3 * 1) = 1 by norm_num] at h_lim
    exact h_lim.congr' (EventuallyEq.symm h_eq)
  have h_prod := h_asymp.mul h_ratio_asymp
  rw [one_mul] at h_prod
  refine h_prod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have hn : 0 < n := by omega
  obtain ⟨_, _, hopt_val⟩ := histogram_mise_optimal_binwidth hn hR
  have h_pos_asymp : 0 < asympHistMISE R_fp n (binWidth (m_opt n)) := by
    unfold asympHistMISE
    have hm_pos : 0 < (m_opt n : ℝ) := by positivity
    have hb_pos : 0 < binWidth (m_opt n) := inv_pos.mpr hm_pos
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    positivity
  have h_asymp_ne : asympHistMISE R_fp n (binWidth (m_opt n)) ≠ 0 := h_pos_asymp.ne'
  have hopt_val' : asympHistMISE R_fp n (h_opt n) =
      ((R_fp / 4) * (6 / R_fp) ^ ((2 : ℝ) / 3)) * (n : ℝ) ^ (-(2 : ℝ) / 3) := hopt_val
  rw [← hopt_val']
  dsimp only [R_fp] at h_asymp_ne ⊢
  field_simp [h_asymp_ne]

/-- **Pointwise Histogram Bias Bound under Global Lipschitz Smoothness**
(Wasserman, Theorem 20.10):
If `ν` has density `f` that is `L`-Lipschitz on `[0, 1]`, then for all `0 < m` and `t ∈ [0, 1]`,
`|histMeanDensity ν m t - f t| ≤ L * binWidth m`. -/
theorem histMeanDensity_sub_le_of_lipschitz {ν : Measure ℝ} {f : ℝ → ℝ} {m : ℕ} (hm : 0 < m)
    (hf : TauCeti.HasDensity ν volume f) {L : ℝ}
    (hLip : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, |f x - f y| ≤ L * |x - y|)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |histMeanDensity ν m t - f t| ≤ L * binWidth m := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hh_pos : 0 < binWidth m := inv_pos.mpr hm_pos
  have hL0 : 0 ≤ L := by
    have h := hLip 0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩
    have h01 : |(0 : ℝ) - 1| = 1 := by norm_num
    rw [h01, mul_one] at h
    exact le_trans (abs_nonneg _) h
  have hcont : ContinuousOn f (Set.Icc (0 : ℝ) 1) := by
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    refine ⟨ε / (L + 1), div_pos hε (by linarith), fun y hy hxy ↦ ?_⟩
    rw [Real.dist_eq] at hxy ⊢
    calc |f y - f x| ≤ L * |y - x| := hLip y hy x hx
      _ ≤ L * (ε / (L + 1)) := mul_le_mul_of_nonneg_left hxy.le hL0
      _ < (L + 1) * (ε / (L + 1)) :=
          mul_lt_mul_of_pos_right (by linarith) (div_pos hε (by linarith))
      _ = ε := mul_div_cancel₀ ε (by linarith)
  have ht_icc : t ∈ ⋃ j : Fin m, histBin m j := by
    rw [iUnion_histBin_eq_Icc hm]
    exact ht
  obtain ⟨j, htj⟩ := Set.mem_iUnion.mp ht_icc
  rw [histMeanDensity_apply_of_mem htj]
  set a : ℝ := (j.val : ℝ) * binWidth m
  set b : ℝ := ((j.val + 1 : ℕ) : ℝ) * binWidth m
  have hab : a < b := by
    have : (j.val : ℝ) < ((j.val + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact mul_lt_mul_of_pos_right this hh_pos
  have hba : b - a = binWidth m := by
    simp only [a, b]
    push_cast
    ring
  have ha0 : 0 ≤ a := mul_nonneg (Nat.cast_nonneg _) hh_pos.le
  have hb1 : b ≤ 1 := by
    have hj1 : ((j.val + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast j.isLt
    calc b = ((j.val + 1 : ℕ) : ℝ) * (m : ℝ)⁻¹ := rfl
      _ ≤ (m : ℝ) * (m : ℝ)⁻¹ := mul_le_mul_of_nonneg_right hj1 hh_pos.le
      _ = 1 := mul_inv_cancel₀ hm_pos.ne'
  have hIoc_sub : Set.Ioc a b ⊆ Set.Icc (0 : ℝ) 1 :=
    fun u hu ↦ ⟨ha0.trans hu.1.le, hu.2.trans hb1⟩
  have hprob : histBinProb ν m j = ∫ u in Set.Ioc a b, f u := by
    rw [histBinProb, hf.measureReal_apply (measurableSet_histBin m j).nullMeasurableSet]
    unfold histBin
    split_ifs with h0
    · rw [MeasureTheory.setIntegral_congr_set Ioc_ae_eq_Icc.symm]
      simp [a, b, h0]
    · rfl
  have hf_on : IntegrableOn f (Set.Ioc a b) volume :=
    hcont.integrableOn_Icc.mono_set hIoc_sub
  have hc_on : IntegrableOn (fun _ : ℝ ↦ f t) (Set.Ioc a b) volume :=
    integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)
  have hdiff_eq :
      histBinProb ν m j / binWidth m - f t =
        (binWidth m)⁻¹ * ∫ u in Set.Ioc a b, (f u - f t) := by
    rw [hprob, integral_sub hf_on hc_on, setIntegral_const, smul_eq_mul,
      Real.volume_real_Ioc_of_le hab.le, hba]
    field_simp [hh_pos.ne']
  have hnorm :
      ‖∫ u in Set.Ioc a b, (f u - f t)‖ ≤ (L * binWidth m) * volume.real (Set.Ioc a b) := by
    refine norm_setIntegral_le_of_norm_le_const
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top) fun u hu ↦ ?_
    rw [Real.norm_eq_abs]
    have hut : |u - t| ≤ binWidth m := by
      have ht_Icc : t ∈ Set.Icc a b := by
        unfold histBin at htj
        split_ifs at htj with h0
        · simp [a, b, h0, htj]
        · exact Set.Ioc_subset_Icc_self htj
      rw [abs_le]
      constructor <;> linarith [hu.1, hu.2, ht_Icc.1, ht_Icc.2, hba]
    calc |f u - f t| ≤ L * |u - t| := hLip u (hIoc_sub hu) t ht
      _ ≤ L * binWidth m := mul_le_mul_of_nonneg_left hut hL0
  rw [Real.norm_eq_abs, Real.volume_real_Ioc_of_le hab.le, hba] at hnorm
  rw [hdiff_eq, abs_mul, abs_of_pos (inv_pos.mpr hh_pos)]
  calc (binWidth m)⁻¹ * |∫ u in Set.Ioc a b, (f u - f t)|
      ≤ (binWidth m)⁻¹ * ((L * binWidth m) * binWidth m) :=
        mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hh_pos.le)
    _ = L * binWidth m := by field_simp [hh_pos.ne']

private lemma cdf_gaussianReal_sub_le {a b : ℝ} (hab : a ≤ b) :
    cdf (gaussianReal 0 1) b - cdf (gaussianReal 0 1) a ≤ b - a := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  have hcont : ContinuousOn (cdf (gaussianReal 0 1)) (Set.Icc a b) :=
    fun x _ ↦ (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x
      ).continuousAt.continuousWithinAt
  have hderiv : ∀ x ∈ Set.Ioo a b,
      HasDerivAt (cdf (gaussianReal 0 1)) (gaussianPDFReal 0 1 x) x :=
    fun x _ ↦ TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (cdf (gaussianReal 0 1))
    (gaussianPDFReal 0 1) hlt hcont hderiv
  have hpdf_le : gaussianPDFReal 0 1 c ≤ 1 := by
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    have hsqrt_ge : 1 ≤ √(2 * Real.pi) :=
      Real.one_le_sqrt.mpr (by linarith [Real.two_le_pi])
    have hinv : (√(2 * Real.pi))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hsqrt_ge
    have hexp : Real.exp (-c ^ 2 / 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg c))
        zero_le_two)
    calc (√(2 * Real.pi))⁻¹ * Real.exp (-c ^ 2 / 2) ≤ 1 * 1 :=
          mul_le_mul hinv hexp (Real.exp_pos _).le zero_le_one
      _ = 1 := one_mul 1
  have hba : 0 < b - a := sub_pos.mpr hlt
  calc cdf (gaussianReal 0 1) b - cdf (gaussianReal 0 1) a
      = gaussianPDFReal 0 1 c * (b - a) := by
        rw [hc, div_mul_cancel₀ _ hba.ne']
    _ ≤ 1 * (b - a) := mul_le_mul_of_nonneg_right hpdf_le hba.le
    _ = b - a := one_mul _

private lemma normalQuantile_sq_le {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {m : ℕ} (hm : 0 < m) :
    Ch06.normalQuantile (1 - α / (2 * (m : ℝ))) ^ 2 ≤ 2 * Real.log ((m : ℝ) / α) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm_ge1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have hα2m_pos : 0 < α / (2 * (m : ℝ)) := div_pos hα.1 (by positivity)
  have hα2m_le : α / (2 * (m : ℝ)) ≤ α / 2 :=
    div_le_div_of_nonneg_left hα.1.le two_pos (by linarith [hm_ge1])
  have hu : 1 - α / (2 * (m : ℝ)) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by linarith [hα.2], by linarith⟩
  set z : ℝ := Ch06.normalQuantile (1 - α / (2 * (m : ℝ)))
  have hz_pos : 0 < z := Ch06.normalQuantile_pos (by linarith [hα.2]) (by linarith)
  have hcdf : 1 - cdf (gaussianReal 0 1) z = α / (2 * (m : ℝ)) := by
    dsimp only [z]
    rw [Ch06.normalQuantile, TauCeti.Probability.cdf_quantile_gaussianReal 0 one_ne_zero hu]
    ring
  have htail := TauCeti.Probability.one_sub_cdf_gaussianReal_le_exp_div_two hz_pos.le
  rw [hcdf] at htail
  have h_exp_neg : α / (m : ℝ) ≤ Real.exp (-(z ^ 2 / 2)) := by
    have h2 : α / (m : ℝ) = 2 * (α / (2 * (m : ℝ))) := by ring
    rw [h2, ← neg_div]
    linarith
  have h_exp_pos : Real.exp (z ^ 2 / 2) ≤ (m : ℝ) / α := by
    rw [Real.exp_neg] at h_exp_neg
    have h_inv := inv_anti₀ (div_pos hα.1 hm_pos) h_exp_neg
    simpa [inv_inv, inv_div] using h_inv
  have hlog := Real.log_le_log (Real.exp_pos _) h_exp_pos
  rw [Real.log_exp] at hlog
  linarith

private lemma histBinProb_bounds_of_bounds {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {f : ℝ → ℝ} {m : ℕ} (hm : 0 < m) (hf : TauCeti.HasDensity ν volume f)
    {f_min f_max : ℝ} (hf_bounds : ∀ t ∈ Set.Icc (0 : ℝ) 1, f_min ≤ f t ∧ f t ≤ f_max)
    (j : Fin m) :
    f_min / (m : ℝ) ≤ histBinProb ν m j ∧ histBinProb ν m j ≤ f_max / (m : ℝ) := by
  have hprob : histBinProb ν m j = ∫ t in histBin m j, f t := by
    rw [histBinProb, hf.measureReal_apply (measurableSet_histBin m j).nullMeasurableSet]
  have hf_on : IntegrableOn f (histBin m j) volume := hf.integrable.integrableOn
  have hc_min : IntegrableOn (fun _ : ℝ ↦ f_min) (histBin m j) volume :=
    integrableOn_const (by rw [volume_histBin j]; exact ENNReal.ofReal_lt_top.ne)
  have hc_max : IntegrableOn (fun _ : ℝ ↦ f_max) (histBin m j) volume :=
    integrableOn_const (by rw [volume_histBin j]; exact ENNReal.ofReal_lt_top.ne)
  have hlo : ∫ _t in histBin m j, f_min ≤ ∫ t in histBin m j, f t :=
    setIntegral_mono_on hc_min hf_on (measurableSet_histBin m j) fun t ht ↦
      (hf_bounds t (histBin_subset_Icc hm j ht)).1
  have hhi : ∫ t in histBin m j, f t ≤ ∫ _t in histBin m j, f_max :=
    setIntegral_mono_on hf_on hc_max (measurableSet_histBin m j) fun t ht ↦
      (hf_bounds t (histBin_subset_Icc hm j ht)).2
  rw [setIntegral_const, smul_eq_mul, volume_real_histBin j, binWidth, inv_mul_eq_div] at hlo hhi
  rw [hprob]
  exact ⟨hlo, hhi⟩

private lemma tendsto_histConfidenceHalfWidth_zero {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (m : ℕ → ℕ) (hm_tend : Tendsto m atTop atTop)
    (hm_rate : Tendsto (fun n ↦ ((m n : ℝ) ^ 3 * (Real.log ((m n : ℝ) + 2)) ^ 2) / (n : ℝ))
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ histConfidenceHalfWidth (m n) n α) atTop (𝓝 0) := by
  have hm_ev_log : ∀ᶠ n in atTop, Real.exp 1 ≤ (m n : ℝ) + 2 :=
    ((tendsto_natCast_atTop_atTop.comp hm_tend).eventually
      (eventually_ge_atTop (Real.exp 1))).mono fun _ hn ↦ by
        dsimp only [Function.comp_apply] at hn; linarith
  have h_sq_bound :
      ∀ᶠ n in atTop,
        histConfidenceHalfWidth (m n) n α ^ 2 ≤
          ((1 + Real.log α⁻¹) / 2) *
            (((m n : ℝ) ^ 3 * (Real.log ((m n : ℝ) + 2)) ^ 2) / (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1, hm_tend.eventually (eventually_ge_atTop 1),
      hm_ev_log] with n hn1 hm1 hlog_e
    have hn : 0 < n := by omega
    have hm : 0 < m n := by omega
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hm_pos : (0 : ℝ) < m n := Nat.cast_pos.mpr hm
    have hm_ge1 : (1 : ℝ) ≤ m n := Nat.one_le_cast.mpr hm
    have hlog_ge1 : 1 ≤ Real.log ((m n : ℝ) + 2) := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := Real.log_exp 1 |>.symm
        _ ≤ Real.log ((m n : ℝ) + 2) := Real.log_le_log (Real.exp_pos 1) hlog_e
    have hα_inv_ge1 : 1 ≤ α⁻¹ := one_le_inv₀ hα.1 |>.mpr hα.2.le
    have hlog_α_nn : 0 ≤ Real.log α⁻¹ := Real.log_nonneg hα_inv_ge1
    have hz_sq := normalQuantile_sq_le hα hm
    have hm_div_le : (m n : ℝ) / α ≤ ((m n : ℝ) + 2) * α⁻¹ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hα.1.le)
    have hlog_sum :
        Real.log ((m n : ℝ) / α) ≤ (1 + Real.log α⁻¹) * Real.log ((m n : ℝ) + 2) := by
      calc Real.log ((m n : ℝ) / α)
          ≤ Real.log (((m n : ℝ) + 2) * α⁻¹) :=
            Real.log_le_log (div_pos hm_pos hα.1) hm_div_le
        _ = Real.log ((m n : ℝ) + 2) + Real.log α⁻¹ :=
            Real.log_mul (by positivity) (inv_ne_zero hα.1.ne')
        _ ≤ Real.log ((m n : ℝ) + 2) + Real.log α⁻¹ * Real.log ((m n : ℝ) + 2) := by
            gcongr
            exact le_mul_of_one_le_right hlog_α_nn hlog_ge1
        _ = (1 + Real.log α⁻¹) * Real.log ((m n : ℝ) + 2) := by ring
    have h_hw_sq :
        histConfidenceHalfWidth (m n) n α ^ 2 =
          Ch06.normalQuantile (1 - α / (2 * (m n : ℝ))) ^ 2 * (m n : ℝ) / (4 * (n : ℝ)) := by
      unfold histConfidenceHalfWidth binWidth
      rw [div_pow, mul_pow, Real.sq_sqrt (mul_nonneg hn_pos.le (inv_nonneg.mpr hm_pos.le))]
      field_simp [hn_pos.ne', hm_pos.ne']
      ring
    have hm_cube : (m n : ℝ) ≤ (m n : ℝ) ^ 3 := by
      calc (m n : ℝ) = (m n : ℝ) * 1 := (mul_one _).symm
        _ ≤ (m n : ℝ) * (m n : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left (one_le_pow₀ hm_ge1) hm_pos.le
        _ = (m n : ℝ) ^ 3 := by ring
    have hlog_sq : Real.log ((m n : ℝ) + 2) ≤ (Real.log ((m n : ℝ) + 2)) ^ 2 := by
      calc Real.log ((m n : ℝ) + 2) = Real.log ((m n : ℝ) + 2) * 1 := (mul_one _).symm
        _ ≤ Real.log ((m n : ℝ) + 2) * Real.log ((m n : ℝ) + 2) :=
            mul_le_mul_of_nonneg_left hlog_ge1 (by linarith)
        _ = (Real.log ((m n : ℝ) + 2)) ^ 2 := by ring
    calc histConfidenceHalfWidth (m n) n α ^ 2
        = Ch06.normalQuantile (1 - α / (2 * (m n : ℝ))) ^ 2 * (m n : ℝ) / (4 * (n : ℝ)) :=
          h_hw_sq
      _ ≤ (2 * Real.log ((m n : ℝ) / α)) * (m n : ℝ) / (4 * (n : ℝ)) := by gcongr
      _ ≤ (2 * ((1 + Real.log α⁻¹) * Real.log ((m n : ℝ) + 2))) * (m n : ℝ) / (4 * (n : ℝ)) := by
          gcongr
      _ = ((1 + Real.log α⁻¹) / 2) *
            (((m n : ℝ) * Real.log ((m n : ℝ) + 2)) / (n : ℝ)) := by ring
      _ ≤ ((1 + Real.log α⁻¹) / 2) *
            (((m n : ℝ) ^ 3 * (Real.log ((m n : ℝ) + 2)) ^ 2) / (n : ℝ)) := by
          gcongr
  have h_sq_tend : Tendsto (fun n ↦ histConfidenceHalfWidth (m n) n α ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hm_rate.const_mul ((1 + Real.log α⁻¹) / 2))
      (Eventually.of_forall fun _ ↦ sq_nonneg _) h_sq_bound
  have h_nn_ev : ∀ᶠ n in atTop, 0 ≤ histConfidenceHalfWidth (m n) n α := by
    filter_upwards [hm_tend.eventually (eventually_ge_atTop 1)] with n hm1
    have hm : 0 < m n := by omega
    have hm_ge1 : (1 : ℝ) ≤ m n := Nat.one_le_cast.mpr hm
    have hα2m_le : α / (2 * (m n : ℝ)) ≤ α / 2 :=
      div_le_div_of_nonneg_left hα.1.le two_pos (by linarith [hm_ge1])
    have hα2m_pos : 0 < α / (2 * (m n : ℝ)) := div_pos hα.1 (by positivity)
    have hz_pos : 0 < Ch06.normalQuantile (1 - α / (2 * (m n : ℝ))) :=
      Ch06.normalQuantile_pos (by linarith [hα.2]) (by linarith)
    unfold histConfidenceHalfWidth
    exact div_nonneg hz_pos.le (by positivity)
  have h_sqrt := h_sq_tend.sqrt
  rw [Real.sqrt_zero] at h_sqrt
  refine h_sqrt.congr' ?_
  filter_upwards [h_nn_ev] with n hn
  exact Real.sqrt_sq hn

private lemma normalQuantile_log_bound {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {m : ℕ}
    (hm : 0 < m) (hlog_ge1 : 1 ≤ Real.log ((m : ℝ) + 2)) :
    Ch06.normalQuantile (1 - α / (2 * (m : ℝ))) ^ 2 ≤
      2 * (1 + Real.log α⁻¹) * Real.log ((m : ℝ) + 2) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hz_sq := normalQuantile_sq_le hα hm
  have hα_inv_ge1 : 1 ≤ α⁻¹ := (one_le_inv₀ hα.1).mpr hα.2.le
  have hlog_α_nn : 0 ≤ Real.log α⁻¹ := Real.log_nonneg hα_inv_ge1
  have hm_div_le : (m : ℝ) / α ≤ ((m : ℝ) + 2) * α⁻¹ := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_two)
      (inv_nonneg.mpr hα.1.le)
  calc Ch06.normalQuantile (1 - α / (2 * (m : ℝ))) ^ 2
      ≤ 2 * Real.log ((m : ℝ) / α) := hz_sq
    _ ≤ 2 * Real.log (((m : ℝ) + 2) * α⁻¹) :=
        mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos hm_pos hα.1) hm_div_le) zero_le_two
    _ = 2 * (Real.log ((m : ℝ) + 2) + Real.log α⁻¹) := by
        rw [Real.log_mul (by positivity) (inv_ne_zero hα.1.ne')]
    _ ≤ 2 * (Real.log ((m : ℝ) + 2) + Real.log α⁻¹ * Real.log ((m : ℝ) + 2)) := by
        gcongr
        exact le_mul_of_one_le_right hlog_α_nn hlog_ge1
    _ = 2 * (1 + Real.log α⁻¹) * Real.log ((m : ℝ) + 2) := by ring

private lemma histogram_bin_tail_growing_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {f : ℝ → ℝ} {X : ℕ → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i))
    (hX_law : ∀ i, P.map (X i) = ν) (hX_indep : iIndepFun X P)
    (hf : TauCeti.HasDensity ν volume f) {f_min f_max : ℝ} (hf_min_pos : 0 < f_min)
    (hf_max_pos : 0 < f_max) (hf_bounds : ∀ t ∈ Set.Icc (0 : ℝ) 1, f_min ≤ f t ∧ f t ≤ f_max)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hm_ge_2fmax : 2 * f_max ≤ m) (j : Fin m) :
    let z : ℝ := Ch06.normalQuantile (1 - α / (2 * (m : ℝ)))
    let δ_n : ℝ := z ^ 2 / (4 * √(n : ℝ) * √(f_min / (2 * (m : ℝ))))
    P.real {ω | histConfidenceHalfWidth m n α <
        |√(histBinProbHat m (fun i : Fin n ↦ X i ω) j / binWidth m) -
            √(histBinProb ν m j / binWidth m)|} ≤
      α / (m : ℝ) + δ_n + (33 / 2 : ℝ) * (√2 / √f_min) * √((m : ℝ) / (n : ℝ)) := by
  intro z δ_n
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm_ge1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have hα2m_le : α / (2 * (m : ℝ)) ≤ α / 2 :=
    div_le_div_of_nonneg_left hα.1.le two_pos (by linarith [hm_ge1])
  have hα2m_pos : 0 < α / (2 * (m : ℝ)) := div_pos hα.1 (by positivity)
  have hu : 1 - α / (2 * (m : ℝ)) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by linarith [hα.2], by linarith⟩
  have hz_pos : 0 < z := Ch06.normalQuantile_pos (by linarith [hα.2]) (by linarith)
  have hcdf_z : 1 - cdf (gaussianReal 0 1) z = α / (2 * (m : ℝ)) := by
    dsimp only [z]
    rw [Ch06.normalQuantile, TauCeti.Probability.cdf_quantile_gaussianReal 0 one_ne_zero hu]
    ring
  have hcdf_neg_z : cdf (gaussianReal 0 1) (-z) = α / (2 * (m : ℝ)) := by
    rw [TauCeti.Probability.cdf_gaussianReal_zero_one_neg, hcdf_z]
  have hδ_nn : 0 ≤ δ_n := by positivity
  set p_j : ℝ := histBinProb ν m j
  have hp_bounds := histBinProb_bounds_of_bounds hm hf hf_bounds j
  have hp_lo : f_min / (m : ℝ) ≤ p_j := hp_bounds.1
  have hp_hi : p_j ≤ f_max / (m : ℝ) := hp_bounds.2
  have hp_pos : 0 < p_j := lt_of_lt_of_le (div_pos hf_min_pos hm_pos) hp_lo
  have hp_le_half : p_j ≤ 1 / 2 := by
    calc p_j ≤ f_max / (m : ℝ) := hp_hi
      _ ≤ f_max / (2 * f_max) :=
          div_le_div_of_nonneg_left hf_max_pos.le (by positivity) hm_ge_2fmax
      _ = 1 / 2 := by field_simp [hf_max_pos.ne']
  have h1p_ge : 1 / 2 ≤ 1 - p_j := by linarith
  have h1p_pos : 0 < 1 - p_j := by linarith
  have h1p_le : 1 - p_j ≤ 1 := by linarith
  set σ_j : ℝ := √(p_j * (1 - p_j))
  have hσ_pos : 0 < σ_j := Real.sqrt_pos.mpr (mul_pos hp_pos h1p_pos)
  have hσ_ge : √(f_min / (2 * (m : ℝ))) ≤ σ_j := by
    refine Real.sqrt_le_sqrt ?_
    calc f_min / (2 * (m : ℝ)) = (f_min / (m : ℝ)) * (1 / 2) := by ring
      _ ≤ p_j * (1 - p_j) := mul_le_mul hp_lo h1p_ge (by norm_num) hp_pos.le
  set Y : Fin n → Ω → ℝ := fun i ω ↦ (histBin m j).indicator (1 : ℝ → ℝ) (X i ω)
  have hind_meas : Measurable ((histBin m j).indicator (1 : ℝ → ℝ)) :=
    measurable_one.indicator (measurableSet_histBin m j)
  have hY_meas (i : Fin n) : Measurable (Y i) := hind_meas.comp (hX_meas i.val)
  have hY3 : MemLp (Y ⟨0, hn⟩) 3 P := by
    refine MemLp.of_bound (hY_meas ⟨0, hn⟩).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
    by_cases hxi : X 0 ω ∈ histBin m j <;> simp [Y, hxi]
  have hY_mean : P[Y ⟨0, hn⟩] = p_j := by
    rw [← integral_map (hX_meas 0).aemeasurable hind_meas.aestronglyMeasurable, hX_law 0,
      integral_indicator_one (measurableSet_histBin m j)]
    rfl
  have hY_mem2 : MemLp (Y ⟨0, hn⟩) 2 P :=
    hY3.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 3)
  have hY_var : Var[Y ⟨0, hn⟩; P] = σ_j ^ 2 := by
    rw [Ch03.variance_eq_sub_sq hY_mem2, hY_mean]
    have hsq : (fun ω ↦ (Y ⟨0, hn⟩ ω) ^ 2) = Y ⟨0, hn⟩ := by
      ext ω
      by_cases hxi : X 0 ω ∈ histBin m j <;> simp [Y, hxi]
    change P[fun ω ↦ (Y ⟨0, hn⟩ ω) ^ 2] - p_j ^ 2 = σ_j ^ 2
    rw [hsq, hY_mean, Real.sq_sqrt (mul_pos hp_pos h1p_pos).le]
    ring
  have hY_indep : iIndepFun Y P :=
    (hX_indep.precomp Fin.val_injective).comp
      (fun _ ↦ (histBin m j).indicator (1 : ℝ → ℝ)) (fun _ ↦ hind_meas)
  have hY_ident (i : Fin n) : IdentDistrib (Y i) (Y ⟨0, hn⟩) P P :=
    { aemeasurable_fst := (hY_meas i).aemeasurable
      aemeasurable_snd := (hY_meas ⟨0, hn⟩).aemeasurable
      map_eq := by
        change Measure.map (((histBin m j).indicator 1) ∘ X i.val) P =
          Measure.map (((histBin m j).indicator 1) ∘ X 0) P
        rw [← Measure.map_map hind_meas (hX_meas i.val),
          ← Measure.map_map hind_meas (hX_meas 0), hX_law i.val, hX_law 0] }
  have hρ_le : (∫ ω, |Y ⟨0, hn⟩ ω - P[Y ⟨0, hn⟩]| ^ 3 ∂P) ≤ σ_j ^ 2 := by
    rw [hY_mean]
    have h_pt (ω : Ω) : |Y ⟨0, hn⟩ ω - p_j| ^ 3 ≤ (Y ⟨0, hn⟩ ω - p_j) ^ 2 := by
      have h_abs_le1 : |Y ⟨0, hn⟩ ω - p_j| ≤ 1 := by
        rw [abs_le]
        by_cases hxi : X 0 ω ∈ histBin m j
        · simp only [Y, Set.indicator_of_mem hxi, Pi.one_apply]
          constructor <;> linarith [hp_pos, hp_le_half]
        · simp only [Y, Set.indicator_of_notMem hxi]
          constructor <;> linarith [hp_pos, hp_le_half]
      calc |Y ⟨0, hn⟩ ω - p_j| ^ 3
          = |Y ⟨0, hn⟩ ω - p_j| * |Y ⟨0, hn⟩ ω - p_j| ^ 2 := by ring
        _ ≤ 1 * |Y ⟨0, hn⟩ ω - p_j| ^ 2 :=
            mul_le_mul_of_nonneg_right h_abs_le1 (sq_nonneg _)
        _ = (Y ⟨0, hn⟩ ω - p_j) ^ 2 := by rw [one_mul, sq_abs]
    have h3_int : Integrable (fun ω ↦ |Y ⟨0, hn⟩ ω - p_j| ^ 3) P := by
      simpa [hY_mean] using (hY3.sub (memLp_const P[Y ⟨0, hn⟩])).integrable_norm_pow'
    have h2_int : Integrable (fun ω ↦ (Y ⟨0, hn⟩ ω - p_j) ^ 2) P := by
      simpa [hY_mean] using (hY_mem2.sub (memLp_const P[Y ⟨0, hn⟩])).integrable_sq
    calc ∫ ω, |Y ⟨0, hn⟩ ω - p_j| ^ 3 ∂P
        ≤ ∫ ω, (Y ⟨0, hn⟩ ω - p_j) ^ 2 ∂P := integral_mono h3_int h2_int h_pt
      _ = Var[Y ⟨0, hn⟩; P] := by
          rw [← hY_mean, variance_eq_integral hY_mem2.aemeasurable]
      _ = σ_j ^ 2 := hY_var
  have h_be_bound :
      (33 / 4 : ℝ) * (∫ ω, |Y ⟨0, hn⟩ ω - p_j| ^ 3 ∂P) / (√(n : ℝ) * σ_j ^ 3) ≤
        (33 / 4 : ℝ) * (√2 / √f_min) * √((m : ℝ) / (n : ℝ)) := by
    rw [← hY_mean]
    have h1 :
        (33 / 4 : ℝ) * (∫ ω, |Y ⟨0, hn⟩ ω - P[Y ⟨0, hn⟩]| ^ 3 ∂P) / (√(n : ℝ) * σ_j ^ 3) ≤
          (33 / 4 : ℝ) * σ_j ^ 2 / (√(n : ℝ) * σ_j ^ 3) := by
      gcongr
    have h2 :
        (33 / 4 : ℝ) * σ_j ^ 2 / (√(n : ℝ) * σ_j ^ 3) =
          (33 / 4 : ℝ) / (√(n : ℝ) * σ_j) := by
      field_simp [hσ_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne']
    have h3 :
        (33 / 4 : ℝ) / (√(n : ℝ) * σ_j) ≤
          (33 / 4 : ℝ) / (√(n : ℝ) * √(f_min / (2 * (m : ℝ)))) := by
      gcongr
    have h4 :
        (33 / 4 : ℝ) / (√(n : ℝ) * √(f_min / (2 * (m : ℝ)))) =
          (33 / 4 : ℝ) * (√2 / √f_min) * √((m : ℝ) / (n : ℝ)) := by
      rw [Real.sqrt_div hf_min_pos.le, Real.sqrt_mul zero_le_two, Real.sqrt_div hm_pos.le]
      have hsqn_ne : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
      have hsqm_ne : √(m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
      have hsqf_ne : √f_min ≠ 0 := (Real.sqrt_pos.mpr hf_min_pos).ne'
      have hsq2_ne : √2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
      field_simp [hsqn_ne, hsqm_ne, hsqf_ne, hsq2_ne]
    linarith [h1, h2, h3, h4]
  set Z_j : Ω → ℝ :=
    fun ω ↦ √(n : ℝ) * (((n : ℝ)⁻¹ * ∑ i : Fin n, Y i ω) - p_j) / σ_j
  have hZ_meas : Measurable Z_j := by
    refine (((Finset.measurable_sum _ fun i _ ↦ hY_meas i).const_mul _).sub_const _
      |>.const_mul _).div_const _
  have hbe_up := Ch05.berry_esseen_pointwise hn hY3 hσ_pos hY_var hY_indep hY_ident z
  have hbe_lo := Ch05.berry_esseen_pointwise hn hY3 hσ_pos hY_var hY_indep hY_ident (-z + δ_n)
  rw [hY_mean] at hbe_up hbe_lo
  have h_up_tail :
      P.real {ω | z < Z_j ω} ≤
        α / (2 * (m : ℝ)) + (33 / 4 : ℝ) * (√2 / √f_min) * √((m : ℝ) / (n : ℝ)) := by
    have hcompl : {ω | z < Z_j ω} = {ω | Z_j ω ≤ z}ᶜ := by
      ext ω
      simp [not_le]
    have hmeas_le : MeasurableSet {ω | Z_j ω ≤ z} := hZ_meas measurableSet_Iic
    rw [hcompl, measureReal_compl hmeas_le, probReal_univ]
    have hle_cdf := (abs_sub_le_iff.mp hbe_up).2
    change cdf (gaussianReal 0 1) z - P.real {ω | Z_j ω ≤ z} ≤ _ at hle_cdf
    have hbe_sub := hle_cdf.trans h_be_bound
    linarith [hcdf_z]
  have h_lo_tail :
      P.real {ω | Z_j ω ≤ -z + δ_n} ≤
        α / (2 * (m : ℝ)) + δ_n +
          (33 / 4 : ℝ) * (√2 / √f_min) * √((m : ℝ) / (n : ℝ)) := by
    have hle_cdf := (abs_sub_le_iff.mp hbe_lo).1
    change P.real {ω | Z_j ω ≤ -z + δ_n} - cdf (gaussianReal 0 1) (-z + δ_n) ≤ _ at hle_cdf
    have hmvt : cdf (gaussianReal 0 1) (-z + δ_n) - cdf (gaussianReal 0 1) (-z) ≤ δ_n := by
      simpa using cdf_gaussianReal_sub_le (by linarith [hδ_nn] : -z ≤ -z + δ_n)
    have hbe_sub := hle_cdf.trans h_be_bound
    linarith [hcdf_neg_z, hmvt]
  have h_sub_union :
      {ω | histConfidenceHalfWidth m n α <
          |√(histBinProbHat m (fun i : Fin n ↦ X i ω) j / binWidth m) -
              √(histBinProb ν m j / binWidth m)|} ⊆
        {ω | z < Z_j ω} ∪ {ω | Z_j ω ≤ -z + δ_n} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    set p_hat : ℝ := histBinProbHat m (fun i : Fin n ↦ X i ω) j
    have hp_hat_nn : 0 ≤ p_hat := by
      dsimp only [p_hat, histBinProbHat, histCount]
      exact mul_nonneg (inv_nonneg.mpr hn_pos.le)
        (Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    have h_Z_eq : Z_j ω = √(n : ℝ) * (p_hat - p_j) / σ_j := by
      dsimp only [Z_j, p_hat, histBinProbHat, histCount, Y]
    set Δ : ℝ := z / (2 * √(n : ℝ))
    have hΔ_pos : 0 < Δ := div_pos hz_pos (mul_pos two_pos (Real.sqrt_pos.mpr hn_pos))
    have h_rw1 :
        √(p_hat / binWidth m) - √(p_j / binWidth m) = √(m : ℝ) * (√p_hat - √p_j) := by
      unfold binWidth
      rw [div_inv_eq_mul, div_inv_eq_mul, Real.sqrt_mul hp_hat_nn, Real.sqrt_mul hp_pos.le]
      ring
    have h_rw2 : histConfidenceHalfWidth m n α = √(m : ℝ) * Δ := by
      unfold histConfidenceHalfWidth binWidth
      rw [Real.sqrt_mul hn_pos.le, Real.sqrt_inv]
      dsimp only [z, Δ]
      have hsqn_ne : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
      have hsqm_ne : √(m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
      field_simp [hsqn_ne, hsqm_ne]
    rw [h_rw1, abs_mul, abs_of_pos (Real.sqrt_pos.mpr hm_pos), h_rw2] at hω
    have hΔ_lt : Δ < |√p_hat - √p_j| := lt_of_mul_lt_mul_left hω (Real.sqrt_nonneg _)
    have h1p_sqrt_le : √(1 - p_j) ≤ 1 := Real.sqrt_le_one.mpr h1p_le
    have h1p_sqrt_pos : 0 < √(1 - p_j) := Real.sqrt_pos.mpr h1p_pos
    have hp_sqrt_pos : 0 < √p_j := Real.sqrt_pos.mpr hp_pos
    have hσ_fac : σ_j = √p_j * √(1 - p_j) := Real.sqrt_mul hp_pos.le (1 - p_j)
    have hz_eq_Δ : 2 * √(n : ℝ) * Δ = z := by
      dsimp only [Δ]
      field_simp [(Real.sqrt_pos.mpr hn_pos).ne']
    rcases lt_abs.mp hΔ_lt with hup | hlo
    · left
      have hlt_sq : (√p_j + Δ) ^ 2 < √p_hat ^ 2 :=
        pow_lt_pow_left₀ (by linarith) (by positivity) (by norm_num)
      rw [Real.sq_sqrt hp_hat_nn] at hlt_sq
      have hsq_exp : (√p_j + Δ) ^ 2 = p_j + 2 * √p_j * Δ + Δ ^ 2 := by
        rw [add_sq, Real.sq_sqrt hp_pos.le]
      have hdiff_gt : 2 * √p_j * Δ < p_hat - p_j := by nlinarith [sq_nonneg Δ]
      rw [h_Z_eq]
      have h1 : z ≤ z / √(1 - p_j) :=
        le_div_iff₀ h1p_sqrt_pos |>.mpr (mul_le_of_le_one_right hz_pos.le h1p_sqrt_le)
      have h2 : z / √(1 - p_j) = √(n : ℝ) * (2 * √p_j * Δ) / σ_j := by
        rw [hσ_fac, ← hz_eq_Δ]
        field_simp [hp_sqrt_pos.ne', h1p_sqrt_pos.ne']
      have h3 : √(n : ℝ) * (2 * √p_j * Δ) / σ_j < √(n : ℝ) * (p_hat - p_j) / σ_j :=
        div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hdiff_gt (Real.sqrt_pos.mpr hn_pos))
          hσ_pos
      linarith
    · right
      have h_pos_sub : 0 < √p_j - Δ := lt_of_le_of_lt (Real.sqrt_nonneg p_hat) (by linarith)
      have hlt_sq : √p_hat ^ 2 < (√p_j - Δ) ^ 2 :=
        pow_lt_pow_left₀ (by linarith) (Real.sqrt_nonneg _) (by norm_num)
      rw [Real.sq_sqrt hp_hat_nn] at hlt_sq
      have hsq_exp : (√p_j - Δ) ^ 2 = p_j - 2 * √p_j * Δ + Δ ^ 2 := by
        rw [sub_sq, Real.sq_sqrt hp_pos.le]
      have hdiff_lt : p_hat - p_j < -2 * √p_j * Δ + Δ ^ 2 := by linarith
      rw [h_Z_eq]
      have h_main :
          √(n : ℝ) * (p_hat - p_j) / σ_j < -z / √(1 - p_j) + √(n : ℝ) * Δ ^ 2 / σ_j := by
        have h1 :
            √(n : ℝ) * (p_hat - p_j) / σ_j < √(n : ℝ) * (-2 * √p_j * Δ + Δ ^ 2) / σ_j :=
          div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hdiff_lt (Real.sqrt_pos.mpr hn_pos))
            hσ_pos
        have h2 :
            √(n : ℝ) * (-2 * √p_j * Δ + Δ ^ 2) / σ_j =
              -z / √(1 - p_j) + √(n : ℝ) * Δ ^ 2 / σ_j := by
          rw [hσ_fac, ← hz_eq_Δ]
          field_simp [hp_sqrt_pos.ne', h1p_sqrt_pos.ne']
        linarith
      have h_neg_z : -z / √(1 - p_j) ≤ -z := by
        have h1 : z ≤ z / √(1 - p_j) :=
          le_div_iff₀ h1p_sqrt_pos |>.mpr (mul_le_of_le_one_right hz_pos.le h1p_sqrt_le)
        calc -z / √(1 - p_j) = -(z / √(1 - p_j)) := by ring
          _ ≤ -z := neg_le_neg h1
      have h_err_term : √(n : ℝ) * Δ ^ 2 / σ_j ≤ δ_n := by
        have heq : √(n : ℝ) * Δ ^ 2 / σ_j = z ^ 2 / (4 * √(n : ℝ) * σ_j) := by
          dsimp only [Δ]
          have hsqn_ne : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
          field_simp [hsqn_ne, hσ_pos.ne']
          norm_num
        rw [heq]
        dsimp only [δ_n]
        gcongr
      linarith
  calc P.real {ω | histConfidenceHalfWidth m n α <
          |√(histBinProbHat m (fun i : Fin n ↦ X i ω) j / binWidth m) -
              √(histBinProb ν m j / binWidth m)|}
      ≤ P.real ({ω | z < Z_j ω} ∪ {ω | Z_j ω ≤ -z + δ_n}) := measureReal_mono h_sub_union
    _ ≤ P.real {ω | z < Z_j ω} + P.real {ω | Z_j ω ≤ -z + δ_n} := measureReal_union_le _ _
    _ ≤ (α / (2 * (m : ℝ)) + (33 / 4 : ℝ) * (√2 / √f_min) * √((m : ℝ) / (n : ℝ))) +
          (α / (2 * (m : ℝ)) + δ_n +
            (33 / 4 : ℝ) * (√2 / √f_min) * √((m : ℝ) / (n : ℝ))) :=
        add_le_add h_up_tail h_lo_tail
    _ = α / (m : ℝ) + δ_n + (33 / 2 : ℝ) * (√2 / √f_min) * √((m : ℝ) / (n : ℝ)) := by ring

/-- **Simultaneous Growing-Bin Variance-Stabilized Histogram Confidence Band**
(Wasserman, Theorem 20.10):
For i.i.d. draws `X : ℕ → Ω → ℝ` from a density `f` bounded uniformly away from `0` and `∞`
on `[0, 1]` (`0 < f_min ≤ f(t) ≤ f_max`), `α ∈ (0, 1)`, and a growing bin schedule `m_n → ∞`
with `m_n^3 (log(m_n + 2))^2 / n → 0`, the variance-stabilized square-root band
`[histBandLower (m n) α, histBandUpper (m n) α]` has measurable coverage events and achieves
simultaneous asymptotic coverage `≥ 1 - α` for `histMeanDensity ν (m n)` on `[0, 1]`. -/
theorem histogram_confidence_band_growing_asymptotic {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure ℝ} {f : ℝ → ℝ}
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i)) (hX_law : ∀ i, P.map (X i) = ν)
    (hX_indep : iIndepFun X P) (hf : TauCeti.HasDensity ν volume f)
    {f_min f_max : ℝ} (hf_min_pos : 0 < f_min)
    (hf_bounds : ∀ t ∈ Set.Icc (0 : ℝ) 1, f_min ≤ f t ∧ f t ≤ f_max)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (m : ℕ → ℕ)
    (hm_tend : Tendsto m atTop atTop)
    (hm_rate : Tendsto (fun n ↦ ((m n : ℝ) ^ 3 * (Real.log ((m n : ℝ) + 2)) ^ 2) / (n : ℝ))
      atTop (𝓝 0)) :
    (∀ n, MeasurableSet {ω | ∀ t ∈ Set.Icc (0 : ℝ) 1,
      histMeanDensity ν (m n) t ∈ Set.Icc
        (histBandLower (m n) α (fun i : Fin n ↦ X i ω) t)
        (histBandUpper (m n) α (fun i : Fin n ↦ X i ω) t)}) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop,
        1 - α - ε ≤ P.real {ω | ∀ t ∈ Set.Icc (0 : ℝ) 1,
          histMeanDensity ν (m n) t ∈ Set.Icc
            (histBandLower (m n) α (fun i : Fin n ↦ X i ω) t)
            (histBandUpper (m n) α (fun i : Fin n ↦ X i ω) t)} := by
  have hprob_nu : IsProbabilityMeasure ν := by
    have hmap : IsProbabilityMeasure (P.map (X 0)) := inferInstance
    rwa [hX_law 0] at hmap
  have hevent_eq (n : ℕ) (hm : 0 < m n) :
      {ω | ∀ t ∈ Set.Icc (0 : ℝ) 1,
          histMeanDensity ν (m n) t ∈ Set.Icc
            (histBandLower (m n) α (fun i : Fin n ↦ X i ω) t)
            (histBandUpper (m n) α (fun i : Fin n ↦ X i ω) t)} =
        ⋂ j : Fin (m n), {ω |
          |√(histBinProbHat (m n) (fun i : Fin n ↦ X i ω) j / binWidth (m n)) -
              √(histBinProb ν (m n) j / binWidth (m n))| ≤
            histConfidenceHalfWidth (m n) n α} := by
    have hm_pos : (0 : ℝ) < m n := Nat.cast_pos.mpr hm
    have hm_ge1 : (1 : ℝ) ≤ m n := Nat.one_le_cast.mpr hm
    have hα2m_le : α / (2 * (m n : ℝ)) ≤ α / 2 :=
      div_le_div_of_nonneg_left hα.1.le two_pos (by linarith [hm_ge1])
    have hα2m_pos : 0 < α / (2 * (m n : ℝ)) := div_pos hα.1 (by positivity)
    have hz_pos : 0 < Ch06.normalQuantile (1 - α / (2 * (m n : ℝ))) :=
      Ch06.normalQuantile_pos (by linarith [hα.2]) (by linarith)
    have hc_nn : 0 ≤ histConfidenceHalfWidth (m n) n α := by
      unfold histConfidenceHalfWidth
      exact div_nonneg hz_pos.le (by positivity)
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro h j
      have ht_mem : ((j.val : ℝ) + 1 / 2) * binWidth (m n) ∈ histBin (m n) j := by
        unfold histBin
        have hj1 : (j.val : ℝ) + 1 / 2 ≤ (j.val + 1 : ℕ) := by push_cast; linarith
        split_ifs with h0
        · refine ⟨mul_nonneg (by positivity) (inv_nonneg.mpr hm_pos.le), ?_⟩
          have : (j.val : ℝ) + 1 / 2 ≤ 1 := by simp [h0]; norm_num
          exact mul_le_of_le_one_left (inv_nonneg.mpr hm_pos.le) this
        · refine ⟨?_, ?_⟩
          · exact mul_lt_mul_of_pos_right (by linarith) (inv_pos.mpr hm_pos)
          · exact mul_le_mul_of_nonneg_right hj1 (inv_nonneg.mpr hm_pos.le)
      have h_at := h (((j.val : ℝ) + 1 / 2) * binWidth (m n)) (histBin_subset_Icc hm j ht_mem)
      dsimp only [histBandLower, histBandUpper] at h_at
      rw [histMeanDensity_apply_of_mem ht_mem, histogramEstimator_apply_of_mem (m n) _ ht_mem]
        at h_at
      have hfb : 0 ≤ histBinProb ν (m n) j / binWidth (m n) :=
        div_nonneg measureReal_nonneg (inv_nonneg.mpr hm_pos.le)
      have hfh : 0 ≤ histBinProbHat (m n) (fun i : Fin n ↦ X i ω) j / binWidth (m n) := by
        have h_est := histogramEstimator_nonneg (m n) (fun i : Fin n ↦ X i ω)
          (((j.val : ℝ) + 1 / 2) * binWidth (m n))
        rwa [histogramEstimator_apply_of_mem (m n) _ ht_mem] at h_est
      exact (mem_histBand_iff_abs_sqrt_le hfb hfh hc_nn).mp h_at
    · intro hj t ht
      have ht_icc : t ∈ ⋃ j : Fin (m n), histBin (m n) j := by
        rw [iUnion_histBin_eq_Icc hm]
        exact ht
      obtain ⟨j, htj⟩ := Set.mem_iUnion.mp ht_icc
      dsimp only [histBandLower, histBandUpper]
      rw [histMeanDensity_apply_of_mem htj, histogramEstimator_apply_of_mem (m n) _ htj]
      have hfb : 0 ≤ histBinProb ν (m n) j / binWidth (m n) :=
        div_nonneg measureReal_nonneg (inv_nonneg.mpr hm_pos.le)
      have hfh : 0 ≤ histBinProbHat (m n) (fun i : Fin n ↦ X i ω) j / binWidth (m n) := by
        have := histogramEstimator_nonneg (m n) (fun i : Fin n ↦ X i ω) t
        rwa [histogramEstimator_apply_of_mem (m n) _ htj] at this
      exact (mem_histBand_iff_abs_sqrt_le hfb hfh hc_nn).mpr (hj j)
  have hmeas_all (n : ℕ) :
      MeasurableSet {ω | ∀ t ∈ Set.Icc (0 : ℝ) 1,
        histMeanDensity ν (m n) t ∈ Set.Icc
          (histBandLower (m n) α (fun i : Fin n ↦ X i ω) t)
          (histBandUpper (m n) α (fun i : Fin n ↦ X i ω) t)} := by
    by_cases hm0 : m n = 0
    · have huniv :
          {ω | ∀ t ∈ Set.Icc (0 : ℝ) 1,
            histMeanDensity ν (m n) t ∈ Set.Icc
              (histBandLower (m n) α (fun i : Fin n ↦ X i ω) t)
              (histBandUpper (m n) α (fun i : Fin n ↦ X i ω) t)} = Set.univ := by
        ext ω
        simp [hm0, histMeanDensity, histBandLower, histBandUpper, histogramEstimator,
          histConfidenceHalfWidth, binWidth]
      rw [huniv]
      exact MeasurableSet.univ
    · have hm : 0 < m n := Nat.pos_of_ne_zero hm0
      rw [hevent_eq n hm]
      refine MeasurableSet.iInter fun j ↦ ?_
      have hm_hat : Measurable fun ω ↦ histBinProbHat (m n) (fun i : Fin n ↦ X i ω) j := by
        unfold histBinProbHat histCount
        refine (Finset.measurable_sum _ fun i _ ↦ ?_).const_mul _
        exact (measurable_one.indicator (measurableSet_histBin (m n) j)).comp (hX_meas i.val)
      exact measurableSet_le
        (continuous_abs.measurable.comp ((hm_hat.div_const _).sqrt.sub_const _))
        measurable_const
  refine ⟨hmeas_all, fun ε hε ↦ ?_⟩
  have hf_max_pos : 0 < f_max := by
    have h0 := hf_bounds 0 ⟨le_rfl, zero_le_one⟩
    linarith
  set M₀ : ℕ := max 2 (Nat.ceil (2 * f_max))
  have hm_ev_M : ∀ᶠ n in atTop, M₀ ≤ m n := hm_tend.eventually (eventually_ge_atTop M₀)
  have hm_ev_e : ∀ᶠ n in atTop, Real.exp 1 ≤ (m n : ℝ) + 2 :=
    ((tendsto_natCast_atTop_atTop.comp hm_tend).eventually
      (eventually_ge_atTop (Real.exp 1))).mono fun _ hn ↦ by
        dsimp only [Function.comp_apply] at hn; linarith
  set C_err : ℝ :=
    (√2 / (2 * √f_min)) * (1 + Real.log α⁻¹) + (33 / 2 : ℝ) * (√2 / √f_min)
  have hC_err_nn : 0 ≤ C_err := by
    have h1 : 0 ≤ 1 + Real.log α⁻¹ := by
      have : 0 ≤ Real.log α⁻¹ := Real.log_nonneg ((one_le_inv₀ hα.1).mpr hα.2.le)
      linarith
    positivity
  have h_rate_sqrt :
      Tendsto (fun n ↦ √(((m n : ℝ) ^ 3 * (Real.log ((m n : ℝ) + 2)) ^ 2) / (n : ℝ)))
        atTop (𝓝 0) := by
    simpa [Real.sqrt_zero] using hm_rate.sqrt
  have h_err_tend :
      Tendsto (fun n ↦ C_err * √(((m n : ℝ) ^ 3 * (Real.log ((m n : ℝ) + 2)) ^ 2) / (n : ℝ)))
        atTop (𝓝 0) := by
    simpa using h_rate_sqrt.const_mul C_err
  have h_err_ev :
      ∀ᶠ n in atTop,
        C_err * √(((m n : ℝ) ^ 3 * (Real.log ((m n : ℝ) + 2)) ^ 2) / (n : ℝ)) ≤ ε :=
    (tendsto_order.1 h_err_tend).2 ε hε |>.mono fun _ h ↦ h.le
  filter_upwards [eventually_ge_atTop 1, hm_ev_M, hm_ev_e, h_err_ev]
    with n hn1 hmM hlog_e hε_bound
  have hn : 0 < n := by omega
  have hm : 0 < m n := lt_of_lt_of_le (by omega : 0 < M₀) hmM
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm_pos : (0 : ℝ) < m n := Nat.cast_pos.mpr hm
  have hm_ge_2fmax : 2 * f_max ≤ m n := by
    have : Nat.ceil (2 * f_max) ≤ m n := (le_max_right _ _).trans hmM
    exact (Nat.le_ceil _).trans (by exact_mod_cast this)
  have hlog_ge1 : 1 ≤ Real.log ((m n : ℝ) + 2) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log ((m n : ℝ) + 2) := Real.log_le_log (Real.exp_pos 1) hlog_e
  set z : ℝ := Ch06.normalQuantile (1 - α / (2 * (m n : ℝ)))
  set δ_n : ℝ := z ^ 2 / (4 * √(n : ℝ) * √(f_min / (2 * (m n : ℝ))))
  have hz_sq_bound := normalQuantile_log_bound hα hm hlog_ge1
  have hsqrt_mn3 :
      √((m n : ℝ) ^ 3 / (n : ℝ)) ≤
        √(((m n : ℝ) ^ 3 * (Real.log ((m n : ℝ) + 2)) ^ 2) / (n : ℝ)) := by
    refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ hn_pos.le)
    exact le_mul_of_one_le_right (pow_nonneg hm_pos.le 3) (one_le_pow₀ hlog_ge1)
  have hm_sqrt_mn :
      (m n : ℝ) * √((m n : ℝ) / (n : ℝ)) = √((m n : ℝ) ^ 3 / (n : ℝ)) := by
    calc (m n : ℝ) * √((m n : ℝ) / (n : ℝ))
        = √((m n : ℝ) ^ 2) * √((m n : ℝ) / (n : ℝ)) := by rw [Real.sqrt_sq hm_pos.le]
      _ = √((m n : ℝ) ^ 2 * ((m n : ℝ) / (n : ℝ))) := (Real.sqrt_mul (sq_nonneg _) _).symm
      _ = √((m n : ℝ) ^ 3 / (n : ℝ)) := by congr 1; ring
  have hm_δ_bound :
      (m n : ℝ) * δ_n ≤
        (√2 / (2 * √f_min)) * (1 + Real.log α⁻¹) *
          √(((m n : ℝ) ^ 3 * (Real.log ((m n : ℝ) + 2)) ^ 2) / (n : ℝ)) := by
    have hδ_rw :
        (m n : ℝ) * δ_n = (√2 / (4 * √f_min)) * z ^ 2 * √((m n : ℝ) ^ 3 / (n : ℝ)) := by
      have hm3 : √((m n : ℝ) ^ 3 / (n : ℝ)) = (m n : ℝ) * √(m n : ℝ) / √(n : ℝ) := by
        rw [Real.sqrt_div (pow_nonneg hm_pos.le 3),
          show (m n : ℝ) ^ 3 = (m n : ℝ) ^ 2 * (m n : ℝ) by ring,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hm_pos.le]
      rw [hm3]
      dsimp only [δ_n]
      rw [Real.sqrt_div hf_min_pos.le, Real.sqrt_mul zero_le_two]
      have hsqn_ne : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
      have hsqm_ne : √(m n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
      have hsqf_ne : √f_min ≠ 0 := (Real.sqrt_pos.mpr hf_min_pos).ne'
      have hsq2_ne : √2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
      field_simp [hsqn_ne, hsqm_ne, hsqf_ne, hsq2_ne]
    have hlog_prod :
        Real.log ((m n : ℝ) + 2) * √((m n : ℝ) ^ 3 / (n : ℝ)) =
          √(((m n : ℝ) ^ 3 * (Real.log ((m n : ℝ) + 2)) ^ 2) / (n : ℝ)) := by
      have hlog_nn : 0 ≤ Real.log ((m n : ℝ) + 2) := by linarith
      calc Real.log ((m n : ℝ) + 2) * √((m n : ℝ) ^ 3 / (n : ℝ))
          = √(Real.log ((m n : ℝ) + 2) ^ 2) * √((m n : ℝ) ^ 3 / (n : ℝ)) := by
            rw [Real.sqrt_sq hlog_nn]
        _ = √(Real.log ((m n : ℝ) + 2) ^ 2 * ((m n : ℝ) ^ 3 / (n : ℝ))) :=
            (Real.sqrt_mul (sq_nonneg _) _).symm
        _ = √(((m n : ℝ) ^ 3 * (Real.log ((m n : ℝ) + 2)) ^ 2) / (n : ℝ)) := by
            congr 1; ring
    calc (m n : ℝ) * δ_n
        = (√2 / (4 * √f_min)) * z ^ 2 * √((m n : ℝ) ^ 3 / (n : ℝ)) := hδ_rw
      _ ≤ (√2 / (4 * √f_min)) * (2 * (1 + Real.log α⁻¹) * Real.log ((m n : ℝ) + 2)) *
            √((m n : ℝ) ^ 3 / (n : ℝ)) := by gcongr
      _ = (√2 / (2 * √f_min)) * (1 + Real.log α⁻¹) *
            (Real.log ((m n : ℝ) + 2) * √((m n : ℝ) ^ 3 / (n : ℝ))) := by ring
      _ = (√2 / (2 * √f_min)) * (1 + Real.log α⁻¹) *
            √(((m n : ℝ) ^ 3 * (Real.log ((m n : ℝ) + 2)) ^ 2) / (n : ℝ)) := by
          rw [hlog_prod]
  have hcompl :
      {ω | ∀ t ∈ Set.Icc (0 : ℝ) 1,
          histMeanDensity ν (m n) t ∈ Set.Icc
            (histBandLower (m n) α (fun i : Fin n ↦ X i ω) t)
            (histBandUpper (m n) α (fun i : Fin n ↦ X i ω) t)}ᶜ =
        ⋃ j : Fin (m n), {ω | histConfidenceHalfWidth (m n) n α <
          |√(histBinProbHat (m n) (fun i : Fin n ↦ X i ω) j / binWidth (m n)) -
            √(histBinProb ν (m n) j / binWidth (m n))|} := by
    rw [hevent_eq n hm, Set.compl_iInter]
    refine Set.iUnion_congr fun j ↦ ?_
    ext ω
    simp [not_le]
  have hfail :
      P.real {ω | ∀ t ∈ Set.Icc (0 : ℝ) 1,
          histMeanDensity ν (m n) t ∈ Set.Icc
            (histBandLower (m n) α (fun i : Fin n ↦ X i ω) t)
            (histBandUpper (m n) α (fun i : Fin n ↦ X i ω) t)}ᶜ ≤ α + ε := by
    rw [hcompl]
    calc P.real (⋃ j : Fin (m n), {ω | histConfidenceHalfWidth (m n) n α <
            |√(histBinProbHat (m n) (fun i : Fin n ↦ X i ω) j / binWidth (m n)) -
              √(histBinProb ν (m n) j / binWidth (m n))|})
        ≤ ∑ j : Fin (m n), P.real {ω | histConfidenceHalfWidth (m n) n α <
            |√(histBinProbHat (m n) (fun i : Fin n ↦ X i ω) j / binWidth (m n)) -
              √(histBinProb ν (m n) j / binWidth (m n))|} :=
          measureReal_iUnion_fintype_le _
      _ ≤ ∑ _j : Fin (m n),
            (α / (m n : ℝ) + δ_n + (33 / 2 : ℝ) * (√2 / √f_min) * √((m n : ℝ) / (n : ℝ))) :=
          Finset.sum_le_sum fun j _ ↦
            histogram_bin_tail_growing_bound hX_meas hX_law hX_indep hf hf_min_pos hf_max_pos
              hf_bounds hα hn hm hm_ge_2fmax j
      _ = α + (m n : ℝ) * δ_n +
            (33 / 2 : ℝ) * (√2 / √f_min) * ((m n : ℝ) * √((m n : ℝ) / (n : ℝ))) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          field_simp [hm_pos.ne']
      _ = α + (m n : ℝ) * δ_n + (33 / 2 : ℝ) * (√2 / √f_min) * √((m n : ℝ) ^ 3 / (n : ℝ)) := by
          rw [hm_sqrt_mn]
      _ ≤ α + (√2 / (2 * √f_min)) * (1 + Real.log α⁻¹) *
              √(((m n : ℝ) ^ 3 * (Real.log ((m n : ℝ) + 2)) ^ 2) / (n : ℝ)) +
            (33 / 2 : ℝ) * (√2 / √f_min) *
              √(((m n : ℝ) ^ 3 * (Real.log ((m n : ℝ) + 2)) ^ 2) / (n : ℝ)) := by
          gcongr
      _ = α + C_err * √(((m n : ℝ) ^ 3 * (Real.log ((m n : ℝ) + 2)) ^ 2) / (n : ℝ)) := by
          dsimp only [C_err]; ring
      _ ≤ α + ε := by linarith
  rw [measureReal_compl (hmeas_all n), probReal_univ] at hfail
  linarith

/-- Lower bound of the bias-adjusted simultaneous confidence band for the true density `f`
(Wasserman, Theorem 20.10): `max (histBandLower m α x t - L * binWidth m) 0`. -/
noncomputable def histTrueBandLower {n : ℕ} (m : ℕ) (α L : ℝ) (x : Fin n → ℝ) (t : ℝ) : ℝ :=
  max (histBandLower m α x t - L * binWidth m) 0

/-- Upper bound of the bias-adjusted simultaneous confidence band for the true density `f`
(Wasserman, Theorem 20.10): `histBandUpper m α x t + L * binWidth m`. -/
noncomputable def histTrueBandUpper {n : ℕ} (m : ℕ) (α L : ℝ) (x : Fin n → ℝ) (t : ℝ) : ℝ :=
  histBandUpper m α x t + L * binWidth m

private lemma measurableSet_forall_Icc_mem_histBand {Ω : Type*} [MeasurableSpace Ω]
    {f : ℝ → ℝ} (m : ℕ) (lo hi : Ω → ℝ → ℝ)
    {f_lo f_hi : ℝ} (hf_bdd : ∀ t ∈ Set.Icc (0 : ℝ) 1, f_lo ≤ f t ∧ f t ≤ f_hi)
    (h_zero : m = 0 → ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ ω₁ ω₂, lo ω₁ t = lo ω₂ t ∧ hi ω₁ t = hi ω₂ t)
    (h_pos : 0 < m → ∀ j : Fin m, ∃ lo_j hi_j : Ω → ℝ,
      Measurable lo_j ∧ Measurable hi_j ∧
      (∀ ω, ∀ t ∈ histBin m j, lo ω t = lo_j ω ∧ hi ω t = hi_j ω)) :
    MeasurableSet {ω | ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ∈ Set.Icc (lo ω t) (hi ω t)} := by
  by_cases hm0 : m = 0
  · have h_const :
        ∀ ω₁ ω₂ : Ω,
          (∀ t ∈ Set.Icc (0 : ℝ) 1, f t ∈ Set.Icc (lo ω₁ t) (hi ω₁ t)) ↔
          (∀ t ∈ Set.Icc (0 : ℝ) 1, f t ∈ Set.Icc (lo ω₂ t) (hi ω₂ t)) := by
      intro ω₁ ω₂
      refine forall₂_congr fun t ht ↦ ?_
      obtain ⟨h1, h2⟩ := h_zero hm0 t ht ω₁ ω₂
      rw [h1, h2]
    by_cases h_ne : Nonempty Ω
    · obtain ⟨ω₀⟩ := h_ne
      by_cases h0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ∈ Set.Icc (lo ω₀ t) (hi ω₀ t)
      · have : {ω | ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ∈ Set.Icc (lo ω t) (hi ω t)} = Set.univ := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
          exact (h_const ω ω₀).mpr h0
        rw [this]; exact MeasurableSet.univ
      · have : {ω | ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ∈ Set.Icc (lo ω t) (hi ω t)} = ∅ := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          exact fun h ↦ h0 ((h_const ω ω₀).mp h)
        rw [this]; exact MeasurableSet.empty
    · have : {ω | ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ∈ Set.Icc (lo ω t) (hi ω t)} = ∅ := by
        ext ω; exact absurd ⟨ω⟩ h_ne
      rw [this]; exact MeasurableSet.empty
  · have hm : 0 < m := Nat.pos_of_ne_zero hm0
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    choose lo_j hi_j hlo_meas hhi_meas h_eq_bin using h_pos hm
    have hevent :
        {ω | ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ∈ Set.Icc (lo ω t) (hi ω t)} =
          ⋂ j : Fin m, {ω | lo_j j ω ≤ sInf (f '' histBin m j) ∧
            sSup (f '' histBin m j) ≤ hi_j j ω} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_Icc]
      have h_ne_bin (j : Fin m) : (f '' histBin m j).Nonempty := by
        have ht_mem : ((j.val : ℝ) + 1 / 2) * binWidth m ∈ histBin m j := by
          unfold histBin
          have hj1 : (j.val : ℝ) + 1 / 2 ≤ (j.val + 1 : ℕ) := by push_cast; linarith
          split_ifs with h0
          · refine ⟨mul_nonneg (by positivity) (inv_nonneg.mpr hm_pos.le), ?_⟩
            have : (j.val : ℝ) + 1 / 2 ≤ 1 := by simp [h0]; norm_num
            exact mul_le_of_le_one_left (inv_nonneg.mpr hm_pos.le) this
          · refine ⟨?_, ?_⟩
            · exact mul_lt_mul_of_pos_right (by linarith) (inv_pos.mpr hm_pos)
            · exact mul_le_mul_of_nonneg_right hj1 (inv_nonneg.mpr hm_pos.le)
        exact ⟨f _, _, ht_mem, rfl⟩
      have h_bdd_lo (j : Fin m) : BddBelow (f '' histBin m j) :=
        ⟨f_lo, fun y ⟨t, ht, hy⟩ ↦ hy ▸ (hf_bdd t (histBin_subset_Icc hm j ht)).1⟩
      have h_bdd_hi (j : Fin m) : BddAbove (f '' histBin m j) :=
        ⟨f_hi, fun y ⟨t, ht, hy⟩ ↦ hy ▸ (hf_bdd t (histBin_subset_Icc hm j ht)).2⟩
      constructor
      · intro h j
        refine ⟨le_csInf (h_ne_bin j) ?_, csSup_le (h_ne_bin j) ?_⟩
        · rintro y ⟨t, ht, rfl⟩
          rw [← (h_eq_bin j ω t ht).1]
          exact (h t (histBin_subset_Icc hm j ht)).1
        · rintro y ⟨t, ht, rfl⟩
          rw [← (h_eq_bin j ω t ht).2]
          exact (h t (histBin_subset_Icc hm j ht)).2
      · intro hj t ht
        have ht_icc : t ∈ ⋃ j : Fin m, histBin m j := by
          rw [iUnion_histBin_eq_Icc hm]
          exact ht
        obtain ⟨j, htj⟩ := Set.mem_iUnion.mp ht_icc
        obtain ⟨hlo_j, hhi_j⟩ := hj j
        rw [(h_eq_bin j ω t htj).1, (h_eq_bin j ω t htj).2]
        exact ⟨hlo_j.trans (csInf_le (h_bdd_lo j) ⟨t, htj, rfl⟩),
          (le_csSup (h_bdd_hi j) ⟨t, htj, rfl⟩).trans hhi_j⟩
    rw [hevent]
    refine MeasurableSet.iInter fun j ↦ ?_
    exact (measurableSet_le (hlo_meas j) measurable_const).inter
      (measurableSet_le measurable_const (hhi_meas j))

/-- **Asymptotic Simultaneous Confidence Band for the True Density `f`**
(Wasserman, Theorem 20.10):
Under the growing-bin hypotheses of `histogram_confidence_band_growing_asymptotic` together with
global `L`-Lipschitz smoothness of `f` on `[0, 1]`:
1. The bias-enlarged variance-stabilized band `[histTrueBandLower, histTrueBandUpper]` is an
   asymptotic `(1 - α)` simultaneous confidence band for `f` on `[0, 1]`.
2. The deterministic bias + half-width envelope `L * h_n + c_n` converges to `0`.
3. The uniform band width `sup_{t ∈ [0, 1]} (u_n(t) - l_n(t))` converges to `0` in probability. -/
theorem histogram_confidence_band_true_density_asymptotic {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure ℝ} {f : ℝ → ℝ}
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i)) (hX_law : ∀ i, P.map (X i) = ν)
    (hX_indep : iIndepFun X P) (hf : TauCeti.HasDensity ν volume f)
    {f_min f_max L : ℝ} (hf_min_pos : 0 < f_min)
    (hf_bounds : ∀ t ∈ Set.Icc (0 : ℝ) 1, f_min ≤ f t ∧ f t ≤ f_max)
    (hLip : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, |f x - f y| ≤ L * |x - y|)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (m : ℕ → ℕ)
    (hm_tend : Tendsto m atTop atTop)
    (hm_rate : Tendsto (fun n ↦ ((m n : ℝ) ^ 3 * (Real.log ((m n : ℝ) + 2)) ^ 2) / (n : ℝ))
      atTop (𝓝 0)) :
    HasAsymptoticDensityConfidenceBand P f (Set.Icc 0 1)
      (fun n ω t ↦ histTrueBandLower (m n) α L (fun i : Fin n ↦ X i ω) t)
      (fun n ω t ↦ histTrueBandUpper (m n) α L (fun i : Fin n ↦ X i ω) t) α ∧
      Tendsto (fun n ↦ L * binWidth (m n) + histConfidenceHalfWidth (m n) n α)
        Filter.atTop (𝓝 0) ∧
      ∀ δ : ℝ, 0 < δ → Tendsto (fun n ↦ P.real {ω | ∃ t ∈ Set.Icc (0 : ℝ) 1,
        δ ≤ histTrueBandUpper (m n) α L (fun i : Fin n ↦ X i ω) t -
          histTrueBandLower (m n) α L (fun i : Fin n ↦ X i ω) t}) Filter.atTop (𝓝 0) := by
  have hprob_nu : IsProbabilityMeasure ν := by
    have hmap : IsProbabilityMeasure (P.map (X 0)) := inferInstance
    rwa [hX_law 0] at hmap
  have hL0 : 0 ≤ L := by
    have h := hLip 0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩
    have h01 : |(0 : ℝ) - 1| = 1 := by norm_num
    rw [h01, mul_one] at h
    exact le_trans (abs_nonneg _) h
  have h_grow := histogram_confidence_band_growing_asymptotic hX_meas hX_law hX_indep hf
    hf_min_pos hf_bounds hα m hm_tend hm_rate
  have hmeas_true (n : ℕ) :
      MeasurableSet {ω | ∀ t ∈ Set.Icc (0 : ℝ) 1,
        f t ∈ Set.Icc
          (histTrueBandLower (m n) α L (fun i : Fin n ↦ X i ω) t)
          (histTrueBandUpper (m n) α L (fun i : Fin n ↦ X i ω) t)} := by
    refine measurableSet_forall_Icc_mem_histBand (m n)
      (fun ω t ↦ histTrueBandLower (m n) α L (fun i : Fin n ↦ X i ω) t)
      (fun ω t ↦ histTrueBandUpper (m n) α L (fun i : Fin n ↦ X i ω) t) hf_bounds ?_ ?_
    · intro hm0 t _ ω₁ ω₂
      simp [hm0, histTrueBandLower, histTrueBandUpper, histBandLower, histBandUpper,
        histogramEstimator, histConfidenceHalfWidth, binWidth]
    · intro hm j
      have hm_pos : (0 : ℝ) < m n := Nat.cast_pos.mpr hm
      set t_j : ℝ := ((j.val : ℝ) + 1 / 2) * binWidth (m n)
      have hm_hat : Measurable fun ω ↦ histBinProbHat (m n) (fun i : Fin n ↦ X i ω) j := by
        unfold histBinProbHat histCount
        refine (Finset.measurable_sum _ fun i _ ↦ ?_).const_mul _
        exact (measurable_one.indicator (measurableSet_histBin (m n) j)).comp (hX_meas i.val)
      have h_est_meas :
          Measurable fun ω ↦ histBinProbHat (m n) (fun i : Fin n ↦ X i ω) j / binWidth (m n) :=
        hm_hat.div_const _
      refine ⟨fun ω ↦ max ((max (√(histBinProbHat (m n) (fun i : Fin n ↦ X i ω) j /
            binWidth (m n)) - histConfidenceHalfWidth (m n) n α) 0) ^ 2 -
            L * binWidth (m n)) 0,
          fun ω ↦ (√(histBinProbHat (m n) (fun i : Fin n ↦ X i ω) j / binWidth (m n)) +
            histConfidenceHalfWidth (m n) n α) ^ 2 + L * binWidth (m n), ?_, ?_, ?_⟩
      · exact ((h_est_meas.sqrt.sub_const _).max measurable_const |>.pow_const 2
          |>.sub_const _).max measurable_const
      · exact ((h_est_meas.sqrt.add_const _).pow_const 2).add_const _
      · intro ω t ht
        dsimp only [histTrueBandLower, histTrueBandUpper, histBandLower, histBandUpper]
        rw [histogramEstimator_apply_of_mem (m n) _ ht]
        exact ⟨rfl, rfl⟩
  have hcov :
      HasAsymptoticDensityConfidenceBand P f (Set.Icc 0 1)
        (fun n ω t ↦ histTrueBandLower (m n) α L (fun i : Fin n ↦ X i ω) t)
        (fun n ω t ↦ histTrueBandUpper (m n) α L (fun i : Fin n ↦ X i ω) t) α := by
    refine ⟨inferInstance, hmeas_true, fun ε hε ↦ ?_⟩
    filter_upwards [h_grow.2 ε hε, hm_tend.eventually (eventually_ge_atTop 1)]
      with n hcov_n hm1
    have hm : 0 < m n := by omega
    have h_sub :
        {ω | ∀ t ∈ Set.Icc (0 : ℝ) 1,
          histMeanDensity ν (m n) t ∈ Set.Icc
            (histBandLower (m n) α (fun i : Fin n ↦ X i ω) t)
            (histBandUpper (m n) α (fun i : Fin n ↦ X i ω) t)} ⊆
        {ω | ∀ t ∈ Set.Icc (0 : ℝ) 1,
          f t ∈ Set.Icc
            (histTrueBandLower (m n) α L (fun i : Fin n ↦ X i ω) t)
            (histTrueBandUpper (m n) α L (fun i : Fin n ↦ X i ω) t)} := by
      intro ω hω t ht
      obtain ⟨hlo, hhi⟩ := hω t ht
      have hbias := abs_le.mp (histMeanDensity_sub_le_of_lipschitz hm hf hLip ht)
      have hf_nn : 0 ≤ f t := hf_min_pos.le.trans (hf_bounds t ht).1
      refine ⟨max_le (by linarith) hf_nn, ?_⟩
      dsimp only [histTrueBandUpper]
      linarith
    exact hcov_n.trans (measureReal_mono h_sub)
  have hh_tend : Tendsto (fun n ↦ binWidth (m n)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hm_tend)
  have hhw_tend := tendsto_histConfidenceHalfWidth_zero hα m hm_tend hm_rate
  have hwidth_det :
      Tendsto (fun n ↦ L * binWidth (m n) + histConfidenceHalfWidth (m n) n α)
        Filter.atTop (𝓝 0) := by
    simpa using (hh_tend.const_mul L).add hhw_tend
  refine ⟨hcov, hwidth_det, fun δ hδ ↦ ?_⟩
  have hf_max_pos : 0 < f_max := by
    have h0 := hf_bounds 0 ⟨le_rfl, zero_le_one⟩
    linarith
  have hdet_width_tend :
      Tendsto (fun n ↦
        4 * histConfidenceHalfWidth (m n) n α * √(f_max + 1) +
          4 * histConfidenceHalfWidth (m n) n α ^ 2 + 2 * L * binWidth (m n))
        atTop (𝓝 0) := by
    have h1 := (hhw_tend.const_mul 4).mul_const √(f_max + 1)
    have h2 := (hhw_tend.pow 2).const_mul 4
    have h3 := hh_tend.const_mul (2 * L)
    simpa using (h1.add h2).add h3
  have hm_ev_e : ∀ᶠ n in atTop, Real.exp 1 ≤ (m n : ℝ) + 2 :=
    ((tendsto_natCast_atTop_atTop.comp hm_tend).eventually
      (eventually_ge_atTop (Real.exp 1))).mono fun _ hn ↦ by
        dsimp only [Function.comp_apply] at hn; linarith
  have hm3_n_tend : Tendsto (fun n ↦ (m n : ℝ) ^ 3 / (n : ℝ)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hm_rate
      (Eventually.of_forall fun _ ↦ div_nonneg (pow_nonneg (Nat.cast_nonneg _) 3)
        (Nat.cast_nonneg _)) ?_
    filter_upwards [hm_ev_e] with n hlog_e
    have hlog_ge1 : 1 ≤ Real.log ((m n : ℝ) + 2) := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log ((m n : ℝ) + 2) := Real.log_le_log (Real.exp_pos 1) hlog_e
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    exact le_mul_of_one_le_right (pow_nonneg (Nat.cast_nonneg _) 3) (one_le_pow₀ hlog_ge1)
  have hhoeff_tail_tend :
      Tendsto (fun n ↦ 2 * (m n : ℝ) * Real.exp (-2 * (m n : ℝ))) atTop (𝓝 0) := by
    have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    simp only [pow_one] at h1
    have h2 : Tendsto (fun n ↦ (2 * (m n : ℝ)) * Real.exp (-(2 * (m n : ℝ)))) atTop (𝓝 0) :=
      h1.comp ((tendsto_natCast_atTop_atTop.comp hm_tend).const_mul_atTop two_pos)
    refine h2.congr fun n ↦ ?_
    ring_nf
  have h_prob_ub :
      ∀ᶠ n in atTop,
        P.real {ω | ∃ t ∈ Set.Icc (0 : ℝ) 1,
          δ ≤ histTrueBandUpper (m n) α L (fun i : Fin n ↦ X i ω) t -
            histTrueBandLower (m n) α L (fun i : Fin n ↦ X i ω) t} ≤
          2 * (m n : ℝ) * Real.exp (-2 * (m n : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1, hm_tend.eventually (eventually_ge_atTop 1),
      (tendsto_order.1 hdet_width_tend).2 δ hδ,
      (tendsto_order.1 hm3_n_tend).2 1 zero_lt_one] with n hn1 hm1 hdet_lt hm3_lt
    have hn : 0 < n := by omega
    have hm : 0 < m n := by omega
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hm_pos : (0 : ℝ) < m n := Nat.cast_pos.mpr hm
    have hm_ge1 : (1 : ℝ) ≤ m n := Nat.one_le_cast.mpr hm
    have hα2m_le : α / (2 * (m n : ℝ)) ≤ α / 2 :=
      div_le_div_of_nonneg_left hα.1.le two_pos (by linarith [hm_ge1])
    have hα2m_pos : 0 < α / (2 * (m n : ℝ)) := div_pos hα.1 (by positivity)
    have hz_pos : 0 < Ch06.normalQuantile (1 - α / (2 * (m n : ℝ))) :=
      Ch06.normalQuantile_pos (by linarith [hα.2]) (by linarith)
    have hc_nn : 0 ≤ histConfidenceHalfWidth (m n) n α := by
      unfold histConfidenceHalfWidth
      exact div_nonneg hz_pos.le (by positivity)
    have h_sub :
        {ω | ∃ t ∈ Set.Icc (0 : ℝ) 1,
          δ ≤ histTrueBandUpper (m n) α L (fun i : Fin n ↦ X i ω) t -
            histTrueBandLower (m n) α L (fun i : Fin n ↦ X i ω) t} ⊆
          ⋃ j : Fin (m n), {ω | (m n : ℝ)⁻¹ ≤
            |histBinProbHat (m n) (fun i : Fin n ↦ X i ω) j - histBinProb ν (m n) j|} := by
      intro ω ⟨t, ht, hδ_le⟩
      by_contra hnot
      rw [Set.mem_iUnion] at hnot
      push Not at hnot
      simp only [Set.mem_ofPred_eq, not_le] at hnot
      have ht_icc : t ∈ ⋃ j : Fin (m n), histBin (m n) j := by
        rw [iUnion_histBin_eq_Icc hm]
        exact ht
      obtain ⟨j, htj⟩ := Set.mem_iUnion.mp ht_icc
      have hj_le := (hnot j).le
      have hp_hi := (histBinProb_bounds_of_bounds hm hf hf_bounds j).2
      have hp_hat_le : histBinProbHat (m n) (fun i : Fin n ↦ X i ω) j ≤
          (f_max + 1) / (m n : ℝ) := by
        have h1 := (abs_sub_le_iff.mp hj_le).1
        calc histBinProbHat (m n) (fun i : Fin n ↦ X i ω) j
            ≤ histBinProb ν (m n) j + (m n : ℝ)⁻¹ := by linarith
          _ ≤ f_max / (m n : ℝ) + (m n : ℝ)⁻¹ := by gcongr
          _ = (f_max + 1) / (m n : ℝ) := by ring
      have hf_hat_le : histogramEstimator (m n) (fun i : Fin n ↦ X i ω) t ≤ f_max + 1 := by
        rw [histogramEstimator_apply_of_mem (m n) _ htj]
        unfold binWidth
        rw [div_inv_eq_mul]
        calc histBinProbHat (m n) (fun i : Fin n ↦ X i ω) j * (m n : ℝ)
            ≤ ((f_max + 1) / (m n : ℝ)) * (m n : ℝ) :=
              mul_le_mul_of_nonneg_right hp_hat_le hm_pos.le
          _ = f_max + 1 := div_mul_cancel₀ _ hm_pos.ne'
      set f_hat : ℝ := histogramEstimator (m n) (fun i : Fin n ↦ X i ω) t
      set c : ℝ := histConfidenceHalfWidth (m n) n α
      have hf_hat_nn : 0 ≤ f_hat := histogramEstimator_nonneg _ _ _
      have h_sqrt_le : √f_hat ≤ √(f_max + 1) := Real.sqrt_le_sqrt hf_hat_le
      have h_band_diff : histBandUpper (m n) α (fun i : Fin n ↦ X i ω) t -
            histBandLower (m n) α (fun i : Fin n ↦ X i ω) t ≤
          4 * c * √(f_max + 1) + 4 * c ^ 2 := by
        dsimp only [histBandUpper, histBandLower, f_hat, c]
        rcases le_total (√f_hat) c with h_le | h_ge
        · have h1 : max (√f_hat - c) 0 = 0 := max_eq_right (by linarith)
          rw [h1, zero_pow two_ne_zero, sub_zero]
          calc (√f_hat + c) ^ 2 ≤ (c + c) ^ 2 := by gcongr
            _ = 4 * c ^ 2 := by ring
            _ ≤ 4 * c * √(f_max + 1) + 4 * c ^ 2 :=
                le_add_of_nonneg_left (by positivity)
        · have h1 : max (√f_hat - c) 0 = √f_hat - c := max_eq_left (by linarith)
          rw [h1]
          calc (√f_hat + c) ^ 2 - (√f_hat - c) ^ 2 = 4 * c * √f_hat := by ring
            _ ≤ 4 * c * √(f_max + 1) := by gcongr
            _ ≤ 4 * c * √(f_max + 1) + 4 * c ^ 2 := le_add_of_nonneg_right (by positivity)
      have h_true_diff :
          histTrueBandUpper (m n) α L (fun i : Fin n ↦ X i ω) t -
              histTrueBandLower (m n) α L (fun i : Fin n ↦ X i ω) t ≤
            4 * c * √(f_max + 1) + 4 * c ^ 2 + 2 * L * binWidth (m n) := by
        have hlo_ge : histBandLower (m n) α (fun i : Fin n ↦ X i ω) t - L * binWidth (m n) ≤
            histTrueBandLower (m n) α L (fun i : Fin n ↦ X i ω) t :=
          le_max_left _ _
        dsimp only [histTrueBandUpper]
        linarith
      linarith [h_true_diff, hdet_lt]
    have h_hoeff_bin (j : Fin (m n)) :
        P.real {ω | (m n : ℝ)⁻¹ ≤
            |histBinProbHat (m n) (fun i : Fin n ↦ X i ω) j - histBinProb ν (m n) j|} ≤
          2 * Real.exp (-2 * (m n : ℝ)) := by
      have hind_meas : Measurable ((histBin (m n) j).indicator (1 : ℝ → ℝ)) :=
        measurable_one.indicator (measurableSet_histBin (m n) j)
      have hmean_i (i : Fin n) :
          P[fun ω ↦ (histBin (m n) j).indicator (1 : ℝ → ℝ) (X i.val ω)] =
            histBinProb ν (m n) j := by
        rw [← integral_map (hX_meas i.val).aemeasurable hind_meas.aestronglyMeasurable,
          hX_law i.val, integral_indicator_one (measurableSet_histBin (m n) j), histBinProb]
      have hb (i : Fin n) :
          ∀ᵐ ω ∂P, (histBin (m n) j).indicator (1 : ℝ → ℝ) (X i.val ω) ∈ Set.Icc (0 : ℝ) 1 :=
        ae_of_all _ fun ω ↦ by
          by_cases hxi : X i.val ω ∈ histBin (m n) j <;> simp [hxi]
      have hhoeff := Ch04.hoeffding_inequality_mean_const_mean (μ := P) hn
        ((hX_indep.precomp Fin.val_injective).comp
          (fun _ ↦ (histBin (m n) j).indicator (1 : ℝ → ℝ)) (fun _ ↦ hind_meas))
        (fun i ↦ (hind_meas.comp (hX_meas i.val)).aemeasurable)
        (a := 0) (b := 1) hb hmean_i (ε := (m n : ℝ)⁻¹) (inv_nonneg.mpr hm_pos.le)
      have hm_le_n : (m n : ℝ) ≤ (n : ℝ) / (m n : ℝ) ^ 2 := by
        have hm3_le : (m n : ℝ) ^ 3 ≤ (n : ℝ) := (div_lt_one hn_pos).mp hm3_lt |>.le
        rw [le_div_iff₀ (sq_pos_of_pos hm_pos)]
        linarith [show (m n : ℝ) * (m n : ℝ) ^ 2 = (m n : ℝ) ^ 3 by ring]
      have hexp_le :
          -2 * (n : ℝ) * ((m n : ℝ)⁻¹) ^ 2 / (1 - 0) ^ 2 ≤ -2 * (m n : ℝ) := by
        rw [sub_zero, one_pow, div_one]
        have heq : (n : ℝ) * ((m n : ℝ)⁻¹) ^ 2 = (n : ℝ) / (m n : ℝ) ^ 2 := by ring
        linarith
      calc P.real {ω | (m n : ℝ)⁻¹ ≤
              |histBinProbHat (m n) (fun i : Fin n ↦ X i ω) j - histBinProb ν (m n) j|}
          ≤ 2 * Real.exp (-2 * (n : ℝ) * ((m n : ℝ)⁻¹) ^ 2 / (1 - 0) ^ 2) := hhoeff
        _ ≤ 2 * Real.exp (-2 * (m n : ℝ)) := by gcongr
    calc P.real {ω | ∃ t ∈ Set.Icc (0 : ℝ) 1,
            δ ≤ histTrueBandUpper (m n) α L (fun i : Fin n ↦ X i ω) t -
              histTrueBandLower (m n) α L (fun i : Fin n ↦ X i ω) t}
        ≤ P.real (⋃ j : Fin (m n), {ω | (m n : ℝ)⁻¹ ≤
            |histBinProbHat (m n) (fun i : Fin n ↦ X i ω) j - histBinProb ν (m n) j|}) :=
          measureReal_mono h_sub
      _ ≤ ∑ j : Fin (m n), P.real {ω | (m n : ℝ)⁻¹ ≤
            |histBinProbHat (m n) (fun i : Fin n ↦ X i ω) j - histBinProb ν (m n) j|} :=
          measureReal_iUnion_fintype_le _
      _ ≤ ∑ _j : Fin (m n), 2 * Real.exp (-2 * (m n : ℝ)) :=
          Finset.sum_le_sum fun j _ ↦ h_hoeff_bin j
      _ = 2 * (m n : ℝ) * Real.exp (-2 * (m n : ℝ)) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhoeff_tail_tend
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) h_prob_ub

/-- **Finite-Sample Simultaneous Confidence Band for the True Density**
(Wasserman, §20.2 & Theorem 20.10):
For `0 < n`, `0 < m`, `α ∈ (0, 1]`, and i.i.d. draws from an `L`-Lipschitz density `f` on
`[0, 1]`, adding the Lipschitz discretization bias bound `L * binWidth m` to the Hoeffding
Bonferroni band `histogram_confidence_band` yields an exact finite-sample `(1 - α)` simultaneous
confidence band for `f` on `[0, 1]`. -/
theorem histogram_confidence_band_true_density_finite {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure ℝ} {f : ℝ → ℝ} {n m : ℕ}
    (hn : 0 < n) (hm : 0 < m) {X : Fin n → Ω → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hX_law : ∀ i, P.map (X i) = ν)
    (hX_indep : iIndepFun X P) (hf : TauCeti.HasDensity ν volume f) {L : ℝ}
    (hLip : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, |f x - f y| ≤ L * |x - y|)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    let eps : ℝ := (m : ℝ) * √(Real.log (2 * (m : ℝ) / α) / (2 * (n : ℝ))) + L * binWidth m
    IsDensityConfidenceBand P f (Set.Icc 0 1)
      (fun ω t ↦ histogramEstimator m (fun i ↦ X i ω) t - eps)
      (fun ω t ↦ histogramEstimator m (fun i ↦ X i ω) t + eps) α := by
  intro eps
  set eps₀ : ℝ := (m : ℝ) * √(Real.log (2 * (m : ℝ) / α) / (2 * (n : ℝ)))
  have hL0 : 0 ≤ L := by
    have h := hLip 0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩
    have h01 : |(0 : ℝ) - 1| = 1 := by norm_num
    rw [h01, mul_one] at h
    exact le_trans (abs_nonneg _) h
  have hf_bdd : ∀ t ∈ Set.Icc (0 : ℝ) 1, f 0 - L ≤ f t ∧ f t ≤ f 0 + L := by
    intro t ht
    have h := hLip t ht 0 ⟨le_rfl, zero_le_one⟩
    have ht1 : |t - 0| ≤ 1 := by
      rw [sub_zero, abs_of_nonneg ht.1]
      exact ht.2
    have hle : |f t - f 0| ≤ L := h.trans (mul_le_of_le_one_right hL0 ht1)
    rw [abs_sub_le_iff] at hle
    exact ⟨by linarith, by linarith⟩
  have hmeas :
      MeasurableSet {ω | ∀ t ∈ Set.Icc (0 : ℝ) 1,
        f t ∈ Set.Icc
          (histogramEstimator m (fun i ↦ X i ω) t - eps)
          (histogramEstimator m (fun i ↦ X i ω) t + eps)} := by
    refine measurableSet_forall_Icc_mem_histBand m
      (fun ω t ↦ histogramEstimator m (fun i ↦ X i ω) t - eps)
      (fun ω t ↦ histogramEstimator m (fun i ↦ X i ω) t + eps) hf_bdd
      (fun hm0 ↦ absurd hm0 hm.ne') fun _ j ↦ ?_
    have hm_hat : Measurable fun ω ↦ histBinProbHat m (fun i ↦ X i ω) j := by
      unfold histBinProbHat histCount
      refine (Finset.measurable_sum _ fun i _ ↦ ?_).const_mul _
      exact (measurable_one.indicator (measurableSet_histBin m j)).comp (hX_meas i)
    refine ⟨fun ω ↦ histBinProbHat m (fun i ↦ X i ω) j / binWidth m - eps,
      fun ω ↦ histBinProbHat m (fun i ↦ X i ω) j / binWidth m + eps,
      (hm_hat.div_const _).sub_const _, (hm_hat.div_const _).add_const _, ?_⟩
    intro ω t ht
    rw [histogramEstimator_apply_of_mem m _ ht]
    exact ⟨rfl, rfl⟩
  have hband := histogram_confidence_band hn hm hX_meas hX_law hX_indep hα
  have h_sub :
      {ω | ∀ t ∈ Set.Icc (0 : ℝ) 1,
        histMeanDensity ν m t ∈ Set.Icc
          (histogramEstimator m (fun i ↦ X i ω) t - eps₀)
          (histogramEstimator m (fun i ↦ X i ω) t + eps₀)} ⊆
      {ω | ∀ t ∈ Set.Icc (0 : ℝ) 1,
        f t ∈ Set.Icc
          (histogramEstimator m (fun i ↦ X i ω) t - eps)
          (histogramEstimator m (fun i ↦ X i ω) t + eps)} := by
    intro ω hω t ht
    obtain ⟨hlo, hhi⟩ := hω t ht
    have hbias := abs_le.mp (histMeanDensity_sub_le_of_lipschitz hm hf hLip ht)
    dsimp only [eps, eps₀]
    exact ⟨by linarith, by linarith⟩
  refine ⟨inferInstance, hmeas, hband.2.2.trans (measureReal_mono h_sub)⟩

end HistogramMISEAndBandsComplete

end AllOfStatistics.Ch20

