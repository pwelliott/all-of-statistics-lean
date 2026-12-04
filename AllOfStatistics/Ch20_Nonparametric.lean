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
  `histogram_mise_optimal_binwidth`, `histogram_mise_expansion`, `histogram_mise_asymptotic`,
  `histogram_mise_optimal_rate`)**: Binwise mean and variance of the histogram density
  estimator on `[0, 1]`, exact MISE decomposition, Lipschitz and `[0, 1]`-`C^{1,1}` bias bounds
  with the `1 / 12` factor, `h^2 + (n h)⁻¹` MISE expansion, `MISE → 0`, and unique optimality of
  `h_* = (6 / (n R(f')))^(1/3)` yielding the achievable `O(n^(-2/3))` MISE rate.
* **20.5, 20.6, 20.7 (`histogramCV`, `histogram_cv_unbiased`, `histogram_cv_shortcut`)**:
  Histogram leave-one-out cross-validation score, exact unbiasedness for `MISE - ∫ f^2`,
  and Wasserman's exact `O(m)` algebraic shortcut formula.
* **20.9 & 20.10 (`IsDensityConfidenceBand`, `histogram_confidence_band`,
  `histogram_confidence_band_growing_asymptotic`,
  `histogram_confidence_band_true_density_asymptotic`,
  `histogram_confidence_band_true_density_finite`)**: Simultaneous confidence bands for density
  estimation, finite-sample Bonferroni bands, asymptotic variance-stabilized square-root
  bands around the bin-mean density and around Lipschitz true densities via Berry–Esseen and
  the Delta method.
* **20.12, 20.14, 20.15, 20.16 (`KernelDensityEstimation`, `KDEMISEAndStoneComplete`)**: Bridges to
  `TauCeti.finiteKernelDensityEstimator` and `TauCeti.kernelDensityEstimator`, exact `MISE`
  decomposition, `C²` Taylor bias `(1/4) μ₂(K)^2 R(f'') h^4 + o(h^4)`, variance `R(K)/(n h)`,
  `O(n^(-4/5))` optimal rate (`kde_mise_optimal_rate`), double-sum KDE CV identity
  (`kdeCV_eq_double_sum`), and concrete Stone oracle ratio theorems (`stone_kde_cv_optimality`,
  `stone_kde_cv_optimality_geometric_grid`).
* **20.20, 20.21, 20.22 (`NadarayaWatsonRegression`, `NadarayaWatsonAsymptotics`)**:
  Nadaraya–Watson kernel regression estimator, linear smoother MSE decomposition, asymptotic
  pointwise MSE & integrated MISE on interior `[a, b] ⊂ (0, 1)` (`nadarayaWatson_asymptotic_mse`,
  `nadarayaWatson_asymptotic_mise`, `nadarayaWatson_asymptotic_mise_uniform`,
  `nadarayaWatson_optimal_rate`, `nadarayaWatson_mise_eq_integral_mse`), and exact LOOCV
  shortcut identity `∑ (Yᵢ - r̂^{(-i)}(xᵢ))^2 = ∑ ((Yᵢ - r̂(xᵢ)) / (1 - lᵢ(xᵢ)))^2`.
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
If `ν` has density `f` whose `[0, 1]`-derivative `f'` is continuous and `M`-Lipschitz with
`|f' x| ≤ B` on `[0, 1]`, then on bin width `h = 1 / m`, the integrated squared bias equals
`(h^2 / 12) ∫_[0, 1] (f')^2` up to an explicit `O(h^3)` error term:
`|∫ t in [0, 1], (histMeanDensity ν m t - f t)^2 - (h^2 / 12) * ∫ t in [0, 1], f' t ^ 2| ≤
  (7 * B * M / 12) * h^3 + (M^2 / 4) * h^4`. -/
theorem histogram_asymp_bias_of_lipschitz_deriv {ν : Measure ℝ} {f f' : ℝ → ℝ} {m : ℕ}
    (hm : 0 < m) (hf : TauCeti.HasDensity ν volume f)
    (hf' : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt f (f' x) (Set.Icc (0 : ℝ) 1) x)
    (hcont' : ContinuousOn f' (Set.Icc (0 : ℝ) 1)) {B M : ℝ}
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
  have hf_cont : ContinuousOn f (Set.Icc (0 : ℝ) 1) :=
    fun x hx ↦ (hf' x hx).continuousWithinAt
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
      ((continuousOn_const.sub hf_cont).pow 2).integrableOn_Icc
    exact (hIcc.mono_set (histBin_subset_Icc hm j)).congr_fun
      (fun t ht ↦ (hsub ht).symm) (measurableSet_histBin m j)
  have hbin_int2 (j : Fin m) : IntegrableOn (fun t ↦ f' t ^ 2) (histBin m j) volume :=
    ((hcont'.pow 2).integrableOn_Icc).mono_set (histBin_subset_Icc hm j)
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
      have h_uIcc_sub : Set.uIcc c x ⊆ Set.Icc (0 : ℝ) 1 :=
        (Set.uIcc_subset_Icc hc_mem hx).trans hIcc_sub
      have hderiv_oi :
          ∀ s ∈ Set.Ioo (min c x) (max c x), HasDerivWithinAt f (f' s) (Set.Ioi s) s := by
        intro s hs
        have hs_mem : s ∈ Set.Ioo (0 : ℝ) 1 := by
          have hmin : (0 : ℝ) ≤ min c x := le_min (ha0.trans hc_mem.1) (ha0.trans hx.1)
          have hmax : max c x ≤ 1 := max_le (hc_mem.2.trans hb1) (hx.2.trans hb1)
          exact ⟨lt_of_le_of_lt hmin hs.1, lt_of_lt_of_le hs.2 hmax⟩
        exact ((hf' s (Set.Ioo_subset_Icc_self hs_mem)).hasDerivAt
          (Icc_mem_nhds hs_mem.1 hs_mem.2)).hasDerivWithinAt
      have hftc : f x - f c = ∫ s in c..x, f' s :=
        (intervalIntegral.integral_eq_sub_of_hasDeriv_right (hf_cont.mono h_uIcc_sub)
          hderiv_oi (hcont'.mono h_uIcc_sub).intervalIntegrable).symm
      have hlin : (x - c) * f' c = ∫ _s in c..x, f' c := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
      have hdiff_eq : f x - f c - (x - c) * f' c = ∫ s in c..x, (f' s - f' c) := by
        rw [hftc, hlin, intervalIntegral.integral_sub
          (hcont'.mono h_uIcc_sub).intervalIntegrable intervalIntegrable_const]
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
      have hIcc_u : Set.uIcc a b ⊆ Set.Icc (0 : ℝ) 1 := by
        rw [Set.uIcc_of_le hab.le]
        exact hIcc_sub
      have h2 :
          (∫ x in a..b, f x) - ∫ x in a..b, (f c + (x - c) * f' c) =
            ∫ x in a..b, (f x - (f c + (x - c) * f' c)) :=
        (intervalIntegral.integral_sub (hf_cont.mono hIcc_u).intervalIntegrable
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
    have hIcc_ab : Set.uIcc a b ⊆ Set.Icc (0 : ℝ) 1 := by
      rw [Set.uIcc_of_le hab.le]
      exact hIcc_sub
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
        (intervalIntegral.integral_sub
          ((continuousOn_const.sub (hf_cont.mono hIcc_ab)).pow 2).intervalIntegrable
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
          (intervalIntegral.integral_sub ((hcont'.mono hIcc_ab).pow 2).intervalIntegrable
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
    (hf : TauCeti.HasDensity ν volume f) (hf_cont : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (hf_supp : ∀ t ∉ Set.Icc (0 : ℝ) 1, f t = 0) :
    MemLp f 2 volume := by
  have hsq_intOn : IntegrableOn (fun t ↦ f t ^ 2) (Set.Icc (0 : ℝ) 1) volume :=
    (hf_cont.pow 2).integrableOn_Icc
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
    (hf' : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt f (f' x) (Set.Icc (0 : ℝ) 1) x)
    (hcont' : ContinuousOn f' (Set.Icc (0 : ℝ) 1)) {B M : ℝ}
    (hB : ∀ x ∈ Set.Icc (0 : ℝ) 1, |f' x| ≤ B)
    (hM : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, |f' x - f' y| ≤ M * |x - y|) :
    |mise P f (fun ω ↦ histogramEstimator m (fun i ↦ X i ω)) -
        asympHistMISE (∫ t in Set.Icc (0 : ℝ) 1, f' t ^ 2) n (binWidth m)| ≤
      (7 * B * M / 12) * binWidth m ^ 3 + (M ^ 2 / 4) * binWidth m ^ 4 +
        (n : ℝ)⁻¹ * ∫ t in Set.Icc (0 : ℝ) 1, f t ^ 2 := by
  have hprob_nu : IsProbabilityMeasure ν := by
    have hmap : IsProbabilityMeasure (P.map (X ⟨0, hn⟩)) := inferInstance
    rwa [hX_law ⟨0, hn⟩] at hmap
  have hf_cont : ContinuousOn f (Set.Icc (0 : ℝ) 1) :=
    fun x hx ↦ (hf' x hx).continuousWithinAt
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
a density `f` supported on `[0, 1]` with `M`-Lipschitz derivative `f'` on `[0, 1]`,
1. `|MISE(f̂_n, f) - MISE_asymp(h_n)| / (h_n^2 + (n h_n)⁻¹) → 0` as `n → ∞`.
2. When `0 < R(f') := ∫_[0, 1] (f')^2`, `MISE(f̂_n, f) / MISE_asymp(h_n) → 1` as `n → ∞`.
3. `MISE(f̂_n, f) → 0` as `n → ∞` (L² consistency). -/
theorem histogram_mise_asymptotic {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ν : Measure ℝ} {f f' : ℝ → ℝ} {X : ℕ → Ω → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hX_law : ∀ i, P.map (X i) = ν)
    (hX_indep : iIndepFun X P) (hf : TauCeti.HasDensity ν volume f)
    (hf_supp : ∀ t ∉ Set.Icc (0 : ℝ) 1, f t = 0)
    (hf' : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt f (f' x) (Set.Icc (0 : ℝ) 1) x)
    (hcont' : ContinuousOn f' (Set.Icc (0 : ℝ) 1)) {B M : ℝ}
    (hB : ∀ x ∈ Set.Icc (0 : ℝ) 1, |f' x| ≤ B)
    (hM : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, |f' x - f' y| ≤ M * |x - y|)
    (m : ℕ → ℕ) (hm_tend : Tendsto m atTop atTop)
    (hm_rate : Tendsto (fun n ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    let R_fp : ℝ := ∫ t in Set.Icc (0 : ℝ) 1, f' t ^ 2
    Tendsto (fun n ↦
        |mise P f (fun ω ↦ histogramEstimator (m n) (fun i : Fin n ↦ X i ω)) -
            asympHistMISE R_fp n (binWidth (m n))| /
          (binWidth (m n) ^ 2 + ((n : ℝ) * binWidth (m n))⁻¹)) atTop (𝓝 0) ∧
      (0 < R_fp →
        Tendsto (fun n ↦
          mise P f (fun ω ↦ histogramEstimator (m n) (fun i : Fin n ↦ X i ω)) /
            asympHistMISE R_fp n (binWidth (m n))) atTop (𝓝 1)) ∧
      Tendsto (fun n ↦
        mise P f (fun ω ↦ histogramEstimator (m n) (fun i : Fin n ↦ X i ω))) atTop (𝓝 0) := by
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
  have hnh_inv_tend : Tendsto (fun n : ℕ ↦ ((n : ℝ) * binWidth (m n))⁻¹) atTop (𝓝 0) := by
    refine hm_rate.congr' ?_
    filter_upwards [h_ev] with n ⟨hn1, hm1⟩
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm_ne : (m n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    unfold binWidth
    field_simp [hn_ne, hm_ne]
  have h_denom_tend :
      Tendsto (fun n ↦ binWidth (m n) ^ 2 + ((n : ℝ) * binWidth (m n))⁻¹) atTop (𝓝 0) := by
    simpa using (hh_tend.pow 2).add hnh_inv_tend
  have h_asymp_tend :
      Tendsto (fun n ↦ asympHistMISE R_fp n (binWidth (m n))) atTop (𝓝 0) := by
    unfold asympHistMISE
    simpa using (((hh_tend.pow 2).mul_const R_fp).div_const 12).add hnh_inv_tend
  have h_diff_abs_tend :
      Tendsto (fun n ↦
        |mise P f (fun ω ↦ histogramEstimator (m n) (fun i : Fin n ↦ X i ω)) -
            asympHistMISE R_fp n (binWidth (m n))|) atTop (𝓝 0) := by
    have hmul := h_rel_tend.mul h_denom_tend
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [h_ev] with n ⟨hn1, hm1⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hh_pos : 0 < binWidth (m n) := inv_pos.mpr (Nat.cast_pos.mpr (by omega))
    have hD_pos : 0 < binWidth (m n) ^ 2 + ((n : ℝ) * binWidth (m n))⁻¹ := by positivity
    exact div_mul_cancel₀ _ hD_pos.ne'
  have h_diff_tend :
      Tendsto (fun n ↦
        mise P f (fun ω ↦ histogramEstimator (m n) (fun i : Fin n ↦ X i ω)) -
          asympHistMISE R_fp n (binWidth (m n))) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr
      (by simpa only [sub_zero, Real.norm_eq_abs] using h_diff_abs_tend)
  have h_mise_tend :
      Tendsto (fun n ↦ mise P f (fun ω ↦ histogramEstimator (m n) (fun i : Fin n ↦ X i ω)))
        atTop (𝓝 0) := by
    have hsum := h_diff_tend.add h_asymp_tend
    rw [zero_add] at hsum
    exact hsum.congr fun n ↦ sub_add_cancel _ _
  refine ⟨h_rel_tend, ⟨fun hR ↦ ?_, h_mise_tend⟩⟩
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
For a density `f` supported on `[0, 1]` with `[0, 1]`-Lipschitz derivative `f'` satisfying
`R(f') := ∫_[0, 1] (f')^2 > 0`, the integer bin schedule `m_* n := max 1 ⌈(h_* n)⁻¹⌉`
(with `h_* n = (6 / (n R(f')))^(1/3)`) satisfies
`MISE(f̂_n, f) / ((R(f') / 4) (6 / R(f'))^(2/3) n^(-2/3)) → 1`. -/
theorem histogram_mise_optimal_rate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ν : Measure ℝ} {f f' : ℝ → ℝ} {X : ℕ → Ω → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hX_law : ∀ i, P.map (X i) = ν)
    (hX_indep : iIndepFun X P) (hf : TauCeti.HasDensity ν volume f)
    (hf_supp : ∀ t ∉ Set.Icc (0 : ℝ) 1, f t = 0)
    (hf' : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt f (f' x) (Set.Icc (0 : ℝ) 1) x)
    (hcont' : ContinuousOn f' (Set.Icc (0 : ℝ) 1)) {B M : ℝ}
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
    m_opt hm_tend hm_rate).2.1 hR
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

section KDEMISEAndStoneComplete

private lemma cauchy_schwarz_integral_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {X Y : α → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    (∫ a, X a * Y a ∂μ) ^ 2 ≤ (∫ a, X a ^ 2 ∂μ) * (∫ a, Y a ^ 2 ∂μ) := by
  have h1 : |∫ a, X a * Y a ∂μ| ≤ ∫ a, |X a * Y a| ∂μ := abs_integral_le_integral_abs
  calc (∫ a, X a * Y a ∂μ) ^ 2 = |∫ a, X a * Y a ∂μ| ^ 2 := (sq_abs _).symm
    _ ≤ (∫ a, |X a * Y a| ∂μ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ ≤ (∫ a, X a ^ 2 ∂μ) * (∫ a, Y a ^ 2 ∂μ) := Ch04.cauchy_schwarz_rv_sq hX hY

private lemma hasDensity_memLp_two_of_bdd {ν : Measure ℝ} [IsFiniteMeasure ν] {f : ℝ → ℝ}
    (hf : TauCeti.HasDensity ν volume f) {B : ℝ} (hf_bdd : ∀ u, |f u| ≤ B) :
    MemLp f 2 volume := by
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hf_bdd 0)
  rw [memLp_two_iff_integrable_sq hf.measurable.aestronglyMeasurable]
  refine (hf.integrable.norm.const_mul B).mono'
    (hf.measurable.pow_const 2).aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
  rw [Real.norm_eq_abs, abs_pow, sq, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hf_bdd t) (abs_nonneg _)

private lemma integrable_kernel_sub_div {K : ℝ → ℝ} {h : ℝ} (hh : 0 < h)
    (hK_int : Integrable K volume) (u : ℝ) :
    Integrable (fun t ↦ K ((t - u) / h)) volume := by
  have hm : Integrable (fun v ↦ K (v / h)) volume := by
    have hm0 := (integrable_comp_mul_left_iff K (inv_ne_zero hh.ne')).mpr hK_int
    simpa only [div_eq_inv_mul, mul_comm] using hm0
  exact hm.comp_sub_right u

private lemma finiteKDE_sq_integrable_vol {K : ℝ → ℝ} {n : ℕ} (hn : 0 < n) {h : ℝ} (hh : 0 < h)
    (hK_meas : Measurable K) (hK_L2 : Integrable (fun u ↦ K u ^ 2) volume) (x : Fin n → ℝ) :
    Integrable (fun t ↦ TauCeti.finiteKernelDensityEstimator K h x t ^ 2) volume ∧
      ∫ t, TauCeti.finiteKernelDensityEstimator K h x t ^ 2 ≤ h⁻¹ * kernelL2NormSq K := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h_sub_sq_int (u : ℝ) : Integrable (fun t ↦ K ((t - u) / h) ^ 2) volume :=
    integrable_kernel_sub_div hh hK_L2 u
  have h_norm_k2 (u : ℝ) : ∫ t, K ((t - u) / h) ^ 2 = h * kernelL2NormSq K := by
    have h1 : ∫ t, K ((t - u) / h) ^ 2 = ∫ v, K (v / h) ^ 2 :=
      integral_sub_right_eq_self (fun v ↦ K (v / h) ^ 2) u
    have hc := Measure.integral_comp_div (fun v ↦ K v ^ 2) h
    simp only [smul_eq_mul, abs_of_pos hh] at hc
    rw [h1, hc, kernelL2NormSq]
  have h_meas : Measurable (fun t ↦ TauCeti.finiteKernelDensityEstimator K h x t ^ 2) := by
    have heq :
        (fun t ↦ TauCeti.finiteKernelDensityEstimator K h x t ^ 2) =
          fun t ↦ (((n : ℝ) * h)⁻¹ * ∑ i : Fin n, K ((t - x i) / h)) ^ 2 := by
      ext t
      rw [TauCeti.finiteKernelDensityEstimator_eq_mul_sum, Fintype.card_fin]
    rw [heq]
    refine (Measurable.const_mul (Finset.measurable_sum _ fun i _ ↦ ?_) _).pow_const 2
    exact hK_meas.comp ((measurable_id.sub_const _).div_const h)
  have h_pt (t : ℝ) :
      ‖TauCeti.finiteKernelDensityEstimator K h x t ^ 2‖ ≤
        (n : ℝ)⁻¹ * h⁻¹ ^ 2 * ∑ i : Fin n, K ((t - x i) / h) ^ 2 := by
    rw [Real.norm_eq_abs, abs_sq, TauCeti.finiteKernelDensityEstimator_eq_mul_sum,
      Fintype.card_fin, mul_pow, mul_inv, mul_pow]
    have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n)))
      (f := fun i ↦ K ((t - x i) / h))
    rw [Finset.card_fin] at hcs
    calc ((n : ℝ)⁻¹ ^ 2 * h⁻¹ ^ 2) * (∑ i : Fin n, K ((t - x i) / h)) ^ 2
        ≤ ((n : ℝ)⁻¹ ^ 2 * h⁻¹ ^ 2) * ((n : ℝ) * ∑ i : Fin n, K ((t - x i) / h) ^ 2) := by
          gcongr
      _ = (n : ℝ)⁻¹ * h⁻¹ ^ 2 * ∑ i : Fin n, K ((t - x i) / h) ^ 2 := by field_simp [hn_ne]
  have hmaj : Integrable (fun t ↦ (n : ℝ)⁻¹ * h⁻¹ ^ 2 * ∑ i : Fin n, K ((t - x i) / h) ^ 2)
      volume :=
    (integrable_finsetSum _ fun i _ ↦ h_sub_sq_int (x i)).const_mul _
  have hint : Integrable (fun t ↦ TauCeti.finiteKernelDensityEstimator K h x t ^ 2) volume :=
    hmaj.mono' h_meas.aestronglyMeasurable (ae_of_all _ h_pt)
  refine ⟨hint, ?_⟩
  calc ∫ t, TauCeti.finiteKernelDensityEstimator K h x t ^ 2
      ≤ ∫ t, (n : ℝ)⁻¹ * h⁻¹ ^ 2 * ∑ i : Fin n, K ((t - x i) / h) ^ 2 := by
        refine integral_mono hint hmaj fun t ↦ ?_
        have hpt := h_pt t
        rwa [Real.norm_eq_abs, abs_sq] at hpt
    _ = (n : ℝ)⁻¹ * h⁻¹ ^ 2 * ∑ i : Fin n, ∫ t, K ((t - x i) / h) ^ 2 := by
        rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ h_sub_sq_int (x i)]
    _ = (n : ℝ)⁻¹ * h⁻¹ ^ 2 * ((n : ℝ) * (h * kernelL2NormSq K)) := by
        simp_rw [h_norm_k2, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    _ = h⁻¹ * kernelL2NormSq K := by field_simp [hn_ne, hh.ne']

private lemma finiteKDE_sq_integrable_prod {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K : ℝ → ℝ} {n : ℕ} (hn : 0 < n) {h : ℝ} (hh : 0 < h)
    (X : Fin n → Ω → ℝ) (hX_meas : ∀ i, Measurable (X i))
    (hK_meas : Measurable K) (hK_L2 : Integrable (fun u ↦ K u ^ 2) volume) :
    Integrable
      (fun p : Ω × ℝ ↦ TauCeti.finiteKernelDensityEstimator K h (fun i ↦ X i p.1) p.2 ^ 2)
      (P.prod volume) := by
  have hmeas :
      Measurable (fun p : Ω × ℝ ↦
        TauCeti.finiteKernelDensityEstimator K h (fun i ↦ X i p.1) p.2) := by
    have heq :
        (fun p : Ω × ℝ ↦
          TauCeti.finiteKernelDensityEstimator K h (fun i ↦ X i p.1) p.2) =
          fun p ↦ ((n : ℝ) * h)⁻¹ * ∑ i : Fin n, K ((p.2 - X i p.1) / h) := by
      ext p
      rw [TauCeti.finiteKernelDensityEstimator_eq_mul_sum, Fintype.card_fin]
    rw [heq]
    refine Measurable.const_mul (Finset.measurable_sum _ fun i _ ↦ ?_) _
    exact hK_meas.comp ((measurable_snd.sub ((hX_meas i).comp measurable_fst)).div_const h)
  refine (integrable_prod_iff (hmeas.pow_const 2).aestronglyMeasurable).mpr
    ⟨ae_of_all _ fun ω ↦ (finiteKDE_sq_integrable_vol hn hh hK_meas hK_L2 (fun i ↦ X i ω)).1, ?_⟩
  have hbound (ω : Ω) :
      ‖∫ t, ‖TauCeti.finiteKernelDensityEstimator K h (fun i ↦ X i ω) t ^ 2‖‖ ≤
        h⁻¹ * kernelL2NormSq K := by
    have h1 := (finiteKDE_sq_integrable_vol hn hh hK_meas hK_L2 (fun i ↦ X i ω)).2
    have hnorm :
        (fun t ↦ ‖TauCeti.finiteKernelDensityEstimator K h (fun i ↦ X i ω) t ^ 2‖) =
          fun t ↦ TauCeti.finiteKernelDensityEstimator K h (fun i ↦ X i ω) t ^ 2 := by
      ext t; rw [Real.norm_eq_abs, abs_sq]
    rw [hnorm, Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
    exact h1
  refine (integrable_const (h⁻¹ * kernelL2NormSq K)).mono'
    ((hmeas.pow_const 2).norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
    (ae_of_all _ hbound)

/-- **KDE MISE Bias–Variance Decomposition** (Wasserman, Theorem 20.14):
For `0 < n`, `0 < h`, `f ∈ L²`, and measurable `K ∈ L²`,
`MISE(f̂_{n,h}, f) = ∫ (𝔼[f̂_{n,h}(x)] - f(x))^2 dx + ∫ Var(f̂_{n,h}(x)) dx`. -/
theorem kde_mise_decomp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f K : ℝ → ℝ} {n : ℕ} (hn : 0 < n) {h : ℝ} (hh : 0 < h)
    (X : Fin n → Ω → ℝ) (hX_meas : ∀ i, Measurable (X i)) (hf_L2 : MemLp f 2 volume)
    (hK_meas : Measurable K) (hK_L2 : Integrable (fun u ↦ K u ^ 2) volume) :
    mise P f (fun ω t ↦ TauCeti.finiteKernelDensityEstimator K h (fun i ↦ X i ω) t) =
      (∫ x, (P[fun ω ↦ TauCeti.finiteKernelDensityEstimator K h (fun i ↦ X i ω) x] -
          f x) ^ 2) +
        ∫ x, Var[fun ω ↦ TauCeti.finiteKernelDensityEstimator K h (fun i ↦ X i ω) x; P] := by
  let f_hat : Ω → ℝ → ℝ := fun ω t ↦ TauCeti.finiteKernelDensityEstimator K h (fun i ↦ X i ω) t
  have hmeas_uncurry : Measurable (Function.uncurry f_hat) := by
    have heq :
        Function.uncurry f_hat =
          fun p : Ω × ℝ ↦ ((n : ℝ) * h)⁻¹ * ∑ i : Fin n, K ((p.2 - X i p.1) / h) := by
      ext p
      simp only [Function.uncurry, f_hat, TauCeti.finiteKernelDensityEstimator_eq_mul_sum,
        Fintype.card_fin]
    rw [heq]
    refine Measurable.const_mul (Finset.measurable_sum _ fun i _ ↦ ?_) _
    exact hK_meas.comp ((measurable_snd.sub ((hX_meas i).comp measurable_fst)).div_const h)
  have hsq_hat := finiteKDE_sq_integrable_prod (P := P) hn hh X hX_meas hK_meas hK_L2
  have hf2_int : Integrable (fun x ↦ f x ^ 2) volume := by
    simpa [pow_two] using hf_L2.integrable_sq
  have hsq_f : Integrable (fun p : Ω × ℝ ↦ f p.2 ^ 2) (P.prod volume) := hf2_int.comp_snd P
  have hint_prod :
      Integrable (fun p : Ω × ℝ ↦ (f_hat p.1 p.2 - f p.2) ^ 2) (P.prod volume) := by
    refine ((hsq_hat.const_mul 2).add (hsq_f.const_mul 2)).mono'
      ((hmeas_uncurry.aestronglyMeasurable.sub hf_L2.aestronglyMeasurable.comp_snd).pow 2)
      (ae_of_all _ fun p ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_sq]
    nlinarith [sq_nonneg (f_hat p.1 p.2 + f p.2)]
  exact (mise_eq_int_bias_sq_add_int_variance hf_L2.aestronglyMeasurable
    hmeas_uncurry.aestronglyMeasurable hint_prod).2.2

private lemma kdeConv_properties {ν : Measure ℝ} [IsProbabilityMeasure ν] {f K : ℝ → ℝ}
    {h : ℝ} (_hh : 0 < h) (hf : TauCeti.HasDensity ν volume f) (hK_meas : Measurable K)
    (hK_int : Integrable K volume) {B : ℝ} (hf_bdd : ∀ u, |f u| ≤ B) :
    let fh : ℝ → ℝ := fun x ↦ ∫ z, K z * f (x - h * z)
    StronglyMeasurable fh ∧
      (∀ x, |fh x| ≤ B * ∫ z, |K z|) ∧
      Integrable fh volume ∧
      Integrable (fun x ↦ fh x ^ 2) volume ∧
      ∫ x, fh x ^ 2 ≤ (∫ z, |K z|) ^ 2 * ∫ x, f x ^ 2 := by
  intro fh
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hf_bdd 0)
  have hf_int : Integrable f volume := hf.integrable
  have hf_L2 : MemLp f 2 volume := hasDensity_memLp_two_of_bdd hf hf_bdd
  have hf2_int : Integrable (fun x ↦ f x ^ 2) volume := by
    simpa [pow_two] using hf_L2.integrable_sq
  have h_joint_meas : Measurable (fun p : ℝ × ℝ ↦ K p.2 * f (p.1 - h * p.2)) :=
    (hK_meas.comp measurable_snd).mul
      (hf.measurable.comp (measurable_fst.sub (measurable_const.mul measurable_snd)))
  have hsm : StronglyMeasurable fh := h_joint_meas.stronglyMeasurable.integral_prod_right'
  have h_pt_int (x : ℝ) : Integrable (fun z ↦ K z * f (x - h * z)) volume := by
    refine (hK_int.norm.const_mul B).mono'
      ((hK_meas.mul (hf.measurable.comp (measurable_const.sub
        (measurable_const.mul measurable_id)))).aestronglyMeasurable)
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm B]
    exact mul_le_mul_of_nonneg_left (hf_bdd (x - h * z)) (abs_nonneg _)
  have h_bdd (x : ℝ) : |fh x| ≤ B * ∫ z, |K z| := by
    calc |∫ z, K z * f (x - h * z)|
        ≤ ∫ z, |K z * f (x - h * z)| := abs_integral_le_integral_abs
      _ ≤ ∫ z, B * |K z| := by
          refine integral_mono (h_pt_int x).abs (hK_int.abs.const_mul B) fun z ↦ ?_
          rw [abs_mul, mul_comm B]
          exact mul_le_mul_of_nonneg_left (hf_bdd (x - h * z)) (abs_nonneg _)
      _ = B * ∫ z, |K z| := integral_const_mul B _
  have h_prod1 : Integrable (fun p : ℝ × ℝ ↦ K p.2 * f (p.1 - h * p.2)) (volume.prod volume) := by
    refine (integrable_prod_iff' h_joint_meas.aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun z ↦ (hf_int.comp_sub_right (h * z)).const_mul (K z), ?_⟩
    have hnorm : (fun z ↦ ∫ x, ‖K z * f (x - h * z)‖) = fun z ↦ |K z| * ∫ x, |f x| := by
      ext z
      simp_rw [Real.norm_eq_abs, abs_mul]
      rw [integral_const_mul, integral_sub_right_eq_self (fun u ↦ |f u|) (h * z)]
    rw [hnorm]
    exact hK_int.abs.mul_const _
  have h_L1 : Integrable fh volume := h_prod1.integral_prod_left
  have h_prod2 :
      Integrable (fun p : ℝ × ℝ ↦ |K p.2| * f (p.1 - h * p.2) ^ 2) (volume.prod volume) := by
    have hm2 : Measurable (fun p : ℝ × ℝ ↦ |K p.2| * f (p.1 - h * p.2) ^ 2) :=
      (continuous_abs.measurable.comp (hK_meas.comp measurable_snd)).mul
        ((hf.measurable.comp (measurable_fst.sub (measurable_const.mul measurable_snd))).pow_const
          2)
    refine (integrable_prod_iff' hm2.aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun z ↦ (hf2_int.comp_sub_right (h * z)).const_mul |K z|, ?_⟩
    have hnorm :
        (fun z ↦ ∫ x, ‖|K z| * f (x - h * z) ^ 2‖) = fun z ↦ |K z| * ∫ x, f x ^ 2 := by
      ext z
      have h1 : (fun x ↦ ‖|K z| * f (x - h * z) ^ 2‖) = fun x ↦ |K z| * f (x - h * z) ^ 2 := by
        ext x; rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _))]
      rw [h1, integral_const_mul, integral_sub_right_eq_self (fun u ↦ f u ^ 2) (h * z)]
    rw [hnorm]
    exact hK_int.abs.mul_const _
  have h_pt_sq (x : ℝ) : fh x ^ 2 ≤ (∫ z, |K z|) * ∫ z, |K z| * f (x - h * z) ^ 2 := by
    let u : ℝ → ℝ := fun z ↦ √|K z|
    let v : ℝ → ℝ := fun z ↦ √|K z| * |f (x - h * z)|
    have hu_meas : Measurable u :=
      Real.continuous_sqrt.measurable.comp (continuous_abs.measurable.comp hK_meas)
    have hv_meas : Measurable v :=
      hu_meas.mul (continuous_abs.measurable.comp
        (hf.measurable.comp (measurable_const.sub (measurable_const.mul measurable_id))))
    have hu_L2 : MemLp u 2 volume := by
      rw [memLp_two_iff_integrable_sq hu_meas.aestronglyMeasurable]
      simpa [u, Real.sq_sqrt (abs_nonneg _)] using hK_int.abs
    have hv_L2 : MemLp v 2 volume := by
      rw [memLp_two_iff_integrable_sq hv_meas.aestronglyMeasurable]
      refine (hK_int.abs.const_mul (B ^ 2)).mono'
        (hv_meas.pow_const 2).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
      have hsq : v z ^ 2 = |K z| * f (x - h * z) ^ 2 := by
        dsimp only [v]
        rw [mul_pow, Real.sq_sqrt (abs_nonneg _), sq_abs]
      rw [Real.norm_eq_abs, hsq, abs_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _)),
        mul_comm (B ^ 2)]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hf_bdd (x - h * z)) 2
    have hcs := Ch04.cauchy_schwarz_rv_sq hu_L2 hv_L2
    have huv_eq : (fun z ↦ |u z * v z|) = fun z ↦ |K z| * |f (x - h * z)| := by
      ext z
      dsimp only [u, v]
      rw [← mul_assoc, Real.mul_self_sqrt (abs_nonneg _), abs_mul, abs_abs, abs_abs]
    have hu2_eq : (fun z ↦ u z ^ 2) = fun z ↦ |K z| := by
      ext z; dsimp only [u]; exact Real.sq_sqrt (abs_nonneg _)
    have hv2_eq : (fun z ↦ v z ^ 2) = fun z ↦ |K z| * f (x - h * z) ^ 2 := by
      ext z; dsimp only [v]; rw [mul_pow, Real.sq_sqrt (abs_nonneg _), sq_abs]
    rw [huv_eq, hu2_eq, hv2_eq] at hcs
    calc fh x ^ 2 = |fh x| ^ 2 := (sq_abs _).symm
      _ ≤ (∫ z, |K z| * |f (x - h * z)|) ^ 2 := by
          gcongr
          calc |∫ z, K z * f (x - h * z)|
              ≤ ∫ z, |K z * f (x - h * z)| := abs_integral_le_integral_abs
            _ = ∫ z, |K z| * |f (x - h * z)| := by simp_rw [abs_mul]
      _ ≤ (∫ z, |K z|) * ∫ z, |K z| * f (x - h * z) ^ 2 := hcs
  have hmaj : Integrable (fun x ↦ (∫ z, |K z|) * ∫ z, |K z| * f (x - h * z) ^ 2) volume :=
    h_prod2.integral_prod_left.const_mul _
  have h_L2 : Integrable (fun x ↦ fh x ^ 2) volume :=
    hmaj.mono' (hsm.pow 2).aestronglyMeasurable (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_sq]
      exact h_pt_sq x)
  have h_sq_le : ∫ x, fh x ^ 2 ≤ (∫ z, |K z|) ^ 2 * ∫ x, f x ^ 2 := by
    calc ∫ x, fh x ^ 2
        ≤ ∫ x, (∫ z, |K z|) * ∫ z, |K z| * f (x - h * z) ^ 2 := integral_mono h_L2 hmaj h_pt_sq
      _ = (∫ z, |K z|) * ∫ x, ∫ z, |K z| * f (x - h * z) ^ 2 := integral_const_mul _ _
      _ = (∫ z, |K z|) * ∫ z, ∫ x, |K z| * f (x - h * z) ^ 2 := by
          rw [integral_integral_swap h_prod2]
      _ = (∫ z, |K z|) * ∫ z, |K z| * ∫ x, f x ^ 2 := by
          congr 1
          refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
          dsimp only
          rw [integral_const_mul, integral_sub_right_eq_self (fun u ↦ f u ^ 2) (h * z)]
      _ = (∫ z, |K z|) ^ 2 * ∫ x, f x ^ 2 := by
          rw [integral_mul_const]
          ring
  exact ⟨hsm, h_bdd, h_L1, h_L2, h_sq_le⟩

/-- **Exact Integrated KDE Variance Formula** (Wasserman, Theorem 20.14):
For `0 < n`, `0 < h`, i.i.d. draws from bounded density `f`, and measurable `K ∈ L¹ ∩ L²`,
`∫ Var(f̂_{n,h}(x)) dx = R(K) / (n h) - n⁻¹ ∫ (𝔼[f̂_{n,h}(x)])^2 dx`. -/
theorem kde_integrated_variance_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ν : Measure ℝ} {f K : ℝ → ℝ} {n : ℕ} (hn : 0 < n) {h : ℝ}
    (hh : 0 < h) (X : Fin n → Ω → ℝ) (hX_meas : ∀ i, Measurable (X i))
    (hX_law : ∀ i, P.map (X i) = ν) (hX_indep : iIndepFun X P)
    (hf : TauCeti.HasDensity ν volume f) (hK_meas : Measurable K)
    (hK_int : Integrable K volume) (hK_L2 : Integrable (fun u ↦ K u ^ 2) volume)
    {B : ℝ} (hf_bdd : ∀ u, |f u| ≤ B) :
    ∫ x, Var[fun ω ↦ TauCeti.finiteKernelDensityEstimator K h (fun i ↦ X i ω) x; P] =
      kernelL2NormSq K / ((n : ℝ) * h) -
        (n : ℝ)⁻¹ * ∫ x, (P[fun ω ↦
          TauCeti.finiteKernelDensityEstimator K h (fun i ↦ X i ω) x]) ^ 2 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hprob_nu : IsProbabilityMeasure ν := by
    have hmap : IsProbabilityMeasure (P.map (X ⟨0, hn⟩)) := inferInstance
    rwa [hX_law ⟨0, hn⟩] at hmap
  have hf_int : Integrable f volume := hf.integrable
  have hf_one : ∫ x, f x = 1 := hf.integral_eq_one
  have h_pt_var (x : ℝ) :
      Var[fun ω ↦ TauCeti.finiteKernelDensityEstimator K h (fun i ↦ X i ω) x; P] =
        ((n : ℝ) * h)⁻¹ * (∫ z, K z ^ 2 * f (x - h * z)) -
          (n : ℝ)⁻¹ * (∫ z, K z * f (x - h * z)) ^ 2 := by
    let k_fn : ℝ → ℝ := fun u ↦ K ((x - u) / h)
    have hk_meas : Measurable k_fn :=
      hK_meas.comp ((measurable_const.sub measurable_id).div_const h)
    have hK_nu : Integrable k_fn ν := finiteKDE_integrable_kernel_nu hh hf hK_meas hK_int hf_bdd
    have hK2_nu : Integrable (fun u ↦ k_fn u ^ 2) ν :=
      finiteKDE_integrable_kernel_nu hh hf (hK_meas.pow_const 2) hK_L2 hf_bdd
    have hmem_i (i : Fin n) : MemLp (fun ω ↦ k_fn (X i ω)) 2 P := by
      change MemLp (k_fn ∘ X i) 2 P
      rw [← memLp_map_measure_iff hk_meas.aestronglyMeasurable (hX_meas i).aemeasurable, hX_law i,
        memLp_two_iff_integrable_sq hk_meas.aestronglyMeasurable]
      exact hK2_nu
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
    have hsum_fn : (fun ω ↦ ∑ i : Fin n, k_fn (X i ω)) = ∑ i : Fin n, fun ω ↦ k_fn (X i ω) := by
      ext ω; simp
    have hsubst1 :
        ∫ u, K ((x - u) / h) * f u = h * ∫ z, K z * f (x - h * z) := by
      have h1 : ∫ u, K ((x - u) / h) * f u = ∫ v, K (v / h) * f (x - v) := by
        rw [← integral_sub_left_eq_self (fun u ↦ K ((x - u) / h) * f u) volume x]
        refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
        dsimp only
        rw [sub_sub_cancel]
      rw [h1]
      have hc := Measure.integral_comp_div (fun z ↦ K z * f (x - h * z)) h
      simp only [smul_eq_mul, abs_of_pos hh] at hc
      rw [← hc]
      refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
      dsimp only
      rw [mul_div_cancel₀ _ hh.ne']
    have hsubst2 :
        ∫ u, K ((x - u) / h) ^ 2 * f u = h * ∫ z, K z ^ 2 * f (x - h * z) := by
      have h1 : ∫ u, K ((x - u) / h) ^ 2 * f u = ∫ v, K (v / h) ^ 2 * f (x - v) := by
        rw [← integral_sub_left_eq_self (fun u ↦ K ((x - u) / h) ^ 2 * f u) volume x]
        refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
        dsimp only
        rw [sub_sub_cancel]
      rw [h1]
      have hc := Measure.integral_comp_div (fun z ↦ K z ^ 2 * f (x - h * z)) h
      simp only [smul_eq_mul, abs_of_pos hh] at hc
      rw [← hc]
      refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
      dsimp only
      rw [mul_div_cancel₀ _ hh.ne']
    have hvar_i (i : Fin n) :
        Var[fun ω ↦ k_fn (X i ω); P] =
          h * (∫ z, K z ^ 2 * f (x - h * z)) - (h * ∫ z, K z * f (x - h * z)) ^ 2 := by
      rw [variance_eq_sub (hmem_i i)]
      have he1 : P[fun ω ↦ k_fn (X i ω)] = h * ∫ z, K z * f (x - h * z) := by
        rw [← integral_map (hX_meas i).aemeasurable hk_meas.aestronglyMeasurable, hX_law i,
          hf.integral_mul_eq k_fn, hsubst1]
      have he2 : P[fun ω ↦ k_fn (X i ω) ^ 2] = h * ∫ z, K z ^ 2 * f (x - h * z) := by
        have hk2_meas : Measurable (fun u ↦ k_fn u ^ 2) := hk_meas.pow_const 2
        rw [← integral_map (hX_meas i).aemeasurable hk2_meas.aestronglyMeasurable, hX_law i,
          hf.integral_mul_eq (fun u ↦ k_fn u ^ 2), hsubst2]
      simpa only [Pi.pow_apply] using congrArg₂ (· - · ^ 2) he2 he1
    rw [h_decomp, variance_const_mul, hsum_fn, hvar_sum]
    simp_rw [hvar_i, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp [hn_ne, hh.ne']
  have hswap :
      Integrable (fun p : ℝ × ℝ ↦ K p.1 ^ 2 * f (p.2 - h * p.1)) (volume.prod volume) := by
    have hm : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ K p.1 ^ 2 * f (p.2 - h * p.1))
        (volume.prod volume) :=
      (((hK_meas.pow_const 2).comp measurable_fst).mul
        (hf.measurable.comp (measurable_snd.sub (measurable_const.mul measurable_fst)))
        ).aestronglyMeasurable
    refine (integrable_prod_iff hm).mpr ⟨ae_of_all _ fun z ↦
      (hf_int.comp_sub_right (h * z)).const_mul (K z ^ 2), ?_⟩
    have hnorm : (fun z ↦ ∫ x, ‖K z ^ 2 * f (x - h * z)‖) = fun z ↦ K z ^ 2 * ∫ x, |f x| := by
      ext z
      simp_rw [Real.norm_eq_abs, abs_mul, abs_sq]
      rw [integral_const_mul, integral_sub_right_eq_self (fun u ↦ |f u|) (h * z)]
    rw [hnorm]
    exact hK_L2.mul_const _
  have hint_g : Integrable (fun x ↦ ((n : ℝ) * h)⁻¹ * ∫ z, K z ^ 2 * f (x - h * z)) volume :=
    hswap.integral_prod_right.const_mul _
  have h_rhs1 :
      (∫ x, ((n : ℝ) * h)⁻¹ * ∫ z, K z ^ 2 * f (x - h * z)) = kernelL2NormSq K / ((n : ℝ) * h) := by
    rw [integral_const_mul, (integral_integral_swap hswap).symm]
    have h_inner : (∫ z, ∫ x, K z ^ 2 * f (x - h * z)) = kernelL2NormSq K := by
      have h_eq : (fun z ↦ ∫ x, K z ^ 2 * f (x - h * z)) = fun z ↦ K z ^ 2 := by
        ext z
        rw [integral_const_mul, integral_sub_right_eq_self f (h * z), hf_one, mul_one]
      rw [h_eq]; rfl
    rw [h_inner, div_eq_inv_mul, mul_comm]
  obtain ⟨_, _, _, hconv_sq_int, _⟩ := kdeConv_properties hh hf hK_meas hK_int hf_bdd
  have hmean_eq (x : ℝ) :
      P[fun ω ↦ TauCeti.finiteKernelDensityEstimator K h (fun i ↦ X i ω) x] =
        ∫ z, K z * f (x - h * z) :=
    (finiteKDE_expectation_eq_conv hn hh X hX_meas hX_law hf hK_meas x
      (finiteKDE_integrable_kernel_nu hh hf hK_meas hK_int hf_bdd)).2
  simp_rw [h_pt_var]
  rw [integral_sub hint_g (hconv_sq_int.const_mul _), h_rhs1, integral_const_mul]
  simp_rw [hmean_eq]

/-- **KDE Integrated Variance Excess Bound** (Wasserman, Theorem 20.14):
`0 ≤ R(K) / (n h) - ∫ Var(f̂_{n,h}(x)) dx ≤ n⁻¹ (∫ |K|)^2 ∫ f^2`. -/
theorem kde_integrated_variance_sub_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ν : Measure ℝ} {f K : ℝ → ℝ} {n : ℕ} (hn : 0 < n) {h : ℝ}
    (hh : 0 < h) (X : Fin n → Ω → ℝ) (hX_meas : ∀ i, Measurable (X i))
    (hX_law : ∀ i, P.map (X i) = ν) (hX_indep : iIndepFun X P)
    (hf : TauCeti.HasDensity ν volume f) (hK_meas : Measurable K)
    (hK_int : Integrable K volume) (hK_L2 : Integrable (fun u ↦ K u ^ 2) volume)
    {B : ℝ} (hf_bdd : ∀ u, |f u| ≤ B) :
    0 ≤ kernelL2NormSq K / ((n : ℝ) * h) -
        ∫ x, Var[fun ω ↦ TauCeti.finiteKernelDensityEstimator K h (fun i ↦ X i ω) x; P] ∧
      kernelL2NormSq K / ((n : ℝ) * h) -
          ∫ x, Var[fun ω ↦ TauCeti.finiteKernelDensityEstimator K h (fun i ↦ X i ω) x; P] ≤
        (n : ℝ)⁻¹ * (∫ z, |K z|) ^ 2 * ∫ x, f x ^ 2 := by
  have hprob_nu : IsProbabilityMeasure ν := by
    have hmap : IsProbabilityMeasure (P.map (X ⟨0, hn⟩)) := inferInstance
    rwa [hX_law ⟨0, hn⟩] at hmap
  have hvar_eq := kde_integrated_variance_eq hn hh X hX_meas hX_law hX_indep hf hK_meas hK_int
    hK_L2 hf_bdd
  have hmean_eq (x : ℝ) :
      P[fun ω ↦ TauCeti.finiteKernelDensityEstimator K h (fun i ↦ X i ω) x] =
        ∫ z, K z * f (x - h * z) :=
    (finiteKDE_expectation_eq_conv hn hh X hX_meas hX_law hf hK_meas x
      (finiteKDE_integrable_kernel_nu hh hf hK_meas hK_int hf_bdd)).2
  obtain ⟨_, _, _, _, hsq_le⟩ := kdeConv_properties hh hf hK_meas hK_int hf_bdd
  have hdiff :
      kernelL2NormSq K / ((n : ℝ) * h) -
          ∫ x, Var[fun ω ↦ TauCeti.finiteKernelDensityEstimator K h (fun i ↦ X i ω) x; P] =
        (n : ℝ)⁻¹ * ∫ x, (∫ z, K z * f (x - h * z)) ^ 2 := by
    rw [hvar_eq]
    simp_rw [hmean_eq]
    ring
  rw [hdiff]
  refine ⟨mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (integral_nonneg fun _ ↦ sq_nonneg _),
    ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hsq_le (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- **`L²`-Continuity of Translation on `ℝ`** (Wasserman, Theorem 20.14 ingredient):
If `g : ℝ → ℝ` is continuous and `g ∈ L²(volume)`, then `∫ (g(x - a) - g(x))^2 dx → 0` as
`a → 0`. -/
theorem tendsto_integral_sq_sub_translate {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_L2 : MemLp g 2 volume) :
    Tendsto (fun a : ℝ ↦ ∫ x, (g (x - a) - g x) ^ 2) (𝓝 0) (𝓝 0) := by
  have hg2_int : Integrable (fun x ↦ g x ^ 2) volume := by
    simpa [pow_two] using hg_L2.integrable_sq
  rw [Metric.tendsto_nhds_nhds]
  intro ε hε
  let φ : ℕ → ℝ → ℝ := fun N x ↦ if |x| ≤ (N : ℝ) then 0 else g x ^ 2
  have hφ_meas (N : ℕ) : AEStronglyMeasurable (φ N) volume := by
    have h1 : Measurable (φ N) :=
      Measurable.ite (measurableSet_le (continuous_abs.measurable) measurable_const)
        measurable_const (hg_cont.measurable.pow_const 2)
    exact h1.aestronglyMeasurable
  have hφ_int (N : ℕ) : Integrable (φ N) volume := by
    refine hg2_int.mono' (hφ_meas N) (ae_of_all _ fun x ↦ ?_)
    dsimp only [φ]
    split_ifs
    · simp only [norm_zero]; exact sq_nonneg _
    · rw [Real.norm_eq_abs, abs_sq]
  have hφ_tend : Tendsto (fun N : ℕ ↦ ∫ x, φ N x) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _x : ℝ, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ g x ^ 2) hφ_meas hg2_int
      (fun N ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
    · dsimp only [φ]
      split_ifs
      · simp only [norm_zero]; exact sq_nonneg _
      · rw [Real.norm_eq_abs, abs_sq]
    · obtain ⟨N₀, hN₀⟩ := exists_nat_ge |x|
      refine tendsto_atTop_of_eventually_const (i₀ := N₀) fun N hN ↦ ?_
      have hle : |x| ≤ (N : ℝ) := hN₀.trans (Nat.cast_le.mpr hN)
      simp [φ, hle]
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.1 hφ_tend).2 (ε / 16) (by positivity))
  have hN_bound : ∫ x, φ N x < ε / 16 := hN N le_rfl
  set R : ℝ := (N : ℝ) + 1
  have hR_pos : 0 < R := by positivity
  set η : ℝ := √(ε / (8 * R))
  have hη_pos : 0 < η := Real.sqrt_pos.mpr (by positivity)
  have huc : UniformContinuousOn g (Set.Icc (-(R + 1)) (R + 1)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hg_cont.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ', hδ'_pos, huc'⟩ := huc η hη_pos
  set δ : ℝ := min δ' 1
  have hδ_pos : 0 < δ := lt_min hδ'_pos zero_lt_one
  refine ⟨δ, hδ_pos, fun {a} ha ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at ha ⊢
  have ha1 : |a| < 1 := lt_of_lt_of_le ha (min_le_right _ _)
  have haδ' : |a| < δ' := lt_of_lt_of_le ha (min_le_left _ _)
  have hsub_int : Integrable (fun x ↦ (g (x - a) - g x) ^ 2) volume := by
    have hm : Measurable (fun x ↦ (g (x - a) - g x) ^ 2) :=
      ((hg_cont.comp (continuous_id.sub continuous_const)).sub hg_cont).pow 2 |>.measurable
    refine ((hg2_int.comp_sub_right a).const_mul 2 |>.add (hg2_int.const_mul 2)).mono'
      hm.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_sq]
    nlinarith [sq_nonneg (g (x - a) + g x)]
  have hmaj_ind : Integrable ((Set.Icc (-R) R).indicator fun _ ↦ η ^ 2) volume := by
    rw [integrable_indicator_iff measurableSet_Icc]
    exact integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne)
  have hmaj1 :
      Integrable (fun x ↦ (Set.Icc (-R) R).indicator (fun _ ↦ η ^ 2) x + 2 * φ N (x - a))
        volume :=
    hmaj_ind.add ((hφ_int N).comp_sub_right a |>.const_mul 2)
  have hmaj :
      Integrable (fun x ↦
        (Set.Icc (-R) R).indicator (fun _ ↦ η ^ 2) x + 2 * φ N (x - a) + 2 * φ N x) volume :=
    hmaj1.add ((hφ_int N).const_mul 2)
  have h_pt (x : ℝ) :
      (g (x - a) - g x) ^ 2 ≤
        (Set.Icc (-R) R).indicator (fun _ ↦ η ^ 2) x + 2 * φ N (x - a) + 2 * φ N x := by
    have hφ_nn (u : ℝ) : 0 ≤ φ N u := by
      dsimp only [φ]; split_ifs <;> positivity
    by_cases hx : x ∈ Set.Icc (-R) R
    · rw [Set.indicator_of_mem hx]
      have hx_big : x ∈ Set.Icc (-(R + 1)) (R + 1) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hxa_big : x - a ∈ Set.Icc (-(R + 1)) (R + 1) := by
        have h1 : -1 ≤ -a := by linarith [(abs_lt.mp ha1).2]
        have h2 : -a ≤ 1 := by linarith [(abs_lt.mp ha1).1]
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hdist : dist (x - a) x < δ' := by
        rw [Real.dist_eq, sub_sub_cancel_left, abs_neg]
        exact haδ'
      have hdiff_lt : |g (x - a) - g x| < η := by
        simpa only [Real.dist_eq] using huc' (x - a) hxa_big x hx_big hdist
      have hsq : (g (x - a) - g x) ^ 2 ≤ η ^ 2 := by
        rw [← sq_abs (g (x - a) - g x)]
        exact pow_le_pow_left₀ (abs_nonneg _) hdiff_lt.le 2
      linarith [hφ_nn (x - a), hφ_nn x]
    · rw [Set.indicator_of_notMem hx]
      have hx_gt : R < |x| := by
        by_contra hle
        push Not at hle
        exact hx (abs_le.mp hle)
      have hx_N : ¬ (|x| ≤ (N : ℝ)) := by linarith [hx_gt]
      have hxa_N : ¬ (|x - a| ≤ (N : ℝ)) := by
        have htri : |x| - |a| ≤ |x - a| := abs_sub_abs_le_abs_sub x a
        linarith
      have h1 : φ N x = g x ^ 2 := by simp [φ, hx_N]
      have h2 : φ N (x - a) = g (x - a) ^ 2 := by simp [φ, hxa_N]
      rw [zero_add, h1, h2]
      nlinarith [sq_nonneg (g (x - a) + g x)]
  have hint_ind :
      ∫ x, (Set.Icc (-R) R).indicator (fun _ ↦ η ^ 2) x = η ^ 2 * (2 * R) := by
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
      Real.volume_real_Icc_of_le (by linarith)]
    ring
  have h_le :
      ∫ x, (g (x - a) - g x) ^ 2 ≤ η ^ 2 * (2 * R) + 4 * ∫ x, φ N x := by
    calc ∫ x, (g (x - a) - g x) ^ 2
        ≤ ∫ x, (Set.Icc (-R) R).indicator (fun _ ↦ η ^ 2) x + 2 * φ N (x - a) + 2 * φ N x :=
          integral_mono hsub_int hmaj h_pt
      _ = (∫ x, (Set.Icc (-R) R).indicator (fun _ ↦ η ^ 2) x + 2 * φ N (x - a)) +
            ∫ x, 2 * φ N x :=
          integral_add hmaj1 ((hφ_int N).const_mul 2)
      _ = (∫ x, (Set.Icc (-R) R).indicator (fun _ ↦ η ^ 2) x) +
            (∫ x, 2 * φ N (x - a)) + ∫ x, 2 * φ N x := by
          rw [integral_add hmaj_ind ((hφ_int N).comp_sub_right a |>.const_mul 2)]
      _ = η ^ 2 * (2 * R) + 2 * (∫ x, φ N x) + 2 * (∫ x, φ N x) := by
          rw [hint_ind, integral_const_mul, integral_const_mul,
            integral_sub_right_eq_self (φ N) a]
      _ = η ^ 2 * (2 * R) + 4 * ∫ x, φ N x := by ring
  have hη_eq : η ^ 2 * (2 * R) = ε / 4 := by
    dsimp only [η]
    rw [Real.sq_sqrt (by positivity)]
    field_simp [hR_pos.ne']
    ring
  rw [abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
  linarith [h_le, hη_eq, hN_bound]

private lemma kdeConv_integrated_bias_sq_asymptotic {f f' f'' K : ℝ → ℝ}
    (hK_nonneg : ∀ z, 0 ≤ K z)
    (hK_meas : Measurable K) (hK_int : Integrable K volume) (hK1 : ∫ z, K z = 1)
    (hK_first : Integrable (fun z ↦ z * K z) volume) (hK_symm : ∫ z, z * K z = 0)
    (hK_second : Integrable (fun z ↦ z ^ 2 * K z) volume)
    (hf' : ∀ y, HasDerivAt f (f' y) y) (hf'' : ∀ y, HasDerivAt f' (f'' y) y)
    (hcont'' : Continuous f'') {M : ℝ} (hM : ∀ y, |f'' y| ≤ M)
    (hf''_L2 : MemLp f'' 2 volume) {B : ℝ} (hf_bdd : ∀ y, |f y| ≤ B) :
    Tendsto (fun h : ℝ ↦
        ∫ x, (((∫ z, K z * f (x - h * z)) - f x) / h ^ 2 -
          (1 / 2) * kernelSecondMoment K * f'' x) ^ 2) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun h : ℝ ↦
          (∫ x, ((∫ z, K z * f (x - h * z)) - f x) ^ 2) / h ^ 4)
        (𝓝[>] 0) (𝓝 ((1 / 4) * kernelSecondMoment K ^ 2 * ∫ x, f'' x ^ 2)) := by
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun y ↦ (hf' y).continuousAt
  have hμ2_nn : 0 ≤ kernelSecondMoment K :=
    integral_nonneg fun z ↦ mul_nonneg (sq_nonneg z) (hK_nonneg z)
  let μs : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have hμs_fin : IsFiniteMeasure μs :=
    ⟨by simp [μs, Real.volume_Ioc]⟩
  let ρ : Measure (ℝ × ℝ) := volume.prod μs
  have h_pt_id (h : ℝ) (hh : 0 < h) (x : ℝ) :
      ((∫ z, K z * f (x - h * z)) - f x) / h ^ 2 - (1 / 2) * kernelSecondMoment K * f'' x =
        ∫ z, (z ^ 2 * K z) *
          ∫ s in Set.Ioc (0 : ℝ) 1, (1 - s) * (f'' (x - s * h * z) - f'' x) := by
    have htaylor (z : ℝ) :
        f (x - h * z) - f x + h * z * f' x - (1 / 2) * h ^ 2 * z ^ 2 * f'' x =
          h ^ 2 * z ^ 2 *
            ∫ s in Set.Ioc (0 : ℝ) 1, (1 - s) * (f'' (x - s * h * z) - f'' x) := by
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
        convert hf1.add (h1s.mul hf2) using 1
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
      have hc_int :
          ∫ s in (0 : ℝ)..1, (1 - s) * δ ^ 2 * f'' x = (1 / 2) * h ^ 2 * z ^ 2 * f'' x := by
        have h_one_sub : ∫ s in (0 : ℝ)..1, (1 - s) = (1 : ℝ) / 2 := by
          have hsub :
              ∫ s in (0 : ℝ)..1, (1 - s) =
                (∫ _s in (0 : ℝ)..1, (1 : ℝ)) - ∫ s in (0 : ℝ)..1, s :=
            intervalIntegral.integral_sub intervalIntegrable_const
              (continuous_id.intervalIntegrable 0 1)
          rw [hsub, intervalIntegral.integral_const, integral_id, smul_eq_mul]
          norm_num
        have hmul :
            (fun s : ℝ ↦ (1 - s) * δ ^ 2 * f'' x) = fun s ↦ (δ ^ 2 * f'' x) * (1 - s) := by
          ext s; ring
        rw [hmul, intervalIntegral.integral_const_mul, h_one_sub]
        dsimp only [δ]
        ring
      rw [← hF_eq, hftc, ← hc_int,
        ← intervalIntegral.integral_sub (hF_cont.intervalIntegrable 0 1)
          (Continuous.intervalIntegrable (by fun_prop) 0 1),
        intervalIntegral.integral_of_le zero_le_one]
      have heq_s :
          (fun s ↦ (1 - s) * δ ^ 2 * f'' (x + s * δ) - (1 - s) * δ ^ 2 * f'' x) =
            fun s ↦ (h ^ 2 * z ^ 2) * ((1 - s) * (f'' (x - s * h * z) - f'' x)) := by
        ext s
        dsimp only [δ]
        rw [show x + s * -(h * z) = x - s * h * z by ring]
        ring
      rw [heq_s, integral_const_mul]
    have hint_prod : Integrable (fun z ↦ K z * f (x - h * z)) volume := by
      refine (hK_int.const_mul B).mono'
        ((hK_meas.mul (hf_cont.measurable.comp
          (measurable_const.sub (measurable_const.mul measurable_id)))).aestronglyMeasurable)
        (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nonneg z), mul_comm B]
      exact mul_le_mul_of_nonneg_left (hf_bdd _) (hK_nonneg z)
    have hint_const : Integrable (fun z ↦ K z * f x) volume := hK_int.mul_const (f x)
    have hint_lin : Integrable (fun z ↦ K z * (h * z * f' x)) volume := by
      have heq : (fun z ↦ K z * (h * z * f' x)) = fun z ↦ (h * f' x) * (z * K z) := by
        ext z; ring
      rw [heq]; exact hK_first.const_mul _
    have hint_quad : Integrable (fun z ↦ K z * ((1 / 2) * h ^ 2 * z ^ 2 * f'' x)) volume := by
      have heq :
          (fun z ↦ K z * ((1 / 2) * h ^ 2 * z ^ 2 * f'' x)) =
            fun z ↦ ((1 / 2) * h ^ 2 * f'' x) * (z ^ 2 * K z) := by
        ext z; ring
      rw [heq]; exact hK_second.const_mul _
    have hdiff_eq :
        (∫ z, K z * f (x - h * z)) - f x - (1 / 2) * kernelSecondMoment K * h ^ 2 * f'' x =
          ∫ z, K z * (f (x - h * z) - f x + h * z * f' x -
            (1 / 2) * h ^ 2 * z ^ 2 * f'' x) := by
      have h1 : ∫ z, K z * f x = f x := by rw [integral_mul_const, hK1, one_mul]
      have h2 : ∫ z, K z * (h * z * f' x) = 0 := by
        have heq : (fun z ↦ K z * (h * z * f' x)) = fun z ↦ (h * f' x) * (z * K z) := by
          ext z; ring
        rw [heq, integral_const_mul, hK_symm, mul_zero]
      have h3 :
          ∫ z, K z * ((1 / 2) * h ^ 2 * z ^ 2 * f'' x) =
            (1 / 2) * kernelSecondMoment K * h ^ 2 * f'' x := by
        have heq :
            (fun z ↦ K z * ((1 / 2) * h ^ 2 * z ^ 2 * f'' x)) =
              fun z ↦ ((1 / 2) * h ^ 2 * f'' x) * (z ^ 2 * K z) := by
          ext z; ring
        rw [heq, integral_const_mul, ← kernelSecondMoment]
        ring
      have hsub12 :
          (∫ z, K z * f (x - h * z)) - ∫ z, K z * f x =
            ∫ z, (K z * f (x - h * z) - K z * f x) :=
        (integral_sub hint_prod hint_const).symm
      have hadd123 :
          (∫ z, (K z * f (x - h * z) - K z * f x)) + ∫ z, K z * (h * z * f' x) =
            ∫ z, ((K z * f (x - h * z) - K z * f x) + K z * (h * z * f' x)) :=
        (integral_add (hint_prod.sub hint_const) hint_lin).symm
      have hsub4 :
          (∫ z, ((K z * f (x - h * z) - K z * f x) + K z * (h * z * f' x))) -
              ∫ z, K z * ((1 / 2) * h ^ 2 * z ^ 2 * f'' x) =
            ∫ z, (((K z * f (x - h * z) - K z * f x) + K z * (h * z * f' x)) -
              K z * ((1 / 2) * h ^ 2 * z ^ 2 * f'' x)) :=
        (integral_sub ((hint_prod.sub hint_const).add hint_lin) hint_quad).symm
      calc (∫ z, K z * f (x - h * z)) - f x - (1 / 2) * kernelSecondMoment K * h ^ 2 * f'' x
          = ((∫ z, K z * f (x - h * z)) - ∫ z, K z * f x) +
              (∫ z, K z * (h * z * f' x)) -
              ∫ z, K z * ((1 / 2) * h ^ 2 * z ^ 2 * f'' x) := by rw [h1, h2, h3, add_zero]
        _ = ∫ z, (((K z * f (x - h * z) - K z * f x) + K z * (h * z * f' x)) -
              K z * ((1 / 2) * h ^ 2 * z ^ 2 * f'' x)) := by
            rw [hsub12, hadd123, hsub4]
        _ = ∫ z, K z * (f (x - h * z) - f x + h * z * f' x -
              (1 / 2) * h ^ 2 * z ^ 2 * f'' x) := by
            refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
            dsimp only
            ring
    have hdiv :
        ((∫ z, K z * f (x - h * z)) - f x) / h ^ 2 - (1 / 2) * kernelSecondMoment K * f'' x =
          (h ^ 2)⁻¹ * ((∫ z, K z * f (x - h * z)) - f x -
            (1 / 2) * kernelSecondMoment K * h ^ 2 * f'' x) := by
      field_simp [hh.ne']
    rw [hdiv, hdiff_eq, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only
    rw [htaylor z]
    field_simp [hh.ne']
  have h_pt_sq (h : ℝ) (hh : 0 < h) (x : ℝ) :
      (((∫ z, K z * f (x - h * z)) - f x) / h ^ 2 - (1 / 2) * kernelSecondMoment K * f'' x) ^ 2 ≤
        (kernelSecondMoment K / 2) *
          ∫ z, (z ^ 2 * K z) *
            ∫ s in Set.Ioc (0 : ℝ) 1, (1 - s) * (f'' (x - s * h * z) - f'' x) ^ 2 := by
    rw [h_pt_id h hh x]
    let g_in (z s : ℝ) : ℝ := f'' (x - s * h * z) - f'' x
    let I_in (z : ℝ) : ℝ := ∫ s in Set.Ioc (0 : ℝ) 1, (1 - s) * g_in z s
    have h_inner_sq (z : ℝ) :
        I_in z ^ 2 ≤ (1 / 2) * ∫ s in Set.Ioc (0 : ℝ) 1, (1 - s) * g_in z s ^ 2 := by
      let us : ℝ → ℝ := fun s ↦ √(1 - s)
      let vs : ℝ → ℝ := fun s ↦ √(1 - s) * |g_in z s|
      have hus_L2 : MemLp us 2 μs := by
        have hm : Measurable us :=
          Real.continuous_sqrt.measurable.comp (continuous_const.sub continuous_id).measurable
        rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
        have hdom : Integrable (fun _ : ℝ ↦ (1 : ℝ)) μs := integrable_const _
        refine hdom.mono' (hm.pow_const 2).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        have h1s_nn : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
        rw [Real.norm_eq_abs, abs_sq, Real.sq_sqrt h1s_nn]
        linarith [hs.1]
      have hvs_L2 : MemLp vs 2 μs := by
        have hm : Measurable vs :=
          (Real.continuous_sqrt.measurable.comp
            (continuous_const.sub continuous_id).measurable).mul
            (continuous_abs.measurable.comp (hcont''.measurable.comp (by fun_prop) |>.sub
              measurable_const))
        rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
        have hdom : Integrable (fun _ : ℝ ↦ (2 * M) ^ 2) μs := integrable_const _
        refine hdom.mono' (hm.pow_const 2).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        have h1s_nn : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
        have h1s_le : 1 - s ≤ 1 := by linarith [hs.1]
        have hg_le : |g_in z s| ≤ 2 * M := by
          calc |f'' (x - s * h * z) - f'' x|
              ≤ |f'' (x - s * h * z)| + |f'' x| := abs_sub _ _
            _ ≤ M + M := add_le_add (hM _) (hM _)
            _ = 2 * M := by ring
        have hsq : vs s ^ 2 = (1 - s) * g_in z s ^ 2 := by
          dsimp only [vs]; rw [mul_pow, Real.sq_sqrt h1s_nn, sq_abs]
        rw [Real.norm_eq_abs, hsq, abs_of_nonneg (mul_nonneg h1s_nn (sq_nonneg _))]
        calc (1 - s) * g_in z s ^ 2
            ≤ 1 * g_in z s ^ 2 := mul_le_mul_of_nonneg_right h1s_le (sq_nonneg _)
          _ = |g_in z s| ^ 2 := by rw [one_mul, sq_abs]
          _ ≤ (2 * M) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hg_le 2
      have hcs := Ch04.cauchy_schwarz_rv_sq hus_L2 hvs_L2
      have hus2 : ∫ s, us s ^ 2 ∂μs = 1 / 2 := by
        have hcongr : (fun s ↦ us s ^ 2) =ᵐ[μs] fun s ↦ 1 - s := by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          exact Real.sq_sqrt (sub_nonneg.mpr hs.2)
        have h_one_sub : ∫ s in (0 : ℝ)..1, (1 - s) = (1 : ℝ) / 2 := by
          have hsub :
              ∫ s in (0 : ℝ)..1, (1 - s) =
                (∫ _s in (0 : ℝ)..1, (1 : ℝ)) - ∫ s in (0 : ℝ)..1, s :=
            intervalIntegral.integral_sub intervalIntegrable_const
              (continuous_id.intervalIntegrable 0 1)
          rw [hsub, intervalIntegral.integral_const, integral_id, smul_eq_mul]
          norm_num
        rw [integral_congr_ae hcongr, ← intervalIntegral.integral_of_le zero_le_one, h_one_sub]
      have hvs2 : ∫ s, vs s ^ 2 ∂μs = ∫ s, (1 - s) * g_in z s ^ 2 ∂μs := by
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        dsimp only [vs]
        rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hs.2), sq_abs]
      have huv : (fun s ↦ |us s * vs s|) =ᵐ[μs] fun s ↦ (1 - s) * |g_in z s| := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        dsimp only [us, vs]
        rw [← mul_assoc, Real.mul_self_sqrt (sub_nonneg.mpr hs.2), abs_mul,
          abs_of_nonneg (sub_nonneg.mpr hs.2), abs_abs]
      have h_abs_le :
          |I_in z| ≤ ∫ s, (1 - s) * |g_in z s| ∂μs := by
        calc |∫ s in Set.Ioc (0 : ℝ) 1, (1 - s) * g_in z s|
            ≤ ∫ s in Set.Ioc (0 : ℝ) 1, |(1 - s) * g_in z s| := abs_integral_le_integral_abs
          _ = ∫ s, (1 - s) * |g_in z s| ∂μs := by
              refine integral_congr_ae ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
              rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hs.2)]
      rw [integral_congr_ae huv, hus2, hvs2] at hcs
      calc I_in z ^ 2 = |I_in z| ^ 2 := (sq_abs _).symm
        _ ≤ (∫ s, (1 - s) * |g_in z s| ∂μs) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) h_abs_le 2
        _ ≤ (1 / 2) * ∫ s in Set.Ioc (0 : ℝ) 1, (1 - s) * g_in z s ^ 2 := hcs
    let uz : ℝ → ℝ := fun z ↦ √(z ^ 2 * K z)
    let vz : ℝ → ℝ := fun z ↦ √(z ^ 2 * K z) * |I_in z|
    have hI_meas : Measurable I_in := by
      have hm :
          StronglyMeasurable
            (fun q : ℝ × ℝ ↦ (1 - q.2) * (f'' (x - q.2 * h * q.1) - f'' x)) :=
        Continuous.stronglyMeasurable (by fun_prop)
      exact (hm.integral_prod_right' (ν := μs)).measurable
    have huz_meas : Measurable uz :=
      Real.continuous_sqrt.measurable.comp ((measurable_id.pow_const 2).mul hK_meas)
    have hvz_meas : Measurable vz := huz_meas.mul (continuous_abs.measurable.comp hI_meas)
    have huz_L2 : MemLp uz 2 volume := by
      rw [memLp_two_iff_integrable_sq huz_meas.aestronglyMeasurable]
      have heq : (fun z ↦ uz z ^ 2) = fun z ↦ z ^ 2 * K z := by
        ext z; exact Real.sq_sqrt (mul_nonneg (sq_nonneg z) (hK_nonneg z))
      rwa [heq]
    have hI_bdd (z : ℝ) : |I_in z| ≤ M := by
      have h1 : |I_in z| ≤ ∫ s in Set.Ioc (0 : ℝ) 1, (1 - s) * (2 * M) := by
        calc |∫ s in Set.Ioc (0 : ℝ) 1, (1 - s) * g_in z s|
            ≤ ∫ s in Set.Ioc (0 : ℝ) 1, |(1 - s) * g_in z s| := abs_integral_le_integral_abs
          _ ≤ ∫ s in Set.Ioc (0 : ℝ) 1, (1 - s) * (2 * M) := by
              refine setIntegral_mono_on ?_ ?_ measurableSet_Ioc fun s hs ↦ ?_
              · exact (Continuous.abs (by fun_prop)).continuousOn.integrableOn_Icc.mono_set
                  Set.Ioc_subset_Icc_self
              · exact (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set
                  Set.Ioc_subset_Icc_self
              · rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hs.2)]
                refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hs.2)
                calc |f'' (x - s * h * z) - f'' x|
                    ≤ |f'' (x - s * h * z)| + |f'' x| := abs_sub _ _
                  _ ≤ M + M := add_le_add (hM _) (hM _)
                  _ = 2 * M := by ring
      have h2 : ∫ s in Set.Ioc (0 : ℝ) 1, (1 - s) * (2 * M) = M := by
        have h_one_sub : ∫ s in (0 : ℝ)..1, (1 - s) = (1 : ℝ) / 2 := by
          have hsub :
              ∫ s in (0 : ℝ)..1, (1 - s) =
                (∫ _s in (0 : ℝ)..1, (1 : ℝ)) - ∫ s in (0 : ℝ)..1, s :=
            intervalIntegral.integral_sub intervalIntegrable_const
              (continuous_id.intervalIntegrable 0 1)
          rw [hsub, intervalIntegral.integral_const, integral_id, smul_eq_mul]
          norm_num
        rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_mul_const,
          h_one_sub]
        ring
      exact h1.trans h2.le
    have hvz_L2 : MemLp vz 2 volume := by
      rw [memLp_two_iff_integrable_sq hvz_meas.aestronglyMeasurable]
      refine (hK_second.const_mul (M ^ 2)).mono' (hvz_meas.pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun z ↦ ?_)
      have hw_nn : 0 ≤ z ^ 2 * K z := mul_nonneg (sq_nonneg z) (hK_nonneg z)
      have hsq : vz z ^ 2 = (z ^ 2 * K z) * I_in z ^ 2 := by
        dsimp only [vz]; rw [mul_pow, Real.sq_sqrt hw_nn, sq_abs]
      rw [Real.norm_eq_abs, hsq, abs_of_nonneg (mul_nonneg hw_nn (sq_nonneg _)), mul_comm (M ^ 2)]
      refine mul_le_mul_of_nonneg_left ?_ hw_nn
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hI_bdd z) 2
    have hcs_z := Ch04.cauchy_schwarz_rv_sq huz_L2 hvz_L2
    have huz_eq : (fun z ↦ |uz z * vz z|) = fun z ↦ (z ^ 2 * K z) * |I_in z| := by
      ext z
      dsimp only [uz, vz]
      rw [← mul_assoc, Real.mul_self_sqrt (mul_nonneg (sq_nonneg z) (hK_nonneg z)), abs_mul,
        abs_of_nonneg (mul_nonneg (sq_nonneg z) (hK_nonneg z)), abs_abs]
    have huz2_eq : (fun z ↦ uz z ^ 2) = fun z ↦ z ^ 2 * K z := by
      ext z; exact Real.sq_sqrt (mul_nonneg (sq_nonneg z) (hK_nonneg z))
    have hvz2_eq : (fun z ↦ vz z ^ 2) = fun z ↦ (z ^ 2 * K z) * I_in z ^ 2 := by
      ext z
      dsimp only [vz]
      rw [mul_pow, Real.sq_sqrt (mul_nonneg (sq_nonneg z) (hK_nonneg z)), sq_abs]
    rw [huz_eq, huz2_eq, hvz2_eq, ← kernelSecondMoment] at hcs_z
    have hint_z1 : Integrable (fun z ↦ (z ^ 2 * K z) * I_in z ^ 2) volume := by
      have h := (memLp_two_iff_integrable_sq hvz_meas.aestronglyMeasurable).mp hvz_L2
      simpa only [hvz2_eq] using h
    have hint_z2 :
        Integrable (fun z ↦
          (z ^ 2 * K z) * ((1 / 2) * ∫ s in Set.Ioc (0 : ℝ) 1, (1 - s) * g_in z s ^ 2))
          volume := by
      have hsm_q :
          StronglyMeasurable (fun q : ℝ × ℝ ↦
            (1 - q.2) * (f'' (x - q.2 * h * q.1) - f'' x) ^ 2) :=
        Continuous.stronglyMeasurable (by fun_prop)
      refine (hK_second.const_mul (2 * M ^ 2)).mono'
        (((measurable_id.pow_const 2).mul hK_meas).mul
          ((hsm_q.integral_prod_right' (ν := μs)).measurable.const_mul (1 / 2))
          ).aestronglyMeasurable
        (ae_of_all _ fun z ↦ ?_)
      have hw_nn : 0 ≤ z ^ 2 * K z := mul_nonneg (sq_nonneg z) (hK_nonneg z)
      have hi_nn : 0 ≤ ∫ s in Set.Ioc (0 : ℝ) 1, (1 - s) * g_in z s ^ 2 := by
        refine setIntegral_nonneg measurableSet_Ioc fun s hs ↦ ?_
        exact mul_nonneg (sub_nonneg.mpr hs.2) (sq_nonneg _)
      have hi_le :
          ∫ s in Set.Ioc (0 : ℝ) 1, (1 - s) * g_in z s ^ 2 ≤ 4 * M ^ 2 := by
        calc ∫ s in Set.Ioc (0 : ℝ) 1, (1 - s) * g_in z s ^ 2
            ≤ ∫ s in Set.Ioc (0 : ℝ) 1, (1 - s) * (2 * M) ^ 2 := by
              refine setIntegral_mono_on ?_ ?_ measurableSet_Ioc fun s hs ↦ ?_
              · exact (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set
                  Set.Ioc_subset_Icc_self
              · exact (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set
                  Set.Ioc_subset_Icc_self
              · refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hs.2)
                rw [← sq_abs]
                refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
                calc |f'' (x - s * h * z) - f'' x|
                    ≤ |f'' (x - s * h * z)| + |f'' x| := abs_sub _ _
                  _ ≤ M + M := add_le_add (hM _) (hM _)
                  _ = 2 * M := by ring
          _ = (2 * M) ^ 2 * (1 / 2) := by
              have h_one_sub : ∫ s in (0 : ℝ)..1, (1 - s) = (1 : ℝ) / 2 := by
                have hsub :
                    ∫ s in (0 : ℝ)..1, (1 - s) =
                      (∫ _s in (0 : ℝ)..1, (1 : ℝ)) - ∫ s in (0 : ℝ)..1, s :=
                  intervalIntegral.integral_sub intervalIntegrable_const
                    (continuous_id.intervalIntegrable 0 1)
                rw [hsub, intervalIntegral.integral_const, integral_id, smul_eq_mul]
                norm_num
              rw [← intervalIntegral.integral_of_le zero_le_one,
                intervalIntegral.integral_mul_const, h_one_sub]
              ring
          _ ≤ 4 * M ^ 2 := by linarith [sq_nonneg M]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw_nn (mul_nonneg (by positivity) hi_nn)),
        mul_comm (2 * M ^ 2)]
      refine mul_le_mul_of_nonneg_left ?_ hw_nn
      linarith
    have h_abs_z :
        |(∫ z, (z ^ 2 * K z) * I_in z)| ≤ ∫ z, (z ^ 2 * K z) * |I_in z| := by
      calc |∫ z, (z ^ 2 * K z) * I_in z|
          ≤ ∫ z, |(z ^ 2 * K z) * I_in z| := abs_integral_le_integral_abs
        _ = ∫ z, (z ^ 2 * K z) * |I_in z| := by
            refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
            dsimp only
            rw [abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg z) (hK_nonneg z))]
    calc (∫ z, (z ^ 2 * K z) * I_in z) ^ 2
        = |∫ z, (z ^ 2 * K z) * I_in z| ^ 2 := (sq_abs _).symm
      _ ≤ (∫ z, (z ^ 2 * K z) * |I_in z|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h_abs_z 2
      _ ≤ kernelSecondMoment K * ∫ z, (z ^ 2 * K z) * I_in z ^ 2 := hcs_z
      _ ≤ kernelSecondMoment K *
            ∫ z, (z ^ 2 * K z) *
              ((1 / 2) * ∫ s in Set.Ioc (0 : ℝ) 1, (1 - s) * g_in z s ^ 2) := by
          refine mul_le_mul_of_nonneg_left (integral_mono hint_z1 hint_z2 fun z ↦ ?_) hμ2_nn
          exact mul_le_mul_of_nonneg_left (h_inner_sq z) (mul_nonneg (sq_nonneg z) (hK_nonneg z))
      _ = (kernelSecondMoment K / 2) *
            ∫ z, (z ^ 2 * K z) * ∫ s in Set.Ioc (0 : ℝ) 1, (1 - s) * g_in z s ^ 2 := by
          have heq :
              (fun z ↦ (z ^ 2 * K z) *
                  ((1 / 2) * ∫ s in Set.Ioc (0 : ℝ) 1, (1 - s) * g_in z s ^ 2)) =
                fun z ↦ (1 / 2) * ((z ^ 2 * K z) *
                  ∫ s in Set.Ioc (0 : ℝ) 1, (1 - s) * g_in z s ^ 2) := by
            ext z; ring
          rw [heq, integral_const_mul]
          ring
  let w : ℝ → ℝ := (Set.Ioc (0 : ℝ) 1).indicator (fun s ↦ 1 - s)
  have hw_meas : Measurable w :=
    (measurable_const.sub measurable_id).indicator measurableSet_Ioc
  have hw_nn (s : ℝ) : 0 ≤ w s := by
    dsimp only [w]
    by_cases hs : s ∈ Set.Ioc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hs]; linarith [hs.2]
    · rw [Set.indicator_of_notMem hs]
  have hw_le1 (s : ℝ) : w s ≤ 1 := by
    dsimp only [w]
    by_cases hs : s ∈ Set.Ioc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hs]; linarith [hs.1]
    · rw [Set.indicator_of_notMem hs]; exact zero_le_one
  have hf''2_int : Integrable (fun x ↦ f'' x ^ 2) volume := by
    simpa [pow_two] using hf''_L2.integrable_sq
  have h_prod_int (h : ℝ) :
      Integrable (fun q : ℝ × (ℝ × ℝ) ↦
        (q.2.1 ^ 2 * K q.2.1) * w q.2.2 * (f'' (q.1 - q.2.2 * h * q.2.1) - f'' q.1) ^ 2)
        (volume.prod ρ) := by
    have hm :
        Measurable (fun q : ℝ × (ℝ × ℝ) ↦
          (q.2.1 ^ 2 * K q.2.1) * w q.2.2 * (f'' (q.1 - q.2.2 * h * q.2.1) - f'' q.1) ^ 2) := by
      refine (((((measurable_fst.comp measurable_snd).pow_const 2).mul
        (hK_meas.comp (measurable_fst.comp measurable_snd))).mul
        (hw_meas.comp (measurable_snd.comp measurable_snd))).mul ?_)
      exact ((hcont''.measurable.comp (measurable_fst.sub
        (((measurable_snd.comp measurable_snd).mul_const h).mul
          (measurable_fst.comp measurable_snd)))).sub
        (hcont''.measurable.comp measurable_fst)).pow_const 2
    refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · refine ae_of_all _ fun p ↦ ?_
      have hx_int : Integrable (fun x ↦ (f'' (x - p.2 * h * p.1) - f'' x) ^ 2) volume := by
        have hm_x : Measurable (fun x ↦ (f'' (x - p.2 * h * p.1) - f'' x) ^ 2) := by fun_prop
        refine ((hf''2_int.comp_sub_right (p.2 * h * p.1)).const_mul 2 |>.add
          (hf''2_int.const_mul 2)).mono' hm_x.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
        dsimp only [Pi.add_apply]
        rw [Real.norm_eq_abs, abs_sq]
        nlinarith [sq_nonneg (f'' (x - p.2 * h * p.1) + f'' x)]
      exact (hx_int.const_mul ((p.1 ^ 2 * K p.1) * w p.2)).congr (ae_of_all _ fun x ↦ by ring)
    · have hmaj_rho :
          Integrable (fun p : ℝ × ℝ ↦ (p.1 ^ 2 * K p.1) * w p.2 * (4 * ∫ x, f'' x ^ 2)) ρ := by
        have h1 : Integrable (fun z ↦ z ^ 2 * K z) volume := hK_second
        have h2 : Integrable (fun s : ℝ ↦ w s * (4 * ∫ x, f'' x ^ 2)) μs := by
          refine (integrable_const (4 * ∫ x, f'' x ^ 2)).mono'
            (hw_meas.mul_const _).aestronglyMeasurable (ae_of_all _ fun s ↦ ?_)
          have hnn : 0 ≤ 4 * ∫ x, f'' x ^ 2 :=
            mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _)
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw_nn s) hnn)]
          exact mul_le_of_le_one_left hnn (hw_le1 s)
        simpa only [mul_assoc] using h1.mul_prod h2
      have hm_n :
          AEStronglyMeasurable (fun p : ℝ × ℝ ↦
            ∫ x, ‖(p.1 ^ 2 * K p.1) * w p.2 *
              (f'' (x - p.2 * h * p.1) - f'' x) ^ 2‖) ρ :=
        (hm.norm.stronglyMeasurable.integral_prod_left').aestronglyMeasurable
      refine hmaj_rho.mono' hm_n (ae_of_all _ fun p ↦ ?_)
      have h_nonneg :
          0 ≤ ∫ x, ‖(p.1 ^ 2 * K p.1) * w p.2 *
              (f'' (x - p.2 * h * p.1) - f'' x) ^ 2‖ :=
        integral_nonneg fun _ ↦ norm_nonneg _
      rw [Real.norm_eq_abs, abs_of_nonneg h_nonneg]
      have hx_int : Integrable (fun x ↦ (f'' (x - p.2 * h * p.1) - f'' x) ^ 2) volume := by
        have hm_x : Measurable (fun x ↦ (f'' (x - p.2 * h * p.1) - f'' x) ^ 2) := by fun_prop
        refine ((hf''2_int.comp_sub_right (p.2 * h * p.1)).const_mul 2 |>.add
          (hf''2_int.const_mul 2)).mono' hm_x.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
        dsimp only [Pi.add_apply]
        rw [Real.norm_eq_abs, abs_sq]
        nlinarith [sq_nonneg (f'' (x - p.2 * h * p.1) + f'' x)]
      have h_eq_norm :
          (fun x ↦ ‖(p.1 ^ 2 * K p.1) * w p.2 *
              (f'' (x - p.2 * h * p.1) - f'' x) ^ 2‖) =
            fun x ↦ ((p.1 ^ 2 * K p.1) * w p.2) *
              (f'' (x - p.2 * h * p.1) - f'' x) ^ 2 := by
        ext x
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
          (mul_nonneg (mul_nonneg (sq_nonneg _) (hK_nonneg _)) (hw_nn _)) (sq_nonneg _))]
      rw [h_eq_norm, integral_const_mul]
      have h_le4 :
          ∫ x, (f'' (x - p.2 * h * p.1) - f'' x) ^ 2 ≤ 4 * ∫ x, f'' x ^ 2 := by
        calc ∫ x, (f'' (x - p.2 * h * p.1) - f'' x) ^ 2
            ≤ ∫ x, 2 * f'' (x - p.2 * h * p.1) ^ 2 + 2 * f'' x ^ 2 := by
              refine integral_mono hx_int
                ((hf''2_int.comp_sub_right _).const_mul 2 |>.add (hf''2_int.const_mul 2))
                fun x ↦ ?_
              dsimp only [Pi.add_apply]
              nlinarith [sq_nonneg (f'' (x - p.2 * h * p.1) + f'' x)]
          _ = 2 * (∫ x, f'' (x - p.2 * h * p.1) ^ 2) + 2 * ∫ x, f'' x ^ 2 := by
              rw [integral_add ((hf''2_int.comp_sub_right _).const_mul 2)
                (hf''2_int.const_mul 2), integral_const_mul, integral_const_mul]
          _ = 4 * ∫ x, f'' x ^ 2 := by
              rw [integral_sub_right_eq_self (fun u ↦ f'' u ^ 2) (p.2 * h * p.1)]
              ring
      exact mul_le_mul_of_nonneg_left h_le4
        (mul_nonneg (mul_nonneg (sq_nonneg _) (hK_nonneg _)) (hw_nn _))
  have h_uh_meas (h : ℝ) :
      AEStronglyMeasurable (fun x ↦
        (((∫ z, K z * f (x - h * z)) - f x) / h ^ 2 -
          (1 / 2) * kernelSecondMoment K * f'' x) ^ 2) volume := by
    have hm_conv : Measurable (fun x ↦ ∫ z, K z * f (x - h * z)) := by
      have hm : Measurable (fun p : ℝ × ℝ ↦ K p.2 * f (p.1 - h * p.2)) :=
        (hK_meas.comp measurable_snd).mul
          (hf_cont.measurable.comp (measurable_fst.sub (measurable_const.mul measurable_snd)))
      exact hm.stronglyMeasurable.integral_prod_right'.measurable
    exact (((((hm_conv.sub hf_cont.measurable).div_const _).sub
      (hcont''.measurable.const_mul _)).pow_const 2)).aestronglyMeasurable
  have h_uh_int (h : ℝ) (hh : 0 < h) :
      Integrable (fun x ↦
        (((∫ z, K z * f (x - h * z)) - f x) / h ^ 2 -
          (1 / 2) * kernelSecondMoment K * f'' x) ^ 2) volume ∧
        ∫ x, (((∫ z, K z * f (x - h * z)) - f x) / h ^ 2 -
            (1 / 2) * kernelSecondMoment K * f'' x) ^ 2 ≤
          (kernelSecondMoment K / 2) *
            ∫ p : ℝ × ℝ, (p.1 ^ 2 * K p.1) * w p.2 *
              (∫ x, (f'' (x - p.2 * h * p.1) - f'' x) ^ 2) ∂ρ := by
    have heq_x (x : ℝ) :
        (∫ p : ℝ × ℝ,
            (p.1 ^ 2 * K p.1) * w p.2 * (f'' (x - p.2 * h * p.1) - f'' x) ^ 2 ∂ρ) =
          ∫ z, (z ^ 2 * K z) *
            ∫ s in Set.Ioc (0 : ℝ) 1, (1 - s) * (f'' (x - s * h * z) - f'' x) ^ 2 := by
      have h_slice :
          Integrable (fun p : ℝ × ℝ ↦
            (p.1 ^ 2 * K p.1) * w p.2 * (f'' (x - p.2 * h * p.1) - f'' x) ^ 2) ρ := by
        have hm_p :
            Measurable (fun p : ℝ × ℝ ↦
              (p.1 ^ 2 * K p.1) * w p.2 * (f'' (x - p.2 * h * p.1) - f'' x) ^ 2) := by
          refine (((((measurable_fst.pow_const 2).mul (hK_meas.comp measurable_fst)).mul
            (hw_meas.comp measurable_snd))).mul ?_)
          exact ((hcont''.measurable.comp (measurable_const.sub
            ((measurable_snd.mul_const h).mul measurable_fst))).sub measurable_const).pow_const 2
        have hmaj_p : Integrable (fun p : ℝ × ℝ ↦ (p.1 ^ 2 * K p.1) * (4 * M ^ 2)) ρ :=
          hK_second.mul_prod (integrable_const _)
        refine hmaj_p.mono' hm_p.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
        have hw_nn_p := hw_nn p.2
        have hp_nn : 0 ≤ (p.1 ^ 2 * K p.1) * w p.2 *
            (f'' (x - p.2 * h * p.1) - f'' x) ^ 2 :=
          mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (hK_nonneg _)) hw_nn_p) (sq_nonneg _)
        rw [Real.norm_eq_abs, abs_of_nonneg hp_nn, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (sq_nonneg _) (hK_nonneg _))
        have hg_le : |f'' (x - p.2 * h * p.1) - f'' x| ≤ 2 * M := by
          calc |f'' (x - p.2 * h * p.1) - f'' x|
              ≤ |f'' (x - p.2 * h * p.1)| + |f'' x| := abs_sub _ _
            _ ≤ M + M := add_le_add (hM _) (hM _)
            _ = 2 * M := by ring
        have hsq_le : (f'' (x - p.2 * h * p.1) - f'' x) ^ 2 ≤ 4 * M ^ 2 := by
          rw [← sq_abs]
          calc |f'' (x - p.2 * h * p.1) - f'' x| ^ 2
              ≤ (2 * M) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hg_le 2
            _ = 4 * M ^ 2 := by ring
        calc w p.2 * (f'' (x - p.2 * h * p.1) - f'' x) ^ 2
            ≤ 1 * (4 * M ^ 2) := mul_le_mul (hw_le1 p.2) hsq_le (sq_nonneg _) zero_le_one
          _ = 4 * M ^ 2 := one_mul _
      rw [integral_prod _ h_slice]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      dsimp only
      have heq_z :
          (fun s ↦ (z ^ 2 * K z) * w s * (f'' (x - s * h * z) - f'' x) ^ 2) =
            fun s ↦ (z ^ 2 * K z) * (w s * (f'' (x - s * h * z) - f'' x) ^ 2) := by
        ext s; ring
      rw [heq_z, integral_const_mul]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      dsimp only [w]
      rw [Set.indicator_of_mem hs]
    have h_int_left :
        Integrable (fun x ↦
          ∫ z, (z ^ 2 * K z) *
            ∫ s in Set.Ioc (0 : ℝ) 1, (1 - s) * (f'' (x - s * h * z) - f'' x) ^ 2) volume := by
      simpa only [heq_x] using (h_prod_int h).integral_prod_left
    have h_int_sq :
        Integrable (fun x ↦
          (((∫ z, K z * f (x - h * z)) - f x) / h ^ 2 -
            (1 / 2) * kernelSecondMoment K * f'' x) ^ 2) volume := by
      refine (h_int_left.const_mul (kernelSecondMoment K / 2)).mono' (h_uh_meas h)
        (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_sq]
      exact h_pt_sq h hh x
    refine ⟨h_int_sq, ?_⟩
    calc ∫ x, (((∫ z, K z * f (x - h * z)) - f x) / h ^ 2 -
            (1 / 2) * kernelSecondMoment K * f'' x) ^ 2
        ≤ ∫ x, (kernelSecondMoment K / 2) *
            ∫ z, (z ^ 2 * K z) *
              ∫ s in Set.Ioc (0 : ℝ) 1, (1 - s) * (f'' (x - s * h * z) - f'' x) ^ 2 :=
          integral_mono h_int_sq (h_int_left.const_mul _) (h_pt_sq h hh)
      _ = (kernelSecondMoment K / 2) *
            ∫ x, ∫ p : ℝ × ℝ,
              (p.1 ^ 2 * K p.1) * w p.2 * (f'' (x - p.2 * h * p.1) - f'' x) ^ 2 ∂ρ := by
          rw [integral_const_mul]
          simp_rw [heq_x]
      _ = (kernelSecondMoment K / 2) *
            ∫ p : ℝ × ℝ, ∫ x,
              (p.1 ^ 2 * K p.1) * w p.2 * (f'' (x - p.2 * h * p.1) - f'' x) ^ 2 ∂volume ∂ρ := by
          rw [integral_integral_swap (h_prod_int h)]
      _ = (kernelSecondMoment K / 2) *
            ∫ p : ℝ × ℝ, (p.1 ^ 2 * K p.1) * w p.2 *
              (∫ x, (f'' (x - p.2 * h * p.1) - f'' x) ^ 2) ∂ρ := by
          congr 1
          refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
          exact integral_const_mul _ _
  have h_diff_tend :
      Tendsto (fun h : ℝ ↦
          ∫ x, (((∫ z, K z * f (x - h * z)) - f x) / h ^ 2 -
            (1 / 2) * kernelSecondMoment K * f'' x) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    rw [Filter.tendsto_iff_seq_tendsto]
    intro a ha
    have ha_pos : ∀ᶠ k in atTop, 0 < a k := (tendsto_nhdsWithin_iff.mp ha).2
    have ha_zero : Tendsto a atTop (𝓝 0) := (tendsto_nhdsWithin_iff.mp ha).1
    let F : ℕ → ℝ × ℝ → ℝ := fun k p ↦
      (p.1 ^ 2 * K p.1) * w p.2 * ∫ x, (f'' (x - p.2 * a k * p.1) - f'' x) ^ 2
    have hF_meas (k : ℕ) : AEStronglyMeasurable (F k) ρ := by
      have hm :
          Measurable (fun q : (ℝ × ℝ) × ℝ ↦
            (q.1.1 ^ 2 * K q.1.1) * w q.1.2 *
              (f'' (q.2 - q.1.2 * a k * q.1.1) - f'' q.2) ^ 2) := by
        refine (((((measurable_fst.comp measurable_fst).pow_const 2).mul
          (hK_meas.comp (measurable_fst.comp measurable_fst))).mul
          (hw_meas.comp (measurable_snd.comp measurable_fst))).mul ?_)
        exact ((hcont''.measurable.comp (measurable_snd.sub
          (((measurable_snd.comp measurable_fst).mul_const (a k)).mul
            (measurable_fst.comp measurable_fst)))).sub
          (hcont''.measurable.comp measurable_snd)).pow_const 2
      have hF_eq :
          F k = fun p : ℝ × ℝ ↦ ∫ x, (p.1 ^ 2 * K p.1) * w p.2 *
            (f'' (x - p.2 * a k * p.1) - f'' x) ^ 2 := by
        ext p; exact (integral_const_mul _ _).symm
      rw [hF_eq]
      exact (hm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
    have hbound_int :
        Integrable (fun p : ℝ × ℝ ↦ (p.1 ^ 2 * K p.1) * w p.2 * (4 * ∫ x, f'' x ^ 2)) ρ := by
      have h1 : Integrable (fun z ↦ z ^ 2 * K z) volume := hK_second
      have h2 : Integrable (fun s : ℝ ↦ w s * (4 * ∫ x, f'' x ^ 2)) μs := by
        refine (integrable_const (4 * ∫ x, f'' x ^ 2)).mono'
          (hw_meas.mul_const _).aestronglyMeasurable (ae_of_all _ fun s ↦ ?_)
        have hnn : 0 ≤ 4 * ∫ x, f'' x ^ 2 :=
          mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw_nn s) hnn)]
        exact mul_le_of_le_one_left hnn (hw_le1 s)
      simpa only [mul_assoc] using h1.mul_prod h2
    have hF_tend :
        Tendsto (fun k ↦ ∫ p : ℝ × ℝ, F k p ∂ρ) atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ∫ _p : ℝ × ℝ, (0 : ℝ) ∂ρ := by simp
      rw [h0]
      refine tendsto_integral_of_dominated_convergence
        (fun p : ℝ × ℝ ↦ (p.1 ^ 2 * K p.1) * w p.2 * (4 * ∫ x, f'' x ^ 2))
        hF_meas hbound_int (fun k ↦ ae_of_all _ fun p ↦ ?_) (ae_of_all _ fun p ↦ ?_)
      · have hx_int : Integrable (fun x ↦ (f'' (x - p.2 * a k * p.1) - f'' x) ^ 2) volume := by
          have hm_x : Measurable (fun x ↦ (f'' (x - p.2 * a k * p.1) - f'' x) ^ 2) := by fun_prop
          refine ((hf''2_int.comp_sub_right (p.2 * a k * p.1)).const_mul 2 |>.add
            (hf''2_int.const_mul 2)).mono' hm_x.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
          dsimp only [Pi.add_apply]
          rw [Real.norm_eq_abs, abs_sq]
          nlinarith [sq_nonneg (f'' (x - p.2 * a k * p.1) + f'' x)]
        have h_le4 :
            ∫ x, (f'' (x - p.2 * a k * p.1) - f'' x) ^ 2 ≤ 4 * ∫ x, f'' x ^ 2 := by
          calc ∫ x, (f'' (x - p.2 * a k * p.1) - f'' x) ^ 2
              ≤ ∫ x, 2 * f'' (x - p.2 * a k * p.1) ^ 2 + 2 * f'' x ^ 2 := by
                refine integral_mono hx_int
                  ((hf''2_int.comp_sub_right _).const_mul 2 |>.add (hf''2_int.const_mul 2))
                  fun x ↦ ?_
                dsimp only [Pi.add_apply]
                nlinarith [sq_nonneg (f'' (x - p.2 * a k * p.1) + f'' x)]
            _ = 4 * ∫ x, f'' x ^ 2 := by
                rw [integral_add ((hf''2_int.comp_sub_right _).const_mul 2)
                  (hf''2_int.const_mul 2), integral_const_mul, integral_const_mul,
                  integral_sub_right_eq_self (fun u ↦ f'' u ^ 2) (p.2 * a k * p.1)]
                ring
        have hFk_nn : 0 ≤ F k p :=
          mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (hK_nonneg _)) (hw_nn _))
            (integral_nonneg fun _ ↦ sq_nonneg _)
        rw [Real.norm_eq_abs, abs_of_nonneg hFk_nn]
        exact mul_le_mul_of_nonneg_left h_le4
          (mul_nonneg (mul_nonneg (sq_nonneg _) (hK_nonneg _)) (hw_nn _))
      · have harg : Tendsto (fun k ↦ p.2 * a k * p.1) atTop (𝓝 0) := by
          simpa using ((ha_zero.const_mul p.2).mul_const p.1)
        have htr := (tendsto_integral_sq_sub_translate hcont'' hf''_L2).comp harg
        simpa [F] using htr.const_mul ((p.1 ^ 2 * K p.1) * w p.2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hF_tend.const_mul (kernelSecondMoment K / 2))
      (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_
    filter_upwards [ha_pos] with k hk
    exact (h_uh_int (a k) hk).2
  refine ⟨h_diff_tend, ?_⟩
  let v : ℝ → ℝ := fun x ↦ (1 / 2) * kernelSecondMoment K * f'' x
  have hv_meas : Measurable v := (hcont''.measurable.const_mul _)
  have hv_L2 : MemLp v 2 volume := hf''_L2.const_mul _
  have hv2_int : Integrable (fun x ↦ v x ^ 2) volume := by
    simpa [pow_two] using hv_L2.integrable_sq
  have hv_eq : ∫ x, v x ^ 2 = (1 / 4) * kernelSecondMoment K ^ 2 * ∫ x, f'' x ^ 2 := by
    have heq : (fun x ↦ v x ^ 2) = fun x ↦ ((1 / 4) * kernelSecondMoment K ^ 2) * f'' x ^ 2 := by
      ext x; dsimp only [v]; ring
    rw [heq, integral_const_mul]
  have h_ub_div :
      ∀ᶠ h in 𝓝[>] (0 : ℝ),
        |(∫ x, ((∫ z, K z * f (x - h * z)) - f x) ^ 2) / h ^ 4 -
            (1 / 4) * kernelSecondMoment K ^ 2 * ∫ x, f'' x ^ 2| ≤
          (∫ x, (((∫ z, K z * f (x - h * z)) - f x) / h ^ 2 - v x) ^ 2) +
            2 * √((∫ x, (((∫ z, K z * f (x - h * z)) - f x) / h ^ 2 - v x) ^ 2) *
              ∫ x, v x ^ 2) := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh_gt : (0 : ℝ) < h := hh
    let u : ℝ → ℝ := fun x ↦ ((∫ z, K z * f (x - h * z)) - f x) / h ^ 2
    have hm_u : Measurable u := by
      have hm : Measurable (fun p : ℝ × ℝ ↦ K p.2 * f (p.1 - h * p.2)) :=
        (hK_meas.comp measurable_snd).mul
          (hf_cont.measurable.comp (measurable_fst.sub (measurable_const.mul measurable_snd)))
      exact ((hm.stronglyMeasurable.integral_prod_right'.measurable.sub
        hf_cont.measurable).div_const (h ^ 2))
    have huv_L2 : MemLp (fun x ↦ u x - v x) 2 volume := by
      change MemLp (u - v) 2 volume
      rw [memLp_two_iff_integrable_sq (hm_u.sub hv_meas).aestronglyMeasurable]
      exact (h_uh_int h hh_gt).1
    have hu_L2 : MemLp u 2 volume := by
      convert huv_L2.add hv_L2 using 1
      ext x; simp
    have hu2_int : Integrable (fun x ↦ u x ^ 2) volume := by
      simpa [pow_two] using hu_L2.integrable_sq
    have huv_int : Integrable (fun x ↦ (u x - v x) * v x) volume :=
      huv_L2.integrable_mul hv_L2
    have hu_eq :
        (∫ x, ((∫ z, K z * f (x - h * z)) - f x) ^ 2) / h ^ 4 = ∫ x, u x ^ 2 := by
      have heq :
          (fun x ↦ ((∫ z, K z * f (x - h * z)) - f x) ^ 2) = fun x ↦ h ^ 4 * u x ^ 2 := by
        ext x; dsimp only [u]; field_simp [hh_gt.ne']
      rw [heq, integral_const_mul]
      field_simp [hh_gt.ne']
    have h_alg :
        (∫ x, u x ^ 2) - ∫ x, v x ^ 2 =
          (∫ x, (u x - v x) ^ 2) + 2 * ∫ x, (u x - v x) * v x := by
      have hexp :
          (fun x ↦ u x ^ 2 - v x ^ 2) = fun x ↦ (u x - v x) ^ 2 + 2 * ((u x - v x) * v x) := by
        ext x; ring
      have huv2_int : Integrable (fun x ↦ (u x - v x) ^ 2) volume :=
        (h_uh_int h hh_gt).1
      rw [← integral_sub hu2_int hv2_int, hexp,
        integral_add huv2_int (huv_int.const_mul 2), integral_const_mul]
    have hcs := cauchy_schwarz_integral_sq huv_L2 hv_L2
    have hcs_abs :
        |∫ x, (u x - v x) * v x| ≤ √((∫ x, (u x - v x) ^ 2) * ∫ x, v x ^ 2) :=
      Real.abs_le_sqrt hcs
    rw [hu_eq, ← hv_eq, h_alg]
    calc |(∫ x, (u x - v x) ^ 2) + 2 * ∫ x, (u x - v x) * v x|
        ≤ |∫ x, (u x - v x) ^ 2| + |2 * ∫ x, (u x - v x) * v x| := abs_add_le _ _
      _ = (∫ x, (u x - v x) ^ 2) + 2 * |∫ x, (u x - v x) * v x| := by
          rw [abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _), abs_mul, abs_of_pos two_pos]
      _ ≤ (∫ x, (u x - v x) ^ 2) + 2 * √((∫ x, (u x - v x) ^ 2) * ∫ x, v x ^ 2) := by gcongr
  have h_rhs_tend :
      Tendsto (fun h : ℝ ↦
          (∫ x, (((∫ z, K z * f (x - h * z)) - f x) / h ^ 2 - v x) ^ 2) +
            2 * √((∫ x, (((∫ z, K z * f (x - h * z)) - f x) / h ^ 2 - v x) ^ 2) *
              ∫ x, v x ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    have h1 :
        Tendsto (fun h : ℝ ↦
            2 * √((∫ x, (((∫ z, K z * f (x - h * z)) - f x) / h ^ 2 - v x) ^ 2) *
              ∫ x, v x ^ 2)) (𝓝[>] 0) (𝓝 (2 * √(0 * ∫ x, v x ^ 2))) :=
      ((h_diff_tend.mul_const _).sqrt).const_mul 2
    rw [zero_mul, Real.sqrt_zero, mul_zero] at h1
    simpa only [v, one_div, add_zero] using h_diff_tend.add h1
  have h_sub_tend :
      Tendsto (fun h : ℝ ↦
          |(∫ x, ((∫ z, K z * f (x - h * z)) - f x) ^ 2) / h ^ 4 -
            (1 / 4) * kernelSecondMoment K ^ 2 * ∫ x, f'' x ^ 2|) (𝓝[>] 0) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_rhs_tend
      (Eventually.of_forall fun _ ↦ abs_nonneg _) h_ub_div
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using h_sub_tend)

/-- **Asymptotic Integrated Squared Bias of the KDE** (Wasserman, Theorem 20.14):
Under `K ≥ 0`, `∫ K = 1`, `∫ z K(z) = 0`, `∫ z^2 K(z) < ∞`, and `C²` bounded density `f` with
`f'' ∈ L² ∩ L^∞`:
1. `∫ ((𝔼[f̂_{n,h}(x)] - f(x)) / h^2 - (1/2) μ₂(K) f''(x))^2 dx → 0` as `h → 0⁺`.
2. `(∫ (𝔼[f̂_{n,h}(x)] - f(x))^2 dx) / h^4 → (1/4) μ₂(K)^2 ∫ (f'')^2` as `h → 0⁺`. -/
theorem kde_integrated_bias_sq_asymptotic {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ν : Measure ℝ} {f f' f'' K : ℝ → ℝ} {n : ℕ} (hn : 0 < n)
    (X : Fin n → Ω → ℝ) (hX_meas : ∀ i, Measurable (X i))
    (hX_law : ∀ i, P.map (X i) = ν) (hf : TauCeti.HasDensity ν volume f)
    (hK_nonneg : ∀ z, 0 ≤ K z) (hK_meas : Measurable K) (hK_int : Integrable K volume)
    (hK1 : ∫ z, K z = 1) (hK_first : Integrable (fun z ↦ z * K z) volume)
    (hK_symm : ∫ z, z * K z = 0) (hK_second : Integrable (fun z ↦ z ^ 2 * K z) volume)
    (hf' : ∀ y, HasDerivAt f (f' y) y) (hf'' : ∀ y, HasDerivAt f' (f'' y) y)
    (hcont'' : Continuous f'') {M : ℝ} (hM : ∀ y, |f'' y| ≤ M)
    (hf''_L2 : MemLp f'' 2 volume) {B : ℝ} (hf_bdd : ∀ y, |f y| ≤ B) :
    Tendsto (fun h : ℝ ↦
        ∫ x, ((P[fun ω ↦ TauCeti.finiteKernelDensityEstimator K h (fun i ↦ X i ω) x] -
          f x) / h ^ 2 - (1 / 2) * kernelSecondMoment K * f'' x) ^ 2)
      (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun h : ℝ ↦
          (∫ x, (P[fun ω ↦ TauCeti.finiteKernelDensityEstimator K h (fun i ↦ X i ω) x] -
            f x) ^ 2) / h ^ 4)
        (𝓝[>] 0) (𝓝 ((1 / 4) * kernelSecondMoment K ^ 2 * ∫ x, f'' x ^ 2)) := by
  have hprob_nu : IsProbabilityMeasure ν := by
    have hmap : IsProbabilityMeasure (P.map (X ⟨0, hn⟩)) := inferInstance
    rwa [hX_law ⟨0, hn⟩] at hmap
  have hconv := kdeConv_integrated_bias_sq_asymptotic hK_nonneg hK_meas hK_int hK1 hK_first
    hK_symm hK_second hf' hf'' hcont'' hM hf''_L2 hf_bdd
  have h_mean_eq {h : ℝ} (hh : 0 < h) (x : ℝ) :
      P[fun ω ↦ TauCeti.finiteKernelDensityEstimator K h (fun i ↦ X i ω) x] =
        ∫ z, K z * f (x - h * z) :=
    (finiteKDE_expectation_eq_conv hn hh X hX_meas hX_law hf hK_meas x
      (finiteKDE_integrable_kernel_nu hh hf hK_meas hK_int hf_bdd)).2
  refine ⟨?_, ?_⟩
  · refine hconv.1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [h_mean_eq hh x]
  · refine hconv.2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    congr 1
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [h_mean_eq hh x]

/-- **Asymptotic KDE MISE Expansion** (Wasserman, Theorem 20.14):
For a bandwidth schedule `h : ℕ → ℝ` with `∀ᶠ n, 0 < h n`, `h n → 0`, and `n h n → ∞`, let
`c₁ := (1/4) μ₂(K)^2 ∫ (f'')^2` and `c₂ := R(K)`:
1. `|MISE(f̂_{n, h_n}, f) - (c₁ h_n^4 + c₂ / (n h_n))| / (h_n^4 + (n h_n)⁻¹) → 0`.
2. `MISE(f̂_{n, h_n}, f) → 0`.
3. When `0 < c₁` and `0 < c₂`, `MISE(f̂_{n, h_n}, f) / (c₁ h_n^4 + c₂ / (n h_n)) → 1`. -/
theorem kde_mise_asymptotic {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ν : Measure ℝ} {f f' f'' K : ℝ → ℝ}
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i)) (hX_law : ∀ i, P.map (X i) = ν)
    (hX_indep : iIndepFun X P) (hf : TauCeti.HasDensity ν volume f)
    (hK_nonneg : ∀ z, 0 ≤ K z) (hK_meas : Measurable K) (hK_int : Integrable K volume)
    (hK1 : ∫ z, K z = 1) (hK_first : Integrable (fun z ↦ z * K z) volume)
    (hK_symm : ∫ z, z * K z = 0) (hK_second : Integrable (fun z ↦ z ^ 2 * K z) volume)
    (hK_L2 : Integrable (fun u ↦ K u ^ 2) volume)
    (hf' : ∀ y, HasDerivAt f (f' y) y) (hf'' : ∀ y, HasDerivAt f' (f'' y) y)
    (hcont'' : Continuous f'') {M : ℝ} (hM : ∀ y, |f'' y| ≤ M)
    (hf''_L2 : MemLp f'' 2 volume) {B : ℝ} (hf_bdd : ∀ y, |f y| ≤ B)
    (h : ℕ → ℝ) (hh_pos : ∀ᶠ n in atTop, 0 < h n) (hh_zero : Tendsto h atTop (𝓝 0))
    (hnh_top : Tendsto (fun n : ℕ ↦ (n : ℝ) * h n) atTop atTop) :
    let c₁ : ℝ := (1 / 4) * kernelSecondMoment K ^ 2 * ∫ x, f'' x ^ 2
    let c₂ : ℝ := kernelL2NormSq K
    Tendsto (fun n ↦
        |mise P f (fun ω t ↦
            TauCeti.finiteKernelDensityEstimator K (h n) (fun i : Fin n ↦ X i ω) t) -
            asympKDEMISE c₁ c₂ n (h n)| /
          ((h n) ^ 4 + ((n : ℝ) * h n)⁻¹)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦
        mise P f (fun ω t ↦
          TauCeti.finiteKernelDensityEstimator K (h n) (fun i : Fin n ↦ X i ω) t))
        atTop (𝓝 0) ∧
      (0 < c₁ → 0 < c₂ →
        Tendsto (fun n ↦
          mise P f (fun ω t ↦
              TauCeti.finiteKernelDensityEstimator K (h n) (fun i : Fin n ↦ X i ω) t) /
            asympKDEMISE c₁ c₂ n (h n)) atTop (𝓝 1)) := by
  intro c₁ c₂
  have hprob_nu : IsProbabilityMeasure ν := by
    have hmap : IsProbabilityMeasure (P.map (X 0)) := inferInstance
    rwa [hX_law 0] at hmap
  have hf_L2 : MemLp f 2 volume := hasDensity_memLp_two_of_bdd hf hf_bdd
  have hconv_bias := (kdeConv_integrated_bias_sq_asymptotic hK_nonneg hK_meas hK_int hK1 hK_first
    hK_symm hK_second hf' hf'' hcont'' hM hf''_L2 hf_bdd).2
  have hh_nhds : Tendsto h atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hh_zero hh_pos
  have hbias_lim :
      Tendsto (fun n ↦
          |(∫ x, ((∫ z, K z * f (x - h n * z)) - f x) ^ 2) / (h n) ^ 4 - c₁|)
        atTop (𝓝 0) := by
    have h1 := hconv_bias.comp hh_nhds
    exact tendsto_iff_norm_sub_tendsto_zero.mp (by simpa only [Real.norm_eq_abs] using h1)
  set C_var : ℝ := (∫ z, |K z|) ^ 2 * ∫ x, f x ^ 2
  have hC_var_nn : 0 ≤ C_var :=
    mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)
  have h_rel_ub :
      ∀ᶠ n in atTop,
        |mise P f (fun ω t ↦
            TauCeti.finiteKernelDensityEstimator K (h n) (fun i : Fin n ↦ X i ω) t) -
            asympKDEMISE c₁ c₂ n (h n)| /
          ((h n) ^ 4 + ((n : ℝ) * h n)⁻¹) ≤
          |(∫ x, ((∫ z, K z * f (x - h n * z)) - f x) ^ 2) / (h n) ^ 4 - c₁| + C_var * h n := by
    filter_upwards [eventually_ge_atTop 1, hh_pos] with n hn1 hh_n
    have hn : 0 < n := by omega
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hnh_inv_pos : 0 < ((n : ℝ) * h n)⁻¹ := inv_pos.mpr (mul_pos hn_pos hh_n)
    have hh4_pos : 0 < (h n) ^ 4 := pow_pos hh_n 4
    have hD_pos : 0 < (h n) ^ 4 + ((n : ℝ) * h n)⁻¹ := by positivity
    have hdecomp := kde_mise_decomp (P := P) hn hh_n (fun i : Fin n ↦ X i) (fun i ↦ hX_meas i)
      hf_L2 hK_meas hK_L2
    have hmean_eq (x : ℝ) :
        P[fun ω ↦ TauCeti.finiteKernelDensityEstimator K (h n) (fun i : Fin n ↦ X i ω) x] =
          ∫ z, K z * f (x - h n * z) :=
      (finiteKDE_expectation_eq_conv hn hh_n (fun i : Fin n ↦ X i) (fun i ↦ hX_meas i)
        (fun i ↦ hX_law i) hf hK_meas x
        (finiteKDE_integrable_kernel_nu hh_n hf hK_meas hK_int hf_bdd)).2
    have hvar := kde_integrated_variance_sub_le hn hh_n (fun i : Fin n ↦ X i)
      (fun i ↦ hX_meas i) (fun i ↦ hX_law i) (hX_indep.precomp Fin.val_injective) hf
      hK_meas hK_int hK_L2 hf_bdd
    set B_n : ℝ := ∫ x, ((∫ z, K z * f (x - h n * z)) - f x) ^ 2
    set V_n : ℝ :=
      ∫ x, Var[fun ω ↦ TauCeti.finiteKernelDensityEstimator K (h n) (fun i : Fin n ↦ X i ω) x; P]
    have hmise_eq :
        mise P f (fun ω t ↦
            TauCeti.finiteKernelDensityEstimator K (h n) (fun i : Fin n ↦ X i ω) t) =
          B_n + V_n := by
      rw [hdecomp]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [hmean_eq x]
    have hdiff :
        mise P f (fun ω t ↦
            TauCeti.finiteKernelDensityEstimator K (h n) (fun i : Fin n ↦ X i ω) t) -
            asympKDEMISE c₁ c₂ n (h n) =
          (B_n - c₁ * (h n) ^ 4) + (V_n - c₂ / ((n : ℝ) * h n)) := by
      rw [hmise_eq]; unfold asympKDEMISE; ring
    have hB_abs :
        |B_n - c₁ * (h n) ^ 4| / ((h n) ^ 4 + ((n : ℝ) * h n)⁻¹) ≤ |B_n / (h n) ^ 4 - c₁| := by
      calc |B_n - c₁ * (h n) ^ 4| / ((h n) ^ 4 + ((n : ℝ) * h n)⁻¹)
          ≤ |B_n - c₁ * (h n) ^ 4| / (h n) ^ 4 :=
            div_le_div_of_nonneg_left (abs_nonneg _) hh4_pos (le_add_of_nonneg_right hnh_inv_pos.le)
        _ = |B_n - c₁ * (h n) ^ 4| / |(h n) ^ 4| := by rw [abs_of_pos hh4_pos]
        _ = |B_n / (h n) ^ 4 - c₁| := by
            rw [← abs_div]
            congr 1
            field_simp [hh_n.ne']
    have hV_abs :
        |V_n - c₂ / ((n : ℝ) * h n)| / ((h n) ^ 4 + ((n : ℝ) * h n)⁻¹) ≤ C_var * h n := by
      have hab : |V_n - c₂ / ((n : ℝ) * h n)| ≤ (n : ℝ)⁻¹ * C_var := by
        rw [abs_sub_comm, abs_of_nonneg hvar.1]
        simpa [c₂, C_var, mul_assoc] using hvar.2
      calc |V_n - c₂ / ((n : ℝ) * h n)| / ((h n) ^ 4 + ((n : ℝ) * h n)⁻¹)
          ≤ ((n : ℝ)⁻¹ * C_var) / ((h n) ^ 4 + ((n : ℝ) * h n)⁻¹) :=
            div_le_div_of_nonneg_right hab hD_pos.le
        _ ≤ ((n : ℝ)⁻¹ * C_var) / ((n : ℝ) * h n)⁻¹ :=
            div_le_div_of_nonneg_left (by positivity) hnh_inv_pos
              (le_add_of_nonneg_left (pow_nonneg hh_n.le 4))
        _ = C_var * h n := by field_simp [hn_pos.ne', hh_n.ne']
    calc |mise P f (fun ω t ↦
            TauCeti.finiteKernelDensityEstimator K (h n) (fun i : Fin n ↦ X i ω) t) -
            asympKDEMISE c₁ c₂ n (h n)| / ((h n) ^ 4 + ((n : ℝ) * h n)⁻¹)
        = |(B_n - c₁ * (h n) ^ 4) + (V_n - c₂ / ((n : ℝ) * h n))| /
            ((h n) ^ 4 + ((n : ℝ) * h n)⁻¹) := by rw [hdiff]
      _ ≤ (|B_n - c₁ * (h n) ^ 4| + |V_n - c₂ / ((n : ℝ) * h n)|) /
            ((h n) ^ 4 + ((n : ℝ) * h n)⁻¹) :=
          div_le_div_of_nonneg_right (abs_add_le _ _) hD_pos.le
      _ = |B_n - c₁ * (h n) ^ 4| / ((h n) ^ 4 + ((n : ℝ) * h n)⁻¹) +
            |V_n - c₂ / ((n : ℝ) * h n)| / ((h n) ^ 4 + ((n : ℝ) * h n)⁻¹) := by ring
      _ ≤ |B_n / (h n) ^ 4 - c₁| + C_var * h n := add_le_add hB_abs hV_abs
  have h_rhs_tend :
      Tendsto (fun n ↦
          |(∫ x, ((∫ z, K z * f (x - h n * z)) - f x) ^ 2) / (h n) ^ 4 - c₁| + C_var * h n)
        atTop (𝓝 0) := by
    simpa using hbias_lim.add (hh_zero.const_mul C_var)
  have h_rel_tend :
      Tendsto (fun n ↦
          |mise P f (fun ω t ↦
              TauCeti.finiteKernelDensityEstimator K (h n) (fun i : Fin n ↦ X i ω) t) -
              asympKDEMISE c₁ c₂ n (h n)| /
            ((h n) ^ 4 + ((n : ℝ) * h n)⁻¹)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_rhs_tend ?_ h_rel_ub
    filter_upwards [hh_pos] with n hh_n
    exact div_nonneg (abs_nonneg _)
      (add_nonneg (pow_nonneg hh_n.le 4) (inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) hh_n.le)))
  refine ⟨h_rel_tend, ?_, fun hc₁ hc₂ ↦ ?_⟩
  · have hD_tend : Tendsto (fun n ↦ (h n) ^ 4 + ((n : ℝ) * h n)⁻¹) atTop (𝓝 0) := by
      simpa using (hh_zero.pow 4).add (tendsto_inv_atTop_zero.comp hnh_top)
    have hasymp_tend : Tendsto (fun n ↦ asympKDEMISE c₁ c₂ n (h n)) atTop (𝓝 0) := by
      have heq :
          (fun n ↦ asympKDEMISE c₁ c₂ n (h n)) =
            fun n ↦ c₁ * (h n) ^ 4 + c₂ * ((n : ℝ) * h n)⁻¹ := by
        ext n; unfold asympKDEMISE; ring
      rw [heq]
      simpa using ((hh_zero.pow 4).const_mul c₁).add
        ((tendsto_inv_atTop_zero.comp hnh_top).const_mul c₂)
    have hdiff_tend :
        Tendsto (fun n ↦
            mise P f (fun ω t ↦
              TauCeti.finiteKernelDensityEstimator K (h n) (fun i : Fin n ↦ X i ω) t) -
              asympKDEMISE c₁ c₂ n (h n)) atTop (𝓝 0) := by
      have h_mul :
          Tendsto (fun n ↦
              (|mise P f (fun ω t ↦
                  TauCeti.finiteKernelDensityEstimator K (h n) (fun i : Fin n ↦ X i ω) t) -
                  asympKDEMISE c₁ c₂ n (h n)| /
                ((h n) ^ 4 + ((n : ℝ) * h n)⁻¹)) * ((h n) ^ 4 + ((n : ℝ) * h n)⁻¹))
            atTop (𝓝 0) := by
        simpa using h_rel_tend.mul hD_tend
      have h_eq :
          ∀ᶠ n in atTop,
            |mise P f (fun ω t ↦
                TauCeti.finiteKernelDensityEstimator K (h n) (fun i : Fin n ↦ X i ω) t) -
                asympKDEMISE c₁ c₂ n (h n)| =
              (|mise P f (fun ω t ↦
                  TauCeti.finiteKernelDensityEstimator K (h n) (fun i : Fin n ↦ X i ω) t) -
                  asympKDEMISE c₁ c₂ n (h n)| /
                ((h n) ^ 4 + ((n : ℝ) * h n)⁻¹)) * ((h n) ^ 4 + ((n : ℝ) * h n)⁻¹) := by
        filter_upwards [eventually_ge_atTop 1, hh_pos] with n hn1 hh_n
        have hD_pos : 0 < (h n) ^ 4 + ((n : ℝ) * h n)⁻¹ := by
          have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
          positivity
        rw [div_mul_cancel₀ _ hD_pos.ne']
      have h_abs := h_mul.congr' (EventuallyEq.symm h_eq)
      exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa only [sub_zero, Real.norm_eq_abs]
        using h_abs)
    simpa using hdiff_tend.add hasymp_tend
  · set c : ℝ := min c₁ c₂
    have hc_pos : 0 < c := lt_min hc₁ hc₂
    have h_ratio_bound :
        ∀ᶠ n in atTop,
          |mise P f (fun ω t ↦
              TauCeti.finiteKernelDensityEstimator K (h n) (fun i : Fin n ↦ X i ω) t) /
              asympKDEMISE c₁ c₂ n (h n) - 1| ≤
            (|mise P f (fun ω t ↦
                TauCeti.finiteKernelDensityEstimator K (h n) (fun i : Fin n ↦ X i ω) t) -
                asympKDEMISE c₁ c₂ n (h n)| /
              ((h n) ^ 4 + ((n : ℝ) * h n)⁻¹)) / c := by
      filter_upwards [eventually_ge_atTop 1, hh_pos] with n hn1 hh_n
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hnh_pos : 0 < ((n : ℝ) * h n)⁻¹ := inv_pos.mpr (mul_pos hn_pos hh_n)
      have hD_pos : 0 < (h n) ^ 4 + ((n : ℝ) * h n)⁻¹ := by positivity
      have h_asymp_ge :
          c * ((h n) ^ 4 + ((n : ℝ) * h n)⁻¹) ≤ asympKDEMISE c₁ c₂ n (h n) := by
        unfold asympKDEMISE
        calc c * ((h n) ^ 4 + ((n : ℝ) * h n)⁻¹)
            = c * (h n) ^ 4 + c * ((n : ℝ) * h n)⁻¹ := by ring
          _ ≤ c₁ * (h n) ^ 4 + c₂ * ((n : ℝ) * h n)⁻¹ :=
              add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (pow_nonneg hh_n.le 4))
                (mul_le_mul_of_nonneg_right (min_le_right _ _) hnh_pos.le)
          _ = c₁ * (h n) ^ 4 + c₂ / ((n : ℝ) * h n) := by ring
      have h_asymp_pos : 0 < asympKDEMISE c₁ c₂ n (h n) :=
        lt_of_lt_of_le (mul_pos hc_pos hD_pos) h_asymp_ge
      rw [show mise P f (fun ω t ↦
            TauCeti.finiteKernelDensityEstimator K (h n) (fun i : Fin n ↦ X i ω) t) /
            asympKDEMISE c₁ c₂ n (h n) - 1 =
          (mise P f (fun ω t ↦
            TauCeti.finiteKernelDensityEstimator K (h n) (fun i : Fin n ↦ X i ω) t) -
            asympKDEMISE c₁ c₂ n (h n)) / asympKDEMISE c₁ c₂ n (h n)
          by field_simp [h_asymp_pos.ne']]
      rw [abs_div, abs_of_pos h_asymp_pos]
      calc |mise P f (fun ω t ↦
              TauCeti.finiteKernelDensityEstimator K (h n) (fun i : Fin n ↦ X i ω) t) -
              asympKDEMISE c₁ c₂ n (h n)| / asympKDEMISE c₁ c₂ n (h n)
          ≤ |mise P f (fun ω t ↦
                TauCeti.finiteKernelDensityEstimator K (h n) (fun i : Fin n ↦ X i ω) t) -
                asympKDEMISE c₁ c₂ n (h n)| / (c * ((h n) ^ 4 + ((n : ℝ) * h n)⁻¹)) :=
            div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos hc_pos hD_pos) h_asymp_ge
        _ = (|mise P f (fun ω t ↦
                TauCeti.finiteKernelDensityEstimator K (h n) (fun i : Fin n ↦ X i ω) t) -
                asympKDEMISE c₁ c₂ n (h n)| / ((h n) ^ 4 + ((n : ℝ) * h n)⁻¹)) / c := by
            rw [mul_comm c, div_mul_eq_div_div]
    have h_sub_tend :
        Tendsto (fun n ↦
          |mise P f (fun ω t ↦
              TauCeti.finiteKernelDensityEstimator K (h n) (fun i : Fin n ↦ X i ω) t) /
              asympKDEMISE c₁ c₂ n (h n) - 1|) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using h_rel_tend.div_const c)
        (Eventually.of_forall fun _ ↦ abs_nonneg _) h_ratio_bound
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using h_sub_tend)

/-- **Achievable `n^{-4/5}` Optimal KDE MISE Rate** (Wasserman, Theorem 20.14):
With `h_* n := kdeOptimalBandwidth c₁ c₂ n = (c₂ / (4 c₁ n))^(1/5)`,
`MISE(f̂_{n, h_* n}, f) / (5 c₁ (c₂ / (4 c₁))^(4/5) n^(-4/5)) → 1`. -/
theorem kde_mise_optimal_rate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ν : Measure ℝ} {f f' f'' K : ℝ → ℝ}
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i)) (hX_law : ∀ i, P.map (X i) = ν)
    (hX_indep : iIndepFun X P) (hf : TauCeti.HasDensity ν volume f)
    (hK_nonneg : ∀ z, 0 ≤ K z) (hK_meas : Measurable K) (hK_int : Integrable K volume)
    (hK1 : ∫ z, K z = 1) (hK_first : Integrable (fun z ↦ z * K z) volume)
    (hK_symm : ∫ z, z * K z = 0) (hK_second : Integrable (fun z ↦ z ^ 2 * K z) volume)
    (hK_L2 : Integrable (fun u ↦ K u ^ 2) volume)
    (hf' : ∀ y, HasDerivAt f (f' y) y) (hf'' : ∀ y, HasDerivAt f' (f'' y) y)
    (hcont'' : Continuous f'') {M : ℝ} (hM : ∀ y, |f'' y| ≤ M)
    (hf''_L2 : MemLp f'' 2 volume) {B : ℝ} (hf_bdd : ∀ y, |f y| ≤ B)
    (hc₁ : 0 < (1 / 4) * kernelSecondMoment K ^ 2 * ∫ x, f'' x ^ 2)
    (hc₂ : 0 < kernelL2NormSq K) :
    let c₁ : ℝ := (1 / 4) * kernelSecondMoment K ^ 2 * ∫ x, f'' x ^ 2
    let c₂ : ℝ := kernelL2NormSq K
    let h_opt : ℕ → ℝ := kdeOptimalBandwidth c₁ c₂
    Tendsto (fun n ↦
        mise P f (fun ω t ↦
            TauCeti.finiteKernelDensityEstimator K (h_opt n) (fun i : Fin n ↦ X i ω) t) /
          ((5 * c₁ * (c₂ / (4 * c₁)) ^ ((4 : ℝ) / 5)) * (n : ℝ) ^ (-(4 : ℝ) / 5)))
      atTop (𝓝 1) := by
  intro c₁ c₂ h_opt
  have hh_pos : ∀ᶠ n in atTop, 0 < h_opt n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (kde_mise_optimal_bandwidth (by omega : 0 < n) hc₁ hc₂).1
  have h_inner_tend : Tendsto (fun n : ℕ ↦ c₂ / (4 * c₁ * (n : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop)
  have hh_zero : Tendsto h_opt atTop (𝓝 0) := by
    have hpow := h_inner_tend.rpow_const (p := (1 : ℝ) / 5) (Or.inr (by norm_num))
    rw [Real.zero_rpow (by norm_num)] at hpow
    exact hpow
  have hnh_top : Tendsto (fun n : ℕ ↦ (n : ℝ) * h_opt n) atTop atTop := by
    have h5_top : Tendsto (fun n : ℕ ↦ ((n : ℝ) * h_opt n) ^ 5) atTop atTop := by
      have heq : ∀ᶠ n : ℕ in atTop, ((n : ℝ) * h_opt n) ^ 5 = (c₂ / (4 * c₁)) * (n : ℝ) ^ 4 := by
        filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        have hnn : (0 : ℝ) ≤ c₂ / (4 * c₁ * (n : ℝ)) := by positivity
        have h5 : h_opt n ^ 5 = c₂ / (4 * c₁ * (n : ℝ)) := by
          calc h_opt n ^ 5 = ((c₂ / (4 * c₁ * (n : ℝ))) ^ ((1 : ℝ) / 5)) ^ (5 : ℝ) := by norm_cast
            _ = (c₂ / (4 * c₁ * (n : ℝ))) ^ (((1 : ℝ) / 5) * 5) := (Real.rpow_mul hnn _ _).symm
            _ = c₂ / (4 * c₁ * (n : ℝ)) := by norm_num
        rw [mul_pow, h5]
        field_simp [hn_pos.ne', hc₁.ne']
      refine Tendsto.congr' (EventuallyEq.symm heq) ?_
      have hpow4 : Tendsto (fun x : ℝ ↦ x ^ 4) atTop atTop := tendsto_pow_atTop (by norm_num)
      exact Tendsto.const_mul_atTop (div_pos hc₂ (by positivity))
        (hpow4.comp tendsto_natCast_atTop_atTop)
    refine tendsto_atTop_atTop.mpr fun K ↦ ?_
    have h_ev := (h5_top.eventually (eventually_ge_atTop ((max K 0) ^ 5))).and
      (hh_pos.and (eventually_ge_atTop 1))
    obtain ⟨N, hN⟩ := eventually_atTop.mp h_ev
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨h5, hh_n, _⟩ := hN n hn
    have hnn : 0 ≤ (n : ℝ) * h_opt n := mul_nonneg (Nat.cast_nonneg n) hh_n.le
    have hle : max K 0 ≤ (n : ℝ) * h_opt n := by
      by_contra hlt
      push Not at hlt
      have : ((n : ℝ) * h_opt n) ^ 5 < (max K 0) ^ 5 := pow_lt_pow_left₀ hlt hnn (by norm_num)
      linarith
    exact (le_max_left K 0).trans hle
  have hasymp := (kde_mise_asymptotic hX_meas hX_law hX_indep hf hK_nonneg hK_meas hK_int hK1
    hK_first hK_symm hK_second hK_L2 hf' hf'' hcont'' hM hf''_L2 hf_bdd h_opt hh_pos hh_zero
    hnh_top).2.2 hc₁ hc₂
  refine hasymp.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hval := (kde_mise_optimal_bandwidth (by omega : 0 < n) hc₁ hc₂).2.2
  rw [← hval]

/-- Self-convolution `(K * K̃)(u) = ∫ t, K(t) K(t - u) dt` for the KDE cross-validation
double-sum shortcut (Wasserman, Theorem 20.15). -/
noncomputable def kernelSelfConv (K : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ t, K t * K (t - u)

/-- **Double-Sum Shortcut Formula for KDE Cross-Validation** (Wasserman, Theorem 20.15):
For `1 < n`, `0 < h`, and measurable `K ∈ L²`,
`Ĵ(h) = (n^2 h)⁻¹ ∑ᵢ ∑ⱼ (K * K̃)((Xⱼ - Xᵢ)/h) -`
`(2 / (n (n - 1) h)) ∑ᵢ ∑_{j ≠ i} K((Xᵢ - Xⱼ)/h)`. -/
theorem kdeCV_eq_double_sum {K : ℝ → ℝ} {n : ℕ} (hn : 1 < n) {h : ℝ} (hh : 0 < h)
    (hK_meas : Measurable K) (hK_L2 : Integrable (fun u ↦ K u ^ 2) volume)
    (x : Fin n → ℝ) :
    kdeCV K h x =
      ((n : ℝ) ^ 2 * h)⁻¹ * ∑ i : Fin n, ∑ j : Fin n, kernelSelfConv K ((x j - x i) / h) -
        (2 / ((n : ℝ) * ((n : ℝ) - 1) * h)) *
          ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, K ((x i - x j) / h) := by
  have hn_pos : 0 < n := lt_trans Nat.zero_lt_one hn
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) < n := by exact_mod_cast hn
    linarith
  have h_sub_sq_int (u : ℝ) : Integrable (fun t ↦ K ((t - u) / h) ^ 2) volume :=
    integrable_kernel_sub_div hh hK_L2 u
  have h_pair_int (i j : Fin n) :
      Integrable (fun t ↦ K ((t - x i) / h) * K ((t - x j) / h)) volume := by
    have hm : Measurable (fun t ↦ K ((t - x i) / h) * K ((t - x j) / h)) :=
      (hK_meas.comp ((measurable_id.sub_const _).div_const h)).mul
        (hK_meas.comp ((measurable_id.sub_const _).div_const h))
    refine (((h_sub_sq_int (x i)).add (h_sub_sq_int (x j))).const_mul (1 / 2)).mono'
      hm.aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_mul, ← sq_abs (K ((t - x i) / h)), ← sq_abs (K ((t - x j) / h))]
    nlinarith [sq_nonneg (|K ((t - x i) / h)| - |K ((t - x j) / h)|)]
  have h_pair_eq (i j : Fin n) :
      ∫ t, K ((t - x i) / h) * K ((t - x j) / h) = h * kernelSelfConv K ((x j - x i) / h) := by
    have h1 :
        ∫ t, K ((t - x i) / h) * K ((t - x j) / h) =
          ∫ u, K (u / h) * K (u / h - (x j - x i) / h) := by
      rw [← integral_sub_right_eq_self (fun t ↦ K ((t - x i) / h) * K ((t - x j) / h)) (-(x i))]
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      dsimp only
      rw [sub_neg_eq_add, add_sub_cancel_right,
        show (u + x i - x j) / h = u / h - (x j - x i) / h by ring]
    have hc := Measure.integral_comp_div (fun s ↦ K s * K (s - (x j - x i) / h)) h
    simp only [smul_eq_mul, abs_of_pos hh] at hc
    rw [h1, hc, kernelSelfConv]
  have h_sq_eq :
      ∫ t, TauCeti.finiteKernelDensityEstimator K h x t ^ 2 =
        ((n : ℝ) ^ 2 * h)⁻¹ * ∑ i : Fin n, ∑ j : Fin n, kernelSelfConv K ((x j - x i) / h) := by
    have hfun :
        (fun t ↦ TauCeti.finiteKernelDensityEstimator K h x t ^ 2) =
          fun t ↦ (((n : ℝ) * h)⁻¹) ^ 2 *
            ∑ i : Fin n, ∑ j : Fin n, K ((t - x i) / h) * K ((t - x j) / h) := by
      ext t
      rw [TauCeti.finiteKernelDensityEstimator_eq_mul_sum, Fintype.card_fin, mul_pow]
      congr 1
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
    rw [hfun, integral_const_mul, integral_finsetSum _ fun i _ ↦ ?_]
    · have hsum_j (i : Fin n) :
          ∫ t, ∑ j : Fin n, K ((t - x i) / h) * K ((t - x j) / h) =
            ∑ j : Fin n, h * kernelSelfConv K ((x j - x i) / h) := by
        rw [integral_finsetSum _ fun j _ ↦ h_pair_int i j]
        refine Finset.sum_congr rfl fun j _ ↦ h_pair_eq i j
      simp_rw [hsum_j, ← Finset.mul_sum]
      field_simp [hn_ne, hh.ne']
    · exact integrable_finsetSum _ fun j _ ↦ h_pair_int i j
  have h_loo_eq :
      2 * (n : ℝ)⁻¹ * ∑ i : Fin n, kdeLOO K h x i (x i) =
        (2 / ((n : ℝ) * ((n : ℝ) - 1) * h)) *
          ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, K ((x i - x j) / h) := by
    have hsum_eq :
        ∑ i : Fin n, kdeLOO K h x i (x i) =
          (((n : ℝ) - 1) * h)⁻¹ *
            ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, K ((x i - x j) / h) := by
      simp only [kdeLOO, ← Finset.mul_sum]
    rw [hsum_eq, ← mul_assoc]
    congr 1
    field_simp [hn_ne, hn1_pos.ne', hh.ne']
  unfold kdeCV
  rw [h_sq_eq, h_loo_eq]

/-- **Shifted Abstract Oracle-Ratio Step for Stone's Optimality** (Wasserman, Theorem 20.16):
Generalizes `stone_cv_optimality` to allow random (`(n, ω)`-dependent, `h`-independent) shift
constants `C : ℕ → Ω → ℝ`, eventual positivity of `MISE`, and without requiring global
positivity of random `ISE` (which follows automatically on the uniform relative error event). -/
theorem stone_cv_optimality_shift {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (H : ℕ → Finset ℝ) (hH : ∀ n, (H n).Nonempty)
    (Jhat ISE : ℕ → Ω → ℝ → ℝ) (MISE : ℕ → ℝ → ℝ) (C : ℕ → Ω → ℝ) (h_cv : ℕ → Ω → ℝ)
    (hcv_mem : ∀ n ω, h_cv n ω ∈ H n)
    (hcv_min : ∀ n ω, ∀ h ∈ H n, Jhat n ω (h_cv n ω) ≤ Jhat n ω h)
    (hMISE_pos : ∀ᶠ n in Filter.atTop, ∀ h ∈ H n, 0 < MISE n h)
    (hJ_unif : ∀ ε > 0, Tendsto
      (fun n ↦ P.real {ω | ∃ h ∈ H n, ε * MISE n h < |Jhat n ω h + C n ω - ISE n ω h|})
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
  have h1ε_pos : 0 < 1 - ε := by linarith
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
  have hle_sum :
      ∀ᶠ n in Filter.atTop,
        P.real {ω | η < |ISE n ω (h_cv n ω) / (H n).inf' (hH n) (ISE n ω) - 1|} ≤
          P.real {ω | ∃ h ∈ H n, ε * MISE n h < |Jhat n ω h + C n ω - ISE n ω h|} +
            P.real {ω | ∃ h ∈ H n, ε * MISE n h < |ISE n ω h - MISE n h|} := by
    filter_upwards [hMISE_pos] with n hMISE_n
    have h_sub :
        {ω | η < |ISE n ω (h_cv n ω) / (H n).inf' (hH n) (ISE n ω) - 1|} ⊆
          {ω | ∃ h ∈ H n, ε * MISE n h < |Jhat n ω h + C n ω - ISE n ω h|} ∪
            {ω | ∃ h ∈ H n, ε * MISE n h < |ISE n ω h - MISE n h|} := by
      intro ω hω
      by_contra hnot
      rw [Set.mem_union, not_or] at hnot
      have hJ : ∀ h ∈ H n, |Jhat n ω h + C n ω - ISE n ω h| ≤ ε * MISE n h := by
        intro h hh
        by_contra hgt
        exact hnot.1 ⟨h, hh, lt_of_not_ge hgt⟩
      have hI : ∀ h ∈ H n, |ISE n ω h - MISE n h| ≤ ε * MISE n h := by
        intro h hh
        by_contra hgt
        exact hnot.2 ⟨h, hh, lt_of_not_ge hgt⟩
      have hISE_pos : ∀ h ∈ H n, 0 < ISE n ω h := by
        intro h hh
        have h1 : (1 - ε) * MISE n h ≤ ISE n ω h := by
          have habs := (abs_le.mp (hI h hh)).1
          linarith
        exact lt_of_lt_of_le (mul_pos h1ε_pos (hMISE_n h hh)) h1
      have hratio := stone_oracle_ratio_bound (hH n) hε_pos.le hε_pos.le hsum (hcv_mem n ω)
        (hcv_min n ω) hMISE_n hISE_pos hJ hI
      have hinf_ge : (H n).inf' (hH n) (ISE n ω) ≤ ISE n ω (h_cv n ω) :=
        Finset.inf'_le (ISE n ω) (hcv_mem n ω)
      have hinf_pos : 0 < (H n).inf' (hH n) (ISE n ω) := by
        obtain ⟨h_opt, hh_mem, hh_eq⟩ := (H n).exists_mem_eq_inf' (hH n) (ISE n ω)
        rw [hh_eq]
        exact hISE_pos h_opt hh_mem
      have hge1 : 1 ≤ ISE n ω (h_cv n ω) / (H n).inf' (hH n) (ISE n ω) :=
        (one_le_div hinf_pos).mpr hinf_ge
      rw [Set.mem_ofPred_eq, abs_of_nonneg (sub_nonneg.mpr hge1)] at hω
      linarith
    exact (measureReal_mono h_sub).trans (measureReal_union_le _ _)
  have hlim_sum : Tendsto
      (fun n ↦
        P.real {ω | ∃ h ∈ H n, ε * MISE n h < |Jhat n ω h + C n ω - ISE n ω h|} +
          P.real {ω | ∃ h ∈ H n, ε * MISE n h < |ISE n ω h - MISE n h|})
      Filter.atTop (𝓝 0) := by
    simpa only [add_zero] using (hJ_unif ε hε_pos).add (hI_unif ε hε_pos)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_sum
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) hle_sum

/-- **Lower Bound on KDE MISE by Half the Leading Variance Term** (Wasserman, Theorem 20.16):
For `0 < n` and `0 < h ≤ R(K) / (2 * ((∫ |K|)^2 * ∫ f^2 + 1))`,
`R(K) / (2 n h) ≤ MISE(f̂_{n,h}, f)`. -/
theorem kde_mise_ge_half_var {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ν : Measure ℝ} {f K : ℝ → ℝ} {n : ℕ} (hn : 0 < n) {h : ℝ}
    (hh : 0 < h) (X : Fin n → Ω → ℝ) (hX_meas : ∀ i, Measurable (X i))
    (hX_law : ∀ i, P.map (X i) = ν) (hX_indep : iIndepFun X P)
    (hf : TauCeti.HasDensity ν volume f) (hK_meas : Measurable K)
    (hK_int : Integrable K volume) (hK_L2 : Integrable (fun u ↦ K u ^ 2) volume)
    {B : ℝ} (hf_bdd : ∀ u, |f u| ≤ B)
    (hh_le : h ≤ kernelL2NormSq K / (2 * ((∫ z, |K z|) ^ 2 * (∫ x, f x ^ 2) + 1))) :
    kernelL2NormSq K / (2 * (n : ℝ) * h) ≤
      mise P f (fun ω t ↦ TauCeti.finiteKernelDensityEstimator K h (fun i ↦ X i ω) t) := by
  have hprob_nu : IsProbabilityMeasure ν := by
    have hmap : IsProbabilityMeasure (P.map (X ⟨0, hn⟩)) := inferInstance
    rwa [hX_law ⟨0, hn⟩] at hmap
  have hf_L2 : MemLp f 2 volume := hasDensity_memLp_two_of_bdd hf hf_bdd
  have hdecomp := kde_mise_decomp (P := P) hn hh X hX_meas hf_L2 hK_meas hK_L2
  have hvar := kde_integrated_variance_sub_le hn hh X hX_meas hX_law hX_indep hf hK_meas hK_int
    hK_L2 hf_bdd
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hc_nn : 0 ≤ (∫ z, |K z|) ^ 2 * ∫ x, f x ^ 2 :=
    mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hden_pos : 0 < 2 * ((∫ z, |K z|) ^ 2 * (∫ x, f x ^ 2) + 1) :=
    mul_pos two_pos (by linarith [hc_nn])
  have hmul_le : h * ((∫ z, |K z|) ^ 2 * ∫ x, f x ^ 2) ≤ kernelL2NormSq K / 2 := by
    have h1 : h * ((∫ z, |K z|) ^ 2 * (∫ x, f x ^ 2) + 1) ≤ kernelL2NormSq K / 2 := by
      have h2 := mul_le_mul_of_nonneg_right hh_le hden_pos.le
      rw [div_mul_cancel₀ _ hden_pos.ne'] at h2
      linarith
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hh.le).trans h1
  have hdiv_le :
      (n : ℝ)⁻¹ * (∫ z, |K z|) ^ 2 * ∫ x, f x ^ 2 ≤ kernelL2NormSq K / (2 * (n : ℝ) * h) := by
    calc (n : ℝ)⁻¹ * (∫ z, |K z|) ^ 2 * ∫ x, f x ^ 2
        = (h * ((∫ z, |K z|) ^ 2 * ∫ x, f x ^ 2)) / ((n : ℝ) * h) := by
          field_simp [hn_pos.ne', hh.ne']
      _ ≤ (kernelL2NormSq K / 2) / ((n : ℝ) * h) :=
          div_le_div_of_nonneg_right hmul_le (mul_pos hn_pos hh).le
      _ = kernelL2NormSq K / (2 * (n : ℝ) * h) := by ring
  have hbias_nn :
      0 ≤ ∫ x, (P[fun ω ↦ TauCeti.finiteKernelDensityEstimator K h (fun i ↦ X i ω) x] - f x) ^ 2 :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hvar_ge :
      kernelL2NormSq K / (2 * (n : ℝ) * h) ≤
        ∫ x, Var[fun ω ↦ TauCeti.finiteKernelDensityEstimator K h (fun i ↦ X i ω) x; P] := by
    have hsplit :
        kernelL2NormSq K / ((n : ℝ) * h) - kernelL2NormSq K / (2 * (n : ℝ) * h) =
          kernelL2NormSq K / (2 * (n : ℝ) * h) := by
      field_simp [hn_pos.ne', hh.ne']
      ring
    linarith [hvar.2, hdiv_le, hsplit]
  linarith [hdecomp, hbias_nn, hvar_ge]

private lemma uStat_sq_integral_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ν : Measure ℝ} {n : ℕ} (X : Fin n → Ω → ℝ)
    (hX_meas : ∀ i, Measurable (X i)) (hX_law : ∀ i, P.map (X i) = ν)
    (hX_indep : iIndepFun X P) {g : ℝ → ℝ → ℝ} (hg_meas : Measurable (Function.uncurry g))
    (hg_L2 : Integrable (fun p : ℝ × ℝ ↦ g p.1 p.2 ^ 2) (ν.prod ν))
    (hg_zero_right : ∀ x, ∫ y, g x y ∂ν = 0) (hg_zero_left : ∀ y, ∫ x, g x y ∂ν = 0) :
    Integrable (fun ω ↦ (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, g (X i ω) (X j ω)) ^ 2) P ∧
      ∫ ω, (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, g (X i ω) (X j ω)) ^ 2 ∂P ≤
        2 * (n : ℝ) ^ 2 * ∫ p : ℝ × ℝ, g p.1 p.2 ^ 2 ∂(ν.prod ν) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Fin.sum_univ_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Nat.cast_zero, mul_zero, zero_mul, integral_zero, le_refl, and_true]
    exact integrable_zero _ _ P
  have hprob_nu : IsProbabilityMeasure ν := by
    have hmap : IsProbabilityMeasure (P.map (X ⟨0, hn⟩)) := inferInstance
    rwa [hX_law ⟨0, hn⟩] at hmap
  let Z : Fin n → Fin n → Ω → ℝ := fun i j ω ↦ g (X i ω) (X j ω)
  have hZ_meas (i j : Fin n) : Measurable (Z i j) :=
    hg_meas.comp ((hX_meas i).prodMk (hX_meas j))
  have hZ_mem (i j : Fin n) (hij : i ≠ j) : MemLp (Z i j) 2 P := by
    have hmap : P.map (fun ω ↦ (X i ω, X j ω)) = ν.prod ν := by
      rw [(hX_indep.indepFun hij).map_prod_eq_prod_map_map (hX_meas i).aemeasurable
        (hX_meas j).aemeasurable, hX_law i, hX_law j]
    change MemLp (Function.uncurry g ∘ fun ω ↦ (X i ω, X j ω)) 2 P
    rw [← memLp_map_measure_iff hg_meas.aestronglyMeasurable
      ((hX_meas i).prodMk (hX_meas j)).aemeasurable, hmap,
      memLp_two_iff_integrable_sq hg_meas.aestronglyMeasurable]
    exact hg_L2
  have hZ_sq (i j : Fin n) (hij : i ≠ j) :
      ∫ ω, Z i j ω ^ 2 ∂P = ∫ p : ℝ × ℝ, g p.1 p.2 ^ 2 ∂(ν.prod ν) := by
    have hmap : P.map (fun ω ↦ (X i ω, X j ω)) = ν.prod ν := by
      rw [(hX_indep.indepFun hij).map_prod_eq_prod_map_map (hX_meas i).aemeasurable
        (hX_meas j).aemeasurable, hX_law i, hX_law j]
    have hm2 : Measurable (fun p : ℝ × ℝ ↦ g p.1 p.2 ^ 2) := hg_meas.pow_const 2
    change ∫ ω, (fun p : ℝ × ℝ ↦ g p.1 p.2 ^ 2) (X i ω, X j ω) ∂P = _
    rw [← integral_map ((hX_meas i).prodMk (hX_meas j)).aemeasurable hm2.aestronglyMeasurable,
      hmap]
  have hS_mem : MemLp (fun ω ↦ ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, Z i j ω) 2 P := by
    have heq :
        (fun ω ↦ ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, Z i j ω) =
          ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, Z i j := by
      ext ω; simp
    rw [heq]
    refine memLp_finsetSum' Finset.univ fun i _ ↦ ?_
    exact memLp_finsetSum' (Finset.univ.erase i) fun j hj ↦
      hZ_mem i j (Finset.ne_of_mem_erase hj).symm
  have hS_sq_int :
      Integrable (fun ω ↦ (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, Z i j ω) ^ 2) P := by
    have hsm :
        Measurable (fun ω ↦ ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, Z i j ω) :=
      Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦ hZ_meas i j
    have h := (memLp_two_iff_integrable_sq hsm.aestronglyMeasurable).mp hS_mem
    simpa only [Pi.pow_apply] using h
  refine ⟨hS_sq_int, ?_⟩
  have h_prod_int (i j i' j' : Fin n) (hij : i ≠ j) (hij' : i' ≠ j') :
      Integrable (fun ω ↦ Z i j ω * Z i' j' ω) P :=
    (hZ_mem i j hij).integrable_mul (hZ_mem i' j' hij')
  have h_cross_zero {i j i' j' : Fin n} (hij : i ≠ j) (hij' : i' ≠ j')
      (hneq : ¬ ((i' = i ∧ j' = j) ∨ (i' = j ∧ j' = i))) :
      ∫ ω, Z i j ω * Z i' j' ω ∂P = 0 := by
    by_cases hj' : j' ∈ ({i, j, i'} : Finset (Fin n))
    · have hi' : i' ∉ ({i, j, j'} : Finset (Fin n)) := by
        intro hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj' hmem
        rcases hj' with rfl | rfl | h_eq
        · rcases hmem with h1 | rfl | h1
          · exact absurd h1 hij'
          · exact hneq (Or.inr ⟨rfl, rfl⟩)
          · exact absurd h1 hij'
        · rcases hmem with rfl | h1 | h1
          · exact hneq (Or.inl ⟨rfl, rfl⟩)
          · exact absurd h1 hij'
          · exact absurd h1 hij'
        · exact absurd h_eq hij'.symm
      let A : Finset (Fin n) := {i, j, j'}
      let B : Finset (Fin n) := {i'}
      have hAB : Disjoint A B := Finset.disjoint_singleton_right.mpr hi'
      have hind := hX_indep.indepFun_finset A B hAB hX_meas
      have hiA : i ∈ A := by simp [A]
      have hjA : j ∈ A := by simp [A]
      have hj'A : j' ∈ A := by simp [A]
      have hi'B : i' ∈ B := by simp [B]
      let φ : (A → ℝ) → ℝ × ℝ × ℝ := fun f ↦ (f ⟨i, hiA⟩, f ⟨j, hjA⟩, f ⟨j', hj'A⟩)
      let ψ : (B → ℝ) → ℝ := fun f ↦ f ⟨i', hi'B⟩
      have hφ : Measurable φ :=
        (measurable_pi_apply _).prodMk ((measurable_pi_apply _).prodMk (measurable_pi_apply _))
      have hψ : Measurable ψ := measurable_pi_apply _
      have hind' : IndepFun (fun ω ↦ (X i ω, X j ω, X j' ω)) (X i') P := hind.comp hφ hψ
      let μ₃ : Measure (ℝ × ℝ × ℝ) := P.map (fun ω ↦ (X i ω, X j ω, X j' ω))
      have hmap : P.map (fun ω ↦ ((X i ω, X j ω, X j' ω), X i' ω)) = μ₃.prod ν := by
        rw [hind'.map_prod_eq_prod_map_map
          (((hX_meas i).prodMk ((hX_meas j).prodMk (hX_meas j'))).aemeasurable)
          (hX_meas i').aemeasurable, hX_law i']
      let Hfn : (ℝ × ℝ × ℝ) × ℝ → ℝ := fun q ↦ g q.1.1 q.1.2.1 * g q.2 q.1.2.2
      have hH_meas : Measurable Hfn :=
        (hg_meas.comp ((measurable_fst.comp measurable_fst).prodMk
          (measurable_fst.comp (measurable_snd.comp measurable_fst)))).mul
          (hg_meas.comp (measurable_snd.prodMk
            (measurable_snd.comp (measurable_snd.comp measurable_fst))))
      have h_int_map : Integrable Hfn (μ₃.prod ν) := by
        rw [← hmap]
        exact (integrable_map_measure hH_meas.aestronglyMeasurable
          (((hX_meas i).prodMk ((hX_meas j).prodMk (hX_meas j'))).prodMk
            (hX_meas i')).aemeasurable).mpr (h_prod_int i j i' j' hij hij')
      have h_eq_comp :
          (fun ω ↦ Z i j ω * Z i' j' ω) =
            fun ω ↦ Hfn ((X i ω, X j ω, X j' ω), X i' ω) := rfl
      rw [h_eq_comp, ← integral_map
        (((hX_meas i).prodMk ((hX_meas j).prodMk (hX_meas j'))).prodMk
          (hX_meas i')).aemeasurable hH_meas.aestronglyMeasurable,
        hmap, integral_prod _ h_int_map]
      have hzero : ∀ t : ℝ × ℝ × ℝ, ∫ z, g t.1 t.2.1 * g z t.2.2 ∂ν = 0 := fun t ↦ by
        rw [integral_const_mul, hg_zero_left, mul_zero]
      simp [Hfn, hzero]
    · let A : Finset (Fin n) := {i, j, i'}
      let B : Finset (Fin n) := {j'}
      have hAB : Disjoint A B := Finset.disjoint_singleton_right.mpr hj'
      have hind := hX_indep.indepFun_finset A B hAB hX_meas
      have hiA : i ∈ A := by simp [A]
      have hjA : j ∈ A := by simp [A]
      have hi'A : i' ∈ A := by simp [A]
      have hj'B : j' ∈ B := by simp [B]
      let φ : (A → ℝ) → ℝ × ℝ × ℝ := fun f ↦ (f ⟨i, hiA⟩, f ⟨j, hjA⟩, f ⟨i', hi'A⟩)
      let ψ : (B → ℝ) → ℝ := fun f ↦ f ⟨j', hj'B⟩
      have hφ : Measurable φ :=
        (measurable_pi_apply _).prodMk ((measurable_pi_apply _).prodMk (measurable_pi_apply _))
      have hψ : Measurable ψ := measurable_pi_apply _
      have hind' : IndepFun (fun ω ↦ (X i ω, X j ω, X i' ω)) (X j') P := hind.comp hφ hψ
      let μ₃ : Measure (ℝ × ℝ × ℝ) := P.map (fun ω ↦ (X i ω, X j ω, X i' ω))
      have hmap : P.map (fun ω ↦ ((X i ω, X j ω, X i' ω), X j' ω)) = μ₃.prod ν := by
        rw [hind'.map_prod_eq_prod_map_map
          (((hX_meas i).prodMk ((hX_meas j).prodMk (hX_meas i'))).aemeasurable)
          (hX_meas j').aemeasurable, hX_law j']
      let Hfn : (ℝ × ℝ × ℝ) × ℝ → ℝ := fun q ↦ g q.1.1 q.1.2.1 * g q.1.2.2 q.2
      have hH_meas : Measurable Hfn :=
        (hg_meas.comp ((measurable_fst.comp measurable_fst).prodMk
          (measurable_fst.comp (measurable_snd.comp measurable_fst)))).mul
          (hg_meas.comp ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk
            measurable_snd))
      have h_int_map : Integrable Hfn (μ₃.prod ν) := by
        rw [← hmap]
        exact (integrable_map_measure hH_meas.aestronglyMeasurable
          (((hX_meas i).prodMk ((hX_meas j).prodMk (hX_meas i'))).prodMk
            (hX_meas j')).aemeasurable).mpr (h_prod_int i j i' j' hij hij')
      have h_eq_comp :
          (fun ω ↦ Z i j ω * Z i' j' ω) =
            fun ω ↦ Hfn ((X i ω, X j ω, X i' ω), X j' ω) := rfl
      rw [h_eq_comp, ← integral_map
        (((hX_meas i).prodMk ((hX_meas j).prodMk (hX_meas i'))).prodMk
          (hX_meas j')).aemeasurable hH_meas.aestronglyMeasurable,
        hmap, integral_prod _ h_int_map]
      have hzero : ∀ t : ℝ × ℝ × ℝ, ∫ w, g t.1 t.2.1 * g t.2.2 w ∂ν = 0 := fun t ↦ by
        rw [integral_const_mul, hg_zero_right, mul_zero]
      simp [Hfn, hzero]
  set I2 : ℝ := ∫ p : ℝ × ℝ, g p.1 p.2 ^ 2 ∂(ν.prod ν)
  have hI2_nn : 0 ≤ I2 := integral_nonneg fun _ ↦ sq_nonneg _
  have h_pair_le (i j i' j' : Fin n) (hij : i ≠ j) (hij' : i' ≠ j') :
      ∫ ω, Z i j ω * Z i' j' ω ∂P ≤ I2 := by
    have hpt :
        ∫ ω, Z i j ω * Z i' j' ω ∂P ≤
          ∫ ω, (1 / 2 : ℝ) * (Z i j ω ^ 2 + Z i' j' ω ^ 2) ∂P := by
      refine integral_mono (h_prod_int i j i' j' hij hij')
        ((((hZ_mem i j hij).integrable_sq).add ((hZ_mem i' j' hij').integrable_sq)).const_mul
          (1 / 2) |>.congr (ae_of_all _ fun ω ↦ by simp only [pow_two, Pi.add_apply]))
        fun ω ↦ ?_
      nlinarith [sq_nonneg (Z i j ω - Z i' j' ω)]
    have hi2 : Integrable (fun ω ↦ Z i j ω ^ 2) P := by
      simpa only [pow_two] using (hZ_mem i j hij).integrable_sq
    have hi'2 : Integrable (fun ω ↦ Z i' j' ω ^ 2) P := by
      simpa only [pow_two] using (hZ_mem i' j' hij').integrable_sq
    calc ∫ ω, Z i j ω * Z i' j' ω ∂P
        ≤ ∫ ω, (1 / 2 : ℝ) * (Z i j ω ^ 2 + Z i' j' ω ^ 2) ∂P := hpt
      _ = (1 / 2 : ℝ) * ((∫ ω, Z i j ω ^ 2 ∂P) + ∫ ω, Z i' j' ω ^ 2 ∂P) := by
          rw [integral_const_mul, integral_add hi2 hi'2]
      _ = (1 / 2 : ℝ) * (I2 + I2) := by rw [hZ_sq i j hij, hZ_sq i' j' hij']
      _ = I2 := by ring
  have hexp :
      (fun ω ↦ (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, Z i j ω) ^ 2) =
        fun ω ↦ ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
          ∑ i' : Fin n, ∑ j' ∈ Finset.univ.erase i', Z i j ω * Z i' j' ω := by
    ext ω
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i' _ ↦ ?_
    rw [Finset.mul_sum]
  have hint_3 (i j i' : Fin n) (hij : i ≠ j) :
      Integrable (fun ω ↦ ∑ j' ∈ Finset.univ.erase i', Z i j ω * Z i' j' ω) P :=
    integrable_finsetSum _ fun j' hj' ↦ h_prod_int i j i' j' hij (Finset.ne_of_mem_erase hj').symm
  have hint_2 (i j : Fin n) (hij : i ≠ j) :
      Integrable (fun ω ↦ ∑ i' : Fin n, ∑ j' ∈ Finset.univ.erase i', Z i j ω * Z i' j' ω) P :=
    integrable_finsetSum _ fun i' _ ↦ hint_3 i j i' hij
  have hint_1 (i : Fin n) :
      Integrable (fun ω ↦ ∑ j ∈ Finset.univ.erase i,
        ∑ i' : Fin n, ∑ j' ∈ Finset.univ.erase i', Z i j ω * Z i' j' ω) P :=
    integrable_finsetSum _ fun j hj ↦ hint_2 i j (Finset.ne_of_mem_erase hj).symm
  rw [hexp, integral_finsetSum _ fun i _ ↦ hint_1 i]
  have hsum_eq :
      ∑ i : Fin n, ∫ ω, ∑ j ∈ Finset.univ.erase i,
          ∑ i' : Fin n, ∑ j' ∈ Finset.univ.erase i', Z i j ω * Z i' j' ω ∂P =
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
          ∑ i' : Fin n, ∑ j' ∈ Finset.univ.erase i', ∫ ω, Z i j ω * Z i' j' ω ∂P := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j hj ↦ hint_2 i j (Finset.ne_of_mem_erase hj).symm]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hij := (Finset.ne_of_mem_erase hj).symm
    rw [integral_finsetSum _ fun i' _ ↦ hint_3 i j i' hij]
    refine Finset.sum_congr rfl fun i' _ ↦ ?_
    exact integral_finsetSum _ fun j' hj' ↦
      h_prod_int i j i' j' hij (Finset.ne_of_mem_erase hj').symm
  rw [hsum_eq]
  have hinner_le (i j : Fin n) (hj : j ∈ Finset.univ.erase i) :
      ∑ i' : Fin n, ∑ j' ∈ Finset.univ.erase i', ∫ ω, Z i j ω * Z i' j' ω ∂P ≤ 2 * I2 := by
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    calc ∑ i' : Fin n, ∑ j' ∈ Finset.univ.erase i', ∫ ω, Z i j ω * Z i' j' ω ∂P
        ≤ ∑ i' : Fin n, ∑ j' ∈ Finset.univ.erase i',
            (if (i' = i ∧ j' = j) ∨ (i' = j ∧ j' = i) then I2 else 0) := by
          refine Finset.sum_le_sum fun i' _ ↦ Finset.sum_le_sum fun j' hj' ↦ ?_
          have hij' : i' ≠ j' := (Finset.ne_of_mem_erase hj').symm
          split_ifs with hmatch
          · exact h_pair_le i j i' j' hij hij'
          · exact (h_cross_zero hij hij' hmatch).le
      _ = (∑ j' ∈ Finset.univ.erase i,
              (if (i = i ∧ j' = j) ∨ (i = j ∧ j' = i) then I2 else 0)) +
            (∑ j' ∈ Finset.univ.erase j,
              (if (j = i ∧ j' = j) ∨ (j = j ∧ j' = i) then I2 else 0)) := by
          rw [← Finset.add_sum_erase Finset.univ
            (fun i' ↦ ∑ j' ∈ Finset.univ.erase i',
              if (i' = i ∧ j' = j) ∨ (i' = j ∧ j' = i) then I2 else 0) (Finset.mem_univ i),
            ← Finset.add_sum_erase (Finset.univ.erase i)
            (fun i' ↦ ∑ j' ∈ Finset.univ.erase i',
              if (i' = i ∧ j' = j) ∨ (i' = j ∧ j' = i) then I2 else 0) hj]
          have hrest :
              ∑ i' ∈ (Finset.univ.erase i).erase j, ∑ j' ∈ Finset.univ.erase i',
                  (if (i' = i ∧ j' = j) ∨ (i' = j ∧ j' = i) then I2 else 0) = 0 := by
            refine Finset.sum_eq_zero fun i' hi' ↦ Finset.sum_eq_zero fun j' _ ↦ ?_
            have h1 : i' ≠ j := (Finset.ne_of_mem_erase hi')
            have h2 : i' ≠ i := (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi'))
            simp [h1, h2]
          rw [hrest, add_zero]
      _ = I2 + I2 := by
          congr 1
          · rw [Finset.sum_eq_single j]
            · simp [hij]
            · intro j' _ hj'j
              simp [hij, hj'j]
            · intro hj_not
              exact absurd hj hj_not
          · rw [Finset.sum_eq_single i]
            · simp [hij.symm]
            · intro j' _ hj'i
              simp [hij.symm, hj'i]
            · intro hi_not
              exact absurd (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩) hi_not
      _ = 2 * I2 := by ring
  calc ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
          ∑ i' : Fin n, ∑ j' ∈ Finset.univ.erase i', ∫ ω, Z i j ω * Z i' j' ω ∂P
      ≤ ∑ i : Fin n, ∑ _j ∈ Finset.univ.erase i, (2 * I2) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j hj ↦ hinner_le i j hj
    _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, (2 * I2) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦ by
          positivity
    _ = 2 * (n : ℝ) ^ 2 * I2 := by
        simp_rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        ring

private lemma kernelSelfConv_properties {K : ℝ → ℝ} (hK_meas : Measurable K)
    (hK_int : Integrable K volume) (hK_L2 : Integrable (fun u ↦ K u ^ 2) volume) :
    Measurable (kernelSelfConv K) ∧
      (∀ u, |kernelSelfConv K u| ≤ kernelL2NormSq K) ∧
      Integrable (fun u ↦ kernelSelfConv K u ^ 2) volume ∧
      ∫ u, kernelSelfConv K u ^ 2 ≤ (∫ z, |K z|) ^ 2 * kernelL2NormSq K := by
  have hsm : Measurable (kernelSelfConv K) := by
    have hm : Measurable (fun p : ℝ × ℝ ↦ K p.2 * K (p.2 - p.1)) :=
      (hK_meas.comp measurable_snd).mul (hK_meas.comp (measurable_snd.sub measurable_fst))
    exact hm.stronglyMeasurable.integral_prod_right'.measurable
  have h_pt_int (u : ℝ) : Integrable (fun t ↦ K t * K (t - u)) volume := by
    have hm : Measurable (fun t ↦ K t * K (t - u)) :=
      hK_meas.mul (hK_meas.comp (measurable_id.sub_const u))
    refine ((hK_L2.add (hK_L2.comp_sub_right u)).const_mul (1 / 2)).mono' hm.aestronglyMeasurable
      (ae_of_all _ fun t ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_mul, ← sq_abs (K t), ← sq_abs (K (t - u))]
    nlinarith [sq_nonneg (|K t| - |K (t - u)|)]
  have h_bdd (u : ℝ) : |kernelSelfConv K u| ≤ kernelL2NormSq K := by
    calc |∫ t, K t * K (t - u)|
        ≤ ∫ t, |K t * K (t - u)| := abs_integral_le_integral_abs
      _ ≤ ∫ t, (1 / 2 : ℝ) * (K t ^ 2 + K (t - u) ^ 2) := by
          refine integral_mono (h_pt_int u).abs
            ((hK_L2.add (hK_L2.comp_sub_right u)).const_mul (1 / 2)) fun t ↦ ?_
          dsimp only [Pi.add_apply]
          rw [abs_mul, ← sq_abs (K t), ← sq_abs (K (t - u))]
          nlinarith [sq_nonneg (|K t| - |K (t - u)|)]
      _ = (1 / 2 : ℝ) * ((∫ t, K t ^ 2) + ∫ t, K (t - u) ^ 2) := by
          rw [integral_const_mul, integral_add hK_L2 (hK_L2.comp_sub_right u)]
      _ = kernelL2NormSq K := by
          rw [integral_sub_right_eq_self (fun t ↦ K t ^ 2) u, kernelL2NormSq]
          ring
  have hprod :
      Integrable (fun p : ℝ × ℝ ↦ |K p.2| * K (p.2 - p.1) ^ 2) (volume.prod volume) := by
    have hm : Measurable (fun p : ℝ × ℝ ↦ |K p.2| * K (p.2 - p.1) ^ 2) :=
      (continuous_abs.measurable.comp (hK_meas.comp measurable_snd)).mul
        ((hK_meas.comp (measurable_snd.sub measurable_fst)).pow_const 2)
    refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr ⟨ae_of_all _ fun t ↦ ?_, ?_⟩
    · exact ((hK_L2.comp_sub_left t).congr (ae_of_all _ fun u ↦ by ring_nf)).const_mul |K t|
    · have hnorm :
          (fun t ↦ ∫ u, ‖|K t| * K (t - u) ^ 2‖) = fun t ↦ |K t| * kernelL2NormSq K := by
        ext t
        have h1 : (fun u ↦ ‖|K t| * K (t - u) ^ 2‖) = fun u ↦ |K t| * K (t - u) ^ 2 := by
          ext u; rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _))]
        rw [h1, integral_const_mul, integral_sub_left_eq_self (fun v ↦ K v ^ 2) volume t,
          kernelL2NormSq]
      rw [hnorm]
      exact hK_int.abs.mul_const _
  have hae_slice : ∀ᵐ u ∂volume, Integrable (fun t ↦ |K t| * K (t - u) ^ 2) volume :=
    hprod.prod_right_ae
  have hae_bound :
      ∀ᵐ u ∂volume, kernelSelfConv K u ^ 2 ≤ (∫ z, |K z|) * ∫ t, |K t| * K (t - u) ^ 2 := by
    filter_upwards [hae_slice] with u hu
    let uu : ℝ → ℝ := fun t ↦ √|K t|
    let vv : ℝ → ℝ := fun t ↦ √|K t| * |K (t - u)|
    have huu_meas : Measurable uu :=
      Real.continuous_sqrt.measurable.comp (continuous_abs.measurable.comp hK_meas)
    have hvv_meas : Measurable vv :=
      huu_meas.mul (continuous_abs.measurable.comp (hK_meas.comp (measurable_id.sub_const u)))
    have huu_L2 : MemLp uu 2 volume := by
      rw [memLp_two_iff_integrable_sq huu_meas.aestronglyMeasurable]
      simpa [uu, Real.sq_sqrt (abs_nonneg _)] using hK_int.abs
    have hvv_L2 : MemLp vv 2 volume := by
      rw [memLp_two_iff_integrable_sq hvv_meas.aestronglyMeasurable]
      have heq : (fun t ↦ vv t ^ 2) = fun t ↦ |K t| * K (t - u) ^ 2 := by
        ext t; dsimp only [vv]; rw [mul_pow, Real.sq_sqrt (abs_nonneg _), sq_abs]
      rwa [heq]
    have hcs := Ch04.cauchy_schwarz_rv_sq huu_L2 hvv_L2
    have huv : (fun t ↦ |uu t * vv t|) = fun t ↦ |K t| * |K (t - u)| := by
      ext t; dsimp only [uu, vv]
      rw [← mul_assoc, Real.mul_self_sqrt (abs_nonneg _), abs_mul, abs_abs, abs_abs]
    have huu2 : (fun t ↦ uu t ^ 2) = fun t ↦ |K t| := by
      ext t; dsimp only [uu]; exact Real.sq_sqrt (abs_nonneg _)
    have hvv2 : (fun t ↦ vv t ^ 2) = fun t ↦ |K t| * K (t - u) ^ 2 := by
      ext t; dsimp only [vv]; rw [mul_pow, Real.sq_sqrt (abs_nonneg _), sq_abs]
    rw [huv, huu2, hvv2] at hcs
    calc kernelSelfConv K u ^ 2 = |kernelSelfConv K u| ^ 2 := (sq_abs _).symm
      _ ≤ (∫ t, |K t| * |K (t - u)|) ^ 2 := by
          gcongr
          calc |∫ t, K t * K (t - u)|
              ≤ ∫ t, |K t * K (t - u)| := abs_integral_le_integral_abs
            _ = ∫ t, |K t| * |K (t - u)| := by simp_rw [abs_mul]
      _ ≤ (∫ t, |K t|) * ∫ t, |K t| * K (t - u) ^ 2 := hcs
  have hmaj : Integrable (fun u ↦ (∫ z, |K z|) * ∫ t, |K t| * K (t - u) ^ 2) volume :=
    hprod.integral_prod_left.const_mul _
  have h_L2 : Integrable (fun u ↦ kernelSelfConv K u ^ 2) volume := by
    refine hmaj.mono' (hsm.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hae_bound] with u hu
    rw [Real.norm_eq_abs, abs_sq]
    exact hu
  have h_le : ∫ u, kernelSelfConv K u ^ 2 ≤ (∫ z, |K z|) ^ 2 * kernelL2NormSq K := by
    calc ∫ u, kernelSelfConv K u ^ 2
        ≤ ∫ u, (∫ z, |K z|) * ∫ t, |K t| * K (t - u) ^ 2 :=
          integral_mono_ae h_L2 hmaj hae_bound
      _ = (∫ z, |K z|) * ∫ u, ∫ t, |K t| * K (t - u) ^ 2 := integral_const_mul _ _
      _ = (∫ z, |K z|) * ∫ t, ∫ u, |K t| * K (t - u) ^ 2 := by
          rw [integral_integral_swap hprod]
      _ = (∫ z, |K z|) * ∫ t, |K t| * kernelL2NormSq K := by
          congr 1
          refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
          dsimp only
          rw [integral_const_mul, integral_sub_left_eq_self (fun v ↦ K v ^ 2) volume t,
            kernelL2NormSq]
      _ = (∫ z, |K z|) ^ 2 * kernelL2NormSq K := by
          rw [integral_mul_const]
          ring
  exact ⟨hsm, h_bdd, h_L2, h_le⟩

private lemma kde_ise_U_bound {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {f fh Kh : ℝ → ℝ} {I_K1 B_f : ℝ} (hf : TauCeti.HasDensity ν volume f)
    (hf_bdd : ∀ u, |f u| ≤ B_f) (hf_L2 : MemLp f 2 volume)
    (hfh_meas : Measurable fh) (hfh_bdd : ∀ x, |fh x| ≤ B_f * I_K1)
    (hfh_sq_int : Integrable (fun x ↦ fh x ^ 2) volume) (hfh_L2 : MemLp fh 2 volume)
    (hKh_meas : Measurable Kh) (hKh_int : Integrable Kh volume)
    (hKh_abs : ∫ w, |Kh w| = I_K1)
    (hΦ_mean_zero : ∀ t, ∫ u, (Kh (t - u) - fh t) ∂ν = 0) :
    let Φ : ℝ → ℝ → ℝ := fun u t ↦ Kh (t - u) - fh t
    let U : ℝ → ℝ := fun u ↦ ∫ t, Φ u t * (fh t - f t)
    Measurable U ∧ ∫ u, U u ∂ν = 0 ∧
      (∀ u, |U u| ≤ I_K1 * (B_f * I_K1 + B_f) + (∫ t, fh t ^ 2) + ∫ t, |fh t * f t|) ∧
      ∫ u, U u ^ 2 ∂ν ≤ B_f * I_K1 ^ 2 * ∫ t, (fh t - f t) ^ 2 := by
  intro Φ U
  have hΦ_meas : Measurable (Function.uncurry Φ) :=
    (hKh_meas.comp (measurable_snd.sub measurable_fst)).sub (hfh_meas.comp measurable_snd)
  have hU_meas : Measurable U := by
    have hm : Measurable (fun p : ℝ × ℝ ↦ Φ p.1 p.2 * (fh p.2 - f p.2)) :=
      hΦ_meas.mul ((hfh_meas.sub hf.measurable).comp measurable_snd)
    exact hm.stronglyMeasurable.integral_prod_right'.measurable
  have hi_kf (u : ℝ) : Integrable (fun t ↦ Kh (t - u) * (fh t - f t)) volume := by
    refine ((hKh_int.comp_sub_right u).abs.const_mul (B_f * I_K1 + B_f)).mono'
      ((hKh_meas.comp (measurable_id.sub_const u)).mul
        (hfh_meas.sub hf.measurable)).aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, mul_comm (B_f * I_K1 + B_f)]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    calc |fh t - f t| ≤ |fh t| + |f t| := abs_sub _ _
      _ ≤ B_f * I_K1 + B_f := add_le_add (hfh_bdd t) (hf_bdd t)
  have hi_ff : Integrable (fun t ↦ fh t * (fh t - f t)) volume :=
    hfh_L2.integrable_mul (hfh_L2.sub hf_L2)
  have hU_sub (u : ℝ) : U u = (∫ t, Kh (t - u) * (fh t - f t)) - ∫ t, fh t * (fh t - f t) := by
    dsimp only [U]
    have hexp :
        (fun t ↦ Φ u t * (fh t - f t)) =
          fun t ↦ Kh (t - u) * (fh t - f t) - fh t * (fh t - f t) := by
      ext t; dsimp only [Φ]; ring
    rw [hexp, integral_sub (hi_kf u) hi_ff]
  have h_prod_U :
      Integrable (fun p : ℝ × ℝ ↦ Φ p.1 p.2 * (fh p.2 - f p.2)) (ν.prod volume) := by
    have h_kf : Integrable (fun p : ℝ × ℝ ↦ Kh (p.2 - p.1) * (fh p.2 - f p.2)) (ν.prod volume) := by
      have hm1 : Measurable (fun p : ℝ × ℝ ↦ Kh (p.2 - p.1) * (fh p.2 - f p.2)) :=
        (hKh_meas.comp (measurable_snd.sub measurable_fst)).mul
          ((hfh_meas.sub hf.measurable).comp measurable_snd)
      refine (integrable_prod_iff hm1.aestronglyMeasurable).mpr ⟨ae_of_all _ fun u ↦ ?_, ?_⟩
      · exact (hi_kf u).congr (ae_of_all _ fun _ ↦ rfl)
      · refine (integrable_const (I_K1 * (B_f * I_K1 + B_f))).mono'
          (hm1.norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
          (ae_of_all _ fun u ↦ ?_)
        have hnn : 0 ≤ ∫ t, ‖Kh (t - u) * (fh t - f t)‖ := integral_nonneg fun _ ↦ norm_nonneg _
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        calc ∫ t, ‖Kh (t - u) * (fh t - f t)‖
            ≤ ∫ t, (B_f * I_K1 + B_f) * |Kh (t - u)| := by
              refine integral_mono (hi_kf u).norm ((hKh_int.comp_sub_right u).abs.const_mul _)
                fun t ↦ ?_
              rw [Real.norm_eq_abs, abs_mul, mul_comm (B_f * I_K1 + B_f)]
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              calc |fh t - f t| ≤ |fh t| + |f t| := abs_sub _ _
                _ ≤ B_f * I_K1 + B_f := add_le_add (hfh_bdd t) (hf_bdd t)
          _ = I_K1 * (B_f * I_K1 + B_f) := by
              rw [integral_const_mul, integral_sub_right_eq_self (fun w ↦ |Kh w|) u, hKh_abs]
              ring
    have h_ff : Integrable (fun p : ℝ × ℝ ↦ fh p.2 * (fh p.2 - f p.2)) (ν.prod volume) :=
      hi_ff.comp_snd ν
    have heq :
        (fun p : ℝ × ℝ ↦ Φ p.1 p.2 * (fh p.2 - f p.2)) =
          fun p ↦ Kh (p.2 - p.1) * (fh p.2 - f p.2) - fh p.2 * (fh p.2 - f p.2) := by
      ext p; dsimp only [Φ]; ring
    rw [heq]
    exact h_kf.sub h_ff
  have hU_mean : ∫ u, U u ∂ν = 0 := by
    dsimp only [U]
    rw [integral_integral_swap h_prod_U]
    have hinner : (fun t ↦ ∫ u, Φ u t * (fh t - f t) ∂ν) = fun _ ↦ 0 := by
      ext t
      rw [integral_mul_const, hΦ_mean_zero t, zero_mul]
    rw [hinner, integral_zero]
  have hU_bdd (u : ℝ) :
      |U u| ≤ I_K1 * (B_f * I_K1 + B_f) + (∫ t, fh t ^ 2) + ∫ t, |fh t * f t| := by
    have h1 : |∫ t, Kh (t - u) * (fh t - f t)| ≤ I_K1 * (B_f * I_K1 + B_f) := by
      calc |∫ t, Kh (t - u) * (fh t - f t)|
          ≤ ∫ t, |Kh (t - u) * (fh t - f t)| := abs_integral_le_integral_abs
        _ ≤ ∫ t, (B_f * I_K1 + B_f) * |Kh (t - u)| := by
            refine integral_mono (hi_kf u).abs ((hKh_int.comp_sub_right u).abs.const_mul _)
              fun t ↦ ?_
            rw [abs_mul, mul_comm (B_f * I_K1 + B_f)]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            calc |fh t - f t| ≤ |fh t| + |f t| := abs_sub _ _
              _ ≤ B_f * I_K1 + B_f := add_le_add (hfh_bdd t) (hf_bdd t)
        _ = I_K1 * (B_f * I_K1 + B_f) := by
            rw [integral_const_mul, integral_sub_right_eq_self (fun w ↦ |Kh w|) u, hKh_abs]
            ring
    have h2 : |∫ t, fh t * (fh t - f t)| ≤ (∫ t, fh t ^ 2) + ∫ t, |fh t * f t| := by
      have hexp : (fun t ↦ fh t * (fh t - f t)) = fun t ↦ fh t ^ 2 - fh t * f t := by
        ext t; ring
      have h_fh_f : Integrable (fun t ↦ fh t * f t) volume := hfh_L2.integrable_mul hf_L2
      rw [hexp, integral_sub hfh_sq_int h_fh_f]
      calc |(∫ t, fh t ^ 2) - ∫ t, fh t * f t|
          ≤ |∫ t, fh t ^ 2| + |∫ t, fh t * f t| := abs_sub _ _
        _ ≤ (∫ t, fh t ^ 2) + ∫ t, |fh t * f t| := by
            rw [abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
            exact add_le_add le_rfl abs_integral_le_integral_abs
    rw [hU_sub u]
    calc |(∫ t, Kh (t - u) * (fh t - f t)) - ∫ t, fh t * (fh t - f t)|
        ≤ |∫ t, Kh (t - u) * (fh t - f t)| + |∫ t, fh t * (fh t - f t)| := abs_sub _ _
      _ ≤ I_K1 * (B_f * I_K1 + B_f) + ((∫ t, fh t ^ 2) + ∫ t, |fh t * f t|) := add_le_add h1 h2
      _ = I_K1 * (B_f * I_K1 + B_f) + (∫ t, fh t ^ 2) + ∫ t, |fh t * f t| := by ring
  have hU_sq_int : ∫ u, U u ^ 2 ∂ν ≤ B_f * I_K1 ^ 2 * ∫ t, (fh t - f t) ^ 2 := by
    let B_n := ∫ t, (fh t - f t) ^ 2
    have hB_n_int : Integrable (fun t ↦ (fh t - f t) ^ 2) volume := by
      simpa only [pow_two, Pi.sub_apply] using (hfh_L2.sub hf_L2).integrable_sq
    let U1 : ℝ → ℝ := fun u ↦ ∫ t, Kh (t - u) * (fh t - f t)
    set cU : ℝ := ∫ t, fh t * (fh t - f t)
    have hU1_meas : Measurable U1 := by
      have hm : Measurable (fun p : ℝ × ℝ ↦ Kh (p.2 - p.1) * (fh p.2 - f p.2)) :=
        (hKh_meas.comp (measurable_snd.sub measurable_fst)).mul
          ((hfh_meas.sub hf.measurable).comp measurable_snd)
      exact hm.stronglyMeasurable.integral_prod_right'.measurable
    have hU1_bdd (u : ℝ) : |U1 u| ≤ I_K1 * (B_f * I_K1 + B_f) := by
      calc |U1 u| ≤ ∫ t, |Kh (t - u) * (fh t - f t)| := abs_integral_le_integral_abs
        _ ≤ ∫ t, (B_f * I_K1 + B_f) * |Kh (t - u)| := by
            refine integral_mono (hi_kf u).abs ((hKh_int.comp_sub_right u).abs.const_mul _)
              fun t ↦ ?_
            rw [abs_mul, mul_comm (B_f * I_K1 + B_f)]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            calc |fh t - f t| ≤ |fh t| + |f t| := abs_sub _ _
              _ ≤ B_f * I_K1 + B_f := add_le_add (hfh_bdd t) (hf_bdd t)
        _ = I_K1 * (B_f * I_K1 + B_f) := by
            rw [integral_const_mul, integral_sub_right_eq_self (fun w ↦ |Kh w|) u, hKh_abs]
            ring
    have hU1_mem_nu : MemLp U1 2 ν :=
      (memLp_two_iff_integrable_sq hU1_meas.aestronglyMeasurable).mpr
        ((integrable_const ((I_K1 * (B_f * I_K1 + B_f)) ^ 2)).mono'
          (hU1_meas.pow_const 2).aestronglyMeasurable (ae_of_all _ fun u ↦ by
            rw [Real.norm_eq_abs, abs_sq, ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hU1_bdd u) 2))
    have hU1_mean : ∫ u, U1 u ∂ν = cU := by
      have heq : (fun u ↦ U1 u) = fun u ↦ U u + cU := by
        ext u; rw [hU_sub u]; ring
      rw [heq, integral_add
        ((integrable_const _).mono' hU_meas.aestronglyMeasurable (ae_of_all _ hU_bdd))
        (integrable_const _), hU_mean, integral_const, smul_eq_mul, probReal_univ, one_mul,
        zero_add]
    have hU_var : ∫ u, U u ^ 2 ∂ν ≤ ∫ u, U1 u ^ 2 ∂ν := by
      have hvar_eq : Var[U1; ν] = (∫ u, U1 u ^ 2 ∂ν) - (∫ u, U1 u ∂ν) ^ 2 :=
        variance_eq_sub hU1_mem_nu
      have hvar_int : Var[U1; ν] = ∫ u, (U1 u - ∫ v, U1 v ∂ν) ^ 2 ∂ν :=
        variance_eq_integral hU1_meas.aemeasurable
      have hsub_eq (u : ℝ) : U u = U1 u - ∫ v, U1 v ∂ν := by
        rw [hU_sub u, hU1_mean]
      have hnn : 0 ≤ (∫ u, U1 u ∂ν) ^ 2 := sq_nonneg _
      simp_rw [hsub_eq]
      rw [← hvar_int, hvar_eq]
      linarith
    have hU1_pt_sq (u : ℝ) : U1 u ^ 2 ≤ I_K1 * ∫ t, |Kh (t - u)| * (fh t - f t) ^ 2 := by
      let ut : ℝ → ℝ := fun t ↦ √|Kh (t - u)|
      let vt : ℝ → ℝ := fun t ↦ √|Kh (t - u)| * |fh t - f t|
      have hut_meas : Measurable ut :=
        Real.continuous_sqrt.measurable.comp
          (continuous_abs.measurable.comp (hKh_meas.comp (measurable_id.sub_const u)))
      have hvt_meas : Measurable vt :=
        hut_meas.mul (continuous_abs.measurable.comp (hfh_meas.sub hf.measurable))
      have hut_L2 : MemLp ut 2 volume := by
        rw [memLp_two_iff_integrable_sq hut_meas.aestronglyMeasurable]
        have heq : (fun t ↦ ut t ^ 2) = fun t ↦ |Kh (t - u)| := by
          ext t; dsimp only [ut]; exact Real.sq_sqrt (abs_nonneg _)
        rw [heq]
        exact (hKh_int.comp_sub_right u).abs
      have hvt_L2 : MemLp vt 2 volume := by
        rw [memLp_two_iff_integrable_sq hvt_meas.aestronglyMeasurable]
        have heq : (fun t ↦ vt t ^ 2) = fun t ↦ |Kh (t - u)| * (fh t - f t) ^ 2 := by
          ext t; dsimp only [vt]; rw [mul_pow, Real.sq_sqrt (abs_nonneg _), sq_abs]
        rw [heq]
        refine ((hKh_int.comp_sub_right u).abs.const_mul ((B_f * I_K1 + B_f) ^ 2)).mono'
          (((continuous_abs.measurable.comp (hKh_meas.comp (measurable_id.sub_const u))).mul
            ((hfh_meas.sub hf.measurable).pow_const 2))).aestronglyMeasurable
          (ae_of_all _ fun t ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _)),
          mul_comm ((B_f * I_K1 + B_f) ^ 2)]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [← sq_abs]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
        calc |fh t - f t| ≤ |fh t| + |f t| := abs_sub _ _
          _ ≤ B_f * I_K1 + B_f := add_le_add (hfh_bdd t) (hf_bdd t)
      have hcs := Ch04.cauchy_schwarz_rv_sq hut_L2 hvt_L2
      have huv : (fun t ↦ |ut t * vt t|) = fun t ↦ |Kh (t - u)| * |fh t - f t| := by
        ext t; dsimp only [ut, vt]
        rw [← mul_assoc, Real.mul_self_sqrt (abs_nonneg _), abs_mul, abs_abs, abs_abs]
      have hut2 : (fun t ↦ ut t ^ 2) = fun t ↦ |Kh (t - u)| := by
        ext t; dsimp only [ut]; exact Real.sq_sqrt (abs_nonneg _)
      have hvt2 : (fun t ↦ vt t ^ 2) = fun t ↦ |Kh (t - u)| * (fh t - f t) ^ 2 := by
        ext t; dsimp only [vt]; rw [mul_pow, Real.sq_sqrt (abs_nonneg _), sq_abs]
      rw [huv, hut2, hvt2, integral_sub_right_eq_self (fun w ↦ |Kh w|) u, hKh_abs] at hcs
      calc U1 u ^ 2 = |U1 u| ^ 2 := (sq_abs _).symm
        _ ≤ (∫ t, |Kh (t - u)| * |fh t - f t|) ^ 2 := by
            gcongr
            calc |∫ t, Kh (t - u) * (fh t - f t)|
                ≤ ∫ t, |Kh (t - u) * (fh t - f t)| := abs_integral_le_integral_abs
              _ = ∫ t, |Kh (t - u)| * |fh t - f t| := by simp_rw [abs_mul]
        _ ≤ I_K1 * ∫ t, |Kh (t - u)| * (fh t - f t) ^ 2 := hcs
    have h_prod_absK :
        Integrable (fun p : ℝ × ℝ ↦ |Kh (p.2 - p.1)| * (fh p.2 - f p.2) ^ 2)
          (volume.prod volume) := by
      have hm : Measurable (fun p : ℝ × ℝ ↦ |Kh (p.2 - p.1)| * (fh p.2 - f p.2) ^ 2) :=
        (continuous_abs.measurable.comp (hKh_meas.comp (measurable_snd.sub measurable_fst))).mul
          (((hfh_meas.sub hf.measurable).pow_const 2).comp measurable_snd)
      refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr ⟨ae_of_all _ fun t ↦ ?_, ?_⟩
      · exact ((hKh_int.comp_sub_left t).abs.const_mul ((fh t - f t) ^ 2)).congr
          (ae_of_all _ fun u ↦ by ring)
      · have hnorm :
            (fun t ↦ ∫ u, ‖|Kh (t - u)| * (fh t - f t) ^ 2‖) =
              fun t ↦ I_K1 * (fh t - f t) ^ 2 := by
          ext t
          have h1 :
              (fun u ↦ ‖|Kh (t - u)| * (fh t - f t) ^ 2‖) =
                fun u ↦ (fh t - f t) ^ 2 * |Kh (t - u)| := by
            ext u
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _)),
              mul_comm]
          rw [h1, integral_const_mul, integral_sub_left_eq_self (fun w ↦ |Kh w|) volume t,
            hKh_abs, mul_comm]
        rw [hnorm]
        exact hB_n_int.const_mul I_K1
    have hU1_sq_int : Integrable (fun u ↦ U1 u ^ 2) ν := by
      simpa only [pow_two] using hU1_mem_nu.integrable_sq
    calc ∫ u, U u ^ 2 ∂ν ≤ ∫ u, U1 u ^ 2 ∂ν := hU_var
      _ = ∫ u, U1 u ^ 2 * f u := hf.integral_mul_eq (fun u ↦ U1 u ^ 2)
      _ ≤ ∫ u, (I_K1 * ∫ t, |Kh (t - u)| * (fh t - f t) ^ 2) * B_f := by
          refine integral_mono_ae
            ((hf.integrable_iff.mp hU1_sq_int).congr (ae_of_all _ fun u ↦ by
              simp only [smul_eq_mul, mul_comm]))
            ((h_prod_absK.integral_prod_left.const_mul I_K1).mul_const B_f) ?_
          filter_upwards [hf.ae_nonneg] with u hu_nn
          have hIK1_nn : 0 ≤ I_K1 := hKh_abs ▸ integral_nonneg fun _ ↦ abs_nonneg _
          exact mul_le_mul (hU1_pt_sq u) (le_trans (le_abs_self _) (hf_bdd u)) hu_nn
            (mul_nonneg hIK1_nn
              (integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _)))
      _ = (I_K1 * B_f) * ∫ u, ∫ t, |Kh (t - u)| * (fh t - f t) ^ 2 := by
          have heq :
              (fun u ↦ (I_K1 * ∫ t, |Kh (t - u)| * (fh t - f t) ^ 2) * B_f) =
                fun u ↦ (I_K1 * B_f) * ∫ t, |Kh (t - u)| * (fh t - f t) ^ 2 := by
            ext u; ring
          rw [heq, integral_const_mul]
      _ = (I_K1 * B_f) * ∫ t, ∫ u, |Kh (t - u)| * (fh t - f t) ^ 2 := by
          rw [integral_integral_swap h_prod_absK]
      _ = (I_K1 * B_f) * ∫ t, I_K1 * (fh t - f t) ^ 2 := by
          congr 1
          refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
          dsimp only
          rw [integral_mul_const, integral_sub_left_eq_self (fun w ↦ |Kh w|) volume t, hKh_abs,
            mul_comm]
      _ = B_f * I_K1 ^ 2 * B_n := by
          rw [integral_const_mul]
          ring
  exact ⟨hU_meas, hU_mean, hU_bdd, hU_sq_int⟩

private lemma kde_ise_psi_L2_bound {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {f K fh W : ℝ → ℝ} {ψ : ℝ → ℝ → ℝ} {h I_K1 R_K B_f : ℝ} (hh : 0 < h)
    (hf : TauCeti.HasDensity ν volume f) (hf_bdd : ∀ u, |f u| ≤ B_f)
    (hfh_sq_le_B : ∫ t, fh t ^ 2 ≤ I_K1 ^ 2 * B_f)
    (hksc_meas : Measurable (kernelSelfConv K))
    (hksc_bdd : ∀ u, |kernelSelfConv K u| ≤ R_K)
    (hksc_sq_int : Integrable (fun u ↦ kernelSelfConv K u ^ 2) volume)
    (hksc_sq_le : ∫ u, kernelSelfConv K u ^ 2 ≤ I_K1 ^ 2 * R_K)
    (hW_meas : Measurable W) (hW_bdd : ∀ u, |W u| ≤ I_K1 ^ 2 * B_f)
    (hψ_L2 : Integrable (fun p : ℝ × ℝ ↦ ψ p.1 p.2 ^ 2) (ν.prod ν))
    (hψ_expand : ∀ u v, ψ u v = h⁻¹ * kernelSelfConv K ((v - u) / h) - W u - W v + ∫ t, fh t ^ 2) :
    ∫ p : ℝ × ℝ, ψ p.1 p.2 ^ 2 ∂(ν.prod ν) ≤
      4 * B_f * I_K1 ^ 2 * R_K / h + 12 * I_K1 ^ 4 * B_f ^ 2 := by
  have h1_int :
      Integrable (fun p : ℝ × ℝ ↦ (h⁻¹ * kernelSelfConv K ((p.2 - p.1) / h)) ^ 2)
        (ν.prod ν) := by
    have hm_ksc :
        Measurable (fun p : ℝ × ℝ ↦ (h⁻¹ * kernelSelfConv K ((p.2 - p.1) / h)) ^ 2) :=
      ((hksc_meas.comp ((measurable_snd.sub measurable_fst).div_const h)).const_mul _).pow_const 2
    refine (integrable_const ((h⁻¹ * R_K) ^ 2)).mono' hm_ksc.aestronglyMeasurable
      (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_sq, ← sq_abs, abs_mul, abs_of_pos (inv_pos.mpr hh)]
    exact pow_le_pow_left₀ (mul_nonneg (inv_nonneg.mpr hh.le) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (hksc_bdd _) (inv_nonneg.mpr hh.le)) 2
  have h_ksc_nu :
      ∫ p : ℝ × ℝ, (h⁻¹ * kernelSelfConv K ((p.2 - p.1) / h)) ^ 2 ∂(ν.prod ν) ≤
        B_f * I_K1 ^ 2 * R_K / h := by
    have h_inner_vol (u : ℝ) :
        ∫ v, (h⁻¹ * kernelSelfConv K ((v - u) / h)) ^ 2 * f v ≤
          B_f * I_K1 ^ 2 * R_K / h := by
      have hv_sq :
          Integrable (fun v ↦ (h⁻¹ * kernelSelfConv K ((v - u) / h)) ^ 2) volume := by
        have hm1 : Integrable (fun w ↦ kernelSelfConv K (w / h) ^ 2) volume := by
          have hm0 := (integrable_comp_mul_left_iff (fun z ↦ kernelSelfConv K z ^ 2)
            (inv_ne_zero hh.ne')).mpr hksc_sq_int
          simpa only [div_eq_inv_mul, mul_comm] using hm0
        have heq :
            (fun v ↦ (h⁻¹ * kernelSelfConv K ((v - u) / h)) ^ 2) =
              fun v ↦ h⁻¹ ^ 2 * kernelSelfConv K ((v - u) / h) ^ 2 := by
          ext v; ring
        rw [heq]
        exact (hm1.comp_sub_right u).const_mul _
      have hv_f :
          Integrable (fun v ↦ (h⁻¹ * kernelSelfConv K ((v - u) / h)) ^ 2 * f v) volume := by
        refine (hv_sq.const_mul B_f).mono'
          (((hksc_meas.comp ((measurable_id.sub_const u).div_const h)).const_mul _).pow_const 2
            |>.mul hf.measurable).aestronglyMeasurable (ae_of_all _ fun v ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_sq, mul_comm B_f]
        exact mul_le_mul_of_nonneg_left (hf_bdd v) (sq_nonneg _)
      have h_val :
          ∫ v, (h⁻¹ * kernelSelfConv K ((v - u) / h)) ^ 2 =
            h⁻¹ * ∫ w, kernelSelfConv K w ^ 2 := by
        have heq :
            (fun v ↦ (h⁻¹ * kernelSelfConv K ((v - u) / h)) ^ 2) =
              fun v ↦ h⁻¹ ^ 2 * kernelSelfConv K ((v - u) / h) ^ 2 := by
          ext v; ring
        have hc := Measure.integral_comp_div (fun w ↦ kernelSelfConv K w ^ 2) h
        simp only [smul_eq_mul, abs_of_pos hh] at hc
        rw [heq, integral_const_mul, integral_sub_right_eq_self
          (fun w ↦ kernelSelfConv K (w / h) ^ 2) u, hc]
        field_simp [hh.ne']
      calc ∫ v, (h⁻¹ * kernelSelfConv K ((v - u) / h)) ^ 2 * f v
          ≤ ∫ v, (h⁻¹ * kernelSelfConv K ((v - u) / h)) ^ 2 * B_f :=
            integral_mono hv_f (hv_sq.mul_const B_f) fun v ↦
              mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (hf_bdd v)) (sq_nonneg _)
        _ = B_f * ∫ v, (h⁻¹ * kernelSelfConv K ((v - u) / h)) ^ 2 := by
            rw [integral_mul_const, mul_comm]
        _ = B_f * (h⁻¹ * ∫ w, kernelSelfConv K w ^ 2) := by rw [h_val]
        _ ≤ B_f * (h⁻¹ * (I_K1 ^ 2 * R_K)) := by
            have hB0 : 0 ≤ B_f := le_trans (abs_nonneg _) (hf_bdd 0)
            gcongr
        _ = B_f * I_K1 ^ 2 * R_K / h := by ring
    rw [integral_prod _ h1_int]
    calc ∫ u, ∫ v, (h⁻¹ * kernelSelfConv K ((v - u) / h)) ^ 2 ∂ν ∂ν
        = ∫ u, (∫ v, (h⁻¹ * kernelSelfConv K ((v - u) / h)) ^ 2 * f v) ∂ν := by
          congr 1; ext u; exact hf.integral_mul_eq _
      _ ≤ ∫ _u, (B_f * I_K1 ^ 2 * R_K / h) ∂ν := by
          refine integral_mono
            (h1_int.integral_prod_left.congr (ae_of_all _ fun u ↦ hf.integral_mul_eq _))
            (integrable_const _) h_inner_vol
      _ = B_f * I_K1 ^ 2 * R_K / h := by
          rw [integral_const, smul_eq_mul, probReal_univ, one_mul]
  have h_pt4 (u v : ℝ) :
      ψ u v ^ 2 ≤
        4 * (h⁻¹ * kernelSelfConv K ((v - u) / h)) ^ 2 + 4 * W u ^ 2 + 4 * W v ^ 2 +
          4 * (∫ t, fh t ^ 2) ^ 2 := by
    rw [hψ_expand u v]
    have h_sq4 (a b c d : ℝ) :
        (a - b - c + d) ^ 2 ≤ 4 * a ^ 2 + 4 * b ^ 2 + 4 * c ^ 2 + 4 * d ^ 2 := by
      nlinarith [sq_nonneg (a + b), sq_nonneg (a + c), sq_nonneg (a - d),
        sq_nonneg (b - c), sq_nonneg (b + d), sq_nonneg (c + d)]
    exact h_sq4 _ _ _ _
  have h2_int : Integrable (fun p : ℝ × ℝ ↦ W p.1 ^ 2) (ν.prod ν) := by
    refine (integrable_const ((I_K1 ^ 2 * B_f) ^ 2)).mono'
      ((hW_meas.comp measurable_fst).pow_const 2).aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_sq, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hW_bdd p.1) 2
  have h3_int : Integrable (fun p : ℝ × ℝ ↦ W p.2 ^ 2) (ν.prod ν) := by
    refine (integrable_const ((I_K1 ^ 2 * B_f) ^ 2)).mono'
      ((hW_meas.comp measurable_snd).pow_const 2).aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_sq, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hW_bdd p.2) 2
  have h4_int : Integrable (fun _p : ℝ × ℝ ↦ (∫ t, fh t ^ 2) ^ 2) (ν.prod ν) :=
    integrable_const _
  have h12_int :
      Integrable (fun p : ℝ × ℝ ↦
        4 * (h⁻¹ * kernelSelfConv K ((p.2 - p.1) / h)) ^ 2 + 4 * W p.1 ^ 2) (ν.prod ν) :=
    ((h1_int.const_mul 4).add (h2_int.const_mul 4)).congr
      (ae_of_all _ fun p ↦ Pi.add_apply _ _ p)
  have h123_int :
      Integrable (fun p : ℝ × ℝ ↦
        4 * (h⁻¹ * kernelSelfConv K ((p.2 - p.1) / h)) ^ 2 + 4 * W p.1 ^ 2 + 4 * W p.2 ^ 2)
        (ν.prod ν) :=
    (h12_int.add (h3_int.const_mul 4)).congr (ae_of_all _ fun p ↦ Pi.add_apply _ _ p)
  have hmaj_int :
      Integrable (fun p : ℝ × ℝ ↦
        4 * (h⁻¹ * kernelSelfConv K ((p.2 - p.1) / h)) ^ 2 + 4 * W p.1 ^ 2 + 4 * W p.2 ^ 2 +
          4 * (∫ t, fh t ^ 2) ^ 2) (ν.prod ν) :=
    (h123_int.add (h4_int.const_mul 4)).congr (ae_of_all _ fun p ↦ Pi.add_apply _ _ p)
  have hW1_le : ∫ p : ℝ × ℝ, W p.1 ^ 2 ∂(ν.prod ν) ≤ I_K1 ^ 4 * B_f ^ 2 := by
    calc ∫ p : ℝ × ℝ, W p.1 ^ 2 ∂(ν.prod ν)
        ≤ ∫ _p : ℝ × ℝ, (I_K1 ^ 2 * B_f) ^ 2 ∂(ν.prod ν) :=
          integral_mono h2_int (integrable_const _) fun p ↦ by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hW_bdd p.1) 2
      _ = I_K1 ^ 4 * B_f ^ 2 := by
          rw [integral_const, smul_eq_mul, probReal_univ, one_mul]
          ring
  have hW2_le : ∫ p : ℝ × ℝ, W p.2 ^ 2 ∂(ν.prod ν) ≤ I_K1 ^ 4 * B_f ^ 2 := by
    calc ∫ p : ℝ × ℝ, W p.2 ^ 2 ∂(ν.prod ν)
        ≤ ∫ _p : ℝ × ℝ, (I_K1 ^ 2 * B_f) ^ 2 ∂(ν.prod ν) :=
          integral_mono h3_int (integrable_const _) fun p ↦ by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hW_bdd p.2) 2
      _ = I_K1 ^ 4 * B_f ^ 2 := by
          rw [integral_const, smul_eq_mul, probReal_univ, one_mul]
          ring
  have hF4_le : ∫ _p : ℝ × ℝ, (∫ t, fh t ^ 2) ^ 2 ∂(ν.prod ν) ≤ I_K1 ^ 4 * B_f ^ 2 := by
    rw [integral_const, smul_eq_mul, probReal_univ, one_mul]
    calc (∫ t, fh t ^ 2) ^ 2 ≤ (I_K1 ^ 2 * B_f) ^ 2 :=
          pow_le_pow_left₀ (integral_nonneg fun _ ↦ sq_nonneg _) hfh_sq_le_B 2
      _ = I_K1 ^ 4 * B_f ^ 2 := by ring
  calc ∫ p : ℝ × ℝ, ψ p.1 p.2 ^ 2 ∂(ν.prod ν)
      ≤ ∫ p : ℝ × ℝ,
          4 * (h⁻¹ * kernelSelfConv K ((p.2 - p.1) / h)) ^ 2 + 4 * W p.1 ^ 2 + 4 * W p.2 ^ 2 +
            4 * (∫ t, fh t ^ 2) ^ 2 ∂(ν.prod ν) :=
        integral_mono hψ_L2 hmaj_int fun p ↦ h_pt4 p.1 p.2
    _ = 4 * (∫ p : ℝ × ℝ, (h⁻¹ * kernelSelfConv K ((p.2 - p.1) / h)) ^ 2 ∂(ν.prod ν)) +
          4 * (∫ p : ℝ × ℝ, W p.1 ^ 2 ∂(ν.prod ν)) +
          4 * (∫ p : ℝ × ℝ, W p.2 ^ 2 ∂(ν.prod ν)) +
          4 * ∫ _p : ℝ × ℝ, (∫ t, fh t ^ 2) ^ 2 ∂(ν.prod ν) := by
        rw [integral_add h123_int (h4_int.const_mul 4),
          integral_add h12_int (h3_int.const_mul 4),
          integral_add (h1_int.const_mul 4) (h2_int.const_mul 4),
          integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
    _ ≤ 4 * (B_f * I_K1 ^ 2 * R_K / h) + 4 * (I_K1 ^ 4 * B_f ^ 2) + 4 * (I_K1 ^ 4 * B_f ^ 2) +
          4 * (I_K1 ^ 4 * B_f ^ 2) := by gcongr
    _ = 4 * B_f * I_K1 ^ 2 * R_K / h + 12 * I_K1 ^ 4 * B_f ^ 2 := by ring

/-- **Second-Moment Bound on `ISE - MISE`** (Wasserman, Theorem 20.16):
For `0 < n`, `0 < h ≤ R(K) / (2 * ((∫ |K|)^2 * ∫ f^2 + 1))`, i.i.d. draws from bounded density
`f` (`|f| ≤ B_f`), and measurable `K ∈ L¹ ∩ L²` with `0 < R(K)`,
`𝔼[(ISE(f̂_{n,h}, f) - MISE(f̂_{n,h}, f))^2] ≤ C₁ * (h + n⁻¹) * MISE(f̂_{n,h}, f)^2`
with an explicit nonnegative constant `C₁` independent of `n` and `h`. -/
theorem kde_ise_sub_mise_l2_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ν : Measure ℝ} {f K : ℝ → ℝ} {n : ℕ} (hn : 0 < n) {h : ℝ}
    (hh : 0 < h) (X : Fin n → Ω → ℝ) (hX_meas : ∀ i, Measurable (X i))
    (hX_law : ∀ i, P.map (X i) = ν) (hX_indep : iIndepFun X P)
    (hf : TauCeti.HasDensity ν volume f) (hK_meas : Measurable K)
    (hK_int : Integrable K volume) (hK_L2 : Integrable (fun u ↦ K u ^ 2) volume)
    (hK_L2_pos : 0 < kernelL2NormSq K) {B_f : ℝ} (hf_bdd : ∀ u, |f u| ≤ B_f)
    (hh_le : h ≤ kernelL2NormSq K / (2 * ((∫ z, |K z|) ^ 2 * (∫ x, f x ^ 2) + 1))) :
    let I_K1 : ℝ := ∫ z, |K z|
    let R_K : ℝ := kernelL2NormSq K
    let h₀ : ℝ := R_K / (2 * (I_K1 ^ 2 * (∫ x, f x ^ 2) + 1))
    let C₁ : ℝ := 120 * B_f * I_K1 ^ 2 / R_K + 336 * I_K1 ^ 4 * B_f ^ 2 * h₀ / R_K ^ 2
    Integrable (fun ω ↦
        (ise f (fun t ↦ TauCeti.finiteKernelDensityEstimator K h (fun i ↦ X i ω) t) -
          mise P f (fun ω' t ↦
            TauCeti.finiteKernelDensityEstimator K h (fun i ↦ X i ω') t)) ^ 2) P ∧
      ∫ ω,
          (ise f (fun t ↦ TauCeti.finiteKernelDensityEstimator K h (fun i ↦ X i ω) t) -
            mise P f (fun ω' t ↦
              TauCeti.finiteKernelDensityEstimator K h (fun i ↦ X i ω') t)) ^ 2 ∂P ≤
        C₁ * (h + (n : ℝ)⁻¹) *
          (mise P f (fun ω' t ↦
            TauCeti.finiteKernelDensityEstimator K h (fun i ↦ X i ω') t)) ^ 2 := by
  intro I_K1 R_K h₀ C₁
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hB0 : 0 ≤ B_f := le_trans (abs_nonneg _) (hf_bdd 0)
  have hprob_nu : IsProbabilityMeasure ν := by
    have hmap : IsProbabilityMeasure (P.map (X ⟨0, hn⟩)) := inferInstance
    rwa [hX_law ⟨0, hn⟩] at hmap
  have hf_int : Integrable f volume := hf.integrable
  have hf_L2 : MemLp f 2 volume := hasDensity_memLp_two_of_bdd hf hf_bdd
  have hf2_int : Integrable (fun x ↦ f x ^ 2) volume := by
    simpa [pow_two] using hf_L2.integrable_sq
  have hf_sq_le_Bf : ∫ x, f x ^ 2 ≤ B_f := by
    have h1 : ∫ x, f x ^ 2 ≤ ∫ x, B_f * |f x| := by
      refine integral_mono hf2_int (hf_int.abs.const_mul B_f) fun x ↦ ?_
      rw [← sq_abs, sq, mul_comm B_f]
      exact mul_le_mul_of_nonneg_left (hf_bdd x) (abs_nonneg _)
    have h_abs1 : ∫ x, |f x| = 1 := by
      have hcongr : (fun x ↦ |f x|) =ᵐ[volume] f := by
        filter_upwards [hf.ae_nonneg] with x hx
        exact abs_of_nonneg hx
      rw [integral_congr_ae hcongr, hf.integral_eq_one]
    calc ∫ x, f x ^ 2 ≤ ∫ x, B_f * |f x| := h1
      _ = B_f * ∫ x, |f x| := integral_const_mul _ _
      _ = B_f := by rw [h_abs1, mul_one]
  obtain ⟨hfh_sm, hfh_bdd, hfh_L1, hfh_sq_int, hfh_sq_le⟩ :=
    kdeConv_properties hh hf hK_meas hK_int hf_bdd
  let fh : ℝ → ℝ := fun x ↦ ∫ z, K z * f (x - h * z)
  have hfh_meas : Measurable fh := hfh_sm.measurable
  have hfh_L2 : MemLp fh 2 volume :=
    (memLp_two_iff_integrable_sq hfh_sm.aestronglyMeasurable).mpr hfh_sq_int
  have hfh_sq_le_B : ∫ x, fh x ^ 2 ≤ I_K1 ^ 2 * B_f :=
    hfh_sq_le.trans (mul_le_mul_of_nonneg_left hf_sq_le_Bf (sq_nonneg _))
  have hmean_eq (x : ℝ) :
      P[fun ω ↦ TauCeti.finiteKernelDensityEstimator K h (fun i ↦ X i ω) x] = fh x :=
    (finiteKDE_expectation_eq_conv hn hh X hX_meas hX_law hf hK_meas x
      (finiteKDE_integrable_kernel_nu hh hf hK_meas hK_int hf_bdd)).2
  let Kh : ℝ → ℝ := fun w ↦ h⁻¹ * K (w / h)
  have hKh_meas : Measurable Kh := (hK_meas.comp (measurable_id.div_const h)).const_mul _
  have hKh_int : Integrable Kh volume := by
    have hm : Integrable (fun v ↦ K (v / h)) volume := by
      have hm0 := (integrable_comp_mul_left_iff K (inv_ne_zero hh.ne')).mpr hK_int
      simpa only [div_eq_inv_mul, mul_comm] using hm0
    exact hm.const_mul _
  have hKh_L2 : Integrable (fun w ↦ Kh w ^ 2) volume := by
    have hm : Integrable (fun v ↦ K (v / h) ^ 2) volume := by
      have hm0 := (integrable_comp_mul_left_iff (fun u ↦ K u ^ 2) (inv_ne_zero hh.ne')).mpr hK_L2
      simpa only [div_eq_inv_mul, mul_comm] using hm0
    have heq : (fun w ↦ Kh w ^ 2) = fun w ↦ h⁻¹ ^ 2 * K (w / h) ^ 2 := by
      ext w; dsimp only [Kh]; ring
    rw [heq]
    exact hm.const_mul _
  have hKh_abs : ∫ w, |Kh w| = I_K1 := by
    have heq : (fun w ↦ |Kh w|) = fun w ↦ h⁻¹ * |K (w / h)| := by
      ext w; dsimp only [Kh]; rw [abs_mul, abs_of_pos (inv_pos.mpr hh)]
    have hc := Measure.integral_comp_div (fun z ↦ |K z|) h
    simp only [smul_eq_mul, abs_of_pos hh] at hc
    rw [heq, integral_const_mul, hc]
    field_simp [hh.ne']
    rfl
  have hKh_sq_int : ∫ w, Kh w ^ 2 = h⁻¹ * R_K := by
    have heq : (fun w ↦ Kh w ^ 2) = fun w ↦ h⁻¹ ^ 2 * K (w / h) ^ 2 := by
      ext w; dsimp only [Kh]; ring
    have hc := Measure.integral_comp_div (fun z ↦ K z ^ 2) h
    simp only [smul_eq_mul, abs_of_pos hh] at hc
    rw [heq, integral_const_mul, hc, show R_K = ∫ z, K z ^ 2 from rfl]
    field_simp [hh.ne']
  have hKh_conv_f (t : ℝ) : ∫ u, Kh (t - u) * f u = fh t := by
    have h1 : ∫ u, Kh (t - u) * f u = ∫ v, Kh v * f (t - v) := by
      rw [← integral_sub_left_eq_self (fun u ↦ Kh (t - u) * f u) volume t]
      refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
      dsimp only; rw [sub_sub_cancel]
    have hc := Measure.integral_comp_div (fun z ↦ K z * f (t - h * z)) h
    simp only [smul_eq_mul, abs_of_pos hh] at hc
    have hc' : ∫ v, Kh v * f (t - v) = h⁻¹ * ∫ v, K (v / h) * f (t - v) := by
      rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
      dsimp only [Kh]; ring
    have hmatch :
        ∫ v, K (v / h) * f (t - v) = ∫ v, K (v / h) * f (t - h * (v / h)) := by
      refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
      dsimp only; rw [mul_div_cancel₀ _ hh.ne']
    rw [h1, hc', hmatch, hc]
    field_simp [hh.ne']
    rfl
  let Φ : ℝ → ℝ → ℝ := fun u t ↦ Kh (t - u) - fh t
  have hΦ_meas : Measurable (Function.uncurry Φ) :=
    (hKh_meas.comp (measurable_snd.sub measurable_fst)).sub (hfh_meas.comp measurable_snd)
  have hΦ_L2 (u : ℝ) : MemLp (Φ u) 2 volume := by
    have h1 : MemLp (fun t ↦ Kh (t - u)) 2 volume :=
      (memLp_two_iff_integrable_sq
        (hKh_meas.comp (measurable_id.sub_const u)).aestronglyMeasurable).mpr
        (hKh_L2.comp_sub_right u)
    exact h1.sub hfh_L2
  let ψ : ℝ → ℝ → ℝ := fun u v ↦ ∫ t, Φ u t * Φ v t
  have hψ_meas : Measurable (Function.uncurry ψ) := by
    have hm : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ Φ q.1.1 q.2 * Φ q.1.2 q.2) :=
      (hΦ_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
        (hΦ_meas.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    exact hm.stronglyMeasurable.integral_prod_right'.measurable
  let W : ℝ → ℝ := fun u ↦ ∫ t, Kh (t - u) * fh t
  have hW_meas : Measurable W := by
    have hm : Measurable (fun p : ℝ × ℝ ↦ Kh (p.2 - p.1) * fh p.2) :=
      (hKh_meas.comp (measurable_snd.sub measurable_fst)).mul (hfh_meas.comp measurable_snd)
    exact hm.stronglyMeasurable.integral_prod_right'.measurable
  have hW_bdd (u : ℝ) : |W u| ≤ I_K1 ^ 2 * B_f := by
    have h_int_w : Integrable (fun t ↦ Kh (t - u) * fh t) volume := by
      refine ((hKh_int.comp_sub_right u).abs.const_mul (B_f * I_K1)).mono'
        ((hKh_meas.comp (measurable_id.sub_const u)).mul hfh_meas).aestronglyMeasurable
        (ae_of_all _ fun t ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, mul_comm (B_f * I_K1)]
      exact mul_le_mul_of_nonneg_left (hfh_bdd t) (abs_nonneg _)
    calc |W u| ≤ ∫ t, |Kh (t - u) * fh t| := abs_integral_le_integral_abs
      _ ≤ ∫ t, (B_f * I_K1) * |Kh (t - u)| := by
          refine integral_mono h_int_w.abs ((hKh_int.comp_sub_right u).abs.const_mul _) fun t ↦ ?_
          rw [abs_mul, mul_comm (B_f * I_K1)]
          exact mul_le_mul_of_nonneg_left (hfh_bdd t) (abs_nonneg _)
      _ = (B_f * I_K1) * ∫ t, |Kh (t - u)| := integral_const_mul _ _
      _ = I_K1 ^ 2 * B_f := by
          rw [integral_sub_right_eq_self (fun w ↦ |Kh w|) u, hKh_abs]
          ring
  have hψ_expand (u v : ℝ) :
      ψ u v = h⁻¹ * kernelSelfConv K ((v - u) / h) - W u - W v + ∫ t, fh t ^ 2 := by
    have hi_ku : MemLp (fun t ↦ Kh (t - u)) 2 volume :=
      (memLp_two_iff_integrable_sq
        (hKh_meas.comp (measurable_id.sub_const u)).aestronglyMeasurable).mpr
        (hKh_L2.comp_sub_right u)
    have hi_kv : MemLp (fun t ↦ Kh (t - v)) 2 volume :=
      (memLp_two_iff_integrable_sq
        (hKh_meas.comp (measurable_id.sub_const v)).aestronglyMeasurable).mpr
        (hKh_L2.comp_sub_right v)
    have hi1 : Integrable (fun t ↦ Kh (t - u) * Kh (t - v)) volume := hi_ku.integrable_mul hi_kv
    have hi2 : Integrable (fun t ↦ Kh (t - u) * fh t) volume := hi_ku.integrable_mul hfh_L2
    have hi3 : Integrable (fun t ↦ fh t * Kh (t - v)) volume := hfh_L2.integrable_mul hi_kv
    have h1 : ∫ t, Kh (t - u) * Kh (t - v) = h⁻¹ * kernelSelfConv K ((v - u) / h) := by
      have heq1 :
          ∫ t, Kh (t - u) * Kh (t - v) =
            h⁻¹ ^ 2 * ∫ t, K ((t - u) / h) * K ((t - v) / h) := by
        have hfn :
            (fun t ↦ Kh (t - u) * Kh (t - v)) =
              fun t ↦ h⁻¹ ^ 2 * (K ((t - u) / h) * K ((t - v) / h)) := by
          ext t; dsimp only [Kh]; ring
        rw [hfn, integral_const_mul]
      have h_sub :
          ∫ t, K ((t - u) / h) * K ((t - v) / h) = h * kernelSelfConv K ((v - u) / h) := by
        have h_tr :
            ∫ t, K ((t - u) / h) * K ((t - v) / h) =
              ∫ w, K (w / h) * K (w / h - (v - u) / h) := by
          rw [← integral_sub_right_eq_self (fun t ↦ K ((t - u) / h) * K ((t - v) / h)) (-u)]
          refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
          dsimp only
          rw [sub_neg_eq_add, add_sub_cancel_right,
            show (w + u - v) / h = w / h - (v - u) / h by ring]
        have hc := Measure.integral_comp_div (fun s ↦ K s * K (s - (v - u) / h)) h
        simp only [smul_eq_mul, abs_of_pos hh] at hc
        rw [h_tr, hc, kernelSelfConv]
      rw [heq1, h_sub]
      field_simp [hh.ne']
    have h3 : ∫ t, fh t * Kh (t - v) = W v := by
      dsimp only [W]
      refine integral_congr_ae (ae_of_all _ fun t ↦ mul_comm _ _)
    have hexp_pt :
        (fun t ↦ Φ u t * Φ v t) =
          fun t ↦ ((Kh (t - u) * Kh (t - v) - Kh (t - u) * fh t) - fh t * Kh (t - v)) +
            fh t ^ 2 := by
      ext t; dsimp only [Φ]; ring
    have hi12 : Integrable (fun t ↦ Kh (t - u) * Kh (t - v) - Kh (t - u) * fh t) volume :=
      hi1.sub hi2
    have hi123 :
        Integrable (fun t ↦ (Kh (t - u) * Kh (t - v) - Kh (t - u) * fh t) - fh t * Kh (t - v))
          volume :=
      hi12.sub hi3
    rw [show ψ u v = ∫ t, Φ u t * Φ v t from rfl, hexp_pt,
      integral_add hi123 hfh_sq_int, integral_sub hi12 hi3, integral_sub hi1 hi2, h1, h3]
  obtain ⟨hksc_meas, hksc_bdd, hksc_sq_int, hksc_sq_le⟩ :=
    kernelSelfConv_properties hK_meas hK_int hK_L2
  have hψ_bdd (u v : ℝ) : |ψ u v| ≤ h⁻¹ * R_K + 3 * I_K1 ^ 2 * B_f := by
    rw [hψ_expand u v]
    have h1 := hksc_bdd ((v - u) / h)
    have h2 := hW_bdd u
    have h3 := hW_bdd v
    have h4 : 0 ≤ ∫ t, fh t ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
    have h5 : ∫ t, fh t ^ 2 ≤ I_K1 ^ 2 * B_f := hfh_sq_le_B
    have hab1 : |h⁻¹ * kernelSelfConv K ((v - u) / h)| ≤ h⁻¹ * R_K := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hh)]
      exact mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hh.le)
    calc |h⁻¹ * kernelSelfConv K ((v - u) / h) - W u - W v + ∫ t, fh t ^ 2|
        ≤ |h⁻¹ * kernelSelfConv K ((v - u) / h) - W u - W v| + |∫ t, fh t ^ 2| :=
          abs_add_le _ _
      _ ≤ (|h⁻¹ * kernelSelfConv K ((v - u) / h) - W u| + |W v|) + ∫ t, fh t ^ 2 := by
          rw [abs_of_nonneg h4]
          gcongr
          exact abs_sub _ _
      _ ≤ (|h⁻¹ * kernelSelfConv K ((v - u) / h)| + |W u| + |W v|) + ∫ t, fh t ^ 2 := by
          gcongr
          exact abs_sub _ _
      _ ≤ (h⁻¹ * R_K + I_K1 ^ 2 * B_f + I_K1 ^ 2 * B_f) + I_K1 ^ 2 * B_f := by gcongr
      _ = h⁻¹ * R_K + 3 * I_K1 ^ 2 * B_f := by ring
  have hψ_L2 : Integrable (fun p : ℝ × ℝ ↦ ψ p.1 p.2 ^ 2) (ν.prod ν) := by
    refine (integrable_const ((h⁻¹ * R_K + 3 * I_K1 ^ 2 * B_f) ^ 2)).mono'
      (hψ_meas.pow_const 2).aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_sq, ← sq_abs (ψ p.1 p.2)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hψ_bdd p.1 p.2) 2
  have h_prod_Φ2 :
      Integrable (fun p : ℝ × ℝ ↦ Φ p.1 p.2 ^ 2) (ν.prod volume) := by
    have hm : Measurable (fun p : ℝ × ℝ ↦ Φ p.1 p.2 ^ 2) := hΦ_meas.pow_const 2
    have h_inner_int (u : ℝ) : Integrable (fun t ↦ Φ u t ^ 2) volume := by
      simpa only [pow_two] using (hΦ_L2 u).integrable_sq
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨ae_of_all _ h_inner_int, ?_⟩
    have hmaj : Integrable (fun _ : ℝ ↦ 2 * (h⁻¹ * R_K) + 2 * ∫ t, fh t ^ 2) ν :=
      integrable_const _
    refine hmaj.mono'
      (hm.norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
      (ae_of_all _ fun u ↦ ?_)
    have hnn : 0 ≤ ∫ t, ‖Φ u t ^ 2‖ := integral_nonneg fun _ ↦ norm_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have hnorm_eq : (fun t ↦ ‖Φ u t ^ 2‖) = fun t ↦ Φ u t ^ 2 := by
      ext t; rw [Real.norm_eq_abs, abs_sq]
    rw [hnorm_eq]
    have hle : ∫ t, Φ u t ^ 2 ≤ 2 * (h⁻¹ * R_K) + 2 * ∫ t, fh t ^ 2 := by
      calc ∫ t, Φ u t ^ 2
          ≤ ∫ t, 2 * Kh (t - u) ^ 2 + 2 * fh t ^ 2 := by
            refine integral_mono (h_inner_int u)
              (((hKh_L2.comp_sub_right u).const_mul 2).add (hfh_sq_int.const_mul 2)) fun t ↦ ?_
            dsimp only [Pi.add_apply, Φ]
            nlinarith [sq_nonneg (Kh (t - u) + fh t)]
        _ = 2 * (∫ t, Kh (t - u) ^ 2) + 2 * ∫ t, fh t ^ 2 := by
            rw [integral_add ((hKh_L2.comp_sub_right u).const_mul 2) (hfh_sq_int.const_mul 2),
              integral_const_mul, integral_const_mul]
        _ = 2 * (h⁻¹ * R_K) + 2 * ∫ t, fh t ^ 2 := by
            rw [integral_sub_right_eq_self (fun w ↦ Kh w ^ 2) u, hKh_sq_int]
    exact hle
  have hΦ_mean_zero (t : ℝ) : ∫ u, Φ u t ∂ν = 0 := by
    have hi1 : Integrable (fun u ↦ Kh (t - u)) ν := by
      rw [hf.integrable_iff]
      refine ((hKh_int.comp_sub_left t).abs.const_mul B_f).mono'
        (hf.measurable.smul (hKh_meas.comp (measurable_const.sub measurable_id))
          ).aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
      rw [Real.norm_eq_abs, smul_eq_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right (hf_bdd u) (abs_nonneg _)
    have heq : ∫ u, Kh (t - u) ∂ν = fh t := by
      rw [hf.integral_mul_eq (fun u ↦ Kh (t - u)), hKh_conv_f t]
    calc ∫ u, Φ u t ∂ν = (∫ u, Kh (t - u) ∂ν) - ∫ _u, fh t ∂ν :=
          integral_sub hi1 (integrable_const _)
      _ = fh t - fh t := by rw [heq, integral_const, smul_eq_mul, probReal_univ, one_mul]
      _ = 0 := sub_self _
  have hψ_zero_right (u : ℝ) : ∫ v, ψ u v ∂ν = 0 := by
    have h_uv_prod :
        Integrable (fun p : ℝ × ℝ ↦ Φ u p.2 * Φ p.1 p.2) (ν.prod volume) := by
      have hm : Measurable (fun p : ℝ × ℝ ↦ Φ u p.2 * Φ p.1 p.2) :=
        (hΦ_meas.comp (measurable_const.prodMk measurable_snd)).mul
          (hΦ_meas.comp (measurable_fst.prodMk measurable_snd))
      have hdom :
          Integrable (fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) * (Φ u p.2 ^ 2 + Φ p.1 p.2 ^ 2))
            (ν.prod volume) := by
        have h1 : Integrable (fun p : ℝ × ℝ ↦ Φ u p.2 ^ 2) (ν.prod volume) := by
          simpa only [pow_two] using (hΦ_L2 u).integrable_sq.comp_snd ν
        exact (h1.add h_prod_Φ2).const_mul (1 / 2)
      refine hdom.mono' hm.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, ← sq_abs (Φ u p.2), ← sq_abs (Φ p.1 p.2)]
      nlinarith [sq_nonneg (|Φ u p.2| - |Φ p.1 p.2|)]
    dsimp only [ψ]
    rw [integral_integral_swap h_uv_prod]
    have hinner : (fun t ↦ ∫ v, Φ u t * Φ v t ∂ν) = fun _ ↦ 0 := by
      ext t
      rw [integral_const_mul, hΦ_mean_zero t, mul_zero]
    rw [hinner, integral_zero]
  have hψ_zero_left (v : ℝ) : ∫ u, ψ u v ∂ν = 0 := by
    have hsym : (fun u ↦ ψ u v) = fun u ↦ ψ v u := by
      ext u; dsimp only [ψ]; refine integral_congr_ae (ae_of_all _ fun t ↦ mul_comm _ _)
    rw [hsym, hψ_zero_right v]
  let U : ℝ → ℝ := fun u ↦ ∫ t, Φ u t * (fh t - f t)
  obtain ⟨hU_meas, hU_mean, hU_bdd, hU_sq_int⟩ :=
    kde_ise_U_bound hf hf_bdd hf_L2 hfh_meas hfh_bdd hfh_sq_int hfh_L2 hKh_meas hKh_int
      hKh_abs hΦ_mean_zero
  let f_hat : Ω → ℝ → ℝ := fun ω t ↦ TauCeti.finiteKernelDensityEstimator K h (fun i ↦ X i ω) t
  have hW_mean : ∫ u, W u ∂ν = ∫ t, fh t ^ 2 := by
    have hprod_W :
        Integrable (fun p : ℝ × ℝ ↦ Kh (p.2 - p.1) * fh p.2) (ν.prod volume) := by
      have hm : Measurable (fun p : ℝ × ℝ ↦ Kh (p.2 - p.1) * fh p.2) :=
        (hKh_meas.comp (measurable_snd.sub measurable_fst)).mul (hfh_meas.comp measurable_snd)
      refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨ae_of_all _ fun u ↦ ?_, ?_⟩
      · exact ((hKh_int.comp_sub_right u).abs.const_mul (B_f * I_K1)).mono'
          ((hKh_meas.comp (measurable_id.sub_const u)).mul hfh_meas).aestronglyMeasurable
          (ae_of_all _ fun t ↦ by
            dsimp only
            rw [Real.norm_eq_abs, abs_mul, mul_comm (B_f * I_K1)]
            exact mul_le_mul_of_nonneg_left (hfh_bdd t) (abs_nonneg _))
      · refine (integrable_const (I_K1 * (B_f * I_K1))).mono'
          (hm.norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
          (ae_of_all _ fun u ↦ ?_)
        have hnn : 0 ≤ ∫ t, ‖Kh (t - u) * fh t‖ := integral_nonneg fun _ ↦ norm_nonneg _
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        have hi_abs : Integrable (fun t ↦ ‖Kh (t - u) * fh t‖) volume := by
          refine ((hKh_int.comp_sub_right u).abs.const_mul (B_f * I_K1)).mono'
            ((hKh_meas.comp (measurable_id.sub_const u)).mul hfh_meas).norm.aestronglyMeasurable
            (ae_of_all _ fun t ↦ ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), Real.norm_eq_abs, abs_mul,
            mul_comm (B_f * I_K1)]
          exact mul_le_mul_of_nonneg_left (hfh_bdd t) (abs_nonneg _)
        calc ∫ t, ‖Kh (t - u) * fh t‖
            ≤ ∫ t, (B_f * I_K1) * |Kh (t - u)| := by
              refine integral_mono hi_abs ((hKh_int.comp_sub_right u).abs.const_mul _) fun t ↦ ?_
              rw [Real.norm_eq_abs, abs_mul, mul_comm (B_f * I_K1)]
              exact mul_le_mul_of_nonneg_left (hfh_bdd t) (abs_nonneg _)
          _ = I_K1 * (B_f * I_K1) := by
              rw [integral_const_mul, integral_sub_right_eq_self (fun w ↦ |Kh w|) u, hKh_abs]
              ring
    dsimp only [W]
    rw [integral_integral_swap hprod_W]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    dsimp only
    rw [integral_mul_const, hf.integral_mul_eq (fun u ↦ Kh (t - u)), hKh_conv_f t, sq]
  have hψ_diag_mean : ∫ u, ψ u u ∂ν = h⁻¹ * R_K - ∫ t, fh t ^ 2 := by
    have heq : (fun u ↦ ψ u u) = fun u ↦ h⁻¹ * R_K - 2 * W u + ∫ t, fh t ^ 2 := by
      ext u
      rw [hψ_expand u u, sub_self, zero_div]
      have hk0 : kernelSelfConv K 0 = R_K := by
        simp [kernelSelfConv, R_K, kernelL2NormSq, sq]
      rw [hk0]
      ring
    have hW_int_nu : Integrable W ν :=
      (integrable_const _).mono' hW_meas.aestronglyMeasurable (ae_of_all _ hW_bdd)
    have h_line1 : Integrable (fun u : ℝ ↦ h⁻¹ * R_K - 2 * W u) ν :=
      (integrable_const _).sub (hW_int_nu.const_mul 2)
    rw [heq, integral_add h_line1 (integrable_const _),
      integral_sub (integrable_const _) (hW_int_nu.const_mul 2), integral_const_mul 2 W,
      integral_const, integral_const, smul_eq_mul, smul_eq_mul, probReal_univ, one_mul, one_mul,
      hW_mean]
    ring
  let A : Ω → ℝ := fun ω ↦ 2 * (n : ℝ)⁻¹ * ∑ i : Fin n, U (X i ω)
  let B : Ω → ℝ := fun ω ↦ (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, (ψ (X i ω) (X i ω) - ∫ u, ψ u u ∂ν)
  let C : Ω → ℝ :=
    fun ω ↦ (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ψ (X i ω) (X j ω)
  have h_ise_sub_mise (ω : Ω) :
      ise f (f_hat ω) - mise P f f_hat = A ω + B ω + C ω := by
    have hhat_sq_int : Integrable (fun t ↦ f_hat ω t ^ 2) volume :=
      (finiteKDE_sq_integrable_vol hn hh hK_meas hK_L2 (fun i ↦ X i ω)).1
    have hhat_L2 : MemLp (f_hat ω) 2 volume := by
      have hm : Measurable (f_hat ω) := by
        have heq :
            f_hat ω = fun t ↦ ((n : ℝ) * h)⁻¹ * ∑ i : Fin n, K ((t - X i ω) / h) := by
          ext t
          simp only [f_hat, TauCeti.finiteKernelDensityEstimator_eq_mul_sum, Fintype.card_fin]
        rw [heq]
        exact (Finset.measurable_sum _ fun i _ ↦
          hK_meas.comp ((measurable_id.sub_const _).div_const h)).const_mul _
      exact (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hhat_sq_int
    have h1_mem : MemLp (fun t ↦ f_hat ω t - fh t) 2 volume := hhat_L2.sub hfh_L2
    have h2_mem : MemLp (fun t ↦ fh t - f t) 2 volume := hfh_L2.sub hf_L2
    have h1_sq_int : Integrable (fun t ↦ (f_hat ω t - fh t) ^ 2) volume := by
      simpa only [pow_two] using h1_mem.integrable_sq
    have h2_sq_int : Integrable (fun t ↦ (fh t - f t) ^ 2) volume := by
      simpa only [pow_two] using h2_mem.integrable_sq
    have h12_int : Integrable (fun t ↦ (f_hat ω t - fh t) * (fh t - f t)) volume :=
      h1_mem.integrable_mul h2_mem
    have hdiff_pt :
        (fun t ↦ (f_hat ω t - f t) ^ 2) =
          fun t ↦ ((f_hat ω t - fh t) ^ 2 + 2 * ((f_hat ω t - fh t) * (fh t - f t))) +
            (fh t - f t) ^ 2 := by
      ext t; ring
    have hise_split :
        ise f (f_hat ω) =
          (∫ t, (f_hat ω t - fh t) ^ 2) + 2 * (∫ t, (f_hat ω t - fh t) * (fh t - f t)) +
            ∫ t, (fh t - f t) ^ 2 := by
      have h112 :
          Integrable (fun t ↦ (f_hat ω t - fh t) ^ 2 + 2 * ((f_hat ω t - fh t) * (fh t - f t)))
            volume :=
        h1_sq_int.add (h12_int.const_mul 2)
      unfold ise
      rw [hdiff_pt, integral_add h112 h2_sq_int,
        integral_add h1_sq_int (h12_int.const_mul 2), integral_const_mul]
    have hhat_sub_fh (t : ℝ) : f_hat ω t - fh t = (n : ℝ)⁻¹ * ∑ i : Fin n, Φ (X i ω) t := by
      dsimp only [f_hat, Φ, Kh]
      rw [TauCeti.finiteKernelDensityEstimator_eq_mul_sum, Fintype.card_fin, mul_inv, mul_assoc,
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      field_simp [hn_ne]
    have h_term1 :
        ∫ t, (f_hat ω t - fh t) ^ 2 =
          (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n, ψ (X i ω) (X j ω) := by
      have hexp :
          (fun t ↦ (f_hat ω t - fh t) ^ 2) =
            fun t ↦ (n : ℝ)⁻¹ ^ 2 *
              ∑ i : Fin n, ∑ j : Fin n, Φ (X i ω) t * Φ (X j ω) t := by
        ext t
        rw [hhat_sub_fh t, mul_pow]
        congr 1
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
      have hint_ij (i j : Fin n) : Integrable (fun t ↦ Φ (X i ω) t * Φ (X j ω) t) volume :=
        (hΦ_L2 (X i ω)).integrable_mul (hΦ_L2 (X j ω))
      rw [hexp, integral_const_mul, integral_finsetSum _ fun i _ ↦
        integrable_finsetSum _ fun j _ ↦ hint_ij i j]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact integral_finsetSum _ fun j _ ↦ hint_ij i j
    have h_term1_split :
        (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n, ψ (X i ω) (X j ω) =
          ((n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ψ (X i ω) (X i ω)) + C ω := by
      have hsplit :
          ∑ i : Fin n, ∑ j : Fin n, ψ (X i ω) (X j ω) =
            (∑ i : Fin n, ψ (X i ω) (X i ω)) +
              ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ψ (X i ω) (X j ω) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact (Finset.add_sum_erase Finset.univ (fun j ↦ ψ (X i ω) (X j ω))
          (Finset.mem_univ i)).symm
      rw [hsplit, mul_add]
    have h_term2 : 2 * ∫ t, (f_hat ω t - fh t) * (fh t - f t) = A ω := by
      have hexp :
          (fun t ↦ (f_hat ω t - fh t) * (fh t - f t)) =
            fun t ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, Φ (X i ω) t * (fh t - f t) := by
        ext t; rw [hhat_sub_fh t, mul_assoc, Finset.sum_mul]
      have hint_i (i : Fin n) : Integrable (fun t ↦ Φ (X i ω) t * (fh t - f t)) volume :=
        (hΦ_L2 (X i ω)).integrable_mul h2_mem
      rw [hexp, integral_const_mul, integral_finsetSum _ fun i _ ↦ hint_i i]
      dsimp only [A, U]
      ring
    have hmise_val :
        mise P f f_hat = (∫ t, (fh t - f t) ^ 2) + (n : ℝ)⁻¹ * ∫ u, ψ u u ∂ν := by
      have hdec := kde_mise_decomp (P := P) hn hh X hX_meas hf_L2 hK_meas hK_L2
      have hveq := kde_integrated_variance_eq hn hh X hX_meas hX_law hX_indep hf hK_meas hK_int
        hK_L2 hf_bdd
      have h1 :
          (∫ x, (P[fun ω' ↦ f_hat ω' x] - f x) ^ 2) = ∫ t, (fh t - f t) ^ 2 := by
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only [f_hat]; rw [hmean_eq x]
      have h2 :
          (∫ x, Var[fun ω' ↦ f_hat ω' x; P]) = (n : ℝ)⁻¹ * ∫ u, ψ u u ∂ν := by
        rw [hveq, hψ_diag_mean]
        have heq_f :
            (∫ x, (P[fun ω' ↦ f_hat ω' x]) ^ 2) = ∫ t, fh t ^ 2 := by
          refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
          dsimp only [f_hat]; rw [hmean_eq x]
        rw [heq_f]
        ring
      rw [hdec, h1, h2]
    have hB_rw :
        B ω = (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ψ (X i ω) (X i ω) - (n : ℝ)⁻¹ * ∫ u, ψ u u ∂ν := by
      dsimp only [B]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_sub]
      congr 1
      field_simp [hn_ne]
    rw [hise_split, h_term1, h_term1_split, h_term2, hmise_val, hB_rw]
    ring
  have hA_mem : MemLp A 2 P := by
    have hsm : Measurable A :=
      (Finset.measurable_sum _ fun i _ ↦ hU_meas.comp (hX_meas i)).const_mul _
    refine (memLp_two_iff_integrable_sq hsm.aestronglyMeasurable).mpr ?_
    let M_U := I_K1 * (B_f * I_K1 + B_f) + (∫ t, fh t ^ 2) + ∫ t, |fh t * f t|
    refine (integrable_const ((2 * M_U) ^ 2)).mono'
      (hsm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_sq, ← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    have hle : |∑ i : Fin n, U (X i ω)| ≤ (n : ℝ) * M_U := by
      calc |∑ i : Fin n, U (X i ω)|
          ≤ ∑ i : Fin n, |U (X i ω)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin n, M_U := Finset.sum_le_sum fun i _ ↦ hU_bdd (X i ω)
        _ = (n : ℝ) * M_U := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    dsimp only [A]
    rw [abs_mul, abs_of_pos (mul_pos two_pos (inv_pos.mpr hn_pos))]
    calc 2 * (n : ℝ)⁻¹ * |∑ i : Fin n, U (X i ω)|
        ≤ 2 * (n : ℝ)⁻¹ * ((n : ℝ) * M_U) := by gcongr
      _ = 2 * M_U := by field_simp [hn_ne]
  have hA_sq_le : ∫ ω, A ω ^ 2 ∂P ≤ 4 * B_f * I_K1 ^ 2 * (∫ t, (fh t - f t) ^ 2) / (n : ℝ) := by
    let Y : Fin n → Ω → ℝ := fun i ω ↦ U (X i ω)
    have hY_meas (i : Fin n) : Measurable (Y i) := hU_meas.comp (hX_meas i)
    have hY_indep : iIndepFun Y P := hX_indep.comp (fun _ ↦ U) (fun _ ↦ hU_meas)
    have hY_mem (i : Fin n) : MemLp (Y i) 2 P := by
      change MemLp (U ∘ X i) 2 P
      rw [← memLp_map_measure_iff hU_meas.aestronglyMeasurable (hX_meas i).aemeasurable, hX_law i,
        memLp_two_iff_integrable_sq hU_meas.aestronglyMeasurable]
      exact (integrable_const _).mono' (hU_meas.pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun u ↦ by
          rw [Real.norm_eq_abs, abs_sq, ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hU_bdd u) 2)
    have hY_mean (i : Fin n) : P[Y i] = 0 := by
      change ∫ ω, U (X i ω) ∂P = 0
      rw [← integral_map (hX_meas i).aemeasurable hU_meas.aestronglyMeasurable, hX_law i, hU_mean]
    have hY_sq (i : Fin n) : ∫ ω, Y i ω ^ 2 ∂P = ∫ u, U u ^ 2 ∂ν := by
      rw [← integral_map (hX_meas i).aemeasurable (hU_meas.pow_const 2).aestronglyMeasurable,
        hX_law i]
    have hA_eq : A = fun ω ↦ (2 * (n : ℝ)⁻¹) * (∑ i : Fin n, Y i) ω := by
      ext ω; simp [A, Y]
    have hS_mem : MemLp (∑ i : Fin n, Y i) 2 P := memLp_finsetSum' _ fun i _ ↦ hY_mem i
    have hvar_sum : Var[∑ i : Fin n, Y i; P] = ∑ i : Fin n, Var[Y i; P] :=
      Ch03.variance_finset_sum_of_indep (fun _ _ _ _ hij ↦ hY_indep.indepFun hij)
        fun i _ ↦ hY_mem i
    have hvar_eq : Var[∑ i : Fin n, Y i; P] = ∫ ω, (∑ i : Fin n, Y i ω) ^ 2 ∂P := by
      rw [variance_eq_sub hS_mem]
      have hmean_sum : P[∑ i : Fin n, Y i] = 0 := by
        simp only [Finset.sum_apply]
        rw [integral_finsetSum _ fun i _ ↦ (hY_mem i).integrable one_le_two]
        simp [hY_mean]
      rw [hmean_sum, zero_pow two_ne_zero, sub_zero]
      simp only [Pi.pow_apply, Finset.sum_apply]
    have hvar_i (i : Fin n) : Var[Y i; P] = ∫ u, U u ^ 2 ∂ν := by
      rw [variance_eq_sub (hY_mem i), hY_mean i, zero_pow two_ne_zero, sub_zero]
      simpa only [Pi.pow_apply] using hY_sq i
    calc ∫ ω, A ω ^ 2 ∂P
        = (2 * (n : ℝ)⁻¹) ^ 2 * ∫ ω, (∑ i : Fin n, Y i ω) ^ 2 ∂P := by
          have h4 : (fun ω ↦ A ω ^ 2) = fun ω ↦ (2 * (n : ℝ)⁻¹) ^ 2 * (∑ i : Fin n, Y i ω) ^ 2 := by
            ext ω; simp [A, Y]; ring
          rw [h4, integral_const_mul]
      _ = (2 * (n : ℝ)⁻¹) ^ 2 * ∑ i : Fin n, Var[Y i; P] := by rw [← hvar_eq, hvar_sum]
      _ = (2 * (n : ℝ)⁻¹) ^ 2 * ((n : ℝ) * ∫ u, U u ^ 2 ∂ν) := by
          simp_rw [hvar_i, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      _ = 4 * (∫ u, U u ^ 2 ∂ν) / (n : ℝ) := by field_simp [hn_ne]; ring
      _ ≤ 4 * (B_f * I_K1 ^ 2 * ∫ t, (fh t - f t) ^ 2) / (n : ℝ) := by
          gcongr
      _ = 4 * B_f * I_K1 ^ 2 * (∫ t, (fh t - f t) ^ 2) / (n : ℝ) := by ring
  have hB_mem : MemLp B 2 P := by
    have h_meas_d : Measurable (fun u ↦ ψ u u) :=
      hψ_meas.comp (measurable_id.prodMk measurable_id)
    have hsm : Measurable B :=
      (Finset.measurable_sum _ fun i _ ↦ (h_meas_d.comp (hX_meas i)).sub_const _).const_mul _
    refine (memLp_two_iff_integrable_sq hsm.aestronglyMeasurable).mpr ?_
    let M_d := h⁻¹ * R_K + 3 * I_K1 ^ 2 * B_f
    refine (integrable_const ((2 * M_d) ^ 2)).mono'
      (hsm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_sq, ← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    have h_mean_le : |∫ u, ψ u u ∂ν| ≤ M_d := by
      calc |∫ u, ψ u u ∂ν| ≤ ∫ u, |ψ u u| ∂ν := abs_integral_le_integral_abs
        _ ≤ ∫ _u, M_d ∂ν :=
            integral_mono
              ((integrable_const _).mono'
                (continuous_abs.measurable.comp h_meas_d).aestronglyMeasurable
                (ae_of_all _ fun u ↦ by
                  rw [Real.norm_eq_abs, abs_abs]; exact hψ_bdd u u))
              (integrable_const _) (fun u ↦ hψ_bdd u u)
        _ = M_d := by rw [integral_const, smul_eq_mul, probReal_univ, one_mul]
    have h_term_le (i : Fin n) : |ψ (X i ω) (X i ω) - ∫ u, ψ u u ∂ν| ≤ 2 * M_d :=
      (abs_sub _ _).trans (by linarith [hψ_bdd (X i ω) (X i ω), h_mean_le])
    have hsum_le :
        |∑ i : Fin n, (ψ (X i ω) (X i ω) - ∫ u, ψ u u ∂ν)| ≤ (n : ℝ) * (2 * M_d) := by
      calc |∑ i : Fin n, (ψ (X i ω) (X i ω) - ∫ u, ψ u u ∂ν)|
          ≤ ∑ i : Fin n, |ψ (X i ω) (X i ω) - ∫ u, ψ u u ∂ν| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin n, (2 * M_d) := Finset.sum_le_sum fun i _ ↦ h_term_le i
        _ = (n : ℝ) * (2 * M_d) := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    dsimp only [B]
    rw [abs_mul, abs_of_pos (pow_pos (inv_pos.mpr hn_pos) 2)]
    calc (n : ℝ)⁻¹ ^ 2 * |∑ i : Fin n, (ψ (X i ω) (X i ω) - ∫ u, ψ u u ∂ν)|
        ≤ (n : ℝ)⁻¹ ^ 2 * ((n : ℝ) * (2 * M_d)) := by gcongr
      _ ≤ 1 * (2 * M_d) := by
          have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
          have hinv1 : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn1
          calc (n : ℝ)⁻¹ ^ 2 * ((n : ℝ) * (2 * M_d))
              = (n : ℝ)⁻¹ * (2 * M_d) := by field_simp [hn_ne]
            _ ≤ 1 * (2 * M_d) := mul_le_mul_of_nonneg_right hinv1 (by positivity)
      _ = 2 * M_d := one_mul _
  have hB_sq_le : ∫ ω, B ω ^ 2 ∂P ≤ 4 * I_K1 ^ 4 * B_f ^ 2 / (n : ℝ) ^ 3 := by
    let Y : Fin n → Ω → ℝ := fun i ω ↦ -2 * (W (X i ω) - ∫ u, W u ∂ν)
    have h_diff_eq (u : ℝ) : ψ u u - ∫ v, ψ v v ∂ν = -2 * (W u - ∫ v, W v ∂ν) := by
      rw [hψ_expand u u, sub_self, zero_div]
      have hk0 : kernelSelfConv K 0 = R_K := by
        simp [kernelSelfConv, R_K, kernelL2NormSq, sq]
      rw [hk0, hψ_diag_mean, hW_mean]
      ring
    have hY_meas (i : Fin n) : Measurable (Y i) :=
      ((hW_meas.comp (hX_meas i)).sub_const _).const_mul _
    have hY_indep : iIndepFun Y P :=
      hX_indep.comp (fun _ u ↦ -2 * (W u - ∫ v, W v ∂ν))
        (fun _ ↦ (hW_meas.sub_const _).const_mul _)
    have hY_mem (i : Fin n) : MemLp (Y i) 2 P := by
      refine ((memLp_two_iff_integrable_sq (hY_meas i).aestronglyMeasurable).mpr ?_)
      refine (integrable_const ((4 * I_K1 ^ 2 * B_f) ^ 2)).mono'
        ((hY_meas i).pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_sq, ← sq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      have h_mean_le : |∫ v, W v ∂ν| ≤ I_K1 ^ 2 * B_f := by
        rw [hW_mean, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
        exact hfh_sq_le_B
      dsimp only [Y]
      rw [abs_mul, abs_neg, abs_of_pos two_pos]
      calc 2 * |W (X i ω) - ∫ v, W v ∂ν|
          ≤ 2 * (|W (X i ω)| + |∫ v, W v ∂ν|) := by gcongr; exact abs_sub _ _
        _ ≤ 2 * (I_K1 ^ 2 * B_f + I_K1 ^ 2 * B_f) := by gcongr; exact hW_bdd _
        _ = 4 * I_K1 ^ 2 * B_f := by ring
    have hW_int_nu : Integrable W ν :=
      (integrable_const _).mono' hW_meas.aestronglyMeasurable (ae_of_all _ hW_bdd)
    have hY_mean (i : Fin n) : P[Y i] = 0 := by
      have heq : Y i = fun ω ↦ (fun u ↦ -2 * (W u - ∫ v, W v ∂ν)) (X i ω) := rfl
      rw [heq, ← integral_map (hX_meas i).aemeasurable
        ((hW_meas.sub_const _).const_mul _).aestronglyMeasurable, hX_law i,
        integral_const_mul, integral_sub hW_int_nu (integrable_const _),
        integral_const, smul_eq_mul, probReal_univ, one_mul, sub_self, mul_zero]
    have hY_var (i : Fin n) : Var[Y i; P] ≤ 4 * I_K1 ^ 4 * B_f ^ 2 := by
      have hW_mem_nu : MemLp W 2 ν :=
        (memLp_two_iff_integrable_sq hW_meas.aestronglyMeasurable).mpr
          ((integrable_const ((I_K1 ^ 2 * B_f) ^ 2)).mono'
            (hW_meas.pow_const 2).aestronglyMeasurable (ae_of_all _ fun u ↦ by
              rw [Real.norm_eq_abs, abs_sq, ← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hW_bdd u) 2))
      have heq : Y i = fun ω ↦ (fun u ↦ -2 * (W u - ∫ v, W v ∂ν)) (X i ω) := rfl
      have hsq :
          ∫ ω, Y i ω ^ 2 ∂P = ∫ u, (-2 * (W u - ∫ v, W v ∂ν)) ^ 2 ∂ν := by
        rw [heq, ← integral_map (hX_meas i).aemeasurable
          (((hW_meas.sub_const _).const_mul _).pow_const 2).aestronglyMeasurable, hX_law i]
      have hW_var : Var[W; ν] ≤ I_K1 ^ 4 * B_f ^ 2 := by
        have hsq_le : ∫ u, W u ^ 2 ∂ν ≤ (I_K1 ^ 2 * B_f) ^ 2 := by
          calc ∫ u, W u ^ 2 ∂ν
              ≤ ∫ _u, (I_K1 ^ 2 * B_f) ^ 2 ∂ν :=
                integral_mono (by simpa only [pow_two] using hW_mem_nu.integrable_sq)
                  (integrable_const _) fun u ↦ by
                  rw [← sq_abs]
                  exact pow_le_pow_left₀ (abs_nonneg _) (hW_bdd u) 2
            _ = (I_K1 ^ 2 * B_f) ^ 2 := by
                rw [integral_const, smul_eq_mul, probReal_univ, one_mul]
        calc Var[W; ν]
            = (∫ u, W u ^ 2 ∂ν) - (∫ u, W u ∂ν) ^ 2 := variance_eq_sub hW_mem_nu
          _ ≤ ∫ u, W u ^ 2 ∂ν := sub_le_self _ (sq_nonneg _)
          _ ≤ (I_K1 ^ 2 * B_f) ^ 2 := hsq_le
          _ = I_K1 ^ 4 * B_f ^ 2 := by ring
      rw [variance_eq_sub (hY_mem i), hY_mean i, zero_pow two_ne_zero, sub_zero]
      simp only [Pi.pow_apply]
      rw [hsq]
      have hexp :
          (fun u ↦ (-2 * (W u - ∫ v, W v ∂ν)) ^ 2) =
            fun u ↦ 4 * (W u - ∫ v, W v ∂ν) ^ 2 := by
        ext u; ring
      rw [hexp, integral_const_mul, ← variance_eq_integral hW_meas.aemeasurable]
      linarith
    have hB_eq : B = fun ω ↦ (n : ℝ)⁻¹ ^ 2 * (∑ i : Fin n, Y i) ω := by
      ext ω
      simp only [B, Y, Finset.sum_apply, h_diff_eq]
    have hS_mem : MemLp (∑ i : Fin n, Y i) 2 P := memLp_finsetSum' _ fun i _ ↦ hY_mem i
    have hvar_sum : Var[∑ i : Fin n, Y i; P] = ∑ i : Fin n, Var[Y i; P] :=
      Ch03.variance_finset_sum_of_indep (fun _ _ _ _ hij ↦ hY_indep.indepFun hij)
        fun i _ ↦ hY_mem i
    have hvar_eq : Var[∑ i : Fin n, Y i; P] = ∫ ω, (∑ i : Fin n, Y i ω) ^ 2 ∂P := by
      rw [variance_eq_sub hS_mem]
      have hmean_sum : P[∑ i : Fin n, Y i] = 0 := by
        simp only [Finset.sum_apply]
        rw [integral_finsetSum _ fun i _ ↦ (hY_mem i).integrable one_le_two]
        simp [hY_mean]
      rw [hmean_sum, zero_pow two_ne_zero, sub_zero]
      simp only [Pi.pow_apply, Finset.sum_apply]
    calc ∫ ω, B ω ^ 2 ∂P
        = (n : ℝ)⁻¹ ^ 4 * ∫ ω, (∑ i : Fin n, Y i ω) ^ 2 ∂P := by
          rw [hB_eq]
          have h4 : (fun ω ↦ ((n : ℝ)⁻¹ ^ 2 * (∑ i : Fin n, Y i) ω) ^ 2) =
              fun ω ↦ (n : ℝ)⁻¹ ^ 4 * (∑ i : Fin n, Y i ω) ^ 2 := by
            ext ω; simp only [Finset.sum_apply]; ring
          rw [h4, integral_const_mul]
      _ = (n : ℝ)⁻¹ ^ 4 * ∑ i : Fin n, Var[Y i; P] := by rw [← hvar_eq, hvar_sum]
      _ ≤ (n : ℝ)⁻¹ ^ 4 * ∑ _i : Fin n, (4 * I_K1 ^ 4 * B_f ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hY_var i) (by positivity)
      _ = 4 * I_K1 ^ 4 * B_f ^ 2 / (n : ℝ) ^ 3 := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          field_simp [hn_ne]
  obtain ⟨hUstat_int, hUstat_le⟩ :=
    uStat_sq_integral_le X hX_meas hX_law hX_indep hψ_meas hψ_L2 hψ_zero_right hψ_zero_left
  have hC_mem : MemLp C 2 P := by
    have hsm : Measurable C :=
      (Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
        hψ_meas.comp ((hX_meas i).prodMk (hX_meas j))).const_mul _
    rw [memLp_two_iff_integrable_sq hsm.aestronglyMeasurable]
    have h4 : (fun ω ↦ C ω ^ 2) =
        fun ω ↦ (n : ℝ)⁻¹ ^ 4 *
          (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ψ (X i ω) (X j ω)) ^ 2 := by
      ext ω; dsimp only [C]; ring
    rw [h4]
    exact hUstat_int.const_mul _
  have hψ_L2_bound :
      ∫ p : ℝ × ℝ, ψ p.1 p.2 ^ 2 ∂(ν.prod ν) ≤
        4 * B_f * I_K1 ^ 2 * R_K / h + 12 * I_K1 ^ 4 * B_f ^ 2 :=
    kde_ise_psi_L2_bound hh hf hf_bdd hfh_sq_le_B hksc_meas hksc_bdd hksc_sq_int hksc_sq_le
      hW_meas hW_bdd hψ_L2 hψ_expand
  have hC_sq_le :
      ∫ ω, C ω ^ 2 ∂P ≤ 8 * B_f * I_K1 ^ 2 * R_K / ((n : ℝ) ^ 2 * h) +
        24 * I_K1 ^ 4 * B_f ^ 2 / (n : ℝ) ^ 2 := by
    have heq :
        ∫ ω, C ω ^ 2 ∂P =
          (n : ℝ)⁻¹ ^ 4 *
            ∫ ω, (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ψ (X i ω) (X j ω)) ^ 2 ∂P := by
      have h4 :
          (fun ω ↦ C ω ^ 2) =
            fun ω ↦ (n : ℝ)⁻¹ ^ 4 *
              (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ψ (X i ω) (X j ω)) ^ 2 := by
        ext ω; dsimp only [C]; ring
      rw [h4, integral_const_mul]
    rw [heq]
    calc (n : ℝ)⁻¹ ^ 4 * ∫ ω, (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ψ (X i ω) (X j ω)) ^ 2 ∂P
        ≤ (n : ℝ)⁻¹ ^ 4 * (2 * (n : ℝ) ^ 2 * ∫ p : ℝ × ℝ, ψ p.1 p.2 ^ 2 ∂(ν.prod ν)) :=
          mul_le_mul_of_nonneg_left hUstat_le (by positivity)
      _ ≤ (n : ℝ)⁻¹ ^ 4 *
            (2 * (n : ℝ) ^ 2 * (4 * B_f * I_K1 ^ 2 * R_K / h + 12 * I_K1 ^ 4 * B_f ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hψ_L2_bound (by positivity))
            (by positivity)
      _ = 8 * B_f * I_K1 ^ 2 * R_K / ((n : ℝ) ^ 2 * h) + 24 * I_K1 ^ 4 * B_f ^ 2 / (n : ℝ) ^ 2 := by
          field_simp [hn_ne, hh.ne']
          ring
  have hABC_mem : MemLp (fun ω ↦ A ω + B ω + C ω) 2 P := (hA_mem.add hB_mem).add hC_mem
  have hABC_int :
      Integrable (fun ω ↦ (ise f (f_hat ω) - mise P f f_hat) ^ 2) P := by
    have heq : (fun ω ↦ (ise f (f_hat ω) - mise P f f_hat) ^ 2) =
        fun ω ↦ (A ω + B ω + C ω) ^ 2 := by
      ext ω; rw [h_ise_sub_mise ω]
    rw [heq]
    simpa only [pow_two] using hABC_mem.integrable_sq
  refine ⟨hABC_int, ?_⟩
  have hA2_int : Integrable (fun ω ↦ A ω ^ 2) P := by
    simpa only [Pi.pow_apply] using hA_mem.integrable_sq
  have hB2_int : Integrable (fun ω ↦ B ω ^ 2) P := by
    simpa only [Pi.pow_apply] using hB_mem.integrable_sq
  have hC2_int : Integrable (fun ω ↦ C ω ^ 2) P := by
    simpa only [Pi.pow_apply] using hC_mem.integrable_sq
  have h_sum_sq :
      ∫ ω, (ise f (f_hat ω) - mise P f f_hat) ^ 2 ∂P ≤
        3 * (∫ ω, A ω ^ 2 ∂P) + 3 * (∫ ω, B ω ^ 2 ∂P) + 3 * ∫ ω, C ω ^ 2 ∂P := by
    have h_sq3 (a b c : ℝ) : (a + b + c) ^ 2 ≤ 3 * a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2 := by
      nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]
    have hABC_sq_int : Integrable (fun ω ↦ (A ω + B ω + C ω) ^ 2) P := by
      simpa only [Pi.pow_apply] using hABC_mem.integrable_sq
    have hAB3 : Integrable (fun ω ↦ 3 * A ω ^ 2 + 3 * B ω ^ 2) P :=
      ((hA2_int.const_mul 3).add (hB2_int.const_mul 3)).congr
        (ae_of_all _ fun ω ↦ Pi.add_apply _ _ ω)
    have hABC3 : Integrable (fun ω ↦ 3 * A ω ^ 2 + 3 * B ω ^ 2 + 3 * C ω ^ 2) P :=
      (hAB3.add (hC2_int.const_mul 3)).congr (ae_of_all _ fun ω ↦ Pi.add_apply _ _ ω)
    calc ∫ ω, (ise f (f_hat ω) - mise P f f_hat) ^ 2 ∂P
        = ∫ ω, (A ω + B ω + C ω) ^ 2 ∂P := by
          refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
          dsimp only; rw [h_ise_sub_mise ω]
      _ ≤ ∫ ω, 3 * A ω ^ 2 + 3 * B ω ^ 2 + 3 * C ω ^ 2 ∂P :=
          integral_mono hABC_sq_int hABC3 fun ω ↦ h_sq3 (A ω) (B ω) (C ω)
      _ = 3 * (∫ ω, A ω ^ 2 ∂P) + 3 * (∫ ω, B ω ^ 2 ∂P) + 3 * ∫ ω, C ω ^ 2 ∂P := by
          rw [integral_add hAB3 (hC2_int.const_mul 3),
            integral_add (hA2_int.const_mul 3) (hB2_int.const_mul 3),
            integral_const_mul, integral_const_mul, integral_const_mul]
  set MISE : ℝ := mise P f f_hat
  have hMISE_ge_var : R_K / (2 * (n : ℝ) * h) ≤ MISE :=
    kde_mise_ge_half_var hn hh X hX_meas hX_law hX_indep hf hK_meas hK_int hK_L2 hf_bdd hh_le
  have hMISE_ge_bias : ∫ t, (fh t - f t) ^ 2 ≤ MISE := by
    have hdec := kde_mise_decomp (P := P) hn hh X hX_meas hf_L2 hK_meas hK_L2
    have h1 :
        (∫ x, (P[fun ω' ↦ f_hat ω' x] - f x) ^ 2) = ∫ t, (fh t - f t) ^ 2 := by
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only [f_hat]; rw [hmean_eq x]
    have hv_nn : 0 ≤ ∫ x, Var[fun ω' ↦ f_hat ω' x; P] :=
      integral_nonneg fun _ ↦ variance_nonneg _ _
    linarith [hdec, h1, hv_nn]
  have hMISE_nn : 0 ≤ MISE := (by positivity : 0 ≤ R_K / (2 * (n : ℝ) * h)).trans hMISE_ge_var
  have hBias_var_le : (∫ t, (fh t - f t) ^ 2) * (R_K / (2 * (n : ℝ) * h)) ≤ MISE ^ 2 := by
    rw [sq]
    exact mul_le_mul hMISE_ge_bias hMISE_ge_var (by positivity) hMISE_nn
  have hVar_sq_le : (R_K / (2 * (n : ℝ) * h)) ^ 2 ≤ MISE ^ 2 :=
    pow_le_pow_left₀ (by positivity) hMISE_ge_var 2
  have hRK_ne : R_K ≠ 0 := hK_L2_pos.ne'
  have hB_div_n_le : (∫ t, (fh t - f t) ^ 2) / (n : ℝ) ≤ (2 * h / R_K) * MISE ^ 2 := by
    calc (∫ t, (fh t - f t) ^ 2) / (n : ℝ)
        = (2 * h / R_K) * ((∫ t, (fh t - f t) ^ 2) * (R_K / (2 * (n : ℝ) * h))) := by
          field_simp [hRK_ne, hn_ne, hh.ne']
      _ ≤ (2 * h / R_K) * MISE ^ 2 := by gcongr
  have hn_inv2_le : (n : ℝ)⁻¹ ^ 2 ≤ (4 * h ^ 2 / R_K ^ 2) * MISE ^ 2 := by
    calc (n : ℝ)⁻¹ ^ 2
        = (4 * h ^ 2 / R_K ^ 2) * (R_K / (2 * (n : ℝ) * h)) ^ 2 := by
          field_simp [hRK_ne, hn_ne, hh.ne']
          ring
      _ ≤ (4 * h ^ 2 / R_K ^ 2) * MISE ^ 2 := by gcongr
  have hA_fin : 3 * ∫ ω, A ω ^ 2 ∂P ≤ (24 * B_f * I_K1 ^ 2 / R_K) * h * MISE ^ 2 := by
    calc 3 * ∫ ω, A ω ^ 2 ∂P
        ≤ 3 * (4 * B_f * I_K1 ^ 2 * (∫ t, (fh t - f t) ^ 2) / (n : ℝ)) := by gcongr
      _ = 12 * B_f * I_K1 ^ 2 * ((∫ t, (fh t - f t) ^ 2) / (n : ℝ)) := by ring
      _ ≤ 12 * B_f * I_K1 ^ 2 * ((2 * h / R_K) * MISE ^ 2) := by gcongr
      _ = (24 * B_f * I_K1 ^ 2 / R_K) * h * MISE ^ 2 := by ring
  have hh2_le : h ^ 2 ≤ h₀ * h := by
    rw [sq]; exact mul_le_mul_of_nonneg_right hh_le hh.le
  have hB_fin : 3 * ∫ ω, B ω ^ 2 ∂P ≤ (48 * I_K1 ^ 4 * B_f ^ 2 * h₀ / R_K ^ 2) * h * MISE ^ 2 := by
    have hn1 : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hn)
    calc 3 * ∫ ω, B ω ^ 2 ∂P
        ≤ 3 * (4 * I_K1 ^ 4 * B_f ^ 2 / (n : ℝ) ^ 3) := by gcongr
      _ = 12 * I_K1 ^ 4 * B_f ^ 2 * (n : ℝ)⁻¹ * (n : ℝ)⁻¹ ^ 2 := by ring
      _ ≤ 12 * I_K1 ^ 4 * B_f ^ 2 * 1 * ((4 * h ^ 2 / R_K ^ 2) * MISE ^ 2) := by
          gcongr
      _ = (48 * I_K1 ^ 4 * B_f ^ 2 / R_K ^ 2) * h ^ 2 * MISE ^ 2 := by ring
      _ ≤ (48 * I_K1 ^ 4 * B_f ^ 2 / R_K ^ 2) * (h₀ * h) * MISE ^ 2 := by gcongr
      _ = (48 * I_K1 ^ 4 * B_f ^ 2 * h₀ / R_K ^ 2) * h * MISE ^ 2 := by ring
  have hC_fin :
      3 * ∫ ω, C ω ^ 2 ∂P ≤
        (96 * B_f * I_K1 ^ 2 / R_K + 288 * I_K1 ^ 4 * B_f ^ 2 * h₀ / R_K ^ 2) * h * MISE ^ 2 := by
    calc 3 * ∫ ω, C ω ^ 2 ∂P
        ≤ 3 * (8 * B_f * I_K1 ^ 2 * R_K / ((n : ℝ) ^ 2 * h) +
            24 * I_K1 ^ 4 * B_f ^ 2 / (n : ℝ) ^ 2) := by gcongr
      _ = (24 * B_f * I_K1 ^ 2 * R_K / h + 72 * I_K1 ^ 4 * B_f ^ 2) * (n : ℝ)⁻¹ ^ 2 := by ring
      _ ≤ (24 * B_f * I_K1 ^ 2 * R_K / h + 72 * I_K1 ^ 4 * B_f ^ 2) *
            ((4 * h ^ 2 / R_K ^ 2) * MISE ^ 2) := by gcongr
      _ = (96 * B_f * I_K1 ^ 2 / R_K) * h * MISE ^ 2 +
            (288 * I_K1 ^ 4 * B_f ^ 2 / R_K ^ 2) * h ^ 2 * MISE ^ 2 := by
          field_simp [hRK_ne, hh.ne']; ring
      _ ≤ (96 * B_f * I_K1 ^ 2 / R_K) * h * MISE ^ 2 +
            (288 * I_K1 ^ 4 * B_f ^ 2 / R_K ^ 2) * (h₀ * h) * MISE ^ 2 := by gcongr
      _ = (96 * B_f * I_K1 ^ 2 / R_K + 288 * I_K1 ^ 4 * B_f ^ 2 * h₀ / R_K ^ 2) * h * MISE ^ 2 := by
          ring
  have hC1_nn : 0 ≤ C₁ := by positivity
  calc ∫ ω, (ise f (f_hat ω) - MISE) ^ 2 ∂P
      ≤ 3 * (∫ ω, A ω ^ 2 ∂P) + 3 * (∫ ω, B ω ^ 2 ∂P) + 3 * ∫ ω, C ω ^ 2 ∂P := h_sum_sq
    _ ≤ (24 * B_f * I_K1 ^ 2 / R_K) * h * MISE ^ 2 +
          (48 * I_K1 ^ 4 * B_f ^ 2 * h₀ / R_K ^ 2) * h * MISE ^ 2 +
          (96 * B_f * I_K1 ^ 2 / R_K + 288 * I_K1 ^ 4 * B_f ^ 2 * h₀ / R_K ^ 2) * h * MISE ^ 2 :=
        add_le_add (add_le_add hA_fin hB_fin) hC_fin
    _ = C₁ * h * MISE ^ 2 := by dsimp only [C₁]; ring
    _ ≤ C₁ * (h + (n : ℝ)⁻¹) * MISE ^ 2 := by
        have hle : h ≤ h + (n : ℝ)⁻¹ := le_add_of_nonneg_right (inv_nonneg.mpr hn_pos.le)
        gcongr

/-- **Second-Moment Bound on `Ĵ(h) + Cₙ - ISE`** (Wasserman, Theorem 20.16):
For `1 < n`, `0 < h ≤ R(K) / (2 * ((∫ |K|)^2 * ∫ f^2 + 1))`, i.i.d. draws from bounded density
`f` (`|f| ≤ B_f`), and symmetric measurable `K ∈ L¹ ∩ L²` with `0 < R(K)`, setting
`Cₙ(ω) := 2 n⁻¹ ∑ᵢ f(Xᵢ(ω)) - ∫ f^2` (independent of `h`),
`𝔼[(Ĵ(h) + Cₙ - ISE(f̂_{n,h}, f))^2] ≤ C₂ * h * MISE(f̂_{n,h}, f)^2`
with an explicit nonnegative constant `C₂` independent of `n` and `h`. -/
theorem kde_cv_sub_ise_l2_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ν : Measure ℝ} {f K : ℝ → ℝ} {n : ℕ} (hn : 1 < n) {h : ℝ}
    (hh : 0 < h) (X : Fin n → Ω → ℝ) (hX_meas : ∀ i, Measurable (X i))
    (hX_law : ∀ i, P.map (X i) = ν) (hX_indep : iIndepFun X P)
    (hf : TauCeti.HasDensity ν volume f) (hK_symm : ∀ u, K (-u) = K u)
    (hK_meas : Measurable K) (hK_int : Integrable K volume)
    (hK_L2 : Integrable (fun u ↦ K u ^ 2) volume) (hK_L2_pos : 0 < kernelL2NormSq K)
    {B_f : ℝ} (hf_bdd : ∀ u, |f u| ≤ B_f)
    (hh_le : h ≤ kernelL2NormSq K / (2 * ((∫ z, |K z|) ^ 2 * (∫ x, f x ^ 2) + 1))) :
    let I_K1 : ℝ := ∫ z, |K z|
    let R_K : ℝ := kernelL2NormSq K
    let h₀ : ℝ := R_K / (2 * (I_K1 ^ 2 * (∫ x, f x ^ 2) + 1))
    let C₂ : ℝ := 1040 * B_f / R_K + 3072 * I_K1 ^ 2 * B_f ^ 2 * h₀ / R_K ^ 2
    let C_n : Ω → ℝ := fun ω ↦ 2 * (n : ℝ)⁻¹ * ∑ i : Fin n, f (X i ω) - ∫ t, f t ^ 2
    Integrable (fun ω ↦
        (kdeCV K h (fun i ↦ X i ω) + C_n ω -
          ise f (fun t ↦ TauCeti.finiteKernelDensityEstimator K h (fun i ↦ X i ω) t)) ^ 2) P ∧
      ∫ ω,
          (kdeCV K h (fun i ↦ X i ω) + C_n ω -
            ise f (fun t ↦ TauCeti.finiteKernelDensityEstimator K h (fun i ↦ X i ω) t)) ^ 2 ∂P ≤
        C₂ * h *
          (mise P f (fun ω' t ↦
            TauCeti.finiteKernelDensityEstimator K h (fun i ↦ X i ω') t)) ^ 2 := by
  intro I_K1 R_K h₀ C₂ C_n
  have hn_pos : 0 < n := lt_trans Nat.zero_lt_one hn
  have hn_rpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hn_ne : (n : ℝ) ≠ 0 := hn_rpos.ne'
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) < n := by exact_mod_cast hn
    linarith
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hB0 : 0 ≤ B_f := le_trans (abs_nonneg _) (hf_bdd 0)
  have hprob_nu : IsProbabilityMeasure ν := by
    have hmap : IsProbabilityMeasure (P.map (X ⟨0, hn_pos⟩)) := inferInstance
    rwa [hX_law ⟨0, hn_pos⟩] at hmap
  have hf_int : Integrable f volume := hf.integrable
  have hf_L2 : MemLp f 2 volume := hasDensity_memLp_two_of_bdd hf hf_bdd
  have hf2_int : Integrable (fun x ↦ f x ^ 2) volume := by
    simpa [pow_two] using hf_L2.integrable_sq
  have h_abs1 : ∫ x, |f x| = 1 := by
    have hcongr : (fun x ↦ |f x|) =ᵐ[volume] f := by
      filter_upwards [hf.ae_nonneg] with x hx
      exact abs_of_nonneg hx
    rw [integral_congr_ae hcongr, hf.integral_eq_one]
  obtain ⟨hfh_sm, hfh_bdd, hfh_L1, hfh_sq_int, _⟩ :=
    kdeConv_properties hh hf hK_meas hK_int hf_bdd
  let fh : ℝ → ℝ := fun x ↦ ∫ z, K z * f (x - h * z)
  have hfh_meas : Measurable fh := hfh_sm.measurable
  have hfh_L2 : MemLp fh 2 volume :=
    (memLp_two_iff_integrable_sq hfh_sm.aestronglyMeasurable).mpr hfh_sq_int
  let Kh : ℝ → ℝ := fun w ↦ h⁻¹ * K (w / h)
  have hKh_meas : Measurable Kh := (hK_meas.comp (measurable_id.div_const h)).const_mul _
  have hKh_int : Integrable Kh volume := by
    have hm : Integrable (fun v ↦ K (v / h)) volume := by
      have hm0 := (integrable_comp_mul_left_iff K (inv_ne_zero hh.ne')).mpr hK_int
      simpa only [div_eq_inv_mul, mul_comm] using hm0
    exact hm.const_mul _
  have hKh_L2 : Integrable (fun w ↦ Kh w ^ 2) volume := by
    have hm : Integrable (fun v ↦ K (v / h) ^ 2) volume := by
      have hm0 := (integrable_comp_mul_left_iff (fun u ↦ K u ^ 2) (inv_ne_zero hh.ne')).mpr hK_L2
      simpa only [div_eq_inv_mul, mul_comm] using hm0
    have heq : (fun w ↦ Kh w ^ 2) = fun w ↦ h⁻¹ ^ 2 * K (w / h) ^ 2 := by
      ext w; dsimp only [Kh]; ring
    rw [heq]
    exact hm.const_mul _
  have hKh_sq_int : ∫ w, Kh w ^ 2 = h⁻¹ * R_K := by
    have heq : (fun w ↦ Kh w ^ 2) = fun w ↦ h⁻¹ ^ 2 * K (w / h) ^ 2 := by
      ext w; dsimp only [Kh]; ring
    have hc := Measure.integral_comp_div (fun z ↦ K z ^ 2) h
    simp only [smul_eq_mul, abs_of_pos hh] at hc
    rw [heq, integral_const_mul, hc, show R_K = ∫ z, K z ^ 2 from rfl]
    field_simp [hh.ne']
  have hKh_symm (w : ℝ) : Kh (-w) = Kh w := by
    dsimp only [Kh]
    rw [neg_div, hK_symm]
  have hKh_conv_f (u : ℝ) : ∫ t, Kh (t - u) * f t = fh u := by
    have h1 : (fun t ↦ Kh (t - u) * f t) = fun t ↦ Kh (u - t) * f t := by
      ext t; rw [← hKh_symm (u - t), neg_sub]
    have h2 : ∫ t, Kh (u - t) * f t = ∫ v, Kh v * f (u - v) := by
      rw [← integral_sub_left_eq_self (fun t ↦ Kh (u - t) * f t) volume u]
      refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
      dsimp only; rw [sub_sub_cancel]
    have hc := Measure.integral_comp_div (fun z ↦ K z * f (u - h * z)) h
    simp only [smul_eq_mul, abs_of_pos hh] at hc
    have hc' : ∫ v, Kh v * f (u - v) = h⁻¹ * ∫ v, K (v / h) * f (u - v) := by
      rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
      dsimp only [Kh]; ring
    have hmatch :
        ∫ v, K (v / h) * f (u - v) = ∫ v, K (v / h) * f (u - h * (v / h)) := by
      refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
      dsimp only; rw [mul_div_cancel₀ _ hh.ne']
    rw [h1, h2, hc', hmatch, hc]
    field_simp [hh.ne']
    rfl
  have h_fh_f_int : Integrable (fun t ↦ fh t * f t) volume := hfh_L2.integrable_mul hf_L2
  set μ_cross : ℝ := ∫ t, fh t * f t
  have hμ_cross_bdd : |μ_cross| ≤ I_K1 * B_f := by
    calc |∫ t, fh t * f t| ≤ ∫ t, |fh t * f t| := abs_integral_le_integral_abs
      _ ≤ ∫ t, (B_f * I_K1) * |f t| := by
          refine integral_mono h_fh_f_int.abs (hf_int.abs.const_mul _) fun t ↦ ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hfh_bdd t) (abs_nonneg _)
      _ = I_K1 * B_f := by rw [integral_const_mul, h_abs1, mul_one]; ring
  let G : ℝ → ℝ → ℝ := fun u v ↦ Kh (u - v) - fh u - fh v + μ_cross
  have hG_meas : Measurable (Function.uncurry G) :=
    (((hKh_meas.comp (measurable_fst.sub measurable_snd)).sub (hfh_meas.comp measurable_fst)).sub
      (hfh_meas.comp measurable_snd)).add measurable_const
  have hG_zero_right (u : ℝ) : ∫ v, G u v ∂ν = 0 := by
    have h_kh_nu : Integrable (fun v ↦ Kh (u - v)) ν := by
      rw [hf.integrable_iff]
      refine ((hKh_int.comp_sub_left u).abs.const_mul B_f).mono'
        (hf.measurable.smul (hKh_meas.comp (measurable_const.sub measurable_id))
          ).aestronglyMeasurable (ae_of_all _ fun v ↦ ?_)
      rw [Real.norm_eq_abs, smul_eq_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right (hf_bdd v) (abs_nonneg _)
    have h_fh_nu : Integrable fh ν :=
      (integrable_const (B_f * I_K1)).mono' hfh_meas.aestronglyMeasurable (ae_of_all _ hfh_bdd)
    have h1 : ∫ v, Kh (u - v) ∂ν = fh u := by
      rw [hf.integral_mul_eq (fun v ↦ Kh (u - v))]
      have heq : (fun v ↦ Kh (u - v) * f v) = fun v ↦ Kh (v - u) * f v := by
        ext v; rw [← hKh_symm (v - u), neg_sub]
      rw [heq, hKh_conv_f u]
    have h2 : ∫ v, fh v ∂ν = μ_cross := hf.integral_mul_eq fh
    have heq_G : (fun v ↦ G u v) = fun v ↦ (Kh (u - v) - fh u) - fh v + μ_cross := by
      ext v; rfl
    have hG0 : Integrable (fun v ↦ Kh (u - v) - fh u) ν := h_kh_nu.sub (integrable_const _)
    have hG1 : Integrable (fun v ↦ Kh (u - v) - fh u - fh v) ν := hG0.sub h_fh_nu
    rw [heq_G, integral_add hG1 (integrable_const _), integral_sub hG0 h_fh_nu,
      integral_sub h_kh_nu (integrable_const _), h1, h2, integral_const, integral_const,
      smul_eq_mul, probReal_univ, one_mul]
    ring
  have hG_zero_left (v : ℝ) : ∫ u, G u v ∂ν = 0 := by
    have hsym : (fun u ↦ G u v) = fun u ↦ G v u := by
      ext u; dsimp only [G]; rw [← hKh_symm (v - u), neg_sub]; ring
    rw [hsym, hG_zero_right v]
  have hKh_prod_L2 : Integrable (fun p : ℝ × ℝ ↦ Kh (p.1 - p.2) ^ 2) (ν.prod ν) := by
    have hm : Measurable (fun p : ℝ × ℝ ↦ Kh (p.1 - p.2) ^ 2) :=
      (hKh_meas.comp (measurable_fst.sub measurable_snd)).pow_const 2
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · refine ae_of_all _ fun u ↦ ?_
      rw [hf.integrable_iff]
      refine ((hKh_L2.comp_sub_left u).const_mul B_f).mono'
        (hf.measurable.smul ((hKh_meas.comp (measurable_const.sub measurable_id)).pow_const 2)
          ).aestronglyMeasurable (ae_of_all _ fun v ↦ ?_)
      rw [Real.norm_eq_abs, smul_eq_mul, abs_mul, abs_sq]
      exact mul_le_mul_of_nonneg_right (hf_bdd v) (sq_nonneg _)
    · refine (integrable_const (B_f * (h⁻¹ * R_K))).mono'
        (hm.norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
        (ae_of_all _ fun u ↦ ?_)
      have hnn : 0 ≤ ∫ v, ‖Kh (u - v) ^ 2‖ ∂ν := integral_nonneg fun _ ↦ norm_nonneg _
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      have hnorm : (fun v ↦ ‖Kh (u - v) ^ 2‖) = fun v ↦ Kh (u - v) ^ 2 := by
        ext v; rw [Real.norm_eq_abs, abs_sq]
      rw [hnorm, hf.integral_mul_eq (fun v ↦ Kh (u - v) ^ 2)]
      have h_int_v : Integrable (fun v ↦ Kh (u - v) ^ 2 * f v) volume := by
        refine ((hKh_L2.comp_sub_left u).const_mul B_f).mono'
          (((hKh_meas.comp (measurable_const.sub measurable_id)).pow_const 2).mul
            hf.measurable).aestronglyMeasurable (ae_of_all _ fun v ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_sq, mul_comm B_f]
        exact mul_le_mul_of_nonneg_left (hf_bdd v) (sq_nonneg _)
      calc ∫ v, Kh (u - v) ^ 2 * f v
          ≤ ∫ v, Kh (u - v) ^ 2 * B_f :=
            integral_mono h_int_v ((hKh_L2.comp_sub_left u).mul_const B_f) fun v ↦
              mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (hf_bdd v)) (sq_nonneg _)
        _ = B_f * ∫ v, Kh (u - v) ^ 2 := by rw [integral_mul_const, mul_comm]
        _ = B_f * (h⁻¹ * R_K) := by
            rw [integral_sub_left_eq_self (fun w ↦ Kh w ^ 2) volume u, hKh_sq_int]
  have hKh_prod_le :
      ∫ p : ℝ × ℝ, Kh (p.1 - p.2) ^ 2 ∂(ν.prod ν) ≤ B_f * R_K / h := by
    rw [integral_prod _ hKh_prod_L2]
    have h_inner (u : ℝ) : ∫ v, Kh (u - v) ^ 2 ∂ν ≤ B_f * (h⁻¹ * R_K) := by
      rw [hf.integral_mul_eq (fun v ↦ Kh (u - v) ^ 2)]
      have h_int_v : Integrable (fun v ↦ Kh (u - v) ^ 2 * f v) volume := by
        refine ((hKh_L2.comp_sub_left u).const_mul B_f).mono'
          (((hKh_meas.comp (measurable_const.sub measurable_id)).pow_const 2).mul
            hf.measurable).aestronglyMeasurable (ae_of_all _ fun v ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_sq, mul_comm B_f]
        exact mul_le_mul_of_nonneg_left (hf_bdd v) (sq_nonneg _)
      calc ∫ v, Kh (u - v) ^ 2 * f v
          ≤ ∫ v, Kh (u - v) ^ 2 * B_f :=
            integral_mono h_int_v ((hKh_L2.comp_sub_left u).mul_const B_f) fun v ↦
              mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (hf_bdd v)) (sq_nonneg _)
        _ = B_f * (h⁻¹ * R_K) := by
            rw [integral_mul_const, mul_comm,
              integral_sub_left_eq_self (fun w ↦ Kh w ^ 2) volume u, hKh_sq_int]
    calc ∫ u, ∫ v, Kh (u - v) ^ 2 ∂ν ∂ν
        ≤ ∫ _u, B_f * (h⁻¹ * R_K) ∂ν :=
          integral_mono hKh_prod_L2.integral_prod_left (integrable_const _) h_inner
      _ = B_f * R_K / h := by
          rw [integral_const, smul_eq_mul, probReal_univ, one_mul]; ring
  have hG_L2 : Integrable (fun p : ℝ × ℝ ↦ G p.1 p.2 ^ 2) (ν.prod ν) := by
    have h2 : Integrable (fun p : ℝ × ℝ ↦ fh p.1 ^ 2) (ν.prod ν) := by
      refine (integrable_const ((B_f * I_K1) ^ 2)).mono'
        ((hfh_meas.comp measurable_fst).pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun p ↦ ?_)
      rw [Real.norm_eq_abs, abs_sq, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hfh_bdd p.1) 2
    have h3 : Integrable (fun p : ℝ × ℝ ↦ fh p.2 ^ 2) (ν.prod ν) := by
      refine (integrable_const ((B_f * I_K1) ^ 2)).mono'
        ((hfh_meas.comp measurable_snd).pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun p ↦ ?_)
      rw [Real.norm_eq_abs, abs_sq, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hfh_bdd p.2) 2
    have hmaj :=
      (((hKh_prod_L2.const_mul 4).add (h2.const_mul 4)).add (h3.const_mul 4)).add
        ((integrable_const (μ_cross ^ 2)).const_mul 4)
    refine hmaj.mono' (hG_meas.pow_const 2).aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    dsimp only [Pi.add_apply, G]
    rw [Real.norm_eq_abs, abs_sq]
    nlinarith [sq_nonneg (Kh (p.1 - p.2) + fh p.1), sq_nonneg (Kh (p.1 - p.2) + fh p.2),
      sq_nonneg (Kh (p.1 - p.2) - μ_cross), sq_nonneg (fh p.1 - fh p.2),
      sq_nonneg (fh p.1 + μ_cross), sq_nonneg (fh p.2 + μ_cross)]
  have hG_L2_le :
      ∫ p : ℝ × ℝ, G p.1 p.2 ^ 2 ∂(ν.prod ν) ≤ 4 * B_f * R_K / h + 12 * I_K1 ^ 2 * B_f ^ 2 := by
    have h2 : Integrable (fun p : ℝ × ℝ ↦ fh p.1 ^ 2) (ν.prod ν) := by
      refine (integrable_const ((B_f * I_K1) ^ 2)).mono'
        ((hfh_meas.comp measurable_fst).pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun p ↦ ?_)
      rw [Real.norm_eq_abs, abs_sq, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hfh_bdd p.1) 2
    have h3 : Integrable (fun p : ℝ × ℝ ↦ fh p.2 ^ 2) (ν.prod ν) := by
      refine (integrable_const ((B_f * I_K1) ^ 2)).mono'
        ((hfh_meas.comp measurable_snd).pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun p ↦ ?_)
      rw [Real.norm_eq_abs, abs_sq, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hfh_bdd p.2) 2
    have h4 : Integrable (fun _p : ℝ × ℝ ↦ μ_cross ^ 2) (ν.prod ν) := integrable_const _
    have hmaj :=
      (((hKh_prod_L2.const_mul 4).add (h2.const_mul 4)).add (h3.const_mul 4)).add (h4.const_mul 4)
    have h_fh1_le : ∫ p : ℝ × ℝ, fh p.1 ^ 2 ∂(ν.prod ν) ≤ I_K1 ^ 2 * B_f ^ 2 := by
      calc ∫ p : ℝ × ℝ, fh p.1 ^ 2 ∂(ν.prod ν)
          ≤ ∫ _p : ℝ × ℝ, (B_f * I_K1) ^ 2 ∂(ν.prod ν) :=
            integral_mono h2 (integrable_const _) fun p ↦ by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hfh_bdd p.1) 2
        _ = I_K1 ^ 2 * B_f ^ 2 := by
            rw [integral_const, smul_eq_mul, probReal_univ, one_mul]; ring
    have h_fh2_le : ∫ p : ℝ × ℝ, fh p.2 ^ 2 ∂(ν.prod ν) ≤ I_K1 ^ 2 * B_f ^ 2 := by
      calc ∫ p : ℝ × ℝ, fh p.2 ^ 2 ∂(ν.prod ν)
          ≤ ∫ _p : ℝ × ℝ, (B_f * I_K1) ^ 2 ∂(ν.prod ν) :=
            integral_mono h3 (integrable_const _) fun p ↦ by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hfh_bdd p.2) 2
        _ = I_K1 ^ 2 * B_f ^ 2 := by
            rw [integral_const, smul_eq_mul, probReal_univ, one_mul]; ring
    have h_mu_le : ∫ _p : ℝ × ℝ, μ_cross ^ 2 ∂(ν.prod ν) ≤ I_K1 ^ 2 * B_f ^ 2 := by
      rw [integral_const, smul_eq_mul, probReal_univ, one_mul, ← sq_abs]
      calc |μ_cross| ^ 2 ≤ (I_K1 * B_f) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hμ_cross_bdd 2
        _ = I_K1 ^ 2 * B_f ^ 2 := by ring
    have h12_g :
        Integrable (fun p : ℝ × ℝ ↦ 4 * Kh (p.1 - p.2) ^ 2 + 4 * fh p.1 ^ 2) (ν.prod ν) :=
      (hKh_prod_L2.const_mul 4).add (h2.const_mul 4)
    have h123_g :
        Integrable (fun p : ℝ × ℝ ↦ 4 * Kh (p.1 - p.2) ^ 2 + 4 * fh p.1 ^ 2 + 4 * fh p.2 ^ 2)
          (ν.prod ν) :=
      h12_g.add (h3.const_mul 4)
    calc ∫ p : ℝ × ℝ, G p.1 p.2 ^ 2 ∂(ν.prod ν)
        ≤ ∫ p : ℝ × ℝ,
            4 * Kh (p.1 - p.2) ^ 2 + 4 * fh p.1 ^ 2 + 4 * fh p.2 ^ 2 + 4 * μ_cross ^ 2
            ∂(ν.prod ν) :=
          integral_mono hG_L2 hmaj fun p ↦ by
            dsimp only [G]
            nlinarith [sq_nonneg (Kh (p.1 - p.2) + fh p.1), sq_nonneg (Kh (p.1 - p.2) + fh p.2),
              sq_nonneg (Kh (p.1 - p.2) - μ_cross), sq_nonneg (fh p.1 - fh p.2),
              sq_nonneg (fh p.1 + μ_cross), sq_nonneg (fh p.2 + μ_cross)]
      _ = 4 * (∫ p : ℝ × ℝ, Kh (p.1 - p.2) ^ 2 ∂(ν.prod ν)) +
            4 * (∫ p : ℝ × ℝ, fh p.1 ^ 2 ∂(ν.prod ν)) +
            4 * (∫ p : ℝ × ℝ, fh p.2 ^ 2 ∂(ν.prod ν)) +
            4 * ∫ _p : ℝ × ℝ, μ_cross ^ 2 ∂(ν.prod ν) := by
          rw [integral_add h123_g (h4.const_mul 4),
            integral_add h12_g (h3.const_mul 4),
            integral_add (hKh_prod_L2.const_mul 4) (h2.const_mul 4),
            integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
      _ ≤ 4 * (B_f * R_K / h) + 4 * (I_K1 ^ 2 * B_f ^ 2) + 4 * (I_K1 ^ 2 * B_f ^ 2) +
            4 * (I_K1 ^ 2 * B_f ^ 2) := by gcongr
      _ = 4 * B_f * R_K / h + 12 * I_K1 ^ 2 * B_f ^ 2 := by ring
  let f_hat : Ω → ℝ → ℝ := fun ω t ↦ TauCeti.finiteKernelDensityEstimator K h (fun i ↦ X i ω) t
  let g_lin : ℝ → ℝ := fun u ↦ (fh u - f u) - (μ_cross - ∫ t, f t ^ 2)
  have hg_lin_meas : Measurable g_lin := ((hfh_meas.sub hf.measurable).sub_const _)
  have hg_lin_bdd (u : ℝ) : |g_lin u| ≤ B_f * I_K1 + B_f + (I_K1 * B_f + ∫ t, f t ^ 2) := by
    have hf2_nn : 0 ≤ ∫ t, f t ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
    dsimp only [g_lin]
    calc |(fh u - f u) - (μ_cross - ∫ t, f t ^ 2)|
        ≤ |fh u - f u| + |μ_cross - ∫ t, f t ^ 2| := abs_sub _ _
      _ ≤ (|fh u| + |f u|) + (|μ_cross| + |∫ t, f t ^ 2|) :=
          add_le_add (abs_sub _ _) (abs_sub _ _)
      _ ≤ (B_f * I_K1 + B_f) + (I_K1 * B_f + ∫ t, f t ^ 2) := by
          rw [abs_of_nonneg hf2_nn]
          gcongr
          · exact hfh_bdd u
          · exact hf_bdd u
  let L_cv : Ω → ℝ := fun ω ↦ -2 * (n : ℝ)⁻¹ * ∑ i : Fin n, g_lin (X i ω)
  let U_cv : Ω → ℝ :=
    fun ω ↦ -2 * ((n : ℝ) * ((n : ℝ) - 1))⁻¹ *
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, G (X i ω) (X j ω)
  have h_cv_decomp (ω : Ω) :
      kdeCV K h (fun i ↦ X i ω) + C_n ω - ise f (f_hat ω) = L_cv ω + U_cv ω := by
    have hhat_sq_int : Integrable (fun t ↦ f_hat ω t ^ 2) volume :=
      (finiteKDE_sq_integrable_vol hn_pos hh hK_meas hK_L2 (fun i ↦ X i ω)).1
    have hhat_L2 : MemLp (f_hat ω) 2 volume := by
      have hm : Measurable (f_hat ω) := by
        have heq :
            f_hat ω = fun t ↦ ((n : ℝ) * h)⁻¹ * ∑ i : Fin n, K ((t - X i ω) / h) := by
          ext t
          simp only [f_hat, TauCeti.finiteKernelDensityEstimator_eq_mul_sum, Fintype.card_fin]
        rw [heq]
        exact (Finset.measurable_sum _ fun i _ ↦
          hK_meas.comp ((measurable_id.sub_const _).div_const h)).const_mul _
      exact (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hhat_sq_int
    have hhat_f_int : Integrable (fun t ↦ f_hat ω t * f t) volume := hhat_L2.integrable_mul hf_L2
    have hise_eq :
        ise f (f_hat ω) = (∫ t, f_hat ω t ^ 2) - 2 * (∫ t, f_hat ω t * f t) + ∫ t, f t ^ 2 := by
      have hexp :
          (fun t ↦ (f_hat ω t - f t) ^ 2) =
            fun t ↦ (f_hat ω t ^ 2 - 2 * (f_hat ω t * f t)) + f t ^ 2 := by
        ext t; ring
      have h12 : Integrable (fun t ↦ f_hat ω t ^ 2 - 2 * (f_hat ω t * f t)) volume :=
        hhat_sq_int.sub (hhat_f_int.const_mul 2)
      unfold ise
      rw [hexp, integral_add h12 hf2_int, integral_sub hhat_sq_int (hhat_f_int.const_mul 2),
        integral_const_mul]
    have h_cross_eq : ∫ t, f_hat ω t * f t = (n : ℝ)⁻¹ * ∑ i : Fin n, fh (X i ω) := by
      have heq :
          (fun t ↦ f_hat ω t * f t) =
            fun t ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, Kh (t - X i ω) * f t := by
        ext t
        calc f_hat ω t * f t
            = ((n : ℝ) * h)⁻¹ * ((∑ i : Fin n, K ((t - X i ω) / h)) * f t) := by
              dsimp only [f_hat]
              rw [TauCeti.finiteKernelDensityEstimator_eq_mul_sum, Fintype.card_fin, mul_assoc]
          _ = ∑ i : Fin n, ((n : ℝ) * h)⁻¹ * (K ((t - X i ω) / h) * f t) := by
              rw [Finset.sum_mul, Finset.mul_sum]
          _ = (n : ℝ)⁻¹ * ∑ i : Fin n, Kh (t - X i ω) * f t := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              dsimp only [Kh]; rw [mul_inv]; ring
      have hi (i : Fin n) : Integrable (fun t ↦ Kh (t - X i ω) * f t) volume := by
        refine ((hKh_int.comp_sub_right (X i ω)).abs.const_mul B_f).mono'
          ((hKh_meas.comp (measurable_id.sub_const _)).mul hf.measurable).aestronglyMeasurable
          (ae_of_all _ fun t ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, mul_comm B_f]
        exact mul_le_mul_of_nonneg_left (hf_bdd t) (abs_nonneg _)
      rw [heq, integral_const_mul, integral_finsetSum _ fun i _ ↦ hi i]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ hKh_conv_f (X i ω)
    have h_G_sum :
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, G (X i ω) (X j ω) =
          ((n : ℝ) * ((n : ℝ) - 1)) * (n : ℝ)⁻¹ *
              (∑ i : Fin n, kdeLOO K h (fun k ↦ X k ω) i (X i ω)) -
            2 * ((n : ℝ) - 1) * ∑ i : Fin n, fh (X i ω) + (n : ℝ) * ((n : ℝ) - 1) * μ_cross := by
      have h_loo_sum :
          ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, Kh (X i ω - X j ω) =
            ((n : ℝ) - 1) * ∑ i : Fin n, kdeLOO K h (fun k ↦ X k ω) i (X i ω) := by
        have h_i (i : Fin n) :
            ∑ j ∈ Finset.univ.erase i, Kh (X i ω - X j ω) =
              ((n : ℝ) - 1) * kdeLOO K h (fun k ↦ X k ω) i (X i ω) := by
          unfold kdeLOO
          dsimp only [Kh]
          rw [← Finset.mul_sum]
          field_simp [hn1_pos.ne', hh.ne']
        simp_rw [h_i, ← Finset.mul_sum]
      have h_fhi :
          ∑ i : Fin n, ∑ _j ∈ Finset.univ.erase i, fh (X i ω) =
            ((n : ℝ) - 1) * ∑ i : Fin n, fh (X i ω) := by
        have h_i (i : Fin n) :
            ∑ _j ∈ Finset.univ.erase i, fh (X i ω) = ((n : ℝ) - 1) * fh (X i ω) := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin,
            nsmul_eq_mul, Nat.cast_sub hn_pos, Nat.cast_one]
        simp_rw [h_i, ← Finset.mul_sum]
      have h_fhj :
          ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, fh (X j ω) =
            ((n : ℝ) - 1) * ∑ j : Fin n, fh (X j ω) := by
        have h_swap :
            ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, fh (X j ω) =
              ∑ j : Fin n, ∑ _i ∈ Finset.univ.erase j, fh (X j ω) := by
          have h_ind (s : Fin n → Fin n → ℝ) :
              ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, s i j =
                ∑ i : Fin n, ∑ j : Fin n, if i = j then 0 else s i j := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Finset.add_sum_erase Finset.univ (fun j ↦ if i = j then 0 else s i j)
              (Finset.mem_univ i)]
            simp only [ite_true, zero_add]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
            simp [hij]
          rw [h_ind (fun _ j ↦ fh (X j ω)), Finset.sum_comm]
          rw [h_ind (fun j _ ↦ fh (X j ω))]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hij : j = i
          · simp [hij]
          · simp [hij, Ne.symm hij]
        rw [h_swap]
        have h_j (j : Fin n) :
            ∑ _i ∈ Finset.univ.erase j, fh (X j ω) = ((n : ℝ) - 1) * fh (X j ω) := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin,
            nsmul_eq_mul, Nat.cast_sub hn_pos, Nat.cast_one]
        simp_rw [h_j, ← Finset.mul_sum]
      have h_mu :
          ∑ i : Fin n, ∑ _j ∈ Finset.univ.erase i, μ_cross = (n : ℝ) * ((n : ℝ) - 1) * μ_cross := by
        have h_i (i : Fin n) : ∑ _j ∈ Finset.univ.erase i, μ_cross = ((n : ℝ) - 1) * μ_cross := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin,
            nsmul_eq_mul, Nat.cast_sub hn_pos, Nat.cast_one]
        simp_rw [h_i, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        ring
      have h_split_G :
          ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, G (X i ω) (X j ω) =
            (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, Kh (X i ω - X j ω)) -
              (∑ i : Fin n, ∑ _j ∈ Finset.univ.erase i, fh (X i ω)) -
              (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, fh (X j ω)) +
              (∑ i : Fin n, ∑ _j ∈ Finset.univ.erase i, μ_cross) := by
        simp only [G, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [h_split_G, h_loo_sum, h_fhi, h_fhj, h_mu]
      field_simp [hn_ne]
      ring
    unfold kdeCV
    dsimp only [C_n, L_cv, U_cv, g_lin]
    rw [hise_eq, h_cross_eq, h_G_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp [hn_ne, hn1_pos.ne']
    ring
  have hL_mem : MemLp L_cv 2 P := by
    have hsm : Measurable L_cv :=
      (Finset.measurable_sum _ fun i _ ↦ hg_lin_meas.comp (hX_meas i)).const_mul _
    refine (memLp_two_iff_integrable_sq hsm.aestronglyMeasurable).mpr ?_
    let M_L := B_f * I_K1 + B_f + (I_K1 * B_f + ∫ t, f t ^ 2)
    refine (integrable_const ((2 * M_L) ^ 2)).mono'
      (hsm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_sq, ← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    have hle : |∑ i : Fin n, g_lin (X i ω)| ≤ (n : ℝ) * M_L := by
      calc |∑ i : Fin n, g_lin (X i ω)|
          ≤ ∑ i : Fin n, |g_lin (X i ω)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin n, M_L := Finset.sum_le_sum fun i _ ↦ hg_lin_bdd (X i ω)
        _ = (n : ℝ) * M_L := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    dsimp only [L_cv]
    rw [abs_mul, abs_mul, abs_neg, abs_two, abs_of_pos (inv_pos.mpr hn_rpos)]
    calc 2 * (n : ℝ)⁻¹ * |∑ i : Fin n, g_lin (X i ω)|
        ≤ 2 * (n : ℝ)⁻¹ * ((n : ℝ) * M_L) := by gcongr
      _ = 2 * M_L := by field_simp [hn_ne]
  have hL_sq_le :
      ∫ ω, L_cv ω ^ 2 ∂P ≤ 4 * B_f * (∫ t, (fh t - f t) ^ 2) / (n : ℝ) := by
    let Y : Fin n → Ω → ℝ := fun i ω ↦ g_lin (X i ω)
    have hY_meas (i : Fin n) : Measurable (Y i) := hg_lin_meas.comp (hX_meas i)
    have hY_indep : iIndepFun Y P := hX_indep.comp (fun _ ↦ g_lin) (fun _ ↦ hg_lin_meas)
    have hY_mem (i : Fin n) : MemLp (Y i) 2 P := by
      change MemLp (g_lin ∘ X i) 2 P
      rw [← memLp_map_measure_iff hg_lin_meas.aestronglyMeasurable (hX_meas i).aemeasurable,
        hX_law i, memLp_two_iff_integrable_sq hg_lin_meas.aestronglyMeasurable]
      exact (integrable_const _).mono' (hg_lin_meas.pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun u ↦ by
          rw [Real.norm_eq_abs, abs_sq, ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hg_lin_bdd u) 2)
    have hg_int_nu : Integrable g_lin ν :=
      (integrable_const _).mono' hg_lin_meas.aestronglyMeasurable (ae_of_all _ hg_lin_bdd)
    have h_sub_int_nu : Integrable (fun u ↦ fh u - f u) ν := by
      rw [hf.integrable_iff]
      have h1 : Integrable (fun u ↦ f u * fh u) volume := by
        simpa only [mul_comm] using h_fh_f_int
      exact (h1.sub hf2_int).congr
        (ae_of_all _ fun u ↦ by simp only [Pi.sub_apply, smul_eq_mul]; ring)
    have h_mean_g : ∫ u, g_lin u ∂ν = 0 := by
      have heq : (fun u ↦ g_lin u) = fun u ↦ (fh u - f u) - (μ_cross - ∫ t, f t ^ 2) := by
        ext u; rfl
      have h_int_sub : ∫ u, (fh u - f u) ∂ν = μ_cross - ∫ t, f t ^ 2 := by
        rw [hf.integral_mul_eq (fun u ↦ fh u - f u)]
        have hexp : (fun u ↦ (fh u - f u) * f u) = fun u ↦ fh u * f u - f u ^ 2 := by
          ext u; ring
        rw [hexp, integral_sub h_fh_f_int hf2_int]
      rw [heq, integral_sub h_sub_int_nu (integrable_const _), h_int_sub,
        integral_const, smul_eq_mul, probReal_univ, one_mul, sub_self]
    have hY_mean (i : Fin n) : P[Y i] = 0 := by
      change ∫ ω, g_lin (X i ω) ∂P = 0
      rw [← integral_map (hX_meas i).aemeasurable hg_lin_meas.aestronglyMeasurable, hX_law i,
        h_mean_g]
    have h_sq_g : ∫ u, g_lin u ^ 2 ∂ν ≤ B_f * ∫ t, (fh t - f t) ^ 2 := by
      let d_fn : ℝ → ℝ := fun u ↦ fh u - f u
      have hd_meas : Measurable d_fn := hfh_meas.sub hf.measurable
      have hd_bdd (u : ℝ) : |d_fn u| ≤ B_f * I_K1 + B_f :=
        (abs_sub _ _).trans (add_le_add (hfh_bdd u) (hf_bdd u))
      have hd_mem_nu : MemLp d_fn 2 ν :=
        (memLp_two_iff_integrable_sq hd_meas.aestronglyMeasurable).mpr
          ((integrable_const _).mono' (hd_meas.pow_const 2).aestronglyMeasurable
            (ae_of_all _ fun u ↦ by
              rw [Real.norm_eq_abs, abs_sq, ← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hd_bdd u) 2))
      have hd_mean : ∫ u, d_fn u ∂ν = μ_cross - ∫ t, f t ^ 2 := by
        rw [hf.integral_mul_eq d_fn]
        have hexp : (fun u ↦ d_fn u * f u) = fun u ↦ fh u * f u - f u ^ 2 := by
          ext u; dsimp only [d_fn]; ring
        rw [hexp, integral_sub h_fh_f_int hf2_int]
      have hvar_d : Var[d_fn; ν] = (∫ u, d_fn u ^ 2 ∂ν) - (∫ u, d_fn u ∂ν) ^ 2 :=
        variance_eq_sub hd_mem_nu
      have hvar_int : Var[d_fn; ν] = ∫ u, (d_fn u - ∫ v, d_fn v ∂ν) ^ 2 ∂ν :=
        variance_eq_integral hd_meas.aemeasurable
      have hg_eq (u : ℝ) : g_lin u = d_fn u - ∫ v, d_fn v ∂ν := by
        dsimp only [g_lin, d_fn]; rw [hd_mean]
      have hd_sq_int : Integrable (fun t ↦ d_fn t ^ 2) volume := by
        simpa only [d_fn, pow_two, Pi.sub_apply] using (hfh_L2.sub hf_L2).integrable_sq
      have hd_sq_int_f : Integrable (fun t ↦ d_fn t ^ 2 * f t) volume := by
        refine (hd_sq_int.const_mul B_f).mono'
          ((hd_meas.pow_const 2).mul hf.measurable).aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_sq, mul_comm B_f]
        exact mul_le_mul_of_nonneg_left (hf_bdd t) (sq_nonneg _)
      calc ∫ u, g_lin u ^ 2 ∂ν = Var[d_fn; ν] := by
            simp_rw [hg_eq]
            rw [← hvar_int]
        _ ≤ ∫ u, d_fn u ^ 2 ∂ν := by linarith [hvar_d, sq_nonneg (∫ u, d_fn u ∂ν)]
        _ = ∫ u, d_fn u ^ 2 * f u := hf.integral_mul_eq (fun u ↦ d_fn u ^ 2)
        _ ≤ ∫ u, d_fn u ^ 2 * B_f :=
            integral_mono hd_sq_int_f (hd_sq_int.mul_const B_f) fun u ↦
              mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (hf_bdd u)) (sq_nonneg _)
        _ = B_f * ∫ t, (fh t - f t) ^ 2 := by rw [integral_mul_const, mul_comm]
    have hY_sq (i : Fin n) : ∫ ω, Y i ω ^ 2 ∂P = ∫ u, g_lin u ^ 2 ∂ν := by
      rw [← integral_map (hX_meas i).aemeasurable (hg_lin_meas.pow_const 2).aestronglyMeasurable,
        hX_law i]
    have hL_eq : L_cv = fun ω ↦ (-2 * (n : ℝ)⁻¹) * (∑ i : Fin n, Y i) ω := by
      ext ω; simp [L_cv, Y]
    have hS_mem : MemLp (∑ i : Fin n, Y i) 2 P := memLp_finsetSum' _ fun i _ ↦ hY_mem i
    have hvar_sum : Var[∑ i : Fin n, Y i; P] = ∑ i : Fin n, Var[Y i; P] :=
      Ch03.variance_finset_sum_of_indep (fun _ _ _ _ hij ↦ hY_indep.indepFun hij)
        fun i _ ↦ hY_mem i
    have hvar_eq : Var[∑ i : Fin n, Y i; P] = ∫ ω, (∑ i : Fin n, Y i ω) ^ 2 ∂P := by
      rw [variance_eq_sub hS_mem]
      have hmean_sum : P[∑ i : Fin n, Y i] = 0 := by
        simp only [Finset.sum_apply]
        rw [integral_finsetSum _ fun i _ ↦ (hY_mem i).integrable one_le_two]
        simp [hY_mean]
      rw [hmean_sum, zero_pow two_ne_zero, sub_zero]
      simp only [Pi.pow_apply, Finset.sum_apply]
    have hvar_i (i : Fin n) : Var[Y i; P] = ∫ u, g_lin u ^ 2 ∂ν := by
      rw [variance_eq_sub (hY_mem i), hY_mean i, zero_pow two_ne_zero, sub_zero]
      simpa only [Pi.pow_apply] using hY_sq i
    calc ∫ ω, L_cv ω ^ 2 ∂P
        = (-2 * (n : ℝ)⁻¹) ^ 2 * ∫ ω, (∑ i : Fin n, Y i ω) ^ 2 ∂P := by
          have h4 :
              (fun ω ↦ L_cv ω ^ 2) =
                fun ω ↦ (-2 * (n : ℝ)⁻¹) ^ 2 * (∑ i : Fin n, Y i ω) ^ 2 := by
            ext ω; simp [L_cv, Y]; ring
          rw [h4, integral_const_mul]
      _ = (-2 * (n : ℝ)⁻¹) ^ 2 * ∑ i : Fin n, Var[Y i; P] := by rw [← hvar_eq, hvar_sum]
      _ = (-2 * (n : ℝ)⁻¹) ^ 2 * ((n : ℝ) * ∫ u, g_lin u ^ 2 ∂ν) := by
          simp_rw [hvar_i, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      _ = 4 * (∫ u, g_lin u ^ 2 ∂ν) / (n : ℝ) := by field_simp [hn_ne]; ring
      _ ≤ 4 * (B_f * ∫ t, (fh t - f t) ^ 2) / (n : ℝ) := by gcongr
      _ = 4 * B_f * (∫ t, (fh t - f t) ^ 2) / (n : ℝ) := by ring
  obtain ⟨hUstat_int, hUstat_le⟩ :=
    uStat_sq_integral_le X hX_meas hX_law hX_indep hG_meas hG_L2 hG_zero_right hG_zero_left
  have hU_mem : MemLp U_cv 2 P := by
    have hsm : Measurable U_cv :=
      (Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
        hG_meas.comp ((hX_meas i).prodMk (hX_meas j))).const_mul _
    rw [memLp_two_iff_integrable_sq hsm.aestronglyMeasurable]
    have h4 : (fun ω ↦ U_cv ω ^ 2) =
        fun ω ↦ (-2 * ((n : ℝ) * ((n : ℝ) - 1))⁻¹) ^ 2 *
          (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, G (X i ω) (X j ω)) ^ 2 := by
      ext ω; dsimp only [U_cv]; ring
    rw [h4]
    exact hUstat_int.const_mul _
  have hU_sq_le :
      ∫ ω, U_cv ω ^ 2 ∂P ≤
        128 * B_f * R_K / ((n : ℝ) ^ 2 * h) + 384 * I_K1 ^ 2 * B_f ^ 2 / (n : ℝ) ^ 2 := by
    have heq :
        ∫ ω, U_cv ω ^ 2 ∂P =
          (-2 * ((n : ℝ) * ((n : ℝ) - 1))⁻¹) ^ 2 *
            ∫ ω, (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, G (X i ω) (X j ω)) ^ 2 ∂P := by
      have h4 : (fun ω ↦ U_cv ω ^ 2) =
          fun ω ↦ (-2 * ((n : ℝ) * ((n : ℝ) - 1))⁻¹) ^ 2 *
            (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, G (X i ω) (X j ω)) ^ 2 := by
        ext ω; dsimp only [U_cv]; ring
      rw [h4, integral_const_mul]
    have h_inv_le : ((n : ℝ) * ((n : ℝ) - 1))⁻¹ ≤ 2 * (n : ℝ)⁻¹ ^ 2 := by
      have h_half : (n : ℝ) / 2 ≤ (n : ℝ) - 1 := by linarith
      have h1 : (n : ℝ) ^ 2 / 2 ≤ (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
      calc ((n : ℝ) * ((n : ℝ) - 1))⁻¹ ≤ ((n : ℝ) ^ 2 / 2)⁻¹ :=
            inv_anti₀ (by positivity) h1
        _ = 2 * (n : ℝ)⁻¹ ^ 2 := by ring
    have h_coeff_le :
        (-2 * ((n : ℝ) * ((n : ℝ) - 1))⁻¹) ^ 2 * (2 * (n : ℝ) ^ 2) ≤ 32 * (n : ℝ)⁻¹ ^ 2 := by
      calc (-2 * ((n : ℝ) * ((n : ℝ) - 1))⁻¹) ^ 2 * (2 * (n : ℝ) ^ 2)
          = 8 * (n : ℝ) ^ 2 * (((n : ℝ) * ((n : ℝ) - 1))⁻¹) ^ 2 := by ring
        _ ≤ 8 * (n : ℝ) ^ 2 * (2 * (n : ℝ)⁻¹ ^ 2) ^ 2 := by gcongr
        _ = 32 * (n : ℝ)⁻¹ ^ 2 := by field_simp [hn_ne]; ring
    rw [heq]
    calc (-2 * ((n : ℝ) * ((n : ℝ) - 1))⁻¹) ^ 2 *
            ∫ ω, (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, G (X i ω) (X j ω)) ^ 2 ∂P
        ≤ (-2 * ((n : ℝ) * ((n : ℝ) - 1))⁻¹) ^ 2 *
            (2 * (n : ℝ) ^ 2 * ∫ p : ℝ × ℝ, G p.1 p.2 ^ 2 ∂(ν.prod ν)) :=
          mul_le_mul_of_nonneg_left hUstat_le (by positivity)
      _ = ((-2 * ((n : ℝ) * ((n : ℝ) - 1))⁻¹) ^ 2 * (2 * (n : ℝ) ^ 2)) *
            ∫ p : ℝ × ℝ, G p.1 p.2 ^ 2 ∂(ν.prod ν) := by ring
      _ ≤ (32 * (n : ℝ)⁻¹ ^ 2) * (4 * B_f * R_K / h + 12 * I_K1 ^ 2 * B_f ^ 2) := by
          gcongr
      _ = 128 * B_f * R_K / ((n : ℝ) ^ 2 * h) + 384 * I_K1 ^ 2 * B_f ^ 2 / (n : ℝ) ^ 2 := by
          field_simp [hn_ne, hh.ne']
          ring
  have hLU_mem : MemLp (fun ω ↦ L_cv ω + U_cv ω) 2 P := hL_mem.add hU_mem
  have hLU_int :
      Integrable (fun ω ↦ (kdeCV K h (fun i ↦ X i ω) + C_n ω - ise f (f_hat ω)) ^ 2) P := by
    have heq :
        (fun ω ↦ (kdeCV K h (fun i ↦ X i ω) + C_n ω - ise f (f_hat ω)) ^ 2) =
          fun ω ↦ (L_cv ω + U_cv ω) ^ 2 := by
      ext ω; rw [h_cv_decomp ω]
    rw [heq]
    simpa only [pow_two] using hLU_mem.integrable_sq
  refine ⟨hLU_int, ?_⟩
  have hL2_int : Integrable (fun ω ↦ L_cv ω ^ 2) P := by
    simpa only [pow_two] using hL_mem.integrable_sq
  have hU2_int : Integrable (fun ω ↦ U_cv ω ^ 2) P := by
    simpa only [pow_two] using hU_mem.integrable_sq
  have h_sum_sq :
      ∫ ω, (kdeCV K h (fun i ↦ X i ω) + C_n ω - ise f (f_hat ω)) ^ 2 ∂P ≤
        2 * (∫ ω, L_cv ω ^ 2 ∂P) + 2 * ∫ ω, U_cv ω ^ 2 ∂P := by
    have hLU2 : Integrable (fun ω ↦ 2 * L_cv ω ^ 2 + 2 * U_cv ω ^ 2) P :=
      (hL2_int.const_mul 2).add (hU2_int.const_mul 2)
    calc ∫ ω, (kdeCV K h (fun i ↦ X i ω) + C_n ω - ise f (f_hat ω)) ^ 2 ∂P
        = ∫ ω, (L_cv ω + U_cv ω) ^ 2 ∂P := by
          refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
          dsimp only; rw [h_cv_decomp ω]
      _ ≤ ∫ ω, 2 * L_cv ω ^ 2 + 2 * U_cv ω ^ 2 ∂P := by
          refine integral_mono (by simpa only [pow_two] using hLU_mem.integrable_sq) hLU2 fun ω ↦ ?_
          nlinarith [sq_nonneg (L_cv ω - U_cv ω)]
      _ = 2 * (∫ ω, L_cv ω ^ 2 ∂P) + 2 * ∫ ω, U_cv ω ^ 2 ∂P := by
          rw [integral_add (hL2_int.const_mul 2) (hU2_int.const_mul 2),
            integral_const_mul, integral_const_mul]
  set MISE : ℝ := mise P f f_hat
  have hMISE_ge_var : R_K / (2 * (n : ℝ) * h) ≤ MISE :=
    kde_mise_ge_half_var hn_pos hh X hX_meas hX_law hX_indep hf hK_meas hK_int hK_L2 hf_bdd hh_le
  have hMISE_ge_bias : ∫ t, (fh t - f t) ^ 2 ≤ MISE := by
    have hdec := kde_mise_decomp (P := P) hn_pos hh X hX_meas hf_L2 hK_meas hK_L2
    have hmean_eq (x : ℝ) : P[fun ω' ↦ f_hat ω' x] = fh x :=
      (finiteKDE_expectation_eq_conv hn_pos hh X hX_meas hX_law hf hK_meas x
        (finiteKDE_integrable_kernel_nu hh hf hK_meas hK_int hf_bdd)).2
    have h1 : (∫ x, (P[fun ω' ↦ f_hat ω' x] - f x) ^ 2) = ∫ t, (fh t - f t) ^ 2 := by
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only [f_hat]; rw [hmean_eq x]
    have hv_nn : 0 ≤ ∫ x, Var[fun ω' ↦ f_hat ω' x; P] :=
      integral_nonneg fun _ ↦ variance_nonneg _ _
    linarith [hdec, h1, hv_nn]
  have hMISE_nn : 0 ≤ MISE := (by positivity : 0 ≤ R_K / (2 * (n : ℝ) * h)).trans hMISE_ge_var
  have hBias_var_le : (∫ t, (fh t - f t) ^ 2) * (R_K / (2 * (n : ℝ) * h)) ≤ MISE ^ 2 := by
    rw [sq]
    exact mul_le_mul hMISE_ge_bias hMISE_ge_var (by positivity) hMISE_nn
  have hVar_sq_le : (R_K / (2 * (n : ℝ) * h)) ^ 2 ≤ MISE ^ 2 :=
    pow_le_pow_left₀ (by positivity) hMISE_ge_var 2
  have hRK_ne : R_K ≠ 0 := hK_L2_pos.ne'
  have hB_div_n_le : (∫ t, (fh t - f t) ^ 2) / (n : ℝ) ≤ (2 * h / R_K) * MISE ^ 2 := by
    calc (∫ t, (fh t - f t) ^ 2) / (n : ℝ)
        = (2 * h / R_K) * ((∫ t, (fh t - f t) ^ 2) * (R_K / (2 * (n : ℝ) * h))) := by
          field_simp [hRK_ne, hn_ne, hh.ne']
      _ ≤ (2 * h / R_K) * MISE ^ 2 := by gcongr
  have hn_inv2_le : (n : ℝ)⁻¹ ^ 2 ≤ (4 * h ^ 2 / R_K ^ 2) * MISE ^ 2 := by
    calc (n : ℝ)⁻¹ ^ 2
        = (4 * h ^ 2 / R_K ^ 2) * (R_K / (2 * (n : ℝ) * h)) ^ 2 := by
          field_simp [hRK_ne, hn_ne, hh.ne']
          ring
      _ ≤ (4 * h ^ 2 / R_K ^ 2) * MISE ^ 2 := by gcongr
  have hh2_le : h ^ 2 ≤ h₀ * h := by
    rw [sq]; exact mul_le_mul_of_nonneg_right hh_le hh.le
  have hL_fin : 2 * ∫ ω, L_cv ω ^ 2 ∂P ≤ (16 * B_f / R_K) * h * MISE ^ 2 := by
    calc 2 * ∫ ω, L_cv ω ^ 2 ∂P
        ≤ 2 * (4 * B_f * (∫ t, (fh t - f t) ^ 2) / (n : ℝ)) := by gcongr
      _ = 8 * B_f * ((∫ t, (fh t - f t) ^ 2) / (n : ℝ)) := by ring
      _ ≤ 8 * B_f * ((2 * h / R_K) * MISE ^ 2) := by gcongr
      _ = (16 * B_f / R_K) * h * MISE ^ 2 := by ring
  have hU_fin :
      2 * ∫ ω, U_cv ω ^ 2 ∂P ≤
        (1024 * B_f / R_K + 3072 * I_K1 ^ 2 * B_f ^ 2 * h₀ / R_K ^ 2) * h * MISE ^ 2 := by
    calc 2 * ∫ ω, U_cv ω ^ 2 ∂P
        ≤ 2 * (128 * B_f * R_K / ((n : ℝ) ^ 2 * h) + 384 * I_K1 ^ 2 * B_f ^ 2 / (n : ℝ) ^ 2) := by
          gcongr
      _ = (256 * B_f * R_K / h + 768 * I_K1 ^ 2 * B_f ^ 2) * (n : ℝ)⁻¹ ^ 2 := by ring
      _ ≤ (256 * B_f * R_K / h + 768 * I_K1 ^ 2 * B_f ^ 2) *
            ((4 * h ^ 2 / R_K ^ 2) * MISE ^ 2) := by gcongr
      _ = (1024 * B_f / R_K) * h * MISE ^ 2 +
            (3072 * I_K1 ^ 2 * B_f ^ 2 / R_K ^ 2) * h ^ 2 * MISE ^ 2 := by
          field_simp [hRK_ne, hh.ne']; ring
      _ ≤ (1024 * B_f / R_K) * h * MISE ^ 2 +
            (3072 * I_K1 ^ 2 * B_f ^ 2 / R_K ^ 2) * (h₀ * h) * MISE ^ 2 := by gcongr
      _ = (1024 * B_f / R_K + 3072 * I_K1 ^ 2 * B_f ^ 2 * h₀ / R_K ^ 2) * h * MISE ^ 2 := by
          ring
  calc ∫ ω, (kdeCV K h (fun i ↦ X i ω) + C_n ω - ise f (f_hat ω)) ^ 2 ∂P
      ≤ 2 * (∫ ω, L_cv ω ^ 2 ∂P) + 2 * ∫ ω, U_cv ω ^ 2 ∂P := h_sum_sq
    _ ≤ (16 * B_f / R_K) * h * MISE ^ 2 +
          (1024 * B_f / R_K + 3072 * I_K1 ^ 2 * B_f ^ 2 * h₀ / R_K ^ 2) * h * MISE ^ 2 :=
        add_le_add hL_fin hU_fin
    _ = C₂ * h * MISE ^ 2 := by dsimp only [C₂]; ring

/-- **Stone's Asymptotic Optimality Theorem for KDE Cross-Validation**
(Wasserman, Theorem 20.16):
Let `X : ℕ → Ω → ℝ` be i.i.d. draws from a bounded density `f`, `K ∈ L¹ ∩ L²` a symmetric
measurable kernel with `0 < R(K)`, and `H : ℕ → Finset ℝ` a finite positive bandwidth grid
with `sup_{h ∈ H n} h → 0` and `∑_{h ∈ H n} (h + n⁻¹) → 0`. Then any empirical CV minimizer
`h_cv n ω ∈ H n` of `kdeCV` achieves asymptotic oracle optimality:
`ISE(f̂_{n, h_cv}, f) / inf_{h ∈ H n} ISE(f̂_{n, h}, f) → 1` in probability. -/
theorem stone_kde_cv_optimality {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ν : Measure ℝ} {f K : ℝ → ℝ} {X : ℕ → Ω → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hX_law : ∀ i, P.map (X i) = ν)
    (hX_indep : iIndepFun X P) (hf : TauCeti.HasDensity ν volume f)
    (hK_symm : ∀ u, K (-u) = K u) (hK_meas : Measurable K)
    (hK_int : Integrable K volume) (hK_L2 : Integrable (fun u ↦ K u ^ 2) volume)
    (hK_L2_pos : 0 < kernelL2NormSq K) {B_f : ℝ} (hf_bdd : ∀ u, |f u| ≤ B_f)
    (H : ℕ → Finset ℝ) (hH : ∀ n, (H n).Nonempty) (hH_pos : ∀ n, ∀ h ∈ H n, 0 < h)
    (hH_sup : Tendsto (fun n ↦ (H n).sup' (hH n) id) Filter.atTop (𝓝 0))
    (hH_sum : Tendsto (fun n ↦ ∑ h ∈ H n, (h + (n : ℝ)⁻¹)) Filter.atTop (𝓝 0))
    (h_cv : ℕ → Ω → ℝ) (hcv_mem : ∀ n ω, h_cv n ω ∈ H n)
    (hcv_min : ∀ n ω, ∀ h ∈ H n,
      kdeCV K (h_cv n ω) (fun i : Fin n ↦ X i ω) ≤ kdeCV K h (fun i : Fin n ↦ X i ω)) :
    let ISE : ℕ → Ω → ℝ → ℝ := fun n ω h ↦
      ise f (fun t ↦ TauCeti.finiteKernelDensityEstimator K h (fun i : Fin n ↦ X i ω) t)
    ∀ η > 0, Tendsto
      (fun n ↦ P.real {ω | η < |ISE n ω (h_cv n ω) / (H n).inf' (hH n) (ISE n ω) - 1|})
      Filter.atTop (𝓝 0) := by
  intro ISE η hη
  have hprob_nu : IsProbabilityMeasure ν := by
    have hmap : IsProbabilityMeasure (P.map (X 0)) := inferInstance
    rwa [hX_law 0] at hmap
  have hB0 : 0 ≤ B_f := le_trans (abs_nonneg _) (hf_bdd 0)
  set I_K1 : ℝ := ∫ z, |K z|
  set R_K : ℝ := kernelL2NormSq K
  set h₀ : ℝ := R_K / (2 * (I_K1 ^ 2 * (∫ x, f x ^ 2) + 1))
  have h0_pos : 0 < h₀ := by
    have hden_pos : 0 < 2 * (I_K1 ^ 2 * (∫ x, f x ^ 2) + 1) := by
      have hc_nn : 0 ≤ I_K1 ^ 2 * ∫ x, f x ^ 2 :=
        mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)
      exact mul_pos two_pos (by linarith [hc_nn])
    exact div_pos hK_L2_pos hden_pos
  set C₁ : ℝ := 120 * B_f * I_K1 ^ 2 / R_K + 336 * I_K1 ^ 4 * B_f ^ 2 * h₀ / R_K ^ 2
  set C₂ : ℝ := 1040 * B_f / R_K + 3072 * I_K1 ^ 2 * B_f ^ 2 * h₀ / R_K ^ 2
  have hC1_nn : 0 ≤ C₁ := by positivity
  have hC2_nn : 0 ≤ C₂ := by positivity
  let Jhat : ℕ → Ω → ℝ → ℝ := fun n ω h ↦ kdeCV K h (fun i : Fin n ↦ X i ω)
  let MISE : ℕ → ℝ → ℝ := fun n h ↦
    mise P f (fun ω t ↦ TauCeti.finiteKernelDensityEstimator K h (fun i : Fin n ↦ X i ω) t)
  let C_n : ℕ → Ω → ℝ := fun n ω ↦
    2 * (n : ℝ)⁻¹ * ∑ i : Fin n, f (X i ω) - ∫ t, f t ^ 2
  have h_ev : ∀ᶠ n in Filter.atTop, 2 ≤ n ∧ ∀ h ∈ H n, h ≤ h₀ := by
    have h_sup_le : ∀ᶠ n in Filter.atTop, (H n).sup' (hH n) id ≤ h₀ :=
      (tendsto_order.1 hH_sup).2 h₀ h0_pos |>.mono fun n hn ↦ hn.le
    filter_upwards [eventually_ge_atTop 2, h_sup_le] with n hn2 hsup_n
    exact ⟨hn2, fun h hh ↦ (Finset.le_sup' id hh).trans hsup_n⟩
  have hMISE_pos : ∀ᶠ n in Filter.atTop, ∀ h ∈ H n, 0 < MISE n h := by
    filter_upwards [h_ev] with n ⟨hn2, hh_le_n⟩ h hh_mem
    have hn : 0 < n := by omega
    have hh : 0 < h := hH_pos n h hh_mem
    have hge := kde_mise_ge_half_var hn hh (fun i : Fin n ↦ X i) (fun i ↦ hX_meas i)
      (fun i ↦ hX_law i) (hX_indep.precomp Fin.val_injective) hf hK_meas hK_int hK_L2
      hf_bdd (hh_le_n h hh_mem)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    exact lt_of_lt_of_le (div_pos hK_L2_pos (by positivity)) hge
  have h_sum_h : Tendsto (fun n ↦ ∑ h ∈ H n, h) Filter.atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hH_sum
      (Eventually.of_forall fun n ↦ Finset.sum_nonneg fun h hh ↦ (hH_pos n h hh).le)
      (Eventually.of_forall fun n ↦ Finset.sum_le_sum fun h _ ↦
        le_add_of_nonneg_right (inv_nonneg.mpr (Nat.cast_nonneg n)))
  have hJ_unif :
      ∀ ε > 0, Tendsto
        (fun n ↦ P.real {ω | ∃ h ∈ H n, ε * MISE n h < |Jhat n ω h + C_n n ω - ISE n ω h|})
        Filter.atTop (𝓝 0) := by
    intro ε hε
    have h_ub :
        ∀ᶠ n in Filter.atTop,
          P.real {ω | ∃ h ∈ H n, ε * MISE n h < |Jhat n ω h + C_n n ω - ISE n ω h|} ≤
            (C₂ / ε ^ 2) * ∑ h ∈ H n, h := by
      filter_upwards [h_ev, hMISE_pos] with n ⟨hn2, hh_le_n⟩ hMISE_n
      have hn1 : 1 < n := by omega
      have hsub :
          {ω | ∃ h ∈ H n, ε * MISE n h < |Jhat n ω h + C_n n ω - ISE n ω h|} ⊆
            ⋃ h ∈ H n, {ω | ε * MISE n h ≤ |Jhat n ω h + C_n n ω - ISE n ω h|} := by
        intro ω ⟨h, hh, hlt⟩
        exact Set.mem_biUnion hh hlt.le
      have hterm (h : ℝ) (hh_mem : h ∈ H n) :
          P.real {ω | ε * MISE n h ≤ |Jhat n ω h + C_n n ω - ISE n ω h|} ≤ C₂ * h / ε ^ 2 := by
        have hh : 0 < h := hH_pos n h hh_mem
        have hl2 := kde_cv_sub_ise_l2_bound hn1 hh (fun i : Fin n ↦ X i) (fun i ↦ hX_meas i)
          (fun i ↦ hX_law i) (hX_indep.precomp Fin.val_injective) hf hK_symm hK_meas hK_int
          hK_L2 hK_L2_pos hf_bdd (hh_le_n h hh_mem)
        have hm_pos : 0 < MISE n h := hMISE_n h hh_mem
        have hcheb := Ch04.chebyshev_second_moment (μ := P)
          (Y := fun ω ↦ |Jhat n ω h + C_n n ω - ISE n ω h|)
          (by simpa only [sq_abs] using hl2.1) (mul_pos hε hm_pos)
        have hreal :
            P.real {ω | ε * MISE n h ≤ |Jhat n ω h + C_n n ω - ISE n ω h|} ≤
              (∫ ω, (Jhat n ω h + C_n n ω - ISE n ω h) ^ 2 ∂P) / (ε * MISE n h) ^ 2 := by
          have h1 := ENNReal.toReal_le_of_le_ofReal
            (div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _)) hcheb
          simpa only [Measure.real, sq_abs] using h1
        calc P.real {ω | ε * MISE n h ≤ |Jhat n ω h + C_n n ω - ISE n ω h|}
            ≤ (∫ ω, (Jhat n ω h + C_n n ω - ISE n ω h) ^ 2 ∂P) / (ε * MISE n h) ^ 2 := hreal
          _ ≤ (C₂ * h * MISE n h ^ 2) / (ε * MISE n h) ^ 2 :=
              div_le_div_of_nonneg_right hl2.2 (sq_nonneg _)
          _ = C₂ * h / ε ^ 2 := by field_simp [hm_pos.ne', hε.ne']
      calc P.real {ω | ∃ h ∈ H n, ε * MISE n h < |Jhat n ω h + C_n n ω - ISE n ω h|}
          ≤ P.real (⋃ h ∈ H n, {ω | ε * MISE n h ≤ |Jhat n ω h + C_n n ω - ISE n ω h|}) :=
            measureReal_mono hsub (measure_ne_top P _)
        _ ≤ ∑ h ∈ H n, P.real {ω | ε * MISE n h ≤ |Jhat n ω h + C_n n ω - ISE n ω h|} :=
            measureReal_biUnion_finset_le _ _
        _ ≤ ∑ h ∈ H n, C₂ * h / ε ^ 2 := Finset.sum_le_sum fun h hh ↦ hterm h hh
        _ = (C₂ / ε ^ 2) * ∑ h ∈ H n, h := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun h _ ↦ ?_
            ring
    have hrhs : Tendsto (fun n ↦ (C₂ / ε ^ 2) * ∑ h ∈ H n, h) Filter.atTop (𝓝 0) := by
      simpa using h_sum_h.const_mul (C₂ / ε ^ 2)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) h_ub
  have hI_unif :
      ∀ δ > 0, Tendsto
        (fun n ↦ P.real {ω | ∃ h ∈ H n, δ * MISE n h < |ISE n ω h - MISE n h|})
        Filter.atTop (𝓝 0) := by
    intro δ hδ
    have h_ub :
        ∀ᶠ n in Filter.atTop,
          P.real {ω | ∃ h ∈ H n, δ * MISE n h < |ISE n ω h - MISE n h|} ≤
            (C₁ / δ ^ 2) * ∑ h ∈ H n, (h + (n : ℝ)⁻¹) := by
      filter_upwards [h_ev, hMISE_pos] with n ⟨hn2, hh_le_n⟩ hMISE_n
      have hn : 0 < n := by omega
      have hsub :
          {ω | ∃ h ∈ H n, δ * MISE n h < |ISE n ω h - MISE n h|} ⊆
            ⋃ h ∈ H n, {ω | δ * MISE n h ≤ |ISE n ω h - MISE n h|} := by
        intro ω ⟨h, hh, hlt⟩
        exact Set.mem_biUnion hh hlt.le
      have hterm (h : ℝ) (hh_mem : h ∈ H n) :
          P.real {ω | δ * MISE n h ≤ |ISE n ω h - MISE n h|} ≤
            C₁ * (h + (n : ℝ)⁻¹) / δ ^ 2 := by
        have hh : 0 < h := hH_pos n h hh_mem
        have hl2 := kde_ise_sub_mise_l2_bound hn hh (fun i : Fin n ↦ X i) (fun i ↦ hX_meas i)
          (fun i ↦ hX_law i) (hX_indep.precomp Fin.val_injective) hf hK_meas hK_int hK_L2
          hK_L2_pos hf_bdd (hh_le_n h hh_mem)
        have hm_pos : 0 < MISE n h := hMISE_n h hh_mem
        have hcheb := Ch04.chebyshev_second_moment (μ := P)
          (Y := fun ω ↦ |ISE n ω h - MISE n h|)
          (by simpa only [sq_abs] using hl2.1) (mul_pos hδ hm_pos)
        have hreal :
            P.real {ω | δ * MISE n h ≤ |ISE n ω h - MISE n h|} ≤
              (∫ ω, (ISE n ω h - MISE n h) ^ 2 ∂P) / (δ * MISE n h) ^ 2 := by
          have h1 := ENNReal.toReal_le_of_le_ofReal
            (div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _)) hcheb
          simpa only [Measure.real, sq_abs] using h1
        calc P.real {ω | δ * MISE n h ≤ |ISE n ω h - MISE n h|}
            ≤ (∫ ω, (ISE n ω h - MISE n h) ^ 2 ∂P) / (δ * MISE n h) ^ 2 := hreal
          _ ≤ (C₁ * (h + (n : ℝ)⁻¹) * MISE n h ^ 2) / (δ * MISE n h) ^ 2 :=
              div_le_div_of_nonneg_right hl2.2 (sq_nonneg _)
          _ = C₁ * (h + (n : ℝ)⁻¹) / δ ^ 2 := by field_simp [hm_pos.ne', hδ.ne']
      calc P.real {ω | ∃ h ∈ H n, δ * MISE n h < |ISE n ω h - MISE n h|}
          ≤ P.real (⋃ h ∈ H n, {ω | δ * MISE n h ≤ |ISE n ω h - MISE n h|}) :=
            measureReal_mono hsub (measure_ne_top P _)
        _ ≤ ∑ h ∈ H n, P.real {ω | δ * MISE n h ≤ |ISE n ω h - MISE n h|} :=
            measureReal_biUnion_finset_le _ _
        _ ≤ ∑ h ∈ H n, C₁ * (h + (n : ℝ)⁻¹) / δ ^ 2 :=
            Finset.sum_le_sum fun h hh ↦ hterm h hh
        _ = (C₁ / δ ^ 2) * ∑ h ∈ H n, (h + (n : ℝ)⁻¹) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun h _ ↦ ?_
            ring
    have hrhs : Tendsto (fun n ↦ (C₁ / δ ^ 2) * ∑ h ∈ H n, (h + (n : ℝ)⁻¹)) Filter.atTop (𝓝 0) := by
      simpa using hH_sum.const_mul (C₁ / δ ^ 2)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) h_ub
  exact stone_cv_optimality_shift H hH Jhat ISE MISE C_n h_cv hcv_mem hcv_min hMISE_pos
    hJ_unif hI_unif η hη

/-- Concrete dyadic geometric bandwidth grid on `[n^{-1+δ}, n^{-δ}]` of size `O(log n)` for
Stone's theorem (Wasserman, Theorem 20.16). -/
noncomputable def stoneGeometricGrid (δ : ℝ) (n : ℕ) : Finset ℝ :=
  let m_n : ℝ := max (n : ℝ) 2
  let K_n : ℕ := Nat.floor ((1 - 2 * δ) * Real.log m_n / Real.log 2)
  (Finset.range (K_n + 1)).image (fun k : ℕ ↦ m_n ^ (-δ) * (1 / 2 : ℝ) ^ k)

/-- **Stone's Asymptotic Optimality on the Concrete `O(log n)` Dyadic Grid**
(Wasserman, Theorem 20.16):
For any `δ ∈ (0, 1/2)`, the concrete grid `H n := stoneGeometricGrid δ n` satisfies:
1. `(H n).Nonempty` for all `n`, and `h > 0` for every `h ∈ H n`.
2. For `2 ≤ n`, every `h ∈ H n` lies in `[n^{-1+δ}, n^{-δ}]` and `(H n).card ≤ O(log n)`.
3. `sup_{h ∈ H n} h → 0` and `∑_{h ∈ H n} (h + n⁻¹) → 0`.
4. Every empirical CV minimizer `h_cv n ω ∈ H n` of `kdeCV` exists and achieves asymptotic
   oracle optimality: `ISE(f̂_{n,h_cv}, f) / inf_{h ∈ H n} ISE(f̂_{n,h}, f) → 1` in probability. -/
theorem stone_kde_cv_optimality_geometric_grid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ν : Measure ℝ} {f K : ℝ → ℝ} {X : ℕ → Ω → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hX_law : ∀ i, P.map (X i) = ν)
    (hX_indep : iIndepFun X P) (hf : TauCeti.HasDensity ν volume f)
    (hK_symm : ∀ u, K (-u) = K u) (hK_meas : Measurable K)
    (hK_int : Integrable K volume) (hK_L2 : Integrable (fun u ↦ K u ^ 2) volume)
    (hK_L2_pos : 0 < kernelL2NormSq K) {B_f : ℝ} (hf_bdd : ∀ u, |f u| ≤ B_f)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    let H : ℕ → Finset ℝ := stoneGeometricGrid δ
    ∃ hH : ∀ n, (H n).Nonempty,
      (∀ n, ∀ h ∈ H n, 0 < h) ∧
      (∀ n ≥ 2, ∀ h ∈ H n, h ∈ Set.Icc ((n : ℝ) ^ (-1 + δ)) ((n : ℝ) ^ (-δ))) ∧
      Tendsto (fun n ↦ (H n).sup' (hH n) id) Filter.atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ∑ h ∈ H n, (h + (n : ℝ)⁻¹)) Filter.atTop (𝓝 0) ∧
      (∀ n ω, ∃ h_min ∈ H n, ∀ h ∈ H n,
        kdeCV K h_min (fun i : Fin n ↦ X i ω) ≤ kdeCV K h (fun i : Fin n ↦ X i ω)) ∧
      (∀ (h_cv : ℕ → Ω → ℝ),
        (∀ n ω, h_cv n ω ∈ H n) →
        (∀ n ω, ∀ h ∈ H n,
          kdeCV K (h_cv n ω) (fun i : Fin n ↦ X i ω) ≤ kdeCV K h (fun i : Fin n ↦ X i ω)) →
        let ISE : ℕ → Ω → ℝ → ℝ := fun n ω h ↦
          ise f (fun t ↦ TauCeti.finiteKernelDensityEstimator K h (fun i : Fin n ↦ X i ω) t)
        ∀ η > 0, Tendsto
          (fun n ↦ P.real {ω | η < |ISE n ω (h_cv n ω) / (H n).inf' (hH n) (ISE n ω) - 1|})
          Filter.atTop (𝓝 0)) := by
  intro H
  have h12δ_pos : 0 < 1 - 2 * δ := by linarith [hδ.2]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hm_ge2 (n : ℕ) : (2 : ℝ) ≤ max (n : ℝ) 2 := le_max_right _ _
  have hm_pos (n : ℕ) : 0 < max (n : ℝ) 2 := lt_of_lt_of_le two_pos (hm_ge2 n)
  have hH : ∀ n, (H n).Nonempty := by
    intro n
    refine Finset.Nonempty.image ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩ _
  have hH_pos : ∀ n, ∀ h ∈ H n, 0 < h := by
    intro n h hh
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hh
    exact mul_pos (Real.rpow_pos_of_pos (hm_pos n) _) (pow_pos (by norm_num) _)
  have hH_icc : ∀ n ≥ 2, ∀ h ∈ H n, h ∈ Set.Icc ((n : ℝ) ^ (-1 + δ)) ((n : ℝ) ^ (-δ)) := by
    intro n hn2 h hh
    have hm_eq : max (n : ℝ) 2 = (n : ℝ) := max_eq_left (by exact_mod_cast hn2)
    have hn_pos : (0 : ℝ) < n := lt_of_lt_of_le two_pos (by exact_mod_cast hn2)
    have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    obtain ⟨k, hk_mem, rfl⟩ := Finset.mem_image.mp hh
    rw [hm_eq] at hk_mem ⊢
    have hk_le : (k : ℝ) ≤ (1 - 2 * δ) * Real.log (n : ℝ) / Real.log 2 := by
      have hk_nat : k ≤ Nat.floor ((1 - 2 * δ) * Real.log (n : ℝ) / Real.log 2) :=
        Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem)
      exact (Nat.cast_le.mpr hk_nat).trans (Nat.floor_le (by positivity))
    have hpow_hi : (n : ℝ) ^ (-δ) * (1 / 2 : ℝ) ^ k ≤ (n : ℝ) ^ (-δ) := by
      have hhalf : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      exact mul_le_of_le_one_right (Real.rpow_pos_of_pos hn_pos _).le hhalf
    have hpow_lo : (n : ℝ) ^ (-1 + δ) ≤ (n : ℝ) ^ (-δ) * (1 / 2 : ℝ) ^ k := by
      have hk_log : (k : ℝ) * Real.log 2 ≤ (1 - 2 * δ) * Real.log (n : ℝ) :=
        (le_div_iff₀ hlog2_pos).mp hk_le
      have h2k_le : (2 : ℝ) ^ k ≤ (n : ℝ) ^ (1 - 2 * δ) := by
        have h2k_exp : (2 : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log 2) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos two_pos, mul_comm]
        have hrpow_exp : (n : ℝ) ^ (1 - 2 * δ) = Real.exp ((1 - 2 * δ) * Real.log (n : ℝ)) := by
          rw [Real.rpow_def_of_pos hn_pos, mul_comm]
        rw [h2k_exp, hrpow_exp]
        exact Real.exp_le_exp.mpr hk_log
      have hhalf_ge : (n : ℝ) ^ (-(1 - 2 * δ)) ≤ (1 / 2 : ℝ) ^ k := by
        rw [Real.rpow_neg hn_pos.le, one_div, inv_pow]
        exact inv_anti₀ (pow_pos two_pos _) h2k_le
      have hadd : (n : ℝ) ^ (-1 + δ) = (n : ℝ) ^ (-δ) * (n : ℝ) ^ (-(1 - 2 * δ)) := by
        rw [← Real.rpow_add hn_pos]
        congr 1
        ring
      rw [hadd]
      exact mul_le_mul_of_nonneg_left hhalf_ge (Real.rpow_pos_of_pos hn_pos _).le
    exact ⟨hpow_lo, hpow_hi⟩
  have hsup_eq (n : ℕ) : (H n).sup' (hH n) id = (max (n : ℝ) 2) ^ (-δ) := by
    apply le_antisymm
    · refine Finset.sup'_le (hH n) id fun h hh ↦ ?_
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hh
      exact mul_le_of_le_one_right (Real.rpow_pos_of_pos (hm_pos n) _).le
        (pow_le_one₀ (by norm_num) (by norm_num))
    · have h0_mem : (max (n : ℝ) 2) ^ (-δ) ∈ H n := by
        refine Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _), by simp⟩
      exact Finset.le_sup' id h0_mem
  have hm_top : Tendsto (fun n : ℕ ↦ max (n : ℝ) 2) Filter.atTop Filter.atTop :=
    tendsto_atTop_mono (fun n : ℕ ↦ le_max_left (n : ℝ) 2) tendsto_natCast_atTop_atTop
  have hpow_neg_tend :
      Tendsto (fun n : ℕ ↦ (max (n : ℝ) 2) ^ (-δ)) Filter.atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hδ.1).comp hm_top
  have hH_sup : Tendsto (fun n ↦ (H n).sup' (hH n) id) Filter.atTop (𝓝 0) := by
    simp_rw [hsup_eq]
    exact hpow_neg_tend
  have hsum_half_le (M : ℕ) : ∑ k ∈ Finset.range M, (1 / 2 : ℝ) ^ k ≤ 2 := by
    have h_ind : ∀ m : ℕ, ∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ k = 2 - 2 * (1 / 2 : ℝ) ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih, pow_succ]
        ring
    rw [h_ind M]
    linarith [pow_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) M]
  have h_sum_h_tend : Tendsto (fun n ↦ ∑ h ∈ H n, h) Filter.atTop (𝓝 0) := by
    have h_ub (n : ℕ) : ∑ h ∈ H n, h ≤ 2 * (max (n : ℝ) 2) ^ (-δ) := by
      have hinj :
          Set.InjOn (fun k : ℕ ↦ (max (n : ℝ) 2) ^ (-δ) * (1 / 2 : ℝ) ^ k)
            ↑(Finset.range
              (Nat.floor ((1 - 2 * δ) * Real.log (max (n : ℝ) 2) / Real.log 2) + 1)) := by
        intro k₁ _ k₂ _ heq
        have h1 : (1 / 2 : ℝ) ^ k₁ = (1 / 2 : ℝ) ^ k₂ :=
          mul_left_cancel₀ (Real.rpow_pos_of_pos (hm_pos n) _).ne' heq
        have h2 : (2 : ℝ) ^ k₁ = (2 : ℝ) ^ k₂ := by
          have hinv := congrArg (·⁻¹) h1
          simpa only [one_div, inv_pow, inv_inv] using hinv
        have h2_nat : (2 : ℕ) ^ k₁ = (2 : ℕ) ^ k₂ := by exact_mod_cast h2
        exact Nat.pow_right_injective (by norm_num) h2_nat
      dsimp only [H, stoneGeometricGrid]
      rw [Finset.sum_image hinj, ← Finset.mul_sum]
      calc (max (n : ℝ) 2) ^ (-δ) *
              ∑ k ∈ Finset.range (Nat.floor ((1 - 2 * δ) * Real.log (max (n : ℝ) 2) /
                Real.log 2) + 1), (1 / 2 : ℝ) ^ k
          ≤ (max (n : ℝ) 2) ^ (-δ) * 2 :=
            mul_le_mul_of_nonneg_left (hsum_half_le _) (Real.rpow_pos_of_pos (hm_pos n) _).le
        _ = 2 * (max (n : ℝ) 2) ^ (-δ) := by ring
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hpow_neg_tend.const_mul 2)
      (Eventually.of_forall fun n ↦ Finset.sum_nonneg fun h hh ↦ (hH_pos n h hh).le)
      (Eventually.of_forall h_ub)
  have hlog_div_tend : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) Filter.atTop (𝓝 0) := by
    have h0 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    simp only [pow_one] at h0
    have hcomp := h0.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    refine hcomp.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    simp only [Function.comp_apply, Real.exp_neg, Real.exp_log hn_pos, div_eq_mul_inv]
  have h_sum_inv_tend : Tendsto (fun n ↦ ∑ _h ∈ H n, (n : ℝ)⁻¹) Filter.atTop (𝓝 0) := by
    have h_ub :
        ∀ᶠ n in Filter.atTop,
          ∑ _h ∈ H n, (n : ℝ)⁻¹ ≤
            ((1 - 2 * δ) / Real.log 2) * (Real.log (n : ℝ) / (n : ℝ)) + (n : ℝ)⁻¹ := by
      filter_upwards [eventually_ge_atTop 2] with n hn2
      have hm_eq : max (n : ℝ) 2 = (n : ℝ) := max_eq_left (by exact_mod_cast hn2)
      have hn_pos : (0 : ℝ) < n := lt_of_lt_of_le two_pos (by exact_mod_cast hn2)
      have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
      have hcard_le :
          ((H n).card : ℝ) ≤ (1 - 2 * δ) * Real.log (n : ℝ) / Real.log 2 + 1 := by
        have h1 : (H n).card ≤
            Nat.floor ((1 - 2 * δ) * Real.log (max (n : ℝ) 2) / Real.log 2) + 1 := by
          dsimp only [H, stoneGeometricGrid]
          exact Finset.card_image_le.trans (by rw [Finset.card_range])
        have h2 : ((H n).card : ℝ) ≤
            (Nat.floor ((1 - 2 * δ) * Real.log (max (n : ℝ) 2) / Real.log 2) : ℝ) + 1 := by
          exact_mod_cast h1
        rw [hm_eq] at h2
        have h3 : (Nat.floor ((1 - 2 * δ) * Real.log (n : ℝ) / Real.log 2) : ℝ) ≤
            (1 - 2 * δ) * Real.log (n : ℝ) / Real.log 2 :=
          Nat.floor_le (by positivity)
        linarith
      calc ∑ _h ∈ H n, (n : ℝ)⁻¹ = ((H n).card : ℝ) * (n : ℝ)⁻¹ := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((1 - 2 * δ) * Real.log (n : ℝ) / Real.log 2 + 1) * (n : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_right hcard_le (inv_nonneg.mpr hn_pos.le)
        _ = ((1 - 2 * δ) / Real.log 2) * (Real.log (n : ℝ) / (n : ℝ)) + (n : ℝ)⁻¹ := by ring
    have hrhs :
        Tendsto (fun n : ℕ ↦ ((1 - 2 * δ) / Real.log 2) * (Real.log (n : ℝ) / (n : ℝ)) + (n : ℝ)⁻¹)
          Filter.atTop (𝓝 0) := by
      have h1 := hlog_div_tend.const_mul ((1 - 2 * δ) / Real.log 2)
      have h2 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) Filter.atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      simpa using h1.add h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
      (Eventually.of_forall fun n ↦ Finset.sum_nonneg fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg n))
      h_ub
  have hH_sum : Tendsto (fun n ↦ ∑ h ∈ H n, (h + (n : ℝ)⁻¹)) Filter.atTop (𝓝 0) := by
    have heq :
        (fun n ↦ ∑ h ∈ H n, (h + (n : ℝ)⁻¹)) =
          fun n ↦ (∑ h ∈ H n, h) + ∑ _h ∈ H n, (n : ℝ)⁻¹ := by
      ext n; exact Finset.sum_add_distrib
    rw [heq]
    simpa using h_sum_h_tend.add h_sum_inv_tend
  have h_min (n : ℕ) (ω : Ω) :
      ∃ h_min ∈ H n, ∀ h ∈ H n,
        kdeCV K h_min (fun i : Fin n ↦ X i ω) ≤ kdeCV K h (fun i : Fin n ↦ X i ω) :=
    (H n).exists_min_image (fun h ↦ kdeCV K h (fun i : Fin n ↦ X i ω)) (hH n)
  refine ⟨hH, hH_pos, hH_icc, hH_sup, hH_sum, h_min, ?_⟩
  intro h_cv hcv_mem hcv_min
  exact stone_kde_cv_optimality hX_meas hX_law hX_indep hf hK_symm hK_meas hK_int hK_L2
    hK_L2_pos hf_bdd H hH hH_pos hH_sup hH_sum h_cv hcv_mem hcv_min

end KDEMISEAndStoneComplete

section NadarayaWatsonAsymptotics

/-- **Midpoint Riemann Sum Error Bound for Compactly Supported Lipschitz Functions**:
If `g : ℝ → ℝ` is `L_g`-Lipschitz on `[0, 1]` and vanishes on `[0, 1] \ [u₀, u₁]` with
`0 ≤ u₀ ≤ u₁ ≤ 1`, then for any `n > 0` with midpoints `u_i = (i + 1/2) / n`,
`|n⁻¹ ∑_i g(u_i) - ∫_{[0, 1]} g| ≤ (1 / 4) * L_g * ((u₁ - u₀) / n + 2 / n²)`. -/
theorem midpoint_riemann_sum_err {n : ℕ} (hn : 0 < n) {g : ℝ → ℝ} {L_g u₀ u₁ : ℝ}
    (hg_lip :
      ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1, |g u - g v| ≤ L_g * |u - v|)
    (hu₀ : 0 ≤ u₀) (hu₀₁ : u₀ ≤ u₁) (_hu₁ : u₁ ≤ 1)
    (hg_supp : ∀ u ∈ Set.Icc (0 : ℝ) 1, u ∉ Set.Icc u₀ u₁ → g u = 0) :
    |(n : ℝ)⁻¹ * ∑ i : Fin n, g (((i.val : ℝ) + 1 / 2) / (n : ℝ)) -
        ∫ u in Set.Icc (0 : ℝ) 1, g u| ≤
      (1 / 4) * L_g * ((u₁ - u₀) / (n : ℝ) + 2 / (n : ℝ) ^ 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hL_nn : 0 ≤ L_g := by
    have h01 := hg_lip 0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩
    rw [show |(0 : ℝ) - 1| = 1 by norm_num, mul_one] at h01
    exact (abs_nonneg _).trans h01
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1) := by
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    refine ⟨ε / (L_g + 1), div_pos hε (by linarith), fun y hy hxy ↦ ?_⟩
    rw [Real.dist_eq] at hxy ⊢
    calc |g y - g x| ≤ L_g * |y - x| := hg_lip y hy x hx
      _ ≤ L_g * (ε / (L_g + 1)) := mul_le_mul_of_nonneg_left hxy.le hL_nn
      _ < (L_g + 1) * (ε / (L_g + 1)) :=
          mul_lt_mul_of_pos_right (by linarith) (div_pos hε (by linarith))
      _ = ε := mul_div_cancel₀ ε (by linarith)
  let a : Fin n → ℝ := fun i ↦ (i.val : ℝ) * binWidth n
  let b : Fin n → ℝ := fun i ↦ ((i.val + 1 : ℕ) : ℝ) * binWidth n
  let u : Fin n → ℝ := fun i ↦ ((i.val : ℝ) + 1 / 2) / (n : ℝ)
  have hba (i : Fin n) : b i - a i = (n : ℝ)⁻¹ := by
    simp only [a, b, binWidth]
    push_cast
    ring
  have hab_i (i : Fin n) : a i < b i := by
    have : 0 < (n : ℝ)⁻¹ := inv_pos.mpr hn_pos
    linarith [hba i]
  have ha0 (i : Fin n) : 0 ≤ a i := mul_nonneg (Nat.cast_nonneg _) (inv_nonneg.mpr hn_pos.le)
  have hb1 (i : Fin n) : b i ≤ 1 := by
    have hle : ((i.val + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast i.isLt
    calc b i = ((i.val + 1 : ℕ) : ℝ) * (n : ℝ)⁻¹ := rfl
      _ ≤ (n : ℝ) * (n : ℝ)⁻¹ := mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr hn_pos.le)
      _ = 1 := mul_inv_cancel₀ hn_pos.ne'
  have hIcc_sub (i : Fin n) : Set.Icc (a i) (b i) ⊆ Set.Icc (0 : ℝ) 1 :=
    fun t ht ↦ ⟨(ha0 i).trans ht.1, ht.2.trans (hb1 i)⟩
  have hu_mid (i : Fin n) : u i = (a i + b i) / 2 := by
    simp only [u, a, b, binWidth, div_eq_mul_inv]
    push_cast
    ring
  have hu_mem (i : Fin n) : u i ∈ Set.Icc (a i) (b i) := by
    rw [hu_mid]
    exact ⟨by linarith [hab_i i], by linarith [hab_i i]⟩
  have hu_mem01 (i : Fin n) : u i ∈ Set.Icc (0 : ℝ) 1 := hIcc_sub i (hu_mem i)
  have hdisj : Set.Pairwise (↑(Finset.univ : Finset (Fin n)) : Set (Fin n))
      (fun j k ↦ Disjoint (histBin n j) (histBin n k)) :=
    fun j _ k _ hjk ↦ pairwise_disjoint_histBin n hjk
  have hunion : (⋃ i ∈ (Finset.univ : Finset (Fin n)), histBin n i) = Set.Icc (0 : ℝ) 1 := by
    simpa only [Finset.mem_univ, Set.iUnion_true] using iUnion_histBin_eq_Icc hn
  have hbin_int (i : Fin n) : IntegrableOn g (histBin n i) volume :=
    hg_cont.integrableOn_Icc.mono_set (histBin_subset_Icc hn i)
  have hint_eq : ∫ t in Set.Icc (0 : ℝ) 1, g t = ∑ i : Fin n, ∫ t in histBin n i, g t := by
    conv_lhs => rw [← hunion]
    exact integral_biUnion_finset Finset.univ (fun i _ ↦ measurableSet_histBin n i)
      hdisj fun i _ ↦ hbin_int i
  have hbin_ii (i : Fin n) : ∫ t in histBin n i, g t = ∫ t in a i..b i, g t := by
    unfold histBin
    split_ifs with h0
    · rw [MeasureTheory.setIntegral_congr_set Ioc_ae_eq_Icc.symm,
        intervalIntegral.integral_of_le (hab_i i).le]
      simp [a, b, h0]
    · exact (intervalIntegral.integral_of_le (hab_i i).le).symm
  have hbin_mem_Icc (i : Fin n) {t : ℝ} (ht : t ∈ histBin n i) : t ∈ Set.Icc (a i) (b i) := by
    unfold histBin at ht
    split_ifs at ht with h0
    · simpa [a, b, h0] using ht
    · exact ⟨ht.1.le, ht.2⟩
  have hbin_err (i : Fin n) :
      |(n : ℝ)⁻¹ * g (u i) - ∫ t in histBin n i, g t| ≤ (1 / 4) * L_g / (n : ℝ) ^ 2 := by
    have hg_ii : IntervalIntegrable g volume (a i) (b i) :=
      (hg_cont.mono (hIcc_sub i)).intervalIntegrable_of_Icc (hab_i i).le
    have hconst : ∫ _t in a i..b i, g (u i) = (n : ℝ)⁻¹ * g (u i) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, hba i]
    have hdiff_eq :
        (n : ℝ)⁻¹ * g (u i) - ∫ t in histBin n i, g t =
          ∫ t in a i..b i, (g (u i) - g t) := by
      rw [hbin_ii i, ← hconst,
        ← intervalIntegral.integral_sub intervalIntegrable_const hg_ii]
    have h_abs_int :
        |∫ t in a i..b i, (g (u i) - g t)| ≤ ∫ t in a i..b i, L_g * |u i - t| := by
      have h1 : |∫ t in a i..b i, (g (u i) - g t)| ≤ ∫ t in a i..b i, |g (u i) - g t| :=
        intervalIntegral.abs_integral_le_integral_abs (hab_i i).le
      have h2 : ∫ t in a i..b i, |g (u i) - g t| ≤ ∫ t in a i..b i, L_g * |u i - t| := by
        refine intervalIntegral.integral_mono_on (hab_i i).le ?_ ?_ fun t ht ↦ ?_
        · exact ((continuousOn_const.sub (hg_cont.mono (hIcc_sub i))).abs
            ).intervalIntegrable_of_Icc (hab_i i).le
        · exact (Continuous.intervalIntegrable
            (continuous_const.mul (continuous_abs.comp (continuous_const.sub continuous_id)))
            (a i) (b i))
        · exact hg_lip (u i) (hu_mem01 i) t (hIcc_sub i ht)
      exact h1.trans h2
    have h_abs_val : ∫ t in a i..b i, |u i - t| = 1 / (4 * (n : ℝ) ^ 2) := by
      have h_ii_1 : IntervalIntegrable (fun t ↦ |u i - t|) volume (a i) (u i) := by
        have : Continuous (fun t ↦ |u i - t|) := by fun_prop
        exact this.intervalIntegrable _ _
      have h_ii_2 : IntervalIntegrable (fun t ↦ |u i - t|) volume (u i) (b i) := by
        have : Continuous (fun t ↦ |u i - t|) := by fun_prop
        exact this.intervalIntegrable _ _
      have hsplit := intervalIntegral.integral_add_adjacent_intervals h_ii_1 h_ii_2
      have h_left : ∫ t in a i..u i, |u i - t| = (u i - a i) ^ 2 / 2 := by
        have hcongr : ∫ t in a i..u i, |u i - t| = ∫ t in a i..u i, (u i - t) := by
          refine intervalIntegral.integral_congr (μ := volume) fun t ht ↦ ?_
          rw [Set.uIcc_of_le (hu_mem i).1] at ht
          exact abs_of_nonneg (sub_nonneg.mpr ht.2)
        rw [hcongr, intervalIntegral.integral_comp_sub_left (fun s : ℝ ↦ s) (u i),
          sub_self, integral_id]
        ring
      have h_right : ∫ t in u i..b i, |u i - t| = (b i - u i) ^ 2 / 2 := by
        have hcongr : ∫ t in u i..b i, |u i - t| = ∫ t in u i..b i, (t - u i) := by
          refine intervalIntegral.integral_congr (μ := volume) fun t ht ↦ ?_
          rw [Set.uIcc_of_le (hu_mem i).2] at ht
          rw [abs_sub_comm]
          exact abs_of_nonneg (sub_nonneg.mpr ht.1)
        rw [hcongr, intervalIntegral.integral_comp_sub_right (fun s : ℝ ↦ s) (u i),
          sub_self, integral_id]
        ring
      rw [← hsplit, h_left, h_right]
      have hua : u i - a i = (2 * (n : ℝ))⁻¹ := by
        rw [hu_mid]; linarith [hba i, show (n : ℝ)⁻¹ = 2 * (2 * (n : ℝ))⁻¹ by ring]
      have hbu : b i - u i = (2 * (n : ℝ))⁻¹ := by
        rw [hu_mid]; linarith [hba i, show (n : ℝ)⁻¹ = 2 * (2 * (n : ℝ))⁻¹ by ring]
      rw [hua, hbu]
      field_simp [hn_pos.ne']
      ring
    rw [hdiff_eq]
    calc |∫ t in a i..b i, (g (u i) - g t)|
        ≤ ∫ t in a i..b i, L_g * |u i - t| := h_abs_int
      _ = L_g * ∫ t in a i..b i, |u i - t| := intervalIntegral.integral_const_mul L_g _
      _ = L_g * (1 / (4 * (n : ℝ) ^ 2)) := by rw [h_abs_val]
      _ = (1 / 4) * L_g / (n : ℝ) ^ 2 := by ring
  let S : Finset (Fin n) := Finset.univ.filter fun i ↦ a i ≤ u₁ ∧ u₀ ≤ b i
  have hzero_not_mem (i : Fin n) (hi : i ∉ S) :
      (n : ℝ)⁻¹ * g (u i) - ∫ t in histBin n i, g t = 0 := by
    have hdisj_i : u₁ < a i ∨ b i < u₀ := by
      by_contra h
      push Not at h
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
    have hu_not : u i ∉ Set.Icc u₀ u₁ := by
      intro hmem
      rcases hdisj_i with hlt | hlt
      · linarith [(hu_mem i).1, hmem.2]
      · linarith [(hu_mem i).2, hmem.1]
    have hgu : g (u i) = 0 := hg_supp (u i) (hu_mem01 i) hu_not
    have hint0 : ∫ t in histBin n i, g t = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
      have ht_bin := hbin_mem_Icc i ht
      have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := hIcc_sub i ht_bin
      have ht_not : t ∉ Set.Icc u₀ u₁ := by
        intro hmem
        rcases hdisj_i with hlt | hlt
        · linarith [ht_bin.1, hmem.2]
        · linarith [ht_bin.2, hmem.1]
      exact hg_supp t ht01 ht_not
    rw [hgu, mul_zero, hint0, sub_zero]
  have hdiff_sum :
      (n : ℝ)⁻¹ * ∑ i : Fin n, g (u i) - ∫ t in Set.Icc (0 : ℝ) 1, g t =
        ∑ i ∈ S, ((n : ℝ)⁻¹ * g (u i) - ∫ t in histBin n i, g t) := by
    rw [hint_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact (Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ hzero_not_mem i hi).symm
  have hcard_le : (S.card : ℝ) ≤ (u₁ - u₀) * (n : ℝ) + 2 := by
    let lo : ℕ := Nat.ceil ((n : ℝ) * u₀ - 1)
    let hi : ℕ := Nat.floor ((n : ℝ) * u₁)
    have hsub : S.image Fin.val ⊆ Finset.Icc lo hi := by
      intro k hk
      obtain ⟨i, hi_mem, rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨_, ha_le, hb_ge⟩ := Finset.mem_filter.mp hi_mem
      have h_upper : (i.val : ℝ) ≤ (n : ℝ) * u₁ := by
        have h1 : a i = (i.val : ℝ) / (n : ℝ) := by simp [a, binWidth, div_eq_mul_inv]
        rw [h1, div_le_iff₀ hn_pos] at ha_le
        linarith
      have h_lower : (n : ℝ) * u₀ - 1 ≤ (i.val : ℝ) := by
        have h1 : b i = ((i.val : ℝ) + 1) / (n : ℝ) := by
          simp [b, binWidth, div_eq_mul_inv]
        rw [h1, le_div_iff₀ hn_pos] at hb_ge
        linarith
      refine Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr h_lower, ?_⟩
      exact (Nat.le_floor_iff (mul_nonneg hn_pos.le (hu₀.trans hu₀₁))).mpr h_upper
    have hcard_nat : S.card ≤ hi + 1 - lo := by
      rw [← Finset.card_image_of_injective S Fin.val_injective]
      exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc])
    by_cases hcmp : hi + 1 ≤ lo
    · have h0 : hi + 1 - lo = 0 := Nat.sub_eq_zero_of_le hcmp
      have hS0 : S.card = 0 := Nat.eq_zero_of_le_zero (h0 ▸ hcard_nat)
      rw [hS0, Nat.cast_zero]
      have : 0 ≤ u₁ - u₀ := sub_nonneg.mpr hu₀₁
      positivity
    · push Not at hcmp
      have hle_cast : (S.card : ℝ) ≤ ((hi + 1 - lo : ℕ) : ℝ) := by exact_mod_cast hcard_nat
      have hsub_cast : ((hi + 1 - lo : ℕ) : ℝ) = (hi : ℝ) + 1 - (lo : ℝ) := by
        rw [Nat.cast_sub hcmp.le]
        push_cast
        ring
      have hhi_le : (hi : ℝ) ≤ (n : ℝ) * u₁ :=
        Nat.floor_le (mul_nonneg hn_pos.le (hu₀.trans hu₀₁))
      have hlo_ge : (n : ℝ) * u₀ - 1 ≤ (lo : ℝ) := Nat.le_ceil _
      linarith
  rw [hdiff_sum]
  calc |∑ i ∈ S, ((n : ℝ)⁻¹ * g (u i) - ∫ t in histBin n i, g t)|
      ≤ ∑ i ∈ S, |(n : ℝ)⁻¹ * g (u i) - ∫ t in histBin n i, g t| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ S, (1 / 4) * L_g / (n : ℝ) ^ 2 := Finset.sum_le_sum fun i _ ↦ hbin_err i
    _ = (S.card : ℝ) * ((1 / 4) * L_g / (n : ℝ) ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((u₁ - u₀) * (n : ℝ) + 2) * ((1 / 4) * L_g / (n : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right hcard_le (by positivity)
    _ = (1 / 4) * L_g * ((u₁ - u₀) / (n : ℝ) + 2 / (n : ℝ) ^ 2) := by
        field_simp [hn_pos.ne']

private lemma kernel_lipschitz_props {K : ℝ → ℝ} {L_K : ℝ}
    (hK_nonneg : ∀ u, 0 ≤ K u) (hK_lip : ∀ u v, |K u - K v| ≤ L_K * |u - v|)
    (hK_supp : ∀ u, 1 < |u| → K u = 0) :
    0 ≤ L_K ∧ Continuous K ∧ (∀ u, K u ≤ 3 * L_K) ∧
      Integrable K volume ∧ Integrable (fun z ↦ z * K z) volume ∧
      Integrable (fun z ↦ z ^ 2 * K z) volume ∧ Integrable (fun u ↦ K u ^ 2) volume := by
  have hL_nn : 0 ≤ L_K := by
    have h02 := hK_lip 0 2
    rw [show |(0 : ℝ) - 2| = 2 by norm_num] at h02
    linarith [abs_nonneg (K 0 - K 2)]
  have hK_cont : Continuous K := by
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨ε / (L_K + 1), div_pos hε (by linarith), fun y hxy ↦ ?_⟩
    rw [Real.dist_eq] at hxy ⊢
    calc |K y - K x| ≤ L_K * |y - x| := hK_lip y x
      _ ≤ L_K * (ε / (L_K + 1)) := mul_le_mul_of_nonneg_left hxy.le hL_nn
      _ < (L_K + 1) * (ε / (L_K + 1)) :=
          mul_lt_mul_of_pos_right (by linarith) (div_pos hε (by linarith))
      _ = ε := mul_div_cancel₀ ε (by linarith)
  have hK_bdd (u : ℝ) : K u ≤ 3 * L_K := by
    by_cases hu : 1 < |u|
    · rw [hK_supp u hu]; positivity
    · push Not at hu
      have hK2 : K 2 = 0 := hK_supp 2 (by norm_num)
      have hu2 : |u - 2| ≤ 3 := by
        rw [abs_le] at hu ⊢
        constructor <;> linarith
      calc K u = |K u - K 2| := by rw [hK2, sub_zero, abs_of_nonneg (hK_nonneg u)]
        _ ≤ L_K * |u - 2| := hK_lip u 2
        _ ≤ L_K * 3 := mul_le_mul_of_nonneg_left hu2 hL_nn
        _ = 3 * L_K := by ring
  have hint_prod (θ : ℝ → ℝ) (hθ : Continuous θ) :
      Integrable (fun z ↦ θ z * K z) volume := by
    have heq :
        (fun z ↦ θ z * K z) = (Set.Icc (-1 : ℝ) 1).indicator (fun z ↦ θ z * K z) := by
      ext z
      by_cases hz : z ∈ Set.Icc (-1 : ℝ) 1
      · simp [hz]
      · have hgt : 1 < |z| := by
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at hz
          rcases hz with hlt | hgt
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; exact hgt
        simp [hz, hK_supp z hgt]
    rw [heq, integrable_indicator_iff measurableSet_Icc]
    exact (hθ.mul hK_cont).continuousOn.integrableOn_Icc
  refine ⟨hL_nn, hK_cont, hK_bdd, ?_, hint_prod id continuous_id,
    hint_prod (fun z ↦ z ^ 2) (continuous_pow 2), ?_⟩
  · simpa using hint_prod (fun _ ↦ 1) continuous_const
  · simpa [pow_two] using hint_prod K hK_cont

private lemma integral_mul_kernel_eq_interval {K θ : ℝ → ℝ}
    (hK_supp : ∀ u, 1 < |u| → K u = 0) :
    ∫ z, θ z * K z = ∫ z in (-1 : ℝ)..1, θ z * K z := by
  have heq : (fun z ↦ θ z * K z) = (Set.Icc (-1 : ℝ) 1).indicator (fun z ↦ θ z * K z) := by
    ext z
    by_cases hz : z ∈ Set.Icc (-1 : ℝ) 1
    · simp [hz]
    · have hgt : 1 < |z| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hz
        rcases hz with hlt | hgt
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; exact hgt
      simp [hz, hK_supp z hgt]
  conv_lhs => rw [heq, integral_indicator measurableSet_Icc]
  rw [MeasureTheory.setIntegral_congr_set Ioc_ae_eq_Icc.symm,
    intervalIntegral.integral_of_le (by norm_num)]

private lemma kernelL2NormSq_pos_of_lipschitz_supp {K : ℝ → ℝ} {L_K : ℝ}
    (hK_nonneg : ∀ u, 0 ≤ K u) (hK_lip : ∀ u v, |K u - K v| ≤ L_K * |u - v|)
    (hK_supp : ∀ u, 1 < |u| → K u = 0) (hK1 : ∫ u, K u = 1) :
    0 < kernelL2NormSq K := by
  obtain ⟨_, hK_cont, _, _, _, _, _⟩ := kernel_lipschitz_props hK_nonneg hK_lip hK_supp
  let μ : Measure ℝ := volume.restrict (Set.Icc (-1 : ℝ) 1)
  have h1_L2 : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 μ := by
    rw [memLp_two_iff_integrable_sq aestronglyMeasurable_const]
    exact integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne)
  have hK_L2 : MemLp K 2 μ := by
    rw [memLp_two_iff_integrable_sq hK_cont.aestronglyMeasurable]
    exact (hK_cont.pow 2).continuousOn.integrableOn_Icc
  have hcs := Ch04.cauchy_schwarz_rv_sq h1_L2 hK_L2
  have h_one : ∫ _z, (1 : ℝ) ^ 2 ∂μ = 2 := by
    simp only [one_pow, μ, setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc]
    norm_num
  have h_lhs : ∫ z, |(1 : ℝ) * K z| ∂μ = 1 := by
    have hcongr : (fun z ↦ |(1 : ℝ) * K z|) = fun z ↦ K z := by
      ext z; rw [one_mul, abs_of_nonneg (hK_nonneg z)]
    rw [hcongr]
    have h1 : ∫ z in Set.Icc (-1 : ℝ) 1, K z = ∫ z in (-1 : ℝ)..1, K z := by
      rw [MeasureTheory.setIntegral_congr_set Ioc_ae_eq_Icc.symm,
        intervalIntegral.integral_of_le (by norm_num)]
    have h2 : ∫ z in (-1 : ℝ)..1, K z = ∫ z, (1 : ℝ) * K z := by
      simpa using (integral_mul_kernel_eq_interval (θ := fun _ ↦ (1 : ℝ)) hK_supp).symm
    simpa [μ, h1, h2] using hK1
  have h_rhs : ∫ z, K z ^ 2 ∂μ = kernelL2NormSq K := by
    have h1 : ∫ z in Set.Icc (-1 : ℝ) 1, K z ^ 2 = ∫ z in (-1 : ℝ)..1, K z ^ 2 := by
      rw [MeasureTheory.setIntegral_congr_set Ioc_ae_eq_Icc.symm,
        intervalIntegral.integral_of_le (by norm_num)]
    have h2 : ∫ z in (-1 : ℝ)..1, K z ^ 2 = ∫ z, K z * K z := by
      simpa [pow_two] using (integral_mul_kernel_eq_interval (θ := K) hK_supp).symm
    have h3 : ∫ z, K z ^ 2 ∂μ = ∫ z in Set.Icc (-1 : ℝ) 1, K z ^ 2 := rfl
    rw [h3, h1, h2]
    simp [kernelL2NormSq, pow_two]
  rw [h_lhs, h_one, h_rhs] at hcs
  linarith

private lemma lipschitz_on_Icc_of_hasDerivAt {g g' : ℝ → ℝ} {a b M x y : ℝ}
    (hg : ∀ u, HasDerivAt g (g' u) u) (hM : ∀ u ∈ Set.Icc a b, |g' u| ≤ M)
    (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) : |g y - g x| ≤ M * |y - x| := by
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm, abs_sub_comm y x]
    exact this hy hx (le_of_not_ge hxy)
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · simp
  · have hg_cont : ContinuousOn g (Set.Icc x y) :=
      fun u _ ↦ (hg u).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope g g' hlt hg_cont
      fun u _ ↦ hg u
    have hc_ab : c ∈ Set.Icc a b := ⟨hx.1.trans hc.1.le, hc.2.le.trans hy.2⟩
    have hsub_pos : 0 < y - x := sub_pos.mpr hlt
    have h_eq : g y - g x = g' c * (y - x) := by
      rw [hc_eq, div_mul_cancel₀ _ hsub_pos.ne']
    rw [h_eq, abs_mul, abs_of_pos hsub_pos]
    exact mul_le_mul_of_nonneg_right (hM c hc_ab) hsub_pos.le

private lemma quantile_design_props {F f f' G : ℝ → ℝ} {f_min f_max : ℝ}
    (hF_deriv : ∀ u, HasDerivAt F (f u) u) (hf_deriv : ∀ u, HasDerivAt f (f' u) u)
    (hF0 : F 0 = 0) (hF1 : F 1 = 1) (hf_min_pos : 0 < f_min)
    (hf_bounds : ∀ u ∈ Set.Icc (0 : ℝ) 1, f_min ≤ f u ∧ f u ≤ f_max)
    (hG_right : ∀ u ∈ Set.Icc (0 : ℝ) 1, G u ∈ Set.Icc (0 : ℝ) 1 ∧ F (G u) = u) :
    Continuous F ∧ Continuous f ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, x ≤ y →
        f_min * (y - x) ≤ F y - F x ∧ F y - F x ≤ f_max * (y - x)) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, F x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
        |G u - G v| ≤ f_min⁻¹ * |u - v|) ∧
      ContinuousOn G (Set.Icc (0 : ℝ) 1) := by
  have hF_cont : Continuous F := continuous_iff_continuousAt.mpr fun u ↦ (hF_deriv u).continuousAt
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun u ↦ (hf_deriv u).continuousAt
  have hF_inc : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, x ≤ y →
      f_min * (y - x) ≤ F y - F x ∧ F y - F x ≤ f_max * (y - x) := by
    intro x hx y hy hxy
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · simp
    · obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope F f hlt hF_cont.continuousOn
        fun u _ ↦ hF_deriv u
      have hc01 : c ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1.trans hc.1.le, hc.2.le.trans hy.2⟩
      have hsub_pos : 0 < y - x := sub_pos.mpr hlt
      have h_eq : F y - F x = f c * (y - x) := by
        rw [hc_eq, div_mul_cancel₀ _ hsub_pos.ne']
      rw [h_eq]
      exact ⟨mul_le_mul_of_nonneg_right (hf_bounds c hc01).1 hsub_pos.le,
        mul_le_mul_of_nonneg_right (hf_bounds c hc01).2 hsub_pos.le⟩
  have hF_mem : ∀ x ∈ Set.Icc (0 : ℝ) 1, F x ∈ Set.Icc (0 : ℝ) 1 := by
    intro x hx
    have h0 := (hF_inc 0 ⟨le_rfl, zero_le_one⟩ x hx hx.1).1
    have h1 := (hF_inc x hx 1 ⟨zero_le_one, le_rfl⟩ hx.2).1
    have hf0 : 0 ≤ f_min * (x - 0) := mul_nonneg hf_min_pos.le (by linarith [hx.1])
    have hf1 : 0 ≤ f_min * (1 - x) := mul_nonneg hf_min_pos.le (by linarith [hx.2])
    exact ⟨by linarith [hF0], by linarith [hF1]⟩
  have hG_lip : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      |G u - G v| ≤ f_min⁻¹ * |u - v| := by
    intro u hu v hv
    wlog huv : G u ≤ G v generalizing u v
    · rw [abs_sub_comm, abs_sub_comm u v]
      exact this v hv u hu (le_of_not_ge huv)
    have hinc := (hF_inc (G u) (hG_right u hu).1 (G v) (hG_right v hv).1 huv).1
    rw [(hG_right u hu).2, (hG_right v hv).2] at hinc
    have h_abs_G : |G u - G v| = G v - G u := by
      rw [abs_sub_comm]
      exact abs_of_nonneg (sub_nonneg.mpr huv)
    have h_abs_uv : |u - v| = v - u := by
      rw [abs_sub_comm]
      exact abs_of_nonneg (by linarith [mul_nonneg hf_min_pos.le (sub_nonneg.mpr huv)])
    rw [h_abs_G, h_abs_uv]
    calc G v - G u = f_min⁻¹ * (f_min * (G v - G u)) := by field_simp [hf_min_pos.ne']
      _ ≤ f_min⁻¹ * (v - u) := mul_le_mul_of_nonneg_left hinc (inv_nonneg.mpr hf_min_pos.le)
  have hG_cont : ContinuousOn G (Set.Icc (0 : ℝ) 1) := by
    rw [Metric.continuousOn_iff]
    intro u hu ε hε
    refine ⟨ε / (f_min⁻¹ + 1), div_pos hε (by positivity), fun v hv huv ↦ ?_⟩
    rw [Real.dist_eq] at huv ⊢
    calc |G v - G u| ≤ f_min⁻¹ * |v - u| := hG_lip v hv u hu
      _ ≤ f_min⁻¹ * (ε / (f_min⁻¹ + 1)) :=
          mul_le_mul_of_nonneg_left huv.le (inv_nonneg.mpr hf_min_pos.le)
      _ < (f_min⁻¹ + 1) * (ε / (f_min⁻¹ + 1)) :=
          mul_lt_mul_of_pos_right (by linarith) (div_pos hε (by positivity))
      _ = ε := mul_div_cancel₀ ε (by positivity)
  exact ⟨hF_cont, hf_cont, hF_inc, hF_mem, hG_lip, hG_cont⟩

private lemma integral_Icc_zero_one_comp_quantile {F f f' G ψ : ℝ → ℝ}
    {f_min f_max t h : ℝ}
    (hF_deriv : ∀ u, HasDerivAt F (f u) u) (hf_deriv : ∀ u, HasDerivAt f (f' u) u)
    (hF0 : F 0 = 0) (hF1 : F 1 = 1) (hf_min_pos : 0 < f_min)
    (hf_bounds : ∀ u ∈ Set.Icc (0 : ℝ) 1, f_min ≤ f u ∧ f u ≤ f_max)
    (hG_right : ∀ u ∈ Set.Icc (0 : ℝ) 1, G u ∈ Set.Icc (0 : ℝ) 1 ∧ F (G u) = u)
    (hG_left : ∀ x ∈ Set.Icc (0 : ℝ) 1, G (F x) = x)
    (hh : 0 < h) (ht_lo : 0 ≤ t - h) (ht_hi : t + h ≤ 1)
    (hψ_cont : Continuous ψ)
    (hψ_supp : ∀ y ∈ Set.Icc (0 : ℝ) 1, y ∉ Set.Icc (t - h) (t + h) → ψ y = 0) :
    ∫ u in Set.Icc (0 : ℝ) 1, h⁻¹ * ψ (G u) =
      ∫ z in (-1 : ℝ)..1, ψ (t - h * z) * f (t - h * z) := by
  obtain ⟨_, hf_cont, hF_inc, hF_mem, _, hG_cont⟩ :=
    quantile_design_props hF_deriv hf_deriv hF0 hF1 hf_min_pos hf_bounds hG_right
  have hth_le : t - h ≤ t + h := by linarith
  have hlo01 : t - h ∈ Set.Icc (0 : ℝ) 1 := ⟨ht_lo, hth_le.trans ht_hi⟩
  have hhi01 : t + h ∈ Set.Icc (0 : ℝ) 1 := ⟨ht_lo.trans hth_le, ht_hi⟩
  set u₀ : ℝ := F (t - h)
  set u₁ : ℝ := F (t + h)
  have hu₀_mem : u₀ ∈ Set.Icc (0 : ℝ) 1 := hF_mem (t - h) hlo01
  have hu₁_mem : u₁ ∈ Set.Icc (0 : ℝ) 1 := hF_mem (t + h) hhi01
  have hu₀₁ : u₀ ≤ u₁ := by
    have hinc := (hF_inc (t - h) hlo01 (t + h) hhi01 hth_le).1
    have : 0 ≤ f_min * ((t + h) - (t - h)) := mul_nonneg hf_min_pos.le (by linarith)
    linarith
  have hg_cont : ContinuousOn (fun u ↦ h⁻¹ * ψ (G u)) (Set.Icc (0 : ℝ) 1) :=
    continuousOn_const.mul (hψ_cont.comp_continuousOn hG_cont)
  have hzero_outside (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) (hu_not : u ∉ Set.Icc u₀ u₁) :
      h⁻¹ * ψ (G u) = 0 := by
    have hG_not : G u ∉ Set.Icc (t - h) (t + h) := by
      intro hmem
      apply hu_not
      have hGu01 : G u ∈ Set.Icc (0 : ℝ) 1 := (hG_right u hu).1
      have h1 := (hF_inc (t - h) hlo01 (G u) hGu01 hmem.1).1
      have h2 := (hF_inc (G u) hGu01 (t + h) hhi01 hmem.2).1
      rw [(hG_right u hu).2] at h1 h2
      have h1p : 0 ≤ f_min * (G u - (t - h)) := mul_nonneg hf_min_pos.le (sub_nonneg.mpr hmem.1)
      have h2p : 0 ≤ f_min * (t + h - G u) := mul_nonneg hf_min_pos.le (sub_nonneg.mpr hmem.2)
      exact ⟨by linarith, by linarith⟩
    rw [hψ_supp (G u) (hG_right u hu).1 hG_not, mul_zero]
  have hii_01 : IntervalIntegrable (fun u ↦ h⁻¹ * ψ (G u)) volume 0 1 :=
    hg_cont.intervalIntegrable_of_Icc zero_le_one
  have hii_0u0 : IntervalIntegrable (fun u ↦ h⁻¹ * ψ (G u)) volume 0 u₀ :=
    hii_01.mono_set (by
      rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le hu₀_mem.1]
      exact Set.Icc_subset_Icc le_rfl hu₀_mem.2)
  have hii_u0u1 : IntervalIntegrable (fun u ↦ h⁻¹ * ψ (G u)) volume u₀ u₁ :=
    hii_01.mono_set (by
      rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le hu₀₁]
      exact Set.Icc_subset_Icc hu₀_mem.1 hu₁_mem.2)
  have hii_u11 : IntervalIntegrable (fun u ↦ h⁻¹ * ψ (G u)) volume u₁ 1 :=
    hii_01.mono_set (by
      rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le hu₁_mem.2]
      exact Set.Icc_subset_Icc hu₁_mem.1 le_rfl)
  have hsplit1 :
      ∫ u in (0 : ℝ)..1, h⁻¹ * ψ (G u) =
        (∫ u in (0 : ℝ)..u₀, h⁻¹ * ψ (G u)) +
          (∫ u in u₀..u₁, h⁻¹ * ψ (G u)) + ∫ u in u₁..1, h⁻¹ * ψ (G u) := by
    have h12 := intervalIntegral.integral_add_adjacent_intervals hii_0u0 hii_u0u1
    have h123 := intervalIntegral.integral_add_adjacent_intervals (hii_0u0.trans hii_u0u1) hii_u11
    linarith
  have hleft0 : ∫ u in (0 : ℝ)..u₀, h⁻¹ * ψ (G u) = 0 := by
    rw [intervalIntegral.integral_of_le hu₀_mem.1,
      ← MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ ?_
    exact hzero_outside u ⟨hu.1.le, hu.2.le.trans hu₀_mem.2⟩
      fun hmem ↦ by linarith [hu.2, hmem.1]
  have hright0 : ∫ u in u₁..1, h⁻¹ * ψ (G u) = 0 := by
    rw [intervalIntegral.integral_of_le hu₁_mem.2,
      ← MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ ?_
    exact hzero_outside u ⟨hu₁_mem.1.trans hu.1.le, hu.2.le⟩
      fun hmem ↦ by linarith [hu.1, hmem.2]
  have hIcc_eq_u :
      ∫ u in Set.Icc (0 : ℝ) 1, h⁻¹ * ψ (G u) = ∫ u in u₀..u₁, h⁻¹ * ψ (G u) := by
    rw [MeasureTheory.setIntegral_congr_set Ioc_ae_eq_Icc.symm,
      ← intervalIntegral.integral_of_le zero_le_one, hsplit1, hleft0, hright0, zero_add, add_zero]
  have hsub_F :
      ∫ y in (t - h)..(t + h), h⁻¹ * ψ y * f y = ∫ u in u₀..u₁, h⁻¹ * ψ (G u) := by
    have hcomp := intervalIntegral.integral_comp_mul_deriv'
      (a := t - h) (b := t + h) (f := F) (f' := f) (g := fun u ↦ h⁻¹ * ψ (G u))
      (fun y _ ↦ hF_deriv y) hf_cont.continuousOn ?_
    · rw [← hcomp]
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [Set.uIcc_of_le hth_le] at hy
      have hy01 : y ∈ Set.Icc (0 : ℝ) 1 := ⟨ht_lo.trans hy.1, hy.2.trans ht_hi⟩
      simp only [Function.comp_apply, hG_left y hy01]
    · refine hg_cont.mono ?_
      rintro u ⟨y, hy, rfl⟩
      rw [Set.uIcc_of_le hth_le] at hy
      exact hF_mem y ⟨ht_lo.trans hy.1, hy.2.trans ht_hi⟩
  have hsub_z :
      ∫ z in (-1 : ℝ)..1, ψ (t - h * z) * f (t - h * z) =
        ∫ y in (t - h)..(t + h), h⁻¹ * ψ y * f y := by
    let φ : ℝ → ℝ := fun y ↦ h⁻¹ * ψ y * f y
    have hφ_cont : Continuous φ := (continuous_const.mul hψ_cont).mul hf_cont
    have hderiv (z : ℝ) : HasDerivAt (fun s ↦ t - h * s) (-h) z := by
      have hd : HasDerivAt (fun s ↦ t - h * s) (0 - h * 1) z :=
        (hasDerivAt_const z t).sub ((hasDerivAt_id z).const_mul h)
      simpa using hd
    have hcomp := intervalIntegral.integral_comp_mul_deriv
      (a := (-1 : ℝ)) (b := (1 : ℝ)) (f := fun s ↦ t - h * s) (f' := fun _ ↦ -h)
      (g := φ) (fun z _ ↦ hderiv z) continuousOn_const hφ_cont
    have h1 : (fun z ↦ (φ ∘ fun s ↦ t - h * s) z * (-h)) =
        fun z ↦ -(ψ (t - h * z) * f (t - h * z)) := by
      ext z
      dsimp only [Function.comp_apply, φ]
      field_simp [hh.ne']
    have h2 : t - h * (-1 : ℝ) = t + h := by ring
    have h3 : t - h * (1 : ℝ) = t - h := by ring
    rw [h1, h2, h3, intervalIntegral.integral_neg] at hcomp
    rw [intervalIntegral.integral_symm (t - h) (t + h)] at hcomp
    exact neg_inj.mp hcomp
  rw [hIcc_eq_u, ← hsub_F, hsub_z]

private lemma taylor_order1_rem {f f' : ℝ → ℝ} (hf' : ∀ u, HasDerivAt f (f' u) u)
    (hcont' : Continuous f') (t δ : ℝ) :
    f (t + δ) - f t - δ * f' t = δ * ∫ s in (0 : ℝ)..1, (f' (t + s * δ) - f' t) := by
  have harg (s : ℝ) : HasDerivAt (fun s ↦ t + s * δ) δ s := by
    convert ((hasDerivAt_id s).mul_const δ).const_add t using 1
    · ext u; simp only [id]
    · ring
  have hderiv (s : ℝ) : HasDerivAt (fun s ↦ f (t + s * δ)) (f' (t + s * δ) * δ) s :=
    (hf' (t + s * δ)).comp s (harg s)
  have hcont_d : Continuous (fun s ↦ f' (t + s * δ) * δ) :=
    (hcont'.comp (continuous_const.add (continuous_id.mul continuous_const))).mul continuous_const
  have hftc : f (t + δ) - f t = ∫ s in (0 : ℝ)..1, f' (t + s * δ) * δ := by
    simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
      (hcont_d.intervalIntegrable 0 1)).symm
  have hconst : δ * f' t = ∫ _s in (0 : ℝ)..1, f' t * δ := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [hftc, hconst,
    ← intervalIntegral.integral_sub (hcont_d.intervalIntegrable 0 1) intervalIntegrable_const,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  ring

private lemma taylor_order2_rem {r r' r'' : ℝ → ℝ}
    (hr' : ∀ u, HasDerivAt r (r' u) u) (hr'' : ∀ u, HasDerivAt r' (r'' u) u)
    (hcont'' : Continuous r'') (t δ : ℝ) :
    r (t + δ) - r t - δ * r' t - (1 / 2) * δ ^ 2 * r'' t =
      δ ^ 2 * ∫ s in (0 : ℝ)..1, (1 - s) * (r'' (t + s * δ) - r'' t) := by
  let F : ℝ → ℝ := fun s ↦ r (t + s * δ) + (1 - s) * δ * r' (t + s * δ)
  have hF_deriv (s : ℝ) : HasDerivAt F ((1 - s) * δ ^ 2 * r'' (t + s * δ)) s := by
    have harg : HasDerivAt (fun s ↦ t + s * δ) δ s := by
      convert ((hasDerivAt_id s).mul_const δ).const_add t using 1
      · ext u; simp only [id]
      · ring
    have hr1 : HasDerivAt (fun s ↦ r (t + s * δ)) (r' (t + s * δ) * δ) s :=
      (hr' (t + s * δ)).comp s harg
    have hr2 : HasDerivAt (fun s ↦ r' (t + s * δ)) (r'' (t + s * δ) * δ) s :=
      (hr'' (t + s * δ)).comp s harg
    have h1s : HasDerivAt (fun s ↦ (1 - s) * δ) (-δ) s := by
      convert (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).mul_const δ) using 1
      · ext u; simp
      · ring
    convert hr1.add (h1s.mul hr2) using 1
    ring
  have hF_cont : Continuous (fun s ↦ (1 - s) * δ ^ 2 * r'' (t + s * δ)) :=
    ((continuous_const.sub continuous_id).mul continuous_const).mul
      (hcont''.comp (continuous_const.add (continuous_id.mul continuous_const)))
  have hftc : F 1 - F 0 = ∫ s in (0 : ℝ)..1, (1 - s) * δ ^ 2 * r'' (t + s * δ) :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hF_deriv s)
      (hF_cont.intervalIntegrable 0 1)).symm
  have hF_eq : F 1 - F 0 = r (t + δ) - r t - δ * r' t := by
    simp only [F, sub_self, zero_mul, add_zero, one_mul, sub_zero]
    ring
  have hc_int : ∫ s in (0 : ℝ)..1, (1 - s) * δ ^ 2 * r'' t = (1 / 2) * δ ^ 2 * r'' t := by
    have h_one_sub : ∫ s in (0 : ℝ)..1, (1 - s) = (1 : ℝ) / 2 := by
      have hsub :
          ∫ s in (0 : ℝ)..1, (1 - s) =
            (∫ _s in (0 : ℝ)..1, (1 : ℝ)) - ∫ s in (0 : ℝ)..1, s :=
        intervalIntegral.integral_sub intervalIntegrable_const
          (continuous_id.intervalIntegrable 0 1)
      rw [hsub, intervalIntegral.integral_const, integral_id, smul_eq_mul]
      norm_num
    have hmul :
        (fun s : ℝ ↦ (1 - s) * δ ^ 2 * r'' t) = fun s ↦ (δ ^ 2 * r'' t) * (1 - s) := by
      ext s; ring
    rw [hmul, intervalIntegral.integral_const_mul, h_one_sub]
    ring
  rw [← hF_eq, hftc, ← hc_int,
    ← intervalIntegral.integral_sub (hF_cont.intervalIntegrable 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1),
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  ring

/-- Fixed-design quantile grid `x_i = G((i + 1/2) / n)` generated by quantile function `G`
on `[0, 1]` (Wasserman, §20.4). -/
noncomputable def nwQuantileGrid (G : ℝ → ℝ) (n : ℕ) (i : Fin n) : ℝ :=
  G (((i.val : ℝ) + 1 / 2) / (n : ℝ))

/-- Asymptotic bias coefficient for Nadaraya–Watson regression (Wasserman, Theorem 20.21):
`b(t) = (1/2) μ₂(K) (r''(t) + 2 r'(t) f'(t) / f(t))`. -/
noncomputable def nwAsympBiasCoeff (r' r'' f f' K : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / 2) * kernelSecondMoment K * (r'' t + 2 * r' t * f' t / f t)

/-- Asymptotic MISE formula for Nadaraya–Watson regression on `[a, b]` (Wasserman, Theorem 20.21):
`MISE_asymp(h) = (1/4) μ₂(K)^2 (∫_a^b (r''(t) + 2 r'(t) f'(t) / f(t))^2 dt) h^4`
`+ (σ^2 R(K) / (n h)) ∫_a^b f(t)⁻¹ dt`. -/
noncomputable def nwAsympMISE
    (r' r'' f f' K : ℝ → ℝ) (a b σ : ℝ) (n : ℕ) (h : ℝ) : ℝ :=
  (1 / 4) * kernelSecondMoment K ^ 2 *
      (∫ t in a..b, (r'' t + 2 * r' t * f' t / f t) ^ 2) * h ^ 4 +
    (σ ^ 2 * kernelL2NormSq K / ((n : ℝ) * h)) * ∫ t in a..b, (f t)⁻¹

private lemma nw_quantile_denom_unif_bound {K F f f' G : ℝ → ℝ}
    {L_K f_min f_max M_f' a b h : ℝ} {n : ℕ}
    (hK_nonneg : ∀ u, 0 ≤ K u) (hK_lip : ∀ u v, |K u - K v| ≤ L_K * |u - v|)
    (hK_supp : ∀ u, 1 < |u| → K u = 0) (hK1 : ∫ u, K u = 1)
    (hF_deriv : ∀ u, HasDerivAt F (f u) u) (hf_deriv : ∀ u, HasDerivAt f (f' u) u)
    (hF0 : F 0 = 0) (hF1 : F 1 = 1) (hf_min_pos : 0 < f_min)
    (hf_bounds : ∀ u ∈ Set.Icc (0 : ℝ) 1, f_min ≤ f u ∧ f u ≤ f_max)
    (hG_right : ∀ u ∈ Set.Icc (0 : ℝ) 1, G u ∈ Set.Icc (0 : ℝ) 1 ∧ F (G u) = u)
    (hG_left : ∀ x ∈ Set.Icc (0 : ℝ) 1, G (F x) = x)
    (hMf' : ∀ u ∈ Set.Icc (0 : ℝ) 1, |f' u| ≤ M_f')
    (ha : 0 < a) (hb : b < 1) (hn : 0 < n) (hh : 0 < h) (hh_lt : h < min a (1 - b))
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    |((n : ℝ) * h)⁻¹ * ∑ i : Fin n, K ((t - nwQuantileGrid G n i) / h) - f t| ≤
      M_f' * h + (1 / 2) * L_K * (f_max / f_min) * ((n : ℝ) * h)⁻¹ +
        (1 / 2) * L_K * f_min⁻¹ * (((n : ℝ) * h) ^ 2)⁻¹ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hha : h < a := lt_of_lt_of_le hh_lt (min_le_left _ _)
  have hhb : h < 1 - b := lt_of_lt_of_le hh_lt (min_le_right _ _)
  have ht_lo : 0 ≤ t - h := by linarith [ht.1]
  have ht_hi : t + h ≤ 1 := by linarith [ht.2]
  have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ha.le.trans ht.1, ht.2.trans hb.le⟩
  have hMf'_nn : 0 ≤ M_f' := (abs_nonneg _).trans (hMf' 0 ⟨le_rfl, zero_le_one⟩)
  obtain ⟨hL_K, hK_cont, _, _, _, _, _⟩ := kernel_lipschitz_props hK_nonneg hK_lip hK_supp
  obtain ⟨_, hf_cont, hF_inc, hF_mem, hG_lip, _⟩ :=
    quantile_design_props hF_deriv hf_deriv hF0 hF1 hf_min_pos hf_bounds hG_right
  have hth_le : t - h ≤ t + h := by linarith
  have hlo01 : t - h ∈ Set.Icc (0 : ℝ) 1 := ⟨ht_lo, hth_le.trans ht_hi⟩
  have hhi01 : t + h ∈ Set.Icc (0 : ℝ) 1 := ⟨ht_lo.trans hth_le, ht_hi⟩
  set u₀ : ℝ := F (t - h)
  set u₁ : ℝ := F (t + h)
  have hu₀_mem : u₀ ∈ Set.Icc (0 : ℝ) 1 := hF_mem (t - h) hlo01
  have hu₁_mem : u₁ ∈ Set.Icc (0 : ℝ) 1 := hF_mem (t + h) hhi01
  have hu₀₁ : u₀ ≤ u₁ := by
    have hinc := (hF_inc (t - h) hlo01 (t + h) hhi01 hth_le).1
    have : 0 ≤ f_min * ((t + h) - (t - h)) := mul_nonneg hf_min_pos.le (by linarith)
    linarith
  have hu_diff : u₁ - u₀ ≤ f_max * (2 * h) := by
    have hinc := (hF_inc (t - h) hlo01 (t + h) hhi01 hth_le).2
    linarith
  let g : ℝ → ℝ := fun u ↦ h⁻¹ * K ((t - G u) / h)
  let L_g : ℝ := L_K * f_min⁻¹ * h⁻¹ ^ 2
  have hg_lip : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      |g u - g v| ≤ L_g * |u - v| := by
    intro u hu v hv
    have h_eq : g u - g v = h⁻¹ * (K ((t - G u) / h) - K ((t - G v) / h)) := by
      dsimp only [g]; ring
    rw [h_eq, abs_mul, abs_of_pos (inv_pos.mpr hh)]
    have h_sub : |(t - G u) / h - (t - G v) / h| = h⁻¹ * |G u - G v| := by
      rw [show (t - G u) / h - (t - G v) / h = h⁻¹ * (G v - G u) by ring,
        abs_mul, abs_of_pos (inv_pos.mpr hh), abs_sub_comm]
    calc h⁻¹ * |K ((t - G u) / h) - K ((t - G v) / h)|
        ≤ h⁻¹ * (L_K * |(t - G u) / h - (t - G v) / h|) :=
          mul_le_mul_of_nonneg_left (hK_lip _ _) (inv_nonneg.mpr hh.le)
      _ = h⁻¹ * (L_K * (h⁻¹ * |G u - G v|)) := by rw [h_sub]
      _ ≤ h⁻¹ * (L_K * (h⁻¹ * (f_min⁻¹ * |u - v|))) := by
          gcongr
          exact hG_lip u hu v hv
      _ = L_g * |u - v| := by dsimp only [L_g]; ring
  have hg_supp : ∀ u ∈ Set.Icc (0 : ℝ) 1, u ∉ Set.Icc u₀ u₁ → g u = 0 := by
    intro u hu hu_not
    have hG_not : G u ∉ Set.Icc (t - h) (t + h) := by
      intro hmem
      apply hu_not
      have hGu01 : G u ∈ Set.Icc (0 : ℝ) 1 := (hG_right u hu).1
      have h1 := (hF_inc (t - h) hlo01 (G u) hGu01 hmem.1).1
      have h2 := (hF_inc (G u) hGu01 (t + h) hhi01 hmem.2).1
      rw [(hG_right u hu).2] at h1 h2
      have h1p : 0 ≤ f_min * (G u - (t - h)) := mul_nonneg hf_min_pos.le (sub_nonneg.mpr hmem.1)
      have h2p : 0 ≤ f_min * (t + h - G u) := mul_nonneg hf_min_pos.le (sub_nonneg.mpr hmem.2)
      exact ⟨by linarith, by linarith⟩
    have hgt : 1 < |(t - G u) / h| := by
      rw [abs_div, abs_of_pos hh, one_lt_div hh]
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hG_not
      rcases hG_not with hlt | hgt
      · rw [abs_of_pos (by linarith)]; linarith
      · rw [abs_of_neg (by linarith)]; linarith
    simp only [g, hK_supp _ hgt, mul_zero]
  have hriem := midpoint_riemann_sum_err hn hg_lip hu₀_mem.1 hu₀₁ hu₁_mem.2 hg_supp
  have hsum_eq :
      (n : ℝ)⁻¹ * ∑ i : Fin n, g (((i.val : ℝ) + 1 / 2) / (n : ℝ)) =
        ((n : ℝ) * h)⁻¹ * ∑ i : Fin n, K ((t - nwQuantileGrid G n i) / h) := by
    simp only [g, nwQuantileGrid, ← Finset.mul_sum]
    ring
  have hint_eq :
      ∫ u in Set.Icc (0 : ℝ) 1, g u = ∫ z in (-1 : ℝ)..1, K z * f (t - h * z) := by
    let ψ : ℝ → ℝ := fun y ↦ K ((t - y) / h)
    have hψ_cont : Continuous ψ :=
      hK_cont.comp ((continuous_const.sub continuous_id).div_const h)
    have hψ_supp : ∀ y ∈ Set.Icc (0 : ℝ) 1, y ∉ Set.Icc (t - h) (t + h) → ψ y = 0 := by
      intro y _ hy_not
      have hgt : 1 < |(t - y) / h| := by
        rw [abs_div, abs_of_pos hh, one_lt_div hh]
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hy_not
        rcases hy_not with hlt | hgt
        · rw [abs_of_pos (by linarith)]; linarith
        · rw [abs_of_neg (by linarith)]; linarith
      exact hK_supp _ hgt
    have hcomp := integral_Icc_zero_one_comp_quantile hF_deriv hf_deriv hF0 hF1 hf_min_pos
      hf_bounds hG_right hG_left hh ht_lo ht_hi hψ_cont hψ_supp
    have hsimp : ∫ z in (-1 : ℝ)..1, ψ (t - h * z) * f (t - h * z) =
        ∫ z in (-1 : ℝ)..1, K z * f (t - h * z) := by
      refine intervalIntegral.integral_congr fun z _ ↦ ?_
      dsimp only [ψ]
      rw [show (t - (t - h * z)) / h = z by field_simp [hh.ne']; ring]
    exact hcomp.trans hsimp
  have hK1_int : ∫ z in (-1 : ℝ)..1, K z = 1 := by
    have h := integral_mul_kernel_eq_interval (θ := fun _ ↦ (1 : ℝ)) hK_supp
    have h1 : ∫ z, (1 : ℝ) * K z = 1 := by simpa using hK1
    simpa using h.symm.trans h1
  have hcont_err :
      |(∫ z in (-1 : ℝ)..1, K z * f (t - h * z)) - f t| ≤ M_f' * h := by
    have hf_const : f t = ∫ z in (-1 : ℝ)..1, K z * f t := by
      rw [intervalIntegral.integral_mul_const, hK1_int, one_mul]
    have hii1 : IntervalIntegrable (fun z ↦ K z * f (t - h * z)) volume (-1) 1 :=
      (hK_cont.mul (hf_cont.comp (continuous_const.sub (continuous_const.mul continuous_id)))
        ).intervalIntegrable (-1) 1
    have hii2 : IntervalIntegrable (fun z ↦ K z * f t) volume (-1) 1 :=
      (hK_cont.mul continuous_const).intervalIntegrable (-1) 1
    rw [hf_const, ← intervalIntegral.integral_sub hii1 hii2]
    have h_abs :
        |∫ z in (-1 : ℝ)..1, (K z * f (t - h * z) - K z * f t)| ≤
          ∫ z in (-1 : ℝ)..1, |K z * f (t - h * z) - K z * f t| :=
      intervalIntegral.abs_integral_le_integral_abs (by norm_num)
    have h_mono :
        ∫ z in (-1 : ℝ)..1, |K z * f (t - h * z) - K z * f t| ≤
          ∫ z in (-1 : ℝ)..1, (M_f' * h) * K z := by
      refine intervalIntegral.integral_mono_on (by norm_num) ?_ ?_ fun z hz ↦ ?_
      · exact ((hK_cont.mul (hf_cont.comp (continuous_const.sub
          (continuous_const.mul continuous_id)))).sub (hK_cont.mul continuous_const)).abs
          |>.intervalIntegrable (-1) 1
      · exact (continuous_const.mul hK_cont).intervalIntegrable (-1) 1
      · have hz01 : t - h * z ∈ Set.Icc (0 : ℝ) 1 := by
          have hz_lo : -1 ≤ z := hz.1
          have hz_hi : z ≤ 1 := hz.2
          exact ⟨by nlinarith, by nlinarith⟩
        have hlip_f : |f (t - h * z) - f t| ≤ M_f' * |(t - h * z) - t| :=
          lipschitz_on_Icc_of_hasDerivAt hf_deriv hMf' ht01 hz01
        have hdist : |(t - h * z) - t| ≤ h := by
          rw [show (t - h * z) - t = -(h * z) by ring, abs_neg, abs_mul, abs_of_pos hh]
          have hza : |z| ≤ 1 := abs_le.mpr hz
          calc h * |z| ≤ h * 1 := mul_le_mul_of_nonneg_left hza hh.le
            _ = h := mul_one h
        calc |K z * f (t - h * z) - K z * f t|
            = K z * |f (t - h * z) - f t| := by
              rw [show K z * f (t - h * z) - K z * f t = K z * (f (t - h * z) - f t) by ring,
                abs_mul, abs_of_nonneg (hK_nonneg z)]
          _ ≤ K z * (M_f' * h) :=
              mul_le_mul_of_nonneg_left (hlip_f.trans (mul_le_mul_of_nonneg_left hdist hMf'_nn))
                (hK_nonneg z)
          _ = (M_f' * h) * K z := by ring
    have h_rhs : ∫ z in (-1 : ℝ)..1, (M_f' * h) * K z = M_f' * h := by
      rw [intervalIntegral.integral_const_mul, hK1_int, mul_one]
    exact (h_abs.trans h_mono).trans_eq h_rhs
  have hriem_ub :
      (1 / 4) * L_g * ((u₁ - u₀) / (n : ℝ) + 2 / (n : ℝ) ^ 2) ≤
        (1 / 2) * L_K * (f_max / f_min) * ((n : ℝ) * h)⁻¹ +
          (1 / 2) * L_K * f_min⁻¹ * (((n : ℝ) * h) ^ 2)⁻¹ := by
    have hL_g_nn : 0 ≤ L_g := by
      dsimp only [L_g]; exact mul_nonneg (mul_nonneg hL_K (inv_nonneg.mpr hf_min_pos.le))
        (sq_nonneg _)
    calc (1 / 4) * L_g * ((u₁ - u₀) / (n : ℝ) + 2 / (n : ℝ) ^ 2)
        ≤ (1 / 4) * L_g * (f_max * (2 * h) / (n : ℝ) + 2 / (n : ℝ) ^ 2) := by
          gcongr
      _ = (1 / 2) * L_K * (f_max / f_min) * ((n : ℝ) * h)⁻¹ +
            (1 / 2) * L_K * f_min⁻¹ * (((n : ℝ) * h) ^ 2)⁻¹ := by
          dsimp only [L_g]
          field_simp [hn_pos.ne', hh.ne', hf_min_pos.ne']
          ring
  rw [hsum_eq, hint_eq] at hriem
  calc |((n : ℝ) * h)⁻¹ * ∑ i : Fin n, K ((t - nwQuantileGrid G n i) / h) - f t|
      ≤ |((n : ℝ) * h)⁻¹ * ∑ i : Fin n, K ((t - nwQuantileGrid G n i) / h) -
            ∫ z in (-1 : ℝ)..1, K z * f (t - h * z)| +
          |(∫ z in (-1 : ℝ)..1, K z * f (t - h * z)) - f t| :=
        abs_sub_le (((n : ℝ) * h)⁻¹ * ∑ i : Fin n, K ((t - nwQuantileGrid G n i) / h))
          (∫ z in (-1 : ℝ)..1, K z * f (t - h * z)) (f t)
    _ ≤ ((1 / 2) * L_K * (f_max / f_min) * ((n : ℝ) * h)⁻¹ +
            (1 / 2) * L_K * f_min⁻¹ * (((n : ℝ) * h) ^ 2)⁻¹) + M_f' * h :=
        add_le_add (hriem.trans hriem_ub) hcont_err
    _ = M_f' * h + (1 / 2) * L_K * (f_max / f_min) * ((n : ℝ) * h)⁻¹ +
          (1 / 2) * L_K * f_min⁻¹ * (((n : ℝ) * h) ^ 2)⁻¹ := by ring

private lemma nw_quantile_bias_num_unif_bound {K F f f' G r r' r'' : ℝ → ℝ}
    {L_K f_min f_max M_f' M_r' M_r'' η a b h : ℝ} {n : ℕ}
    (hK_nonneg : ∀ u, 0 ≤ K u) (hK_lip : ∀ u v, |K u - K v| ≤ L_K * |u - v|)
    (hK_supp : ∀ u, 1 < |u| → K u = 0) (hK1 : ∫ u, K u = 1) (hK_symm : ∫ z, z * K z = 0)
    (hF_deriv : ∀ u, HasDerivAt F (f u) u) (hf_deriv : ∀ u, HasDerivAt f (f' u) u)
    (hcont_f' : Continuous f') (hF0 : F 0 = 0) (hF1 : F 1 = 1) (hf_min_pos : 0 < f_min)
    (hf_bounds : ∀ u ∈ Set.Icc (0 : ℝ) 1, f_min ≤ f u ∧ f u ≤ f_max)
    (hG_right : ∀ u ∈ Set.Icc (0 : ℝ) 1, G u ∈ Set.Icc (0 : ℝ) 1 ∧ F (G u) = u)
    (hG_left : ∀ x ∈ Set.Icc (0 : ℝ) 1, G (F x) = x)
    (hr' : ∀ u, HasDerivAt r (r' u) u) (hr'' : ∀ u, HasDerivAt r' (r'' u) u)
    (hcont_r'' : Continuous r'')
    (hMf' : ∀ u ∈ Set.Icc (0 : ℝ) 1, |f' u| ≤ M_f')
    (hMr' : ∀ u ∈ Set.Icc (0 : ℝ) 1, |r' u| ≤ M_r')
    (hMr'' : ∀ u ∈ Set.Icc (0 : ℝ) 1, |r'' u| ≤ M_r'')
    (hη_nn : 0 ≤ η)
    (hmod_f' :
      ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, |x - y| ≤ h → |f' x - f' y| ≤ η)
    (hmod_r'' :
      ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, |x - y| ≤ h → |r'' x - r'' y| ≤ η)
    (ha : 0 < a) (hb : b < 1) (hn : 0 < n) (hh : 0 < h) (hh_lt : h < min a (1 - b))
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    |((n : ℝ) * h ^ 3)⁻¹ * ∑ i : Fin n,
          K ((t - nwQuantileGrid G n i) / h) * (r (nwQuantileGrid G n i) - r t) -
        f t * nwAsympBiasCoeff r' r'' f f' K t| ≤
      ((1 / 2) * f_max + M_r') * η + (1 / 2) * M_r'' * M_f' * h +
        2 * L_K * M_r' * (f_max / f_min) * ((n : ℝ) * h ^ 2)⁻¹ +
        2 * L_K * M_r' * f_min⁻¹ * (((n : ℝ) * h) * ((n : ℝ) * h ^ 2))⁻¹ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hha : h < a := lt_of_lt_of_le hh_lt (min_le_left _ _)
  have hhb : h < 1 - b := lt_of_lt_of_le hh_lt (min_le_right _ _)
  have ht_lo : 0 ≤ t - h := by linarith [ht.1]
  have ht_hi : t + h ≤ 1 := by linarith [ht.2]
  have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ha.le.trans ht.1, ht.2.trans hb.le⟩
  have hf_max_pos : 0 < f_max :=
    (lt_of_lt_of_le hf_min_pos (hf_bounds 0 ⟨le_rfl, zero_le_one⟩).1).trans_le
      (hf_bounds 0 ⟨le_rfl, zero_le_one⟩).2
  have hMf'_nn : 0 ≤ M_f' := (abs_nonneg _).trans (hMf' 0 ⟨le_rfl, zero_le_one⟩)
  have hMr'_nn : 0 ≤ M_r' := (abs_nonneg _).trans (hMr' 0 ⟨le_rfl, zero_le_one⟩)
  have hMr''_nn : 0 ≤ M_r'' := (abs_nonneg _).trans (hMr'' 0 ⟨le_rfl, zero_le_one⟩)
  obtain ⟨hL_K, hK_cont, hK_bdd, _, _, _, _⟩ := kernel_lipschitz_props hK_nonneg hK_lip hK_supp
  obtain ⟨_, hf_cont, hF_inc, hF_mem, hG_lip, _⟩ :=
    quantile_design_props hF_deriv hf_deriv hF0 hF1 hf_min_pos hf_bounds hG_right
  have hr_cont : Continuous r := continuous_iff_continuousAt.mpr fun u ↦ (hr' u).continuousAt
  have hth_le : t - h ≤ t + h := by linarith
  have hlo01 : t - h ∈ Set.Icc (0 : ℝ) 1 := ⟨ht_lo, hth_le.trans ht_hi⟩
  have hhi01 : t + h ∈ Set.Icc (0 : ℝ) 1 := ⟨ht_lo.trans hth_le, ht_hi⟩
  set u₀ : ℝ := F (t - h)
  set u₁ : ℝ := F (t + h)
  have hu₀_mem : u₀ ∈ Set.Icc (0 : ℝ) 1 := hF_mem (t - h) hlo01
  have hu₁_mem : u₁ ∈ Set.Icc (0 : ℝ) 1 := hF_mem (t + h) hhi01
  have hu₀₁ : u₀ ≤ u₁ := by
    have hinc := (hF_inc (t - h) hlo01 (t + h) hhi01 hth_le).1
    have : 0 ≤ f_min * ((t + h) - (t - h)) := mul_nonneg hf_min_pos.le (by linarith)
    linarith
  have hu_diff : u₁ - u₀ ≤ f_max * (2 * h) := by
    have hinc := (hF_inc (t - h) hlo01 (t + h) hhi01 hth_le).2
    linarith
  have hG_mem_th {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (hu_in : u ∈ Set.Icc u₀ u₁) :
      G u ∈ Set.Icc (t - h) (t + h) := by
    have hGu01 : G u ∈ Set.Icc (0 : ℝ) 1 := (hG_right u hu).1
    have h1 : t - h ≤ G u := by
      by_contra hlt
      push Not at hlt
      have hinc := (hF_inc (G u) hGu01 (t - h) hlo01 hlt.le).1
      rw [(hG_right u hu).2] at hinc
      have : 0 < f_min * ((t - h) - G u) := mul_pos hf_min_pos (sub_pos.mpr hlt)
      linarith [hu_in.1]
    have h2 : G u ≤ t + h := by
      by_contra hlt
      push Not at hlt
      have hinc := (hF_inc (t + h) hhi01 (G u) hGu01 hlt.le).1
      rw [(hG_right u hu).2] at hinc
      have : 0 < f_min * (G u - (t + h)) := mul_pos hf_min_pos (sub_pos.mpr hlt)
      linarith [hu_in.2]
    exact ⟨h1, h2⟩
  have hG_not_th {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (hu_not : u ∉ Set.Icc u₀ u₁) :
      G u ∉ Set.Icc (t - h) (t + h) := by
    intro hmem
    apply hu_not
    have hGu01 : G u ∈ Set.Icc (0 : ℝ) 1 := (hG_right u hu).1
    have h1 := (hF_inc (t - h) hlo01 (G u) hGu01 hmem.1).1
    have h2 := (hF_inc (G u) hGu01 (t + h) hhi01 hmem.2).1
    rw [(hG_right u hu).2] at h1 h2
    have h1p : 0 ≤ f_min * (G u - (t - h)) := mul_nonneg hf_min_pos.le (sub_nonneg.mpr hmem.1)
    have h2p : 0 ≤ f_min * (t + h - G u) := mul_nonneg hf_min_pos.le (sub_nonneg.mpr hmem.2)
    exact ⟨by linarith, by linarith⟩
  let g : ℝ → ℝ := fun u ↦ h⁻¹ ^ 3 * K ((t - G u) / h) * (r (G u) - r t)
  let L_g : ℝ := 4 * L_K * M_r' * f_min⁻¹ * h⁻¹ ^ 3
  have hg_supp : ∀ u ∈ Set.Icc (0 : ℝ) 1, u ∉ Set.Icc u₀ u₁ → g u = 0 := by
    intro u hu hu_not
    have hG_not := hG_not_th hu hu_not
    have hgt : 1 < |(t - G u) / h| := by
      rw [abs_div, abs_of_pos hh, one_lt_div hh]
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hG_not
      rcases hG_not with hlt | hgt
      · rw [abs_of_pos (by linarith)]; linarith
      · rw [abs_of_neg (by linarith)]; linarith
    simp only [g, hK_supp _ hgt, mul_zero, zero_mul]
  have hg_lip : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      |g u - g v| ≤ L_g * |u - v| := by
    intro u hu v hv
    wlog hu_in : u ∈ Set.Icc u₀ u₁ generalizing u v
    · by_cases hv_in : v ∈ Set.Icc u₀ u₁
      · rw [abs_sub_comm, abs_sub_comm u v]
        exact this v hv u hu hv_in
      · rw [hg_supp u hu hu_in, hg_supp v hv hv_in, sub_self, abs_zero]
        exact mul_nonneg (by positivity) (abs_nonneg _)
    have hGu_th : G u ∈ Set.Icc (t - h) (t + h) := hG_mem_th hu hu_in
    have hGu01 : G u ∈ Set.Icc (0 : ℝ) 1 := (hG_right u hu).1
    have hGu_dist : |G u - t| ≤ h :=
      abs_le.mpr ⟨by linarith [hGu_th.1], by linarith [hGu_th.2]⟩
    have hr_ut : |r (G u) - r t| ≤ M_r' * h :=
      (lipschitz_on_Icc_of_hasDerivAt hr' hMr' ht01 hGu01).trans
        (mul_le_mul_of_nonneg_left hGu_dist hMr'_nn)
    have hK_diff : |K ((t - G u) / h) - K ((t - G v) / h)| ≤ L_K * (h⁻¹ * |G u - G v|) := by
      have h_sub : |(t - G u) / h - (t - G v) / h| = h⁻¹ * |G u - G v| := by
        rw [show (t - G u) / h - (t - G v) / h = h⁻¹ * (G v - G u) by ring,
          abs_mul, abs_of_pos (inv_pos.mpr hh), abs_sub_comm]
      exact (hK_lip _ _).trans_eq (by rw [h_sub])
    by_cases hv_in : v ∈ Set.Icc u₀ u₁
    · have hGv01 : G v ∈ Set.Icc (0 : ℝ) 1 := (hG_right v hv).1
      have hr_uv : |r (G u) - r (G v)| ≤ M_r' * |G u - G v| :=
        lipschitz_on_Icc_of_hasDerivAt hr' hMr' hGv01 hGu01
      have hKv : |K ((t - G v) / h)| ≤ 3 * L_K := by
        rw [abs_of_nonneg (hK_nonneg _)]
        exact hK_bdd _
      have h_eq :
          g u - g v = h⁻¹ ^ 3 * ((K ((t - G u) / h) - K ((t - G v) / h)) * (r (G u) - r t) +
            K ((t - G v) / h) * (r (G u) - r (G v))) := by
        dsimp only [g]; ring
      rw [h_eq, abs_mul, abs_of_pos (pow_pos (inv_pos.mpr hh) 3)]
      have h_in :
          |(K ((t - G u) / h) - K ((t - G v) / h)) * (r (G u) - r t) +
              K ((t - G v) / h) * (r (G u) - r (G v))| ≤
            4 * L_K * M_r' * |G u - G v| := by
        calc _ ≤ |(K ((t - G u) / h) - K ((t - G v) / h)) * (r (G u) - r t)| +
              |K ((t - G v) / h) * (r (G u) - r (G v))| := abs_add_le _ _
          _ = |K ((t - G u) / h) - K ((t - G v) / h)| * |r (G u) - r t| +
              |K ((t - G v) / h)| * |r (G u) - r (G v)| := by rw [abs_mul, abs_mul]
          _ ≤ (L_K * (h⁻¹ * |G u - G v|)) * (M_r' * h) +
              (3 * L_K) * (M_r' * |G u - G v|) :=
              add_le_add (mul_le_mul hK_diff hr_ut (abs_nonneg _) (by positivity))
                (mul_le_mul hKv hr_uv (abs_nonneg _) (by positivity))
          _ = 4 * L_K * M_r' * |G u - G v| := by field_simp [hh.ne']; ring
      calc (h⁻¹ ^ 3) * |(K ((t - G u) / h) - K ((t - G v) / h)) * (r (G u) - r t) +
              K ((t - G v) / h) * (r (G u) - r (G v))|
          ≤ h⁻¹ ^ 3 * (4 * L_K * M_r' * |G u - G v|) :=
            mul_le_mul_of_nonneg_left h_in (pow_nonneg (inv_nonneg.mpr hh.le) 3)
        _ ≤ h⁻¹ ^ 3 * (4 * L_K * M_r' * (f_min⁻¹ * |u - v|)) := by
            gcongr; exact hG_lip u hu v hv
        _ = L_g * |u - v| := by dsimp only [L_g]; ring
    · have hGv_not := hG_not_th hv hv_in
      have hgt_v : 1 < |(t - G v) / h| := by
        rw [abs_div, abs_of_pos hh, one_lt_div hh]
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hGv_not
        rcases hGv_not with hlt | hgt
        · rw [abs_of_pos (by linarith)]; linarith
        · rw [abs_of_neg (by linarith)]; linarith
      have hKv0 : K ((t - G v) / h) = 0 := hK_supp _ hgt_v
      have hgv0 : g v = 0 := hg_supp v hv hv_in
      rw [hgv0, sub_zero]
      have h_eq : g u = h⁻¹ ^ 3 * (K ((t - G u) / h) - K ((t - G v) / h)) * (r (G u) - r t) := by
        dsimp only [g]; rw [hKv0, sub_zero]
      rw [h_eq, abs_mul, abs_mul, abs_of_pos (pow_pos (inv_pos.mpr hh) 3)]
      calc h⁻¹ ^ 3 * |K ((t - G u) / h) - K ((t - G v) / h)| * |r (G u) - r t|
          ≤ h⁻¹ ^ 3 * (L_K * (h⁻¹ * |G u - G v|)) * (M_r' * h) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hK_diff (by positivity)) hr_ut
              (abs_nonneg _) (by positivity)
        _ = L_K * M_r' * h⁻¹ ^ 3 * |G u - G v| := by field_simp [hh.ne']
        _ ≤ 4 * L_K * M_r' * h⁻¹ ^ 3 * |G u - G v| := by
            gcongr; linarith [show 0 ≤ L_K * M_r' * h⁻¹ ^ 3 * |G u - G v| by positivity]
        _ ≤ 4 * L_K * M_r' * h⁻¹ ^ 3 * (f_min⁻¹ * |u - v|) := by
            gcongr; exact hG_lip u hu v hv
        _ = L_g * |u - v| := by dsimp only [L_g]; ring
  have hriem := midpoint_riemann_sum_err hn hg_lip hu₀_mem.1 hu₀₁ hu₁_mem.2 hg_supp
  have hsum_eq :
      (n : ℝ)⁻¹ * ∑ i : Fin n, g (((i.val : ℝ) + 1 / 2) / (n : ℝ)) =
        ((n : ℝ) * h ^ 3)⁻¹ * ∑ i : Fin n,
          K ((t - nwQuantileGrid G n i) / h) * (r (nwQuantileGrid G n i) - r t) := by
    simp only [g, nwQuantileGrid]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hint_eq :
      ∫ u in Set.Icc (0 : ℝ) 1, g u =
        ∫ z in (-1 : ℝ)..1, h⁻¹ ^ 2 * K z * (r (t - h * z) - r t) * f (t - h * z) := by
    let ψ : ℝ → ℝ := fun y ↦ h⁻¹ ^ 2 * K ((t - y) / h) * (r y - r t)
    have hψ_cont : Continuous ψ :=
      ((continuous_const.mul (hK_cont.comp ((continuous_const.sub continuous_id).div_const h)))
        ).mul (hr_cont.sub continuous_const)
    have hψ_supp : ∀ y ∈ Set.Icc (0 : ℝ) 1, y ∉ Set.Icc (t - h) (t + h) → ψ y = 0 := by
      intro y _ hy_not
      have hgt : 1 < |(t - y) / h| := by
        rw [abs_div, abs_of_pos hh, one_lt_div hh]
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hy_not
        rcases hy_not with hlt | hgt
        · rw [abs_of_pos (by linarith)]; linarith
        · rw [abs_of_neg (by linarith)]; linarith
      simp only [ψ, hK_supp _ hgt, mul_zero, zero_mul]
    have hg_eq : (fun u ↦ h⁻¹ * ψ (G u)) = g := by
      ext u; dsimp only [ψ, g]; ring
    have hcomp := integral_Icc_zero_one_comp_quantile hF_deriv hf_deriv hF0 hF1 hf_min_pos
      hf_bounds hG_right hG_left hh ht_lo ht_hi hψ_cont hψ_supp
    rw [hg_eq] at hcomp
    refine hcomp.trans (intervalIntegral.integral_congr fun z _ ↦ ?_)
    dsimp only [ψ]
    rw [show (t - (t - h * z)) / h = z by field_simp [hh.ne']; ring]
  have hK1_int : ∫ z in (-1 : ℝ)..1, K z = 1 := by
    have h := integral_mul_kernel_eq_interval (θ := fun _ ↦ (1 : ℝ)) hK_supp
    have h1 : ∫ z, (1 : ℝ) * K z = 1 := by simpa using hK1
    simpa using h.symm.trans h1
  have hKz_int : ∫ z in (-1 : ℝ)..1, z * K z = 0 := by
    have h := (integral_mul_kernel_eq_interval (θ := id) hK_supp).symm
    simpa using h.trans hK_symm
  have hKz2_int : ∫ z in (-1 : ℝ)..1, z ^ 2 * K z = kernelSecondMoment K := by
    have h := (integral_mul_kernel_eq_interval (θ := fun z ↦ z ^ 2) hK_supp).symm
    simpa [kernelSecondMoment] using h
  have h_asymp_int :
      f t * nwAsympBiasCoeff r' r'' f f' K t =
        ∫ z in (-1 : ℝ)..1, h⁻¹ ^ 2 * K z *
          (-(h * z) * r' t * f t + (-(h * z)) ^ 2 * ((1 / 2) * r'' t * f t + r' t * f' t)) := by
    have h_lin :
        ∫ z in (-1 : ℝ)..1, h⁻¹ ^ 2 * K z * (-(h * z) * r' t * f t) = 0 := by
      have heq :
          (fun z ↦ h⁻¹ ^ 2 * K z * (-(h * z) * r' t * f t)) =
            fun z ↦ (-h⁻¹ * r' t * f t) * (z * K z) := by
        ext z; field_simp [hh.ne']
      rw [heq, intervalIntegral.integral_const_mul, hKz_int, mul_zero]
    have h_quad :
        ∫ z in (-1 : ℝ)..1,
            h⁻¹ ^ 2 * K z * ((-(h * z)) ^ 2 * ((1 / 2) * r'' t * f t + r' t * f' t)) =
          f t * nwAsympBiasCoeff r' r'' f f' K t := by
      have heq :
          (fun z ↦ h⁻¹ ^ 2 * K z * ((-(h * z)) ^ 2 * ((1 / 2) * r'' t * f t + r' t * f' t))) =
            fun z ↦ ((1 / 2) * r'' t * f t + r' t * f' t) * (z ^ 2 * K z) := by
        ext z; field_simp [hh.ne']
      have hf_ne : f t ≠ 0 := (lt_of_lt_of_le hf_min_pos (hf_bounds t ht01).1).ne'
      rw [heq, intervalIntegral.integral_const_mul, hKz2_int]
      unfold nwAsympBiasCoeff
      field_simp [hf_ne]
    have hii1 :
        IntervalIntegrable (fun z ↦ h⁻¹ ^ 2 * K z * (-(h * z) * r' t * f t)) volume (-1) 1 := by
      have : Continuous (fun z ↦ h⁻¹ ^ 2 * K z * (-(h * z) * r' t * f t)) := by fun_prop
      exact this.intervalIntegrable (-1) 1
    have hii2 :
        IntervalIntegrable
          (fun z ↦ h⁻¹ ^ 2 * K z * ((-(h * z)) ^ 2 * ((1 / 2) * r'' t * f t + r' t * f' t)))
          volume (-1) 1 := by
      have : Continuous
          (fun z ↦ h⁻¹ ^ 2 * K z * ((-(h * z)) ^ 2 * ((1 / 2) * r'' t * f t + r' t * f' t))) := by
        fun_prop
      exact this.intervalIntegrable (-1) 1
    have hsplit :
        ∫ z in (-1 : ℝ)..1, h⁻¹ ^ 2 * K z *
            (-(h * z) * r' t * f t + (-(h * z)) ^ 2 * ((1 / 2) * r'' t * f t + r' t * f' t)) =
          (∫ z in (-1 : ℝ)..1, h⁻¹ ^ 2 * K z * (-(h * z) * r' t * f t)) +
            ∫ z in (-1 : ℝ)..1,
              h⁻¹ ^ 2 * K z * ((-(h * z)) ^ 2 * ((1 / 2) * r'' t * f t + r' t * f' t)) := by
      rw [← intervalIntegral.integral_add hii1 hii2]
      refine intervalIntegral.integral_congr fun z _ ↦ ?_
      ring
    rw [hsplit, h_lin, h_quad, zero_add]
  have hcont_err :
      |(∫ z in (-1 : ℝ)..1, h⁻¹ ^ 2 * K z * (r (t - h * z) - r t) * f (t - h * z)) -
          f t * nwAsympBiasCoeff r' r'' f f' K t| ≤
        ((1 / 2) * f_max + M_r') * η + (1 / 2) * M_r'' * M_f' * h := by
    have hii_main :
        IntervalIntegrable
          (fun z ↦ h⁻¹ ^ 2 * K z * (r (t - h * z) - r t) * f (t - h * z)) volume (-1) 1 := by
      have : Continuous (fun z ↦ h⁻¹ ^ 2 * K z * (r (t - h * z) - r t) * f (t - h * z)) := by
        fun_prop
      exact this.intervalIntegrable (-1) 1
    have hii_asymp :
        IntervalIntegrable
          (fun z ↦ h⁻¹ ^ 2 * K z *
            (-(h * z) * r' t * f t + (-(h * z)) ^ 2 * ((1 / 2) * r'' t * f t + r' t * f' t)))
          volume (-1) 1 := by
      have : Continuous
          (fun z ↦ h⁻¹ ^ 2 * K z *
            (-(h * z) * r' t * f t + (-(h * z)) ^ 2 * ((1 / 2) * r'' t * f t + r' t * f' t))) := by
        fun_prop
      exact this.intervalIntegrable (-1) 1
    rw [h_asymp_int, ← intervalIntegral.integral_sub hii_main hii_asymp]
    have h_abs :
        |∫ z in (-1 : ℝ)..1,
            (h⁻¹ ^ 2 * K z * (r (t - h * z) - r t) * f (t - h * z) -
              h⁻¹ ^ 2 * K z * (-(h * z) * r' t * f t +
                (-(h * z)) ^ 2 * ((1 / 2) * r'' t * f t + r' t * f' t)))| ≤
          ∫ z in (-1 : ℝ)..1,
            |h⁻¹ ^ 2 * K z * (r (t - h * z) - r t) * f (t - h * z) -
              h⁻¹ ^ 2 * K z * (-(h * z) * r' t * f t +
                (-(h * z)) ^ 2 * ((1 / 2) * r'' t * f t + r' t * f' t))| :=
      intervalIntegral.abs_integral_le_integral_abs (by norm_num)
    set C_err : ℝ := ((1 / 2) * f_max + M_r') * η + (1 / 2) * M_r'' * M_f' * h
    have h_mono :
        ∫ z in (-1 : ℝ)..1,
            |h⁻¹ ^ 2 * K z * (r (t - h * z) - r t) * f (t - h * z) -
              h⁻¹ ^ 2 * K z * (-(h * z) * r' t * f t +
                (-(h * z)) ^ 2 * ((1 / 2) * r'' t * f t + r' t * f' t))| ≤
          ∫ z in (-1 : ℝ)..1, C_err * K z := by
      refine intervalIntegral.integral_mono_on (by norm_num) ?_ ?_ fun z hz ↦ ?_
      · have : Continuous
            (fun z ↦ |h⁻¹ ^ 2 * K z * (r (t - h * z) - r t) * f (t - h * z) -
              h⁻¹ ^ 2 * K z * (-(h * z) * r' t * f t +
                (-(h * z)) ^ 2 * ((1 / 2) * r'' t * f t + r' t * f' t))|) := by
          fun_prop
        exact this.intervalIntegrable (-1) 1
      · exact (continuous_const.mul hK_cont).intervalIntegrable (-1) 1
      · set δ : ℝ := -(h * z)
        have hza : |z| ≤ 1 := abs_le.mpr hz
        have hδ_le : |δ| ≤ h := by
          dsimp only [δ]; rw [abs_neg, abs_mul, abs_of_pos hh]
          calc h * |z| ≤ h * 1 := mul_le_mul_of_nonneg_left hza hh.le
            _ = h := mul_one h
        have htδ_eq : t - h * z = t + δ := by dsimp only [δ]; ring
        have hz01 : t + δ ∈ Set.Icc (0 : ℝ) 1 := by
          rw [← htδ_eq]
          have hz_lo : -1 ≤ z := hz.1
          have hz_hi : z ≤ 1 := hz.2
          exact ⟨by nlinarith, by nlinarith⟩
        have hf_tδ_bdd : |f (t + δ)| ≤ f_max := by
          rw [abs_of_nonneg (lt_of_lt_of_le hf_min_pos (hf_bounds _ hz01).1).le]
          exact (hf_bounds _ hz01).2
        have hrem_f_le : |f (t + δ) - f t - δ * f' t| ≤ h * η := by
          rw [taylor_order1_rem hf_deriv hcont_f' t δ, abs_mul]
          have h_in :
              |∫ s in (0 : ℝ)..1, (f' (t + s * δ) - f' t)| ≤ ∫ _s in (0 : ℝ)..1, η := by
            have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
              (f := fun s ↦ f' (t + s * δ) - f' t) zero_le_one
            have h2 :
                ∫ s in (0 : ℝ)..1, |f' (t + s * δ) - f' t| ≤ ∫ _s in (0 : ℝ)..1, η := by
              refine intervalIntegral.integral_mono_on zero_le_one ?_ intervalIntegrable_const
                fun s hs ↦ ?_
              · exact ((hcont_f'.comp (continuous_const.add
                  (continuous_id.mul continuous_const))).sub continuous_const).abs
                  |>.intervalIntegrable 0 1
              · have hsδ01 : t + s * δ ∈ Set.Icc (0 : ℝ) 1 := by
                  have hs0 : 0 ≤ s := hs.1
                  have hs1 : s ≤ 1 := hs.2
                  have h_abs : |s * δ| ≤ h := by
                    rw [abs_mul, abs_of_nonneg hs0]
                    calc s * |δ| ≤ 1 * h := mul_le_mul hs1 hδ_le (abs_nonneg _) zero_le_one
                      _ = h := one_mul h
                  have h_le := abs_le.mp h_abs
                  exact ⟨by linarith [ht_lo, h_le.1], by linarith [ht_hi, h_le.2]⟩
                have h_dist : |(t + s * δ) - t| ≤ h := by
                  rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hs.1]
                  calc s * |δ| ≤ 1 * h := mul_le_mul hs.2 hδ_le (abs_nonneg _) zero_le_one
                    _ = h := one_mul h
                exact hmod_f' (t + s * δ) hsδ01 t ht01 h_dist
            exact h1.trans h2
          rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul] at h_in
          exact mul_le_mul hδ_le h_in (abs_nonneg _) hh.le
        have hrem_r_le : |r (t + δ) - r t - δ * r' t - (1 / 2) * δ ^ 2 * r'' t| ≤
            (1 / 2) * h ^ 2 * η := by
          rw [taylor_order2_rem hr' hr'' hcont_r'' t δ, abs_mul, abs_sq]
          have h_in :
              |∫ s in (0 : ℝ)..1, (1 - s) * (r'' (t + s * δ) - r'' t)| ≤
                ∫ s in (0 : ℝ)..1, (1 - s) * η := by
            have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
              (f := fun s ↦ (1 - s) * (r'' (t + s * δ) - r'' t)) zero_le_one
            have h2 :
                ∫ s in (0 : ℝ)..1, |(1 - s) * (r'' (t + s * δ) - r'' t)| ≤
                  ∫ s in (0 : ℝ)..1, (1 - s) * η := by
              refine intervalIntegral.integral_mono_on zero_le_one ?_ ?_ fun s hs ↦ ?_
              · exact (((continuous_const.sub continuous_id).mul ((hcont_r''.comp
                  (continuous_const.add (continuous_id.mul continuous_const))).sub
                    continuous_const)).abs).intervalIntegrable 0 1
              · exact ((continuous_const.sub continuous_id).mul continuous_const
                  ).intervalIntegrable 0 1
              · have hsδ01 : t + s * δ ∈ Set.Icc (0 : ℝ) 1 := by
                  have h_abs : |s * δ| ≤ h := by
                    rw [abs_mul, abs_of_nonneg hs.1]
                    calc s * |δ| ≤ 1 * h := mul_le_mul hs.2 hδ_le (abs_nonneg _) zero_le_one
                      _ = h := one_mul h
                  have h_le := abs_le.mp h_abs
                  exact ⟨by linarith [ht_lo, h_le.1], by linarith [ht_hi, h_le.2]⟩
                have h_dist : |(t + s * δ) - t| ≤ h := by
                  rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hs.1]
                  calc s * |δ| ≤ 1 * h := mul_le_mul hs.2 hδ_le (abs_nonneg _) zero_le_one
                    _ = h := one_mul h
                rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hs.2)]
                exact mul_le_mul_of_nonneg_left (hmod_r'' _ hsδ01 t ht01 h_dist)
                  (sub_nonneg.mpr hs.2)
            exact h1.trans h2
          have h_half : ∫ s in (0 : ℝ)..1, (1 - s) * η = (1 / 2) * η := by
            have h_one_sub : ∫ s in (0 : ℝ)..1, (1 - s) = (1 : ℝ) / 2 := by
              have hsub :
                  ∫ s in (0 : ℝ)..1, (1 - s) =
                    (∫ _s in (0 : ℝ)..1, (1 : ℝ)) - ∫ s in (0 : ℝ)..1, s :=
                intervalIntegral.integral_sub intervalIntegrable_const
                  (continuous_id.intervalIntegrable 0 1)
              rw [hsub, intervalIntegral.integral_const, integral_id, smul_eq_mul]
              norm_num
            rw [intervalIntegral.integral_mul_const, h_one_sub]
          rw [h_half] at h_in
          have hδ2_le : δ ^ 2 ≤ h ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hδ_le 2
          calc δ ^ 2 * |∫ s in (0 : ℝ)..1, (1 - s) * (r'' (t + s * δ) - r'' t)|
              ≤ h ^ 2 * ((1 / 2) * η) :=
                mul_le_mul hδ2_le h_in (abs_nonneg _) (sq_nonneg _)
            _ = (1 / 2) * h ^ 2 * η := by ring
        have hf_diff_le : |f (t + δ) - f t| ≤ M_f' * h := by
          have hdist : |(t + δ) - t| ≤ h := by simpa only [add_sub_cancel_left] using hδ_le
          exact (lipschitz_on_Icc_of_hasDerivAt hf_deriv hMf' ht01 hz01).trans
            (mul_le_mul_of_nonneg_left hdist hMf'_nn)
        set rem_r : ℝ := r (t + δ) - r t - δ * r' t - (1 / 2) * δ ^ 2 * r'' t
        set rem_f : ℝ := f (t + δ) - f t - δ * f' t
        have h_alg :
            h⁻¹ ^ 2 * K z * (r (t - h * z) - r t) * f (t - h * z) -
                h⁻¹ ^ 2 * K z *
                  (-(h * z) * r' t * f t + (-(h * z)) ^ 2 * ((1 / 2) * r'' t * f t + r' t * f' t)) =
              h⁻¹ ^ 2 * K z * (rem_r * f (t + δ) + (δ * r' t) * rem_f +
                ((1 / 2) * δ ^ 2 * r'' t) * (f (t + δ) - f t)) := by
          rw [htδ_eq]
          dsimp only [rem_r, rem_f, δ]
          ring
        rw [h_alg, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hh.le) 2),
          abs_of_nonneg (hK_nonneg z)]
        have h_rem_tot :
            |rem_r * f (t + δ) + (δ * r' t) * rem_f +
                ((1 / 2) * δ ^ 2 * r'' t) * (f (t + δ) - f t)| ≤
              C_err * h ^ 2 := by
          have hδ2_le : δ ^ 2 ≤ h ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hδ_le 2
          calc _ ≤ |rem_r * f (t + δ) + (δ * r' t) * rem_f| +
                |((1 / 2) * δ ^ 2 * r'' t) * (f (t + δ) - f t)| := abs_add_le _ _
            _ ≤ |rem_r * f (t + δ)| + |(δ * r' t) * rem_f| +
                |((1 / 2) * δ ^ 2 * r'' t) * (f (t + δ) - f t)| := by
                linarith [abs_add_le (rem_r * f (t + δ)) ((δ * r' t) * rem_f)]
            _ = |rem_r| * |f (t + δ)| + (|δ| * |r' t|) * |rem_f| +
                ((1 / 2) * δ ^ 2 * |r'' t|) * |f (t + δ) - f t| := by
                simp only [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2),
                  abs_of_nonneg (sq_nonneg δ)]
            _ ≤ ((1 / 2) * h ^ 2 * η) * f_max + (h * M_r') * (h * η) +
                ((1 / 2) * h ^ 2 * M_r'') * (M_f' * h) := by
                refine add_le_add (add_le_add ?_ ?_) ?_
                · exact mul_le_mul hrem_r_le hf_tδ_bdd (abs_nonneg _) (by positivity)
                · exact mul_le_mul (mul_le_mul hδ_le (hMr' t ht01) (abs_nonneg _) hh.le)
                    hrem_f_le (abs_nonneg _) (by positivity)
                · exact mul_le_mul
                    (mul_le_mul (mul_le_mul_of_nonneg_left hδ2_le (by norm_num))
                      (hMr'' t ht01) (abs_nonneg _) (by positivity))
                    hf_diff_le (abs_nonneg _) (by positivity)
            _ = C_err * h ^ 2 := by dsimp only [C_err]; ring
        calc h⁻¹ ^ 2 * K z * |rem_r * f (t + δ) + (δ * r' t) * rem_f +
              ((1 / 2) * δ ^ 2 * r'' t) * (f (t + δ) - f t)|
            ≤ h⁻¹ ^ 2 * K z * (C_err * h ^ 2) :=
              mul_le_mul_of_nonneg_left h_rem_tot (mul_nonneg (sq_nonneg _) (hK_nonneg z))
          _ = C_err * K z := by field_simp [hh.ne']
    have h_rhs : ∫ z in (-1 : ℝ)..1, C_err * K z = C_err := by
      rw [intervalIntegral.integral_const_mul, hK1_int, mul_one]
    exact (h_abs.trans h_mono).trans_eq h_rhs
  have hriem_ub :
      (1 / 4) * L_g * ((u₁ - u₀) / (n : ℝ) + 2 / (n : ℝ) ^ 2) ≤
        2 * L_K * M_r' * (f_max / f_min) * ((n : ℝ) * h ^ 2)⁻¹ +
          2 * L_K * M_r' * f_min⁻¹ * (((n : ℝ) * h) * ((n : ℝ) * h ^ 2))⁻¹ := by
    have hL_g_nn : 0 ≤ L_g := by dsimp only [L_g]; positivity
    calc (1 / 4) * L_g * ((u₁ - u₀) / (n : ℝ) + 2 / (n : ℝ) ^ 2)
        ≤ (1 / 4) * L_g * (f_max * (2 * h) / (n : ℝ) + 2 / (n : ℝ) ^ 2) := by
          gcongr
      _ = 2 * L_K * M_r' * (f_max / f_min) * ((n : ℝ) * h ^ 2)⁻¹ +
            2 * L_K * M_r' * f_min⁻¹ * (((n : ℝ) * h) * ((n : ℝ) * h ^ 2))⁻¹ := by
          dsimp only [L_g]
          field_simp [hn_pos.ne', hh.ne', hf_min_pos.ne']
  rw [hsum_eq, hint_eq] at hriem
  calc |((n : ℝ) * h ^ 3)⁻¹ * ∑ i : Fin n,
            K ((t - nwQuantileGrid G n i) / h) * (r (nwQuantileGrid G n i) - r t) -
          f t * nwAsympBiasCoeff r' r'' f f' K t|
      ≤ |((n : ℝ) * h ^ 3)⁻¹ * ∑ i : Fin n,
            K ((t - nwQuantileGrid G n i) / h) * (r (nwQuantileGrid G n i) - r t) -
          ∫ z in (-1 : ℝ)..1, h⁻¹ ^ 2 * K z * (r (t - h * z) - r t) * f (t - h * z)| +
        |(∫ z in (-1 : ℝ)..1, h⁻¹ ^ 2 * K z * (r (t - h * z) - r t) * f (t - h * z)) -
          f t * nwAsympBiasCoeff r' r'' f f' K t| :=
        abs_sub_le (((n : ℝ) * h ^ 3)⁻¹ * ∑ i : Fin n,
            K ((t - nwQuantileGrid G n i) / h) * (r (nwQuantileGrid G n i) - r t))
          (∫ z in (-1 : ℝ)..1, h⁻¹ ^ 2 * K z * (r (t - h * z) - r t) * f (t - h * z))
          (f t * nwAsympBiasCoeff r' r'' f f' K t)
    _ ≤ (2 * L_K * M_r' * (f_max / f_min) * ((n : ℝ) * h ^ 2)⁻¹ +
            2 * L_K * M_r' * f_min⁻¹ * (((n : ℝ) * h) * ((n : ℝ) * h ^ 2))⁻¹) +
          (((1 / 2) * f_max + M_r') * η + (1 / 2) * M_r'' * M_f' * h) :=
        add_le_add (hriem.trans hriem_ub) hcont_err
    _ = ((1 / 2) * f_max + M_r') * η + (1 / 2) * M_r'' * M_f' * h +
          2 * L_K * M_r' * (f_max / f_min) * ((n : ℝ) * h ^ 2)⁻¹ +
          2 * L_K * M_r' * f_min⁻¹ * (((n : ℝ) * h) * ((n : ℝ) * h ^ 2))⁻¹ := by ring

private lemma nw_quantile_var_num_unif_bound {K F f f' G : ℝ → ℝ}
    {L_K f_min f_max M_f' a b h : ℝ} {n : ℕ}
    (hK_nonneg : ∀ u, 0 ≤ K u) (hK_lip : ∀ u v, |K u - K v| ≤ L_K * |u - v|)
    (hK_supp : ∀ u, 1 < |u| → K u = 0)
    (hF_deriv : ∀ u, HasDerivAt F (f u) u) (hf_deriv : ∀ u, HasDerivAt f (f' u) u)
    (hF0 : F 0 = 0) (hF1 : F 1 = 1) (hf_min_pos : 0 < f_min)
    (hf_bounds : ∀ u ∈ Set.Icc (0 : ℝ) 1, f_min ≤ f u ∧ f u ≤ f_max)
    (hG_right : ∀ u ∈ Set.Icc (0 : ℝ) 1, G u ∈ Set.Icc (0 : ℝ) 1 ∧ F (G u) = u)
    (hG_left : ∀ x ∈ Set.Icc (0 : ℝ) 1, G (F x) = x)
    (hMf' : ∀ u ∈ Set.Icc (0 : ℝ) 1, |f' u| ≤ M_f')
    (ha : 0 < a) (hb : b < 1) (hn : 0 < n) (hh : 0 < h) (hh_lt : h < min a (1 - b))
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    |((n : ℝ) * h)⁻¹ * ∑ i : Fin n, K ((t - nwQuantileGrid G n i) / h) ^ 2 -
        f t * kernelL2NormSq K| ≤
      M_f' * h * kernelL2NormSq K + 3 * L_K ^ 2 * (f_max / f_min) * ((n : ℝ) * h)⁻¹ +
        3 * L_K ^ 2 * f_min⁻¹ * (((n : ℝ) * h) ^ 2)⁻¹ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hha : h < a := lt_of_lt_of_le hh_lt (min_le_left _ _)
  have hhb : h < 1 - b := lt_of_lt_of_le hh_lt (min_le_right _ _)
  have ht_lo : 0 ≤ t - h := by linarith [ht.1]
  have ht_hi : t + h ≤ 1 := by linarith [ht.2]
  have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ha.le.trans ht.1, ht.2.trans hb.le⟩
  have hMf'_nn : 0 ≤ M_f' := (abs_nonneg _).trans (hMf' 0 ⟨le_rfl, zero_le_one⟩)
  obtain ⟨hL_K, hK_cont, hK_bdd, _, _, _, _⟩ := kernel_lipschitz_props hK_nonneg hK_lip hK_supp
  obtain ⟨_, hf_cont, hF_inc, hF_mem, hG_lip, _⟩ :=
    quantile_design_props hF_deriv hf_deriv hF0 hF1 hf_min_pos hf_bounds hG_right
  have hth_le : t - h ≤ t + h := by linarith
  have hlo01 : t - h ∈ Set.Icc (0 : ℝ) 1 := ⟨ht_lo, hth_le.trans ht_hi⟩
  have hhi01 : t + h ∈ Set.Icc (0 : ℝ) 1 := ⟨ht_lo.trans hth_le, ht_hi⟩
  set u₀ : ℝ := F (t - h)
  set u₁ : ℝ := F (t + h)
  have hu₀_mem : u₀ ∈ Set.Icc (0 : ℝ) 1 := hF_mem (t - h) hlo01
  have hu₁_mem : u₁ ∈ Set.Icc (0 : ℝ) 1 := hF_mem (t + h) hhi01
  have hu₀₁ : u₀ ≤ u₁ := by
    have hinc := (hF_inc (t - h) hlo01 (t + h) hhi01 hth_le).1
    have : 0 ≤ f_min * ((t + h) - (t - h)) := mul_nonneg hf_min_pos.le (by linarith)
    linarith
  have hu_diff : u₁ - u₀ ≤ f_max * (2 * h) := by
    have hinc := (hF_inc (t - h) hlo01 (t + h) hhi01 hth_le).2
    linarith
  let g : ℝ → ℝ := fun u ↦ h⁻¹ * K ((t - G u) / h) ^ 2
  let L_g : ℝ := 6 * L_K ^ 2 * f_min⁻¹ * h⁻¹ ^ 2
  have hg_lip : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      |g u - g v| ≤ L_g * |u - v| := by
    intro u hu v hv
    have h_eq :
        g u - g v = h⁻¹ * ((K ((t - G u) / h) - K ((t - G v) / h)) *
          (K ((t - G u) / h) + K ((t - G v) / h))) := by
      dsimp only [g]; ring
    have h_sum_bdd : |K ((t - G u) / h) + K ((t - G v) / h)| ≤ 6 * L_K := by
      rw [abs_of_nonneg (add_nonneg (hK_nonneg _) (hK_nonneg _))]
      linarith [hK_bdd ((t - G u) / h), hK_bdd ((t - G v) / h)]
    have h_sub : |(t - G u) / h - (t - G v) / h| = h⁻¹ * |G u - G v| := by
      rw [show (t - G u) / h - (t - G v) / h = h⁻¹ * (G v - G u) by ring,
        abs_mul, abs_of_pos (inv_pos.mpr hh), abs_sub_comm]
    rw [h_eq, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hh)]
    calc h⁻¹ * (|K ((t - G u) / h) - K ((t - G v) / h)| *
            |K ((t - G u) / h) + K ((t - G v) / h)|)
        ≤ h⁻¹ * ((L_K * (h⁻¹ * |G u - G v|)) * (6 * L_K)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul ((hK_lip _ _).trans_eq (by rw [h_sub]))
            h_sum_bdd (abs_nonneg _) (by positivity)) (inv_nonneg.mpr hh.le)
      _ ≤ h⁻¹ * ((L_K * (h⁻¹ * (f_min⁻¹ * |u - v|))) * (6 * L_K)) := by
          gcongr; exact hG_lip u hu v hv
      _ = L_g * |u - v| := by dsimp only [L_g]; ring
  have hg_supp : ∀ u ∈ Set.Icc (0 : ℝ) 1, u ∉ Set.Icc u₀ u₁ → g u = 0 := by
    intro u hu hu_not
    have hG_not : G u ∉ Set.Icc (t - h) (t + h) := by
      intro hmem
      apply hu_not
      have hGu01 : G u ∈ Set.Icc (0 : ℝ) 1 := (hG_right u hu).1
      have h1 := (hF_inc (t - h) hlo01 (G u) hGu01 hmem.1).1
      have h2 := (hF_inc (G u) hGu01 (t + h) hhi01 hmem.2).1
      rw [(hG_right u hu).2] at h1 h2
      have h1p : 0 ≤ f_min * (G u - (t - h)) := mul_nonneg hf_min_pos.le (sub_nonneg.mpr hmem.1)
      have h2p : 0 ≤ f_min * (t + h - G u) := mul_nonneg hf_min_pos.le (sub_nonneg.mpr hmem.2)
      exact ⟨by linarith, by linarith⟩
    have hgt : 1 < |(t - G u) / h| := by
      rw [abs_div, abs_of_pos hh, one_lt_div hh]
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hG_not
      rcases hG_not with hlt | hgt
      · rw [abs_of_pos (by linarith)]; linarith
      · rw [abs_of_neg (by linarith)]; linarith
    simp only [g, hK_supp _ hgt, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
  have hriem := midpoint_riemann_sum_err hn hg_lip hu₀_mem.1 hu₀₁ hu₁_mem.2 hg_supp
  have hsum_eq :
      (n : ℝ)⁻¹ * ∑ i : Fin n, g (((i.val : ℝ) + 1 / 2) / (n : ℝ)) =
        ((n : ℝ) * h)⁻¹ * ∑ i : Fin n, K ((t - nwQuantileGrid G n i) / h) ^ 2 := by
    simp only [g, nwQuantileGrid, ← Finset.mul_sum]
    ring
  have hint_eq :
      ∫ u in Set.Icc (0 : ℝ) 1, g u = ∫ z in (-1 : ℝ)..1, K z ^ 2 * f (t - h * z) := by
    let ψ : ℝ → ℝ := fun y ↦ K ((t - y) / h) ^ 2
    have hψ_cont : Continuous ψ :=
      (hK_cont.comp ((continuous_const.sub continuous_id).div_const h)).pow 2
    have hψ_supp : ∀ y ∈ Set.Icc (0 : ℝ) 1, y ∉ Set.Icc (t - h) (t + h) → ψ y = 0 := by
      intro y _ hy_not
      have hgt : 1 < |(t - y) / h| := by
        rw [abs_div, abs_of_pos hh, one_lt_div hh]
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hy_not
        rcases hy_not with hlt | hgt
        · rw [abs_of_pos (by linarith)]; linarith
        · rw [abs_of_neg (by linarith)]; linarith
      simp only [ψ, hK_supp _ hgt, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    have hcomp := integral_Icc_zero_one_comp_quantile hF_deriv hf_deriv hF0 hF1 hf_min_pos
      hf_bounds hG_right hG_left hh ht_lo ht_hi hψ_cont hψ_supp
    have hsimp : ∫ z in (-1 : ℝ)..1, ψ (t - h * z) * f (t - h * z) =
        ∫ z in (-1 : ℝ)..1, K z ^ 2 * f (t - h * z) := by
      refine intervalIntegral.integral_congr fun z _ ↦ ?_
      dsimp only [ψ]
      rw [show (t - (t - h * z)) / h = z by field_simp [hh.ne']; ring]
    exact hcomp.trans hsimp
  have hK2_int : ∫ z in (-1 : ℝ)..1, K z ^ 2 = kernelL2NormSq K := by
    have h := (integral_mul_kernel_eq_interval (θ := K) hK_supp).symm
    simpa [kernelL2NormSq, pow_two] using h
  have hcont_err :
      |(∫ z in (-1 : ℝ)..1, K z ^ 2 * f (t - h * z)) - f t * kernelL2NormSq K| ≤
        M_f' * h * kernelL2NormSq K := by
    have hf_const : f t * kernelL2NormSq K = ∫ z in (-1 : ℝ)..1, K z ^ 2 * f t := by
      rw [intervalIntegral.integral_mul_const, hK2_int]
      ring
    have hii1 : IntervalIntegrable (fun z ↦ K z ^ 2 * f (t - h * z)) volume (-1) 1 :=
      ((hK_cont.pow 2).mul (hf_cont.comp (continuous_const.sub
        (continuous_const.mul continuous_id)))).intervalIntegrable (-1) 1
    have hii2 : IntervalIntegrable (fun z ↦ K z ^ 2 * f t) volume (-1) 1 :=
      ((hK_cont.pow 2).mul continuous_const).intervalIntegrable (-1) 1
    rw [hf_const, ← intervalIntegral.integral_sub hii1 hii2]
    have h_abs :
        |∫ z in (-1 : ℝ)..1, (K z ^ 2 * f (t - h * z) - K z ^ 2 * f t)| ≤
          ∫ z in (-1 : ℝ)..1, |K z ^ 2 * f (t - h * z) - K z ^ 2 * f t| :=
      intervalIntegral.abs_integral_le_integral_abs (by norm_num)
    have h_mono :
        ∫ z in (-1 : ℝ)..1, |K z ^ 2 * f (t - h * z) - K z ^ 2 * f t| ≤
          ∫ z in (-1 : ℝ)..1, (M_f' * h) * K z ^ 2 := by
      refine intervalIntegral.integral_mono_on (by norm_num) ?_ ?_ fun z hz ↦ ?_
      · exact ((((hK_cont.pow 2).mul (hf_cont.comp (continuous_const.sub
          (continuous_const.mul continuous_id)))).sub ((hK_cont.pow 2).mul continuous_const)).abs
          ).intervalIntegrable (-1) 1
      · exact (continuous_const.mul (hK_cont.pow 2)).intervalIntegrable (-1) 1
      · have hz01 : t - h * z ∈ Set.Icc (0 : ℝ) 1 := by
          have hz_lo : -1 ≤ z := hz.1
          have hz_hi : z ≤ 1 := hz.2
          exact ⟨by nlinarith, by nlinarith⟩
        have hlip_f : |f (t - h * z) - f t| ≤ M_f' * |(t - h * z) - t| :=
          lipschitz_on_Icc_of_hasDerivAt hf_deriv hMf' ht01 hz01
        have hdist : |(t - h * z) - t| ≤ h := by
          rw [show (t - h * z) - t = -(h * z) by ring, abs_neg, abs_mul, abs_of_pos hh]
          have hza : |z| ≤ 1 := abs_le.mpr hz
          calc h * |z| ≤ h * 1 := mul_le_mul_of_nonneg_left hza hh.le
            _ = h := mul_one h
        calc |K z ^ 2 * f (t - h * z) - K z ^ 2 * f t|
            = K z ^ 2 * |f (t - h * z) - f t| := by
              rw [show K z ^ 2 * f (t - h * z) - K z ^ 2 * f t = K z ^ 2 * (f (t - h * z) - f t)
                  by ring, abs_mul, abs_of_nonneg (sq_nonneg _)]
          _ ≤ K z ^ 2 * (M_f' * h) :=
              mul_le_mul_of_nonneg_left (hlip_f.trans (mul_le_mul_of_nonneg_left hdist hMf'_nn))
                (sq_nonneg _)
          _ = (M_f' * h) * K z ^ 2 := by ring
    have h_rhs : ∫ z in (-1 : ℝ)..1, (M_f' * h) * K z ^ 2 = M_f' * h * kernelL2NormSq K := by
      rw [intervalIntegral.integral_const_mul, hK2_int]
    exact (h_abs.trans h_mono).trans_eq h_rhs
  have hriem_ub :
      (1 / 4) * L_g * ((u₁ - u₀) / (n : ℝ) + 2 / (n : ℝ) ^ 2) ≤
        3 * L_K ^ 2 * (f_max / f_min) * ((n : ℝ) * h)⁻¹ +
          3 * L_K ^ 2 * f_min⁻¹ * (((n : ℝ) * h) ^ 2)⁻¹ := by
    have hL_g_nn : 0 ≤ L_g := by dsimp only [L_g]; positivity
    calc (1 / 4) * L_g * ((u₁ - u₀) / (n : ℝ) + 2 / (n : ℝ) ^ 2)
        ≤ (1 / 4) * L_g * (f_max * (2 * h) / (n : ℝ) + 2 / (n : ℝ) ^ 2) := by
          gcongr
      _ = 3 * L_K ^ 2 * (f_max / f_min) * ((n : ℝ) * h)⁻¹ +
            3 * L_K ^ 2 * f_min⁻¹ * (((n : ℝ) * h) ^ 2)⁻¹ := by
          dsimp only [L_g]
          field_simp [hn_pos.ne', hh.ne', hf_min_pos.ne']
          ring
  rw [hsum_eq, hint_eq] at hriem
  calc |((n : ℝ) * h)⁻¹ * ∑ i : Fin n, K ((t - nwQuantileGrid G n i) / h) ^ 2 -
          f t * kernelL2NormSq K|
      ≤ |((n : ℝ) * h)⁻¹ * ∑ i : Fin n, K ((t - nwQuantileGrid G n i) / h) ^ 2 -
            ∫ z in (-1 : ℝ)..1, K z ^ 2 * f (t - h * z)| +
          |(∫ z in (-1 : ℝ)..1, K z ^ 2 * f (t - h * z)) - f t * kernelL2NormSq K| :=
        abs_sub_le (((n : ℝ) * h)⁻¹ * ∑ i : Fin n, K ((t - nwQuantileGrid G n i) / h) ^ 2)
          (∫ z in (-1 : ℝ)..1, K z ^ 2 * f (t - h * z)) (f t * kernelL2NormSq K)
    _ ≤ (3 * L_K ^ 2 * (f_max / f_min) * ((n : ℝ) * h)⁻¹ +
            3 * L_K ^ 2 * f_min⁻¹ * (((n : ℝ) * h) ^ 2)⁻¹) + M_f' * h * kernelL2NormSq K :=
        add_le_add (hriem.trans hriem_ub) hcont_err
    _ = M_f' * h * kernelL2NormSq K + 3 * L_K ^ 2 * (f_max / f_min) * ((n : ℝ) * h)⁻¹ +
          3 * L_K ^ 2 * f_min⁻¹ * (((n : ℝ) * h) ^ 2)⁻¹ := by ring

/-- **Asymptotic Pointwise MSE Expansion for Nadaraya–Watson Regression**
(Wasserman, Theorem 20.21):
On a fixed quantile design `x_i = G((i + 1/2) / n)` with smooth positive design density
`f ≥ f_min > 0` on `[0, 1]`, Lipschitz compactly supported kernel `K` on `[-1, 1]` with
`∫ K = 1` and `∫ z K(z) = 0`, `C²` regression function `r`, homoscedastic independent zero-mean
errors `ε_i` with `Var(ε_i) = σ²`, interior interval `[a, b] ⊆ (0, 1)`, and bandwidth schedule
`h n → 0⁺` with `n h_n^2 → ∞`:
1. The kernel density denominator `p̂_n(t) = (n h_n)⁻¹ ∑_i K((t - x_i) / h_n)` converges
   uniformly to `f(t)` on `[a, b]` and is eventually strictly positive on `[a, b]`.
2. The scaled bias `(∑_i l_i(t) r(x_i) - r(t)) / h_n^2` converges uniformly on `[a, b]` to
   `(1/2) μ₂(K) (r''(t) + 2 r'(t) f'(t) / f(t))`.
3. The scaled variance `n h_n Var(r̂_n(t))` converges uniformly on `[a, b]` to
   `σ² R(K) / f(t)`. -/
theorem nadarayaWatson_asymptotic_mse {K : ℝ → ℝ} {L_K : ℝ}
    (hK_nonneg : ∀ u, 0 ≤ K u) (hK_lip : ∀ u v, |K u - K v| ≤ L_K * |u - v|)
    (hK_supp : ∀ u, 1 < |u| → K u = 0) (hK1 : ∫ u, K u = 1) (hK_symm : ∫ z, z * K z = 0)
    {F f f' G : ℝ → ℝ} {f_min f_max : ℝ}
    (hF_deriv : ∀ u, HasDerivAt F (f u) u) (hf_deriv : ∀ u, HasDerivAt f (f' u) u)
    (hcont_f' : Continuous f') (hF0 : F 0 = 0) (hF1 : F 1 = 1) (hf_min_pos : 0 < f_min)
    (hf_bounds : ∀ u ∈ Set.Icc (0 : ℝ) 1, f_min ≤ f u ∧ f u ≤ f_max)
    (hG_right : ∀ u ∈ Set.Icc (0 : ℝ) 1, G u ∈ Set.Icc (0 : ℝ) 1 ∧ F (G u) = u)
    (hG_left : ∀ x ∈ Set.Icc (0 : ℝ) 1, G (F x) = x)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    {r r' r'' : ℝ → ℝ} (hr' : ∀ u, HasDerivAt r (r' u) u) (hr'' : ∀ u, HasDerivAt r' (r'' u) u)
    (hcont_r'' : Continuous r'')
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ε : ∀ n, Fin n → Ω → ℝ) (hε_mem : ∀ n i, MemLp (ε n i) 2 P)
    (hε_indep : ∀ n, iIndepFun (ε n) P) (hε_mean : ∀ n i, P[ε n i] = 0)
    {σ : ℝ} (hε_var : ∀ n i, Var[ε n i; P] = σ ^ 2)
    (h : ℕ → ℝ) (hh_pos : ∀ᶠ n in atTop, 0 < h n) (hh_zero : Tendsto h atTop (𝓝 0))
    (hnh2_top : Tendsto (fun n : ℕ ↦ (n : ℝ) * h n ^ 2) atTop atTop) :
    Tendsto (fun n : ℕ ↦ ⨆ t : Set.Icc a b,
        |((n : ℝ) * h n)⁻¹ * ∑ i : Fin n, K ((t.val - nwQuantileGrid G n i) / h n) - f t.val|)
      atTop (𝓝 0) ∧
    (∀ᶠ n : ℕ in atTop, ∀ t ∈ Set.Icc a b,
        0 < ((n : ℝ) * h n)⁻¹ * ∑ i : Fin n, K ((t - nwQuantileGrid G n i) / h n)) ∧
    Tendsto (fun n : ℕ ↦ ⨆ t : Set.Icc a b,
        |(∑ i : Fin n, nwWeight K (h n) (nwQuantileGrid G n) t.val i *
            r (nwQuantileGrid G n i) - r t.val) / (h n) ^ 2 -
          nwAsympBiasCoeff r' r'' f f' K t.val|)
      atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ ↦ ⨆ t : Set.Icc a b,
        |(n : ℝ) * h n * Var[fun ω ↦ nadarayaWatson K (h n) (nwQuantileGrid G n)
            (fun i ↦ r (nwQuantileGrid G n i) + ε n i ω) t.val; P] -
          σ ^ 2 * kernelL2NormSq K / f t.val|)
      atTop (𝓝 0) := by
  have : Nonempty (Set.Icc a b) := ⟨⟨a, Set.left_mem_Icc.mpr hab⟩⟩
  have h01_ne : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, le_rfl, zero_le_one⟩
  have hr'_cont : Continuous r' := continuous_iff_continuousAt.mpr fun u ↦ (hr'' u).continuousAt
  obtain ⟨xf, _, hxf⟩ :=
    isCompact_Icc.exists_isMaxOn h01_ne (continuous_abs.comp hcont_f').continuousOn
  obtain ⟨xr1, _, hxr1⟩ :=
    isCompact_Icc.exists_isMaxOn h01_ne (continuous_abs.comp hr'_cont).continuousOn
  obtain ⟨xr2, _, hxr2⟩ :=
    isCompact_Icc.exists_isMaxOn h01_ne (continuous_abs.comp hcont_r'').continuousOn
  set M_f' : ℝ := |f' xf|
  set M_r' : ℝ := |r' xr1|
  set M_r'' : ℝ := |r'' xr2|
  have hMf' (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) : |f' u| ≤ M_f' := hxf hu
  have hMr' (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) : |r' u| ≤ M_r' := hxr1 hu
  have hMr'' (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) : |r'' u| ≤ M_r'' := hxr2 hu
  have hf_max_pos : 0 < f_max :=
    (lt_of_lt_of_le hf_min_pos (hf_bounds 0 ⟨le_rfl, zero_le_one⟩).1).trans_le
      (hf_bounds 0 ⟨le_rfl, zero_le_one⟩).2
  have hL_K_nn : 0 ≤ L_K := (kernel_lipschitz_props hK_nonneg hK_lip hK_supp).1
  have hδ0_pos : 0 < min a (1 - b) := lt_min ha (sub_pos.mpr hb)
  have hh_lt : ∀ᶠ n in atTop, h n < min a (1 - b) :=
    (tendsto_order.1 hh_zero).2 _ hδ0_pos
  have hh_le1 : ∀ᶠ n in atTop, h n ≤ 1 :=
    ((tendsto_order.1 hh_zero).2 1 zero_lt_one).mono fun _ hn ↦ hn.le
  have hnh_top : Tendsto (fun n : ℕ ↦ (n : ℝ) * h n) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hnh2_top
    filter_upwards [hh_pos, hh_le1] with n hhn hh1
    have hsq : h n ^ 2 ≤ h n := by
      rw [sq]
      exact mul_le_of_le_one_right hhn.le hh1
    exact mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg n)
  have hnh_inv : Tendsto (fun n : ℕ ↦ ((n : ℝ) * h n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hnh_top
  have hnh2_inv : Tendsto (fun n : ℕ ↦ ((n : ℝ) * h n ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hnh2_top
  let E_den : ℕ → ℝ := fun n ↦
    M_f' * h n + (1 / 2) * L_K * (f_max / f_min) * ((n : ℝ) * h n)⁻¹ +
      (1 / 2) * L_K * f_min⁻¹ * (((n : ℝ) * h n) ^ 2)⁻¹
  have hEden_tend : Tendsto E_den atTop (𝓝 0) := by
    have h1 := hh_zero.const_mul M_f'
    have h2 := hnh_inv.const_mul ((1 / 2) * L_K * (f_max / f_min))
    have h3 := (hnh_inv.pow 2).const_mul ((1 / 2) * L_K * f_min⁻¹)
    simpa only [E_den, inv_pow, add_zero, mul_zero, zero_pow two_ne_zero] using (h1.add h2).add h3
  have hden_ev_bound :
      ∀ᶠ n : ℕ in atTop, ∀ t ∈ Set.Icc a b,
        |((n : ℝ) * h n)⁻¹ * ∑ i : Fin n, K ((t - nwQuantileGrid G n i) / h n) - f t| ≤
          E_den n := by
    filter_upwards [eventually_ge_atTop 1, hh_pos, hh_lt] with n hn1 hhn hhl t ht
    exact nw_quantile_denom_unif_bound hK_nonneg hK_lip hK_supp hK1 hF_deriv hf_deriv hF0 hF1
      hf_min_pos hf_bounds hG_right hG_left hMf' ha hb (by omega) hhn hhl ht
  have hden_tend :
      Tendsto (fun n : ℕ ↦ ⨆ t : Set.Icc a b,
          |((n : ℝ) * h n)⁻¹ * ∑ i : Fin n, K ((t.val - nwQuantileGrid G n i) / h n) - f t.val|)
        atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hEden_tend
      (Eventually.of_forall fun _ ↦ Real.iSup_nonneg fun _ ↦ abs_nonneg _) ?_
    filter_upwards [hden_ev_bound] with n hn_b
    exact ciSup_le fun t ↦ hn_b t.val t.property
  have hden_pos_ev :
      ∀ᶠ n : ℕ in atTop, ∀ t ∈ Set.Icc a b,
        f_min / 2 ≤ ((n : ℝ) * h n)⁻¹ * ∑ i : Fin n, K ((t - nwQuantileGrid G n i) / h n) ∧
          ((n : ℝ) * h n)⁻¹ * ∑ i : Fin n, K ((t - nwQuantileGrid G n i) / h n) ≤
            f_max + f_min / 2 := by
    have hEden_half : ∀ᶠ n in atTop, E_den n ≤ f_min / 2 :=
      ((tendsto_order.1 hEden_tend).2 (f_min / 2) (by positivity)).mono fun _ hle ↦ hle.le
    filter_upwards [hden_ev_bound, hEden_half] with n hbn hEh t ht
    have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ha.le.trans ht.1, ht.2.trans hb.le⟩
    have h_abs := abs_le.mp ((hbn t ht).trans hEh)
    constructor <;> linarith [(hf_bounds t ht01).1, (hf_bounds t ht01).2]
  have hden_pos :
      ∀ᶠ n : ℕ in atTop, ∀ t ∈ Set.Icc a b,
        0 < ((n : ℝ) * h n)⁻¹ * ∑ i : Fin n, K ((t - nwQuantileGrid G n i) / h n) := by
    filter_upwards [hden_pos_ev] with n hn t ht
    exact lt_of_lt_of_le (by positivity) (hn t ht).1
  have hbias_tend :
      Tendsto (fun n ↦ ⨆ t : Set.Icc a b,
          |(∑ i : Fin n, nwWeight K (h n) (nwQuantileGrid G n) t.val i *
              r (nwQuantileGrid G n i) - r t.val) / (h n) ^ 2 -
            nwAsympBiasCoeff r' r'' f f' K t.val|)
        atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε_lim hε_pos
    have hμ2_nn : 0 ≤ kernelSecondMoment K :=
      integral_nonneg fun z ↦ mul_nonneg (sq_nonneg z) (hK_nonneg z)
    set M_β : ℝ := (1 / 2) * kernelSecondMoment K * (M_r'' + 2 * M_r' * M_f' / f_min)
    have hM_β_nn : 0 ≤ M_β := by
      have h1 : 0 ≤ M_r'' := (abs_nonneg _).trans (hMr'' 0 ⟨le_rfl, zero_le_one⟩)
      have h2 : 0 ≤ M_r' := (abs_nonneg _).trans (hMr' 0 ⟨le_rfl, zero_le_one⟩)
      have h3 : 0 ≤ M_f' := (abs_nonneg _).trans (hMf' 0 ⟨le_rfl, zero_le_one⟩)
      positivity
    have hβ_bdd {t : ℝ} (ht : t ∈ Set.Icc a b) : |nwAsympBiasCoeff r' r'' f f' K t| ≤ M_β := by
      have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ha.le.trans ht.1, ht.2.trans hb.le⟩
      have hft_ge : f_min ≤ f t := (hf_bounds t ht01).1
      have hft_pos : 0 < f t := lt_of_lt_of_le hf_min_pos hft_ge
      unfold nwAsympBiasCoeff
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_of_nonneg hμ2_nn]
      have h_in : |r'' t + 2 * r' t * f' t / f t| ≤ M_r'' + 2 * M_r' * M_f' / f_min := by
        calc |r'' t + 2 * r' t * f' t / f t|
            ≤ |r'' t| + |2 * r' t * f' t / f t| := abs_add_le _ _
          _ = |r'' t| + 2 * |r' t| * |f' t| / f t := by
              rw [abs_div, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
                abs_of_pos hft_pos]
          _ ≤ M_r'' + 2 * M_r' * M_f' / f_min := by
              refine add_le_add (hMr'' t ht01) ?_
              have hnum : 2 * |r' t| * |f' t| ≤ 2 * M_r' * M_f' := by
                have h1 : 0 ≤ M_r' := (abs_nonneg _).trans (hMr' 0 ⟨le_rfl, zero_le_one⟩)
                gcongr <;> [exact hMr' t ht01; exact hMf' t ht01]
              exact div_le_div₀ (by positivity) hnum hf_min_pos hft_ge
      exact mul_le_mul_of_nonneg_left h_in (by positivity)
    set C_η : ℝ := (1 / 2) * f_max + M_r'
    have hCη_pos : 0 < C_η := by
      have : 0 ≤ M_r' := (abs_nonneg _).trans (hMr' 0 ⟨le_rfl, zero_le_one⟩)
      positivity
    set η : ℝ := ε_lim * f_min / (8 * C_η)
    have hη_pos : 0 < η := by positivity
    have huc_f' : UniformContinuousOn f' (Set.Icc (0 : ℝ) 1) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hcont_f'.continuousOn
    have huc_r'' : UniformContinuousOn r'' (Set.Icc (0 : ℝ) 1) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hcont_r''.continuousOn
    rw [Metric.uniformContinuousOn_iff] at huc_f' huc_r''
    obtain ⟨δ₁, hδ₁_pos, huc1⟩ := huc_f' η hη_pos
    obtain ⟨δ₂, hδ₂_pos, huc2⟩ := huc_r'' η hη_pos
    set δ : ℝ := min δ₁ δ₂
    have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
    have h_tail :
        Tendsto (fun n ↦ (2 / f_min) * ((1 / 2) * M_r'' * M_f' * h n +
            2 * L_K * M_r' * (f_max / f_min) * ((n : ℝ) * h n ^ 2)⁻¹ +
            2 * L_K * M_r' * f_min⁻¹ * (((n : ℝ) * h n) * ((n : ℝ) * h n ^ 2))⁻¹ +
            M_β * E_den n))
          atTop (𝓝 0) := by
      have t1 := hh_zero.const_mul ((1 / 2) * M_r'' * M_f')
      have t2 := hnh2_inv.const_mul (2 * L_K * M_r' * (f_max / f_min))
      have t3 := (hnh_inv.mul hnh2_inv).const_mul (2 * L_K * M_r' * f_min⁻¹)
      have t4 := hEden_tend.const_mul M_β
      simpa only [mul_inv, add_zero, mul_zero] using
        (((t1.add t2).add t3).add t4).const_mul (2 / f_min)
    have h_ev :
        ∀ᶠ n in atTop,
          1 ≤ n ∧ 0 < h n ∧ h n < min a (1 - b) ∧ h n < δ ∧
            (∀ t ∈ Set.Icc a b,
              f_min / 2 ≤ ((n : ℝ) * h n)⁻¹ * ∑ i : Fin n, K ((t - nwQuantileGrid G n i) / h n) ∧
                |((n : ℝ) * h n)⁻¹ * ∑ i : Fin n, K ((t - nwQuantileGrid G n i) / h n) - f t| ≤
                  E_den n) ∧
            (2 / f_min) * ((1 / 2) * M_r'' * M_f' * h n +
              2 * L_K * M_r' * (f_max / f_min) * ((n : ℝ) * h n ^ 2)⁻¹ +
              2 * L_K * M_r' * f_min⁻¹ * (((n : ℝ) * h n) * ((n : ℝ) * h n ^ 2))⁻¹ +
              M_β * E_den n) < ε_lim / 4 := by
      filter_upwards [eventually_ge_atTop 1, hh_pos, hh_lt,
        (tendsto_order.1 hh_zero).2 δ hδ_pos, hden_pos_ev, hden_ev_bound,
        (tendsto_order.1 h_tail).2 (ε_lim / 4) (by positivity)] with
        n hn1 hhn hhl hhd hdp hdb htl
      exact ⟨hn1, hhn, hhl, hhd, fun t ht ↦ ⟨(hdp t ht).1, hdb t ht⟩, htl⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp h_ev
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨hn1, hhn, hhl, hhd, hdp_n, htl⟩ := hN n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hmod_f' :
        ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, |x - y| ≤ h n → |f' x - f' y| ≤ η :=
      fun x hx y hy hxy ↦
        (huc1 x hx y hy (hxy.trans_lt (hhd.trans_le (min_le_left _ _)))).le
    have hmod_r'' :
        ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, |x - y| ≤ h n → |r'' x - r'' y| ≤ η :=
      fun x hx y hy hxy ↦
        (huc2 x hx y hy (hxy.trans_lt (hhd.trans_le (min_le_right _ _)))).le
    have h_pt (t : Set.Icc a b) :
        |(∑ i : Fin n, nwWeight K (h n) (nwQuantileGrid G n) t.val i *
            r (nwQuantileGrid G n i) - r t.val) / (h n) ^ 2 -
          nwAsympBiasCoeff r' r'' f f' K t.val| ≤ ε_lim / 2 := by
      set x := nwQuantileGrid G n
      set phat : ℝ := ((n : ℝ) * h n)⁻¹ * ∑ i : Fin n, K ((t.val - x i) / h n)
      set Nhat : ℝ :=
        ((n : ℝ) * h n ^ 3)⁻¹ * ∑ i : Fin n, K ((t.val - x i) / h n) * (r (x i) - r t.val)
      have hphat_ge : f_min / 2 ≤ phat := (hdp_n t.val t.property).1
      have hphat_pos : 0 < phat := lt_of_lt_of_le (by positivity) hphat_ge
      have hsumK_ne : ∑ j : Fin n, K ((t.val - x j) / h n) ≠ 0 := by
        intro h0
        have : phat = 0 := by simp [phat, h0]
        linarith
      have hsum_w : ∑ i : Fin n, nwWeight K (h n) x t.val i = 1 := sum_nwWeight_eq_one hsumK_ne
      have h_bias_eq :
          (∑ i : Fin n, nwWeight K (h n) x t.val i * r (x i) - r t.val) / (h n) ^ 2 =
            Nhat / phat := by
        have h1 :
            ∑ i : Fin n, nwWeight K (h n) x t.val i * r (x i) - r t.val =
              ∑ i : Fin n, nwWeight K (h n) x t.val i * (r (x i) - r t.val) := by
          calc _ = ∑ i : Fin n, nwWeight K (h n) x t.val i * r (x i) -
                (∑ i : Fin n, nwWeight K (h n) x t.val i) * r t.val := by rw [hsum_w, one_mul]
            _ = _ := by
                rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                ring
        rw [h1]
        have h2 :
            ∑ i : Fin n, nwWeight K (h n) x t.val i * (r (x i) - r t.val) =
              (∑ i : Fin n, K ((t.val - x i) / h n) * (r (x i) - r t.val)) /
                ∑ j : Fin n, K ((t.val - x j) / h n) := by
          unfold nwWeight
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
        rw [h2]
        dsimp only [Nhat, phat]
        field_simp [hn_pos.ne', hhn.ne', hsumK_ne]
      have h_diff_eq :
          Nhat / phat - nwAsympBiasCoeff r' r'' f f' K t.val =
            ((Nhat - f t.val * nwAsympBiasCoeff r' r'' f f' K t.val) +
              nwAsympBiasCoeff r' r'' f f' K t.val * (f t.val - phat)) / phat := by
        field_simp [hphat_pos.ne']
        ring
      have hnum_b := nw_quantile_bias_num_unif_bound hK_nonneg hK_lip hK_supp hK1 hK_symm hF_deriv
        hf_deriv hcont_f' hF0 hF1 hf_min_pos hf_bounds hG_right hG_left hr' hr'' hcont_r''
        hMf' hMr' hMr'' hη_pos.le hmod_f' hmod_r'' ha hb
        (Nat.zero_lt_one.trans_le hn1) hhn hhl t.property
      have hden_b : |f t.val - phat| ≤ E_den n := by
        rw [abs_sub_comm]; exact (hdp_n t.val t.property).2
      have hphat_inv : phat⁻¹ ≤ 2 / f_min := by
        rw [show (2 : ℝ) / f_min = (f_min / 2)⁻¹ by field_simp [hf_min_pos.ne']]
        exact inv_anti₀ (by positivity) hphat_ge
      rw [h_bias_eq, h_diff_eq, abs_div, abs_of_pos hphat_pos, div_eq_mul_inv, mul_comm _ phat⁻¹]
      calc phat⁻¹ * |(Nhat - f t.val * nwAsympBiasCoeff r' r'' f f' K t.val) +
              nwAsympBiasCoeff r' r'' f f' K t.val * (f t.val - phat)|
          ≤ (2 / f_min) * (|Nhat - f t.val * nwAsympBiasCoeff r' r'' f f' K t.val| +
              |nwAsympBiasCoeff r' r'' f f' K t.val| * |f t.val - phat|) := by
            refine mul_le_mul hphat_inv ?_ (abs_nonneg _) (by positivity)
            calc _ ≤ |Nhat - f t.val * nwAsympBiasCoeff r' r'' f f' K t.val| +
                  |nwAsympBiasCoeff r' r'' f f' K t.val * (f t.val - phat)| := abs_add_le _ _
              _ = _ := by rw [abs_mul]
        _ ≤ (2 / f_min) * ((C_η * η + (1 / 2) * M_r'' * M_f' * h n +
                2 * L_K * M_r' * (f_max / f_min) * ((n : ℝ) * h n ^ 2)⁻¹ +
                2 * L_K * M_r' * f_min⁻¹ * (((n : ℝ) * h n) * ((n : ℝ) * h n ^ 2))⁻¹) +
                M_β * E_den n) := by
            refine mul_le_mul_of_nonneg_left (add_le_add hnum_b
              (mul_le_mul (hβ_bdd t.property) hden_b (abs_nonneg _) hM_β_nn)) (by positivity)
        _ = (2 / f_min) * (C_η * η) +
              (2 / f_min) * ((1 / 2) * M_r'' * M_f' * h n +
                2 * L_K * M_r' * (f_max / f_min) * ((n : ℝ) * h n ^ 2)⁻¹ +
                2 * L_K * M_r' * f_min⁻¹ * (((n : ℝ) * h n) * ((n : ℝ) * h n ^ 2))⁻¹ +
                M_β * E_den n) := by ring
        _ ≤ ε_lim / 4 + ε_lim / 4 := by
            refine add_le_add ?_ htl.le
            have heq : (2 / f_min) * (C_η * η) = ε_lim / 4 := by
              dsimp only [η]
              field_simp [hf_min_pos.ne', hCη_pos.ne']
              ring
            exact heq.le
        _ = ε_lim / 2 := by ring
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.iSup_nonneg fun _ ↦ abs_nonneg _)]
    exact (ciSup_le h_pt).trans_lt (by linarith)
  have hvar_tend :
      Tendsto (fun n : ℕ ↦ ⨆ t : Set.Icc a b,
          |(n : ℝ) * h n * Var[fun ω ↦ nadarayaWatson K (h n) (nwQuantileGrid G n)
              (fun i ↦ r (nwQuantileGrid G n i) + ε n i ω) t.val; P] -
            σ ^ 2 * kernelL2NormSq K / f t.val|)
        atTop (𝓝 0) := by
    let E_var : ℕ → ℝ := fun n ↦
      M_f' * h n * kernelL2NormSq K + 3 * L_K ^ 2 * (f_max / f_min) * ((n : ℝ) * h n)⁻¹ +
        3 * L_K ^ 2 * f_min⁻¹ * (((n : ℝ) * h n) ^ 2)⁻¹
    have hEvar_tend : Tendsto E_var atTop (𝓝 0) := by
      have h1 := hh_zero.const_mul M_f' |>.mul_const (kernelL2NormSq K)
      have h2 := hnh_inv.const_mul (3 * L_K ^ 2 * (f_max / f_min))
      have h3 := (hnh_inv.pow 2).const_mul (3 * L_K ^ 2 * f_min⁻¹)
      simpa only [E_var, inv_pow, add_zero, mul_zero, zero_mul, zero_pow two_ne_zero] using
        (h1.add h2).add h3
    set C_V : ℝ := 4 * σ ^ 2 / f_min ^ 3
    let B_var : ℕ → ℝ := fun n ↦
      C_V * (f_max * E_var n + kernelL2NormSq K * (2 * f_max + f_min / 2) * E_den n)
    have hBvar_tend : Tendsto B_var atTop (𝓝 0) := by
      have h1 := hEvar_tend.const_mul f_max
      have h2 := hEden_tend.const_mul (kernelL2NormSq K * (2 * f_max + f_min / 2))
      simpa only [B_var, add_zero, mul_zero] using (h1.add h2).const_mul C_V
    have hvar_ub :
        ∀ᶠ n : ℕ in atTop,
          ⨆ t : Set.Icc a b,
            |(n : ℝ) * h n * Var[fun ω ↦ nadarayaWatson K (h n) (nwQuantileGrid G n)
                (fun i ↦ r (nwQuantileGrid G n i) + ε n i ω) t.val; P] -
              σ ^ 2 * kernelL2NormSq K / f t.val| ≤ B_var n := by
      filter_upwards [eventually_ge_atTop 1, hh_pos, hh_lt, hden_pos_ev, hden_ev_bound] with
        n hn1 hhn hhl hdp_n hdb_n
      refine ciSup_le fun t ↦ ?_
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have ht01 : t.val ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨ha.le.trans t.property.1, t.property.2.trans hb.le⟩
      have hft_ge : f_min ≤ f t.val := (hf_bounds t.val ht01).1
      have hft_le : f t.val ≤ f_max := (hf_bounds t.val ht01).2
      have hft_pos : 0 < f t.val := lt_of_lt_of_le hf_min_pos hft_ge
      set x := nwQuantileGrid G n
      set phat : ℝ := ((n : ℝ) * h n)⁻¹ * ∑ i : Fin n, K ((t.val - x i) / h n)
      set Vhat : ℝ := ((n : ℝ) * h n)⁻¹ * ∑ i : Fin n, K ((t.val - x i) / h n) ^ 2
      have hphat_ge : f_min / 2 ≤ phat := (hdp_n t.val t.property).1
      have hphat_le : phat ≤ f_max + f_min / 2 := (hdp_n t.val t.property).2
      have hphat_pos : 0 < phat := lt_of_lt_of_le (by positivity) hphat_ge
      have hvar_eq :
          Var[fun ω ↦ nadarayaWatson K (h n) x (fun i ↦ r (x i) + ε n i ω) t.val; P] =
            ∑ i : Fin n, nwWeight K (h n) x t.val i ^ 2 * σ ^ 2 := by
        simp_rw [nadarayaWatson_eq_linearSmoother]
        have hv := (mse_linearSmoother (nwWeight K (h n) x t.val) r x (ε n) (hε_mem n)
          (hε_indep n) (hε_mean n) (r t.val)).2.1
        rw [hv]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hε_var n i]
      have hscaled_eq :
          (n : ℝ) * h n *
              Var[fun ω ↦ nadarayaWatson K (h n) x (fun i ↦ r (x i) + ε n i ω) t.val; P] =
            σ ^ 2 * Vhat / phat ^ 2 := by
        rw [hvar_eq]
        have h_sum_sq :
            ∑ i : Fin n, nwWeight K (h n) x t.val i ^ 2 * σ ^ 2 =
              σ ^ 2 * (∑ i : Fin n, K ((t.val - x i) / h n) ^ 2) /
                (∑ j : Fin n, K ((t.val - x j) / h n)) ^ 2 := by
          unfold nwWeight
          simp_rw [div_pow, div_mul_eq_mul_div, ← Finset.sum_div]
          rw [← Finset.sum_mul]
          ring
        rw [h_sum_sq]
        have hsumK_ne : ∑ j : Fin n, K ((t.val - x j) / h n) ≠ 0 := by
          intro h0; have : phat = 0 := by simp [phat, h0]
          linarith
        dsimp only [Vhat, phat]
        field_simp [hn_pos.ne', hhn.ne', hsumK_ne]
      have h_diff_eq :
          σ ^ 2 * Vhat / phat ^ 2 - σ ^ 2 * kernelL2NormSq K / f t.val =
            σ ^ 2 * ((Vhat - f t.val * kernelL2NormSq K) * f t.val +
              kernelL2NormSq K * (f t.val + phat) * (f t.val - phat)) / (phat ^ 2 * f t.val) := by
        field_simp [hphat_pos.ne', hft_pos.ne']
        ring
      have hV_b := nw_quantile_var_num_unif_bound hK_nonneg hK_lip hK_supp hF_deriv hf_deriv hF0
        hF1 hf_min_pos hf_bounds hG_right hG_left hMf' ha hb
        (Nat.zero_lt_one.trans_le hn1) hhn hhl t.property
      have hden_b : |f t.val - phat| ≤ E_den n := by
        rw [abs_sub_comm]; exact hdb_n t.val t.property
      have hden_lb : f_min ^ 3 / 4 ≤ phat ^ 2 * f t.val := by
        have h1 : (f_min / 2) ^ 2 ≤ phat ^ 2 := pow_le_pow_left₀ (by positivity) hphat_ge 2
        calc f_min ^ 3 / 4 = (f_min / 2) ^ 2 * f_min := by ring
          _ ≤ phat ^ 2 * f t.val := mul_le_mul h1 hft_ge (by positivity) (sq_nonneg _)
      have hR_nn : 0 ≤ kernelL2NormSq K := integral_nonneg fun _ ↦ sq_nonneg _
      have hfph_le : |f t.val + phat| ≤ 2 * f_max + f_min / 2 := by
        rw [abs_of_nonneg (add_nonneg hft_pos.le hphat_pos.le)]
        linarith
      rw [hscaled_eq, h_diff_eq, abs_div, abs_mul, abs_sq,
        abs_of_pos (mul_pos (sq_pos_of_pos hphat_pos) hft_pos)]
      calc σ ^ 2 * |(Vhat - f t.val * kernelL2NormSq K) * f t.val +
              kernelL2NormSq K * (f t.val + phat) * (f t.val - phat)| / (phat ^ 2 * f t.val)
          ≤ σ ^ 2 * (f_max * E_var n + kernelL2NormSq K * (2 * f_max + f_min / 2) * E_den n) /
              (f_min ^ 3 / 4) := by
            refine div_le_div₀ (by positivity) ?_ (by positivity) hden_lb
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg σ)
            calc _ ≤ |(Vhat - f t.val * kernelL2NormSq K) * f t.val| +
                  |kernelL2NormSq K * (f t.val + phat) * (f t.val - phat)| := abs_add_le _ _
              _ = |Vhat - f t.val * kernelL2NormSq K| * f t.val +
                  kernelL2NormSq K * |f t.val + phat| * |f t.val - phat| := by
                  rw [abs_mul, abs_mul, abs_mul, abs_of_pos hft_pos, abs_of_nonneg hR_nn]
              _ ≤ E_var n * f_max + kernelL2NormSq K * (2 * f_max + f_min / 2) * E_den n := by
                  refine add_le_add (mul_le_mul hV_b hft_le hft_pos.le (by positivity)) ?_
                  exact mul_le_mul (mul_le_mul_of_nonneg_left hfph_le hR_nn) hden_b
                    (abs_nonneg _) (by positivity)
              _ = _ := by ring
        _ = B_var n := by dsimp only [B_var, C_V]; ring
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hBvar_tend
      (Eventually.of_forall fun _ ↦ Real.iSup_nonneg fun _ ↦ abs_nonneg _) hvar_ub
  exact ⟨hden_tend, hden_pos, hbias_tend, hvar_tend⟩

/-- **Asymptotic MISE Expansion for Nadaraya–Watson Regression** (Wasserman, Theorem 20.21):
Under the hypotheses of `nadarayaWatson_asymptotic_mse`, the integrated MSE over `[a, b]` satisfies
1. `|∫_a^b MSE(r̂_n(t), r(t)) dt - nwAsympMISE(h_n)| / (h_n^4 + (n h_n)⁻¹) → 0`,
2. `∫_a^b MSE(r̂_n(t), r(t)) dt → 0`,
3. When `0 < c_bias := (1/4) μ₂(K)^2 ∫_a^b (r'' + 2 r' f' / f)^2` and `0 < σ`,
   `∫_a^b MSE(r̂_n(t), r(t)) dt / nwAsympMISE(h_n) → 1`. -/
theorem nadarayaWatson_asymptotic_mise {K : ℝ → ℝ} {L_K : ℝ}
    (hK_nonneg : ∀ u, 0 ≤ K u) (hK_lip : ∀ u v, |K u - K v| ≤ L_K * |u - v|)
    (hK_supp : ∀ u, 1 < |u| → K u = 0) (hK1 : ∫ u, K u = 1) (hK_symm : ∫ z, z * K z = 0)
    {F f f' G : ℝ → ℝ} {f_min f_max : ℝ}
    (hF_deriv : ∀ u, HasDerivAt F (f u) u) (hf_deriv : ∀ u, HasDerivAt f (f' u) u)
    (hcont_f' : Continuous f') (hF0 : F 0 = 0) (hF1 : F 1 = 1) (hf_min_pos : 0 < f_min)
    (hf_bounds : ∀ u ∈ Set.Icc (0 : ℝ) 1, f_min ≤ f u ∧ f u ≤ f_max)
    (hG_right : ∀ u ∈ Set.Icc (0 : ℝ) 1, G u ∈ Set.Icc (0 : ℝ) 1 ∧ F (G u) = u)
    (hG_left : ∀ x ∈ Set.Icc (0 : ℝ) 1, G (F x) = x)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    {r r' r'' : ℝ → ℝ} (hr' : ∀ u, HasDerivAt r (r' u) u) (hr'' : ∀ u, HasDerivAt r' (r'' u) u)
    (hcont_r'' : Continuous r'')
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ε : ∀ n, Fin n → Ω → ℝ) (hε_mem : ∀ n i, MemLp (ε n i) 2 P)
    (hε_indep : ∀ n, iIndepFun (ε n) P) (hε_mean : ∀ n i, P[ε n i] = 0)
    {σ : ℝ} (hε_var : ∀ n i, Var[ε n i; P] = σ ^ 2)
    (h : ℕ → ℝ) (hh_pos : ∀ᶠ n in atTop, 0 < h n) (hh_zero : Tendsto h atTop (𝓝 0))
    (hnh2_top : Tendsto (fun n : ℕ ↦ (n : ℝ) * h n ^ 2) atTop atTop) :
    let c_bias : ℝ :=
      (1 / 4) * kernelSecondMoment K ^ 2 * ∫ t in a..b, (r'' t + 2 * r' t * f' t / f t) ^ 2
    Tendsto (fun n ↦
        |(∫ t in a..b, Ch06.mse P
            (fun ω ↦ nadarayaWatson K (h n) (nwQuantileGrid G n)
              (fun i ↦ r (nwQuantileGrid G n i) + ε n i ω) t) (r t)) -
            nwAsympMISE r' r'' f f' K a b σ n (h n)| /
          ((h n) ^ 4 + ((n : ℝ) * h n)⁻¹))
      atTop (𝓝 0) ∧
    Tendsto (fun n ↦
        ∫ t in a..b, Ch06.mse P
          (fun ω ↦ nadarayaWatson K (h n) (nwQuantileGrid G n)
            (fun i ↦ r (nwQuantileGrid G n i) + ε n i ω) t) (r t))
      atTop (𝓝 0) ∧
    (0 < c_bias → 0 < σ →
      Tendsto (fun n ↦
        (∫ t in a..b, Ch06.mse P
          (fun ω ↦ nadarayaWatson K (h n) (nwQuantileGrid G n)
            (fun i ↦ r (nwQuantileGrid G n i) + ε n i ω) t) (r t)) /
          nwAsympMISE r' r'' f f' K a b σ n (h n))
        atTop (𝓝 1)) := by
  intro c_bias
  have : Nonempty (Set.Icc a b) := ⟨⟨a, Set.left_mem_Icc.mpr hab⟩⟩
  have hK_cont : Continuous K := (kernel_lipschitz_props hK_nonneg hK_lip hK_supp).2.1
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun u ↦ (hf_deriv u).continuousAt
  have hr_cont : Continuous r := continuous_iff_continuousAt.mpr fun u ↦ (hr' u).continuousAt
  have hr'_cont : Continuous r' := continuous_iff_continuousAt.mpr fun u ↦ (hr'' u).continuousAt
  have hab_sub : Set.Icc a b ⊆ Set.Icc (0 : ℝ) 1 :=
    fun t ht ↦ ⟨ha.le.trans ht.1, ht.2.trans hb.le⟩
  have hf_ne_ab : ∀ t ∈ Set.Icc a b, f t ≠ 0 :=
    fun t ht ↦ (lt_of_lt_of_le hf_min_pos (hf_bounds t (hab_sub ht)).1).ne'
  have hh_le1 : ∀ᶠ n in atTop, h n ≤ 1 :=
    ((tendsto_order.1 hh_zero).2 1 zero_lt_one).mono fun _ hn ↦ hn.le
  have hnh_top : Tendsto (fun n : ℕ ↦ (n : ℝ) * h n) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hnh2_top
    filter_upwards [hh_pos, hh_le1] with n hhn hh1
    exact mul_le_mul_of_nonneg_left (by rw [sq]; exact mul_le_of_le_one_right hhn.le hh1)
      (Nat.cast_nonneg n)
  obtain ⟨_, hden_pos, hbias_tend, hvar_tend⟩ := nadarayaWatson_asymptotic_mse
    hK_nonneg hK_lip hK_supp hK1 hK_symm hF_deriv hf_deriv hcont_f' hF0 hF1 hf_min_pos hf_bounds
    hG_right hG_left ha hab hb hr' hr'' hcont_r'' ε hε_mem hε_indep hε_mean hε_var h hh_pos
    hh_zero hnh2_top
  let β : ℝ → ℝ := nwAsympBiasCoeff r' r'' f f' K
  let v : ℝ → ℝ := fun t ↦ σ ^ 2 * kernelL2NormSq K / f t
  have hβ_cont : ContinuousOn β (Set.Icc a b) := by
    unfold β nwAsympBiasCoeff
    exact continuousOn_const.mul (hcont_r''.continuousOn.add
      ((continuousOn_const.mul hr'_cont.continuousOn |>.mul hcont_f'.continuousOn).div
        hf_cont.continuousOn hf_ne_ab))
  have hv_cont : ContinuousOn v (Set.Icc a b) :=
    continuousOn_const.div hf_cont.continuousOn hf_ne_ab
  obtain ⟨tβ, _, htβ⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨a, Set.left_mem_Icc.mpr hab⟩ hβ_cont.abs
  set M_β : ℝ := |β tβ|
  have hM_β_nn : 0 ≤ M_β := abs_nonneg _
  have hβ_le : ∀ t ∈ Set.Icc a b, |β t| ≤ M_β := fun t ht ↦ htβ ht
  have hβ2_ii : IntervalIntegrable (fun t ↦ β t ^ 2) volume a b :=
    (hβ_cont.pow 2).intervalIntegrable_of_Icc hab
  have hv_ii : IntervalIntegrable v volume a b := hv_cont.intervalIntegrable_of_Icc hab
  have h_asymp_eq (n : ℕ) :
      nwAsympMISE r' r'' f f' K a b σ n (h n) =
        (∫ t in a..b, β t ^ 2) * (h n) ^ 4 + (∫ t in a..b, v t) / ((n : ℝ) * h n) := by
    have h1 :
        ∫ t in a..b, β t ^ 2 =
          (1 / 4) * kernelSecondMoment K ^ 2 *
            ∫ t in a..b, (r'' t + 2 * r' t * f' t / f t) ^ 2 := by
      have heq : (fun t ↦ β t ^ 2) =
          fun t ↦ ((1 / 4) * kernelSecondMoment K ^ 2) * (r'' t + 2 * r' t * f' t / f t) ^ 2 := by
        ext t; unfold β nwAsympBiasCoeff; ring
      rw [heq, intervalIntegral.integral_const_mul]
    have h2 : ∫ t in a..b, v t = σ ^ 2 * kernelL2NormSq K * ∫ t in a..b, (f t)⁻¹ := by
      have heq : (fun t ↦ v t) = fun t ↦ (σ ^ 2 * kernelL2NormSq K) * (f t)⁻¹ := by
        ext t; unfold v; ring
      rw [heq, intervalIntegral.integral_const_mul]
    rw [h1, h2]
    unfold nwAsympMISE
    ring
  let δ_B : ℕ → ℝ := fun n ↦ ⨆ t : Set.Icc a b,
    |(∑ i : Fin n, nwWeight K (h n) (nwQuantileGrid G n) t.val i *
        r (nwQuantileGrid G n i) - r t.val) / (h n) ^ 2 - β t.val|
  let δ_V : ℕ → ℝ := fun n ↦ ⨆ t : Set.Icc a b,
    |(n : ℝ) * h n * Var[fun ω ↦ nadarayaWatson K (h n) (nwQuantileGrid G n)
        (fun i ↦ r (nwQuantileGrid G n i) + ε n i ω) t.val; P] - v t.val|
  have h_rel_ub :
      ∀ᶠ n in atTop,
        |(∫ t in a..b, Ch06.mse P
            (fun ω ↦ nadarayaWatson K (h n) (nwQuantileGrid G n)
              (fun i ↦ r (nwQuantileGrid G n i) + ε n i ω) t) (r t)) -
            nwAsympMISE r' r'' f f' K a b σ n (h n)| /
          ((h n) ^ 4 + ((n : ℝ) * h n)⁻¹) ≤
          (b - a) * (δ_B n * (δ_B n + 2 * M_β)) + (b - a) * δ_V n := by
    filter_upwards [eventually_ge_atTop 1, hh_pos, hden_pos] with n hn1 hhn hden_n
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hD_pos : 0 < (h n) ^ 4 + ((n : ℝ) * h n)⁻¹ := by positivity
    set x := nwQuantileGrid G n
    have hden_sum_pos : ∀ t ∈ Set.Icc a b, 0 < ∑ j : Fin n, K ((t - x j) / h n) := by
      intro t ht
      have hpos := hden_n t ht
      have hnh_pos : 0 < (n : ℝ) * h n := mul_pos hn_pos hhn
      by_contra hle
      push Not at hle
      have : ((n : ℝ) * h n)⁻¹ * ∑ j : Fin n, K ((t - x j) / h n) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hnh_pos.le) hle
      linarith
    have hw_cont (i : Fin n) : ContinuousOn (fun t ↦ nwWeight K (h n) x t i) (Set.Icc a b) := by
      unfold nwWeight
      refine ContinuousOn.div ?_ ?_ fun t ht ↦ (hden_sum_pos t ht).ne'
      · exact (hK_cont.comp ((continuous_id.sub continuous_const).div_const (h n))).continuousOn
      · exact (continuous_finsetSum _ fun j _ ↦
          hK_cont.comp ((continuous_id.sub continuous_const).div_const (h n))).continuousOn
    let B_fn : ℝ → ℝ := fun t ↦ ∑ i : Fin n, nwWeight K (h n) x t i * r (x i) - r t
    let V_fn : ℝ → ℝ := fun t ↦ ∑ i : Fin n, nwWeight K (h n) x t i ^ 2 * σ ^ 2
    have hB_cont : ContinuousOn B_fn (Set.Icc a b) :=
      (continuousOn_finsetSum _ fun i _ ↦ (hw_cont i).mul continuousOn_const).sub
        hr_cont.continuousOn
    have hV_cont : ContinuousOn V_fn (Set.Icc a b) :=
      continuousOn_finsetSum _ fun i _ ↦ ((hw_cont i).pow 2).mul continuousOn_const
    have hvar_eq (t : ℝ) :
        Var[fun ω ↦ nadarayaWatson K (h n) x (fun i ↦ r (x i) + ε n i ω) t; P] = V_fn t := by
      simp_rw [nadarayaWatson_eq_linearSmoother]
      rw [(mse_linearSmoother (nwWeight K (h n) x t) r x (ε n) (hε_mem n)
        (hε_indep n) (hε_mean n) (r t)).2.1]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hε_var n i]
    have hmse_eq (t : ℝ) :
        Ch06.mse P (fun ω ↦ nadarayaWatson K (h n) x (fun i ↦ r (x i) + ε n i ω) t) (r t) =
          B_fn t ^ 2 + V_fn t := by
      rw [nadarayaWatson_mse K (h n) r x t (ε n) (hε_mem n) (hε_indep n) (hε_mean n)]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hε_var n i]
    have hB_bdd :
        BddAbove (Set.range fun t : Set.Icc a b ↦ |B_fn t.val / (h n) ^ 2 - β t.val|) := by
      have hc : ContinuousOn (fun t ↦ |B_fn t / (h n) ^ 2 - β t|) (Set.Icc a b) :=
        ((hB_cont.div_const _).sub hβ_cont).abs
      obtain ⟨t0, _, ht0⟩ := isCompact_Icc.exists_isMaxOn ⟨a, Set.left_mem_Icc.mpr hab⟩ hc
      exact ⟨|B_fn t0 / (h n) ^ 2 - β t0|, Set.forall_mem_range.mpr fun t ↦ ht0 t.property⟩
    have hV_bdd :
        BddAbove (Set.range fun t : Set.Icc a b ↦ |(n : ℝ) * h n * V_fn t.val - v t.val|) := by
      have hc : ContinuousOn (fun t ↦ |(n : ℝ) * h n * V_fn t - v t|) (Set.Icc a b) :=
        ((continuousOn_const.mul hV_cont).sub hv_cont).abs
      obtain ⟨t0, _, ht0⟩ := isCompact_Icc.exists_isMaxOn ⟨a, Set.left_mem_Icc.mpr hab⟩ hc
      exact ⟨|(n : ℝ) * h n * V_fn t0 - v t0|, Set.forall_mem_range.mpr fun t ↦ ht0 t.property⟩
    have hB_pt (t : ℝ) (ht : t ∈ Set.Icc a b) : |B_fn t / (h n) ^ 2 - β t| ≤ δ_B n :=
      le_ciSup hB_bdd ⟨t, ht⟩
    have hV_pt (t : ℝ) (ht : t ∈ Set.Icc a b) : |(n : ℝ) * h n * V_fn t - v t| ≤ δ_V n := by
      have h1 := le_ciSup hV_bdd ⟨t, ht⟩
      refine h1.trans_eq ?_
      refine congrArg iSup (funext fun s ↦ ?_)
      rw [hvar_eq s.val]
    have hB_sq_pt (t : ℝ) (ht : t ∈ Set.Icc a b) :
        |B_fn t ^ 2 - β t ^ 2 * (h n) ^ 4| ≤ (h n) ^ 4 * (δ_B n * (δ_B n + 2 * M_β)) := by
      have h_alg :
          B_fn t ^ 2 - β t ^ 2 * (h n) ^ 4 =
            (h n) ^ 4 * ((B_fn t / (h n) ^ 2 - β t) * ((B_fn t / (h n) ^ 2 - β t) + 2 * β t)) := by
        field_simp [hhn.ne']
        ring
      have h_sum_le : |(B_fn t / (h n) ^ 2 - β t) + 2 * β t| ≤ δ_B n + 2 * M_β :=
        (abs_add_le _ _).trans (add_le_add (hB_pt t ht) (by
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          exact mul_le_mul_of_nonneg_left (hβ_le t ht) (by norm_num)))
      rw [h_alg, abs_mul, abs_of_pos (pow_pos hhn 4), abs_mul]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hB_pt t ht) h_sum_le (abs_nonneg _) (Real.iSup_nonneg fun _ ↦ abs_nonneg _))
        (pow_nonneg hhn.le 4)
    have hV_sc_pt (t : ℝ) (ht : t ∈ Set.Icc a b) :
        |V_fn t - v t / ((n : ℝ) * h n)| ≤ ((n : ℝ) * h n)⁻¹ * δ_V n := by
      have h_alg :
          V_fn t - v t / ((n : ℝ) * h n) = ((n : ℝ) * h n)⁻¹ * ((n : ℝ) * h n * V_fn t - v t) := by
        field_simp [hn_pos.ne', hhn.ne']
      rw [h_alg, abs_mul, abs_of_pos (inv_pos.mpr (mul_pos hn_pos hhn))]
      exact mul_le_mul_of_nonneg_left (hV_pt t ht) (inv_nonneg.mpr (mul_pos hn_pos hhn).le)
    have hB_int_err :
        |(∫ t in a..b, B_fn t ^ 2) - (∫ t in a..b, β t ^ 2) * (h n) ^ 4| ≤
          (b - a) * (h n) ^ 4 * (δ_B n * (δ_B n + 2 * M_β)) := by
      have hii1 : IntervalIntegrable (fun t ↦ B_fn t ^ 2) volume a b :=
        (hB_cont.pow 2).intervalIntegrable_of_Icc hab
      have hii2 : IntervalIntegrable (fun t ↦ β t ^ 2 * (h n) ^ 4) volume a b :=
        (hβ2_ii.mul_const _)
      rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_sub hii1 hii2]
      have h_abs := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
        (f := fun t ↦ B_fn t ^ 2 - β t ^ 2 * (h n) ^ 4) hab
      have h_mono :
          ∫ t in a..b, |B_fn t ^ 2 - β t ^ 2 * (h n) ^ 4| ≤
            ∫ _t in a..b, (h n) ^ 4 * (δ_B n * (δ_B n + 2 * M_β)) := by
        refine intervalIntegral.integral_mono_on hab ((hii1.sub hii2).abs)
          intervalIntegrable_const fun t ht ↦ hB_sq_pt t ht
      rw [intervalIntegral.integral_const, smul_eq_mul] at h_mono
      exact (h_abs.trans h_mono).trans_eq (by ring)
    have hV_int_err :
        |(∫ t in a..b, V_fn t) - (∫ t in a..b, v t) / ((n : ℝ) * h n)| ≤
          (b - a) * ((n : ℝ) * h n)⁻¹ * δ_V n := by
      have hii1 : IntervalIntegrable V_fn volume a b := hV_cont.intervalIntegrable_of_Icc hab
      have hii2 : IntervalIntegrable (fun t ↦ v t / ((n : ℝ) * h n)) volume a b := hv_ii.div_const _
      rw [← intervalIntegral.integral_div, ← intervalIntegral.integral_sub hii1 hii2]
      have h_abs := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
        (f := fun t ↦ V_fn t - v t / ((n : ℝ) * h n)) hab
      have h_mono :
          ∫ t in a..b, |V_fn t - v t / ((n : ℝ) * h n)| ≤
            ∫ _t in a..b, ((n : ℝ) * h n)⁻¹ * δ_V n := by
        refine intervalIntegral.integral_mono_on hab ((hii1.sub hii2).abs)
          intervalIntegrable_const fun t ht ↦ hV_sc_pt t ht
      rw [intervalIntegral.integral_const, smul_eq_mul] at h_mono
      exact (h_abs.trans h_mono).trans_eq (by ring)
    have h_mse_split :
        ∫ t in a..b, Ch06.mse P
            (fun ω ↦ nadarayaWatson K (h n) x (fun i ↦ r (x i) + ε n i ω) t) (r t) =
          (∫ t in a..b, B_fn t ^ 2) + ∫ t in a..b, V_fn t := by
      have hcongr :
          ∫ t in a..b, Ch06.mse P
              (fun ω ↦ nadarayaWatson K (h n) x (fun i ↦ r (x i) + ε n i ω) t) (r t) =
            ∫ t in a..b, (B_fn t ^ 2 + V_fn t) :=
        intervalIntegral.integral_congr fun t _ ↦ hmse_eq t
      rw [hcongr]
      exact intervalIntegral.integral_add ((hB_cont.pow 2).intervalIntegrable_of_Icc hab)
        (hV_cont.intervalIntegrable_of_Icc hab)
    rw [h_mse_split, h_asymp_eq n]
    have h_diff_split :
        ((∫ t in a..b, B_fn t ^ 2) + ∫ t in a..b, V_fn t) -
            ((∫ t in a..b, β t ^ 2) * (h n) ^ 4 + (∫ t in a..b, v t) / ((n : ℝ) * h n)) =
          ((∫ t in a..b, B_fn t ^ 2) - (∫ t in a..b, β t ^ 2) * (h n) ^ 4) +
            ((∫ t in a..b, V_fn t) - (∫ t in a..b, v t) / ((n : ℝ) * h n)) := by ring
    rw [h_diff_split]
    have h_tri :
        |((∫ t in a..b, B_fn t ^ 2) - (∫ t in a..b, β t ^ 2) * (h n) ^ 4) +
            ((∫ t in a..b, V_fn t) - (∫ t in a..b, v t) / ((n : ℝ) * h n))| ≤
          (b - a) * (h n) ^ 4 * (δ_B n * (δ_B n + 2 * M_β)) +
            (b - a) * ((n : ℝ) * h n)⁻¹ * δ_V n :=
      (abs_add_le _ _).trans (add_le_add hB_int_err hV_int_err)
    have h_div1 :
        (b - a) * (h n) ^ 4 * (δ_B n * (δ_B n + 2 * M_β)) / ((h n) ^ 4 + ((n : ℝ) * h n)⁻¹) ≤
          (b - a) * (δ_B n * (δ_B n + 2 * M_β)) := by
      have hnn : 0 ≤ (b - a) * (δ_B n * (δ_B n + 2 * M_β)) := by
        have hba0 : 0 ≤ b - a := sub_nonneg.mpr hab
        have hδ0 : 0 ≤ δ_B n := Real.iSup_nonneg fun _ ↦ abs_nonneg _
        positivity
      calc _ ≤ (b - a) * (h n) ^ 4 * (δ_B n * (δ_B n + 2 * M_β)) / (h n) ^ 4 :=
            div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg (sub_nonneg.mpr hab) (by positivity))
              (by have hδ0 : 0 ≤ δ_B n := Real.iSup_nonneg fun _ ↦ abs_nonneg _; positivity))
              (pow_pos hhn 4) (le_add_of_nonneg_right (inv_nonneg.mpr (mul_pos hn_pos hhn).le))
        _ = (b - a) * (δ_B n * (δ_B n + 2 * M_β)) := by field_simp [hhn.ne']
    have h_div2 :
        (b - a) * ((n : ℝ) * h n)⁻¹ * δ_V n / ((h n) ^ 4 + ((n : ℝ) * h n)⁻¹) ≤
          (b - a) * δ_V n := by
      have hnh_inv_pos : 0 < ((n : ℝ) * h n)⁻¹ := inv_pos.mpr (mul_pos hn_pos hhn)
      have hδ0 : 0 ≤ δ_V n := Real.iSup_nonneg fun _ ↦ abs_nonneg _
      calc _ ≤ (b - a) * ((n : ℝ) * h n)⁻¹ * δ_V n / ((n : ℝ) * h n)⁻¹ :=
            div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg (sub_nonneg.mpr hab) hnh_inv_pos.le)
              hδ0) hnh_inv_pos (le_add_of_nonneg_left (pow_nonneg hhn.le 4))
        _ = (b - a) * δ_V n := by field_simp [hn_pos.ne', hhn.ne']
    calc _ ≤ ((b - a) * (h n) ^ 4 * (δ_B n * (δ_B n + 2 * M_β)) +
            (b - a) * ((n : ℝ) * h n)⁻¹ * δ_V n) / ((h n) ^ 4 + ((n : ℝ) * h n)⁻¹) :=
          div_le_div_of_nonneg_right h_tri hD_pos.le
      _ = (b - a) * (h n) ^ 4 * (δ_B n * (δ_B n + 2 * M_β)) / ((h n) ^ 4 + ((n : ℝ) * h n)⁻¹) +
            (b - a) * ((n : ℝ) * h n)⁻¹ * δ_V n / ((h n) ^ 4 + ((n : ℝ) * h n)⁻¹) := by ring
      _ ≤ (b - a) * (δ_B n * (δ_B n + 2 * M_β)) + (b - a) * δ_V n := add_le_add h_div1 h_div2
  have h_rhs_tend :
      Tendsto (fun n ↦ (b - a) * (δ_B n * (δ_B n + 2 * M_β)) + (b - a) * δ_V n) atTop (𝓝 0) := by
    have h1 := (hbias_tend.mul (hbias_tend.add (tendsto_const_nhds (x := 2 * M_β)))).const_mul
      (b - a)
    have h2 := hvar_tend.const_mul (b - a)
    simpa only [zero_add, zero_mul, mul_zero, add_zero] using h1.add h2
  have h_rel_tend :
      Tendsto (fun n ↦
          |(∫ t in a..b, Ch06.mse P
              (fun ω ↦ nadarayaWatson K (h n) (nwQuantileGrid G n)
                (fun i ↦ r (nwQuantileGrid G n i) + ε n i ω) t) (r t)) -
              nwAsympMISE r' r'' f f' K a b σ n (h n)| /
            ((h n) ^ 4 + ((n : ℝ) * h n)⁻¹))
        atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_rhs_tend ?_ h_rel_ub
    filter_upwards [hh_pos] with n hhn
    exact div_nonneg (abs_nonneg _)
      (add_nonneg (pow_nonneg hhn.le 4) (inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) hhn.le)))
  refine ⟨h_rel_tend, ?_, fun hc_bias hσ_pos ↦ ?_⟩
  · have hD_tend : Tendsto (fun n ↦ (h n) ^ 4 + ((n : ℝ) * h n)⁻¹) atTop (𝓝 0) := by
      simpa using (hh_zero.pow 4).add (tendsto_inv_atTop_zero.comp hnh_top)
    have hasymp_tend : Tendsto (fun n ↦ nwAsympMISE r' r'' f f' K a b σ n (h n)) atTop (𝓝 0) := by
      have heq : (fun n ↦ nwAsympMISE r' r'' f f' K a b σ n (h n)) =
          fun n ↦ c_bias * (h n) ^ 4 +
            (σ ^ 2 * kernelL2NormSq K * ∫ t in a..b, (f t)⁻¹) * ((n : ℝ) * h n)⁻¹ := by
        ext n; unfold nwAsympMISE c_bias; ring
      rw [heq]
      simpa using ((hh_zero.pow 4).const_mul c_bias).add
        ((tendsto_inv_atTop_zero.comp hnh_top).const_mul _)
    have hdiff_tend :
        Tendsto (fun n ↦
            (∫ t in a..b, Ch06.mse P
              (fun ω ↦ nadarayaWatson K (h n) (nwQuantileGrid G n)
                (fun i ↦ r (nwQuantileGrid G n i) + ε n i ω) t) (r t)) -
              nwAsympMISE r' r'' f f' K a b σ n (h n)) atTop (𝓝 0) := by
      have h_mul := h_rel_tend.mul hD_tend
      simp only [mul_zero] at h_mul
      have h_eq :
          ∀ᶠ n in atTop,
            |(∫ t in a..b, Ch06.mse P
                (fun ω ↦ nadarayaWatson K (h n) (nwQuantileGrid G n)
                  (fun i ↦ r (nwQuantileGrid G n i) + ε n i ω) t) (r t)) -
                nwAsympMISE r' r'' f f' K a b σ n (h n)| =
              (|(∫ t in a..b, Ch06.mse P
                  (fun ω ↦ nadarayaWatson K (h n) (nwQuantileGrid G n)
                    (fun i ↦ r (nwQuantileGrid G n i) + ε n i ω) t) (r t)) -
                  nwAsympMISE r' r'' f f' K a b σ n (h n)| /
                ((h n) ^ 4 + ((n : ℝ) * h n)⁻¹)) * ((h n) ^ 4 + ((n : ℝ) * h n)⁻¹) := by
        filter_upwards [eventually_ge_atTop 1, hh_pos] with n hn1 hhn
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        have hD_pos : 0 < (h n) ^ 4 + ((n : ℝ) * h n)⁻¹ := by positivity
        rw [div_mul_cancel₀ _ hD_pos.ne']
      exact tendsto_iff_norm_sub_tendsto_zero.mpr
        (by simpa only [sub_zero, Real.norm_eq_abs] using h_mul.congr' (EventuallyEq.symm h_eq))
    simpa using hdiff_tend.add hasymp_tend
  · have hab_lt : a < b := by
      rcases lt_or_eq_of_le hab with hlt | rfl
      · exact hlt
      · simp [c_bias] at hc_bias
    have hf_max_pos : 0 < f_max :=
      (lt_of_lt_of_le hf_min_pos (hf_bounds 0 ⟨le_rfl, zero_le_one⟩).1).trans_le
        (hf_bounds 0 ⟨le_rfl, zero_le_one⟩).2
    have h_int_inv_pos : 0 < ∫ t in a..b, (f t)⁻¹ := by
      have h_lb : (b - a) * f_max⁻¹ ≤ ∫ t in a..b, (f t)⁻¹ := by
        have h1 : ∫ _t in a..b, f_max⁻¹ = (b - a) * f_max⁻¹ := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
        rw [← h1]
        refine intervalIntegral.integral_mono_on hab intervalIntegrable_const
          ((hf_cont.continuousOn.inv₀ hf_ne_ab).intervalIntegrable_of_Icc hab) fun t ht ↦ ?_
        have hft_pos : 0 < f t := lt_of_lt_of_le hf_min_pos (hf_bounds t (hab_sub ht)).1
        exact inv_anti₀ hft_pos (hf_bounds t (hab_sub ht)).2
      exact lt_of_lt_of_le (mul_pos (sub_pos.mpr hab_lt) (inv_pos.mpr hf_max_pos)) h_lb
    have hR_pos : 0 < kernelL2NormSq K :=
      kernelL2NormSq_pos_of_lipschitz_supp hK_nonneg hK_lip hK_supp hK1
    set c₂ : ℝ := σ ^ 2 * kernelL2NormSq K * ∫ t in a..b, (f t)⁻¹
    have hc₂_pos : 0 < c₂ := mul_pos (mul_pos (sq_pos_of_pos hσ_pos) hR_pos) h_int_inv_pos
    set c : ℝ := min c_bias c₂
    have hc_pos : 0 < c := lt_min hc_bias hc₂_pos
    have h_ratio_bound :
        ∀ᶠ n in atTop,
          |(∫ t in a..b, Ch06.mse P
              (fun ω ↦ nadarayaWatson K (h n) (nwQuantileGrid G n)
                (fun i ↦ r (nwQuantileGrid G n i) + ε n i ω) t) (r t)) /
              nwAsympMISE r' r'' f f' K a b σ n (h n) - 1| ≤
            (|(∫ t in a..b, Ch06.mse P
                (fun ω ↦ nadarayaWatson K (h n) (nwQuantileGrid G n)
                  (fun i ↦ r (nwQuantileGrid G n i) + ε n i ω) t) (r t)) -
                nwAsympMISE r' r'' f f' K a b σ n (h n)| /
              ((h n) ^ 4 + ((n : ℝ) * h n)⁻¹)) / c := by
      filter_upwards [eventually_ge_atTop 1, hh_pos] with n hn1 hhn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hnh_pos : 0 < ((n : ℝ) * h n)⁻¹ := inv_pos.mpr (mul_pos hn_pos hhn)
      have hD_pos : 0 < (h n) ^ 4 + ((n : ℝ) * h n)⁻¹ := by positivity
      have h_asymp_ge :
          c * ((h n) ^ 4 + ((n : ℝ) * h n)⁻¹) ≤ nwAsympMISE r' r'' f f' K a b σ n (h n) := by
        have h_eq : nwAsympMISE r' r'' f f' K a b σ n (h n) =
            c_bias * (h n) ^ 4 + c₂ * ((n : ℝ) * h n)⁻¹ := by
          unfold nwAsympMISE c_bias c₂; ring
        rw [h_eq]
        calc c * ((h n) ^ 4 + ((n : ℝ) * h n)⁻¹)
            = c * (h n) ^ 4 + c * ((n : ℝ) * h n)⁻¹ := by ring
          _ ≤ c_bias * (h n) ^ 4 + c₂ * ((n : ℝ) * h n)⁻¹ :=
              add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (pow_nonneg hhn.le 4))
                (mul_le_mul_of_nonneg_right (min_le_right _ _) hnh_pos.le)
      have h_asymp_pos : 0 < nwAsympMISE r' r'' f f' K a b σ n (h n) :=
        lt_of_lt_of_le (mul_pos hc_pos hD_pos) h_asymp_ge
      rw [show (∫ t in a..b, Ch06.mse P
              (fun ω ↦ nadarayaWatson K (h n) (nwQuantileGrid G n)
                (fun i ↦ r (nwQuantileGrid G n i) + ε n i ω) t) (r t)) /
              nwAsympMISE r' r'' f f' K a b σ n (h n) - 1 =
            ((∫ t in a..b, Ch06.mse P
                (fun ω ↦ nadarayaWatson K (h n) (nwQuantileGrid G n)
                  (fun i ↦ r (nwQuantileGrid G n i) + ε n i ω) t) (r t)) -
              nwAsympMISE r' r'' f f' K a b σ n (h n)) /
              nwAsympMISE r' r'' f f' K a b σ n (h n)
          by field_simp [h_asymp_pos.ne'], abs_div, abs_of_pos h_asymp_pos]
      calc _ ≤ |(∫ t in a..b, Ch06.mse P
                (fun ω ↦ nadarayaWatson K (h n) (nwQuantileGrid G n)
                  (fun i ↦ r (nwQuantileGrid G n i) + ε n i ω) t) (r t)) -
                nwAsympMISE r' r'' f f' K a b σ n (h n)| /
              (c * ((h n) ^ 4 + ((n : ℝ) * h n)⁻¹)) :=
            div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos hc_pos hD_pos) h_asymp_ge
        _ = (|(∫ t in a..b, Ch06.mse P
                (fun ω ↦ nadarayaWatson K (h n) (nwQuantileGrid G n)
                  (fun i ↦ r (nwQuantileGrid G n i) + ε n i ω) t) (r t)) -
                nwAsympMISE r' r'' f f' K a b σ n (h n)| /
              ((h n) ^ 4 + ((n : ℝ) * h n)⁻¹)) / c := by
            rw [mul_comm c, div_mul_eq_div_div]
    have h_sub_tend :
        Tendsto (fun n ↦
            |(∫ t in a..b, Ch06.mse P
                (fun ω ↦ nadarayaWatson K (h n) (nwQuantileGrid G n)
                  (fun i ↦ r (nwQuantileGrid G n i) + ε n i ω) t) (r t)) /
                nwAsympMISE r' r'' f f' K a b σ n (h n) - 1|)
          atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using h_rel_tend.div_const c)
        (Eventually.of_forall fun _ ↦ abs_nonneg _) h_ratio_bound
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using h_sub_tend)

/-- **Uniform-Design Specialization of Nadaraya–Watson Asymptotic MISE**
(Wasserman, Theorem 20.21):
On the uniform midpoint grid `x_i = (i + 1/2) / n` (`F = id`, `f ≡ 1`, `f' ≡ 0`, `G = id`),
the asymptotic MISE simplifies to
`(1/4) μ₂(K)^2 (∫_a^b r''(t)^2 dt) h^4 + σ^2 R(K) (b - a) / (n h)`. -/
theorem nadarayaWatson_asymptotic_mise_uniform {K : ℝ → ℝ} {L_K : ℝ}
    (hK_nonneg : ∀ u, 0 ≤ K u) (hK_lip : ∀ u v, |K u - K v| ≤ L_K * |u - v|)
    (hK_supp : ∀ u, 1 < |u| → K u = 0) (hK1 : ∫ u, K u = 1) (hK_symm : ∫ z, z * K z = 0)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    {r r' r'' : ℝ → ℝ} (hr' : ∀ u, HasDerivAt r (r' u) u) (hr'' : ∀ u, HasDerivAt r' (r'' u) u)
    (hcont_r'' : Continuous r'')
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ε : ∀ n, Fin n → Ω → ℝ) (hε_mem : ∀ n i, MemLp (ε n i) 2 P)
    (hε_indep : ∀ n, iIndepFun (ε n) P) (hε_mean : ∀ n i, P[ε n i] = 0)
    {σ : ℝ} (hε_var : ∀ n i, Var[ε n i; P] = σ ^ 2)
    (h : ℕ → ℝ) (hh_pos : ∀ᶠ n in atTop, 0 < h n) (hh_zero : Tendsto h atTop (𝓝 0))
    (hnh2_top : Tendsto (fun n : ℕ ↦ (n : ℝ) * h n ^ 2) atTop atTop) :
    let xGrid : ∀ n, Fin n → ℝ := fun n i ↦ ((i.val : ℝ) + 1 / 2) / (n : ℝ)
    let nwUnifMISE : ℕ → ℝ := fun n ↦
      (1 / 4) * kernelSecondMoment K ^ 2 * (∫ t in a..b, r'' t ^ 2) * (h n) ^ 4 +
        σ ^ 2 * kernelL2NormSq K * (b - a) / ((n : ℝ) * h n)
    let c_bias : ℝ := (1 / 4) * kernelSecondMoment K ^ 2 * ∫ t in a..b, r'' t ^ 2
    Tendsto (fun n ↦
        |(∫ t in a..b, Ch06.mse P
            (fun ω ↦ nadarayaWatson K (h n) (xGrid n)
              (fun i ↦ r (xGrid n i) + ε n i ω) t) (r t)) - nwUnifMISE n| /
          ((h n) ^ 4 + ((n : ℝ) * h n)⁻¹))
      atTop (𝓝 0) ∧
    Tendsto (fun n ↦
        ∫ t in a..b, Ch06.mse P
          (fun ω ↦ nadarayaWatson K (h n) (xGrid n)
            (fun i ↦ r (xGrid n i) + ε n i ω) t) (r t))
      atTop (𝓝 0) ∧
    (0 < c_bias → 0 < σ →
      Tendsto (fun n ↦
        (∫ t in a..b, Ch06.mse P
          (fun ω ↦ nadarayaWatson K (h n) (xGrid n)
            (fun i ↦ r (xGrid n i) + ε n i ω) t) (r t)) / nwUnifMISE n)
        atTop (𝓝 1)) := by
  have hm := nadarayaWatson_asymptotic_mise (F := id) (f := fun _ ↦ 1) (f' := fun _ ↦ 0) (G := id)
    (f_min := 1) (f_max := 1) hK_nonneg hK_lip hK_supp hK1 hK_symm hasDerivAt_id
    (fun _ ↦ hasDerivAt_const _ _) continuous_const rfl rfl zero_lt_one
    (fun _ _ ↦ ⟨le_rfl, le_rfl⟩) (fun _ hu ↦ ⟨hu, rfl⟩) (fun _ _ ↦ rfl) ha hab hb hr' hr''
    hcont_r'' ε hε_mem hε_indep hε_mean hε_var h hh_pos hh_zero hnh2_top
  have h_unif (n : ℕ) :
      nwAsympMISE r' r'' (fun _ ↦ 1) (fun _ ↦ 0) K a b σ n (h n) =
        (1 / 4) * kernelSecondMoment K ^ 2 * (∫ t in a..b, r'' t ^ 2) * (h n) ^ 4 +
          σ ^ 2 * kernelL2NormSq K * (b - a) / ((n : ℝ) * h n) := by
    unfold nwAsympMISE
    simp only [mul_zero, zero_div, add_zero, inv_one, intervalIntegral.integral_const, smul_eq_mul,
      mul_one]
    ring
  have hgrid (n : ℕ) :
      nwQuantileGrid id n = fun i : Fin n ↦ ((i.val : ℝ) + 1 / 2) / (n : ℝ) := rfl
  simpa only [hgrid, mul_zero, zero_div, add_zero, h_unif] using hm

/-- **Achievable `n^{-4/5}` Optimal Nadaraya–Watson MISE Rate** (Wasserman, Theorem 20.21):
With `c₁ := (1/4) μ₂(K)^2 ∫_a^b (r'' + 2 r' f' / f)^2 > 0`,
`c₂ := σ^2 R(K) ∫_a^b f(t)⁻¹ dt > 0`, and `h_* n := kdeOptimalBandwidth c₁ c₂ n`,
the optimal bandwidth satisfies `h_* n → 0` and `n h_*^2 → ∞`, achieving the exact
`O(n^{-4/5})` MISE rate:
`∫_a^b MSE(r̂_{n, h_* n}(t), r(t)) dt / (5 c₁ (c₂ / (4 c₁))^{4/5} n^{-4/5}) → 1`. -/
theorem nadarayaWatson_optimal_rate {K : ℝ → ℝ} {L_K : ℝ}
    (hK_nonneg : ∀ u, 0 ≤ K u) (hK_lip : ∀ u v, |K u - K v| ≤ L_K * |u - v|)
    (hK_supp : ∀ u, 1 < |u| → K u = 0) (hK1 : ∫ u, K u = 1) (hK_symm : ∫ z, z * K z = 0)
    {F f f' G : ℝ → ℝ} {f_min f_max : ℝ}
    (hF_deriv : ∀ u, HasDerivAt F (f u) u) (hf_deriv : ∀ u, HasDerivAt f (f' u) u)
    (hcont_f' : Continuous f') (hF0 : F 0 = 0) (hF1 : F 1 = 1) (hf_min_pos : 0 < f_min)
    (hf_bounds : ∀ u ∈ Set.Icc (0 : ℝ) 1, f_min ≤ f u ∧ f u ≤ f_max)
    (hG_right : ∀ u ∈ Set.Icc (0 : ℝ) 1, G u ∈ Set.Icc (0 : ℝ) 1 ∧ F (G u) = u)
    (hG_left : ∀ x ∈ Set.Icc (0 : ℝ) 1, G (F x) = x)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    {r r' r'' : ℝ → ℝ} (hr' : ∀ u, HasDerivAt r (r' u) u) (hr'' : ∀ u, HasDerivAt r' (r'' u) u)
    (hcont_r'' : Continuous r'')
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ε : ∀ n, Fin n → Ω → ℝ) (hε_mem : ∀ n i, MemLp (ε n i) 2 P)
    (hε_indep : ∀ n, iIndepFun (ε n) P) (hε_mean : ∀ n i, P[ε n i] = 0)
    {σ : ℝ} (hσ : 0 ≤ σ) (hε_var : ∀ n i, Var[ε n i; P] = σ ^ 2)
    (hc₁ : 0 < (1 / 4) * kernelSecondMoment K ^ 2 *
      ∫ t in a..b, (r'' t + 2 * r' t * f' t / f t) ^ 2)
    (hc₂ : 0 < σ ^ 2 * kernelL2NormSq K * ∫ t in a..b, (f t)⁻¹) :
    let c₁ : ℝ :=
      (1 / 4) * kernelSecondMoment K ^ 2 * ∫ t in a..b, (r'' t + 2 * r' t * f' t / f t) ^ 2
    let c₂ : ℝ := σ ^ 2 * kernelL2NormSq K * ∫ t in a..b, (f t)⁻¹
    let h_opt : ℕ → ℝ := kdeOptimalBandwidth c₁ c₂
    Tendsto (fun n ↦
        (∫ t in a..b, Ch06.mse P
            (fun ω ↦ nadarayaWatson K (h_opt n) (nwQuantileGrid G n)
              (fun i ↦ r (nwQuantileGrid G n i) + ε n i ω) t) (r t)) /
          ((5 * c₁ * (c₂ / (4 * c₁)) ^ ((4 : ℝ) / 5)) * (n : ℝ) ^ (-(4 : ℝ) / 5)))
      atTop (𝓝 1) := by
  intro c₁ c₂ h_opt
  have hσ_pos : 0 < σ := by
    refine lt_of_le_of_ne hσ fun h0 ↦ ?_
    rw [← h0] at hc₂
    norm_num at hc₂
  have hh_pos : ∀ᶠ n in atTop, 0 < h_opt n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (kde_mise_optimal_bandwidth (by omega : 0 < n) hc₁ hc₂).1
  have h_inner_tend : Tendsto (fun n : ℕ ↦ c₂ / (4 * c₁ * (n : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop)
  have hh_zero : Tendsto h_opt atTop (𝓝 0) := by
    have hpow := h_inner_tend.rpow_const (p := (1 : ℝ) / 5) (Or.inr (by norm_num))
    rw [Real.zero_rpow (by norm_num)] at hpow
    exact hpow
  have hnh2_top : Tendsto (fun n : ℕ ↦ (n : ℝ) * h_opt n ^ 2) atTop atTop := by
    have h5_top : Tendsto (fun n : ℕ ↦ ((n : ℝ) * h_opt n ^ 2) ^ 5) atTop atTop := by
      have heq :
          ∀ᶠ n : ℕ in atTop, ((n : ℝ) * h_opt n ^ 2) ^ 5 = (c₂ / (4 * c₁)) ^ 2 * (n : ℝ) ^ 3 := by
        filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        have hnn : (0 : ℝ) ≤ c₂ / (4 * c₁ * (n : ℝ)) := by positivity
        have h5 : h_opt n ^ 5 = c₂ / (4 * c₁ * (n : ℝ)) := by
          calc h_opt n ^ 5 = ((c₂ / (4 * c₁ * (n : ℝ))) ^ ((1 : ℝ) / 5)) ^ (5 : ℝ) := by norm_cast
            _ = (c₂ / (4 * c₁ * (n : ℝ))) ^ (((1 : ℝ) / 5) * 5) := (Real.rpow_mul hnn _ _).symm
            _ = c₂ / (4 * c₁ * (n : ℝ)) := by norm_num
        calc ((n : ℝ) * h_opt n ^ 2) ^ 5 = (n : ℝ) ^ 5 * (h_opt n ^ 5) ^ 2 := by ring
          _ = (n : ℝ) ^ 5 * (c₂ / (4 * c₁ * (n : ℝ))) ^ 2 := by rw [h5]
          _ = (c₂ / (4 * c₁)) ^ 2 * (n : ℝ) ^ 3 := by
              field_simp [hn_pos.ne', hc₁.ne']
      refine Tendsto.congr' (EventuallyEq.symm heq) ?_
      have hpow3 : Tendsto (fun x : ℝ ↦ x ^ 3) atTop atTop := tendsto_pow_atTop (by norm_num)
      exact Tendsto.const_mul_atTop (sq_pos_of_pos (div_pos hc₂ (by positivity)))
        (hpow3.comp tendsto_natCast_atTop_atTop)
    refine tendsto_atTop_atTop.mpr fun K_bd ↦ ?_
    have h_ev := (h5_top.eventually (eventually_ge_atTop ((max K_bd 0) ^ 5))).and
      (hh_pos.and (eventually_ge_atTop 1))
    obtain ⟨N, hN⟩ := eventually_atTop.mp h_ev
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨h5, hh_n, _⟩ := hN n hn
    have hnn : 0 ≤ (n : ℝ) * h_opt n ^ 2 := mul_nonneg (Nat.cast_nonneg n) (sq_nonneg _)
    have hle : max K_bd 0 ≤ (n : ℝ) * h_opt n ^ 2 := by
      by_contra hlt
      push Not at hlt
      have : ((n : ℝ) * h_opt n ^ 2) ^ 5 < (max K_bd 0) ^ 5 :=
        pow_lt_pow_left₀ hlt hnn (by norm_num)
      linarith
    exact (le_max_left K_bd 0).trans hle
  have hasymp := (nadarayaWatson_asymptotic_mise hK_nonneg hK_lip hK_supp hK1 hK_symm hF_deriv
    hf_deriv hcont_f' hF0 hF1 hf_min_pos hf_bounds hG_right hG_left ha hab hb hr' hr''
    hcont_r'' ε hε_mem hε_indep hε_mean hε_var h_opt hh_pos hh_zero hnh2_top).2.2 hc₁ hσ_pos
  refine hasymp.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hval := (kde_mise_optimal_bandwidth (by omega : 0 < n) hc₁ hc₂).2.2
  have h_eq : nwAsympMISE r' r'' f f' K a b σ n (h_opt n) = asympKDEMISE c₁ c₂ n (h_opt n) := by
    unfold nwAsympMISE asympKDEMISE c₁ c₂
    ring
  rw [h_eq, hval]

/-- **Tonelli / Fubini MISE Identity for Nadaraya–Watson Regression** (Wasserman, Theorem 20.21):
Whenever `K` and `r` are continuous, errors `ε_i ∈ L²(P)`, and the kernel denominator is nonzero
on `[a, b]`, the expected `[a, b]`-integrated squared error coincides with the `[a, b]`-integral
of the pointwise `Ch06.mse`:
`𝔼[∫_a^b (r̂_n(t) - r(t))^2 dt] = ∫_a^b MSE(r̂_n(t), r(t)) dt`. -/
theorem nadarayaWatson_mise_eq_integral_mse {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {K : ℝ → ℝ} (hK_cont : Continuous K)
    {h : ℝ} (x : Fin n → ℝ) (r : ℝ → ℝ) (hr_cont : Continuous r)
    (ε : Fin n → Ω → ℝ) (hε_mem : ∀ i, MemLp (ε i) 2 P)
    {a b : ℝ} (hab : a ≤ b)
    (hden : ∀ t ∈ Set.Icc a b, ∑ j : Fin n, K ((t - x j) / h) ≠ 0) :
    P[fun ω ↦ ∫ t in a..b,
        (nadarayaWatson K h x (fun i ↦ r (x i) + ε i ω) t - r t) ^ 2] =
      ∫ t in a..b, Ch06.mse P
        (fun ω ↦ nadarayaWatson K h x (fun i ↦ r (x i) + ε i ω) t) (r t) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc a b)
  have hμ_fin : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (by
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top.ne)
  let den : ℝ → ℝ := fun t ↦ ∑ j : Fin n, K ((t - x j) / h)
  have hden_cont : Continuous den := by
    have hs : ∀ s : Finset (Fin n), Continuous (fun t ↦ ∑ j ∈ s, K ((t - x j) / h)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact continuous_const
      | @insert j s hj ih =>
        simp only [Finset.sum_insert hj]
        have hk_j : Continuous (fun t ↦ K ((t - x j) / h)) := by fun_prop
        have hadd := hk_j.add ih
        rw [Pi.add_def] at hadd
        exact hadd
    exact hs Finset.univ
  have hne : (Set.Icc a b).Nonempty := ⟨a, Set.left_mem_Icc.mpr hab⟩
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn hne hden_cont.abs.continuousOn
  set δ : ℝ := |den t₀|
  have hδ_pos : 0 < δ := abs_pos.mpr (hden t₀ ht₀)
  let sumAbsK : ℝ → ℝ := fun t ↦ ∑ i : Fin n, |K ((t - x i) / h)|
  have hsumK_cont : Continuous sumAbsK := by
    have hs : ∀ s : Finset (Fin n), Continuous (fun t ↦ ∑ i ∈ s, |K ((t - x i) / h)|) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact continuous_const
      | @insert i s hi ih =>
        simp only [Finset.sum_insert hi]
        have hk_i : Continuous (fun t ↦ |K ((t - x i) / h)|) := by fun_prop
        have hadd := hk_i.add ih
        rw [Pi.add_def] at hadd
        exact hadd
    exact hs Finset.univ
  obtain ⟨t₁, _, hmaxK⟩ := isCompact_Icc.exists_isMaxOn hne hsumK_cont.continuousOn
  set M_K : ℝ := sumAbsK t₁
  have hM_K_nn : 0 ≤ M_K := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  obtain ⟨t₂, _, hmaxr⟩ := isCompact_Icc.exists_isMaxOn hne hr_cont.abs.continuousOn
  set M_r : ℝ := |r t₂|
  have hM_r_nn : 0 ≤ M_r := abs_nonneg _
  set R_max : ℝ := ∑ i : Fin n, |r (x i)|
  set C₀ : ℝ := M_K * R_max / δ + M_r
  let g : Ω → ℝ → ℝ := fun ω t ↦
    (nadarayaWatson K h x (fun i ↦ r (x i) + ε i ω) t - r t) ^ 2
  let bound : Ω → ℝ := fun ω ↦
    2 * C₀ ^ 2 + 2 * (M_K / δ) ^ 2 * (n : ℝ) * ∑ i : Fin n, ε i ω ^ 2
  have hbound_int : Integrable bound P := by
    have hsum_int : Integrable (fun ω ↦ ∑ i : Fin n, ε i ω ^ 2) P := by
      have hs : ∀ s : Finset (Fin n), Integrable (fun ω ↦ ∑ i ∈ s, ε i ω ^ 2) P := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp only [Finset.sum_empty]; exact integrable_zero Ω ℝ P
        | @insert i s hi ih =>
          simp only [Finset.sum_insert hi]
          have hadd := (hε_mem i).integrable_sq.add ih
          rw [Pi.add_def] at hadd
          exact hadd
      exact hs Finset.univ
    exact (integrable_const (2 * C₀ ^ 2)).add (hsum_int.const_mul _)
  have hbound_prod : Integrable (fun p : Ω × ℝ ↦ bound p.1) (P.prod μ) :=
    hbound_int.comp_fst μ
  have hg_meas : AEStronglyMeasurable (Function.uncurry g) (P.prod μ) := by
    have hk (i : Fin n) :
        AEStronglyMeasurable (fun p : Ω × ℝ ↦ K ((p.2 - x i) / h)) (P.prod μ) :=
      (hK_cont.comp
        ((continuous_id.sub continuous_const).div_const h)).aestronglyMeasurable.comp_snd
    have hy (i : Fin n) :
        AEStronglyMeasurable (fun p : Ω × ℝ ↦ r (x i) + ε i p.1) (P.prod μ) :=
      (aestronglyMeasurable_const.add (hε_mem i).aestronglyMeasurable).comp_fst
    have hnum_meas :
        AEStronglyMeasurable
          (fun p : Ω × ℝ ↦ ∑ i : Fin n, K ((p.2 - x i) / h) * (r (x i) + ε i p.1))
          (P.prod μ) := by
      have hs : ∀ s : Finset (Fin n),
          AEStronglyMeasurable
            (fun p : Ω × ℝ ↦ ∑ i ∈ s, K ((p.2 - x i) / h) * (r (x i) + ε i p.1))
            (P.prod μ) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp only [Finset.sum_empty]; exact aestronglyMeasurable_const
        | @insert i s hi ih =>
          simp only [Finset.sum_insert hi]
          have hm_i : AEStronglyMeasurable
              (fun p : Ω × ℝ ↦ K ((p.2 - x i) / h) * (r (x i) + ε i p.1)) (P.prod μ) := by
            have hm0 := (hk i).mul (hy i)
            rw [Pi.mul_def] at hm0
            exact hm0
          have hadd := hm_i.add ih
          rw [Pi.add_def] at hadd
          exact hadd
      exact hs Finset.univ
    have hden_inv_meas :
        AEStronglyMeasurable (fun p : Ω × ℝ ↦ (den p.2)⁻¹) (P.prod μ) :=
      (hden_cont.measurable.inv.comp measurable_snd).aestronglyMeasurable
    have hnw_meas :
        AEStronglyMeasurable
          (fun p : Ω × ℝ ↦ nadarayaWatson K h x (fun i ↦ r (x i) + ε i p.1) p.2) (P.prod μ) := by
      have hm0 := hnum_meas.mul hden_inv_meas
      rw [Pi.mul_def] at hm0
      simpa only [nadarayaWatson, div_eq_mul_inv, den] using hm0
    have hdiff := hnw_meas.sub hr_cont.aestronglyMeasurable.comp_snd
    rw [Pi.sub_def] at hdiff
    exact hdiff.pow 2
  have h_ae_mem : ∀ᵐ p : Ω × ℝ ∂(P.prod μ), p.2 ∈ Set.Icc a b :=
    Measure.quasiMeasurePreserving_snd.ae
      ((ae_restrict_mem measurableSet_Ioc).mono fun _ ht ↦ Set.Ioc_subset_Icc_self ht)
  have hg_dom : ∀ᵐ p : Ω × ℝ ∂(P.prod μ), ‖Function.uncurry g p‖ ≤ bound p.1 := by
    filter_upwards [h_ae_mem] with p hp
    have hden_lb : δ ≤ |den p.2| := hmin hp
    have hsumK_ub : sumAbsK p.2 ≤ M_K := hmaxK hp
    have hr_ub : |r p.2| ≤ M_r := hmaxr hp
    have hK_ub (i : Fin n) : |K ((p.2 - x i) / h)| ≤ M_K :=
      (Finset.single_le_sum (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)).trans hsumK_ub
    have hnum_ub :
        |∑ i : Fin n, K ((p.2 - x i) / h) * (r (x i) + ε i p.1)| ≤
          M_K * R_max + M_K * ∑ i : Fin n, |ε i p.1| := by
      calc |∑ i : Fin n, K ((p.2 - x i) / h) * (r (x i) + ε i p.1)|
          ≤ ∑ i : Fin n, |K ((p.2 - x i) / h) * (r (x i) + ε i p.1)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin n, M_K * (|r (x i)| + |ε i p.1|) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [abs_mul]
            exact mul_le_mul (hK_ub i) (abs_add_le _ _) (abs_nonneg _) hM_K_nn
        _ = M_K * R_max + M_K * ∑ i : Fin n, |ε i p.1| := by
            simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, R_max]
    have hnw_ub :
        |nadarayaWatson K h x (fun i ↦ r (x i) + ε i p.1) p.2 - r p.2| ≤
          C₀ + (M_K / δ) * ∑ i : Fin n, |ε i p.1| := by
      have hdiv :
          |nadarayaWatson K h x (fun i ↦ r (x i) + ε i p.1) p.2| ≤
            (M_K * R_max + M_K * ∑ i : Fin n, |ε i p.1|) / δ := by
        unfold nadarayaWatson
        rw [abs_div]
        have hpos_den : 0 < |den p.2| := lt_of_lt_of_le hδ_pos hden_lb
        calc _ ≤ (M_K * R_max + M_K * ∑ i : Fin n, |ε i p.1|) / |den p.2| :=
              div_le_div_of_nonneg_right hnum_ub hpos_den.le
          _ ≤ (M_K * R_max + M_K * ∑ i : Fin n, |ε i p.1|) / δ :=
              div_le_div_of_nonneg_left
                (add_nonneg (mul_nonneg hM_K_nn (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
                  (mul_nonneg hM_K_nn (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)))
                hδ_pos hden_lb
      calc |nadarayaWatson K h x (fun i ↦ r (x i) + ε i p.1) p.2 - r p.2|
          ≤ |nadarayaWatson K h x (fun i ↦ r (x i) + ε i p.1) p.2| + |r p.2| := abs_sub _ _
        _ ≤ (M_K * R_max + M_K * ∑ i : Fin n, |ε i p.1|) / δ + M_r :=
            add_le_add hdiv hr_ub
        _ = C₀ + (M_K / δ) * ∑ i : Fin n, |ε i p.1| := by simp only [C₀]; ring
    have hsq_sum : (∑ i : Fin n, |ε i p.1|) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, ε i p.1 ^ 2 := by
      have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n)))
        (f := fun i ↦ |ε i p.1|)
      simpa only [Finset.card_fin, sq_abs] using hcs
    rw [Real.norm_eq_abs, Function.uncurry_apply_pair, abs_of_nonneg (sq_nonneg _)]
    have h1 :
        (nadarayaWatson K h x (fun i ↦ r (x i) + ε i p.1) p.2 - r p.2) ^ 2 ≤
          (C₀ + (M_K / δ) * ∑ i : Fin n, |ε i p.1|) ^ 2 := by
      rw [← sq_abs (nadarayaWatson K h x (fun i ↦ r (x i) + ε i p.1) p.2 - r p.2)]
      exact pow_le_pow_left₀ (abs_nonneg _) hnw_ub 2
    have h2 :
        (C₀ + (M_K / δ) * ∑ i : Fin n, |ε i p.1|) ^ 2 ≤
          2 * C₀ ^ 2 + 2 * ((M_K / δ) * ∑ i : Fin n, |ε i p.1|) ^ 2 := by
      nlinarith [sq_nonneg (C₀ - (M_K / δ) * ∑ i : Fin n, |ε i p.1|)]
    calc (nadarayaWatson K h x (fun i ↦ r (x i) + ε i p.1) p.2 - r p.2) ^ 2
        ≤ 2 * C₀ ^ 2 + 2 * ((M_K / δ) * ∑ i : Fin n, |ε i p.1|) ^ 2 := h1.trans h2
      _ = 2 * C₀ ^ 2 + 2 * (M_K / δ) ^ 2 * (∑ i : Fin n, |ε i p.1|) ^ 2 := by ring
      _ ≤ 2 * C₀ ^ 2 + 2 * (M_K / δ) ^ 2 * ((n : ℝ) * ∑ i : Fin n, ε i p.1 ^ 2) :=
          add_le_add_right (mul_le_mul_of_nonneg_left hsq_sum (by positivity)) _
      _ = bound p.1 := by dsimp only [bound]; ring
  have hg_int : Integrable (Function.uncurry g) (P.prod μ) :=
    hbound_prod.mono' hg_meas hg_dom
  have hswap := MeasureTheory.integral_integral_swap hg_int
  have hlhs :
      P[fun ω ↦ ∫ t in a..b,
          (nadarayaWatson K h x (fun i ↦ r (x i) + ε i ω) t - r t) ^ 2] =
        ∫ ω, ∫ t, g ω t ∂μ ∂P := by
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    exact intervalIntegral.integral_of_le hab
  have hrhs :
      ∫ t in a..b, Ch06.mse P (fun ω ↦ nadarayaWatson K h x (fun i ↦ r (x i) + ε i ω) t) (r t) =
        ∫ t, ∫ ω, g ω t ∂P ∂μ := by
    rw [intervalIntegral.integral_of_le hab]
    rfl
  rw [hlhs, hrhs, hswap]

end NadarayaWatsonAsymptotics

end AllOfStatistics.Ch20

