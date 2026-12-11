/-
Copyright (c) 2026 All of Statistics Formalization Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: All of Statistics Formalization Contributors
-/
module

public import AllOfStatistics.Ch05_Convergence
public import AllOfStatistics.Ch07_EmpiricalCDF
public import AllOfStatistics.Ch09_Parametric
public import AllOfStatistics.Ch10_Testing
public import AllOfStatistics.Ch14_Multivariate
public import AllOfStatistics.Ch19_LogLinearModels
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.UnitInterval
public import TauCeti.Probability.BrownianMotion.Bridge.Standard
public import TauCeti.Probability.Cdf.KolmogorovDist
public import TauCeti.Probability.Distributions.Gaussian.ChiSquared

import AllOfStatistics.Ch01_Probability
import AllOfStatistics.Ch02_RandomVariables
import AllOfStatistics.Ch04_Inequalities
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.LinearAlgebra.Matrix.PosDef.Basic
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.MeasureTheory.Measure.Tight.ContinuousMap
import TauCeti.Probability.Cdf.Polya
import TauCeti.Probability.CentralLimitTheorem.Multivariate
import TauCeti.Probability.CramerWold
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Process.Kolmogorov.Basic
import TauCeti.Probability.Process.Kolmogorov.Edges
import TauCeti.Probability.Quantile

/-!
# Chapter 15: Analysis of Contingency Tables and Two-Sample Inference

Formalization of contingency table statistics, asymptotic distributions, independence
characterizations, two-sample Kolmogorov–Smirnov distance, and rare-disease relative risk
approximation from Chapter 15 of Larry Wasserman's *All of Statistics*.

## Main definitions

* `AllOfStatistics.Ch15.rowSum`, `AllOfStatistics.Ch15.colSum`,
  `AllOfStatistics.Ch15.tableTotal`, `AllOfStatistics.Ch15.expectedCount`: row/column
  marginals, table grand total, and independence expected cell values `E_{ij} = R_i C_j / N`.
* `AllOfStatistics.Ch15.oddsRatio`, `AllOfStatistics.Ch15.logOddsRatio`: 2×2 odds ratio `ψ` and
  log-odds ratio `γ = log ψ` (Wasserman, Definition 15.1).
* `AllOfStatistics.Ch15.pearsonChiSq`, `AllOfStatistics.Ch15.lrtStatistic`: Pearson `χ²` and
  likelihood-ratio `G²` test statistics for `I × J` tables.
* `AllOfStatistics.Ch15.condCDF`: conditional CDF `P(Z ≤ z | Y = y)` for discrete `Y`.
* `AllOfStatistics.Ch15.ksTwoSampleDist`: two-sample Kolmogorov–Smirnov statistic
  `sup_x |F̂₁(x) - F̂₂(x)|` (Wasserman, Theorem 15.12).
* `AllOfStatistics.Ch15.kolmogorovCDF`, `AllOfStatistics.Ch15.brownianBridgeSup`,
  `AllOfStatistics.Ch15.ksTwoSampleScaled`, `AllOfStatistics.Ch15.ksOneSampleScaled`,
  `AllOfStatistics.Ch15.empiricalBridgePath`: limiting Kolmogorov CDF `K(t)`, Brownian bridge
  supremum norm `‖B‖_∞`, scaled two-sample/one-sample KS statistics, and linearly interpolated
  empirical bridge path on `[0, 1]` (Wasserman, Theorem 15.12).
* `AllOfStatistics.Ch15.relativeRisk`: 2×2 relative risk `P(D = 1 | E = 1) / P(D = 1 | E = 0)`
  under exposed/diseased orientation (row `0`/`1` = unexposed/exposed, col `0`/`1` =
  healthy/diseased).

## Main results

* `AllOfStatistics.Ch15.indep_iff_oddsRatio_eq_one`,
  `AllOfStatistics.Ch15.indep_iff_logOddsRatio_eq_zero`: 2×2 independence iff `ψ = 1` iff
  `γ = 0` (Wasserman, Theorem 15.2).
* `AllOfStatistics.Ch15.chiSq_lrt_nonneg`, `AllOfStatistics.Ch15.chiSq_eq_zero_iff_indep`,
  `AllOfStatistics.Ch15.lrt_eq_zero_iff_indep`,
  `AllOfStatistics.Ch15.abs_lrtStatistic_sub_pearsonChiSq_le`,
  `AllOfStatistics.Ch15.pearsonChiSq_asymptotically_chiSq`,
  `AllOfStatistics.Ch15.lrtStatistic_asymptotically_chiSq`,
  `AllOfStatistics.Ch15.pearsonChiSq_IJ_asymptotically_chiSq`,
  `AllOfStatistics.Ch15.lrtStatistic_IJ_asymptotically_chiSq`,
  `AllOfStatistics.Ch15.pearsonChiSq_IJ_asymptotically_chiSq_of_hasLaw`,
  `AllOfStatistics.Ch15.lrtStatistic_IJ_asymptotically_chiSq_of_hasLaw`: nonnegativity, exact zero
  characterizations via Gibbs' inequality, local cubic remainder `|G² - χ²| = O(‖δ‖³)`, `χ²(1)`
  2×2 calibration, and general `I × J` `χ²_{(I-1)(J-1)}` asymptotic calibration under
  independence (Wasserman, Theorems 15.3, 15.4, 15.9).
* `AllOfStatistics.Ch15.logOddsRatio_mle_asymptotically_normal`,
  `AllOfStatistics.Ch15.oddsRatio_mle_asymptotically_normal`: asymptotic normality of `γ̂`
  and `ψ̂` via the multinomial MLE CLT and delta method (Wasserman, Theorem 15.6).
* `AllOfStatistics.Ch15.discrete_continuous_indep_iff_eq_cdf`: discrete `Y` and real `Z` are
  independent iff all conditional CDFs `P(Z ≤ z | Y = y)` agree (Wasserman, Theorem 15.11).
* `AllOfStatistics.Ch15.ksTwoSampleDist_le_add_kolmogorovDist`,
  `AllOfStatistics.Ch15.empiricalBridgePath_tendstoInDistribution_brownianBridge`,
  `AllOfStatistics.Ch15.brownianBridgeSup_cdf_eq_kolmogorovCDF`,
  `AllOfStatistics.Ch15.continuous_kolmogorovCDF`,
  `AllOfStatistics.Ch15.nullSingletonClass_map_brownianBridgeSup`,
  `AllOfStatistics.Ch15.ksTwoSampleScaled_tendstoInDistribution_brownianBridgeSup`,
  `AllOfStatistics.Ch15.ksTwoSampleScaled_tendsto_kolmogorovCDF`,
  `AllOfStatistics.Ch15.ksTwoSampleScaled_seq_tendsto_kolmogorovCDF`,
  `AllOfStatistics.Ch15.ksTwoSample_asymptotic_tail`,
  `AllOfStatistics.Ch15.ksTwoSample_asymptotic_level`,
  `AllOfStatistics.Ch15.ksOneSampleScaled_tendstoInDistribution_brownianBridgeSup`,
  `AllOfStatistics.Ch15.ksOneSampleScaled_tendsto_kolmogorovCDF`: finite-sample KS triangle bound,
  functional Donsker convergence to the Brownian bridge, exact Kolmogorov series identity for
  `‖B‖_∞`, full general-unbalanced two-sample KS convergence and asymptotic level-`α`
  calibration, and one-sample KS convergence for arbitrary atomless `ν` (Wasserman,
  Theorem 15.12).
* `AllOfStatistics.Ch15.relativeRisk_div_oddsRatio`,
  `AllOfStatistics.Ch15.oddsRatio_div_relativeRisk`,
  `AllOfStatistics.Ch15.rare_disease_oddsRatio_approx_relRisk`: exact `RR / OR` and `OR / RR`
  identities and convergence to `1` as `P(D = 1) → 0` (Wasserman, Theorem 15.13).
-/

@[expose] public section

open Convexity Filter Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace AllOfStatistics.Ch15

section OddsRatioAndIndependence

/-- **Row marginal sum** `R_i = ∑_j X_{ij}` of a finite contingency table `X`. -/
def rowSum {ι κ : Type*} [Fintype ι] [Fintype κ] (X : ι → κ → ℝ) (i : ι) : ℝ :=
  ∑ j : κ, X i j

/-- **Column marginal sum** `C_j = ∑_i X_{ij}` of a finite contingency table `X`. -/
def colSum {ι κ : Type*} [Fintype ι] [Fintype κ] (X : ι → κ → ℝ) (j : κ) : ℝ :=
  ∑ i : ι, X i j

/-- **Grand total** `N = ∑_i ∑_j X_{ij}` of a finite contingency table `X`. -/
def tableTotal {ι κ : Type*} [Fintype ι] [Fintype κ] (X : ι → κ → ℝ) : ℝ :=
  ∑ i : ι, ∑ j : κ, X i j

/-- **Expected cell value under independence** `E_{ij} = R_i C_j / N`. -/
noncomputable def expectedCount {ι κ : Type*} [Fintype ι] [Fintype κ] (X : ι → κ → ℝ)
    (i : ι) (j : κ) : ℝ :=
  rowSum X i * colSum X j / tableTotal X

/-- **Odds Ratio** of a 2×2 table `p : Fin 2 → Fin 2 → ℝ` (Wasserman, Definition 15.1):
`ψ = (p₀₀ p₁₁) / (p₀₁ p₁₀)`. -/
noncomputable def oddsRatio (p : Fin 2 → Fin 2 → ℝ) : ℝ :=
  (p 0 0 * p 1 1) / (p 0 1 * p 1 0)

/-- **Log-Odds Ratio** of a 2×2 table `p : Fin 2 → Fin 2 → ℝ` (Wasserman, Definition 15.1):
`γ = log ψ`. -/
noncomputable def logOddsRatio (p : Fin 2 → Fin 2 → ℝ) : ℝ :=
  Real.log (oddsRatio p)

theorem oddsRatio_pos {p : Fin 2 → Fin 2 → ℝ} (hp : ∀ i j, 0 < p i j) :
    0 < oddsRatio p :=
  div_pos (mul_pos (hp 0 0) (hp 1 1)) (mul_pos (hp 0 1) (hp 1 0))

theorem logOddsRatio_eq_log_sub {p : Fin 2 → Fin 2 → ℝ} (hp : ∀ i j, 0 < p i j) :
    logOddsRatio p =
      Real.log (p 0 0) + Real.log (p 1 1) - Real.log (p 0 1) - Real.log (p 1 0) := by
  rw [logOddsRatio, oddsRatio, Real.log_div (mul_pos (hp 0 0) (hp 1 1)).ne'
    (mul_pos (hp 0 1) (hp 1 0)).ne', Real.log_mul (hp 0 0).ne' (hp 1 1).ne',
    Real.log_mul (hp 0 1).ne' (hp 1 0).ne']
  ring

/-- **2×2 Independence iff Odds Ratio Equals 1** (Wasserman, Theorem 15.2):
For a strictly positive 2×2 probability table `p`, row and column variables are independent
if and only if `oddsRatio p = 1`. -/
theorem indep_iff_oddsRatio_eq_one {p : Fin 2 → Fin 2 → ℝ}
    (hsum : ∑ i : Fin 2, ∑ j : Fin 2, p i j = 1) (hp : ∀ i j, 0 < p i j) :
    (∀ i j, p i j = (∑ b : Fin 2, p i b) * (∑ a : Fin 2, p a j)) ↔ oddsRatio p = 1 := by
  have hden : p 0 1 * p 1 0 ≠ 0 := (mul_pos (hp 0 1) (hp 1 0)).ne'
  simp only [Fin.sum_univ_two] at hsum ⊢
  constructor
  · intro hind
    have h00 := hind 0 0
    have h11 := hind 1 1
    have h01 := hind 0 1
    have h10 := hind 1 0
    rw [oddsRatio, div_eq_one_iff_eq hden]
    calc p 0 0 * p 1 1
        = ((p 0 0 + p 0 1) * (p 0 0 + p 1 0)) * ((p 1 0 + p 1 1) * (p 0 1 + p 1 1)) := by
          conv_lhs => rw [h00, h11]
      _ = ((p 0 0 + p 0 1) * (p 0 1 + p 1 1)) * ((p 1 0 + p 1 1) * (p 0 0 + p 1 0)) := by ring
      _ = p 0 1 * p 1 0 := by
          conv_rhs => rw [h01, h10]
  · intro hor
    have hcross : p 0 0 * p 1 1 = p 0 1 * p 1 0 := (div_eq_one_iff_eq hden).mp hor
    have h00 : p 0 0 = (p 0 0 + p 0 1) * (p 0 0 + p 1 0) := by
      linear_combination -p 0 0 * hsum + hcross
    have h01 : p 0 1 = (p 0 0 + p 0 1) * (p 0 1 + p 1 1) := by
      linear_combination -p 0 1 * hsum - hcross
    have h10 : p 1 0 = (p 1 0 + p 1 1) * (p 0 0 + p 1 0) := by
      linear_combination -p 1 0 * hsum - hcross
    have h11 : p 1 1 = (p 1 0 + p 1 1) * (p 0 1 + p 1 1) := by
      linear_combination -p 1 1 * hsum + hcross
    intro i j
    fin_cases i <;> fin_cases j
    · exact h00
    · exact h01
    · exact h10
    · exact h11

/-- For a strictly positive 2×2 table, `oddsRatio p = 1 ↔ logOddsRatio p = 0`. -/
theorem oddsRatio_eq_one_iff_logOddsRatio_eq_zero {p : Fin 2 → Fin 2 → ℝ}
    (hp : ∀ i j, 0 < p i j) :
    oddsRatio p = 1 ↔ logOddsRatio p = 0 := by
  have hpos := oddsRatio_pos hp
  rw [logOddsRatio, Real.log_eq_zero]
  refine ⟨fun h ↦ Or.inr (Or.inl h), fun h ↦ ?_⟩
  rcases h with h0 | h1 | hn1
  · exact absurd h0 hpos.ne'
  · exact h1
  · linarith

/-- **2×2 Independence iff Log-Odds Ratio Vanishes** (Wasserman, Theorem 15.2):
For a strictly positive 2×2 probability table `p`, row and column variables are independent
if and only if `logOddsRatio p = 0`. -/
theorem indep_iff_logOddsRatio_eq_zero {p : Fin 2 → Fin 2 → ℝ}
    (hsum : ∑ i : Fin 2, ∑ j : Fin 2, p i j = 1) (hp : ∀ i j, 0 < p i j) :
    (∀ i j, p i j = (∑ b : Fin 2, p i b) * (∑ a : Fin 2, p a j)) ↔ logOddsRatio p = 0 :=
  (indep_iff_oddsRatio_eq_one hsum hp).trans (oddsRatio_eq_one_iff_logOddsRatio_eq_zero hp)

end OddsRatioAndIndependence

section ChiSquareAndLRT

/-- **Pearson's Chi-Squared Statistic** for a finite `ι × κ` table `X`
(Wasserman, §15.2–15.3): `χ² = ∑_{i, j} (X_{ij} - E_{ij})² / E_{ij}`. -/
noncomputable def pearsonChiSq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : ι → κ → ℝ) : ℝ :=
  ∑ i : ι, ∑ j : κ, (X i j - expectedCount X i j) ^ 2 / expectedCount X i j

/-- **Likelihood Ratio Test Statistic `G²`** for a finite `ι × κ` table `X` (Wasserman, §15.3):
`G² = 2 ∑_{i, j} X_{ij} log (X_{ij} / E_{ij})`. -/
noncomputable def lrtStatistic {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : ι → κ → ℝ) : ℝ :=
  2 * ∑ i : ι, ∑ j : κ, X i j * Real.log (X i j / expectedCount X i j)

theorem rowSum_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] {X : ι → κ → ℝ}
    (hX : ∀ i j, 0 ≤ X i j) (i : ι) : 0 ≤ rowSum X i :=
  Finset.sum_nonneg fun j _ ↦ hX i j

theorem colSum_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] {X : ι → κ → ℝ}
    (hX : ∀ i j, 0 ≤ X i j) (j : κ) : 0 ≤ colSum X j :=
  Finset.sum_nonneg fun i _ ↦ hX i j

theorem tableTotal_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] {X : ι → κ → ℝ}
    (hX : ∀ i j, 0 ≤ X i j) : 0 ≤ tableTotal X :=
  Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hX i j

theorem expectedCount_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] {X : ι → κ → ℝ}
    (hX : ∀ i j, 0 ≤ X i j) (i : ι) (j : κ) : 0 ≤ expectedCount X i j :=
  div_nonneg (mul_nonneg (rowSum_nonneg hX i) (colSum_nonneg hX j)) (tableTotal_nonneg hX)

theorem expectedCount_pos_of_pos {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι]
    [Nonempty κ] {X : ι → κ → ℝ} (hX : ∀ i j, 0 < X i j) (i : ι) (j : κ) :
    0 < expectedCount X i j := by
  have hrow : 0 < rowSum X i := Finset.sum_pos (fun b _ ↦ hX i b) Finset.univ_nonempty
  have hcol : 0 < colSum X j := Finset.sum_pos (fun a _ ↦ hX a j) Finset.univ_nonempty
  have htot : 0 < tableTotal X :=
    Finset.sum_pos (fun a _ ↦ Finset.sum_pos (fun b _ ↦ hX a b) Finset.univ_nonempty)
      Finset.univ_nonempty
  exact div_pos (mul_pos hrow hcol) htot

theorem sum_expectedCount_eq_tableTotal {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : ι → κ → ℝ) (htot : tableTotal X ≠ 0) :
    ∑ i : ι, ∑ j : κ, expectedCount X i j = tableTotal X := by
  simp only [expectedCount, ← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_mul]
  have hr : ∑ i : ι, rowSum X i = tableTotal X := rfl
  have hc : ∑ j : κ, colSum X j = tableTotal X := by
    simp only [colSum, tableTotal]
    exact Finset.sum_comm
  rw [hr, hc, mul_div_cancel_right₀ _ htot]

private lemma cell_kl_term_nonneg {x e : ℝ} (hx : 0 ≤ x) (he : 0 < e) :
    0 ≤ x * Real.log (x / e) - (x - e) := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp [he.le]
  · have hlog : Real.log (e / x) ≤ e / x - 1 := Real.log_le_sub_one_of_pos (div_pos he hx_pos)
    have hneg : Real.log (e / x) = -Real.log (x / e) := by
      rw [Real.log_div he.ne' hx_pos.ne', Real.log_div hx_pos.ne' he.ne']
      ring
    rw [hneg] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hx_pos.le
    have hsimp : x * (e / x - 1) = e - x := by
      field_simp [hx_pos.ne']
    linarith

private lemma cell_kl_term_eq_zero_iff {x e : ℝ} (hx : 0 ≤ x) (he : 0 < e) :
    x * Real.log (x / e) - (x - e) = 0 ↔ x = e := by
  constructor
  · intro hzero
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · simp only [zero_mul, zero_sub, neg_neg] at hzero
      linarith
    · have hlog_eq : Real.log (e / x) = e / x - 1 := by
        have hneg : Real.log (e / x) = -Real.log (x / e) := by
          rw [Real.log_div he.ne' hx_pos.ne', Real.log_div hx_pos.ne' he.ne']
          ring
        have hmul_eq : x * Real.log (e / x) = e - x := by
          rw [hneg]
          linarith
        have hxne : x ≠ 0 := hx_pos.ne'
        field_simp [hxne]
        linarith
      by_contra hne
      have hdiv_ne : e / x ≠ 1 := by
        intro h1
        exact hne ((div_eq_one_iff_eq hx_pos.ne').mp h1).symm
      have hlt := Real.log_lt_sub_one_of_pos (div_pos he hx_pos) hdiv_ne
      linarith
  · intro hxe
    rw [hxe, div_self he.ne', Real.log_one, mul_zero, sub_self, sub_zero]

/-- **Nonnegativity of `pearsonChiSq` and `lrtStatistic`** (Wasserman, Theorems 15.3–15.4):
For any nonnegative contingency table `X` with positive expected cell counts (in particular, any
positive cell table), both `0 ≤ pearsonChiSq X` and `0 ≤ lrtStatistic X`. -/
theorem chiSq_lrt_nonneg_of_expected_pos {ι κ : Type*} [Fintype ι] [Fintype κ]
    {X : ι → κ → ℝ} (hX : ∀ i j, 0 ≤ X i j) (hE : ∀ i j, 0 < expectedCount X i j) :
    0 ≤ pearsonChiSq X ∧ 0 ≤ lrtStatistic X := by
  have hchi : 0 ≤ pearsonChiSq X :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      div_nonneg (sq_nonneg _) (hE i j).le
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [pearsonChiSq, lrtStatistic]
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · simp [pearsonChiSq, lrtStatistic]
  have htot : tableTotal X ≠ 0 := by
    have h0 : 0 < expectedCount X (Classical.arbitrary ι) (Classical.arbitrary κ) :=
      hE _ _
    intro hzero
    rw [expectedCount, hzero, div_zero] at h0
    exact lt_irrefl 0 h0
  have hsum_diff :
      ∑ i : ι, ∑ j : κ, (X i j * Real.log (X i j / expectedCount X i j) -
        (X i j - expectedCount X i j)) =
      ∑ i : ι, ∑ j : κ, X i j * Real.log (X i j / expectedCount X i j) := by
    simp only [Finset.sum_sub_distrib]
    have hzero :
        (∑ i : ι, ∑ j : κ, X i j) - ∑ i : ι, ∑ j : κ, expectedCount X i j = 0 := by
      rw [sum_expectedCount_eq_tableTotal X htot]
      change tableTotal X - tableTotal X = 0
      ring
    rw [hzero, sub_zero]
  have hlrt_nonneg : 0 ≤ lrtStatistic X := by
    rw [lrtStatistic, ← hsum_diff]
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
    exact cell_kl_term_nonneg (hX i j) (hE i j)
  exact ⟨hchi, hlrt_nonneg⟩

/-- **Nonnegativity of `pearsonChiSq` and `lrtStatistic`** (positive-cell form,
Wasserman, Theorems 15.3–15.4). -/
theorem chiSq_lrt_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] {X : ι → κ → ℝ}
    (hX : ∀ i j, 0 < X i j) :
    0 ≤ pearsonChiSq X ∧ 0 ≤ lrtStatistic X := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [pearsonChiSq, lrtStatistic]
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · simp [pearsonChiSq, lrtStatistic]
  exact chiSq_lrt_nonneg_of_expected_pos (fun i j ↦ (hX i j).le)
    (expectedCount_pos_of_pos hX)

/-- **Zero Characterization of Pearson `χ²`** (Wasserman, Theorem 15.3):
When expected counts are strictly positive, `pearsonChiSq X = 0` iff `X_{ij} = E_{ij}` for all
cells `(i, j)`. -/
theorem chiSq_eq_zero_iff_indep {ι κ : Type*} [Fintype ι] [Fintype κ] {X : ι → κ → ℝ}
    (hE : ∀ i j, 0 < expectedCount X i j) :
    pearsonChiSq X = 0 ↔ ∀ i j, X i j = expectedCount X i j := by
  rw [pearsonChiSq, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ div_nonneg (sq_nonneg _) (hE i j).le]
  simp only [Finset.mem_univ, forall_const]
  constructor
  · intro h i j
    have hij := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      div_nonneg (sq_nonneg _) (hE i k).le).mp (h i) j (Finset.mem_univ j)
    rw [div_eq_zero_iff, sq_eq_zero_iff] at hij
    rcases hij with hsub | h0
    · exact sub_eq_zero.mp hsub
    · exact absurd h0 (hE i j).ne'
  · intro h i
    exact Finset.sum_eq_zero fun j _ ↦ by simp [h i j]

/-- **Zero Characterization of Likelihood Ratio `G²`** (Wasserman, Theorem 15.4):
For nonnegative tables with positive expected counts, `lrtStatistic X = 0` iff `X_{ij} = E_{ij}`
for all cells `(i, j)`. -/
theorem lrt_eq_zero_iff_indep {ι κ : Type*} [Fintype ι] [Fintype κ] {X : ι → κ → ℝ}
    (hX : ∀ i j, 0 ≤ X i j) (hE : ∀ i j, 0 < expectedCount X i j) :
    lrtStatistic X = 0 ↔ ∀ i j, X i j = expectedCount X i j := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [lrtStatistic]
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · simp [lrtStatistic]
  have htot : tableTotal X ≠ 0 := by
    have h0 := hE (Classical.arbitrary ι) (Classical.arbitrary κ)
    intro hzero
    rw [expectedCount, hzero, div_zero] at h0
    exact lt_irrefl 0 h0
  have hsum_diff :
      ∑ i : ι, ∑ j : κ, (X i j * Real.log (X i j / expectedCount X i j) -
        (X i j - expectedCount X i j)) =
      ∑ i : ι, ∑ j : κ, X i j * Real.log (X i j / expectedCount X i j) := by
    simp only [Finset.sum_sub_distrib]
    have hzero :
        (∑ i : ι, ∑ j : κ, X i j) - ∑ i : ι, ∑ j : κ, expectedCount X i j = 0 := by
      rw [sum_expectedCount_eq_tableTotal X htot]
      change tableTotal X - tableTotal X = 0
      ring
    rw [hzero, sub_zero]
  rw [lrtStatistic, mul_eq_zero]
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  simp only [h2, false_or, ← hsum_diff]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    cell_kl_term_nonneg (hX i j) (hE i j)]
  simp only [Finset.mem_univ, forall_const]
  constructor
  · intro h i j
    have hij := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      cell_kl_term_nonneg (hX i k) (hE i k)).mp (h i) j (Finset.mem_univ j)
    exact (cell_kl_term_eq_zero_iff (hX i j) (hE i j)).mp hij
  · intro h i
    exact Finset.sum_eq_zero fun j _ ↦
      (cell_kl_term_eq_zero_iff (hX i j) (hE i j)).mpr (h i j)

private lemma abs_two_mul_kl_sub_sq_le {u : ℝ} (hu : u ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    |2 * ((1 + u) * Real.log (1 + u) - u) - u ^ 2| ≤ (4 / 3) * |u| ^ 3 := by
  let h : ℝ → ℝ := fun t ↦ 2 * ((1 + t) * Real.log (1 + t) - t) - t ^ 2
  let h' : ℝ → ℝ := fun t ↦ 2 * (Real.log (1 + t) - t)
  have hh_deriv : ∀ t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), HasDerivAt h (h' t) t := by
    intro t ht
    have h1t : 0 < 1 + t := by linarith [ht.1]
    have hd1 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := (hasDerivAt_id t).const_add 1
    have hdlog : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 / (1 + t)) t := by
      simpa only [one_div] using hd1.log h1t.ne'
    have hdmul : HasDerivAt (fun s : ℝ ↦ (1 + s) * Real.log (1 + s))
        (1 * Real.log (1 + t) + (1 + t) * (1 / (1 + t))) t := hd1.mul hdlog
    have hdsub : HasDerivAt (fun s : ℝ ↦ (1 + s) * Real.log (1 + s) - s)
        (Real.log (1 + t)) t := by
      have hsimp : 1 * Real.log (1 + t) + (1 + t) * (1 / (1 + t)) - 1 = Real.log (1 + t) := by
        field_simp [h1t.ne']
        ring
      simpa only [hsimp] using hdmul.fun_sub (hasDerivAt_id' t)
    have hdsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t)
    have hcomb := (hdsub.const_mul 2).fun_sub hdsq
    have hval : 2 * Real.log (1 + t) - 2 * t = h' t := by simp only [h']; ring
    simpa only [h, hval] using hcomb
  have hh'_bound : ∀ t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), |h' t| ≤ 4 * t ^ 2 := by
    intro t ht
    have h1t : 0 < 1 + t := by linarith [ht.1]
    have h_upper : Real.log (1 + t) ≤ t := by
      simpa using Real.log_le_sub_one_of_pos h1t
    have h_inv : Real.log ((1 + t)⁻¹) ≤ (1 + t)⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos (inv_pos.mpr h1t)
    rw [Real.log_inv] at h_inv
    have h_lower : t / (1 + t) ≤ Real.log (1 + t) := by
      have hdiv : (1 + t)⁻¹ - 1 = -(t / (1 + t)) := by
        field_simp [h1t.ne']
        ring
      linarith
    have h_diff_le : Real.log (1 + t) - t ≤ 0 := by linarith
    have h_diff_ge : -2 * t ^ 2 ≤ Real.log (1 + t) - t := by
      have hfrac : t / (1 + t) - t = -(t ^ 2 / (1 + t)) := by
        field_simp [h1t.ne']
        ring
      have hhalf : (1 / 2 : ℝ) ≤ 1 + t := by linarith [ht.1]
      have hle2 : t ^ 2 / (1 + t) ≤ 2 * t ^ 2 := by
        rw [div_le_iff₀ h1t]
        nlinarith [sq_nonneg t]
      linarith
    rw [abs_le]
    simp only [h']
    constructor <;> linarith
  let f₁ : ℝ → ℝ := fun t ↦ (4 / 3) * t ^ 3 - h t
  let f₂ : ℝ → ℝ := fun t ↦ h t + (4 / 3) * t ^ 3
  have hf₁_mono : MonotoneOn f₁ (Set.Icc (-1 / 2 : ℝ) (1 / 2)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) ?_
      (f' := fun t ↦ 4 * t ^ 2 - h' t) ?_ ?_
    · refine ContinuousOn.sub (by fun_prop) ?_
      exact fun t ht ↦ (hh_deriv t ht).continuousAt.continuousWithinAt
    · intro t ht
      have hd3 : HasDerivAt (fun s : ℝ ↦ (4 / 3 : ℝ) * s ^ 3) (4 * t ^ 2) t := by
        have hp := (hasDerivAt_pow 3 t).const_mul (4 / 3 : ℝ)
        convert hp using 1
        ring
      exact (hd3.fun_sub (hh_deriv t (interior_subset ht))).hasDerivWithinAt
    · intro t ht
      have hle := (abs_le.mp (hh'_bound t (interior_subset ht))).2
      linarith
  have hf₂_mono : MonotoneOn f₂ (Set.Icc (-1 / 2 : ℝ) (1 / 2)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) ?_
      (f' := fun t ↦ h' t + 4 * t ^ 2) ?_ ?_
    · refine ContinuousOn.add ?_ (by fun_prop)
      exact fun t ht ↦ (hh_deriv t ht).continuousAt.continuousWithinAt
    · intro t ht
      have hd3 : HasDerivAt (fun s : ℝ ↦ (4 / 3 : ℝ) * s ^ 3) (4 * t ^ 2) t := by
        have hp := (hasDerivAt_pow 3 t).const_mul (4 / 3 : ℝ)
        convert hp using 1
        ring
      exact ((hh_deriv t (interior_subset ht)).fun_add hd3).hasDerivWithinAt
    · intro t ht
      have hge := (abs_le.mp (hh'_bound t (interior_subset ht))).1
      linarith
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  have hf₁_0 : f₁ 0 = 0 := by simp [f₁, h]
  have hf₂_0 : f₂ 0 = 0 := by simp [f₂, h]
  rw [abs_le]
  rcases le_or_gt 0 u with hu0 | hu0
  · have h1 := hf₁_mono h0_mem hu hu0
    have h2 := hf₂_mono h0_mem hu hu0
    rw [hf₁_0] at h1
    rw [hf₂_0] at h2
    simp only [f₁, f₂] at h1 h2
    rw [abs_of_nonneg hu0]
    constructor <;> linarith
  · have h1 := hf₁_mono hu h0_mem hu0.le
    have h2 := hf₂_mono hu h0_mem hu0.le
    rw [hf₁_0] at h1
    rw [hf₂_0] at h2
    simp only [f₁, f₂] at h1 h2
    rw [abs_of_neg hu0]
    have hneg3 : (-u) ^ 3 = -(u ^ 3) := by ring
    rw [hneg3]
    constructor <;> linarith

/-- **Local Quadratic Taylor Bound Relating `G²` and `χ²`** (Wasserman, Theorem 15.9):
Whenever all cell ratios `δ_{ij} = X_{ij} / E_{ij} - 1` lie in `[-1/2, 1/2]` and expected
counts are strictly positive,
`|lrtStatistic X - pearsonChiSq X| ≤ (4 / 3) ∑ E_{ij} |δ_{ij}|³`. -/
theorem abs_lrtStatistic_sub_pearsonChiSq_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    {X : ι → κ → ℝ} (hE : ∀ i j, 0 < expectedCount X i j)
    (hδ : ∀ i j, |X i j / expectedCount X i j - 1| ≤ 1 / 2) :
    |lrtStatistic X - pearsonChiSq X| ≤
      (4 / 3 : ℝ) * ∑ i : ι, ∑ j : κ,
        expectedCount X i j * |X i j / expectedCount X i j - 1| ^ 3 := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [lrtStatistic, pearsonChiSq]
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · simp [lrtStatistic, pearsonChiSq]
  have htot : tableTotal X ≠ 0 := by
    have h0 := hE (Classical.arbitrary ι) (Classical.arbitrary κ)
    intro hzero
    rw [expectedCount, hzero, div_zero] at h0
    exact lt_irrefl 0 h0
  have hsum_zero2 :
      (∑ i : ι, ∑ j : κ, X i j) - ∑ i : ι, ∑ j : κ, expectedCount X i j = 0 := by
    rw [sum_expectedCount_eq_tableTotal X htot]
    change tableTotal X - tableTotal X = 0
    ring
  have hlrt_eq : lrtStatistic X =
      ∑ i : ι, ∑ j : κ,
        2 * expectedCount X i j *
          ((1 + (X i j / expectedCount X i j - 1)) *
            Real.log (1 + (X i j / expectedCount X i j - 1)) -
            (X i j / expectedCount X i j - 1)) := by
    have hlrt_shift : lrtStatistic X =
        2 * ∑ i : ι, ∑ j : κ,
          (X i j * Real.log (X i j / expectedCount X i j) -
            (X i j - expectedCount X i j)) := by
      rw [lrtStatistic]
      congr 1
      simp only [Finset.sum_sub_distrib, hsum_zero2, sub_zero]
    rw [hlrt_shift, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hene := (hE i j).ne'
    have h1 : 1 + (X i j / expectedCount X i j - 1) = X i j / expectedCount X i j := by ring
    rw [h1]
    field_simp [hene]
  have hchi_eq : pearsonChiSq X =
      ∑ i : ι, ∑ j : κ, expectedCount X i j * (X i j / expectedCount X i j - 1) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hene := (hE i j).ne'
    field_simp [hene]
  rw [hlrt_eq, hchi_eq, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  set u := X i j / expectedCount X i j - 1
  have hu_mem : u ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) :=
    ⟨by linarith [(abs_le.mp (hδ i j)).1], (abs_le.mp (hδ i j)).2⟩
  have hterm := abs_two_mul_kl_sub_sq_le hu_mem
  have hfactor :
      2 * expectedCount X i j * ((1 + u) * Real.log (1 + u) - u) -
        expectedCount X i j * u ^ 2 =
      expectedCount X i j * (2 * ((1 + u) * Real.log (1 + u) - u) - u ^ 2) := by ring
  rw [hfactor, abs_mul, abs_of_pos (hE i j)]
  calc expectedCount X i j * |2 * ((1 + u) * Real.log (1 + u) - u) - u ^ 2|
      ≤ expectedCount X i j * ((4 / 3) * |u| ^ 3) :=
        mul_le_mul_of_nonneg_left hterm (hE i j).le
    _ = (4 / 3) * (expectedCount X i j * |u| ^ 3) := by ring

end ChiSquareAndLRT

section Asymptotics2x2

/-- Converts a vector in `ℝ⁴` (`Fin 4 → ℝ`) to a 2×2 table `Fin 2 → Fin 2 → ℝ` via
`finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4` (`(0,0) ↦ 0`, `(0,1) ↦ 1`, `(1,0) ↦ 2`,
`(1,1) ↦ 3`). -/
def fin4ToTable (x : Fin 4 → ℝ) : Fin 2 → Fin 2 → ℝ :=
  fun i j ↦ x (finProdFinEquiv (i, j))

@[simp]
lemma fin4ToTable_00 (x : Fin 4 → ℝ) : fin4ToTable x 0 0 = x 0 := rfl

@[simp]
lemma fin4ToTable_01 (x : Fin 4 → ℝ) : fin4ToTable x 0 1 = x 1 := rfl

@[simp]
lemma fin4ToTable_10 (x : Fin 4 → ℝ) : fin4ToTable x 1 0 = x 2 := rfl

@[simp]
lemma fin4ToTable_11 (x : Fin 4 → ℝ) : fin4ToTable x 1 1 = x 3 := rfl

/-- The empirical cell-proportion vector `p̂ₙ = n⁻¹ • ∑_{k < n} Y_k` in
`EuclideanSpace ℝ (Fin 4)` for one-hot multinomial draws
`Y : ℕ → Ω → EuclideanSpace ℝ (Fin 4)`. -/
noncomputable def pHatVec {Ω : Type*} (Y : ℕ → Ω → EuclideanSpace ℝ (Fin 4))
    (n : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin 4) :=
  (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, Y k ω

/-- The 2×2 empirical proportion table induced by `pHatVec`. -/
noncomputable def pHatTable {Ω : Type*} (Y : ℕ → Ω → EuclideanSpace ℝ (Fin 4))
    (n : ℕ) (ω : Ω) : Fin 2 → Fin 2 → ℝ :=
  fin4ToTable (pHatVec Y n ω)

/-- The 2×2 probability table induced by a `StdSimplex NNReal (Fin 4)`. -/
def simplexToTable (p : StdSimplex NNReal (Fin 4)) : Fin 2 → Fin 2 → ℝ :=
  fin4ToTable fun i ↦ (p.weights i : ℝ)

private lemma aemeasurable_pHatVec {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y : ℕ → Ω → EuclideanSpace ℝ (Fin 4)} (hY : ∀ i, AEMeasurable (Y i) μ) (n : ℕ) :
    AEMeasurable (pHatVec Y n) μ := by
  unfold pHatVec
  exact (Finset.aemeasurable_fun_sum _ fun k _ ↦ hY k).const_smul ((n : ℝ)⁻¹)

private lemma tendstoInMeasure_pHatVec {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (p : StdSimplex NNReal (Fin 4))
    {Y : ℕ → Ω → EuclideanSpace ℝ (Fin 4)}
    (hindep : iIndepFun Y μ)
    (hY : ∀ i, HasLaw (Y i)
      ((TauCeti.Probability.multinomialMeasure 1 p).map
        TauCeti.Probability.multinomialToEuclidean) μ) :
    let pVec : EuclideanSpace ℝ (Fin 4) :=
      (EuclideanSpace.equiv (Fin 4) ℝ).symm (fun i ↦ (p.weights i : ℝ))
    TendstoInMeasure μ (fun n ω ↦ pHatVec Y n ω - pVec) atTop 0 := by
  intro pVec
  let covMat : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.diagonal (fun i ↦ (p.weights i : ℝ)) -
      Matrix.vecMulVec (fun i ↦ (p.weights i : ℝ)) fun i ↦ (p.weights i : ℝ)
  have hclt := Ch14.multinomial_mle_asymptotically_normal p hindep hY
    (Z := (id : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)))
    (μ' := multivariateGaussian 0 covMat) ⟨aemeasurable_id, Measure.map_id⟩
  have hBigO : IsBigOP μ
      (fun (n : ℕ) ω ↦ √(n : ℝ) • (pHatVec Y n ω - pVec)) atTop (fun _ ↦ 1) :=
    IsBigOP.of_tendstoInDistribution hclt
  have hsmul := hBigO.smul_tendsto_zero (tendsto_inv_atTop_zero.comp
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
  have h_little : IsLittleOP μ (fun n ω ↦ pHatVec Y n ω - pVec) atTop (fun _ ↦ 1) := by
    intro δ hδ
    refine (hsmul δ hδ).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hsq : √(n : ℝ) ≠ 0 :=
      Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn))
    congr 1
    ext ω
    simp [inv_smul_smul₀ hsq]
  exact isLittleOP_one_iff_tendstoInMeasure.mp h_little

private lemma hasLaw_sum_mul_multivariateGaussian {m : EuclideanSpace ℝ (Fin 4)}
    {covMat : Matrix (Fin 4) (Fin 4) ℝ} (hCov : covMat.PosSemidef) (g : Fin 4 → ℝ) :
    HasLaw (fun z : EuclideanSpace ℝ (Fin 4) ↦ ∑ i : Fin 4, g i * z i)
      (gaussianReal (∑ i : Fin 4, g i * m i) (g ⬝ᵥ (covMat *ᵥ g)).toNNReal)
      (multivariateGaussian m covMat) := by
  let A : Matrix (Fin 1) (Fin 4) ℝ := Matrix.of fun _ i ↦ g i
  have hlin := Ch14.mvn_linear (⟨aemeasurable_id, Measure.map_id⟩ :
    HasLaw (id : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
      (multivariateGaussian m covMat) (multivariateGaussian m covMat)) hCov A
  have hmarg := Ch14.mvn_marginal_coord (A.toEuclideanLin m)
    (Matrix.PosSemidef.mul_mul_transpose_same hCov A) (0 : Fin 1)
  have hcomp :
      (fun z : EuclideanSpace ℝ (Fin 4) ↦ (A.toEuclideanLin z) 0) =
        fun z ↦ ∑ i : Fin 4, g i * z i := by
    ext z
    simp [A, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have hmean : (A.toEuclideanLin m) 0 = ∑ i : Fin 4, g i * m i := by
    simp [A, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have hvar : (A * covMat * Aᵀ) 0 0 = g ⬝ᵥ (covMat *ᵥ g) := by
    simp only [A, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  refine ⟨by fun_prop, ?_⟩
  rw [← hcomp]
  have hm0 : Measurable fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0 :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable
  have hmA : Measurable (A.toEuclideanLin :
      EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 1)) :=
    A.toEuclideanLin.continuous_of_finiteDimensional.measurable
  have hlin_map :
      Measure.map (A.toEuclideanLin :
        EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 1))
        (multivariateGaussian m covMat) =
      multivariateGaussian (A.toEuclideanLin m) (A * covMat * Aᵀ) := hlin.map_eq
  change Measure.map ((fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) ∘ A.toEuclideanLin)
    (multivariateGaussian m covMat) = _
  rw [← Measure.map_map hm0 hmA, hlin_map, hmarg, hmean, hvar]

private lemma posSemidef_multinomialCov (p : StdSimplex NNReal (Fin 4)) :
    (Matrix.diagonal (fun i ↦ (p.weights i : ℝ)) -
      Matrix.vecMulVec (fun i ↦ (p.weights i : ℝ))
        fun i ↦ (p.weights i : ℝ)).PosSemidef := by
  have _ : IsProbabilityMeasure (TauCeti.Probability.multinomialMeasure 1 p) :=
    TauCeti.Probability.isProbabilityMeasure_multinomialMeasure 1 p
  have _ : IsProbabilityMeasure
      ((TauCeti.Probability.multinomialMeasure 1 p).map
        TauCeti.Probability.multinomialToEuclidean) :=
    (Measure.isProbabilityMeasure_map_iff
      TauCeti.Probability.measurable_multinomialToEuclidean.aemeasurable).mpr inferInstance
  have hmem := TauCeti.Probability.memLp_id_map_multinomialToEuclidean_multinomialMeasure 1 p
  have hcov := Ch03.posSemidef_covMatrix_map (X := id) hmem
  rw [Measure.map_id,
    TauCeti.Probability.covMatrix_map_multinomialToEuclidean_multinomialMeasure 1 p,
    Nat.cast_one, one_smul] at hcov
  refine (congrArg Matrix.PosSemidef ?_).mpr hcov
  ext i j
  simp [Matrix.diagonal_apply]

private lemma grad_dot_multinomialCov_eq {p g : Fin 4 → ℝ}
    (hsum : ∑ i : Fin 4, g i * p i = 0) :
    g ⬝ᵥ ((Matrix.diagonal p - Matrix.vecMulVec p p) *ᵥ g) =
      ∑ i : Fin 4, p i * (g i) ^ 2 := by
  have hpg : p ⬝ᵥ g = 0 := by
    simpa [dotProduct, mul_comm] using hsum
  rw [Matrix.sub_mulVec, Matrix.vecMulVec_mulVec, hpg, MulOpposite.op_zero, zero_smul, sub_zero,
    dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mulVec_diagonal]
  ring

private lemma tendstoInDistribution_to_const_mean {Ω Ω' Ω'' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [MeasurableSpace Ω''] {μ : Measure Ω} {μ' : Measure Ω'}
    {μ'' : Measure Ω''} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    [IsProbabilityMeasure μ''] {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ} {W : Ω'' → ℝ}
    {ν : Measure ℝ} (hX : TendstoInDistribution X atTop Z (fun _ ↦ μ) μ')
    (hZ : HasLaw Z ν μ') (hW : HasLaw W ν μ'') :
    TendstoInDistribution X atTop W (fun _ ↦ μ) μ'' := by
  refine ⟨hX.forall_aemeasurable, hW.aemeasurable, ?_⟩
  have heq :
      (⟨μ'.map Z, inferInstance⟩ : ProbabilityMeasure ℝ) = ⟨μ''.map W, inferInstance⟩ :=
    Subtype.ext (hZ.map_eq.trans hW.map_eq.symm)
  exact heq ▸ hX.tendsto

/-- **Asymptotic Normality of the 2×2 Log-Odds Ratio MLE** (Wasserman, Theorem 15.6):
For i.i.d. one-hot draws `Y₀, Y₁, … ~ Multinomial(1, p)` with strictly positive cell
probabilities `p_i > 0` (`i : Fin 4`), the empirical log-odds ratio
`γ̂_n = logOddsRatio (pHatTable Y n)` satisfies
`√n (γ̂_n - γ) →ᵈ N(0, 1/p₀₀ + 1/p₀₁ + 1/p₁₀ + 1/p₁₁)`. -/
theorem logOddsRatio_mle_asymptotically_normal {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {μ : Measure Ω} {μ' : Measure Ω'}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (p : StdSimplex NNReal (Fin 4)) (hp : ∀ i : Fin 4, 0 < (p.weights i : ℝ))
    {Y : ℕ → Ω → EuclideanSpace ℝ (Fin 4)} {W : Ω' → ℝ}
    (hindep : iIndepFun Y μ)
    (hY : ∀ i, HasLaw (Y i)
      ((TauCeti.Probability.multinomialMeasure 1 p).map
        TauCeti.Probability.multinomialToEuclidean) μ)
    (hW : HasLaw W (gaussianReal 0
      ⟨∑ i : Fin 4, (p.weights i : ℝ)⁻¹,
        Finset.sum_nonneg fun i _ ↦ inv_nonneg.mpr (p.weights i).coe_nonneg⟩) μ') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦
        √(n : ℝ) * (logOddsRatio (pHatTable Y n ω) - logOddsRatio (simplexToTable p)))
      atTop W (fun _ ↦ μ) μ' := by
  let pVec : EuclideanSpace ℝ (Fin 4) :=
    (EuclideanSpace.equiv (Fin 4) ℝ).symm (fun i ↦ (p.weights i : ℝ))
  let covMat : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.diagonal (fun i ↦ (p.weights i : ℝ)) -
      Matrix.vecMulVec (fun i ↦ (p.weights i : ℝ)) fun i ↦ (p.weights i : ℝ)
  have hclt := Ch14.multinomial_mle_asymptotically_normal p hindep hY
    (Z := (id : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)))
    (μ' := multivariateGaussian 0 covMat) ⟨aemeasurable_id, Measure.map_id⟩
  let g : EuclideanSpace ℝ (Fin 4) → ℝ := fun x ↦ Real.log (x 0 * x 3 / (x 1 * x 2))
  let grad : Fin 4 → ℝ :=
    ![(p.weights 0 : ℝ)⁻¹, -(p.weights 1 : ℝ)⁻¹,
      -(p.weights 2 : ℝ)⁻¹, (p.weights 3 : ℝ)⁻¹]
  let L : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
    (grad 0 • EuclideanSpace.proj 0 + grad 3 • EuclideanSpace.proj 3) -
      ((-grad 1) • EuclideanSpace.proj 1 + (-grad 2) • EuclideanSpace.proj 2)
  have hg_fderiv : HasFDerivAt g L pVec := by
    let g_sum : EuclideanSpace ℝ (Fin 4) → ℝ :=
      fun x ↦ Real.log (x 0) + Real.log (x 3) - Real.log (x 1) - Real.log (x 2)
    have hU_open : IsOpen {x : EuclideanSpace ℝ (Fin 4) | ∀ i : Fin 4, 0 < x i} := by
      have hset : {x : EuclideanSpace ℝ (Fin 4) | ∀ i : Fin 4, 0 < x i} =
          ⋂ i : Fin 4, (fun x : EuclideanSpace ℝ (Fin 4) ↦ x i) ⁻¹' Set.Ioi 0 := by
        ext x
        simp
      rw [hset]
      exact isOpen_iInter_of_finite fun i ↦
        isOpen_Ioi.preimage (EuclideanSpace.proj i).continuous
    have hp_mem : pVec ∈ {x : EuclideanSpace ℝ (Fin 4) | ∀ i : Fin 4, 0 < x i} :=
      fun i ↦ by simpa [pVec] using hp i
    have hev : g =ᶠ[𝓝 pVec] g_sum := by
      filter_upwards [hU_open.mem_nhds hp_mem] with x hx
      simp only [g, g_sum]
      rw [Real.log_div (mul_pos (hx 0) (hx 3)).ne' (mul_pos (hx 1) (hx 2)).ne',
        Real.log_mul (hx 0).ne' (hx 3).ne', Real.log_mul (hx 1).ne' (hx 2).ne']
      ring
    have hlog (i : Fin 4) :
        HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 4) ↦ Real.log (x i))
          ((p.weights i : ℝ)⁻¹ •
            (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)) pVec := by
      have hp_ne : pVec i ≠ 0 := by
        change (p.weights i : ℝ) ≠ 0
        exact (hp i).ne'
      exact (Real.hasDerivAt_log hp_ne).comp_hasFDerivAt pVec
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).hasFDerivAt
    have hderiv_sum : HasFDerivAt g_sum L pVec := by
      have h03 := (hlog 0).fun_add (hlog 3)
      have h12 := (hlog 1).fun_add (hlog 2)
      have hsub := h03.fun_sub h12
      have hL_eq :
          (((p.weights 0 : ℝ)⁻¹ •
              (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)) +
            ((p.weights 3 : ℝ)⁻¹ •
              (EuclideanSpace.proj 3 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ))) -
          (((p.weights 1 : ℝ)⁻¹ •
              (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)) +
            ((p.weights 2 : ℝ)⁻¹ •
              (EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ))) = L := by
        ext x
        simp [L, grad]
      rw [hL_eq] at hsub
      simpa only [g_sum, sub_sub] using hsub
    exact hderiv_sum.congr_of_eventuallyEq hev
  have ha : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hcoord_meas (i : Fin 4) : Measurable fun x : EuclideanSpace ℝ (Fin 4) ↦ x i :=
    (PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) i).measurable
  have hg_meas : Measurable g :=
    Real.measurable_log.comp
      (((hcoord_meas 0).mul (hcoord_meas 3)).div ((hcoord_meas 1).mul (hcoord_meas 2)))
  have hgT : ∀ n, AEMeasurable (fun ω ↦ g (pHatVec Y n ω)) μ := fun n ↦
    hg_meas.comp_aemeasurable (aemeasurable_pHatVec (fun i ↦ (hY i).aemeasurable) n)
  have hdelta := Ch05.delta_method ha hclt hg_fderiv hgT
  have hL_eq_sum : (fun z : EuclideanSpace ℝ (Fin 4) ↦ L z) =
      fun z ↦ ∑ i : Fin 4, grad i * z i := by
    ext z
    simp [L, grad, Fin.sum_univ_four]
    ring
  have hCov := posSemidef_multinomialCov p
  have hgrad_dot : ∑ i : Fin 4, grad i * (p.weights i : ℝ) = 0 := by
    rw [Fin.sum_univ_four]
    simp only [grad, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have h0 := (hp 0).ne'
    have h1 := (hp 1).ne'
    have h2 := (hp 2).ne'
    have h3 := (hp 3).ne'
    field_simp [h0, h1, h2, h3]
    ring
  have hvar_eq : grad ⬝ᵥ (covMat *ᵥ grad) = ∑ i : Fin 4, (p.weights i : ℝ)⁻¹ := by
    rw [grad_dot_multinomialCov_eq hgrad_dot, Fin.sum_univ_four, Fin.sum_univ_four]
    simp only [grad, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have h0 := (hp 0).ne'
    have h1 := (hp 1).ne'
    have h2 := (hp 2).ne'
    have h3 := (hp 3).ne'
    field_simp [h0, h1, h2, h3]
  have hL_law : HasLaw (fun z : EuclideanSpace ℝ (Fin 4) ↦ L z)
      (gaussianReal 0 ⟨∑ i : Fin 4, (p.weights i : ℝ)⁻¹,
        Finset.sum_nonneg fun i _ ↦ inv_nonneg.mpr (p.weights i).coe_nonneg⟩)
      (multivariateGaussian 0 covMat) := by
    have hl := hasLaw_sum_mul_multivariateGaussian (m := 0) hCov grad
    simp only [PiLp.zero_apply, mul_zero, Finset.sum_const_zero] at hl
    rw [← hL_eq_sum, hvar_eq] at hl
    have hnn : (∑ i : Fin 4, (p.weights i : ℝ)⁻¹).toNNReal =
        ⟨∑ i : Fin 4, (p.weights i : ℝ)⁻¹,
          Finset.sum_nonneg fun i _ ↦ inv_nonneg.mpr (p.weights i).coe_nonneg⟩ :=
      Subtype.ext (Real.coe_toNNReal _
        (Finset.sum_nonneg fun i _ ↦ inv_nonneg.mpr (p.weights i).coe_nonneg))
    rwa [hnn] at hl
  have hdelta_congr :
      TendstoInDistribution
        (fun (n : ℕ) ω ↦
          √(n : ℝ) * (logOddsRatio (pHatTable Y n ω) - logOddsRatio (simplexToTable p)))
        atTop (fun z ↦ L z) (fun _ ↦ μ) (multivariateGaussian 0 covMat) := by
    have hpVec_eq (i : Fin 4) : pVec i = (p.weights i : ℝ) := rfl
    have hg_p : g pVec = logOddsRatio (simplexToTable p) := by
      simp only [g, logOddsRatio, oddsRatio, simplexToTable, fin4ToTable_00, fin4ToTable_01,
        fin4ToTable_10, fin4ToTable_11, hpVec_eq]
    have hg_hat (n : ℕ) (ω : Ω) : g (pHatVec Y n ω) = logOddsRatio (pHatTable Y n ω) := rfl
    refine hdelta.congr (fun n ↦ .of_forall fun ω ↦ ?_) EventuallyEq.rfl
    change √(n : ℝ) * (g (pHatVec Y n ω) - g pVec) =
      √(n : ℝ) * (logOddsRatio (pHatTable Y n ω) - logOddsRatio (simplexToTable p))
    rw [hg_p, hg_hat]
  exact tendstoInDistribution_to_const_mean hdelta_congr hL_law hW

/-- **Asymptotic Normality of the 2×2 Odds Ratio MLE** (Wasserman, Theorem 15.6):
For i.i.d. one-hot draws `Y₀, Y₁, … ~ Multinomial(1, p)` with strictly positive cell
probabilities `p_i > 0` (`i : Fin 4`), the empirical odds ratio `ψ̂_n = oddsRatio (pHatTable Y n)`
satisfies `√n (ψ̂_n - ψ) →ᵈ N(0, ψ² (1/p₀₀ + 1/p₀₁ + 1/p₁₀ + 1/p₁₁))`. -/
theorem oddsRatio_mle_asymptotically_normal {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {μ : Measure Ω} {μ' : Measure Ω'}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (p : StdSimplex NNReal (Fin 4)) (hp : ∀ i : Fin 4, 0 < (p.weights i : ℝ))
    {Y : ℕ → Ω → EuclideanSpace ℝ (Fin 4)} {W : Ω' → ℝ}
    (hindep : iIndepFun Y μ)
    (hY : ∀ i, HasLaw (Y i)
      ((TauCeti.Probability.multinomialMeasure 1 p).map
        TauCeti.Probability.multinomialToEuclidean) μ)
    (hW : HasLaw W (gaussianReal 0
      (⟨(oddsRatio (simplexToTable p)) ^ 2, sq_nonneg _⟩ *
        ⟨∑ i : Fin 4, (p.weights i : ℝ)⁻¹,
          Finset.sum_nonneg fun i _ ↦ inv_nonneg.mpr (p.weights i).coe_nonneg⟩)) μ') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦
        √(n : ℝ) * (oddsRatio (pHatTable Y n ω) - oddsRatio (simplexToTable p)))
      atTop W (fun _ ↦ μ) μ' := by
  let v : ℝ≥0 := ⟨∑ i : Fin 4, (p.weights i : ℝ)⁻¹,
    Finset.sum_nonneg fun i _ ↦ inv_nonneg.mpr (p.weights i).coe_nonneg⟩
  let Z0 : ℝ → ℝ := id
  have hZ0 : HasLaw Z0 (gaussianReal 0 v) (gaussianReal 0 v) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hlog := logOddsRatio_mle_asymptotically_normal p hp hindep hY hZ0
  have hpTable : ∀ i j, 0 < simplexToTable p i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [simplexToTable, hp]
  have hor_pos : 0 < oddsRatio (simplexToTable p) := oddsRatio_pos hpTable
  have hexp_eq : Real.exp (logOddsRatio (simplexToTable p)) = oddsRatio (simplexToTable p) :=
    Real.exp_log hor_pos
  have hderiv : HasDerivAt Real.exp (oddsRatio (simplexToTable p))
      (logOddsRatio (simplexToTable p)) := by
    simpa [hexp_eq] using Real.hasDerivAt_exp (logOddsRatio (simplexToTable p))
  have hgT : ∀ n, AEMeasurable (fun ω ↦ Real.exp (logOddsRatio (pHatTable Y n ω))) μ := by
    intro n
    have hc (i : Fin 4) : Measurable fun x : EuclideanSpace ℝ (Fin 4) ↦ x i :=
      (PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) i).measurable
    have hm : Measurable fun x : EuclideanSpace ℝ (Fin 4) ↦
        Real.exp (Real.log (x 0 * x 3 / (x 1 * x 2))) :=
      Real.continuous_exp.measurable.comp
        (Real.measurable_log.comp (((hc 0).mul (hc 3)).div ((hc 1).mul (hc 2))))
    exact hm.comp_aemeasurable (aemeasurable_pHatVec (fun i ↦ (hY i).aemeasurable) n)
  have hdelta_exp := Ch05.delta_method_gaussianReal hZ0 hW hlog hderiv hgT
  have hdelta_congr :
      TendstoInDistribution
        (fun (n : ℕ) ω ↦
          √(n : ℝ) *
            (Real.exp (logOddsRatio (pHatTable Y n ω)) - oddsRatio (simplexToTable p)))
        atTop W (fun _ ↦ μ) μ' := by
    refine hdelta_exp.congr (fun n ↦ .of_forall fun ω ↦ ?_) EventuallyEq.rfl
    rw [hexp_eq]
  have hpHat_tends := tendstoInMeasure_pHatVec p hindep hY
  let pVec : EuclideanSpace ℝ (Fin 4) :=
    (EuclideanSpace.equiv (Fin 4) ℝ).symm (fun i ↦ (p.weights i : ℝ))
  let δ : ℝ := min (p.weights 0 : ℝ) (min (p.weights 1 : ℝ)
    (min (p.weights 2 : ℝ) (p.weights 3 : ℝ)))
  have hδ_pos : 0 < δ := lt_min (hp 0) (lt_min (hp 1) (lt_min (hp 2) (hp 3)))
  have hdiff_prob :
      TendstoInMeasure μ
        (fun (n : ℕ) ω ↦
          (√(n : ℝ) * (oddsRatio (pHatTable Y n ω) - oddsRatio (simplexToTable p))) -
            (√(n : ℝ) * (Real.exp (logOddsRatio (pHatTable Y n ω)) -
              oddsRatio (simplexToTable p))))
        atTop 0 := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    have hp_lim := tendstoInMeasure_iff_norm.mp hpHat_tends δ hδ_pos
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hp_lim
      (fun _ ↦ bot_le) fun n ↦ measure_mono fun ω hω ↦ ?_
    simp only [mem_ofPred_eq, Pi.zero_apply, sub_zero] at hω ⊢
    by_contra hlt
    push Not at hlt
    have hpVec_eq (i : Fin 4) : pVec i = (p.weights i : ℝ) := rfl
    have hcoord_pos : ∀ i : Fin 4, 0 < pHatVec Y n ω i := by
      intro i
      have hdist : |pHatVec Y n ω i - pVec i| ≤ ‖pHatVec Y n ω - pVec‖ := by
        simpa [PiLp.sub_apply] using PiLp.norm_apply_le (pHatVec Y n ω - pVec) i
      have hδi : δ ≤ pVec i := by
        rw [hpVec_eq]
        fin_cases i
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (min_le_left _ _)
        · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
        · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      have hlt' : |pHatVec Y n ω i - pVec i| < pVec i := (hdist.trans_lt hlt).trans_le hδi
      linarith [(abs_lt.mp hlt').1]
    have hor_n_pos : 0 < oddsRatio (pHatTable Y n ω) := by
      refine oddsRatio_pos fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> simp [pHatTable, hcoord_pos]
    have heq_n : Real.exp (logOddsRatio (pHatTable Y n ω)) = oddsRatio (pHatTable Y n ω) :=
      Real.exp_log hor_n_pos
    rw [heq_n, sub_self, norm_zero] at hω
    exact absurd hω hε.not_ge
  have hor_meas : ∀ (n : ℕ), AEMeasurable
      (fun ω ↦ √(n : ℝ) * (oddsRatio (pHatTable Y n ω) - oddsRatio (simplexToTable p)))
      μ := by
    intro n
    have hc (i : Fin 4) : Measurable fun x : EuclideanSpace ℝ (Fin 4) ↦ x i :=
      (PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) i).measurable
    have hm : Measurable fun x : EuclideanSpace ℝ (Fin 4) ↦
        √(n : ℝ) * (x 0 * x 3 / (x 1 * x 2) - oddsRatio (simplexToTable p)) :=
      measurable_const.mul
        ((((hc 0).mul (hc 3)).div ((hc 1).mul (hc 2))).sub measurable_const)
    exact hm.comp_aemeasurable (aemeasurable_pHatVec (fun i ↦ (hY i).aemeasurable) n)
  exact tendstoInDistribution_of_tendstoInMeasure_sub _ W hdelta_congr hdiff_prob hor_meas

/-- **Empirical Standard Error of the 2×2 Log-Odds Ratio** (Wasserman, Theorem 15.6 / Eq. (15.7)):
for a cell-count (or proportion) table `t`, `sê(γ̂) = √(t₀₀⁻¹ + t₀₁⁻¹ + t₁₀⁻¹ + t₁₁⁻¹)`. -/
noncomputable def logOddsRatioStdErrHat (t : Fin 2 → Fin 2 → ℝ) : ℝ :=
  √((t 0 0)⁻¹ + (t 0 1)⁻¹ + (t 1 0)⁻¹ + (t 1 1)⁻¹)

/-- **Empirical Delta-Method Standard Error of the 2×2 Odds Ratio** (Wasserman, Theorem 15.6):
`sê(ψ̂) = ψ̂ * √(t₀₀⁻¹ + t₀₁⁻¹ + t₁₀⁻¹ + t₁₁⁻¹)`. -/
noncomputable def oddsRatioStdErrHat (t : Fin 2 → Fin 2 → ℝ) : ℝ :=
  oddsRatio t * logOddsRatioStdErrHat t

/-- Scale invariance of the 2×2 odds ratio under nonzero positive scaling `c • t`. -/
theorem oddsRatio_const_mul {c : ℝ} (hc : c ≠ 0) (t : Fin 2 → Fin 2 → ℝ) :
    oddsRatio (fun i j ↦ c * t i j) = oddsRatio t := by
  simp only [oddsRatio]
  have hnum : c * t 0 0 * (c * t 1 1) = (t 0 0 * t 1 1) * (c * c) := by ring
  have hden : c * t 0 1 * (c * t 1 0) = (t 0 1 * t 1 0) * (c * c) := by ring
  rw [hnum, hden, mul_div_mul_right _ _ (mul_ne_zero hc hc)]

/-- Scale invariance of the 2×2 log-odds ratio under nonzero scaling `c • t`. -/
theorem logOddsRatio_const_mul {c : ℝ} (hc : c ≠ 0) (t : Fin 2 → Fin 2 → ℝ) :
    logOddsRatio (fun i j ↦ c * t i j) = logOddsRatio t := by
  rw [logOddsRatio, logOddsRatio, oddsRatio_const_mul hc]

/-- Scaling law `√c * logOddsRatioStdErrHat (c • t) = logOddsRatioStdErrHat t` for `0 < c`. -/
theorem sqrt_mul_logOddsRatioStdErrHat_const_mul {c : ℝ} (hc : 0 < c)
    (t : Fin 2 → Fin 2 → ℝ) :
    √c * logOddsRatioStdErrHat (fun i j ↦ c * t i j) = logOddsRatioStdErrHat t := by
  simp only [logOddsRatioStdErrHat]
  have hinv (x : ℝ) : (c * x)⁻¹ = c⁻¹ * x⁻¹ := by rw [_root_.mul_inv_rev, mul_comm]
  simp_rw [hinv, ← mul_add]
  rw [Real.sqrt_mul (inv_nonneg.mpr hc.le), ← mul_assoc, Real.sqrt_inv,
    mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr hc), one_mul]

/-- Scaling law `√c * oddsRatioStdErrHat (c • t) = oddsRatioStdErrHat t` for `0 < c`. -/
theorem sqrt_mul_oddsRatioStdErrHat_const_mul {c : ℝ} (hc : 0 < c)
    (t : Fin 2 → Fin 2 → ℝ) :
    √c * oddsRatioStdErrHat (fun i j ↦ c * t i j) = oddsRatioStdErrHat t := by
  simp only [oddsRatioStdErrHat, oddsRatio_const_mul hc.ne']
  rw [mul_left_comm, sqrt_mul_logOddsRatioStdErrHat_const_mul hc t]

theorem logOddsRatioStdErrHat_pos {t : Fin 2 → Fin 2 → ℝ} (ht : ∀ i j, 0 < t i j) :
    0 < logOddsRatioStdErrHat t := by
  rw [logOddsRatioStdErrHat, Real.sqrt_pos]
  exact add_pos (add_pos (add_pos (inv_pos.mpr (ht 0 0)) (inv_pos.mpr (ht 0 1)))
    (inv_pos.mpr (ht 1 0))) (inv_pos.mpr (ht 1 1))

theorem oddsRatioStdErrHat_pos {t : Fin 2 → Fin 2 → ℝ} (ht : ∀ i j, 0 < t i j) :
    0 < oddsRatioStdErrHat t :=
  mul_pos (oddsRatio_pos ht) (logOddsRatioStdErrHat_pos ht)

private lemma tendstoInMeasure_comp_continuousAt {Ω E F : Type*} [MeasurableSpace Ω]
    [MetricSpace E] [MetricSpace F] {μ : Measure Ω}
    {Y : ℕ → Ω → E} {y₀ : E} {g : E → F}
    (hY : TendstoInMeasure μ Y atTop (fun _ ↦ y₀)) (hg : ContinuousAt g y₀) :
    TendstoInMeasure μ (fun n ω ↦ g (Y n ω)) atTop (fun _ ↦ g y₀) := by
  rw [tendstoInMeasure_iff_dist] at hY ⊢
  intro ε hε
  obtain ⟨δ, hδ, hδ_cont⟩ := Metric.continuousAt_iff.mp hg ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hY δ hδ)
    (fun _ ↦ bot_le) fun n ↦ measure_mono fun ω hω ↦ ?_
  by_contra hlt
  exact (hδ_cont (not_le.mp hlt)).not_ge hω

private lemma measurable_fin4ToTable :
    Measurable (fin4ToTable : (Fin 4 → ℝ) → Fin 2 → Fin 2 → ℝ) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
    measurable_pi_apply (finProdFinEquiv (i, j))

private lemma measurable_fin4ToTable_euclidean :
    Measurable fun x : EuclideanSpace ℝ (Fin 4) ↦ fin4ToTable x :=
  measurable_fin4ToTable.comp (EuclideanSpace.equiv (Fin 4) ℝ).continuous.measurable

private lemma measurable_oddsRatio_fin4 :
    Measurable fun x : Fin 4 → ℝ ↦ oddsRatio (fin4ToTable x) := by
  have hc (k : Fin 4) : Measurable fun x : Fin 4 → ℝ ↦ x k := measurable_pi_apply k
  exact ((hc 0).mul (hc 3)).div ((hc 1).mul (hc 2))

private lemma measurable_logOddsRatio_fin4 :
    Measurable fun x : Fin 4 → ℝ ↦ logOddsRatio (fin4ToTable x) :=
  Real.measurable_log.comp measurable_oddsRatio_fin4

private lemma measurable_logOddsRatioStdErrHat_fin4 :
    Measurable fun x : Fin 4 → ℝ ↦ logOddsRatioStdErrHat (fin4ToTable x) := by
  have hc (k : Fin 4) : Measurable fun x : Fin 4 → ℝ ↦ (x k)⁻¹ :=
    (measurable_pi_apply k).inv
  exact Real.continuous_sqrt.measurable.comp
    ((((hc 0).add (hc 1)).add (hc 2)).add (hc 3))

private lemma measurable_oddsRatioStdErrHat_fin4 :
    Measurable fun x : Fin 4 → ℝ ↦ oddsRatioStdErrHat (fin4ToTable x) :=
  measurable_oddsRatio_fin4.mul measurable_logOddsRatioStdErrHat_fin4

private lemma isAsymptoticallyNormal_of_slutsky_scaled_se {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {μ' : Measure Ω'}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (p : StdSimplex NNReal (Fin 4))
    {Y : ℕ → Ω → EuclideanSpace ℝ (Fin 4)} {Z : Ω' → ℝ}
    (hindep : iIndepFun Y μ)
    (hY : ∀ i, HasLaw (Y i)
      ((TauCeti.Probability.multinomialMeasure 1 p).map
        TauCeti.Probability.multinomialToEuclidean) μ)
    {θ_fn se_fn : (Fin 2 → Fin 2 → ℝ) → ℝ}
    (v : ℝ≥0) (hv : (v : ℝ) = (se_fn (simplexToTable p)) ^ 2)
    (hθ_norm : TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) * (θ_fn (pHatTable Y n ω) - θ_fn (simplexToTable p)))
      atTop (id : ℝ → ℝ) (fun _ ↦ μ) (gaussianReal 0 v))
    (hθ_meas : Measurable fun x : Fin 4 → ℝ ↦ θ_fn (fin4ToTable x))
    (hse_meas : Measurable fun x : Fin 4 → ℝ ↦ se_fn (fin4ToTable x))
    (hse_cont : ContinuousAt
      (fun x : EuclideanSpace ℝ (Fin 4) ↦ se_fn (fin4ToTable x))
      ((EuclideanSpace.equiv (Fin 4) ℝ).symm (fun i ↦ (p.weights i : ℝ))))
    (hse_pos : 0 < se_fn (simplexToTable p))
    (hse_scale : ∀ c : ℝ, 0 < c → ∀ t : Fin 2 → Fin 2 → ℝ,
      √c * se_fn (fun i j ↦ c * t i j) = se_fn t)
    (hZ : HasLaw Z (gaussianReal 0 1) μ') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ (θ_fn (pHatTable Y n ω) - θ_fn (simplexToTable p)) /
        se_fn (fun i j ↦ (n : ℝ) * pHatTable Y n ω i j))
      atTop Z (fun _ ↦ μ) μ' := by
  let pVec : EuclideanSpace ℝ (Fin 4) :=
    (EuclideanSpace.equiv (Fin 4) ℝ).symm (fun i ↦ (p.weights i : ℝ))
  let σ : ℝ := se_fn (simplexToTable p)
  let se_true : ℕ → Ω → ℝ := fun n _ ↦ if n = 0 then 1 else σ / √(n : ℝ)
  have hse_true_pos : ∀ n ω, 0 < se_true n ω := fun n _ ↦ by
    dsimp only [se_true]
    split_ifs with hn
    · exact one_pos
    · exact div_pos hse_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)))
  have hθ_ae : ∀ n, AEMeasurable (fun ω ↦ θ_fn (pHatTable Y n ω)) μ := fun n ↦
    (hθ_meas.comp (EuclideanSpace.equiv (Fin 4) ℝ).continuous.measurable).comp_aemeasurable
      (aemeasurable_pHatVec (fun i ↦ (hY i).aemeasurable) n)
  have hse_hat_ae : ∀ (n : ℕ),
      AEMeasurable (fun ω ↦ se_fn (fun i j ↦ (n : ℝ) * pHatTable Y n ω i j)) μ := fun n ↦ by
    have hm : Measurable fun x : Fin 4 → ℝ ↦ se_fn (fin4ToTable fun k ↦ (n : ℝ) * x k) :=
      hse_meas.comp (measurable_pi_iff.mpr fun k ↦ measurable_const.mul (measurable_pi_apply k))
    exact (hm.comp (EuclideanSpace.equiv (Fin 4) ℝ).continuous.measurable).comp_aemeasurable
      (aemeasurable_pHatVec (fun i ↦ (hY i).aemeasurable) n)
  have hZ₀ : HasLaw (fun z : ℝ ↦ z / σ) (gaussianReal 0 1) (gaussianReal 0 v) := by
    refine ⟨(measurable_id.div_const σ).aemeasurable, ?_⟩
    have hfun : (fun z : ℝ ↦ z / σ) = fun z ↦ σ⁻¹ * z := by
      ext z; rw [div_eq_inv_mul]
    change Measure.map (fun z : ℝ ↦ z / σ) (gaussianReal 0 v) = gaussianReal 0 1
    rw [hfun, gaussianReal_map_const_mul, mul_zero]
    congr 1
    exact NNReal.eq (by
      simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_one, hv, inv_pow]
      exact inv_mul_cancel₀ (pow_ne_zero 2 hse_pos.ne'))
  have hdiv_dist := hθ_norm.continuous_comp (g := fun z : ℝ ↦ z / σ) (by fun_prop)
  have hdiv_id := tendstoInDistribution_to_const_mean hdiv_dist hZ₀
    (⟨aemeasurable_id, Measure.map_id⟩ : HasLaw id (gaussianReal 0 1) (gaussianReal 0 1))
  have hmap_eq : ∀ᶠ (n : ℕ) in atTop,
      μ.map (fun ω ↦ (√(n : ℝ) * (θ_fn (pHatTable Y n ω) - θ_fn (simplexToTable p))) / σ) =
        μ.map (fun ω ↦ (θ_fn (pHatTable Y n ω) - θ_fn (simplexToTable p)) / se_true n ω) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ne : n ≠ 0 := by omega
    have hsqrt_ne : √(n : ℝ) ≠ 0 :=
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn_ne))).ne'
    congr 1
    ext ω
    dsimp only [se_true]
    simp only [hn_ne, ↓reduceIte]
    field_simp [hse_pos.ne', hsqrt_ne]
  have htrue_norm :
      Ch06.IsAsymptoticallyNormal μ (fun n ω ↦ θ_fn (pHatTable Y n ω))
        se_true (θ_fn (simplexToTable p)) :=
    { forall_aemeasurable := fun n ↦
        ((hθ_ae n).sub_const _).div (aemeasurable_const)
      aemeasurable_limit := aemeasurable_id
      tendsto := hdiv_id.tendsto.congr' (hmap_eq.mono fun n hn ↦ Subtype.ext hn) }
  have hpHat_sub := tendstoInMeasure_pHatVec p hindep hY
  have hpHat : TendstoInMeasure μ (pHatVec Y) atTop (fun _ ↦ pVec) := by
    rw [tendstoInMeasure_iff_dist] at hpHat_sub ⊢
    intro ε hε
    refine (hpHat_sub ε hε).congr fun n ↦ ?_
    congr 1
    ext ω
    change (ε ≤ dist (pHatVec Y n ω - pVec) 0) ↔ (ε ≤ dist (pHatVec Y n ω) pVec)
    rw [dist_zero_right, dist_eq_norm]
  have hse_pHat : TendstoInMeasure μ (fun n ω ↦ se_fn (pHatTable Y n ω) / σ)
      atTop (fun _ ↦ (1 : ℝ)) := by
    have hcont : ContinuousAt
        (fun x : EuclideanSpace ℝ (Fin 4) ↦ se_fn (fin4ToTable x) / σ) pVec :=
      hse_cont.div_const σ
    have hlim := tendstoInMeasure_comp_continuousAt hpHat hcont
    have hσ1 : se_fn (fin4ToTable pVec) / σ = 1 :=
      div_self hse_pos.ne'
    simpa only [pHatTable, hσ1] using hlim
  have hratio : TendstoInMeasure μ
      (fun (n : ℕ) ω ↦ se_fn (fun i j ↦ (n : ℝ) * pHatTable Y n ω i j) / se_true n ω)
      atTop (fun _ ↦ (1 : ℝ)) := by
    rw [tendstoInMeasure_iff_dist] at hse_pHat ⊢
    intro ε hε
    refine (hse_pHat ε hε).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hn_ne : n ≠ 0 := by omega
    have hsq_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
    congr 1
    ext ω
    change (ε ≤ dist (se_fn (pHatTable Y n ω) / σ) 1) ↔
      (ε ≤ dist (se_fn (fun i j ↦ (n : ℝ) * pHatTable Y n ω i j) / se_true n ω) 1)
    dsimp only [se_true]
    simp only [hn_ne, ↓reduceIte]
    have hsc := hse_scale (n : ℝ) hn_pos (pHatTable Y n ω)
    have hdiv : se_fn (fun i j ↦ (n : ℝ) * pHatTable Y n ω i j) =
        se_fn (pHatTable Y n ω) / √(n : ℝ) := by
      rw [← hsc, mul_div_cancel_left₀ _ hsq_pos.ne']
    rw [hdiv, div_div_div_cancel_right₀ hsq_pos.ne']
  have hslut := Ch06.isAsymptoticallyNormal_of_slutsky htrue_norm hse_true_pos
    (fun _ ↦ aemeasurable_const) hse_hat_ae hratio
  exact tendstoInDistribution_to_const_mean hslut ⟨aemeasurable_id, Measure.map_id⟩ hZ

/-- **Studentized Asymptotic Normality of the 2×2 Log-Odds Ratio** (Wasserman, Theorem 15.6):
for i.i.d. one-hot `Yᵢ ~ Multinomial(1, p)` with `pᵢ > 0`, dividing `γ̂ₙ - γ` by the empirical
delta-method standard error `sê(γ̂ₙ) = √(N₀₀⁻¹ + N₀₁⁻¹ + N₁₀⁻¹ + N₁₁⁻¹)` converges in
distribution to `N(0, 1)`. -/
theorem logOddsRatio_mle_studentized {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {μ : Measure Ω} {μ' : Measure Ω'}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (p : StdSimplex NNReal (Fin 4)) (hp : ∀ i : Fin 4, 0 < (p.weights i : ℝ))
    {Y : ℕ → Ω → EuclideanSpace ℝ (Fin 4)} {Z : Ω' → ℝ}
    (hindep : iIndepFun Y μ)
    (hY : ∀ i, HasLaw (Y i)
      ((TauCeti.Probability.multinomialMeasure 1 p).map
        TauCeti.Probability.multinomialToEuclidean) μ)
    (hZ : HasLaw Z (gaussianReal 0 1) μ') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ (logOddsRatio (pHatTable Y n ω) - logOddsRatio (simplexToTable p)) /
        logOddsRatioStdErrHat (fun i j ↦ (n : ℝ) * pHatTable Y n ω i j))
      atTop Z (fun _ ↦ μ) μ' := by
  let pVec : EuclideanSpace ℝ (Fin 4) :=
    (EuclideanSpace.equiv (Fin 4) ℝ).symm (fun i ↦ (p.weights i : ℝ))
  let σ : ℝ := logOddsRatioStdErrHat (simplexToTable p)
  have hσ_pos : 0 < σ := logOddsRatioStdErrHat_pos fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [simplexToTable, hp]
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hvar_eq : v =
      (⟨∑ i : Fin 4, (p.weights i : ℝ)⁻¹,
        Finset.sum_nonneg fun i _ ↦ inv_nonneg.mpr (p.weights i).coe_nonneg⟩ : ℝ≥0) := by
    ext
    change (logOddsRatioStdErrHat (simplexToTable p)) ^ 2 = ∑ i : Fin 4, (p.weights i : ℝ)⁻¹
    rw [logOddsRatioStdErrHat, Real.sq_sqrt (by
      exact add_nonneg (add_nonneg (add_nonneg
        (inv_nonneg.mpr (hp 0).le) (inv_nonneg.mpr (hp 1).le))
        (inv_nonneg.mpr (hp 2).le)) (inv_nonneg.mpr (hp 3).le))]
    simp only [simplexToTable, fin4ToTable_00, fin4ToTable_01, fin4ToTable_10, fin4ToTable_11,
      Fin.sum_univ_four]
  have hW₀ : HasLaw (id : ℝ → ℝ) (gaussianReal 0 v) (gaussianReal 0 v) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hW₀' : HasLaw (id : ℝ → ℝ)
      (gaussianReal 0 ⟨∑ i : Fin 4, (p.weights i : ℝ)⁻¹,
        Finset.sum_nonneg fun i _ ↦ inv_nonneg.mpr (p.weights i).coe_nonneg⟩)
      (gaussianReal 0 v) := hvar_eq ▸ hW₀
  have hnorm := logOddsRatio_mle_asymptotically_normal p hp hindep hY hW₀'
  have hse_cont : ContinuousAt
      (fun x : EuclideanSpace ℝ (Fin 4) ↦ logOddsRatioStdErrHat (fin4ToTable x)) pVec := by
    have hc (k : Fin 4) : ContinuousAt
        (fun x : EuclideanSpace ℝ (Fin 4) ↦ (x k)⁻¹) pVec :=
      ((PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) k).continuousAt.inv₀
        (by simpa [pVec] using (hp k).ne'))
    exact (((hc 0).add (hc 1)).add (hc 2)).add (hc 3) |>.sqrt
  exact isAsymptoticallyNormal_of_slutsky_scaled_se p hindep hY v rfl hnorm
    measurable_logOddsRatio_fin4 measurable_logOddsRatioStdErrHat_fin4 hse_cont hσ_pos
    (fun _ hc ↦ sqrt_mul_logOddsRatioStdErrHat_const_mul hc) hZ

/-- **Studentized Asymptotic Normality of the 2×2 Odds Ratio** (Wasserman, Theorem 15.6):
for i.i.d. one-hot `Yᵢ ~ Multinomial(1, p)` with `pᵢ > 0`, dividing `ψ̂ₙ - ψ` by the empirical
delta-method standard error `sê(ψ̂ₙ) = ψ̂ₙ * √(N₀₀⁻¹ + N₀₁⁻¹ + N₁₀⁻¹ + N₁₁⁻¹)` converges in
distribution to `N(0, 1)`. -/
theorem oddsRatio_mle_studentized {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {μ : Measure Ω} {μ' : Measure Ω'}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (p : StdSimplex NNReal (Fin 4)) (hp : ∀ i : Fin 4, 0 < (p.weights i : ℝ))
    {Y : ℕ → Ω → EuclideanSpace ℝ (Fin 4)} {Z : Ω' → ℝ}
    (hindep : iIndepFun Y μ)
    (hY : ∀ i, HasLaw (Y i)
      ((TauCeti.Probability.multinomialMeasure 1 p).map
        TauCeti.Probability.multinomialToEuclidean) μ)
    (hZ : HasLaw Z (gaussianReal 0 1) μ') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ (oddsRatio (pHatTable Y n ω) - oddsRatio (simplexToTable p)) /
        oddsRatioStdErrHat (fun i j ↦ (n : ℝ) * pHatTable Y n ω i j))
      atTop Z (fun _ ↦ μ) μ' := by
  let pVec : EuclideanSpace ℝ (Fin 4) :=
    (EuclideanSpace.equiv (Fin 4) ℝ).symm (fun i ↦ (p.weights i : ℝ))
  let σ : ℝ := oddsRatioStdErrHat (simplexToTable p)
  have hσ_pos : 0 < σ := oddsRatioStdErrHat_pos fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [simplexToTable, hp]
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hvar_eq : v =
      (⟨(oddsRatio (simplexToTable p)) ^ 2, sq_nonneg _⟩ *
        ⟨∑ i : Fin 4, (p.weights i : ℝ)⁻¹,
          Finset.sum_nonneg fun i _ ↦ inv_nonneg.mpr (p.weights i).coe_nonneg⟩ : ℝ≥0) := by
    ext
    change (oddsRatioStdErrHat (simplexToTable p)) ^ 2 =
      (oddsRatio (simplexToTable p)) ^ 2 * ∑ i : Fin 4, (p.weights i : ℝ)⁻¹
    rw [oddsRatioStdErrHat, mul_pow, logOddsRatioStdErrHat, Real.sq_sqrt (by
      exact add_nonneg (add_nonneg (add_nonneg
        (inv_nonneg.mpr (hp 0).le) (inv_nonneg.mpr (hp 1).le))
        (inv_nonneg.mpr (hp 2).le)) (inv_nonneg.mpr (hp 3).le))]
    simp only [simplexToTable, fin4ToTable_00, fin4ToTable_01, fin4ToTable_10, fin4ToTable_11,
      Fin.sum_univ_four]
  have hW₀ : HasLaw (id : ℝ → ℝ) (gaussianReal 0 v) (gaussianReal 0 v) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hW₀' : HasLaw (id : ℝ → ℝ)
      (gaussianReal 0
        (⟨(oddsRatio (simplexToTable p)) ^ 2, sq_nonneg _⟩ *
          ⟨∑ i : Fin 4, (p.weights i : ℝ)⁻¹,
            Finset.sum_nonneg fun i _ ↦ inv_nonneg.mpr (p.weights i).coe_nonneg⟩))
      (gaussianReal 0 v) := hvar_eq ▸ hW₀
  have hnorm := oddsRatio_mle_asymptotically_normal p hp hindep hY hW₀'
  have hse_cont : ContinuousAt
      (fun x : EuclideanSpace ℝ (Fin 4) ↦ oddsRatioStdErrHat (fin4ToTable x)) pVec := by
    have hc (k : Fin 4) : ContinuousAt (fun x : EuclideanSpace ℝ (Fin 4) ↦ x k) pVec :=
      (PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) k).continuousAt
    have hor : ContinuousAt
        (fun x : EuclideanSpace ℝ (Fin 4) ↦ oddsRatio (fin4ToTable x)) pVec :=
      ((hc 0).mul (hc 3)).div ((hc 1).mul (hc 2))
        (mul_ne_zero (by simpa [pVec] using (hp 1).ne') (by simpa [pVec] using (hp 2).ne'))
    have hinv (k : Fin 4) : ContinuousAt
        (fun x : EuclideanSpace ℝ (Fin 4) ↦ (x k)⁻¹) pVec :=
      (hc k).inv₀ (by simpa [pVec] using (hp k).ne')
    have hse_log : ContinuousAt
        (fun x : EuclideanSpace ℝ (Fin 4) ↦ logOddsRatioStdErrHat (fin4ToTable x)) pVec :=
      (((hinv 0).add (hinv 1)).add (hinv 2)).add (hinv 3) |>.sqrt
    exact hor.mul hse_log
  exact isAsymptoticallyNormal_of_slutsky_scaled_se p hindep hY v rfl hnorm
    measurable_oddsRatio_fin4
    measurable_oddsRatioStdErrHat_fin4 hse_cont hσ_pos
    (fun _ hc ↦ sqrt_mul_oddsRatioStdErrHat_const_mul hc) hZ

private lemma pearsonChiSq_fin2_eq (q : Fin 2 → Fin 2 → ℝ) (htot : tableTotal q = 1)
    (_hE : ∀ i j, 0 < expectedCount q i j) :
    pearsonChiSq q = (q 0 0 * q 1 1 - q 0 1 * q 1 0) ^ 2 *
      ∑ i : Fin 2, ∑ j : Fin 2, (expectedCount q i j)⁻¹ := by
  let Δ := q 0 0 * q 1 1 - q 0 1 * q 1 0
  have htot' : q 0 0 + q 0 1 + (q 1 0 + q 1 1) = 1 := by
    simpa [tableTotal, Fin.sum_univ_two] using htot
  have h00 : q 0 0 - expectedCount q 0 0 = Δ := by
    simp only [expectedCount, rowSum, colSum, Fin.sum_univ_two, htot, div_one, Δ]
    linear_combination -q 0 0 * htot'
  have h01 : q 0 1 - expectedCount q 0 1 = -Δ := by
    simp only [expectedCount, rowSum, colSum, Fin.sum_univ_two, htot, div_one, Δ]
    linear_combination -q 0 1 * htot'
  have h10 : q 1 0 - expectedCount q 1 0 = -Δ := by
    simp only [expectedCount, rowSum, colSum, Fin.sum_univ_two, htot, div_one, Δ]
    linear_combination -q 1 0 * htot'
  have h11 : q 1 1 - expectedCount q 1 1 = Δ := by
    simp only [expectedCount, rowSum, colSum, Fin.sum_univ_two, htot, div_one, Δ]
    linear_combination -q 1 1 * htot'
  have hres : ∀ i j : Fin 2, (q i j - expectedCount q i j) ^ 2 = Δ ^ 2 := by
    intro i j
    fin_cases i <;> fin_cases j
    · change (q 0 0 - expectedCount q 0 0) ^ 2 = Δ ^ 2; rw [h00]
    · change (q 0 1 - expectedCount q 0 1) ^ 2 = Δ ^ 2; rw [h01, neg_sq]
    · change (q 1 0 - expectedCount q 1 0) ^ 2 = Δ ^ 2; rw [h10, neg_sq]
    · change (q 1 1 - expectedCount q 1 1) ^ 2 = Δ ^ 2; rw [h11]
  simp only [pearsonChiSq, div_eq_mul_inv]
  calc ∑ i : Fin 2, ∑ j : Fin 2, (q i j - expectedCount q i j) ^ 2 * (expectedCount q i j)⁻¹
      = ∑ i : Fin 2, ∑ j : Fin 2, Δ ^ 2 * (expectedCount q i j)⁻¹ := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hres i j]
    _ = Δ ^ 2 * ∑ i : Fin 2, ∑ j : Fin 2, (expectedCount q i j)⁻¹ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]

private lemma ae_sum_pHatVec_eq_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (p : StdSimplex NNReal (Fin 4))
    {Y : ℕ → Ω → EuclideanSpace ℝ (Fin 4)}
    (hY : ∀ i, HasLaw (Y i)
      ((TauCeti.Probability.multinomialMeasure 1 p).map
        TauCeti.Probability.multinomialToEuclidean) μ) :
    ∀ᵐ ω ∂μ, ∀ n : ℕ, 1 ≤ n → ∑ i : Fin 4, pHatVec Y n ω i = 1 := by
  have hY_sum (k : ℕ) : ∀ᵐ ω ∂μ, ∑ i : Fin 4, Y k ω i = 1 := by
    have hmult :
        ∀ᵐ x ∂TauCeti.Probability.multinomialMeasure 1 p, ∑ i : Fin 4, x i = 1 := by
      rw [ae_iff]
      have hcompl : {x : Fin 4 → ℕ | ¬ ∑ i : Fin 4, x i = 1} =
          {x : Fin 4 → ℕ | ∑ i : Fin 4, x i = 1}ᶜ := rfl
      have _ : IsProbabilityMeasure (TauCeti.Probability.multinomialMeasure 1 p) :=
        TauCeti.Probability.isProbabilityMeasure_multinomialMeasure 1 p
      rw [hcompl, measure_compl (MeasurableSet.of_discrete) (measure_ne_top _ _), measure_univ,
        TauCeti.Probability.multinomialMeasure_sum_eq 1 p, tsub_self]
    have hm_sum : MeasurableSet {z : EuclideanSpace ℝ (Fin 4) | ∑ i : Fin 4, z i = 1} :=
      (Finset.measurable_sum _ fun i _ ↦
        (PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) i).measurable) (measurableSet_singleton 1)
    have hmap : ∀ᵐ z ∂((TauCeti.Probability.multinomialMeasure 1 p).map
        TauCeti.Probability.multinomialToEuclidean), ∑ i : Fin 4, z i = 1 := by
      refine (ae_map_iff TauCeti.Probability.measurable_multinomialToEuclidean.aemeasurable
        hm_sum).mpr ?_
      filter_upwards [hmult] with x hx
      simp only [TauCeti.Probability.multinomialToEuclidean_apply]
      exact_mod_cast hx
    rw [← (hY k).map_eq] at hmap
    exact (ae_map_iff (hY k).aemeasurable hm_sum).mp hmap
  have h_sum_apply (s : Finset ℕ) (f : ℕ → EuclideanSpace ℝ (Fin 4)) (i : Fin 4) :
      (∑ k ∈ s, f k) i = ∑ k ∈ s, f k i := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  filter_upwards [ae_all_iff.mpr hY_sum] with ω hω n hn
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_ne_zero (by omega)).ne'
  simp only [pHatVec, PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  have hsum_k : ∑ i : Fin 4, (∑ k ∈ Finset.range n, Y k ω) i = (n : ℝ) := by
    simp_rw [h_sum_apply]
    rw [Finset.sum_comm]
    simp_rw [hω, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  rw [hsum_k, inv_mul_cancel₀ hn_ne]

private lemma det_pHatVec_asymptotically_normal {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (p : StdSimplex NNReal (Fin 4))
    (_hp : ∀ i : Fin 4, 0 < (p.weights i : ℝ))
    (hindep_tbl : ∀ i j : Fin 2,
      simplexToTable p i j = rowSum (simplexToTable p) i * colSum (simplexToTable p) j)
    {Y : ℕ → Ω → EuclideanSpace ℝ (Fin 4)}
    (hindep : iIndepFun Y μ)
    (hY : ∀ i, HasLaw (Y i)
      ((TauCeti.Probability.multinomialMeasure 1 p).map
        TauCeti.Probability.multinomialToEuclidean) μ)
    (v : ℝ≥0)
    (hv : (v : ℝ) = rowSum (simplexToTable p) 0 * rowSum (simplexToTable p) 1 *
      colSum (simplexToTable p) 0 * colSum (simplexToTable p) 1) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) * (pHatVec Y n ω 0 * pHatVec Y n ω 3 -
        pHatVec Y n ω 1 * pHatVec Y n ω 2))
      atTop (id : ℝ → ℝ) (fun _ ↦ μ) (gaussianReal 0 v) := by
  let r₀ := rowSum (simplexToTable p) 0
  let r₁ := rowSum (simplexToTable p) 1
  let c₀ := colSum (simplexToTable p) 0
  let c₁ := colSum (simplexToTable p) 1
  let pVec : EuclideanSpace ℝ (Fin 4) :=
    (EuclideanSpace.equiv (Fin 4) ℝ).symm (fun i ↦ (p.weights i : ℝ))
  have hpVec_eq (i : Fin 4) : pVec i = (p.weights i : ℝ) := rfl
  let covMat : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.diagonal (fun i ↦ (p.weights i : ℝ)) -
      Matrix.vecMulVec (fun i ↦ (p.weights i : ℝ)) fun i ↦ (p.weights i : ℝ)
  have hclt := Ch14.multinomial_mle_asymptotically_normal p hindep hY
    (Z := (id : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)))
    (μ' := multivariateGaussian 0 covMat) ⟨aemeasurable_id, Measure.map_id⟩
  let f : EuclideanSpace ℝ (Fin 4) → ℝ := fun x ↦ x 0 * x 3 - x 1 * x 2
  let grad : Fin 4 → ℝ := ![pVec 3, -pVec 2, -pVec 1, pVec 0]
  let L : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
    (pVec 3 • EuclideanSpace.proj 0 + pVec 0 • EuclideanSpace.proj 3) -
      (pVec 2 • EuclideanSpace.proj 1 + pVec 1 • EuclideanSpace.proj 2)
  have hf_fderiv : HasFDerivAt f L pVec := by
    have hcoord (i : Fin 4) :
        HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 4) ↦ x i)
          (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) pVec := by
      simpa [PiLp.proj_apply] using
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).hasFDerivAt
    have h03 := (hcoord 0).mul (hcoord 3)
    have h12 := (hcoord 1).mul (hcoord 2)
    have hsub := h03.fun_sub h12
    have hL_eq :
        ((pVec 0 • EuclideanSpace.proj 3 + pVec 3 • EuclideanSpace.proj 0) -
          (pVec 1 • EuclideanSpace.proj 2 + pVec 2 • EuclideanSpace.proj 1)) = L := by
      ext x
      simp [L, PiLp.proj_apply]
      ring
    rw [hL_eq] at hsub
    exact hsub
  have ha : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hcoord_meas (i : Fin 4) : Measurable fun x : EuclideanSpace ℝ (Fin 4) ↦ x i :=
    (PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) i).measurable
  have hf_meas : Measurable f :=
    ((hcoord_meas 0).mul (hcoord_meas 3)).sub ((hcoord_meas 1).mul (hcoord_meas 2))
  have hfT : ∀ n, AEMeasurable (fun ω ↦ f (pHatVec Y n ω)) μ := fun n ↦
    hf_meas.comp_aemeasurable (aemeasurable_pHatVec (fun i ↦ (hY i).aemeasurable) n)
  have hdelta := Ch05.delta_method ha hclt hf_fderiv hfT
  have hL_eq_sum : (fun z : EuclideanSpace ℝ (Fin 4) ↦ L z) =
      fun z ↦ ∑ i : Fin 4, grad i * z i := by
    ext z
    simp [L, grad, Fin.sum_univ_four]
    ring
  have hp_sum : (p.weights 0 : ℝ) + (p.weights 1 : ℝ) +
      (p.weights 2 : ℝ) + (p.weights 3 : ℝ) = 1 := by
    have hs := p.total_of_fintype
    rw [Fin.sum_univ_four] at hs
    exact_mod_cast hs
  have hp0 : (p.weights 0 : ℝ) = r₀ * c₀ := by
    simpa [r₀, c₀, simplexToTable] using hindep_tbl 0 0
  have hp1 : (p.weights 1 : ℝ) = r₀ * c₁ := by
    simpa [r₀, c₁, simplexToTable] using hindep_tbl 0 1
  have hp2 : (p.weights 2 : ℝ) = r₁ * c₀ := by
    simpa [r₁, c₀, simplexToTable] using hindep_tbl 1 0
  have hp3 : (p.weights 3 : ℝ) = r₁ * c₁ := by
    simpa [r₁, c₁, simplexToTable] using hindep_tbl 1 1
  have hfp_zero : f pVec = 0 := by
    simp only [f, hpVec_eq, hp0, hp1, hp2, hp3]
    ring
  have hrc : r₀ + r₁ = 1 := by
    simp only [r₀, r₁, rowSum, simplexToTable, Fin.sum_univ_two, fin4ToTable_00,
      fin4ToTable_01, fin4ToTable_10, fin4ToTable_11]
    linarith
  have hcc : c₀ + c₁ = 1 := by
    simp only [c₀, c₁, colSum, simplexToTable, Fin.sum_univ_two, fin4ToTable_00,
      fin4ToTable_01, fin4ToTable_10, fin4ToTable_11]
    linarith
  have hgrad_dot : ∑ i : Fin 4, grad i * (p.weights i : ℝ) = 0 := by
    rw [Fin.sum_univ_four]
    simp only [grad, hpVec_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hp0, hp1, hp2, hp3]
    ring
  have hvar_eq : grad ⬝ᵥ (covMat *ᵥ grad) = (v : ℝ) := by
    rw [grad_dot_multinomialCov_eq hgrad_dot, Fin.sum_univ_four]
    simp only [grad, hpVec_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hp0, hp1, hp2, hp3]
    calc r₀ * c₀ * (r₁ * c₁) ^ 2 + r₀ * c₁ * (-(r₁ * c₀)) ^ 2 +
          r₁ * c₀ * (-(r₀ * c₁)) ^ 2 + r₁ * c₁ * (r₀ * c₀) ^ 2
        = r₀ * r₁ * c₀ * c₁ * ((r₀ + r₁) * (c₀ + c₁)) := by ring
      _ = r₀ * r₁ * c₀ * c₁ := by rw [hrc, hcc, mul_one, mul_one]
      _ = (v : ℝ) := hv.symm
  have hL_law : HasLaw (fun z : EuclideanSpace ℝ (Fin 4) ↦ L z) (gaussianReal 0 v)
      (multivariateGaussian 0 covMat) := by
    have hl := hasLaw_sum_mul_multivariateGaussian (m := 0) (posSemidef_multinomialCov p) grad
    simp only [PiLp.zero_apply, mul_zero, Finset.sum_const_zero] at hl
    rw [← hL_eq_sum, hvar_eq] at hl
    have hnn : (v : ℝ).toNNReal = v := Real.toNNReal_coe
    rwa [hnn] at hl
  have hdelta_congr :
      TendstoInDistribution
        (fun (n : ℕ) ω ↦ √(n : ℝ) * (pHatVec Y n ω 0 * pHatVec Y n ω 3 -
          pHatVec Y n ω 1 * pHatVec Y n ω 2))
        atTop (fun z ↦ L z) (fun _ ↦ μ) (multivariateGaussian 0 covMat) := by
    refine hdelta.congr (fun n ↦ .of_forall fun ω ↦ ?_) EventuallyEq.rfl
    change √(n : ℝ) * (f (pHatVec Y n ω) - f pVec) =
      √(n : ℝ) * (pHatVec Y n ω 0 * pHatVec Y n ω 3 - pHatVec Y n ω 1 * pHatVec Y n ω 2)
    rw [hfp_zero, sub_zero]
  exact tendstoInDistribution_to_const_mean
    hdelta_congr hL_law ⟨aemeasurable_id, Measure.map_id⟩

/-- **Asymptotic `χ²(1)` Distribution of Pearson's `χ²` in a 2×2 Table**
(Wasserman, Theorems 15.4 & 15.9):
For i.i.d. one-hot multinomial draws `Y₀, Y₁, … ~ Multinomial(1, p)` from a strictly positive
2×2 distribution `p` satisfying row–column independence,
`n * pearsonChiSq (pHatTable Y n) →ᵈ chiSquaredMeasure 1`. -/
theorem pearsonChiSq_asymptotically_chiSq {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {μ : Measure Ω} {μ' : Measure Ω'}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (p : StdSimplex NNReal (Fin 4)) (hp : ∀ i : Fin 4, 0 < (p.weights i : ℝ))
    (hindep_tbl : ∀ i j : Fin 2,
      simplexToTable p i j = rowSum (simplexToTable p) i * colSum (simplexToTable p) j)
    {Y : ℕ → Ω → EuclideanSpace ℝ (Fin 4)} {W : Ω' → ℝ}
    (hindep : iIndepFun Y μ)
    (hY : ∀ i, HasLaw (Y i)
      ((TauCeti.Probability.multinomialMeasure 1 p).map
        TauCeti.Probability.multinomialToEuclidean) μ)
    (hW : HasLaw W (TauCeti.Probability.chiSquaredMeasure 1) μ') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ (n : ℝ) * pearsonChiSq (pHatTable Y n ω))
      atTop W (fun _ ↦ μ) μ' := by
  let r₀ := rowSum (simplexToTable p) 0
  let r₁ := rowSum (simplexToTable p) 1
  let c₀ := colSum (simplexToTable p) 0
  let c₁ := colSum (simplexToTable p) 1
  let v : ℝ≥0 := ⟨r₀ * r₁ * c₀ * c₁, by
    have hr0 : 0 ≤ r₀ := by
      simpa [r₀, rowSum, Fin.sum_univ_two, simplexToTable] using add_nonneg (hp 0).le (hp 1).le
    have hr1 : 0 ≤ r₁ := by
      simpa [r₁, rowSum, Fin.sum_univ_two, simplexToTable] using add_nonneg (hp 2).le (hp 3).le
    have hc0 : 0 ≤ c₀ := by
      simpa [c₀, colSum, Fin.sum_univ_two, simplexToTable] using add_nonneg (hp 0).le (hp 2).le
    have hc1 : 0 ≤ c₁ := by
      simpa [c₁, colSum, Fin.sum_univ_two, simplexToTable] using add_nonneg (hp 1).le (hp 3).le
    exact mul_nonneg (mul_nonneg (mul_nonneg hr0 hr1) hc0) hc1⟩
  have hv_pos : 0 < (v : ℝ) := by
    have hr0 : 0 < r₀ := by
      simpa [r₀, rowSum, Fin.sum_univ_two, simplexToTable] using add_pos (hp 0) (hp 1)
    have hr1 : 0 < r₁ := by
      simpa [r₁, rowSum, Fin.sum_univ_two, simplexToTable] using add_pos (hp 2) (hp 3)
    have hc0 : 0 < c₀ := by
      simpa [c₀, colSum, Fin.sum_univ_two, simplexToTable] using add_pos (hp 0) (hp 2)
    have hc1 : 0 < c₁ := by
      simpa [c₁, colSum, Fin.sum_univ_two, simplexToTable] using add_pos (hp 1) (hp 3)
    exact mul_pos (mul_pos (mul_pos hr0 hr1) hc0) hc1
  have hdet := det_pHatVec_asymptotically_normal p hp hindep_tbl hindep hY v rfl
  let Δ : ℕ → Ω → ℝ := fun n ω ↦
    pHatVec Y n ω 0 * pHatVec Y n ω 3 - pHatVec Y n ω 1 * pHatVec Y n ω 2
  have hsq_cont : Continuous fun t : ℝ ↦ t ^ 2 / (v : ℝ) := by fun_prop
  have hsq_dist := Ch05.continuous_mapping_dist hdet hsq_cont
  have hchi_law :
      (gaussianReal 0 v).map (fun t : ℝ ↦ t ^ 2 / (v : ℝ)) =
        TauCeti.Probability.chiSquaredMeasure 1 := by
    have hgv : gaussianReal 0 v = (gaussianReal (0 : ℝ) 1).map (√(v : ℝ) * ·) := by
      rw [gaussianReal_map_const_mul, mul_zero, mul_one]
      congr 1
      exact NNReal.coe_injective (Real.sq_sqrt v.coe_nonneg).symm
    rw [hgv, Measure.map_map (by fun_prop) (by fun_prop)]
    have hcomp :
        (fun t : ℝ ↦ t ^ 2 / (v : ℝ)) ∘ (√(v : ℝ) * ·) = fun t : ℝ ↦ t ^ 2 := by
      ext t
      simp only [Function.comp_apply]
      rw [mul_pow, Real.sq_sqrt v.coe_nonneg, mul_div_cancel_left₀ _ hv_pos.ne']
    rw [hcomp, TauCeti.Probability.gaussianReal_map_sq]
  have hsq_chi :
      TendstoInDistribution (fun (n : ℕ) ω ↦ (√(n : ℝ) * Δ n ω) ^ 2 / (v : ℝ))
        atTop W (fun _ ↦ μ) μ' := by
    refine ⟨hsq_dist.forall_aemeasurable, hW.aemeasurable, ?_⟩
    have heq : (⟨(gaussianReal 0 v).map (fun t : ℝ ↦ t ^ 2 / (v : ℝ)), inferInstance⟩ :
        ProbabilityMeasure ℝ) = ⟨μ'.map W, inferInstance⟩ :=
      Subtype.ext (hchi_law.trans hW.map_eq.symm)
    exact heq ▸ hsq_dist.tendsto
  let invSum : EuclideanSpace ℝ (Fin 4) → ℝ := fun x ↦
    (v : ℝ) * ∑ i : Fin 2, ∑ j : Fin 2, (expectedCount (fin4ToTable x) i j)⁻¹
  let pVec : EuclideanSpace ℝ (Fin 4) :=
    (EuclideanSpace.equiv (Fin 4) ℝ).symm (fun i ↦ (p.weights i : ℝ))
  have hpVec_eq (i : Fin 4) : pVec i = (p.weights i : ℝ) := rfl
  have hp_sum : (p.weights 0 : ℝ) + (p.weights 1 : ℝ) +
      (p.weights 2 : ℝ) + (p.weights 3 : ℝ) = 1 := by
    have hs := p.total_of_fintype
    rw [Fin.sum_univ_four] at hs
    exact_mod_cast hs
  have htot_pVec : tableTotal (fin4ToTable pVec) = 1 := by
    simp only [tableTotal, Fin.sum_univ_two, fin4ToTable_00, fin4ToTable_01,
      fin4ToTable_10, fin4ToTable_11, hpVec_eq]
    linarith
  have hinv_pVec : invSum pVec = 1 := by
    have h00 : expectedCount (fin4ToTable pVec) 0 0 = r₀ * c₀ := by
      simp [expectedCount, htot_pVec, r₀, c₀, rowSum, colSum, simplexToTable, hpVec_eq]
    have h01 : expectedCount (fin4ToTable pVec) 0 1 = r₀ * c₁ := by
      simp [expectedCount, htot_pVec, r₀, c₁, rowSum, colSum, simplexToTable, hpVec_eq]
    have h10 : expectedCount (fin4ToTable pVec) 1 0 = r₁ * c₀ := by
      simp [expectedCount, htot_pVec, r₁, c₀, rowSum, colSum, simplexToTable, hpVec_eq]
    have h11 : expectedCount (fin4ToTable pVec) 1 1 = r₁ * c₁ := by
      simp [expectedCount, htot_pVec, r₁, c₁, rowSum, colSum, simplexToTable, hpVec_eq]
    have hrc : r₀ + r₁ = 1 := by
      simp only [r₀, r₁, rowSum, simplexToTable, Fin.sum_univ_two, fin4ToTable_00,
        fin4ToTable_01, fin4ToTable_10, fin4ToTable_11]
      linarith
    have hcc : c₀ + c₁ = 1 := by
      simp only [c₀, c₁, colSum, simplexToTable, Fin.sum_univ_two, fin4ToTable_00,
        fin4ToTable_01, fin4ToTable_10, fin4ToTable_11]
      linarith
    have hr0 : r₀ ≠ 0 := by
      have := add_pos (hp 0) (hp 1)
      simpa [r₀, rowSum, simplexToTable, Fin.sum_univ_two] using this.ne'
    have hr1 : r₁ ≠ 0 := by
      have := add_pos (hp 2) (hp 3)
      simpa [r₁, rowSum, simplexToTable, Fin.sum_univ_two] using this.ne'
    have hc0 : c₀ ≠ 0 := by
      have := add_pos (hp 0) (hp 2)
      simpa [c₀, colSum, simplexToTable, Fin.sum_univ_two] using this.ne'
    have hc1 : c₁ ≠ 0 := by
      have := add_pos (hp 1) (hp 3)
      simpa [c₁, colSum, simplexToTable, Fin.sum_univ_two] using this.ne'
    simp only [invSum, Fin.sum_univ_two, h00, h01, h10, h11, v]
    calc r₀ * r₁ * c₀ * c₁ *
          ((r₀ * c₀)⁻¹ + (r₀ * c₁)⁻¹ + ((r₁ * c₀)⁻¹ + (r₁ * c₁)⁻¹))
        = (r₀ + r₁) * (c₀ + c₁) := by field_simp [hr0, hr1, hc0, hc1]; ring
      _ = 1 := by rw [hrc, hcc, mul_one]
  have hinv_cont : ContinuousAt invSum pVec := by
    have h_exp_ne : ∀ i j : Fin 2, expectedCount (fin4ToTable pVec) i j ≠ 0 := by
      intro i j
      have hpos := expectedCount_pos_of_pos (X := fin4ToTable pVec)
        (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp [hpVec_eq, hp]) i j
      exact hpos.ne'
    have hca (k : Fin 4) :
        ContinuousAt (fun x : EuclideanSpace ℝ (Fin 4) ↦ x k) pVec :=
      (PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) k).continuousAt
    have htot_ne :
        pVec (finProdFinEquiv ((0 : Fin 2), (0 : Fin 2))) +
            pVec (finProdFinEquiv ((0 : Fin 2), (1 : Fin 2))) +
          (pVec (finProdFinEquiv ((1 : Fin 2), (0 : Fin 2))) +
            pVec (finProdFinEquiv ((1 : Fin 2), (1 : Fin 2)))) ≠ 0 := by
      change pVec 0 + pVec 1 + (pVec 2 + pVec 3) ≠ 0
      simp only [hpVec_eq]
      linarith
    have htot_cont : ContinuousAt
        (fun x : EuclideanSpace ℝ (Fin 4) ↦
          x (finProdFinEquiv ((0 : Fin 2), (0 : Fin 2))) +
            x (finProdFinEquiv ((0 : Fin 2), (1 : Fin 2))) +
            (x (finProdFinEquiv ((1 : Fin 2), (0 : Fin 2))) +
              x (finProdFinEquiv ((1 : Fin 2), (1 : Fin 2))))) pVec :=
      ((hca (finProdFinEquiv ((0 : Fin 2), (0 : Fin 2)))).add
        (hca (finProdFinEquiv ((0 : Fin 2), (1 : Fin 2))))).add
        ((hca (finProdFinEquiv ((1 : Fin 2), (0 : Fin 2)))).add
          (hca (finProdFinEquiv ((1 : Fin 2), (1 : Fin 2)))))
    have h_exp_cont (i j : Fin 2) : ContinuousAt (fun x : EuclideanSpace ℝ (Fin 4) ↦
        (expectedCount (fin4ToTable x) i j)⁻¹) pVec := by
      refine ContinuousAt.inv₀ ?_ (h_exp_ne i j)
      dsimp only [expectedCount, rowSum, colSum, tableTotal, fin4ToTable]
      simp only [Fin.sum_univ_two]
      have hrow_cont : ContinuousAt
          (fun x : EuclideanSpace ℝ (Fin 4) ↦
            x (finProdFinEquiv (i, (0 : Fin 2))) +
              x (finProdFinEquiv (i, (1 : Fin 2)))) pVec :=
        (hca (finProdFinEquiv (i, (0 : Fin 2)))).add
          (hca (finProdFinEquiv (i, (1 : Fin 2))))
      have hcol_cont : ContinuousAt
          (fun x : EuclideanSpace ℝ (Fin 4) ↦
            x (finProdFinEquiv ((0 : Fin 2), j)) +
              x (finProdFinEquiv ((1 : Fin 2), j))) pVec :=
        (hca (finProdFinEquiv ((0 : Fin 2), j))).add
          (hca (finProdFinEquiv ((1 : Fin 2), j)))
      exact (hrow_cont.mul hcol_cont).div htot_cont htot_ne
    dsimp only [invSum]
    simp only [Fin.sum_univ_two]
    exact ContinuousAt.mul continuousAt_const
      (((h_exp_cont 0 0).add (h_exp_cont 0 1)).add ((h_exp_cont 1 0).add (h_exp_cont 1 1)))
  have hpHat_tends := tendstoInMeasure_pHatVec p hindep hY
  have hinv_prob :
      TendstoInMeasure μ (fun n ω ↦ invSum (pHatVec Y n ω)) atTop (fun _ ↦ 1) := by
    rw [← hinv_pVec, tendstoInMeasure_iff_dist]
    intro ε hε
    obtain ⟨η, hη, hη_cont⟩ := Metric.continuousAt_iff.mp hinv_cont ε hε
    have hp_lim := tendstoInMeasure_iff_norm.mp hpHat_tends η hη
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hp_lim
      (fun _ ↦ bot_le) fun n ↦ measure_mono fun ω hω ↦ ?_
    simp only [mem_ofPred_eq, Pi.zero_apply, sub_zero] at hω ⊢
    by_contra! hlt
    exact hω.not_gt (hη_cont hlt)
  have hc (k : Fin 4) : Measurable fun x : EuclideanSpace ℝ (Fin 4) ↦ x k :=
    (PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) k).measurable
  have htot_m : Measurable fun x : EuclideanSpace ℝ (Fin 4) ↦
      x (finProdFinEquiv ((0 : Fin 2), (0 : Fin 2))) +
        x (finProdFinEquiv ((0 : Fin 2), (1 : Fin 2))) +
        (x (finProdFinEquiv ((1 : Fin 2), (0 : Fin 2))) +
          x (finProdFinEquiv ((1 : Fin 2), (1 : Fin 2)))) :=
    ((hc (finProdFinEquiv ((0 : Fin 2), (0 : Fin 2)))).fun_add
      (hc (finProdFinEquiv ((0 : Fin 2), (1 : Fin 2))))).fun_add
      ((hc (finProdFinEquiv ((1 : Fin 2), (0 : Fin 2)))).fun_add
        (hc (finProdFinEquiv ((1 : Fin 2), (1 : Fin 2)))))
  have hinv_meas : ∀ (n : ℕ), AEMeasurable (fun ω ↦ invSum (pHatVec Y n ω)) μ := by
    intro n
    have hm : Measurable invSum := by
      dsimp only [invSum, expectedCount, rowSum, colSum, tableTotal, fin4ToTable]
      simp only [Fin.sum_univ_two]
      have h_inv (i j : Fin 2) : Measurable fun x : EuclideanSpace ℝ (Fin 4) ↦
          ((x (finProdFinEquiv (i, (0 : Fin 2))) + x (finProdFinEquiv (i, (1 : Fin 2)))) *
            (x (finProdFinEquiv ((0 : Fin 2), j)) + x (finProdFinEquiv ((1 : Fin 2), j))) /
            (x (finProdFinEquiv ((0 : Fin 2), (0 : Fin 2))) +
              x (finProdFinEquiv ((0 : Fin 2), (1 : Fin 2))) +
              (x (finProdFinEquiv ((1 : Fin 2), (0 : Fin 2))) +
                x (finProdFinEquiv ((1 : Fin 2), (1 : Fin 2))))))⁻¹ :=
        ((((hc (finProdFinEquiv (i, (0 : Fin 2)))).fun_add
          (hc (finProdFinEquiv (i, (1 : Fin 2))))).fun_mul
          ((hc (finProdFinEquiv ((0 : Fin 2), j))).fun_add
            (hc (finProdFinEquiv ((1 : Fin 2), j))))).fun_div
          htot_m).fun_inv
      exact (((h_inv 0 0).fun_add (h_inv 0 1)).fun_add
        ((h_inv 1 0).fun_add (h_inv 1 1))).const_mul (v : ℝ)
    exact hm.comp_aemeasurable (aemeasurable_pHatVec (fun i ↦ (hY i).aemeasurable) n)
  have hprod_dist := Ch05.slutsky_mul hsq_chi hinv_prob hinv_meas
  have hprod_congr :
      TendstoInDistribution
        (fun (n : ℕ) ω ↦ ((√(n : ℝ) * Δ n ω) ^ 2 / (v : ℝ)) * invSum (pHatVec Y n ω))
        atTop W (fun _ ↦ μ) μ' := by
    refine hprod_dist.congr (fun _ ↦ EventuallyEq.rfl) (.of_forall fun x ↦ ?_)
    simp
  have hae_sum := ae_sum_pHatVec_eq_one p hY
  let δ : ℝ := min (p.weights 0 : ℝ) (min (p.weights 1 : ℝ)
    (min (p.weights 2 : ℝ) (p.weights 3 : ℝ)))
  have hδ_pos : 0 < δ := lt_min (hp 0) (lt_min (hp 1) (lt_min (hp 2) (hp 3)))
  have hdiff_prob :
      TendstoInMeasure μ
        (fun (n : ℕ) ω ↦ (n : ℝ) * pearsonChiSq (pHatTable Y n ω) -
          ((√(n : ℝ) * Δ n ω) ^ 2 / (v : ℝ)) * invSum (pHatVec Y n ω))
        atTop 0 := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    simp only [Pi.zero_apply, sub_zero]
    have hp_lim :
        Tendsto (fun n ↦ μ {ω | δ ≤ ‖pHatVec Y n ω - pVec‖}) atTop (𝓝 0) := by
      simpa only [Pi.zero_apply, sub_zero] using
        tendstoInMeasure_iff_norm.mp hpHat_tends δ hδ_pos
    have h_ev : ∀ᶠ n in atTop, 1 ≤ n := Filter.eventually_ge_atTop 1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hp_lim
      (Eventually.of_forall fun _ ↦ bot_le) ?_
    filter_upwards [h_ev] with n hn
    have hsub : μ {ω | ε ≤ ‖(n : ℝ) * pearsonChiSq (pHatTable Y n ω) -
        ((√(n : ℝ) * Δ n ω) ^ 2 / (v : ℝ)) * invSum (pHatVec Y n ω)‖} ≤
        μ ({ω | δ ≤ ‖pHatVec Y n ω - pVec‖} ∪
          {ω | ¬ ∀ m : ℕ, 1 ≤ m → ∑ i : Fin 4, pHatVec Y m ω i = 1}) := by
      refine measure_mono fun ω hω ↦ ?_
      simp only [mem_union, mem_ofPred_eq] at hω ⊢
      by_contra hnot
      push Not at hnot
      have hsum1 : tableTotal (pHatTable Y n ω) = 1 := by
        have hs := hnot.2 n hn
        rw [Fin.sum_univ_four] at hs
        simp only [tableTotal, pHatTable, Fin.sum_univ_two,
          fin4ToTable_00, fin4ToTable_01, fin4ToTable_10, fin4ToTable_11]
        linarith
      have hcoord_pos : ∀ i : Fin 4, 0 < pHatVec Y n ω i := by
        intro i
        have hdist : |pHatVec Y n ω i - pVec i| ≤ ‖pHatVec Y n ω - pVec‖ := by
          simpa [PiLp.sub_apply] using PiLp.norm_apply_le (pHatVec Y n ω - pVec) i
        have hδi : δ ≤ pVec i := by
          rw [hpVec_eq]
          fin_cases i
          · exact min_le_left _ _
          · exact (min_le_right _ _).trans (min_le_left _ _)
          · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
          · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
        have hlt' : |pHatVec Y n ω i - pVec i| < pVec i := (hdist.trans_lt hnot.1).trans_le hδi
        linarith [(abs_lt.mp hlt').1]
      have hE_pos : ∀ i j : Fin 2, 0 < expectedCount (pHatTable Y n ω) i j :=
        expectedCount_pos_of_pos fun i j ↦ by
          fin_cases i <;> fin_cases j <;> simp [pHatTable, hcoord_pos]
      have hchi := pearsonChiSq_fin2_eq (pHatTable Y n ω) hsum1 hE_pos
      have hsqn : (√(n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
      have heq_main : (n : ℝ) * pearsonChiSq (pHatTable Y n ω) =
          ((√(n : ℝ) * Δ n ω) ^ 2 / (v : ℝ)) * invSum (pHatVec Y n ω) := by
        rw [hchi, mul_pow, hsqn]
        simp only [invSum, Δ, pHatTable,
          fin4ToTable_00, fin4ToTable_01, fin4ToTable_10, fin4ToTable_11]
        have hv_ne : (v : ℝ) ≠ 0 := hv_pos.ne'
        field_simp [hv_ne]
      rw [heq_main, sub_self, norm_zero] at hω
      exact absurd hω hε.not_ge
    refine hsub.trans ?_
    have hnull : μ {ω | ¬ ∀ m : ℕ, 1 ≤ m → ∑ i : Fin 4, pHatVec Y m ω i = 1} = 0 :=
      ae_iff.mp hae_sum
    exact (measure_union_le _ _).trans (by rw [hnull, add_zero])
  have hchi_meas :
      ∀ (n : ℕ), AEMeasurable (fun ω ↦ (n : ℝ) * pearsonChiSq (pHatTable Y n ω)) μ := by
    intro n
    have hm : Measurable fun x : EuclideanSpace ℝ (Fin 4) ↦
        (n : ℝ) * pearsonChiSq (fin4ToTable x) := by
      dsimp only [pearsonChiSq, expectedCount, rowSum, colSum, tableTotal, fin4ToTable]
      simp only [Fin.sum_univ_two]
      have hE_m (i j : Fin 2) : Measurable fun x : EuclideanSpace ℝ (Fin 4) ↦
          (x (finProdFinEquiv (i, (0 : Fin 2))) + x (finProdFinEquiv (i, (1 : Fin 2)))) *
            (x (finProdFinEquiv ((0 : Fin 2), j)) + x (finProdFinEquiv ((1 : Fin 2), j))) /
            (x (finProdFinEquiv ((0 : Fin 2), (0 : Fin 2))) +
              x (finProdFinEquiv ((0 : Fin 2), (1 : Fin 2))) +
              (x (finProdFinEquiv ((1 : Fin 2), (0 : Fin 2))) +
                x (finProdFinEquiv ((1 : Fin 2), (1 : Fin 2))))) :=
        (((hc (finProdFinEquiv (i, (0 : Fin 2)))).fun_add
          (hc (finProdFinEquiv (i, (1 : Fin 2))))).fun_mul
          ((hc (finProdFinEquiv ((0 : Fin 2), j))).fun_add
            (hc (finProdFinEquiv ((1 : Fin 2), j))))).fun_div htot_m
      have hterm (i j : Fin 2) : Measurable fun x : EuclideanSpace ℝ (Fin 4) ↦
          (x (finProdFinEquiv (i, j)) -
            (x (finProdFinEquiv (i, (0 : Fin 2))) + x (finProdFinEquiv (i, (1 : Fin 2)))) *
              (x (finProdFinEquiv ((0 : Fin 2), j)) + x (finProdFinEquiv ((1 : Fin 2), j))) /
              (x (finProdFinEquiv ((0 : Fin 2), (0 : Fin 2))) +
                x (finProdFinEquiv ((0 : Fin 2), (1 : Fin 2))) +
                (x (finProdFinEquiv ((1 : Fin 2), (0 : Fin 2))) +
                  x (finProdFinEquiv ((1 : Fin 2), (1 : Fin 2)))))) ^ 2 /
            ((x (finProdFinEquiv (i, (0 : Fin 2))) + x (finProdFinEquiv (i, (1 : Fin 2)))) *
              (x (finProdFinEquiv ((0 : Fin 2), j)) + x (finProdFinEquiv ((1 : Fin 2), j))) /
              (x (finProdFinEquiv ((0 : Fin 2), (0 : Fin 2))) +
                x (finProdFinEquiv ((0 : Fin 2), (1 : Fin 2))) +
                (x (finProdFinEquiv ((1 : Fin 2), (0 : Fin 2))) +
                  x (finProdFinEquiv ((1 : Fin 2), (1 : Fin 2)))))) :=
        (((hc (finProdFinEquiv (i, j))).fun_sub (hE_m i j)).pow_const 2).fun_div (hE_m i j)
      exact (((hterm 0 0).fun_add (hterm 0 1)).fun_add
        ((hterm 1 0).fun_add (hterm 1 1))).const_mul (n : ℝ)
    exact hm.comp_aemeasurable (aemeasurable_pHatVec (fun i ↦ (hY i).aemeasurable) n)
  exact tendstoInDistribution_of_tendstoInMeasure_sub _ W hprod_congr hdiff_prob
    hchi_meas

/-- **Asymptotic `χ²(1)` Distribution of Likelihood Ratio `G²` in a 2×2 Table**
(Wasserman, Theorems 15.3 & 15.9):
For i.i.d. one-hot multinomial draws `Y₀, Y₁, … ~ Multinomial(1, p)` from a strictly positive
2×2 distribution `p` satisfying row–column independence,
`n * lrtStatistic (pHatTable Y n) →ᵈ chiSquaredMeasure 1`. -/
theorem lrtStatistic_asymptotically_chiSq {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {μ : Measure Ω} {μ' : Measure Ω'}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (p : StdSimplex NNReal (Fin 4)) (hp : ∀ i : Fin 4, 0 < (p.weights i : ℝ))
    (hindep_tbl : ∀ i j : Fin 2,
      simplexToTable p i j = rowSum (simplexToTable p) i * colSum (simplexToTable p) j)
    {Y : ℕ → Ω → EuclideanSpace ℝ (Fin 4)} {W : Ω' → ℝ}
    (hindep : iIndepFun Y μ)
    (hY : ∀ i, HasLaw (Y i)
      ((TauCeti.Probability.multinomialMeasure 1 p).map
        TauCeti.Probability.multinomialToEuclidean) μ)
    (hW : HasLaw W (TauCeti.Probability.chiSquaredMeasure 1) μ') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ (n : ℝ) * lrtStatistic (pHatTable Y n ω))
      atTop W (fun _ ↦ μ) μ' := by
  have hchi_dist := pearsonChiSq_asymptotically_chiSq p hp hindep_tbl hindep hY hW
  have hchi_BigO : IsBigOP μ (fun (n : ℕ) ω ↦ (n : ℝ) * pearsonChiSq (pHatTable Y n ω))
      atTop (fun _ ↦ 1) :=
    IsBigOP.of_tendstoInDistribution hchi_dist
  let pVec : EuclideanSpace ℝ (Fin 4) :=
    (EuclideanSpace.equiv (Fin 4) ℝ).symm (fun i ↦ (p.weights i : ℝ))
  have hpHat_tends := tendstoInMeasure_pHatVec p hindep hY
  let maxRel : EuclideanSpace ℝ (Fin 4) → ℝ := fun x ↦
    max |fin4ToTable x 0 0 / expectedCount (fin4ToTable x) 0 0 - 1|
      (max |fin4ToTable x 0 1 / expectedCount (fin4ToTable x) 0 1 - 1|
        (max |fin4ToTable x 1 0 / expectedCount (fin4ToTable x) 1 0 - 1|
          |fin4ToTable x 1 1 / expectedCount (fin4ToTable x) 1 1 - 1|))
  have hpVec_eq (i : Fin 4) : pVec i = (p.weights i : ℝ) := rfl
  have hp_sum : (p.weights 0 : ℝ) + (p.weights 1 : ℝ) +
      (p.weights 2 : ℝ) + (p.weights 3 : ℝ) = 1 := by
    have hs := p.total_of_fintype
    rw [Fin.sum_univ_four] at hs
    exact_mod_cast hs
  have htot_pVec : tableTotal (fin4ToTable pVec) = 1 := by
    simp only [tableTotal, Fin.sum_univ_two, fin4ToTable_00, fin4ToTable_01,
      fin4ToTable_10, fin4ToTable_11, hpVec_eq]
    linarith
  have hpVec_table_eq : ∀ i j : Fin 2,
      fin4ToTable pVec i j = expectedCount (fin4ToTable pVec) i j := by
    intro i j
    have h_eq : fin4ToTable pVec i j = simplexToTable p i j := rfl
    have hE_eq : expectedCount (fin4ToTable pVec) i j =
        rowSum (simplexToTable p) i * colSum (simplexToTable p) j := by
      simp [expectedCount, htot_pVec, simplexToTable, hpVec_eq, rowSum, colSum, fin4ToTable]
    rw [h_eq, hE_eq]
    exact hindep_tbl i j
  have hE_pVec_pos : ∀ i j : Fin 2, 0 < expectedCount (fin4ToTable pVec) i j :=
    expectedCount_pos_of_pos (X := fin4ToTable pVec)
      fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [hpVec_eq, hp]
  have hmax_pVec : maxRel pVec = 0 := by
    have h0 (i j : Fin 2) :
        |fin4ToTable pVec i j / expectedCount (fin4ToTable pVec) i j - 1| = 0 := by
      rw [hpVec_table_eq i j, div_self (hE_pVec_pos i j).ne', sub_self, abs_zero]
    dsimp only [maxRel]
    rw [h0 0 0, h0 0 1, h0 1 0, h0 1 1]
    norm_num
  have hmax_cont : ContinuousAt maxRel pVec := by
    have hca (k : Fin 4) :
        ContinuousAt (fun x : EuclideanSpace ℝ (Fin 4) ↦ x k) pVec :=
      (PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) k).continuousAt
    have htot_ne :
        pVec (finProdFinEquiv ((0 : Fin 2), (0 : Fin 2))) +
            pVec (finProdFinEquiv ((0 : Fin 2), (1 : Fin 2))) +
          (pVec (finProdFinEquiv ((1 : Fin 2), (0 : Fin 2))) +
            pVec (finProdFinEquiv ((1 : Fin 2), (1 : Fin 2)))) ≠ 0 := by
      change pVec 0 + pVec 1 + (pVec 2 + pVec 3) ≠ 0
      simp only [hpVec_eq]
      linarith
    have htot_cont : ContinuousAt
        (fun x : EuclideanSpace ℝ (Fin 4) ↦
          x (finProdFinEquiv ((0 : Fin 2), (0 : Fin 2))) +
            x (finProdFinEquiv ((0 : Fin 2), (1 : Fin 2))) +
            (x (finProdFinEquiv ((1 : Fin 2), (0 : Fin 2))) +
              x (finProdFinEquiv ((1 : Fin 2), (1 : Fin 2))))) pVec :=
      ((hca (finProdFinEquiv ((0 : Fin 2), (0 : Fin 2)))).add
        (hca (finProdFinEquiv ((0 : Fin 2), (1 : Fin 2))))).add
        ((hca (finProdFinEquiv ((1 : Fin 2), (0 : Fin 2)))).add
          (hca (finProdFinEquiv ((1 : Fin 2), (1 : Fin 2)))))
    have hcell (i j : Fin 2) : ContinuousAt (fun x : EuclideanSpace ℝ (Fin 4) ↦
        |fin4ToTable x i j / expectedCount (fin4ToTable x) i j - 1|) pVec := by
      refine ContinuousAt.abs (ContinuousAt.sub ?_ continuousAt_const)
      dsimp only [expectedCount, rowSum, colSum, tableTotal, fin4ToTable]
      simp only [Fin.sum_univ_two]
      have hrow_cont : ContinuousAt
          (fun x : EuclideanSpace ℝ (Fin 4) ↦
            x (finProdFinEquiv (i, (0 : Fin 2))) +
              x (finProdFinEquiv (i, (1 : Fin 2)))) pVec :=
        (hca (finProdFinEquiv (i, (0 : Fin 2)))).add
          (hca (finProdFinEquiv (i, (1 : Fin 2))))
      have hcol_cont : ContinuousAt
          (fun x : EuclideanSpace ℝ (Fin 4) ↦
            x (finProdFinEquiv ((0 : Fin 2), j)) +
              x (finProdFinEquiv ((1 : Fin 2), j))) pVec :=
        (hca (finProdFinEquiv ((0 : Fin 2), j))).add
          (hca (finProdFinEquiv ((1 : Fin 2), j)))
      refine (hca (finProdFinEquiv (i, j))).div
        ((hrow_cont.mul hcol_cont).div htot_cont htot_ne) ?_
      simpa only [expectedCount, rowSum, colSum, tableTotal, fin4ToTable,
        Fin.sum_univ_two] using (hE_pVec_pos i j).ne'
    exact Filter.Tendsto.max (hcell 0 0) (Filter.Tendsto.max (hcell 0 1)
      (Filter.Tendsto.max (hcell 1 0) (hcell 1 1)))
  have hmax_prob : TendstoInMeasure μ (fun n ω ↦ maxRel (pHatVec Y n ω)) atTop 0 := by
    rw [tendstoInMeasure_iff_dist]
    intro ε hε
    obtain ⟨η, hη, hη_cont⟩ := Metric.continuousAt_iff.mp hmax_cont ε hε
    rw [hmax_pVec] at hη_cont
    have hp_lim := tendstoInMeasure_iff_norm.mp hpHat_tends η hη
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hp_lim
      (fun _ ↦ bot_le) fun n ↦ measure_mono fun ω hω ↦ ?_
    simp only [mem_ofPred_eq, Pi.zero_apply, sub_zero] at hω ⊢
    by_contra! hlt
    exact hω.not_gt (hη_cont hlt)
  have hmax_o1 : IsLittleOP μ (fun n ω ↦ maxRel (pHatVec Y n ω)) atTop (fun _ ↦ 1) :=
    isLittleOP_one_iff_tendstoInMeasure.mpr hmax_prob
  have hprod_o1 :
      IsLittleOP μ
        (fun (n : ℕ) ω ↦
          ((n : ℝ) * pearsonChiSq (pHatTable Y n ω)) * maxRel (pHatVec Y n ω))
        atTop (fun _ ↦ 1) := by
    simpa using hchi_BigO.mul_isLittleOP hmax_o1
  have hprod_prob :
      TendstoInMeasure μ
        (fun (n : ℕ) ω ↦
          ((n : ℝ) * pearsonChiSq (pHatTable Y n ω)) * maxRel (pHatVec Y n ω))
        atTop 0 :=
    isLittleOP_one_iff_tendstoInMeasure.mp hprod_o1
  let δ : ℝ := min (p.weights 0 : ℝ) (min (p.weights 1 : ℝ)
    (min (p.weights 2 : ℝ) (p.weights 3 : ℝ)))
  have hδ_pos : 0 < δ := lt_min (hp 0) (lt_min (hp 1) (lt_min (hp 2) (hp 3)))
  have hdiff_prob :
      TendstoInMeasure μ
        (fun (n : ℕ) ω ↦ (n : ℝ) * lrtStatistic (pHatTable Y n ω) -
          (n : ℝ) * pearsonChiSq (pHatTable Y n ω))
        atTop 0 := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    simp only [Pi.zero_apply, sub_zero]
    have hp_lim :
        Tendsto (fun n ↦ μ {ω | δ ≤ ‖pHatVec Y n ω - pVec‖}) atTop (𝓝 0) := by
      simpa only [Pi.zero_apply, sub_zero] using
        tendstoInMeasure_iff_norm.mp hpHat_tends δ hδ_pos
    have hmax_half : Tendsto (fun n ↦ μ {ω | (1 / 2 : ℝ) ≤ ‖maxRel (pHatVec Y n ω)‖})
        atTop (𝓝 0) := by
      simpa only [Pi.zero_apply, sub_zero] using
        tendstoInMeasure_iff_norm.mp hmax_prob (1 / 2) (by norm_num)
    have hprod_lim :
        Tendsto (fun (n : ℕ) ↦ μ {ω | 3 / 4 * ε ≤
          ‖((n : ℝ) * pearsonChiSq (pHatTable Y n ω)) * maxRel (pHatVec Y n ω)‖})
          atTop (𝓝 0) := by
      simpa only [Pi.zero_apply, sub_zero] using
        tendstoInMeasure_iff_norm.mp hprod_prob (3 / 4 * ε) (by positivity)
    have hsum_lim :
        Tendsto (fun (n : ℕ) ↦ μ {ω | δ ≤ ‖pHatVec Y n ω - pVec‖} +
          μ {ω | (1 / 2 : ℝ) ≤ ‖maxRel (pHatVec Y n ω)‖} +
          μ {ω | 3 / 4 * ε ≤ ‖(n : ℝ) * pearsonChiSq (pHatTable Y n ω) *
            maxRel (pHatVec Y n ω)‖})
          atTop (𝓝 (0 + 0 + 0)) :=
      (hp_lim.add hmax_half).add hprod_lim
    rw [add_zero, add_zero] at hsum_lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_lim
      (fun _ ↦ bot_le) fun (n : ℕ) ↦ ?_
    have hsub :
        {ω | ε ≤ ‖(n : ℝ) * lrtStatistic (pHatTable Y n ω) -
            (n : ℝ) * pearsonChiSq (pHatTable Y n ω)‖} ⊆
          {ω | δ ≤ ‖pHatVec Y n ω - pVec‖} ∪
            {ω | (1 / 2 : ℝ) ≤ ‖maxRel (pHatVec Y n ω)‖} ∪
            {ω | 3 / 4 * ε ≤ ‖(n : ℝ) * pearsonChiSq (pHatTable Y n ω) *
              maxRel (pHatVec Y n ω)‖} := by
      intro ω hω
      simp only [Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
      by_contra hnot
      push Not at hnot
      have hcoord_pos : ∀ i : Fin 4, 0 < pHatVec Y n ω i := by
        intro i
        have hdist : |pHatVec Y n ω i - pVec i| ≤ ‖pHatVec Y n ω - pVec‖ := by
          simpa [PiLp.sub_apply] using PiLp.norm_apply_le (pHatVec Y n ω - pVec) i
        have hδi : δ ≤ pVec i := by
          rw [hpVec_eq]
          fin_cases i
          · exact min_le_left _ _
          · exact (min_le_right _ _).trans (min_le_left _ _)
          · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
          · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
        have hlt' : |pHatVec Y n ω i - pVec i| < pVec i := (hdist.trans_lt hnot.1.1).trans_le hδi
        linarith [(abs_lt.mp hlt').1]
      have hE_pos : ∀ i j : Fin 2, 0 < expectedCount (pHatTable Y n ω) i j :=
        expectedCount_pos_of_pos fun i j ↦ by
          fin_cases i <;> fin_cases j <;> simp [pHatTable, hcoord_pos]
      have hmax_lt : maxRel (pHatVec Y n ω) < 1 / 2 := by
        have hm := hnot.1.2
        rw [Real.norm_eq_abs] at hm
        exact (le_abs_self _).trans_lt hm
      have hcell_le (i j : Fin 2) :
          |pHatTable Y n ω i j / expectedCount (pHatTable Y n ω) i j - 1| ≤
            maxRel (pHatVec Y n ω) := by
        fin_cases i <;> fin_cases j <;> simp only [maxRel, pHatTable]
        · exact le_max_left _ _
        · exact (le_max_left _ _).trans (le_max_right _ _)
        · exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
        · exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
      have hδ_le : ∀ i j : Fin 2,
          |pHatTable Y n ω i j / expectedCount (pHatTable Y n ω) i j - 1| ≤ 1 / 2 :=
        fun i j ↦ (hcell_le i j).trans hmax_lt.le
      have hcubic := abs_lrtStatistic_sub_pearsonChiSq_le hE_pos hδ_le
      have hsum_cubic :
          ∑ i : Fin 2, ∑ j : Fin 2,
            expectedCount (pHatTable Y n ω) i j *
              |pHatTable Y n ω i j / expectedCount (pHatTable Y n ω) i j - 1| ^ 3 ≤
            pearsonChiSq (pHatTable Y n ω) * maxRel (pHatVec Y n ω) := by
        have hterm_le (i j : Fin 2) :
            expectedCount (pHatTable Y n ω) i j *
              |pHatTable Y n ω i j / expectedCount (pHatTable Y n ω) i j - 1| ^ 3 ≤
            ((pHatTable Y n ω i j - expectedCount (pHatTable Y n ω) i j) ^ 2 /
              expectedCount (pHatTable Y n ω) i j) * maxRel (pHatVec Y n ω) := by
          have hene := (hE_pos i j).ne'
          have hpow :
              |pHatTable Y n ω i j / expectedCount (pHatTable Y n ω) i j - 1| ^ 3 =
                |pHatTable Y n ω i j / expectedCount (pHatTable Y n ω) i j - 1| ^ 2 *
                  |pHatTable Y n ω i j / expectedCount (pHatTable Y n ω) i j - 1| := by ring
          rw [hpow, sq_abs]
          have heq : expectedCount (pHatTable Y n ω) i j *
              ((pHatTable Y n ω i j / expectedCount (pHatTable Y n ω) i j - 1) ^ 2 *
                |pHatTable Y n ω i j / expectedCount (pHatTable Y n ω) i j - 1|) =
              ((pHatTable Y n ω i j - expectedCount (pHatTable Y n ω) i j) ^ 2 /
                expectedCount (pHatTable Y n ω) i j) *
                |pHatTable Y n ω i j / expectedCount (pHatTable Y n ω) i j - 1| := by
            field_simp [hene]
          rw [heq]
          exact mul_le_mul_of_nonneg_left (hcell_le i j)
            (div_nonneg (sq_nonneg _) (hE_pos i j).le)
        calc ∑ i : Fin 2, ∑ j : Fin 2,
              expectedCount (pHatTable Y n ω) i j *
                |pHatTable Y n ω i j / expectedCount (pHatTable Y n ω) i j - 1| ^ 3
            ≤ ∑ i : Fin 2, ∑ j : Fin 2,
                ((pHatTable Y n ω i j - expectedCount (pHatTable Y n ω) i j) ^ 2 /
                  expectedCount (pHatTable Y n ω) i j) * maxRel (pHatVec Y n ω) :=
              Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm_le i j
          _ = pearsonChiSq (pHatTable Y n ω) * maxRel (pHatVec Y n ω) := by
              simp only [pearsonChiSq, ← Finset.sum_mul]
      have hbound :
          ‖(n : ℝ) * lrtStatistic (pHatTable Y n ω) -
              (n : ℝ) * pearsonChiSq (pHatTable Y n ω)‖ ≤
            (4 / 3 : ℝ) * ‖(n : ℝ) * pearsonChiSq (pHatTable Y n ω) *
              maxRel (pHatVec Y n ω)‖ := by
        rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg n),
          Real.norm_eq_abs]
        have hnonneg_prod :
            0 ≤ (n : ℝ) * pearsonChiSq (pHatTable Y n ω) * maxRel (pHatVec Y n ω) := by
          have hchi_nn : 0 ≤ pearsonChiSq (pHatTable Y n ω) :=
            Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
              div_nonneg (sq_nonneg _) (hE_pos i j).le
          have hmax_nn : 0 ≤ maxRel (pHatVec Y n ω) :=
            (abs_nonneg _).trans (hcell_le 0 0)
          exact mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hchi_nn) hmax_nn
        rw [abs_of_nonneg hnonneg_prod]
        calc (n : ℝ) * |lrtStatistic (pHatTable Y n ω) - pearsonChiSq (pHatTable Y n ω)|
            ≤ (n : ℝ) * ((4 / 3 : ℝ) * (pearsonChiSq (pHatTable Y n ω) *
                maxRel (pHatVec Y n ω))) :=
              mul_le_mul_of_nonneg_left (hcubic.trans (mul_le_mul_of_nonneg_left hsum_cubic
                (by norm_num))) (Nat.cast_nonneg n)
          _ = (4 / 3 : ℝ) * ((n : ℝ) * pearsonChiSq (pHatTable Y n ω) *
                maxRel (pHatVec Y n ω)) := by ring
      linarith [hnot.2]
    calc μ {ω | ε ≤ ‖(n : ℝ) * lrtStatistic (pHatTable Y n ω) -
            (n : ℝ) * pearsonChiSq (pHatTable Y n ω)‖}
        ≤ μ ({ω | δ ≤ ‖pHatVec Y n ω - pVec‖} ∪
            {ω | (1 / 2 : ℝ) ≤ ‖maxRel (pHatVec Y n ω)‖} ∪
            {ω | 3 / 4 * ε ≤ ‖(n : ℝ) * pearsonChiSq (pHatTable Y n ω) *
              maxRel (pHatVec Y n ω)‖}) := measure_mono hsub
      _ ≤ μ {ω | δ ≤ ‖pHatVec Y n ω - pVec‖} +
            μ {ω | (1 / 2 : ℝ) ≤ ‖maxRel (pHatVec Y n ω)‖} +
            μ {ω | 3 / 4 * ε ≤ ‖(n : ℝ) * pearsonChiSq (pHatTable Y n ω) *
              maxRel (pHatVec Y n ω)‖} :=
          (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
  have hlrt_meas :
      ∀ (n : ℕ), AEMeasurable (fun ω ↦ (n : ℝ) * lrtStatistic (pHatTable Y n ω)) μ := by
    intro n
    have hc (k : Fin 4) : Measurable fun x : EuclideanSpace ℝ (Fin 4) ↦ x k :=
      (PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) k).measurable
    have htot_m : Measurable fun x : EuclideanSpace ℝ (Fin 4) ↦
        x (finProdFinEquiv ((0 : Fin 2), (0 : Fin 2))) +
          x (finProdFinEquiv ((0 : Fin 2), (1 : Fin 2))) +
          (x (finProdFinEquiv ((1 : Fin 2), (0 : Fin 2))) +
            x (finProdFinEquiv ((1 : Fin 2), (1 : Fin 2)))) :=
      ((hc (finProdFinEquiv ((0 : Fin 2), (0 : Fin 2)))).fun_add
        (hc (finProdFinEquiv ((0 : Fin 2), (1 : Fin 2))))).fun_add
        ((hc (finProdFinEquiv ((1 : Fin 2), (0 : Fin 2)))).fun_add
          (hc (finProdFinEquiv ((1 : Fin 2), (1 : Fin 2)))))
    have hm : Measurable fun x : EuclideanSpace ℝ (Fin 4) ↦
        (n : ℝ) * lrtStatistic (fin4ToTable x) := by
      dsimp only [lrtStatistic, expectedCount, rowSum, colSum, tableTotal, fin4ToTable]
      simp only [Fin.sum_univ_two]
      have hE_m (i j : Fin 2) : Measurable fun x : EuclideanSpace ℝ (Fin 4) ↦
          (x (finProdFinEquiv (i, (0 : Fin 2))) + x (finProdFinEquiv (i, (1 : Fin 2)))) *
            (x (finProdFinEquiv ((0 : Fin 2), j)) + x (finProdFinEquiv ((1 : Fin 2), j))) /
            (x (finProdFinEquiv ((0 : Fin 2), (0 : Fin 2))) +
              x (finProdFinEquiv ((0 : Fin 2), (1 : Fin 2))) +
              (x (finProdFinEquiv ((1 : Fin 2), (0 : Fin 2))) +
                x (finProdFinEquiv ((1 : Fin 2), (1 : Fin 2))))) :=
        (((hc (finProdFinEquiv (i, (0 : Fin 2)))).fun_add
          (hc (finProdFinEquiv (i, (1 : Fin 2))))).fun_mul
          ((hc (finProdFinEquiv ((0 : Fin 2), j))).fun_add
            (hc (finProdFinEquiv ((1 : Fin 2), j))))).fun_div htot_m
      have hterm (i j : Fin 2) : Measurable fun x : EuclideanSpace ℝ (Fin 4) ↦
          x (finProdFinEquiv (i, j)) *
            Real.log (x (finProdFinEquiv (i, j)) /
              ((x (finProdFinEquiv (i, (0 : Fin 2))) + x (finProdFinEquiv (i, (1 : Fin 2)))) *
                (x (finProdFinEquiv ((0 : Fin 2), j)) + x (finProdFinEquiv ((1 : Fin 2), j))) /
                (x (finProdFinEquiv ((0 : Fin 2), (0 : Fin 2))) +
                  x (finProdFinEquiv ((0 : Fin 2), (1 : Fin 2))) +
                  (x (finProdFinEquiv ((1 : Fin 2), (0 : Fin 2))) +
                    x (finProdFinEquiv ((1 : Fin 2), (1 : Fin 2))))))) :=
        (hc (finProdFinEquiv (i, j))).fun_mul
          (Real.measurable_log.comp ((hc (finProdFinEquiv (i, j))).fun_div (hE_m i j)))
      exact ((((hterm 0 0).fun_add (hterm 0 1)).fun_add
        ((hterm 1 0).fun_add (hterm 1 1))).const_mul 2).const_mul (n : ℝ)
    exact hm.comp_aemeasurable (aemeasurable_pHatVec (fun i ↦ (hY i).aemeasurable) n)
  exact tendstoInDistribution_of_tendstoInMeasure_sub _ W hchi_dist hdiff_prob hlrt_meas

end Asymptotics2x2

section DiscreteContinuousIndependence

/-- **Conditional CDF** `F_{Z|Y}(z | y) = P(Z ≤ z | Y = y)` of a real random variable `Z` given
a discrete random variable `Y`. -/
noncomputable def condCDF {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Y : Ω → ι) (Z : Ω → ℝ) (y : ι) (z : ℝ) : ℝ :=
  ProbabilityTheory.cdf ((μ[|Y ⁻¹' {y}]).map Z) z

/-- **Discrete–Continuous Independence via Equal Conditional CDFs** (Wasserman, Theorem 15.11):
A finite discrete random variable `Y : Ω → ι` (with `∀ y, P(Y = y) ≠ 0`) and a real random
variable `Z : Ω → ℝ` are independent if and only if all conditional CDFs `P(Z ≤ z | Y = y)`
coincide across all `y`. -/
theorem discrete_continuous_indep_iff_eq_cdf {Ω ι : Type*} [MeasurableSpace Ω]
    [Finite ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → ι} {Z : Ω → ℝ}
    (hY : Measurable Y) (hZ : Measurable Z) (hpos : ∀ y : ι, μ (Y ⁻¹' {y}) ≠ 0) :
    IndepFun Y Z μ ↔
      ∀ y₁ y₂ : ι, ∀ z : ℝ, condCDF μ Y Z y₁ z = condCDF μ Y Z y₂ z := by
  let _ : Fintype ι := Fintype.ofFinite ι
  constructor
  · intro hindep y₁ y₂ z
    have hy1 : μ (Y ⁻¹' {y₁}) ≠ 0 := hpos y₁
    have hy2 : μ (Y ⁻¹' {y₂}) ≠ 0 := hpos y₂
    have _ : IsProbabilityMeasure (μ[|Y ⁻¹' {y₁}]) := cond_isProbabilityMeasure hy1
    have _ : IsProbabilityMeasure (μ[|Y ⁻¹' {y₂}]) := cond_isProbabilityMeasure hy2
    have h_eq_uncond (y : ι) (hy : μ (Y ⁻¹' {y}) ≠ 0) :
        condCDF μ Y Z y z = ProbabilityTheory.cdf (μ.map Z) z := by
      have _ : IsProbabilityMeasure (μ[|Y ⁻¹' {y}]) := cond_isProbabilityMeasure hy
      have h_ind_sets : IndepSet (Z ⁻¹' Set.Iic z) (Y ⁻¹' {y}) μ :=
        (indepFun_iff_indepSet_preimage hZ hY).mp hindep.symm (Set.Iic z) {y}
          measurableSet_Iic (measurableSet_singleton y)
      rw [condCDF, ProbabilityTheory.cdf_eq_real, ProbabilityTheory.cdf_eq_real,
        map_measureReal_apply hZ measurableSet_Iic,
        map_measureReal_apply hZ measurableSet_Iic, measureReal_def, measureReal_def,
        Ch01.prob_cond_eq_of_indepSet (hY (measurableSet_singleton y)) hy h_ind_sets]
    rw [h_eq_uncond y₁ hy1, h_eq_uncond y₂ hy2]
  · intro h_all_eq
    have _ : Nonempty ι := by
      obtain ⟨ω⟩ := ProbabilityMeasure.nonempty ⟨μ, inferInstance⟩
      exact ⟨Y ω⟩
    let y₀ : ι := Classical.arbitrary ι
    have h_map_eq (y : ι) : (μ[|Y ⁻¹' {y}]).map Z = (μ[|Y ⁻¹' {y₀}]).map Z := by
      have _ : IsProbabilityMeasure (μ[|Y ⁻¹' {y}]) := cond_isProbabilityMeasure (hpos y)
      have _ : IsProbabilityMeasure (μ[|Y ⁻¹' {y₀}]) := cond_isProbabilityMeasure (hpos y₀)
      apply Ch02.eq_of_cdf
      ext z
      exact h_all_eq y y₀ z
    have h_part : μ = ∑ y : ι, μ (Y ⁻¹' {y}) • μ[|Y ⁻¹' {y}] :=
      (ProbabilityTheory.sum_meas_smul_cond_fiber hY μ).symm
    have h_uncond_eq : μ.map Z = (μ[|Y ⁻¹' {y₀}]).map Z := by
      ext T hT
      have h_part_map :
          μ.map Z = ∑ y : ι, μ (Y ⁻¹' {y}) • ((μ[|Y ⁻¹' {y}]).map Z) := by
        ext S hS
        rw [Measure.map_apply hZ hS]
        conv_lhs => rw [h_part]
        simp [smul_apply, Measure.map_apply hZ hS]
      rw [h_part_map, FunLike.coe_sum, Finset.sum_apply]
      simp_rw [smul_apply, smul_eq_mul, h_map_eq, ← Finset.sum_mul]
      have hsum_y : ∑ y : ι, μ (Y ⁻¹' {y}) = 1 := by
        have huniv : (⋃ y ∈ (Finset.univ : Finset ι), Y ⁻¹' {y}) = Set.univ := by
          ext ω; simp
        rw [← measure_biUnion_finset _ (fun y _ ↦ hY (measurableSet_singleton y)), huniv,
          measure_univ]
        intro y₁ _ y₂ _ hne
        dsimp only [Function.onFun]
        rw [Set.disjoint_left]
        intro ω h1 h2
        exact hne (h1.symm.trans h2)
      rw [hsum_y, one_mul]
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro S T hS hT
    classical
    have hunion : Y ⁻¹' S ∩ Z ⁻¹' T =
        ⋃ y ∈ Finset.univ.filter (· ∈ S), (Y ⁻¹' {y} ∩ Z ⁻¹' T) := by
      ext ω
      simp
    have hdisj : (↑(Finset.univ.filter (· ∈ S)) : Set ι).PairwiseDisjoint
        (fun y ↦ Y ⁻¹' {y} ∩ Z ⁻¹' T) := by
      intro y₁ _ y₂ _ hne
      dsimp only [Function.onFun]
      rw [Set.disjoint_left]
      intro ω h1 h2
      exact hne (h1.1.symm.trans h2.1)
    rw [hunion, measure_biUnion_finset hdisj fun y _ ↦
      (hY (measurableSet_singleton y)).inter (hZ hT)]
    have hterm (y : ι) :
        μ (Y ⁻¹' {y} ∩ Z ⁻¹' T) = μ (Y ⁻¹' {y}) * μ (Z ⁻¹' T) := by
      rw [← ProbabilityTheory.cond_mul_eq_inter (hY (measurableSet_singleton y)) (Z ⁻¹' T) μ,
        mul_comm (μ[Z ⁻¹' T | Y ⁻¹' {y}])]
      congr 1
      rw [← Measure.map_apply hZ hT, h_map_eq, ← h_uncond_eq, Measure.map_apply hZ hT]
    simp_rw [hterm, ← Finset.sum_mul]
    congr 1
    have hunionS : Y ⁻¹' S = ⋃ y ∈ Finset.univ.filter (· ∈ S), Y ⁻¹' {y} := by
      ext ω; simp
    have hdisjS :
        (↑(Finset.univ.filter (· ∈ S)) : Set ι).PairwiseDisjoint
          (fun y ↦ Y ⁻¹' {y}) := by
      intro y₁ _ y₂ _ hne
      dsimp only [Function.onFun]
      rw [Set.disjoint_left]
      intro ω h1 h2
      exact hne (h1.symm.trans h2)
    rw [hunionS, measure_biUnion_finset hdisjS fun y _ ↦ hY (measurableSet_singleton y)]

/-- **Discrete–Continuous Independence via Unconditional CDF Equality**
(Wasserman, Theorem 15.11): equivalently, `Y` and `Z` are independent iff
`P(Z ≤ z | Y = y) = P(Z ≤ z)` for every `y` and `z`. -/
theorem discrete_continuous_indep_iff_condCDF_eq_cdf {Ω ι : Type*} [MeasurableSpace Ω]
    [Finite ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → ι} {Z : Ω → ℝ}
    (hY : Measurable Y) (hZ : Measurable Z) (hpos : ∀ y : ι, μ (Y ⁻¹' {y}) ≠ 0) :
    IndepFun Y Z μ ↔
      ∀ y : ι, ∀ z : ℝ, condCDF μ Y Z y z = ProbabilityTheory.cdf (μ.map Z) z := by
  let _ : Fintype ι := Fintype.ofFinite ι
  constructor
  · intro hind y z
    have hy : μ (Y ⁻¹' {y}) ≠ 0 := hpos y
    have _ : IsProbabilityMeasure (μ[|Y ⁻¹' {y}]) := cond_isProbabilityMeasure hy
    have h_ind_sets : IndepSet (Z ⁻¹' Set.Iic z) (Y ⁻¹' {y}) μ :=
      (indepFun_iff_indepSet_preimage hZ hY).mp hind.symm (Set.Iic z) {y}
        measurableSet_Iic (measurableSet_singleton y)
    rw [condCDF, ProbabilityTheory.cdf_eq_real, ProbabilityTheory.cdf_eq_real,
      map_measureReal_apply hZ measurableSet_Iic, map_measureReal_apply hZ measurableSet_Iic,
      measureReal_def, measureReal_def,
      Ch01.prob_cond_eq_of_indepSet (hY (measurableSet_singleton y)) hy h_ind_sets]
  · intro heq
    rw [discrete_continuous_indep_iff_eq_cdf hY hZ hpos]
    intro y₁ y₂ z
    rw [heq y₁ z, heq y₂ z]

end DiscreteContinuousIndependence

section TwoSampleKS

/-- **Two-Sample Kolmogorov–Smirnov Statistic** (Wasserman, Theorem 15.12):
`D_{n₁, n₂} = sup_t |F̂₁(t) - F̂₂(t)|`, defined via `ProbabilityTheory.kolmogorovDist`
between the two empirical probability measures. -/
noncomputable def ksTwoSampleDist {κ₁ κ₂ : Type*} [Fintype κ₁] [Nonempty κ₁]
    [Fintype κ₂] [Nonempty κ₂] (x₁ : κ₁ → ℝ) (x₂ : κ₂ → ℝ) : ℝ :=
  ProbabilityTheory.kolmogorovDist
    (TauCeti.Probability.empiricalMeasureOfFintype x₁ : Measure ℝ)
    (TauCeti.Probability.empiricalMeasureOfFintype x₂ : Measure ℝ)

/-- Defining supremum formula `ksTwoSampleDist x₁ x₂ = ⨆ t, |F̂₁(t) - F̂₂(t)|`. -/
theorem ksTwoSampleDist_eq_iSup {κ₁ κ₂ : Type*} [Fintype κ₁] [Nonempty κ₁]
    [Fintype κ₂] [Nonempty κ₂] (x₁ : κ₁ → ℝ) (x₂ : κ₂ → ℝ) :
    ksTwoSampleDist x₁ x₂ =
      ⨆ t : ℝ, |Ch07.finiteEmpiricalCDF x₁ t - Ch07.finiteEmpiricalCDF x₂ t| := by
  rw [ksTwoSampleDist, ProbabilityTheory.kolmogorovDist_def]
  simp only [Ch07.finiteEmpiricalCDF]

theorem ksTwoSampleDist_nonneg {κ₁ κ₂ : Type*} [Fintype κ₁] [Nonempty κ₁]
    [Fintype κ₂] [Nonempty κ₂] (x₁ : κ₁ → ℝ) (x₂ : κ₂ → ℝ) :
    0 ≤ ksTwoSampleDist x₁ x₂ :=
  ProbabilityTheory.kolmogorovDist_nonneg _ _

theorem ksTwoSampleDist_le_one {κ₁ κ₂ : Type*} [Fintype κ₁] [Nonempty κ₁]
    [Fintype κ₂] [Nonempty κ₂] (x₁ : κ₁ → ℝ) (x₂ : κ₂ → ℝ) :
    ksTwoSampleDist x₁ x₂ ≤ 1 :=
  ProbabilityTheory.kolmogorovDist_le_one _ _

theorem ksTwoSampleDist_comm {κ₁ κ₂ : Type*} [Fintype κ₁] [Nonempty κ₁]
    [Fintype κ₂] [Nonempty κ₂] (x₁ : κ₁ → ℝ) (x₂ : κ₂ → ℝ) :
    ksTwoSampleDist x₁ x₂ = ksTwoSampleDist x₂ x₁ :=
  ProbabilityTheory.kolmogorovDist_comm _ _

@[simp]
theorem ksTwoSampleDist_self {κ : Type*} [Fintype κ] [Nonempty κ] (x : κ → ℝ) :
    ksTwoSampleDist x x = 0 :=
  ProbabilityTheory.kolmogorovDist_self _

/-- **Two-Sample KS Triangle Bound Against Common Distribution `ν`** (Wasserman, Theorem 15.12):
`sup_t |F̂₁(t) - F̂₂(t)| ≤ sup_t |F̂₁(t) - F_ν(t)| + sup_t |F̂₂(t) - F_ν(t)|`. -/
theorem ksTwoSampleDist_le_add_kolmogorovDist {κ₁ κ₂ : Type*} [Fintype κ₁]
    [Nonempty κ₁] [Fintype κ₂] [Nonempty κ₂] (x₁ : κ₁ → ℝ) (x₂ : κ₂ → ℝ)
    (ν : Measure ℝ) :
    ksTwoSampleDist x₁ x₂ ≤
      ProbabilityTheory.kolmogorovDist
        (TauCeti.Probability.empiricalMeasureOfFintype x₁ : Measure ℝ) ν +
      ProbabilityTheory.kolmogorovDist
        (TauCeti.Probability.empiricalMeasureOfFintype x₂ : Measure ℝ) ν := by
  rw [ksTwoSampleDist]
  calc ProbabilityTheory.kolmogorovDist
        (TauCeti.Probability.empiricalMeasureOfFintype x₁ : Measure ℝ)
        (TauCeti.Probability.empiricalMeasureOfFintype x₂ : Measure ℝ)
      ≤ ProbabilityTheory.kolmogorovDist
          (TauCeti.Probability.empiricalMeasureOfFintype x₁ : Measure ℝ) ν +
        ProbabilityTheory.kolmogorovDist ν
          (TauCeti.Probability.empiricalMeasureOfFintype x₂ : Measure ℝ) :=
        ProbabilityTheory.kolmogorovDist_triangle _ ν _
    _ = _ := by rw [ProbabilityTheory.kolmogorovDist_comm ν]

/-- **Pointwise Common-CDF Error Bound for Two-Sample KS** (Wasserman, Theorem 15.12):
If `∀ t, |F̂₁(t) - cdf ν t| ≤ ε₁` and `∀ t, |F̂₂(t) - cdf ν t| ≤ ε₂`, then
`ksTwoSampleDist x₁ x₂ ≤ ε₁ + ε₂`. -/
theorem ksTwoSampleDist_le_add_of_cdf_bound {κ₁ κ₂ : Type*} [Fintype κ₁] [Nonempty κ₁]
    [Fintype κ₂] [Nonempty κ₂] (x₁ : κ₁ → ℝ) (x₂ : κ₂ → ℝ)
    (ν : Measure ℝ) {ε₁ ε₂ : ℝ}
    (h₁ : ∀ t, |Ch07.finiteEmpiricalCDF x₁ t - ProbabilityTheory.cdf ν t| ≤ ε₁)
    (h₂ : ∀ t, |Ch07.finiteEmpiricalCDF x₂ t - ProbabilityTheory.cdf ν t| ≤ ε₂) :
    ksTwoSampleDist x₁ x₂ ≤ ε₁ + ε₂ :=
  (ksTwoSampleDist_le_add_kolmogorovDist x₁ x₂ ν).trans
    (add_le_add (ProbabilityTheory.kolmogorovDist_le h₁)
      (ProbabilityTheory.kolmogorovDist_le h₂))

/-- **Measurability of the Two-Sample KS Statistic** for sequential samples `X₁, X₂`. -/
theorem measurable_ksTwoSampleDist {Ω : Type*} [MeasurableSpace Ω]
    {X₁ X₂ : ℕ → Ω → ℝ}
    (hX₁ : ∀ i, Measurable (X₁ i)) (hX₂ : ∀ j, Measurable (X₂ j)) (n₁ n₂ : ℕ) :
    Measurable fun ω ↦ ksTwoSampleDist
        (fun i : Fin (n₁ + 1) ↦ X₁ i ω) (fun j : Fin (n₂ + 1) ↦ X₂ j ω) := by
  have hmeas₁ (q : ℚ) : Measurable fun ω ↦
      ProbabilityTheory.cdf
        (TauCeti.Probability.empiricalMeasureOfFintype
          (fun i : Fin (n₁ + 1) ↦ X₁ i ω) : Measure ℝ) (q : ℝ) := by
    have heq : (fun ω ↦ ProbabilityTheory.cdf
        (TauCeti.Probability.empiricalMeasureOfFintype
          (fun i : Fin (n₁ + 1) ↦ X₁ i ω) : Measure ℝ) (q : ℝ)) =
        fun ω ↦ Ch07.empiricalCDF X₁ n₁ ω q := by
      ext ω
      rw [Ch07.empiricalCDF_eq_finiteEmpiricalCDF, Ch07.finiteEmpiricalCDF]
    rw [heq]
    exact Ch07.measurable_empiricalCDF_apply (fun i _ ↦ hX₁ i) q
  have hmeas₂ (q : ℚ) : Measurable fun ω ↦
      ProbabilityTheory.cdf
        (TauCeti.Probability.empiricalMeasureOfFintype
          (fun j : Fin (n₂ + 1) ↦ X₂ j ω) : Measure ℝ) (q : ℝ) := by
    have heq : (fun ω ↦ ProbabilityTheory.cdf
        (TauCeti.Probability.empiricalMeasureOfFintype
          (fun j : Fin (n₂ + 1) ↦ X₂ j ω) : Measure ℝ) (q : ℝ)) =
        fun ω ↦ Ch07.empiricalCDF X₂ n₂ ω q := by
      ext ω
      rw [Ch07.empiricalCDF_eq_finiteEmpiricalCDF, Ch07.finiteEmpiricalCDF]
    rw [heq]
    exact Ch07.measurable_empiricalCDF_apply (fun j _ ↦ hX₂ j) q
  exact ProbabilityTheory.measurable_kolmogorovDist hmeas₁ hmeas₂

end TwoSampleKS

section RelativeRiskAndRareDisease

/-- **Relative Risk** of a 2×2 probability table `p : Fin 2 → Fin 2 → ℝ`
(Wasserman, Definition 15.1 & Theorem 15.13):
using row `0`/`1` for unexposed (`E = 0`) / exposed (`E = 1`) and column `0`/`1` for
healthy (`D = 0`) / diseased (`D = 1`),
`RR = P(D = 1 | E = 1) / P(D = 1 | E = 0)`
`= (p₁₁ / (p₁₀ + p₁₁)) / (p₀₁ / (p₀₀ + p₀₁))`. -/
noncomputable def relativeRisk (p : Fin 2 → Fin 2 → ℝ) : ℝ :=
  (p 1 1 / (p 1 0 + p 1 1)) / (p 0 1 / (p 0 0 + p 0 1))

/-- **Exact Ratio `RR / OR`** (Wasserman, Theorem 15.13):
Under positive cells, `relativeRisk p / oddsRatio p = P(D = 0 | E = 1) / P(D = 0 | E = 0) =
(p₁₀ / (p₁₀ + p₁₁)) / (p₀₀ / (p₀₀ + p₀₁))`. -/
theorem relativeRisk_div_oddsRatio {p : Fin 2 → Fin 2 → ℝ} (hp : ∀ i j, 0 < p i j) :
    relativeRisk p / oddsRatio p =
      (p 1 0 / (p 1 0 + p 1 1)) / (p 0 0 / (p 0 0 + p 0 1)) := by
  have h00 := (hp 0 0).ne'
  have h01 := (hp 0 1).ne'
  have h10 := (hp 1 0).ne'
  have h11 := (hp 1 1).ne'
  have hr0 : p 0 0 + p 0 1 ≠ 0 := (add_pos (hp 0 0) (hp 0 1)).ne'
  have hr1 : p 1 0 + p 1 1 ≠ 0 := (add_pos (hp 1 0) (hp 1 1)).ne'
  rw [relativeRisk, oddsRatio]
  field_simp [h00, h01, h10, h11, hr0, hr1]

/-- **Exact Ratio `OR / RR`** (Wasserman, Theorem 15.13):
Under positive cells, `oddsRatio p / relativeRisk p = P(D = 0 | E = 0) / P(D = 0 | E = 1) =
(p₀₀ / (p₀₀ + p₀₁)) / (p₁₀ / (p₁₀ + p₁₁))`. -/
theorem oddsRatio_div_relativeRisk {p : Fin 2 → Fin 2 → ℝ} (hp : ∀ i j, 0 < p i j) :
    oddsRatio p / relativeRisk p =
      (p 0 0 / (p 0 0 + p 0 1)) / (p 1 0 / (p 1 0 + p 1 1)) := by
  have h00 := (hp 0 0).ne'
  have h01 := (hp 0 1).ne'
  have h10 := (hp 1 0).ne'
  have h11 := (hp 1 1).ne'
  have hr0 : p 0 0 + p 0 1 ≠ 0 := (add_pos (hp 0 0) (hp 0 1)).ne'
  have hr1 : p 1 0 + p 1 1 ≠ 0 := (add_pos (hp 1 0) (hp 1 1)).ne'
  rw [relativeRisk, oddsRatio]
  field_simp [h00, h01, h10, h11, hr0, hr1]

/-- **Quantitative Rare-Disease Bound for `OR / RR` and `RR / OR`**
(Wasserman, Theorem 15.13): if both exposure strata have mass at least `c > 0` and total
disease prevalence `δ = p₀₁ + p₁₁ < c`, then
`1 - δ / c ≤ relativeRisk p / oddsRatio p ≤ (1 - δ / c)⁻¹` and
`1 - δ / c ≤ oddsRatio p / relativeRisk p ≤ (1 - δ / c)⁻¹`. -/
theorem rare_disease_ratio_bounds {p : Fin 2 → Fin 2 → ℝ} (hp : ∀ i j, 0 < p i j)
    {c : ℝ} (hc : 0 < c) (hr0 : c ≤ p 0 0 + p 0 1) (hr1 : c ≤ p 1 0 + p 1 1)
    (h_rare : p 0 1 + p 1 1 < c) :
    1 - (p 0 1 + p 1 1) / c ≤ relativeRisk p / oddsRatio p ∧
      relativeRisk p / oddsRatio p ≤ (1 - (p 0 1 + p 1 1) / c)⁻¹ ∧
    1 - (p 0 1 + p 1 1) / c ≤ oddsRatio p / relativeRisk p ∧
      oddsRatio p / relativeRisk p ≤ (1 - (p 0 1 + p 1 1) / c)⁻¹ := by
  set δ := p 0 1 + p 1 1
  have h_pos_d : 0 < 1 - δ / c := sub_pos.mpr ((div_lt_one hc).mpr h_rare)
  have hq_bound (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hbc : c ≤ a + b) (hbδ : b ≤ δ) :
      1 - δ / c ≤ a / (a + b) ∧ a / (a + b) ≤ 1 := by
    have hab : 0 < a + b := add_pos ha hb
    have hupper : a / (a + b) ≤ 1 := (div_le_one hab).mpr (by linarith)
    have hb_div : b / (a + b) ≤ δ / c := div_le_div₀ (by linarith) hbδ hc hbc
    have hsub : a / (a + b) = 1 - b / (a + b) := by
      field_simp [hab.ne']
      ring
    exact ⟨by linarith, hupper⟩
  have h0 := hq_bound (p 0 0) (p 0 1) (hp 0 0) (hp 0 1) hr0 (by linarith [hp 1 1])
  have h1 := hq_bound (p 1 0) (p 1 1) (hp 1 0) (hp 1 1) hr1 (by linarith [hp 0 1])
  have h0_pos : 0 < p 0 0 / (p 0 0 + p 0 1) := div_pos (hp 0 0) (add_pos (hp 0 0) (hp 0 1))
  have h1_pos : 0 < p 1 0 / (p 1 0 + p 1 1) := div_pos (hp 1 0) (add_pos (hp 1 0) (hp 1 1))
  rw [relativeRisk_div_oddsRatio hp, oddsRatio_div_relativeRisk hp]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc 1 - δ / c ≤ p 1 0 / (p 1 0 + p 1 1) := h1.1
      _ ≤ (p 1 0 / (p 1 0 + p 1 1)) / (p 0 0 / (p 0 0 + p 0 1)) :=
        (le_div_iff₀ h0_pos).mpr (mul_le_of_le_one_right h1_pos.le h0.2)
  · calc (p 1 0 / (p 1 0 + p 1 1)) / (p 0 0 / (p 0 0 + p 0 1))
        ≤ 1 / (p 0 0 / (p 0 0 + p 0 1)) := div_le_div_of_nonneg_right h1.2 h0_pos.le
      _ ≤ 1 / (1 - δ / c) := div_le_div_of_nonneg_left zero_le_one h_pos_d h0.1
      _ = (1 - δ / c)⁻¹ := one_div _
  · calc 1 - δ / c ≤ p 0 0 / (p 0 0 + p 0 1) := h0.1
      _ ≤ (p 0 0 / (p 0 0 + p 0 1)) / (p 1 0 / (p 1 0 + p 1 1)) :=
        (le_div_iff₀ h1_pos).mpr (mul_le_of_le_one_right h0_pos.le h1.2)
  · calc (p 0 0 / (p 0 0 + p 0 1)) / (p 1 0 / (p 1 0 + p 1 1))
        ≤ 1 / (p 1 0 / (p 1 0 + p 1 1)) := div_le_div_of_nonneg_right h0.2 h1_pos.le
      _ ≤ 1 / (1 - δ / c) := div_le_div_of_nonneg_left zero_le_one h_pos_d h1.1
      _ = (1 - δ / c)⁻¹ := one_div _

/-- **Rare-Disease Odds Ratio / Relative Risk Convergence** (Wasserman, Theorem 15.13):
For a family of positive 2×2 tables `p n` whose exposure marginals stay uniformly bounded away
from `0` (`c ≤ P(E = 0)` and `c ≤ P(E = 1)` for `c > 0`), as disease prevalence
`P(D = 1) = p n 0 1 + p n 1 1 → 0`, both `oddsRatio (p n) / relativeRisk (p n) → 1` and
`relativeRisk (p n) / oddsRatio (p n) → 1`. -/
theorem rare_disease_oddsRatio_approx_relRisk {ι : Type*} {l : Filter ι}
    {p : ι → Fin 2 → Fin 2 → ℝ}
    (hp : ∀ᶠ n in l, ∀ i j, 0 < p n i j)
    {c : ℝ} (hc : 0 < c)
    (hmarg : ∀ᶠ n in l, c ≤ p n 0 0 + p n 0 1 ∧ c ≤ p n 1 0 + p n 1 1)
    (hrare : Tendsto (fun n ↦ p n 0 1 + p n 1 1) l (𝓝 0)) :
    Tendsto (fun n ↦ oddsRatio (p n) / relativeRisk (p n)) l (𝓝 1) ∧
      Tendsto (fun n ↦ relativeRisk (p n) / oddsRatio (p n)) l (𝓝 1) := by
  have hlower : Tendsto (fun n ↦ 1 - (p n 0 1 + p n 1 1) / c) l (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (hrare.div_const c)
  have hupper : Tendsto (fun n ↦ (1 - (p n 0 1 + p n 1 1) / c)⁻¹) l (𝓝 1) := by
    simpa using hlower.inv₀ one_ne_zero
  have hev : ∀ᶠ n in l,
      1 - (p n 0 1 + p n 1 1) / c ≤ relativeRisk (p n) / oddsRatio (p n) ∧
        relativeRisk (p n) / oddsRatio (p n) ≤ (1 - (p n 0 1 + p n 1 1) / c)⁻¹ ∧
      1 - (p n 0 1 + p n 1 1) / c ≤ oddsRatio (p n) / relativeRisk (p n) ∧
        oddsRatio (p n) / relativeRisk (p n) ≤ (1 - (p n 0 1 + p n 1 1) / c)⁻¹ := by
    filter_upwards [hp, hmarg, hrare.eventually (gt_mem_nhds hc)] with n hpn hmn hrn
    exact rare_disease_ratio_bounds hpn hc hmn.1 hmn.2 hrn
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper
      (hev.mono fun _ h ↦ h.2.2.1) (hev.mono fun _ h ↦ h.2.2.2),
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper
      (hev.mono fun _ h ↦ h.1) (hev.mono fun _ h ↦ h.2.1)⟩

end RelativeRiskAndRareDisease

section GeneralContingencyTableWilks

/-- Linear embedding of row and column main effects `(α, β)` into `EuclideanSpace ℝ (I × J)`
via `(i, j) ↦ α i + β j`. -/
noncomputable def indepAdditiveMap (I J : Type*) [Fintype I] [Fintype J] :
    (I → ℝ) × (J → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (I × J) where
  toFun ab := (EuclideanSpace.equiv (I × J) ℝ).symm fun ij ↦ ab.fst ij.fst + ab.snd ij.snd
  map_add' ab₁ ab₂ := by
    ext ⟨i, j⟩
    change (ab₁.fst i + ab₂.fst i) + (ab₁.snd j + ab₂.snd j) =
      (ab₁.fst i + ab₁.snd j) + (ab₂.fst i + ab₂.snd j)
    ring
  map_smul' c ab := by
    ext ⟨i, j⟩
    change c * ab.fst i + c * ab.snd j = c * (ab.fst i + ab.snd j)
    ring

/-- **Independence Log-Linear Subspace** for an `I × J` contingency table (Wasserman, §15.3 &
§19.2): the linear subspace of vectors `u ∈ EuclideanSpace ℝ (I × J)` of the additive form
`u (i, j) = α i + β j`. -/
noncomputable def indepLogLinearSubspace (I J : Type*) [Fintype I] [Fintype J] :
    Submodule ℝ (EuclideanSpace ℝ (I × J)) :=
  LinearMap.range (indepAdditiveMap I J)

/-- Membership in `indepLogLinearSubspace I J` holds iff `u (i, j) = α i + β j` for some
row/column main-effect vectors `α : I → ℝ` and `β : J → ℝ`. -/
theorem mem_indepLogLinearSubspace_iff {I J : Type*} [Fintype I] [Fintype J]
    (u : EuclideanSpace ℝ (I × J)) :
    u ∈ indepLogLinearSubspace I J ↔
      ∃ (α : I → ℝ) (β : J → ℝ), ∀ i j, u (i, j) = α i + β j := by
  constructor
  · rintro ⟨⟨α, β⟩, rfl⟩
    exact ⟨α, β, fun _ _ ↦ rfl⟩
  · rintro ⟨α, β, h⟩
    refine ⟨(α, β), ?_⟩
    ext ⟨i, j⟩
    exact (h i j).symm

/-- The intercept vector `Ch19.allOnesVec (I × J)` lies in `indepLogLinearSubspace I J`. -/
theorem allOnesVec_mem_indepLogLinearSubspace (I J : Type*) [Fintype I] [Fintype J] :
    Ch19.allOnesVec (I × J) ∈ indepLogLinearSubspace I J := by
  rw [mem_indepLogLinearSubspace_iff]
  exact ⟨fun _ ↦ 1, fun _ ↦ 0, fun i j ↦ by simp⟩

/-- **Dimension of the Independence Log-Linear Subspace**:
for nonempty finite row and column index sets `I` and `J`,
`dim (indepLogLinearSubspace I J) = |I| + |J| - 1`. -/
theorem finrank_indepLogLinearSubspace (I J : Type*) [Fintype I] [Fintype J]
    [Nonempty I] [Nonempty J] :
    Module.finrank ℝ (indepLogLinearSubspace I J) = Fintype.card I + Fintype.card J - 1 := by
  classical
  let i₀ : I := Classical.arbitrary I
  let j₀ : J := Classical.arbitrary J
  let v₀ : (I → ℝ) × (J → ℝ) := (fun _ ↦ 1, fun _ ↦ -1)
  have hv₀_ne : v₀ ≠ 0 := by
    intro h
    have h1 := congrFun (congrArg Prod.fst h) i₀
    norm_num [v₀] at h1
  have hker : LinearMap.ker (indepAdditiveMap I J) = Submodule.span ℝ {v₀} := by
    ext ⟨α, β⟩
    rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
    constructor
    · intro h
      have hij (i : I) (j : J) : α i + β j = 0 := by
        have := congrArg (fun u : EuclideanSpace ℝ (I × J) ↦ u (i, j)) h
        simpa [indepAdditiveMap] using this
      refine ⟨α i₀, Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)⟩
      · have h1 := hij i j₀
        have h2 := hij i₀ j₀
        change α i₀ * 1 = α i
        linarith
      · have h1 := hij i₀ j
        change α i₀ * (-1) = β j
        linarith
    · rintro ⟨c, hc⟩
      have hfst := congrArg Prod.fst hc
      have hsnd := congrArg Prod.snd hc
      ext ⟨i, j⟩
      have hi : c * 1 = α i := congrFun hfst i
      have hj : c * (-1) = β j := congrFun hsnd j
      change α i + β j = 0
      linarith
  have hker_dim : Module.finrank ℝ (LinearMap.ker (indepAdditiveMap I J)) = 1 := by
    rw [hker, finrank_span_singleton hv₀_ne]
  have hrk := LinearMap.finrank_range_add_finrank_ker (indepAdditiveMap I J)
  have hdom :
      Module.finrank ℝ ((I → ℝ) × (J → ℝ)) = Fintype.card I + Fintype.card J := by
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card]
  have hrg :
      Module.finrank ℝ (indepLogLinearSubspace I J) =
        Module.finrank ℝ (LinearMap.range (indepAdditiveMap I J)) := rfl
  rw [hrg]
  rw [hker_dim, hdom] at hrk
  omega

/-- **Independence Degrees of Freedom**:
`|I × J| - dim (indepLogLinearSubspace I J) = (|I| - 1)(|J| - 1)`. -/
theorem card_sub_finrank_indepLogLinearSubspace (I J : Type*) [Fintype I] [Fintype J]
    [Nonempty I] [Nonempty J] :
    Fintype.card (I × J) - Module.finrank ℝ (indepLogLinearSubspace I J) =
      (Fintype.card I - 1) * (Fintype.card J - 1) := by
  rw [Fintype.card_prod, finrank_indepLogLinearSubspace]
  have hI : 1 ≤ Fintype.card I := Fintype.card_pos
  have hJ : 1 ≤ Fintype.card J := Fintype.card_pos
  obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le' hI
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le' hJ
  have h1 : (a + 1) * (b + 1) = a * b + (a + b + 1) := by ring
  have h2 : a + 1 + (b + 1) - 1 = a + b + 1 := by omega
  have h3 : a + 1 - 1 = a := by omega
  have h4 : b + 1 - 1 = b := by omega
  rw [ha, hb, h1, h2, h3, h4, Nat.add_sub_cancel]

/-- The empirical cell-proportion vector `p̂ₙ = n⁻¹ • ∑_{k < n} Y_k` in
`EuclideanSpace ℝ (I × J)` for one-hot multinomial draws
`Y : ℕ → Ω → EuclideanSpace ℝ (I × J)`. -/
noncomputable def pHatVecIJ {I J Ω : Type*} [Fintype I] [Fintype J]
    (Y : ℕ → Ω → EuclideanSpace ℝ (I × J)) (n : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (I × J) :=
  (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, Y k ω

/-- The `I × J` empirical proportion table induced by `pHatVecIJ`. -/
noncomputable def pHatTableIJ {I J Ω : Type*} [Fintype I] [Fintype J]
    (Y : ℕ → Ω → EuclideanSpace ℝ (I × J)) (n : ℕ) (ω : Ω) (i : I) (j : J) : ℝ :=
  pHatVecIJ Y n ω (i, j)

/-- The `I × J` probability table induced by a `StdSimplex NNReal (I × J)`. -/
def simplexToTableIJ {I J : Type*} (p : StdSimplex NNReal (I × J)) (i : I) (j : J) : ℝ :=
  (p.weights (i, j) : ℝ)

/-- The empirical independence fit `p̃ₙ(i, j) = R̂ᵢ Ĉⱼ` in `EuclideanSpace ℝ (I × J)`.
When `n ≥ 1` and cell proportions sum to `1`, this coincides with
`expectedCount (pHatTableIJ Y n ω) i j`. -/
noncomputable def pTildeIndep {I J Ω : Type*} [Fintype I] [Fintype J]
    (Y : ℕ → Ω → EuclideanSpace ℝ (I × J)) (n : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (I × J) :=
  (EuclideanSpace.equiv (I × J) ℝ).symm fun ij ↦
    rowSum (pHatTableIJ Y n ω) ij.fst * colSum (pHatTableIJ Y n ω) ij.snd

/-- Any strictly positive `I × J` table `T` with total `1` that factors as
`T i j = rowSum T i * colSum T j` satisfies `Ch19.IsLogLinearProb (indepLogLinearSubspace I J)`. -/
theorem isLogLinearProb_indep_of_table {I J : Type*} [Fintype I] [Fintype J]
    {T : I → J → ℝ} (hT_pos : ∀ i j, 0 < T i j) (hT_sum : tableTotal T = 1)
    (hT_ind : ∀ i j, T i j = rowSum T i * colSum T j) :
    Ch19.IsLogLinearProb (indepLogLinearSubspace I J)
      ((EuclideanSpace.equiv (I × J) ℝ).symm fun ij ↦ T ij.fst ij.snd) := by
  have hI : Nonempty I := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h0 : tableTotal T = 0 := by simp [tableTotal]
    linarith
  have hJ : Nonempty J := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h0 : tableTotal T = 0 := by simp [tableTotal]
    linarith
  have hrow_pos (i : I) : 0 < rowSum T i :=
    Finset.sum_pos (fun j _ ↦ hT_pos i j) Finset.univ_nonempty
  have hcol_pos (j : J) : 0 < colSum T j :=
    Finset.sum_pos (fun i _ ↦ hT_pos i j) Finset.univ_nonempty
  refine ⟨fun ⟨i, j⟩ ↦ hT_pos i j, ?_, ?_⟩
  · change ∑ ij : I × J, T ij.fst ij.snd = 1
    rw [Fintype.sum_prod_type]
    exact hT_sum
  · rw [mem_indepLogLinearSubspace_iff]
    refine ⟨fun i ↦ Real.log (rowSum T i), fun j ↦ Real.log (colSum T j), fun i j ↦ ?_⟩
    change Real.log (T i j) = Real.log (rowSum T i) + Real.log (colSum T j)
    rw [hT_ind i j, Real.log_mul (hrow_pos i).ne' (hcol_pos j).ne']

/-- A strictly positive `I × J` probability table `p` satisfying row–column independence belongs
to `Ch19.IsLogLinearProb (indepLogLinearSubspace I J)`. -/
theorem isLogLinearProb_indep_of_pos {I J : Type*} [Fintype I] [Fintype J]
    (p : StdSimplex NNReal (I × J)) (hp : ∀ ij, 0 < (p.weights ij : ℝ))
    (hindep_tbl : ∀ i j,
      simplexToTableIJ p i j = rowSum (simplexToTableIJ p) i * colSum (simplexToTableIJ p) j) :
    Ch19.IsLogLinearProb (indepLogLinearSubspace I J)
      ((EuclideanSpace.equiv (I × J) ℝ).symm fun ij ↦ (p.weights ij : ℝ)) := by
  have htot : tableTotal (simplexToTableIJ p) = 1 := by
    change ∑ i : I, ∑ j : J, (fun ij : I × J ↦ (p.weights ij : ℝ)) (i, j) = 1
    exact (Fintype.sum_prod_type fun ij : I × J ↦ (p.weights ij : ℝ)).symm.trans
      (by exact_mod_cast p.total_of_fintype)
  exact isLogLinearProb_indep_of_table (fun i j ↦ hp (i, j)) htot hindep_tbl

private lemma isLogLinearProb_indepFit_of_pos {I J : Type*} [Fintype I] [Fintype J]
    {T : I → J → ℝ} (hT_pos : ∀ i j, 0 < T i j) (hT_sum : tableTotal T = 1) :
    let Q : I → J → ℝ := fun i j ↦ rowSum T i * colSum T j
    Ch19.IsLogLinearProb (indepLogLinearSubspace I J)
      ((EuclideanSpace.equiv (I × J) ℝ).symm fun ij ↦ Q ij.fst ij.snd) := by
  intro Q
  have hI : Nonempty I := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h0 : tableTotal T = 0 := by simp [tableTotal]
    linarith
  have hJ : Nonempty J := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h0 : tableTotal T = 0 := by simp [tableTotal]
    linarith
  have hrow_pos (i : I) : 0 < rowSum T i :=
    Finset.sum_pos (fun j _ ↦ hT_pos i j) Finset.univ_nonempty
  have hcol_pos (j : J) : 0 < colSum T j :=
    Finset.sum_pos (fun i _ ↦ hT_pos i j) Finset.univ_nonempty
  have hsum_row : ∑ i : I, rowSum T i = 1 := hT_sum
  have hsum_col : ∑ j : J, colSum T j = 1 := by
    simpa [colSum, tableTotal] using Finset.sum_comm.trans hT_sum
  have hQ_pos (i : I) (j : J) : 0 < Q i j := mul_pos (hrow_pos i) (hcol_pos j)
  have hQ_row (i : I) : rowSum Q i = rowSum T i := by
    simp only [rowSum, Q, ← Finset.mul_sum, hsum_col, mul_one]
  have hQ_col (j : J) : colSum Q j = colSum T j := by
    simp only [colSum, Q, ← Finset.sum_mul, hsum_row, one_mul]
  have hQ_sum : tableTotal Q = 1 := by
    simp only [tableTotal, Q, ← Finset.mul_sum, hsum_col, mul_one]
    exact hsum_row
  have hQ_ind (i : I) (j : J) : Q i j = rowSum Q i * colSum Q j := by
    rw [hQ_row i, hQ_col j]
  exact isLogLinearProb_indep_of_table hQ_pos hQ_sum hQ_ind

private lemma birch_orthogonality_indepFit {I J : Type*} [Fintype I] [Fintype J]
    {T : I → J → ℝ} (hT_sum : tableTotal T = 1) :
    let tVec : EuclideanSpace ℝ (I × J) :=
      (EuclideanSpace.equiv (I × J) ℝ).symm fun ij ↦ T ij.fst ij.snd
    let qVec : EuclideanSpace ℝ (I × J) :=
      (EuclideanSpace.equiv (I × J) ℝ).symm fun ij ↦ rowSum T ij.fst * colSum T ij.snd
    ∀ v ∈ indepLogLinearSubspace I J, ∑ ij : I × J, (tVec ij - qVec ij) * v ij = 0 := by
  intro tVec qVec v hv
  rw [mem_indepLogLinearSubspace_iff] at hv
  obtain ⟨α, β, hαβ⟩ := hv
  have hsum_row : ∑ i : I, rowSum T i = 1 := hT_sum
  have hsum_col : ∑ j : J, colSum T j = 1 := by
    simpa [colSum, tableTotal] using Finset.sum_comm.trans hT_sum
  rw [Fintype.sum_prod_type]
  have hterm (i : I) (j : J) :
      (tVec (i, j) - qVec (i, j)) * v (i, j) =
        α i * (T i j - rowSum T i * colSum T j) +
          β j * (T i j - rowSum T i * colSum T j) := by
    have ht : tVec (i, j) = T i j := rfl
    have hq : qVec (i, j) = rowSum T i * colSum T j := rfl
    rw [ht, hq, hαβ i j]
    ring
  simp_rw [hterm, Finset.sum_add_distrib]
  have h1 : ∑ i : I, ∑ j : J, α i * (T i j - rowSum T i * colSum T j) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_col, mul_one]
    change α i * (rowSum T i - rowSum T i) = 0
    rw [sub_self, mul_zero]
  have h2 : ∑ i : I, ∑ j : J, β j * (T i j - rowSum T i * colSum T j) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_row, one_mul]
    change β j * (colSum T j - colSum T j) = 0
    rw [sub_self, mul_zero]
  rw [h1, h2, add_zero]

private noncomputable def indepFitMap (I J : Type*) [Fintype I] [Fintype J] :
    EuclideanSpace ℝ (I × J) → EuclideanSpace ℝ (I × J) :=
  fun x ↦ (EuclideanSpace.equiv (I × J) ℝ).symm fun ij ↦
    (∑ b : J, x (ij.fst, b)) * (∑ a : I, x (a, ij.snd))

private lemma continuous_indepFitMap (I J : Type*) [Fintype I] [Fintype J] :
    Continuous (indepFitMap I J) := by
  refine (EuclideanSpace.equiv (I × J) ℝ).symm.continuous.comp (continuous_pi fun ij ↦ ?_)
  have h1 : Continuous fun x : EuclideanSpace ℝ (I × J) ↦
      ∑ b : J, x (ij.fst, b) := by fun_prop
  have h2 : Continuous fun x : EuclideanSpace ℝ (I × J) ↦
      ∑ a : I, x (a, ij.snd) := by fun_prop
  exact h1.mul h2

private lemma aemeasurable_pHatVecIJ {I J Ω : Type*} [Fintype I] [Fintype J]
    [MeasurableSpace Ω] {μ : Measure Ω}
    {Y : ℕ → Ω → EuclideanSpace ℝ (I × J)} (hY : ∀ i, AEMeasurable (Y i) μ) (n : ℕ) :
    AEMeasurable (pHatVecIJ Y n) μ := by
  unfold pHatVecIJ
  exact (Finset.aemeasurable_fun_sum _ fun k _ ↦ hY k).const_smul ((n : ℝ)⁻¹)

private lemma tendstoInMeasure_pHatVecIJ {I J Ω : Type*} [Fintype I] [Fintype J]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (p : StdSimplex NNReal (I × J))
    {Y : ℕ → Ω → EuclideanSpace ℝ (I × J)} (hindep : iIndepFun Y μ)
    (hY : ∀ i, HasLaw (Y i)
      ((TauCeti.Probability.multinomialMeasure 1 p).map
        TauCeti.Probability.multinomialToEuclidean) μ) :
    let pVec : EuclideanSpace ℝ (I × J) :=
      (EuclideanSpace.equiv (I × J) ℝ).symm fun ij ↦ (p.weights ij : ℝ)
    TendstoInMeasure μ (fun n ω ↦ pHatVecIJ Y n ω - pVec) atTop 0 := by
  classical
  intro pVec
  let covMat : Matrix (I × J) (I × J) ℝ :=
    Matrix.diagonal (fun ij ↦ (p.weights ij : ℝ)) -
      Matrix.vecMulVec (fun ij ↦ (p.weights ij : ℝ)) fun ij ↦ (p.weights ij : ℝ)
  have hmem0 : MemLp (Y 0) 2 μ := by
    have hm := TauCeti.Probability.memLp_id_map_multinomialToEuclidean_multinomialMeasure 1 p
    rw [← (hY 0).map_eq] at hm
    exact (memLp_map_measure_iff hm.aestronglyMeasurable (hY 0).aemeasurable).mp hm
  have hident : ∀ i, IdentDistrib (Y i) (Y 0) μ μ := fun i ↦
    ⟨(hY i).aemeasurable, (hY 0).aemeasurable, by rw [(hY i).map_eq, (hY 0).map_eq]⟩
  have hmean0 : μ[Y 0] = pVec := by
    rw [(hY 0).integral_eq,
      TauCeti.Probability.integral_id_map_multinomialToEuclidean_multinomialMeasure 1 p]
    simp [pVec]
  have hcov0 : TauCeti.covMatrix (μ.map (Y 0)) = covMat := by
    rw [(hY 0).map_eq,
      TauCeti.Probability.covMatrix_map_multinomialToEuclidean_multinomialMeasure 1 p]
    ext ij₁ ij₂
    simp [covMat, Matrix.diagonal_apply]
  let _ : IsProbabilityMeasure (multivariateGaussian (0 : EuclideanSpace ℝ (I × J)) covMat) :=
    inferInstance
  have hZ : HasLaw (id : EuclideanSpace ℝ (I × J) → EuclideanSpace ℝ (I × J))
      (multivariateGaussian 0 (TauCeti.covMatrix (μ.map (Y 0))))
      (multivariateGaussian 0 covMat) := by
    rw [hcov0]
    exact ⟨aemeasurable_id, Measure.map_id⟩
  have hclt := Ch05.multivariate_central_limit_theorem hmem0 hindep hident hZ
  rw [hmean0] at hclt
  have hBigO : IsBigOP μ
      (fun (n : ℕ) ω ↦ √(n : ℝ) • (pHatVecIJ Y n ω - pVec)) atTop (fun _ ↦ 1) :=
    IsBigOP.of_tendstoInDistribution hclt
  have hsmul := hBigO.smul_tendsto_zero (tendsto_inv_atTop_zero.comp
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
  have h_little : IsLittleOP μ (fun n ω ↦ pHatVecIJ Y n ω - pVec) atTop (fun _ ↦ 1) := by
    intro δ hδ
    refine (hsmul δ hδ).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hsq : √(n : ℝ) ≠ 0 :=
      Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn))
    congr 1
    ext ω
    simp [inv_smul_smul₀ hsq]
  exact isLittleOP_one_iff_tendstoInMeasure.mp h_little

private lemma ae_multinomial_simplex_coords_IJ {I J Ω : Type*} [Fintype I] [Fintype J]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (p : StdSimplex NNReal (I × J))
    {Y : ℕ → Ω → EuclideanSpace ℝ (I × J)}
    (hY : ∀ i, HasLaw (Y i)
      ((TauCeti.Probability.multinomialMeasure 1 p).map
        TauCeti.Probability.multinomialToEuclidean) μ) :
    ∀ᵐ ω ∂μ, ∀ k : ℕ,
      (∀ ij : I × J, 0 ≤ Y k ω ij) ∧ ∑ ij : I × J, Y k ω ij = 1 := by
  classical
  rw [ae_all_iff]
  intro i
  let T : Set (EuclideanSpace ℝ (I × J)) :=
    (⋂ ij : I × J, {z : EuclideanSpace ℝ (I × J) | 0 ≤ z ij}) ∩
      {z : EuclideanSpace ℝ (I × J) | ∑ ij : I × J, z ij = 1}
  have hT_meas : MeasurableSet T := by
    refine (MeasurableSet.iInter fun ij ↦ ?_).inter ?_
    · exact measurableSet_le measurable_const
        (by fun_prop : Measurable fun z : EuclideanSpace ℝ (I × J) ↦ z ij)
    · exact (Finset.measurable_sum Finset.univ fun ij _ ↦
          (by fun_prop : Measurable fun z : EuclideanSpace ℝ (I × J) ↦ z ij))
        (measurableSet_singleton 1)
  have hsupp : ∀ᵐ z ∂((TauCeti.Probability.multinomialMeasure 1 p).map
      TauCeti.Probability.multinomialToEuclidean), z ∈ T := by
    rw [ae_iff]
    change ((TauCeti.Probability.multinomialMeasure 1 p).map
      TauCeti.Probability.multinomialToEuclidean) Tᶜ = 0
    rw [Measure.map_apply TauCeti.Probability.measurable_multinomialToEuclidean hT_meas.compl]
    have hsub : TauCeti.Probability.multinomialToEuclidean ⁻¹' Tᶜ ⊆
        {k : I × J → ℕ | ∑ ij : I × J, k ij = 1}ᶜ := by
      intro k hk
      dsimp only [T] at hk
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_ofPred_eq] at hk ⊢
      intro hsum
      apply hk
      refine ⟨fun ij ↦ ?_, ?_⟩
      · rw [TauCeti.Probability.multinomialToEuclidean_apply]
        exact Nat.cast_nonneg _
      · simpa only [TauCeti.Probability.multinomialToEuclidean_apply] using
          (by exact_mod_cast hsum : ∑ ij : I × J, (k ij : ℝ) = 1)
    have hcompl :
        TauCeti.Probability.multinomialMeasure 1 p
          {k : I × J → ℕ | ∑ ij : I × J, k ij = 1}ᶜ = 0 := by
      have hm : MeasurableSet {k : I × J → ℕ | ∑ ij : I × J, k ij = 1} :=
        (Finset.measurable_sum Finset.univ fun ij _ ↦ measurable_pi_apply ij)
          (measurableSet_singleton 1)
      let _ := TauCeti.Probability.isProbabilityMeasure_multinomialMeasure 1 p
      rw [measure_compl hm (measure_ne_top _ _), TauCeti.Probability.multinomialMeasure_sum_eq]
      simp
    exact measure_mono_null hsub hcompl
  rw [ae_iff]
  have hset :
      {ω | ¬ ((∀ ij : I × J, 0 ≤ Y i ω ij) ∧ ∑ ij : I × J, Y i ω ij = 1)} =
        Y i ⁻¹' Tᶜ := by
    ext ω
    dsimp only [T]
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred_eq]
  rw [hset, ← Measure.map_apply_of_aemeasurable (hY i).aemeasurable hT_meas.compl, (hY i).map_eq]
  exact ae_iff.1 hsupp

private lemma measurable_pearsonChiSq_table (I J : Type*) [Fintype I] [Fintype J] :
    Measurable fun x : EuclideanSpace ℝ (I × J) ↦ pearsonChiSq fun i j ↦ x (i, j) := by
  have hc (ij : I × J) : Measurable fun x : EuclideanSpace ℝ (I × J) ↦ x ij :=
    (PiLp.continuous_apply 2 (fun _ : I × J ↦ ℝ) ij).measurable
  have hrow (i : I) : Measurable fun x : EuclideanSpace ℝ (I × J) ↦
      rowSum (fun a b ↦ x (a, b)) i :=
    Finset.measurable_sum Finset.univ fun j _ ↦ hc (i, j)
  have hcol (j : J) : Measurable fun x : EuclideanSpace ℝ (I × J) ↦
      colSum (fun a b ↦ x (a, b)) j :=
    Finset.measurable_sum Finset.univ fun i _ ↦ hc (i, j)
  have htot : Measurable fun x : EuclideanSpace ℝ (I × J) ↦
      tableTotal (fun a b ↦ x (a, b)) :=
    Finset.measurable_sum Finset.univ fun i _ ↦ hrow i
  have hE (i : I) (j : J) : Measurable fun x : EuclideanSpace ℝ (I × J) ↦
      expectedCount (fun a b ↦ x (a, b)) i j :=
    ((hrow i).mul (hcol j)).div htot
  refine Finset.measurable_sum Finset.univ fun i _ ↦
    Finset.measurable_sum Finset.univ fun j _ ↦ ?_
  exact (((hc (i, j)).sub (hE i j)).pow_const 2).div (hE i j)

private lemma measurable_lrtStatistic_table (I J : Type*) [Fintype I] [Fintype J] :
    Measurable fun x : EuclideanSpace ℝ (I × J) ↦ lrtStatistic fun i j ↦ x (i, j) := by
  have hc (ij : I × J) : Measurable fun x : EuclideanSpace ℝ (I × J) ↦ x ij :=
    (PiLp.continuous_apply 2 (fun _ : I × J ↦ ℝ) ij).measurable
  have hrow (i : I) : Measurable fun x : EuclideanSpace ℝ (I × J) ↦
      rowSum (fun a b ↦ x (a, b)) i :=
    Finset.measurable_sum Finset.univ fun j _ ↦ hc (i, j)
  have hcol (j : J) : Measurable fun x : EuclideanSpace ℝ (I × J) ↦
      colSum (fun a b ↦ x (a, b)) j :=
    Finset.measurable_sum Finset.univ fun i _ ↦ hc (i, j)
  have htot : Measurable fun x : EuclideanSpace ℝ (I × J) ↦
      tableTotal (fun a b ↦ x (a, b)) :=
    Finset.measurable_sum Finset.univ fun i _ ↦ hrow i
  have hE (i : I) (j : J) : Measurable fun x : EuclideanSpace ℝ (I × J) ↦
      expectedCount (fun a b ↦ x (a, b)) i j :=
    ((hrow i).mul (hcol j)).div htot
  refine Measurable.const_mul (Finset.measurable_sum Finset.univ fun i _ ↦
    Finset.measurable_sum Finset.univ fun j _ ↦ ?_) 2
  exact (hc (i, j)).mul (Real.measurable_log.comp ((hc (i, j)).div (hE i j)))

private lemma pearson_and_lrt_submodel_setup {I J Ω Ω' : Type*}
    [Fintype I] [Fintype J] [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {μ' : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (p : StdSimplex NNReal (I × J)) (hp : ∀ ij, 0 < (p.weights ij : ℝ))
    (hindep_tbl : ∀ i j,
      simplexToTableIJ p i j = rowSum (simplexToTableIJ p) i * colSum (simplexToTableIJ p) j)
    {Y : ℕ → Ω → EuclideanSpace ℝ (I × J)}
    (hindep : iIndepFun Y μ)
    (hY : ∀ i, HasLaw (Y i)
      ((TauCeti.Probability.multinomialMeasure 1 p).map
        TauCeti.Probability.multinomialToEuclidean) μ) :
    let pVec : EuclideanSpace ℝ (I × J) :=
      (EuclideanSpace.equiv (I × J) ℝ).symm fun ij ↦ (p.weights ij : ℝ)
    (∀ n, AEMeasurable (pTildeIndep Y n) μ) ∧
      TendstoInMeasure μ (fun n ω ↦ ‖pTildeIndep Y n ω - pVec‖) atTop 0 ∧
      Tendsto
        (fun n ↦ μ {ω |
          ¬ Ch19.IsLogLinearProb (indepLogLinearSubspace I J) (pTildeIndep Y n ω)})
        atTop (𝓝 0) ∧
      Tendsto (fun (n : ℕ) ↦ μ {ω | ¬ ∀ v ∈ indepLogLinearSubspace I J,
        ∑ ij : I × J, (((n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, Y k ω) ij -
          pTildeIndep Y n ω ij) * v ij = 0})
        atTop (𝓝 0) := by
  intro pVec
  have hpHat_meas : ∀ n, AEMeasurable (pHatVecIJ Y n) μ :=
    aemeasurable_pHatVecIJ fun i ↦ (hY i).aemeasurable
  have hpTilde_meas : ∀ n, AEMeasurable (pTildeIndep Y n) μ := fun n ↦
    (continuous_indepFitMap I J).measurable.comp_aemeasurable (hpHat_meas n)
  have hpHat_tends := tendstoInMeasure_pHatVecIJ p hindep hY
  have hfit_pVec : indepFitMap I J pVec = pVec := by
    ext ⟨i, j⟩
    change rowSum (simplexToTableIJ p) i * colSum (simplexToTableIJ p) j = simplexToTableIJ p i j
    exact (hindep_tbl i j).symm
  have hpTilde_cons :
      TendstoInMeasure μ (fun n ω ↦ ‖pTildeIndep Y n ω - pVec‖) atTop 0 := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    obtain ⟨η, hη, hη_cont⟩ :=
      Metric.continuousAt_iff.mp (continuous_indepFitMap I J).continuousAt ε hε
    rw [hfit_pVec] at hη_cont
    have hp_lim := tendstoInMeasure_iff_norm.mp hpHat_tends η hη
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hp_lim
      (fun _ ↦ bot_le) fun n ↦ measure_mono fun ω hω ↦ ?_
    simp only [Set.mem_ofPred_eq, Pi.zero_apply, sub_zero, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _)] at hω ⊢
    by_contra! hlt
    have hdist : dist (indepFitMap I J (pHatVecIJ Y n ω)) pVec < ε := hη_cont hlt
    rw [dist_eq_norm] at hdist
    have hpt : pTildeIndep Y n ω = indepFitMap I J (pHatVecIJ Y n ω) := rfl
    rw [hpt] at hω
    linarith
  have hae := ae_multinomial_simplex_coords_IJ p hY
  let B_ae : Set Ω :=
    {ω | ¬ ∀ k : ℕ, (∀ ij : I × J, 0 ≤ Y k ω ij) ∧ ∑ ij : I × J, Y k ω ij = 1}
  have hB_ae_null : μ B_ae = 0 := ae_iff.1 hae
  have htable_sum_one (n : ℕ) (hn : 1 ≤ n) (ω : Ω) (hω : ω ∉ B_ae) :
      tableTotal (pHatTableIJ Y n ω) = 1 := by
    simp only [Set.mem_ofPred_eq, not_not, B_ae] at hω
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
    change ∑ i : I, ∑ j : J, pHatVecIJ Y n ω (i, j) = 1
    rw [← Fintype.sum_prod_type (f := fun ij : I × J ↦ pHatVecIJ Y n ω ij)]
    simp only [pHatVecIJ, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hinner : ∑ k ∈ Finset.range n, ∑ ij : I × J, Y k ω ij = (n : ℝ) := by
      have : ∑ k ∈ Finset.range n, ∑ ij : I × J, Y k ω ij =
          ∑ _k ∈ Finset.range n, (1 : ℝ) :=
        Finset.sum_congr rfl fun k _ ↦ (hω k).right
      rw [this, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [hinner, inv_mul_cancel₀ hn_pos.ne']
  have hne : (Finset.univ : Finset (I × J)).Nonempty :=
    Finset.univ_nonempty_iff.2 p.nonempty
  let m : ℝ := Finset.univ.inf' hne fun ij ↦ (p.weights ij : ℝ)
  have hm_pos : 0 < m := (Finset.lt_inf'_iff _).2 fun ij _ ↦ hp ij
  have hm_le (ij : I × J) : m ≤ (p.weights ij : ℝ) := Finset.inf'_le _ (Finset.mem_univ ij)
  have hpTilde_inModel :
      Tendsto
        (fun n ↦ μ {ω |
          ¬ Ch19.IsLogLinearProb (indepLogLinearSubspace I J) (pTildeIndep Y n ω)})
        atTop (𝓝 0) := by
    have hp_lim :
        Tendsto (fun n ↦ μ {ω | m ≤ ‖pHatVecIJ Y n ω - pVec‖}) atTop (𝓝 0) := by
      simpa only [Pi.zero_apply, sub_zero] using tendstoInMeasure_iff_norm.mp hpHat_tends m hm_pos
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hp_lim
      (Eventually.of_forall fun _ ↦ bot_le) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hsub :
        {ω | ¬ Ch19.IsLogLinearProb (indepLogLinearSubspace I J) (pTildeIndep Y n ω)} ⊆
          B_ae ∪ {ω | m ≤ ‖pHatVecIJ Y n ω - pVec‖} := by
      intro ω hω
      simp only [Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
      by_contra hnot
      push Not at hnot
      have hpos_tbl : ∀ i j, 0 < pHatTableIJ Y n ω i j := by
        intro i j
        change 0 < pHatVecIJ Y n ω (i, j)
        have h1 : |pHatVecIJ Y n ω (i, j) - pVec (i, j)| ≤ ‖pHatVecIJ Y n ω - pVec‖ :=
          PiLp.norm_apply_le (pHatVecIJ Y n ω - pVec) (i, j)
        have h2 : pVec (i, j) = (p.weights (i, j) : ℝ) := rfl
        have hlt : |pHatVecIJ Y n ω (i, j) - pVec (i, j)| < m := h1.trans_lt hnot.right
        have h3 := hm_le (i, j)
        linarith [(abs_lt.1 hlt).left]
      exact hω (isLogLinearProb_indepFit_of_pos hpos_tbl (htable_sum_one n hn ω hnot.left))
    calc μ {ω | ¬ Ch19.IsLogLinearProb (indepLogLinearSubspace I J) (pTildeIndep Y n ω)}
        ≤ μ (B_ae ∪ {ω | m ≤ ‖pHatVecIJ Y n ω - pVec‖}) := measure_mono hsub
      _ ≤ μ B_ae + μ {ω | m ≤ ‖pHatVecIJ Y n ω - pVec‖} := measure_union_le _ _
      _ = μ {ω | m ≤ ‖pHatVecIJ Y n ω - pVec‖} := by rw [hB_ae_null, zero_add]
  have hpTilde_birch : Tendsto (fun (n : ℕ) ↦ μ {ω | ¬ ∀ v ∈ indepLogLinearSubspace I J,
      ∑ ij : I × J, (((n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, Y k ω) ij -
        pTildeIndep Y n ω ij) * v ij = 0})
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_const_nhds
      (Eventually.of_forall fun _ ↦ bot_le) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hsub : {ω | ¬ ∀ v ∈ indepLogLinearSubspace I J, ∑ ij : I × J,
          (((n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, Y k ω) ij -
            pTildeIndep Y n ω ij) * v ij = 0} ⊆ B_ae := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      by_contra hnot
      exact hω (birch_orthogonality_indepFit (htable_sum_one n hn ω hnot))
    exact (measure_mono hsub).trans hB_ae_null.le
  exact ⟨hpTilde_meas, hpTilde_cons, hpTilde_inModel, hpTilde_birch⟩

/-- **Asymptotic `χ²_{(I-1)(J-1)}` Distribution of Pearson's `χ²` in an `I × J` Table**
(Wasserman, Theorem 15.9):
for i.i.d. one-hot multinomial draws `Y₀, Y₁, … ~ Multinomial(1, p)` from a strictly positive
`I × J` probability distribution `p` satisfying row–column independence, the empirical Pearson
statistic `n * pearsonChiSq (pHatTableIJ Y n)` converges in distribution to `χ²_{(I-1)(J-1)}`. -/
theorem pearsonChiSq_IJ_asymptotically_chiSq {I J Ω Ω' : Type*}
    [Fintype I] [Fintype J] [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {μ' : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (p : StdSimplex NNReal (I × J)) (hp : ∀ ij, 0 < (p.weights ij : ℝ))
    (hindep_tbl : ∀ i j,
      simplexToTableIJ p i j = rowSum (simplexToTableIJ p) i * colSum (simplexToTableIJ p) j)
    {Y : ℕ → Ω → EuclideanSpace ℝ (I × J)} {W : Ω' → ℝ}
    (hindep : iIndepFun Y μ)
    (hY : ∀ i, HasLaw (Y i)
      ((TauCeti.Probability.multinomialMeasure 1 p).map
        TauCeti.Probability.multinomialToEuclidean) μ)
    (hW : HasLaw W
      (TauCeti.Probability.chiSquaredMeasure
        (((Fintype.card I - 1) * (Fintype.card J - 1) : ℕ) : ℝ)) μ') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ (n : ℝ) * pearsonChiSq (pHatTableIJ Y n ω))
      atTop W (fun _ ↦ μ) μ' := by
  have : Nonempty (I × J) := p.nonempty
  have : Nonempty I := ⟨(Classical.arbitrary (I × J)).fst⟩
  have : Nonempty J := ⟨(Classical.arbitrary (I × J)).snd⟩
  have hp_pos : ∀ ij, 0 < p.weights ij := fun ij ↦ NNReal.coe_pos.1 (hp ij)
  have hW_df : HasLaw W (TauCeti.Probability.chiSquaredMeasure
      ((Fintype.card (I × J) -
        Module.finrank ℝ (indepLogLinearSubspace I J) : ℕ) : ℝ)) μ' := by
    rwa [card_sub_finrank_indepLogLinearSubspace I J]
  obtain ⟨hpTilde_meas, hpTilde_cons, hpTilde_inModel, hpTilde_birch⟩ :=
    pearson_and_lrt_submodel_setup (μ' := μ') p hp hindep_tbl hindep hY
  have hX2_dist := Ch19.pearson_submodel_tendstoInDistribution p hp_pos
    (allOnesVec_mem_indepLogLinearSubspace I J) (isLogLinearProb_indep_of_pos p hp hindep_tbl)
    hindep hY hpTilde_meas hpTilde_cons hpTilde_inModel hpTilde_birch hW_df
  have hae := ae_multinomial_simplex_coords_IJ p hY
  refine hX2_dist.congr (fun (n : ℕ) ↦ ?_) EventuallyEq.rfl
  filter_upwards [hae] with ω hω
  by_cases hn : n = 0
  · subst hn
    simp
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  have htot : tableTotal (pHatTableIJ Y n ω) = 1 := by
    change ∑ i : I, ∑ j : J, pHatVecIJ Y n ω (i, j) = 1
    rw [← Fintype.sum_prod_type (f := fun ij : I × J ↦ pHatVecIJ Y n ω ij)]
    simp only [pHatVecIJ, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hinner : ∑ k ∈ Finset.range n, ∑ ij : I × J, Y k ω ij = (n : ℝ) := by
      have : ∑ k ∈ Finset.range n, ∑ ij : I × J, Y k ω ij =
          ∑ _k ∈ Finset.range n, (1 : ℝ) :=
        Finset.sum_congr rfl fun k _ ↦ (hω k).right
      rw [this, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [hinner, inv_mul_cancel₀ hn_pos.ne']
  have hE (i : I) (j : J) :
      expectedCount (pHatTableIJ Y n ω) i j = pTildeIndep Y n ω (i, j) := by
    change rowSum (pHatTableIJ Y n ω) i * colSum (pHatTableIJ Y n ω) j /
      tableTotal (pHatTableIJ Y n ω) =
      rowSum (pHatTableIJ Y n ω) i * colSum (pHatTableIJ Y n ω) j
    rw [htot, div_one]
  congr 1
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hE i j]
  rfl

/-- **Asymptotic `χ²_{(I-1)(J-1)}` Distribution of Likelihood Ratio `G²` in an `I × J` Table**
(Wasserman, Theorem 15.9):
for i.i.d. one-hot multinomial draws `Y₀, Y₁, … ~ Multinomial(1, p)` from a strictly positive
`I × J` probability distribution `p` satisfying row–column independence, the empirical
likelihood-ratio statistic `n * lrtStatistic (pHatTableIJ Y n)` converges in distribution to
`χ²_{(I-1)(J-1)}`. -/
theorem lrtStatistic_IJ_asymptotically_chiSq {I J Ω Ω' : Type*}
    [Fintype I] [Fintype J] [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {μ' : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (p : StdSimplex NNReal (I × J)) (hp : ∀ ij, 0 < (p.weights ij : ℝ))
    (hindep_tbl : ∀ i j,
      simplexToTableIJ p i j = rowSum (simplexToTableIJ p) i * colSum (simplexToTableIJ p) j)
    {Y : ℕ → Ω → EuclideanSpace ℝ (I × J)} {W : Ω' → ℝ}
    (hindep : iIndepFun Y μ)
    (hY : ∀ i, HasLaw (Y i)
      ((TauCeti.Probability.multinomialMeasure 1 p).map
        TauCeti.Probability.multinomialToEuclidean) μ)
    (hW : HasLaw W
      (TauCeti.Probability.chiSquaredMeasure
        (((Fintype.card I - 1) * (Fintype.card J - 1) : ℕ) : ℝ)) μ') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ (n : ℝ) * lrtStatistic (pHatTableIJ Y n ω))
      atTop W (fun _ ↦ μ) μ' := by
  classical
  have : Nonempty (I × J) := p.nonempty
  have : Nonempty I := ⟨(Classical.arbitrary (I × J)).fst⟩
  have : Nonempty J := ⟨(Classical.arbitrary (I × J)).snd⟩
  have hp_pos : ∀ ij, 0 < p.weights ij := fun ij ↦ NNReal.coe_pos.1 (hp ij)
  have hW_df : HasLaw W (TauCeti.Probability.chiSquaredMeasure
      ((Fintype.card (I × J) -
        Module.finrank ℝ (indepLogLinearSubspace I J) : ℕ) : ℝ)) μ' := by
    rwa [card_sub_finrank_indepLogLinearSubspace I J]
  obtain ⟨hpTilde_meas, hpTilde_cons, hpTilde_inModel, hpTilde_birch⟩ :=
    pearson_and_lrt_submodel_setup (μ' := μ') p hp hindep_tbl hindep hY
  have hG2_dist := Ch19.deviance_submodel_tendstoInDistribution p hp_pos
    (allOnesVec_mem_indepLogLinearSubspace I J) (isLogLinearProb_indep_of_pos p hp hindep_tbl)
    hindep hY hpTilde_meas hpTilde_cons hpTilde_inModel hpTilde_birch hW_df
  have hae := ae_multinomial_simplex_coords_IJ p hY
  refine hG2_dist.congr (fun (n : ℕ) ↦ ?_) EventuallyEq.rfl
  filter_upwards [hae] with ω hω
  by_cases hn : n = 0
  · subst hn
    simp
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  have htot : tableTotal (pHatTableIJ Y n ω) = 1 := by
    change ∑ i : I, ∑ j : J, pHatVecIJ Y n ω (i, j) = 1
    rw [← Fintype.sum_prod_type (f := fun ij : I × J ↦ pHatVecIJ Y n ω ij)]
    simp only [pHatVecIJ, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hinner : ∑ k ∈ Finset.range n, ∑ ij : I × J, Y k ω ij = (n : ℝ) := by
      have : ∑ k ∈ Finset.range n, ∑ ij : I × J, Y k ω ij =
          ∑ _k ∈ Finset.range n, (1 : ℝ) :=
        Finset.sum_congr rfl fun k _ ↦ (hω k).right
      rw [this, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [hinner, inv_mul_cancel₀ hn_pos.ne']
  have hnonneg (ij : I × J) : 0 ≤ pHatVecIJ Y n ω ij := by
    simp only [pHatVecIJ, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply]
    exact mul_nonneg (inv_nonneg.2 hn_pos.le) (Finset.sum_nonneg fun k _ ↦ (hω k).left ij)
  have hE (i : I) (j : J) :
      expectedCount (pHatTableIJ Y n ω) i j = pTildeIndep Y n ω (i, j) := by
    change rowSum (pHatTableIJ Y n ω) i * colSum (pHatTableIJ Y n ω) j /
      tableTotal (pHatTableIJ Y n ω) =
      rowSum (pHatTableIJ Y n ω) i * colSum (pHatTableIJ Y n ω) j
    rw [htot, div_one]
  rw [mul_comm (2 : ℝ) (n : ℝ), mul_assoc]
  congr 1
  rw [Finset.sum_filter, lrtStatistic]
  congr 1
  change ∑ ij : I × J, _ =
    ∑ i : I, ∑ j : J, pHatTableIJ Y n ω i j *
      Real.log (pHatTableIJ Y n ω i j / expectedCount (pHatTableIJ Y n ω) i j)
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hpos : 0 < ((n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, Y k ω) (i, j)
  · simp only [hpos, ↓reduceIte]
    change pHatVecIJ Y n ω (i, j) *
        Real.log (pHatVecIJ Y n ω (i, j) / pTildeIndep Y n ω (i, j)) =
      pHatTableIJ Y n ω i j *
        Real.log (pHatTableIJ Y n ω i j / expectedCount (pHatTableIJ Y n ω) i j)
    rw [hE i j]
    rfl
  · have hzero : pHatVecIJ Y n ω (i, j) = 0 := le_antisymm (not_lt.1 hpos) (hnonneg (i, j))
    have hzero' : ((n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, Y k ω) (i, j) = 0 := hzero
    simp only [hpos, ↓reduceIte]
    have htbl0 : pHatTableIJ Y n ω i j = 0 := hzero
    rw [htbl0, zero_mul]

/-- Degree-1 homogeneity of Pearson's `χ²` under positive scalar multiplication:
`pearsonChiSq (c • X) = c * pearsonChiSq X` for `0 < c`. -/
theorem pearsonChiSq_const_mul {ι κ : Type*} [Fintype ι] [Fintype κ]
    {c : ℝ} (hc : 0 < c) (X : ι → κ → ℝ) :
    pearsonChiSq (fun i j ↦ c * X i j) = c * pearsonChiSq X := by
  have hexp (i : ι) (j : κ) :
      expectedCount (fun a b ↦ c * X a b) i j = c * expectedCount X i j := by
    simp only [expectedCount, rowSum, colSum, tableTotal, ← Finset.mul_sum]
    field_simp [hc.ne']
  simp only [pearsonChiSq, hexp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  field_simp [hc.ne']

/-- Degree-1 homogeneity of the likelihood-ratio statistic `G²` under positive scalar
multiplication: `lrtStatistic (c • X) = c * lrtStatistic X` for `0 < c`. -/
theorem lrtStatistic_const_mul {ι κ : Type*} [Fintype ι] [Fintype κ]
    {c : ℝ} (hc : 0 < c) (X : ι → κ → ℝ) :
    lrtStatistic (fun i j ↦ c * X i j) = c * lrtStatistic X := by
  have hexp (i : ι) (j : κ) :
      expectedCount (fun a b ↦ c * X a b) i j = c * expectedCount X i j := by
    simp only [expectedCount, rowSum, colSum, tableTotal, ← Finset.mul_sum]
    field_simp [hc.ne']
  simp only [lrtStatistic, hexp]
  have hsum : ∑ i : ι, ∑ j : κ,
      c * X i j * Real.log (c * X i j / (c * expectedCount X i j)) =
      c * ∑ i : ι, ∑ j : κ, X i j * Real.log (X i j / expectedCount X i j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hdiv : c * X i j / (c * expectedCount X i j) = X i j / expectedCount X i j := by
      field_simp [hc.ne']
    rw [hdiv]
    ring
  rw [hsum]
  ring

private lemma hasLaw_sum_multinomialMeasure_one_IJ {I J Ω : Type*} [Fintype I] [Fintype J]
    [MeasurableSpace Ω] {μ : Measure Ω} (p : StdSimplex NNReal (I × J))
    {Y : ℕ → Ω → (I × J) → ℕ} (hindep : iIndepFun Y μ)
    (hY : ∀ i, HasLaw (Y i) (TauCeti.Probability.multinomialMeasure 1 p) μ) (n : ℕ) :
    HasLaw (fun ω ↦ ∑ k ∈ Finset.range n, Y k ω)
      (TauCeti.Probability.multinomialMeasure n p) μ := by
  classical
  let _ := TauCeti.Probability.isProbabilityMeasure_multinomialMeasure 1 p
  have hsum := hindep.hasLaw_finset_sum_convolutionPower hY (Finset.range n)
  rw [Finset.card_range, TauCeti.Probability.convolutionPower_multinomialMeasure_one] at hsum
  convert hsum using 1
  ext ω
  simp

private lemma n_mul_pHatTableIJ_eq_sum {I J Ω : Type*} [Fintype I] [Fintype J]
    (Y : ℕ → Ω → (I × J) → ℕ) {n : ℕ} (hn : (n : ℝ) ≠ 0) (ω : Ω) :
    (fun i j ↦ ((∑ k ∈ Finset.range n, Y k ω) (i, j) : ℝ)) =
      fun i j ↦ (n : ℝ) *
        pHatTableIJ
          (fun k ω' ↦ TauCeti.Probability.multinomialToEuclidean (Y k ω')) n ω i j := by
  ext i j
  simp only [pHatTableIJ, pHatVecIJ, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum,
    Finset.sum_apply, TauCeti.Probability.multinomialToEuclidean_apply]
  rw [← mul_assoc, mul_inv_cancel₀ hn, one_mul, Nat.cast_sum]

/-- **Asymptotic `χ²_{(I-1)(J-1)}` Distribution of Count-Table Pearson `χ²`**
(Wasserman, Theorem 15.9, direct `HasLaw` form):
on arbitrary probability spaces `(Ωₙ, Pₙ)`, if `Nₙ ~ Multinomial(n, p)` for a strictly
positive `I × J` distribution `p` satisfying row–column independence, then
`pearsonChiSq (fun i j ↦ (Nₙ ω (i, j) : ℝ)) →ᵈ χ²_{(I-1)(J-1)}`. -/
theorem pearsonChiSq_IJ_asymptotically_chiSq_of_hasLaw
    {I J : Type*} [Fintype I] [Fintype J]
    {Ωn : ℕ → Type*} [∀ n, MeasurableSpace (Ωn n)]
    {P : ∀ n, Measure (Ωn n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    (p : StdSimplex NNReal (I × J)) (hp : ∀ ij, 0 < (p.weights ij : ℝ))
    (hindep_tbl : ∀ i j,
      simplexToTableIJ p i j = rowSum (simplexToTableIJ p) i * colSum (simplexToTableIJ p) j)
    {N : ∀ n, Ωn n → (I × J) → ℕ} {W : Ω' → ℝ}
    (hN : ∀ n, HasLaw (N n) (TauCeti.Probability.multinomialMeasure n p) (P n))
    (hW : HasLaw W
      (TauCeti.Probability.chiSquaredMeasure
        (((Fintype.card I - 1) * (Fintype.card J - 1) : ℕ) : ℝ)) μ') :
    TendstoInDistribution
      (fun n ω ↦ pearsonChiSq fun i j ↦ (N n ω (i, j) : ℝ))
      atTop W P μ' := by
  let _ := TauCeti.Probability.isProbabilityMeasure_multinomialMeasure 1 p
  let Ω₀ := ℕ → (I × J) → ℕ
  let P₀ : Measure Ω₀ :=
    Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.multinomialMeasure 1 p
  let Y₀ : ℕ → Ω₀ → (I × J) → ℕ := fun i ω ↦ ω i
  have hY₀_law (i : ℕ) :
      HasLaw (Y₀ i) (TauCeti.Probability.multinomialMeasure 1 p) P₀ :=
    (measurePreserving_eval_infinitePi
      (fun _ : ℕ ↦ TauCeti.Probability.multinomialMeasure 1 p) i).hasLaw
  have hY₀_indep : iIndepFun Y₀ P₀ :=
    iIndepFun_infinitePi (X := fun _ (x : (I × J) → ℕ) ↦ x) fun _ ↦ measurable_id
  let Y_euc : ℕ → Ω₀ → EuclideanSpace ℝ (I × J) :=
    fun i ω ↦ TauCeti.Probability.multinomialToEuclidean (Y₀ i ω)
  have hindep_euc : iIndepFun Y_euc P₀ :=
    hY₀_indep.comp (fun _ ↦ TauCeti.Probability.multinomialToEuclidean)
      fun _ ↦ TauCeti.Probability.measurable_multinomialToEuclidean
  have hY_euc (i : ℕ) : HasLaw (Y_euc i)
      ((TauCeti.Probability.multinomialMeasure 1 p).map
        TauCeti.Probability.multinomialToEuclidean) P₀ :=
    (HasLaw.mk TauCeti.Probability.measurable_multinomialToEuclidean.aemeasurable rfl).comp
      (hY₀_law i)
  have hchi := pearsonChiSq_IJ_asymptotically_chiSq p hp hindep_tbl hindep_euc hY_euc hW
  let g : ((I × J) → ℕ) → ℝ := fun x ↦ pearsonChiSq fun i j ↦ (x (i, j) : ℝ)
  have hg_meas : Measurable g := by
    have hg_eq :
        g = (fun x : EuclideanSpace ℝ (I × J) ↦ pearsonChiSq fun i j ↦ x (i, j)) ∘
          TauCeti.Probability.multinomialToEuclidean := by
      ext x
      simp only [g, Function.comp_apply, TauCeti.Probability.multinomialToEuclidean_apply]
    rw [hg_eq]
    exact (measurable_pearsonChiSq_table I J).comp
      TauCeti.Probability.measurable_multinomialToEuclidean
  have hN_meas (n : ℕ) :
      AEMeasurable (fun ω ↦ pearsonChiSq fun i j ↦ (N n ω (i, j) : ℝ)) (P n) :=
    hg_meas.comp_aemeasurable (hN n).aemeasurable
  have hmap_eq : ∀ᶠ (n : ℕ) in atTop,
      P₀.map (fun ω ↦ (n : ℝ) * pearsonChiSq (pHatTableIJ Y_euc n ω)) =
        (P n).map (fun ω ↦ pearsonChiSq fun i j ↦ (N n ω (i, j) : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
    have hsum_law := hasLaw_sum_multinomialMeasure_one_IJ p hY₀_indep hY₀_law n
    have hmul_eq : (fun ω ↦ (n : ℝ) * pearsonChiSq (pHatTableIJ Y_euc n ω)) =
        g ∘ (fun ω ↦ ∑ k ∈ Finset.range n, Y₀ k ω) := by
      ext ω
      dsimp only [Function.comp_apply, g]
      rw [n_mul_pHatTableIJ_eq_sum Y₀ hn_pos.ne' ω, pearsonChiSq_const_mul hn_pos]
    change P₀.map (fun ω ↦ (n : ℝ) * pearsonChiSq (pHatTableIJ Y_euc n ω)) =
      (P n).map (g ∘ N n)
    rw [hmul_eq,
      ← AEMeasurable.map_map_of_aemeasurable hg_meas.aemeasurable hsum_law.aemeasurable,
      hsum_law.map_eq, ← AEMeasurable.map_map_of_aemeasurable hg_meas.aemeasurable
        (hN n).aemeasurable, (hN n).map_eq]
  exact {
    forall_aemeasurable := hN_meas
    aemeasurable_limit := hW.aemeasurable
    tendsto := hchi.tendsto.congr' (hmap_eq.mono fun n hn ↦ Subtype.ext hn)
  }

/-- **Asymptotic `χ²_{(I-1)(J-1)}` Distribution of Count-Table Likelihood Ratio `G²`**
(Wasserman, Theorem 15.9, direct `HasLaw` form):
on arbitrary probability spaces `(Ωₙ, Pₙ)`, if `Nₙ ~ Multinomial(n, p)` for a strictly
positive `I × J` distribution `p` satisfying row–column independence, then
`lrtStatistic (fun i j ↦ (Nₙ ω (i, j) : ℝ)) →ᵈ χ²_{(I-1)(J-1)}`. -/
theorem lrtStatistic_IJ_asymptotically_chiSq_of_hasLaw
    {I J : Type*} [Fintype I] [Fintype J]
    {Ωn : ℕ → Type*} [∀ n, MeasurableSpace (Ωn n)]
    {P : ∀ n, Measure (Ωn n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    (p : StdSimplex NNReal (I × J)) (hp : ∀ ij, 0 < (p.weights ij : ℝ))
    (hindep_tbl : ∀ i j,
      simplexToTableIJ p i j = rowSum (simplexToTableIJ p) i * colSum (simplexToTableIJ p) j)
    {N : ∀ n, Ωn n → (I × J) → ℕ} {W : Ω' → ℝ}
    (hN : ∀ n, HasLaw (N n) (TauCeti.Probability.multinomialMeasure n p) (P n))
    (hW : HasLaw W
      (TauCeti.Probability.chiSquaredMeasure
        (((Fintype.card I - 1) * (Fintype.card J - 1) : ℕ) : ℝ)) μ') :
    TendstoInDistribution
      (fun n ω ↦ lrtStatistic fun i j ↦ (N n ω (i, j) : ℝ))
      atTop W P μ' := by
  let _ := TauCeti.Probability.isProbabilityMeasure_multinomialMeasure 1 p
  let Ω₀ := ℕ → (I × J) → ℕ
  let P₀ : Measure Ω₀ :=
    Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.multinomialMeasure 1 p
  let Y₀ : ℕ → Ω₀ → (I × J) → ℕ := fun i ω ↦ ω i
  have hY₀_law (i : ℕ) :
      HasLaw (Y₀ i) (TauCeti.Probability.multinomialMeasure 1 p) P₀ :=
    (measurePreserving_eval_infinitePi
      (fun _ : ℕ ↦ TauCeti.Probability.multinomialMeasure 1 p) i).hasLaw
  have hY₀_indep : iIndepFun Y₀ P₀ :=
    iIndepFun_infinitePi (X := fun _ (x : (I × J) → ℕ) ↦ x) fun _ ↦ measurable_id
  let Y_euc : ℕ → Ω₀ → EuclideanSpace ℝ (I × J) :=
    fun i ω ↦ TauCeti.Probability.multinomialToEuclidean (Y₀ i ω)
  have hindep_euc : iIndepFun Y_euc P₀ :=
    hY₀_indep.comp (fun _ ↦ TauCeti.Probability.multinomialToEuclidean)
      fun _ ↦ TauCeti.Probability.measurable_multinomialToEuclidean
  have hY_euc (i : ℕ) : HasLaw (Y_euc i)
      ((TauCeti.Probability.multinomialMeasure 1 p).map
        TauCeti.Probability.multinomialToEuclidean) P₀ :=
    (HasLaw.mk TauCeti.Probability.measurable_multinomialToEuclidean.aemeasurable rfl).comp
      (hY₀_law i)
  have hlrt := lrtStatistic_IJ_asymptotically_chiSq p hp hindep_tbl hindep_euc hY_euc hW
  let g : ((I × J) → ℕ) → ℝ := fun x ↦ lrtStatistic fun i j ↦ (x (i, j) : ℝ)
  have hg_meas : Measurable g := by
    have hg_eq :
        g = (fun x : EuclideanSpace ℝ (I × J) ↦ lrtStatistic fun i j ↦ x (i, j)) ∘
          TauCeti.Probability.multinomialToEuclidean := by
      ext x
      simp only [g, Function.comp_apply, TauCeti.Probability.multinomialToEuclidean_apply]
    rw [hg_eq]
    exact (measurable_lrtStatistic_table I J).comp
      TauCeti.Probability.measurable_multinomialToEuclidean
  have hN_meas (n : ℕ) :
      AEMeasurable (fun ω ↦ lrtStatistic fun i j ↦ (N n ω (i, j) : ℝ)) (P n) :=
    hg_meas.comp_aemeasurable (hN n).aemeasurable
  have hmap_eq : ∀ᶠ (n : ℕ) in atTop,
      P₀.map (fun ω ↦ (n : ℝ) * lrtStatistic (pHatTableIJ Y_euc n ω)) =
        (P n).map (fun ω ↦ lrtStatistic fun i j ↦ (N n ω (i, j) : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
    have hsum_law := hasLaw_sum_multinomialMeasure_one_IJ p hY₀_indep hY₀_law n
    have hmul_eq : (fun ω ↦ (n : ℝ) * lrtStatistic (pHatTableIJ Y_euc n ω)) =
        g ∘ (fun ω ↦ ∑ k ∈ Finset.range n, Y₀ k ω) := by
      ext ω
      dsimp only [Function.comp_apply, g]
      rw [n_mul_pHatTableIJ_eq_sum Y₀ hn_pos.ne' ω, lrtStatistic_const_mul hn_pos]
    change P₀.map (fun ω ↦ (n : ℝ) * lrtStatistic (pHatTableIJ Y_euc n ω)) =
      (P n).map (g ∘ N n)
    rw [hmul_eq,
      ← AEMeasurable.map_map_of_aemeasurable hg_meas.aemeasurable hsum_law.aemeasurable,
      hsum_law.map_eq, ← AEMeasurable.map_map_of_aemeasurable hg_meas.aemeasurable
        (hN n).aemeasurable, (hN n).map_eq]
  exact {
    forall_aemeasurable := hN_meas
    aemeasurable_limit := hW.aemeasurable
    tendsto := hlrt.tendsto.congr' (hmap_eq.mono fun n hn ↦ Subtype.ext hn)
  }

end GeneralContingencyTableWilks

section HasLawMultinomial2x2

private lemma hasLaw_sum_multinomialMeasure_one_fin4 {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (p : StdSimplex NNReal (Fin 4))
    {Y : ℕ → Ω → Fin 4 → ℕ} (hindep : iIndepFun Y μ)
    (hY : ∀ i, HasLaw (Y i) (TauCeti.Probability.multinomialMeasure 1 p) μ) (n : ℕ) :
    HasLaw (fun ω ↦ ∑ k ∈ Finset.range n, Y k ω)
      (TauCeti.Probability.multinomialMeasure n p) μ := by
  classical
  let _ := TauCeti.Probability.isProbabilityMeasure_multinomialMeasure 1 p
  have hsum := hindep.hasLaw_finset_sum_convolutionPower hY (Finset.range n)
  rw [Finset.card_range, TauCeti.Probability.convolutionPower_multinomialMeasure_one] at hsum
  convert hsum using 1
  ext ω
  simp

private lemma n_mul_pHatTable_eq_sum {Ω : Type*} (Y : ℕ → Ω → Fin 4 → ℕ)
    {n : ℕ} (hn : (n : ℝ) ≠ 0) (ω : Ω) :
    fin4ToTable (fun k ↦ ((∑ j ∈ Finset.range n, Y j ω) k : ℝ)) =
      fun i j ↦ (n : ℝ) *
        pHatTable (fun j ω' ↦ TauCeti.Probability.multinomialToEuclidean (Y j ω')) n ω i j := by
  ext i j
  simp only [fin4ToTable, pHatTable, pHatVec, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum,
    Finset.sum_apply, TauCeti.Probability.multinomialToEuclidean_apply]
  rw [← mul_assoc, mul_inv_cancel₀ hn, one_mul, Nat.cast_sum]

private lemma tendstoInDistribution_of_hasLaw_fin4
    {Ωn : ℕ → Type*} [∀ n, MeasurableSpace (Ωn n)]
    {P : ∀ n, Measure (Ωn n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    (p : StdSimplex NNReal (Fin 4))
    {N : ∀ n, Ωn n → Fin 4 → ℕ} {W : Ω' → ℝ}
    (hN : ∀ n, HasLaw (N n) (TauCeti.Probability.multinomialMeasure n p) (P n))
    (G H : ℕ → (Fin 2 → Fin 2 → ℝ) → ℝ)
    (hG_meas : ∀ n, Measurable fun x : Fin 4 → ℝ ↦ G n (fin4ToTable x))
    (hrel : ∀ n : ℕ, 1 ≤ n → ∀ t : Fin 2 → Fin 2 → ℝ,
      G n (fun i j ↦ (n : ℝ) * t i j) = H n t)
    (h_base : ∀ {Ω₀ : Type} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
      {Y₀ : ℕ → Ω₀ → EuclideanSpace ℝ (Fin 4)},
      iIndepFun Y₀ P₀ →
      (∀ i, HasLaw (Y₀ i) ((TauCeti.Probability.multinomialMeasure 1 p).map
        TauCeti.Probability.multinomialToEuclidean) P₀) →
      TendstoInDistribution (fun n ω ↦ H n (pHatTable Y₀ n ω)) atTop W (fun _ ↦ P₀) μ') :
    TendstoInDistribution
      (fun n ω ↦ G n (fin4ToTable fun k ↦ (N n ω k : ℝ))) atTop W P μ' := by
  let _ := TauCeti.Probability.isProbabilityMeasure_multinomialMeasure 1 p
  let Ω₀ := ℕ → Fin 4 → ℕ
  let P₀ : Measure Ω₀ := Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.multinomialMeasure 1 p
  let Y₀ : ℕ → Ω₀ → Fin 4 → ℕ := fun i ω ↦ ω i
  have hY₀_law (i : ℕ) : HasLaw (Y₀ i) (TauCeti.Probability.multinomialMeasure 1 p) P₀ :=
    (measurePreserving_eval_infinitePi
      (fun _ : ℕ ↦ TauCeti.Probability.multinomialMeasure 1 p) i).hasLaw
  have hY₀_indep : iIndepFun Y₀ P₀ :=
    iIndepFun_infinitePi (X := fun _ (x : Fin 4 → ℕ) ↦ x) fun _ ↦ measurable_id
  let Y_euc : ℕ → Ω₀ → EuclideanSpace ℝ (Fin 4) :=
    fun i ω ↦ TauCeti.Probability.multinomialToEuclidean (Y₀ i ω)
  have hindep_euc : iIndepFun Y_euc P₀ :=
    hY₀_indep.comp (fun _ ↦ TauCeti.Probability.multinomialToEuclidean)
      fun _ ↦ TauCeti.Probability.measurable_multinomialToEuclidean
  have hY_euc (i : ℕ) : HasLaw (Y_euc i)
      ((TauCeti.Probability.multinomialMeasure 1 p).map
        TauCeti.Probability.multinomialToEuclidean) P₀ :=
    (HasLaw.mk TauCeti.Probability.measurable_multinomialToEuclidean.aemeasurable rfl).comp
      (hY₀_law i)
  have hbase := h_base hindep_euc hY_euc
  let castVec : (Fin 4 → ℕ) → (Fin 4 → ℝ) := fun x k ↦ (x k : ℝ)
  have hcast_meas : Measurable castVec :=
    measurable_pi_iff.mpr fun k ↦ measurable_from_top.comp (measurable_pi_apply k)
  have hN_meas (n : ℕ) :
      AEMeasurable (fun ω ↦ G n (fin4ToTable fun k ↦ (N n ω k : ℝ))) (P n) :=
    ((hG_meas n).comp hcast_meas).comp_aemeasurable (hN n).aemeasurable
  have hmap_eq : ∀ᶠ (n : ℕ) in atTop,
      P₀.map (fun ω ↦ H n (pHatTable Y_euc n ω)) =
        (P n).map (fun ω ↦ G n (fin4ToTable fun k ↦ (N n ω k : ℝ))) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
    have hsum_law := hasLaw_sum_multinomialMeasure_one_fin4 p hY₀_indep hY₀_law n
    have hg_nat : Measurable fun x : Fin 4 → ℕ ↦ G n (fin4ToTable (castVec x)) :=
      (hG_meas n).comp hcast_meas
    have hmul_eq : (fun ω ↦ H n (pHatTable Y_euc n ω)) =
        (fun x : Fin 4 → ℕ ↦ G n (fin4ToTable (castVec x))) ∘
          (fun ω ↦ ∑ k ∈ Finset.range n, Y₀ k ω) := by
      ext ω
      dsimp only [Function.comp_apply, castVec]
      rw [n_mul_pHatTable_eq_sum Y₀ hn_pos.ne' ω, hrel n hn]
    change P₀.map (fun ω ↦ H n (pHatTable Y_euc n ω)) =
      (P n).map ((fun x : Fin 4 → ℕ ↦ G n (fin4ToTable (castVec x))) ∘ N n)
    rw [hmul_eq,
      ← AEMeasurable.map_map_of_aemeasurable hg_nat.aemeasurable hsum_law.aemeasurable,
      hsum_law.map_eq, ← AEMeasurable.map_map_of_aemeasurable hg_nat.aemeasurable
        (hN n).aemeasurable, (hN n).map_eq]
  exact {
    forall_aemeasurable := hN_meas
    aemeasurable_limit := hbase.aemeasurable_limit
    tendsto := hbase.tendsto.congr' (hmap_eq.mono fun n hn ↦ Subtype.ext hn)
  }

private lemma measurable_fin4ToTable_cell (i j : Fin 2) :
    Measurable fun x : Fin 4 → ℝ ↦ fin4ToTable x i j :=
  measurable_pi_apply (finProdFinEquiv (i, j))

private lemma measurable_expectedCount_fin4 (i j : Fin 2) :
    Measurable fun x : Fin 4 → ℝ ↦ expectedCount (fin4ToTable x) i j :=
  ((Finset.measurable_sum _ fun b _ ↦ measurable_fin4ToTable_cell i b).mul
    (Finset.measurable_sum _ fun a _ ↦ measurable_fin4ToTable_cell a j)).div
    (Finset.measurable_sum _ fun a _ ↦
      Finset.measurable_sum _ fun b _ ↦ measurable_fin4ToTable_cell a b)

/-- **Asymptotic `χ²(1)` Distribution of 2×2 Pearson `χ²` (General `HasLaw` Form)**
(Wasserman, Theorems 15.4 & 15.9): on arbitrary probability spaces `(Ωₙ, Pₙ)`, if
`Nₙ ~ Multinomial(n, p)` for a strictly positive 2×2 independent law `p`, then
`pearsonChiSq (fin4ToTable Nₙ) →ᵈ χ²(1)`. -/
theorem pearsonChiSq_asymptotically_chiSq_of_hasLaw
    {Ωn : ℕ → Type*} [∀ n, MeasurableSpace (Ωn n)]
    {P : ∀ n, Measure (Ωn n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    (p : StdSimplex NNReal (Fin 4)) (hp : ∀ i : Fin 4, 0 < (p.weights i : ℝ))
    (hindep_tbl : ∀ i j : Fin 2,
      simplexToTable p i j = rowSum (simplexToTable p) i * colSum (simplexToTable p) j)
    {N : ∀ n, Ωn n → Fin 4 → ℕ} {W : Ω' → ℝ}
    (hN : ∀ n, HasLaw (N n) (TauCeti.Probability.multinomialMeasure n p) (P n))
    (hW : HasLaw W (TauCeti.Probability.chiSquaredMeasure 1) μ') :
    TendstoInDistribution
      (fun n ω ↦ pearsonChiSq (fin4ToTable fun k ↦ (N n ω k : ℝ)))
      atTop W P μ' := by
  have hm_table : Measurable fun x : Fin 4 → ℝ ↦ pearsonChiSq (fin4ToTable x) :=
    Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
      (((measurable_fin4ToTable_cell i j).sub (measurable_expectedCount_fin4 i j)).pow_const
        2).div (measurable_expectedCount_fin4 i j)
  exact tendstoInDistribution_of_hasLaw_fin4 p hN
    (fun _ t ↦ pearsonChiSq t) (fun n t ↦ (n : ℝ) * pearsonChiSq t) (fun _ ↦ hm_table)
    (fun n hn t ↦ pearsonChiSq_const_mul (Nat.cast_pos.2 (by omega)) t)
    (fun hindep hY ↦ pearsonChiSq_asymptotically_chiSq p hp hindep_tbl hindep hY hW)

/-- **Asymptotic `χ²(1)` Distribution of 2×2 Likelihood Ratio `G²` (General `HasLaw` Form)**
(Wasserman, Theorems 15.3 & 15.9): on arbitrary probability spaces `(Ωₙ, Pₙ)`, if
`Nₙ ~ Multinomial(n, p)` for a strictly positive 2×2 independent law `p`, then
`lrtStatistic (fin4ToTable Nₙ) →ᵈ χ²(1)`. -/
theorem lrtStatistic_asymptotically_chiSq_of_hasLaw
    {Ωn : ℕ → Type*} [∀ n, MeasurableSpace (Ωn n)]
    {P : ∀ n, Measure (Ωn n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    (p : StdSimplex NNReal (Fin 4)) (hp : ∀ i : Fin 4, 0 < (p.weights i : ℝ))
    (hindep_tbl : ∀ i j : Fin 2,
      simplexToTable p i j = rowSum (simplexToTable p) i * colSum (simplexToTable p) j)
    {N : ∀ n, Ωn n → Fin 4 → ℕ} {W : Ω' → ℝ}
    (hN : ∀ n, HasLaw (N n) (TauCeti.Probability.multinomialMeasure n p) (P n))
    (hW : HasLaw W (TauCeti.Probability.chiSquaredMeasure 1) μ') :
    TendstoInDistribution
      (fun n ω ↦ lrtStatistic (fin4ToTable fun k ↦ (N n ω k : ℝ)))
      atTop W P μ' := by
  have hm_table : Measurable fun x : Fin 4 → ℝ ↦ lrtStatistic (fin4ToTable x) :=
    (Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
      (measurable_fin4ToTable_cell i j).mul
        (Real.measurable_log.comp
          ((measurable_fin4ToTable_cell i j).div (measurable_expectedCount_fin4 i j)))).const_mul 2
  exact tendstoInDistribution_of_hasLaw_fin4 p hN
    (fun _ t ↦ lrtStatistic t) (fun n t ↦ (n : ℝ) * lrtStatistic t) (fun _ ↦ hm_table)
    (fun n hn t ↦ lrtStatistic_const_mul (Nat.cast_pos.2 (by omega)) t)
    (fun hindep hY ↦ lrtStatistic_asymptotically_chiSq p hp hindep_tbl hindep hY hW)

/-- **Asymptotic Normality of 2×2 Log-Odds Ratio MLE (General `HasLaw` Form)**
(Wasserman, Theorem 15.6). -/
theorem logOddsRatio_mle_asymptotically_normal_of_hasLaw
    {Ωn : ℕ → Type*} [∀ n, MeasurableSpace (Ωn n)]
    {P : ∀ n, Measure (Ωn n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    (p : StdSimplex NNReal (Fin 4)) (hp : ∀ i : Fin 4, 0 < (p.weights i : ℝ))
    {N : ∀ n, Ωn n → Fin 4 → ℕ} {W : Ω' → ℝ}
    (hN : ∀ n, HasLaw (N n) (TauCeti.Probability.multinomialMeasure n p) (P n))
    (hW : HasLaw W (gaussianReal 0
      ⟨∑ i : Fin 4, (p.weights i : ℝ)⁻¹,
        Finset.sum_nonneg fun i _ ↦ inv_nonneg.mpr (p.weights i).coe_nonneg⟩) μ') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) *
        (logOddsRatio (fin4ToTable fun k ↦ (N n ω k : ℝ)) - logOddsRatio (simplexToTable p)))
      atTop W P μ' :=
  tendstoInDistribution_of_hasLaw_fin4 p hN
    (fun n t ↦ √(n : ℝ) * (logOddsRatio t - logOddsRatio (simplexToTable p)))
    (fun n t ↦ √(n : ℝ) * (logOddsRatio t - logOddsRatio (simplexToTable p)))
    (fun n ↦ (measurable_logOddsRatio_fin4.sub_const _).const_mul _)
    (fun n hn t ↦ by rw [logOddsRatio_const_mul (Nat.cast_pos.2 (by omega)).ne'])
    (fun hindep hY ↦ logOddsRatio_mle_asymptotically_normal p hp hindep hY hW)

/-- **Asymptotic Normality of 2×2 Odds Ratio MLE (General `HasLaw` Form)**
(Wasserman, Theorem 15.6). -/
theorem oddsRatio_mle_asymptotically_normal_of_hasLaw
    {Ωn : ℕ → Type*} [∀ n, MeasurableSpace (Ωn n)]
    {P : ∀ n, Measure (Ωn n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    (p : StdSimplex NNReal (Fin 4)) (hp : ∀ i : Fin 4, 0 < (p.weights i : ℝ))
    {N : ∀ n, Ωn n → Fin 4 → ℕ} {W : Ω' → ℝ}
    (hN : ∀ n, HasLaw (N n) (TauCeti.Probability.multinomialMeasure n p) (P n))
    (hW : HasLaw W (gaussianReal 0
      (⟨(oddsRatio (simplexToTable p)) ^ 2, sq_nonneg _⟩ *
        ⟨∑ i : Fin 4, (p.weights i : ℝ)⁻¹,
          Finset.sum_nonneg fun i _ ↦ inv_nonneg.mpr (p.weights i).coe_nonneg⟩)) μ') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) *
        (oddsRatio (fin4ToTable fun k ↦ (N n ω k : ℝ)) - oddsRatio (simplexToTable p)))
      atTop W P μ' :=
  tendstoInDistribution_of_hasLaw_fin4 p hN
    (fun n t ↦ √(n : ℝ) * (oddsRatio t - oddsRatio (simplexToTable p)))
    (fun n t ↦ √(n : ℝ) * (oddsRatio t - oddsRatio (simplexToTable p)))
    (fun n ↦ (measurable_oddsRatio_fin4.sub_const _).const_mul _)
    (fun n hn t ↦ by rw [oddsRatio_const_mul (Nat.cast_pos.2 (by omega)).ne'])
    (fun hindep hY ↦ oddsRatio_mle_asymptotically_normal p hp hindep hY hW)

/-- **Studentized Asymptotic Normality of 2×2 Log-Odds Ratio (General `HasLaw` Form)**
(Wasserman, Theorem 15.6): for any triangular-array multinomial counts `Nₙ ~ Multinomial(n, p)`
on `(Ωₙ, Pₙ)`, `(γ̂ₙ - γ) / sê(γ̂ₙ) →ᵈ N(0, 1)`. -/
theorem logOddsRatio_mle_studentized_of_hasLaw
    {Ωn : ℕ → Type*} [∀ n, MeasurableSpace (Ωn n)]
    {P : ∀ n, Measure (Ωn n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    (p : StdSimplex NNReal (Fin 4)) (hp : ∀ i : Fin 4, 0 < (p.weights i : ℝ))
    {N : ∀ n, Ωn n → Fin 4 → ℕ} {Z : Ω' → ℝ}
    (hN : ∀ n, HasLaw (N n) (TauCeti.Probability.multinomialMeasure n p) (P n))
    (hZ : HasLaw Z (gaussianReal 0 1) μ') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦
        (logOddsRatio (fin4ToTable fun k ↦ (N n ω k : ℝ)) - logOddsRatio (simplexToTable p)) /
          logOddsRatioStdErrHat (fin4ToTable fun k ↦ (N n ω k : ℝ)))
      atTop Z P μ' :=
  tendstoInDistribution_of_hasLaw_fin4 p hN
    (fun _ t ↦ (logOddsRatio t - logOddsRatio (simplexToTable p)) / logOddsRatioStdErrHat t)
    (fun n t ↦ (logOddsRatio t - logOddsRatio (simplexToTable p)) /
      logOddsRatioStdErrHat (fun i j ↦ (n : ℝ) * t i j))
    (fun _ ↦ (measurable_logOddsRatio_fin4.sub_const _).div measurable_logOddsRatioStdErrHat_fin4)
    (fun n hn t ↦ by rw [logOddsRatio_const_mul (Nat.cast_pos.2 (by omega)).ne'])
    (fun hindep hY ↦ logOddsRatio_mle_studentized p hp hindep hY hZ)

/-- **Studentized Asymptotic Normality of 2×2 Odds Ratio (General `HasLaw` Form)**
(Wasserman, Theorem 15.6): for any triangular-array multinomial counts `Nₙ ~ Multinomial(n, p)`
on `(Ωₙ, Pₙ)`, `(ψ̂ₙ - ψ) / sê(ψ̂ₙ) →ᵈ N(0, 1)`. -/
theorem oddsRatio_mle_studentized_of_hasLaw
    {Ωn : ℕ → Type*} [∀ n, MeasurableSpace (Ωn n)]
    {P : ∀ n, Measure (Ωn n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    (p : StdSimplex NNReal (Fin 4)) (hp : ∀ i : Fin 4, 0 < (p.weights i : ℝ))
    {N : ∀ n, Ωn n → Fin 4 → ℕ} {Z : Ω' → ℝ}
    (hN : ∀ n, HasLaw (N n) (TauCeti.Probability.multinomialMeasure n p) (P n))
    (hZ : HasLaw Z (gaussianReal 0 1) μ') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦
        (oddsRatio (fin4ToTable fun k ↦ (N n ω k : ℝ)) - oddsRatio (simplexToTable p)) /
          oddsRatioStdErrHat (fin4ToTable fun k ↦ (N n ω k : ℝ)))
      atTop Z P μ' :=
  tendstoInDistribution_of_hasLaw_fin4 p hN
    (fun _ t ↦ (oddsRatio t - oddsRatio (simplexToTable p)) / oddsRatioStdErrHat t)
    (fun n t ↦ (oddsRatio t - oddsRatio (simplexToTable p)) /
      oddsRatioStdErrHat (fun i j ↦ (n : ℝ) * t i j))
    (fun _ ↦ (measurable_oddsRatio_fin4.sub_const _).div measurable_oddsRatioStdErrHat_fin4)
    (fun n hn t ↦ by rw [oddsRatio_const_mul (Nat.cast_pos.2 (by omega)).ne'])
    (fun hindep hY ↦ oddsRatio_mle_studentized p hp hindep hY hZ)

private lemma tendsto_exists_cell_zero_of_hasLaw
    {Ωn : ℕ → Type*} [∀ n, MeasurableSpace (Ωn n)]
    {P : ∀ n, Measure (Ωn n)} [∀ n, IsProbabilityMeasure (P n)]
    (p : StdSimplex NNReal (Fin 4)) (hp : ∀ i : Fin 4, 0 < (p.weights i : ℝ))
    {N : ∀ n, Ωn n → Fin 4 → ℕ}
    (hN : ∀ n, HasLaw (N n) (TauCeti.Probability.multinomialMeasure n p) (P n)) :
    Tendsto (fun n ↦ (P n).real {ω | ∃ k : Fin 4, N n ω k = 0}) atTop (𝓝 0) := by
  let _ := TauCeti.Probability.isProbabilityMeasure_multinomialMeasure 1 p
  let Ω₀ := ℕ → Fin 4 → ℕ
  let P₀ : Measure Ω₀ := Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.multinomialMeasure 1 p
  let Y₀ : ℕ → Ω₀ → Fin 4 → ℕ := fun i ω ↦ ω i
  have hY₀_law (i : ℕ) : HasLaw (Y₀ i) (TauCeti.Probability.multinomialMeasure 1 p) P₀ :=
    (measurePreserving_eval_infinitePi
      (fun _ : ℕ ↦ TauCeti.Probability.multinomialMeasure 1 p) i).hasLaw
  have hY₀_indep : iIndepFun Y₀ P₀ :=
    iIndepFun_infinitePi (X := fun _ (x : Fin 4 → ℕ) ↦ x) fun _ ↦ measurable_id
  let Y_euc : ℕ → Ω₀ → EuclideanSpace ℝ (Fin 4) :=
    fun i ω ↦ TauCeti.Probability.multinomialToEuclidean (Y₀ i ω)
  have hindep_euc : iIndepFun Y_euc P₀ :=
    hY₀_indep.comp (fun _ ↦ TauCeti.Probability.multinomialToEuclidean)
      fun _ ↦ TauCeti.Probability.measurable_multinomialToEuclidean
  have hY_euc (i : ℕ) : HasLaw (Y_euc i)
      ((TauCeti.Probability.multinomialMeasure 1 p).map
        TauCeti.Probability.multinomialToEuclidean) P₀ :=
    (HasLaw.mk TauCeti.Probability.measurable_multinomialToEuclidean.aemeasurable rfl).comp
      (hY₀_law i)
  let pVec : EuclideanSpace ℝ (Fin 4) :=
    (EuclideanSpace.equiv (Fin 4) ℝ).symm (fun i ↦ (p.weights i : ℝ))
  let δ : ℝ := min (p.weights 0 : ℝ) (min (p.weights 1 : ℝ)
    (min (p.weights 2 : ℝ) (p.weights 3 : ℝ)))
  have hδ_pos : 0 < δ := lt_min (hp 0) (lt_min (hp 1) (lt_min (hp 2) (hp 3)))
  have hpHat_lim := (tendstoInMeasure_iff_measureReal_norm.mp
    (tendstoInMeasure_pHatVec p hindep_euc hY_euc)) δ hδ_pos
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpHat_lim
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  let S : Set (Fin 4 → ℕ) := {v | ∃ k : Fin 4, v k = 0}
  have hS : MeasurableSet S := by
    have hEq : S = ⋃ k : Fin 4, {v : Fin 4 → ℕ | v k = 0} := by
      ext v
      simp [S]
    rw [hEq]
    exact MeasurableSet.iUnion fun k ↦ measurable_pi_apply k (measurableSet_singleton 0)
  have hsum_law := hasLaw_sum_multinomialMeasure_one_fin4 p hY₀_indep hY₀_law n
  have hlaw_eq :
      (P n).real {ω | ∃ k : Fin 4, N n ω k = 0} =
        P₀.real {ω | ∃ k : Fin 4, (∑ j ∈ Finset.range n, Y₀ j ω) k = 0} := by
    change (P n).real (N n ⁻¹' S) = P₀.real ((fun ω ↦ ∑ j ∈ Finset.range n, Y₀ j ω) ⁻¹' S)
    rw [measureReal_def, measureReal_def,
      ← Measure.map_apply_of_aemeasurable (hN n).aemeasurable hS, (hN n).map_eq,
      ← Measure.map_apply_of_aemeasurable hsum_law.aemeasurable hS, hsum_law.map_eq]
  rw [hlaw_eq]
  refine measureReal_mono fun ω ⟨k, hk⟩ ↦ ?_
  change δ ≤ ‖(pHatVec Y_euc n ω - pVec) - 0‖
  rw [sub_zero]
  have hpHat0 : pHatVec Y_euc n ω k = 0 := by
    simp only [pHatVec, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply,
      Y_euc, TauCeti.Probability.multinomialToEuclidean_apply]
    have hsum0 : ∑ j ∈ Finset.range n, (Y₀ j ω k : ℝ) = 0 := by
      rw [Finset.sum_apply] at hk
      rw [← Nat.cast_sum]
      exact_mod_cast hk
    rw [hsum0, mul_zero]
  have hnorm_ge : |(p.weights k : ℝ)| ≤ ‖pHatVec Y_euc n ω - pVec‖ := by
    have h1 : |pHatVec Y_euc n ω k - pVec k| ≤ ‖pHatVec Y_euc n ω - pVec‖ := by
      simpa [PiLp.sub_apply] using PiLp.norm_apply_le (pHatVec Y_euc n ω - pVec) k
    have hpVec_k : pVec k = (p.weights k : ℝ) := rfl
    rwa [hpHat0, zero_sub, abs_neg, hpVec_k] at h1
  have hδk : δ ≤ (p.weights k : ℝ) := by
    fin_cases k
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  exact hδk.trans (le_trans (le_abs_self _) hnorm_ge)

/-- **Asymptotic `1 - α` Coverage of Log-Odds Ratio Wald Confidence Intervals**
(Wasserman, Theorem 15.6 / Eq. (15.8)):
on arbitrary probability spaces `(Ωₙ, Pₙ)` with `Nₙ ~ Multinomial(n, p)` and strictly positive
`p`, the plug-in normal confidence interval `γ̂ₙ ± z_{α/2} sê(γ̂ₙ)` achieves asymptotic coverage
`1 - α`. -/
theorem logOddsRatio_ci_asymptotic_coverage_of_hasLaw
    {Ωn : ℕ → Type*} [∀ n, MeasurableSpace (Ωn n)]
    {P : ∀ n, Measure (Ωn n)} [∀ n, IsProbabilityMeasure (P n)]
    (p : StdSimplex NNReal (Fin 4)) (hp : ∀ i : Fin 4, 0 < (p.weights i : ℝ))
    {N : ∀ n, Ωn n → Fin 4 → ℕ}
    (hN : ∀ n, HasLaw (N n) (TauCeti.Probability.multinomialMeasure n p) (P n))
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n ↦ (P n).real {ω | logOddsRatio (simplexToTable p) ∈
        Ch06.normalConfidenceInterval
          (logOddsRatio (fin4ToTable fun k ↦ (N n ω k : ℝ)))
          (logOddsRatioStdErrHat (fin4ToTable fun k ↦ (N n ω k : ℝ))) α})
      atTop (𝓝 (1 - α)) := by
  have hnorm : Ch06.IsAsymptoticallyNormalIndexed P
      (fun n ω ↦ logOddsRatio (fin4ToTable fun k ↦ (N n ω k : ℝ)))
      (fun n ω ↦ logOddsRatioStdErrHat (fin4ToTable fun k ↦ (N n ω k : ℝ)))
      (logOddsRatio (simplexToTable p)) :=
    logOddsRatio_mle_studentized_of_hasLaw p hp hN ⟨aemeasurable_id, Measure.map_id⟩
  have hse_nonpos : Tendsto (fun n ↦ (P n).real
      {ω | logOddsRatioStdErrHat (fin4ToTable fun k ↦ (N n ω k : ℝ)) ≤ 0}) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono fun ω hω ↦ ?_)
      (tendsto_exists_cell_zero_of_hasLaw p hp hN)
    by_contra hnone
    have hpos : ∀ k : Fin 4, 0 < (N n ω k : ℝ) := fun k ↦
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun hk ↦ hnone ⟨k, hk⟩)
    have hse_pos : 0 < logOddsRatioStdErrHat (fin4ToTable fun k ↦ (N n ω k : ℝ)) :=
      logOddsRatioStdErrHat_pos fun i j ↦ hpos (finProdFinEquiv (i, j))
    exact hse_pos.not_ge hω
  exact Ch06.normalConfidenceInterval_asymptotic_coverage_of_eventually_pos_indexed hα hnorm
    hse_nonpos

/-- **Asymptotic `1 - α` Coverage of Odds Ratio Wald Confidence Intervals**
(Wasserman, Theorem 15.6):
on arbitrary probability spaces `(Ωₙ, Pₙ)` with `Nₙ ~ Multinomial(n, p)` and strictly positive
`p`, the delta-method normal confidence interval `ψ̂ₙ ± z_{α/2} sê(ψ̂ₙ)` achieves asymptotic
coverage `1 - α`. -/
theorem oddsRatio_ci_asymptotic_coverage_of_hasLaw
    {Ωn : ℕ → Type*} [∀ n, MeasurableSpace (Ωn n)]
    {P : ∀ n, Measure (Ωn n)} [∀ n, IsProbabilityMeasure (P n)]
    (p : StdSimplex NNReal (Fin 4)) (hp : ∀ i : Fin 4, 0 < (p.weights i : ℝ))
    {N : ∀ n, Ωn n → Fin 4 → ℕ}
    (hN : ∀ n, HasLaw (N n) (TauCeti.Probability.multinomialMeasure n p) (P n))
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n ↦ (P n).real {ω | oddsRatio (simplexToTable p) ∈
        Ch06.normalConfidenceInterval
          (oddsRatio (fin4ToTable fun k ↦ (N n ω k : ℝ)))
          (oddsRatioStdErrHat (fin4ToTable fun k ↦ (N n ω k : ℝ))) α})
      atTop (𝓝 (1 - α)) := by
  have hnorm : Ch06.IsAsymptoticallyNormalIndexed P
      (fun n ω ↦ oddsRatio (fin4ToTable fun k ↦ (N n ω k : ℝ)))
      (fun n ω ↦ oddsRatioStdErrHat (fin4ToTable fun k ↦ (N n ω k : ℝ)))
      (oddsRatio (simplexToTable p)) :=
    oddsRatio_mle_studentized_of_hasLaw p hp hN ⟨aemeasurable_id, Measure.map_id⟩
  have hse_nonpos : Tendsto (fun n ↦ (P n).real
      {ω | oddsRatioStdErrHat (fin4ToTable fun k ↦ (N n ω k : ℝ)) ≤ 0}) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono fun ω hω ↦ ?_)
      (tendsto_exists_cell_zero_of_hasLaw p hp hN)
    by_contra hnone
    have hpos : ∀ k : Fin 4, 0 < (N n ω k : ℝ) := fun k ↦
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun hk ↦ hnone ⟨k, hk⟩)
    have hse_pos : 0 < oddsRatioStdErrHat (fin4ToTable fun k ↦ (N n ω k : ℝ)) :=
      oddsRatioStdErrHat_pos fun i j ↦ hpos (finProdFinEquiv (i, j))
    exact hse_pos.not_ge hω
  exact Ch06.normalConfidenceInterval_asymptotic_coverage_of_eventually_pos_indexed hα hnorm
    hse_nonpos

private theorem multinomial_mle_maximizes_logLik_fintype {α : Type*} [Fintype α]
    (x : α → ℕ) (hx : 0 < ∑ a : α, x a) {q : α → ℝ} (hq_nn : ∀ a, 0 ≤ q a)
    (hq_sum : ∑ a : α, q a = 1) (hq_supp : ∀ a, x a ≠ 0 → 0 < q a) :
    ∑ a : α, (x a : ℝ) * Real.log (q a) ≤
      ∑ a : α, (x a : ℝ) * Real.log ((x a : ℝ) / ((∑ b : α, x b : ℕ) : ℝ)) := by
  classical
  let e : Fin (Fintype.card α) ≃ α := (Fintype.equivFin α).symm
  let x' : Fin (Fintype.card α) → ℕ := fun l ↦ x (e l)
  let q' : Fin (Fintype.card α) → ℝ := fun l ↦ q (e l)
  have hsum_x : ∑ l : Fin (Fintype.card α), x' l = ∑ a : α, x a := Equiv.sum_comp e x
  have hx' : 0 < ∑ l : Fin (Fintype.card α), x' l := hsum_x.symm ▸ hx
  have hq'_nn : ∀ l, 0 ≤ q' l := fun l ↦ hq_nn (e l)
  have hq'_sum : ∑ l : Fin (Fintype.card α), q' l = 1 := by
    simpa only [q'] using (Equiv.sum_comp e q).trans hq_sum
  have hq'_supp : ∀ l, x' l ≠ 0 → 0 < q' l := fun l hl ↦ hq_supp (e l) hl
  have hmle := Ch14.multinomial_mle_maximizes_logLik x' hx' hq'_nn hq'_sum hq'_supp
  have hfilt (f : Fin (Fintype.card α) → ℝ) :
      ∑ l ∈ Finset.univ.filter (fun l : Fin (Fintype.card α) ↦ x' l ≠ 0),
          (x' l : ℝ) * Real.log (f l) =
        ∑ l : Fin (Fintype.card α), (x' l : ℝ) * Real.log (f l) := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun l _ hl ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hl
    simp [hl]
  rw [hfilt q', hfilt (Ch14.multinomialMLE x' (∑ l, x' l))] at hmle
  have hL : ∑ a : α, (x a : ℝ) * Real.log (q a) =
      ∑ l : Fin (Fintype.card α), (x' l : ℝ) * Real.log (q' l) :=
    (Equiv.sum_comp e fun a ↦ (x a : ℝ) * Real.log (q a)).symm
  have hR :
      ∑ a : α, (x a : ℝ) * Real.log ((x a : ℝ) / ((∑ b : α, x b : ℕ) : ℝ)) =
        ∑ l : Fin (Fintype.card α),
          (x' l : ℝ) * Real.log (Ch14.multinomialMLE x' (∑ l', x' l') l) := by
    rw [← Equiv.sum_comp e fun a ↦
      (x a : ℝ) * Real.log ((x a : ℝ) / ((∑ b : α, x b : ℕ) : ℝ))]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [Ch14.multinomialMLE, x', hsum_x]
  rw [hL, hR]
  exact hmle

/-- **Independence-Model Multinomial MLE for Contingency Tables** (Wasserman, §§15.2–15.3):
under the null hypothesis `p_{ij} = r_i c_j` of independent row and column marginals `r, c`, the
independence expected proportions `E_{ij} / n = (R_i / n)(C_j / n)` maximize the multinomial
log-likelihood `∑_{i, j} X_{ij} log(r_i c_j)`. -/
theorem multinomial_independence_mle_maximizes_logLik {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : ι → κ → ℕ) (hX : 0 < ∑ i : ι, ∑ j : κ, X i j)
    {r : ι → ℝ} {c : κ → ℝ} (hr_nn : ∀ i, 0 ≤ r i) (hr_sum : ∑ i : ι, r i = 1)
    (hc_nn : ∀ j, 0 ≤ c j) (hc_sum : ∑ j : κ, c j = 1)
    (hr_supp : ∀ i, (∑ j : κ, X i j) ≠ 0 → 0 < r i)
    (hc_supp : ∀ j, (∑ i : ι, X i j) ≠ 0 → 0 < c j) :
    let Xℝ : ι → κ → ℝ := fun i j ↦ (X i j : ℝ)
    let n : ℝ := ((∑ i : ι, ∑ j : κ, X i j : ℕ) : ℝ)
    ∑ i : ι, ∑ j : κ, Xℝ i j * Real.log (r i * c j) ≤
      ∑ i : ι, ∑ j : κ, Xℝ i j * Real.log (expectedCount Xℝ i j / n) := by
  intro Xℝ n
  let R : ι → ℕ := fun i ↦ ∑ j : κ, X i j
  let C : κ → ℕ := fun j ↦ ∑ i : ι, X i j
  have hsum_R : ∑ i : ι, R i = ∑ i : ι, ∑ j : κ, X i j := rfl
  have hsum_C : ∑ j : κ, C j = ∑ i : ι, ∑ j : κ, X i j := Finset.sum_comm
  have hn_pos : 0 < n := Nat.cast_pos.mpr hX
  have htot : tableTotal Xℝ = n := by
    simp only [tableTotal, Xℝ, n, Nat.cast_sum]
  have hrow_sum (i : ι) : ∑ j : κ, Xℝ i j = (R i : ℝ) := by
    simp only [Xℝ, R, Nat.cast_sum]
  have hcol_sum (j : κ) : ∑ i : ι, Xℝ i j = (C j : ℝ) := by
    simp only [Xℝ, C, Nat.cast_sum]
  have hrow_eq (i : ι) : rowSum Xℝ i = (R i : ℝ) := hrow_sum i
  have hcol_eq (j : κ) : colSum Xℝ j = (C j : ℝ) := hcol_sum j
  have h_lhs_split :
      ∑ i : ι, ∑ j : κ, Xℝ i j * Real.log (r i * c j) =
        ∑ i : ι, (R i : ℝ) * Real.log (r i) + ∑ j : κ, (C j : ℝ) * Real.log (c j) := by
    have hpt (i : ι) (j : κ) :
        Xℝ i j * Real.log (r i * c j) = Xℝ i j * Real.log (r i) + Xℝ i j * Real.log (c j) := by
      by_cases hij : X i j = 0
      · simp [Xℝ, hij]
      · have hri_ne : R i ≠ 0 := fun h0 ↦ hij <| by
          have := Finset.sum_eq_zero_iff.mp h0 j (Finset.mem_univ j)
          exact this
        have hcj_ne : C j ≠ 0 := fun h0 ↦ hij <| by
          have := Finset.sum_eq_zero_iff.mp h0 i (Finset.mem_univ i)
          exact this
        rw [Real.log_mul (hr_supp i hri_ne).ne' (hc_supp j hcj_ne).ne', mul_add]
    simp_rw [hpt, Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_mul, hrow_sum]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_mul, hcol_sum]
  have h_rhs_split :
      ∑ i : ι, ∑ j : κ, Xℝ i j * Real.log (expectedCount Xℝ i j / n) =
        ∑ i : ι, (R i : ℝ) * Real.log ((R i : ℝ) / n) +
          ∑ j : κ, (C j : ℝ) * Real.log ((C j : ℝ) / n) := by
    have hpt (i : ι) (j : κ) :
        Xℝ i j * Real.log (expectedCount Xℝ i j / n) =
          Xℝ i j * Real.log ((R i : ℝ) / n) + Xℝ i j * Real.log ((C j : ℝ) / n) := by
      by_cases hij : X i j = 0
      · simp [Xℝ, hij]
      · have hri_pos : 0 < (R i : ℝ) := Nat.cast_pos.mpr <| Nat.pos_of_ne_zero fun h0 ↦
          hij (Finset.sum_eq_zero_iff.mp h0 j (Finset.mem_univ j))
        have hcj_pos : 0 < (C j : ℝ) := Nat.cast_pos.mpr <| Nat.pos_of_ne_zero fun h0 ↦
          hij (Finset.sum_eq_zero_iff.mp h0 i (Finset.mem_univ i))
        have hexp_eq :
            expectedCount Xℝ i j / n = ((R i : ℝ) / n) * ((C j : ℝ) / n) := by
          rw [expectedCount, hrow_eq, hcol_eq, htot]
          field_simp [hn_pos.ne']
        rw [hexp_eq, Real.log_mul (div_pos hri_pos hn_pos).ne' (div_pos hcj_pos hn_pos).ne',
          mul_add]
    simp_rw [hpt, Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_mul, hrow_sum]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_mul, hcol_sum]
  rw [h_lhs_split, h_rhs_split]
  refine add_le_add ?_ ?_
  · simpa only [n, ← hsum_R] using
      multinomial_mle_maximizes_logLik_fintype R (hsum_R.symm ▸ hX) hr_nn hr_sum hr_supp
  · simpa only [n, ← hsum_C] using
      multinomial_mle_maximizes_logLik_fintype C (hsum_C.symm ▸ hX) hc_nn hc_sum hc_supp

/-- **LRT Statistic Derivation via Multinomial Log-Likelihood Ratio** (Wasserman, Theorem 15.3):
twice the difference between the unrestricted multinomial log-likelihood at `p̂_{ij} = X_{ij} / n`
and the independence-model maximized log-likelihood at `p̂_{0,ij} = E_{ij} / n` equals
`lrtStatistic X`. -/
theorem lrtStatistic_eq_two_mul_logLik_sub {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : ι → κ → ℕ) (hX : 0 < ∑ i : ι, ∑ j : κ, X i j) :
    let Xℝ : ι → κ → ℝ := fun i j ↦ (X i j : ℝ)
    let n : ℝ := ((∑ i : ι, ∑ j : κ, X i j : ℕ) : ℝ)
    2 * (∑ i : ι, ∑ j : κ, Xℝ i j * Real.log (Xℝ i j / n) -
      ∑ i : ι, ∑ j : κ, Xℝ i j * Real.log (expectedCount Xℝ i j / n)) =
      lrtStatistic Xℝ := by
  intro Xℝ n
  have hn_pos : 0 < n := Nat.cast_pos.mpr hX
  have htot : tableTotal Xℝ = n := by
    simp only [tableTotal, Xℝ, n, Nat.cast_sum]
  rw [← Finset.sum_sub_distrib, lrtStatistic]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : X i j = 0
  · simp [Xℝ, hij]
  · have hx_pos : 0 < Xℝ i j := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hij)
    have hrow_pos : 0 < rowSum Xℝ i := by
      change (0 : ℝ) < ∑ b : κ, (X i b : ℝ)
      exact hx_pos.trans_le
        (Finset.single_le_sum (fun b _ ↦ Nat.cast_nonneg (X i b)) (Finset.mem_univ j))
    have hcol_pos : 0 < colSum Xℝ j := by
      change (0 : ℝ) < ∑ a : ι, (X a j : ℝ)
      exact hx_pos.trans_le
        (Finset.single_le_sum (fun a _ ↦ Nat.cast_nonneg (X a j)) (Finset.mem_univ i))
    have hE_pos : 0 < expectedCount Xℝ i j := by
      rw [expectedCount, htot]
      exact div_pos (mul_pos hrow_pos hcol_pos) hn_pos
    rw [← mul_sub, Real.log_div hx_pos.ne' hn_pos.ne', Real.log_div hE_pos.ne' hn_pos.ne',
      sub_sub_sub_cancel_right, ← Real.log_div hx_pos.ne' hE_pos.ne']

private theorem tendsto_prob_gt_chiSquaredQuantile_indexed
    {Ωn : ℕ → Type*} [∀ n, MeasurableSpace (Ωn n)]
    {P : ∀ n, Measure (Ωn n)} [∀ n, IsProbabilityMeasure (P n)]
    {T : ∀ n, Ωn n → ℝ} {df α : ℝ} (hdf : 0 < df) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hT : let : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure df) :=
        TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hdf.le
      TendstoInDistribution T atTop (id : ℝ → ℝ) P
        (TauCeti.Probability.chiSquaredMeasure df)) :
    Tendsto (fun n ↦ (P n).real {ω | Ch10.chiSquaredQuantile df (1 - α) < T n ω})
      atTop (𝓝 α) := by
  let : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure df) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hdf.le
  let c : ℝ := Ch10.chiSquaredQuantile df (1 - α)
  let s : Set ℝ := Set.Ioi c
  have hfront : ((TauCeti.Probability.chiSquaredMeasure df).map (id : ℝ → ℝ)) (frontier s) = 0 := by
    rw [Measure.map_id, frontier_Ioi]
    exact TauCeti.Probability.chiSquaredMeasure_singleton hdf c
  have hlim := MeasureTheory.ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    hT.tendsto hfront
  have hreal := (ENNReal.tendsto_toReal
    (measure_ne_top ((TauCeti.Probability.chiSquaredMeasure df).map (id : ℝ → ℝ)) s)).comp hlim
  have hmass : (((TauCeti.Probability.chiSquaredMeasure df).map (id : ℝ → ℝ)) s).toReal = α := by
    rw [← measureReal_def, Measure.map_id]
    change (TauCeti.Probability.chiSquaredMeasure df).real (Set.Ioi c) = α
    rw [← Set.compl_Iic, measureReal_compl measurableSet_Iic, measureReal_def, measure_univ,
      ENNReal.toReal_one, ← ProbabilityTheory.cdf_eq_real]
    have hcdf := Ch10.cdf_chiSquaredQuantile hdf (u := 1 - α)
      ⟨by linarith [hα.2], by linarith [hα.1]⟩
    change 1 - ProbabilityTheory.cdf (TauCeti.Probability.chiSquaredMeasure df)
      (Ch10.chiSquaredQuantile df (1 - α)) = α
    rw [hcdf]
    ring
  rw [hmass] at hreal
  refine hreal.congr fun n ↦ ?_
  change ((P n).map (T n)).real s = (P n).real {ω | c < T n ω}
  rw [measureReal_def, Measure.map_apply_of_aemeasurable (hT.forall_aemeasurable n)
    measurableSet_Ioi]
  rfl

/-- **Asymptotic Level-`α` 2×2 Pearson `χ²` Test for Independence** (Wasserman, Theorem 15.4):
on arbitrary probability spaces `(Ωₙ, Pₙ)` with `Nₙ ~ Multinomial(n, p)` under a strictly
positive independent 2×2 distribution `p`, rejecting `H₀` when `pearsonChiSq Nₙ > χ²_{1, 1 - α}`
has asymptotic type I error probability `α`. -/
theorem pearsonChiSqTest2x2_asymptotic_size_of_hasLaw
    {Ωn : ℕ → Type*} [∀ n, MeasurableSpace (Ωn n)]
    {P : ∀ n, Measure (Ωn n)} [∀ n, IsProbabilityMeasure (P n)]
    (p : StdSimplex NNReal (Fin 4)) (hp : ∀ i : Fin 4, 0 < (p.weights i : ℝ))
    (hindep_tbl : ∀ i j : Fin 2,
      simplexToTable p i j = rowSum (simplexToTable p) i * colSum (simplexToTable p) j)
    {N : ∀ n, Ωn n → Fin 4 → ℕ}
    (hN : ∀ n, HasLaw (N n) (TauCeti.Probability.multinomialMeasure n p) (P n))
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n ↦ (P n).real {ω | Ch10.chiSquaredQuantile 1 (1 - α) <
      pearsonChiSq (fin4ToTable fun k ↦ (N n ω k : ℝ))}) atTop (𝓝 α) := by
  let : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure zero_le_one
  have hW : HasLaw (id : ℝ → ℝ) (TauCeti.Probability.chiSquaredMeasure 1)
      (TauCeti.Probability.chiSquaredMeasure 1) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  exact tendsto_prob_gt_chiSquaredQuantile_indexed zero_lt_one hα
    (pearsonChiSq_asymptotically_chiSq_of_hasLaw p hp hindep_tbl hN hW)

/-- **Asymptotic Level-`α` 2×2 Likelihood Ratio Test for Independence** (Wasserman, Theorem 15.3):
on arbitrary probability spaces `(Ωₙ, Pₙ)` with `Nₙ ~ Multinomial(n, p)` under a strictly
positive independent 2×2 distribution `p`, rejecting `H₀` when `lrtStatistic Nₙ > χ²_{1, 1 - α}`
has asymptotic type I error probability `α`. -/
theorem lrtTest2x2_asymptotic_size_of_hasLaw
    {Ωn : ℕ → Type*} [∀ n, MeasurableSpace (Ωn n)]
    {P : ∀ n, Measure (Ωn n)} [∀ n, IsProbabilityMeasure (P n)]
    (p : StdSimplex NNReal (Fin 4)) (hp : ∀ i : Fin 4, 0 < (p.weights i : ℝ))
    (hindep_tbl : ∀ i j : Fin 2,
      simplexToTable p i j = rowSum (simplexToTable p) i * colSum (simplexToTable p) j)
    {N : ∀ n, Ωn n → Fin 4 → ℕ}
    (hN : ∀ n, HasLaw (N n) (TauCeti.Probability.multinomialMeasure n p) (P n))
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n ↦ (P n).real {ω | Ch10.chiSquaredQuantile 1 (1 - α) <
      lrtStatistic (fin4ToTable fun k ↦ (N n ω k : ℝ))}) atTop (𝓝 α) := by
  let : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure zero_le_one
  have hW : HasLaw (id : ℝ → ℝ) (TauCeti.Probability.chiSquaredMeasure 1)
      (TauCeti.Probability.chiSquaredMeasure 1) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  exact tendsto_prob_gt_chiSquaredQuantile_indexed zero_lt_one hα
    (lrtStatistic_asymptotically_chiSq_of_hasLaw p hp hindep_tbl hN hW)

/-- **Four-Cell Multinomial Likelihood Function** for positive 2×2 count tables (Wasserman,
Theorem 15.6): `L(q; x) = ∏_{i ∈ Fin 4} q_i^{x_i}`. -/
noncomputable def multinomialLikelihood4
    (q : {q : Fin 4 → ℝ // (∀ i, 0 < q i) ∧ ∑ i, q i = 1})
    (x : {x : Fin 4 → ℕ // ∀ i, 0 < x i}) : ℝ :=
  ∏ i : Fin 4, (q.val i) ^ (x.val i)

/-- **Four-Cell Multinomial MLE `p̂_i = X_i / n`** packaged on the positive simplex (Wasserman,
Theorems 14.5 & 15.6). -/
noncomputable def multinomialMLE4 (x : {x : Fin 4 → ℕ // ∀ i, 0 < x i}) :
    {q : Fin 4 → ℝ // (∀ i, 0 < q i) ∧ ∑ i, q i = 1} :=
  let n : ℕ := ∑ l : Fin 4, x.val l
  have hn_pos : 0 < n := by
    refine Nat.lt_of_lt_of_le (x.property 0) ?_
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ 0)
  ⟨Ch14.multinomialMLE x.val n,
    ⟨fun i ↦ div_pos (Nat.cast_pos.mpr (x.property i)) (Nat.cast_pos.mpr hn_pos),
      Ch14.multinomialMLE_sum_eq_one x.val hn_pos⟩⟩

/-- **Maximality of `multinomialMLE4`** (Wasserman, Theorems 14.5 & 15.6):
`multinomialMLE4` satisfies `Ch09.IsMLE multinomialLikelihood4`. -/
theorem multinomialMLE4_isMLE : Ch09.IsMLE multinomialLikelihood4 multinomialMLE4 := by
  intro x q
  have hn_pos : 0 < ∑ l : Fin 4, x.val l :=
    Nat.lt_of_lt_of_le (x.property 0) <| Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ 0)
  have hmle := Ch14.multinomial_mle_maximizes_logLik x.val hn_pos
    (fun i ↦ (q.property.left i).le) q.property.right (fun i _ ↦ q.property.left i)
  have hfilt : Finset.univ.filter (fun i : Fin 4 ↦ x.val i ≠ 0) = Finset.univ :=
    Finset.filter_true_of_mem fun i _ ↦ (x.property i).ne'
  rw [hfilt] at hmle
  have hexp (u : Fin 4 → ℝ) (hu : ∀ i, 0 < u i) :
      ∏ i : Fin 4, (u i) ^ (x.val i) =
        Real.exp (∑ i : Fin 4, (x.val i : ℝ) * Real.log (u i)) := by
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Real.log_pow, Real.exp_log (pow_pos (hu i) _)]
  simp only [multinomialLikelihood4]
  rw [hexp q.val q.property.left, hexp (multinomialMLE4 x).val (multinomialMLE4 x).property.left]
  exact Real.exp_le_exp.mpr hmle

/-- **Plug-In Odds Ratio `ψ̂` Equals Odds Ratio of Multinomial MLE `p̂`** (Wasserman,
Theorem 15.6). -/
theorem oddsRatio_multinomialMLE_eq (x : Fin 4 → ℕ) (hx : 0 < ∑ l : Fin 4, x l) :
    oddsRatio (fin4ToTable (Ch14.multinomialMLE x (∑ l : Fin 4, x l))) =
      oddsRatio (fin4ToTable fun k ↦ (x k : ℝ)) := by
  have hn_ne : ((∑ l : Fin 4, x l : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr hx).ne'
  have hsc :
      fin4ToTable (Ch14.multinomialMLE x (∑ l : Fin 4, x l)) =
        fun i j ↦ ((∑ l : Fin 4, x l : ℕ) : ℝ)⁻¹ * fin4ToTable (fun k ↦ (x k : ℝ)) i j := by
    ext i j
    simp only [fin4ToTable, Ch14.multinomialMLE, div_eq_inv_mul]
  rw [hsc]
  exact oddsRatio_const_mul (inv_ne_zero hn_ne) _

/-- **Plug-In Log-Odds Ratio `γ̂` Equals Log-Odds Ratio of Multinomial MLE `p̂`** (Wasserman,
Theorem 15.6). -/
theorem logOddsRatio_multinomialMLE_eq (x : Fin 4 → ℕ) (hx : 0 < ∑ l : Fin 4, x l) :
    logOddsRatio (fin4ToTable (Ch14.multinomialMLE x (∑ l : Fin 4, x l))) =
      logOddsRatio (fin4ToTable fun k ↦ (x k : ℝ)) := by
  simp only [logOddsRatio, oddsRatio_multinomialMLE_eq x hx]

/-- **MLE Equivariance for the 2×2 Odds Ratio `ψ̂`** (Wasserman, Theorems 9.14 & 15.6):
via `Ch09.profileLikelihood`, `ψ̂ = (X₀₀ X₁₁)/(X₀₁ X₁₀)` is an MLE of the profile likelihood
induced from `multinomialLikelihood4` by `q ↦ oddsRatio (fin4ToTable q)`. -/
theorem oddsRatio_isMLE_profileLikelihood :
    Ch09.IsMLE
      (Ch09.profileLikelihood multinomialLikelihood4 fun q ↦ oddsRatio (fin4ToTable q.val))
      fun x ↦ oddsRatio (fin4ToTable fun k ↦ (x.val k : ℝ)) := by
  have heq :
      (fun x : {x : Fin 4 → ℕ // ∀ i, 0 < x i} ↦
          oddsRatio (fin4ToTable (multinomialMLE4 x).val)) =
        fun x ↦ oddsRatio (fin4ToTable fun k ↦ (x.val k : ℝ)) := by
    ext x
    have hn_pos : 0 < ∑ l : Fin 4, x.val l :=
      Nat.lt_of_lt_of_le (x.property 0) <| Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ 0)
    exact oddsRatio_multinomialMLE_eq x.val hn_pos
  rw [← heq]
  exact Ch09.isMLE_profileLikelihood_of_nonneg multinomialMLE4_isMLE
    (fun x ↦ Finset.prod_nonneg fun i _ ↦
      (pow_pos ((multinomialMLE4 x).property.left i) _).le) _

/-- **MLE Equivariance for the 2×2 Log-Odds Ratio `γ̂`** (Wasserman, Theorems 9.14 & 15.6):
via `Ch09.profileLikelihood`, `γ̂ = log ψ̂` is an MLE of the profile likelihood induced from
`multinomialLikelihood4` by `q ↦ logOddsRatio (fin4ToTable q)`. -/
theorem logOddsRatio_isMLE_profileLikelihood :
    Ch09.IsMLE
      (Ch09.profileLikelihood multinomialLikelihood4 fun q ↦ logOddsRatio (fin4ToTable q.val))
      fun x ↦ logOddsRatio (fin4ToTable fun k ↦ (x.val k : ℝ)) := by
  have heq :
      (fun x : {x : Fin 4 → ℕ // ∀ i, 0 < x i} ↦
          logOddsRatio (fin4ToTable (multinomialMLE4 x).val)) =
        fun x ↦ logOddsRatio (fin4ToTable fun k ↦ (x.val k : ℝ)) := by
    ext x
    have hn_pos : 0 < ∑ l : Fin 4, x.val l :=
      Nat.lt_of_lt_of_le (x.property 0) <| Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ 0)
    exact logOddsRatio_multinomialMLE_eq x.val hn_pos
  rw [← heq]
  exact Ch09.isMLE_profileLikelihood_of_nonneg multinomialMLE4_isMLE
    (fun x ↦ Finset.prod_nonneg fun i _ ↦
      (pow_pos ((multinomialMLE4 x).property.left i) _).le) _

end HasLawMultinomial2x2

section TwoSampleKSLimit

/-! ### Part 0: Core Definitions and Measurability -/

/-- **Kolmogorov–Smirnov Limiting CDF** (Wasserman, Theorem 15.12):
`K(t) = 1 - 2 ∑_{j=1}^∞ (-1)^{j-1} exp(-2 j² t²)` for `t > 0`, and `0` for `t ≤ 0`. -/
noncomputable def kolmogorovCDF (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else
    1 - 2 * ∑' j : ℕ, ((-1 : ℝ) ^ j) * Real.exp (-2 * ((j + 1 : ℕ) : ℝ) ^ 2 * t ^ 2)

/-- **Supremum Norm Functional on `C(unitInterval, ℝ)`**:
`γ ↦ ‖γ‖ = sup_{t ∈ [0, 1]} |γ(t)|` for paths of the standard Brownian bridge. -/
noncomputable def brownianBridgeSup (γ : C(unitInterval, ℝ)) : ℝ := ‖γ‖

/-- **Scaled Two-Sample Kolmogorov–Smirnov Statistic** (Wasserman, Theorem 15.12):
`√((n₁ + 1)(n₂ + 1) / (n₁ + n₂ + 2)) * sup_x |F̂₁(x) - F̂₂(x)|`. -/
noncomputable def ksTwoSampleScaled {n₁ n₂ : ℕ}
    (x₁ : Fin (n₁ + 1) → ℝ) (x₂ : Fin (n₂ + 1) → ℝ) : ℝ :=
  √(((n₁ + 1 : ℝ) * (n₂ + 1 : ℝ)) / ((n₁ + 1 : ℝ) + (n₂ + 1 : ℝ))) *
    ksTwoSampleDist x₁ x₂

/-- **Scaled One-Sample Kolmogorov–Smirnov Statistic** against a reference measure `ν`:
`√(n + 1) * sup_x |F̂ₙ(x) - F_ν(x)|`. -/
noncomputable def ksOneSampleScaled {n : ℕ}
    (x : Fin (n + 1) → ℝ) (ν : Measure ℝ) : ℝ :=
  √((n + 1 : ℝ)) *
    ProbabilityTheory.kolmogorovDist
      (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) ν

theorem measurable_brownianBridgeSup : Measurable brownianBridgeSup :=
  continuous_norm.measurable

theorem aemeasurable_ksTwoSampleDist {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X₁ X₂ : ℕ → Ω → ℝ} (hX₁ : ∀ i, AEMeasurable (X₁ i) μ)
    (hX₂ : ∀ j, AEMeasurable (X₂ j) μ) (n₁ n₂ : ℕ) :
    AEMeasurable
      (fun ω ↦ ksTwoSampleDist (fun i : Fin (n₁ + 1) ↦ X₁ i ω)
        (fun j : Fin (n₂ + 1) ↦ X₂ j ω)) μ := by
  let Y₁ : ℕ → Ω → ℝ := fun i ↦ (hX₁ i).mk (X₁ i)
  let Y₂ : ℕ → Ω → ℝ := fun j ↦ (hX₂ j).mk (X₂ j)
  have hY₁m : ∀ i, Measurable (Y₁ i) := fun i ↦ (hX₁ i).measurable_mk
  have hY₂m : ∀ j, Measurable (Y₂ j) := fun j ↦ (hX₂ j).measurable_mk
  have hY₁ae : ∀ i : Fin (n₁ + 1), X₁ i =ᵐ[μ] Y₁ i := fun i ↦ (hX₁ i).ae_eq_mk
  have hY₂ae : ∀ j : Fin (n₂ + 1), X₂ j =ᵐ[μ] Y₂ j := fun j ↦ (hX₂ j).ae_eq_mk
  have hae :
      (fun ω ↦ ksTwoSampleDist (fun i : Fin (n₁ + 1) ↦ X₁ i ω)
          (fun j : Fin (n₂ + 1) ↦ X₂ j ω)) =ᵐ[μ]
        (fun ω ↦ ksTwoSampleDist (fun i : Fin (n₁ + 1) ↦ Y₁ i ω)
          (fun j : Fin (n₂ + 1) ↦ Y₂ j ω)) := by
    filter_upwards [ae_all_iff.mpr hY₁ae, ae_all_iff.mpr hY₂ae] with ω hω₁ hω₂
    have hfx : (fun i : Fin (n₁ + 1) ↦ X₁ i ω) = (fun i : Fin (n₁ + 1) ↦ Y₁ i ω) :=
      funext fun i ↦ hω₁ i
    have hfy : (fun j : Fin (n₂ + 1) ↦ X₂ j ω) = (fun j : Fin (n₂ + 1) ↦ Y₂ j ω) :=
      funext fun j ↦ hω₂ j
    rw [hfx, hfy]
  exact (measurable_ksTwoSampleDist hY₁m hY₂m n₁ n₂).aemeasurable.congr hae.symm

theorem aemeasurable_ksTwoSampleScaled {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X₁ X₂ : ℕ → Ω → ℝ} (hX₁ : ∀ i, AEMeasurable (X₁ i) μ)
    (hX₂ : ∀ j, AEMeasurable (X₂ j) μ) (n₁ n₂ : ℕ) :
    AEMeasurable
      (fun ω ↦ ksTwoSampleScaled (fun i : Fin (n₁ + 1) ↦ X₁ i ω)
        (fun j : Fin (n₂ + 1) ↦ X₂ j ω)) μ :=
  (aemeasurable_ksTwoSampleDist hX₁ hX₂ n₁ n₂).const_mul _

theorem aemeasurable_ksOneSampleScaled {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) μ) (n : ℕ) (ν : Measure ℝ) :
    AEMeasurable
      (fun ω ↦ ksOneSampleScaled (fun i : Fin (n + 1) ↦ X i ω) ν) μ := by
  have heq : (fun ω ↦ ksOneSampleScaled (fun i : Fin (n + 1) ↦ X i ω) ν) =
      fun ω ↦ √((n + 1 : ℝ)) * ProbabilityTheory.kolmogorovDist
        (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure ℝ) ν := by
    ext ω
    have hm :
        TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin (n + 1) ↦ X i ω) =
          TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n := by
      apply ProbabilityMeasure.toMeasure_injective
      rw [TauCeti.Probability.empiricalMeasure_toMeasure,
        TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, Fintype.card_fin]
      exact Fin.sum_univ_eq_sum_range
        (fun i ↦ (((n + 1 : ℕ) : ℝ≥0∞)⁻¹ • Measure.dirac (X i ω))) (n + 1)
    simp only [ksOneSampleScaled, hm]
  rw [heq]
  exact (Ch07.aemeasurable_kolmogorovDist_empirical hX n ν).const_mul _

/-! ### Part A: Equal-Sample Combinatorial Reflection Formula and Kolmogorov Series -/

/-- Signed lattice walk `2 |S ∩ [0, k)| - k` at step `k` for a subset `S ⊆ Fin (2 * m)`. -/
def latticeBridgeWalk {m : ℕ} (S : Finset (Fin (2 * m))) (k : ℕ) : ℤ :=
  2 * ((S.filter fun i : Fin (2 * m) ↦ i.val < k).card : ℤ) - (k : ℤ)

/-- Count of balanced subsets `S ⊆ Fin (2 * m)` (`|S| = m`) whose signed lattice walk
stays strictly inside `(-c, c)` at every step `0 ≤ k ≤ 2 * m`. -/
def latticeBridgeGoodCount (m c : ℕ) : ℕ :=
  ((Finset.univ : Finset (Finset (Fin (2 * m)))).filter fun S ↦
    S.card = m ∧ ∀ k ≤ 2 * m, |latticeBridgeWalk S k| < (c : ℤ)).card

private lemma latticeBridgeWalk_zero {m : ℕ} (S : Finset (Fin (2 * m))) :
    latticeBridgeWalk S 0 = 0 := by
  simp [latticeBridgeWalk]

private lemma latticeBridgeWalk_two_mul {m : ℕ} (S : Finset (Fin (2 * m))) :
    latticeBridgeWalk S (2 * m) = 2 * (S.card : ℤ) - 2 * (m : ℤ) := by
  have hflt : (S.filter fun i : Fin (2 * m) ↦ i.val < 2 * m) = S := by
    ext i
    simp
  simp only [latticeBridgeWalk, hflt]
  push_cast
  ring

private lemma latticeBridgeWalk_succ {m : ℕ} (S : Finset (Fin (2 * m))) {k : ℕ}
    (hk : k < 2 * m) :
    latticeBridgeWalk S (k + 1) =
      latticeBridgeWalk S k + if ⟨k, hk⟩ ∈ S then 1 else -1 := by
  let i₀ : Fin (2 * m) := ⟨k, hk⟩
  by_cases hi : i₀ ∈ S
  · have hflt : (S.filter fun i : Fin (2 * m) ↦ i.val < k + 1) =
        insert i₀ (S.filter fun i : Fin (2 * m) ↦ i.val < k) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hiS, hlt⟩
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hlt' | heq
        · exact Or.inr ⟨hiS, hlt'⟩
        · exact Or.inl (Fin.ext heq)
      · rintro (rfl | ⟨hiS, hlt⟩)
        · exact ⟨hi, Nat.lt_succ_self k⟩
        · exact ⟨hiS, Nat.lt_succ_of_lt hlt⟩
    have hnot : i₀ ∉ S.filter fun i : Fin (2 * m) ↦ i.val < k := by
      intro hm
      have hlt := (Finset.mem_filter.mp hm).right
      change k < k at hlt
      omega
    have hii : (⟨k, hk⟩ : Fin (2 * m)) ∈ S := hi
    rw [latticeBridgeWalk, hflt, Finset.card_insert_of_notMem hnot]
    simp only [hii, ↓reduceIte, latticeBridgeWalk]
    push_cast
    ring
  · have hflt : (S.filter fun i : Fin (2 * m) ↦ i.val < k + 1) =
        S.filter fun i : Fin (2 * m) ↦ i.val < k := by
      ext i
      simp only [Finset.mem_filter]
      refine ⟨fun ⟨hS, hlt⟩ ↦ ⟨hS, ?_⟩, fun ⟨hS, hlt⟩ ↦ ⟨hS, by omega⟩⟩
      by_contra hge
      have hval : i.val = k := by omega
      exact hi ((Fin.ext hval : i = i₀) ▸ hS)
    have hii : (⟨k, hk⟩ : Fin (2 * m)) ∉ S := hi
    rw [latticeBridgeWalk, hflt]
    simp only [hii, ↓reduceIte, latticeBridgeWalk]
    push_cast
    ring

private def reflectTail {m : ℕ} (k₀ : ℕ) (S : Finset (Fin (2 * m))) : Finset (Fin (2 * m)) :=
  Finset.univ.filter fun i : Fin (2 * m) ↦ if i.val < k₀ then i ∈ S else i ∉ S

private lemma reflectTail_involutive {m : ℕ} (k₀ : ℕ) (S : Finset (Fin (2 * m))) :
    reflectTail k₀ (reflectTail k₀ S) = S := by
  ext i
  simp only [reflectTail, Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs <;> simp

private lemma latticeBridgeWalk_reflectTail_of_le {m : ℕ} (k₀ : ℕ)
    (S : Finset (Fin (2 * m))) {k : ℕ} (hk : k ≤ k₀) :
    latticeBridgeWalk (reflectTail k₀ S) k = latticeBridgeWalk S k := by
  have hflt :
      ((reflectTail k₀ S).filter fun i : Fin (2 * m) ↦ i.val < k) =
        S.filter fun i : Fin (2 * m) ↦ i.val < k := by
    ext i
    simp only [Finset.mem_filter, reflectTail, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hif, hlt⟩
      have hlt₀ : i.val < k₀ := lt_of_lt_of_le hlt hk
      simp only [hlt₀, ↓reduceIte] at hif
      exact ⟨hif, hlt⟩
    · rintro ⟨hS, hlt⟩
      have hlt₀ : i.val < k₀ := lt_of_lt_of_le hlt hk
      exact ⟨by simp [hlt₀, hS], hlt⟩
  simp only [latticeBridgeWalk, hflt]

private lemma card_filter_fin_lt {N k₀ : ℕ} (hk₀ : k₀ ≤ N) :
    ((Finset.univ : Finset (Fin N)).filter fun i : Fin N ↦ i.val < k₀).card = k₀ := by
  refine (Finset.card_bij
    (t := (Finset.univ : Finset (Fin k₀)))
    (fun i hi ↦ ⟨i.val, (Finset.mem_filter.mp hi).right⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    fun j _ ↦ ⟨⟨j.val, lt_of_lt_of_le j.isLt hk₀⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩).trans (Finset.card_fin k₀)

private lemma card_reflectTail {m : ℕ} (k₀ : ℕ) (hk₀ : k₀ ≤ 2 * m)
    (S : Finset (Fin (2 * m))) :
    ((reflectTail k₀ S).card : ℤ) + (S.card : ℤ) =
      latticeBridgeWalk S k₀ + 2 * (m : ℤ) := by
  let A : Finset (Fin (2 * m)) := S.filter fun i ↦ i.val < k₀
  let B : Finset (Fin (2 * m)) := S.filter fun i ↦ k₀ ≤ i.val
  let Uge : Finset (Fin (2 * m)) := Finset.univ.filter fun i ↦ k₀ ≤ i.val
  let Ult : Finset (Fin (2 * m)) := Finset.univ.filter fun i ↦ i.val < k₀
  have hS_part : S = A ∪ B := by
    ext i
    simp only [A, B, Finset.mem_union, Finset.mem_filter]
    rcases lt_or_ge i.val k₀ with h | h <;> simp [h, not_le.mpr, not_lt.mpr]
  have hAB_disj : Disjoint A B := Finset.disjoint_left.mpr fun i hiA hiB ↦ by
    simp only [A, B, Finset.mem_filter] at hiA hiB
    omega
  have hS_card : S.card = A.card + B.card := by
    rw [hS_part, Finset.card_union_of_disjoint hAB_disj]
  have hU_part : (Finset.univ : Finset (Fin (2 * m))) = Ult ∪ Uge := by
    ext i
    simp only [Ult, Uge, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and]
    exact iff_of_true trivial (lt_or_ge i.val k₀)
  have hU_disj : Disjoint Ult Uge := Finset.disjoint_left.mpr fun i hi1 hi2 ↦ by
    simp only [Ult, Uge, Finset.mem_filter] at hi1 hi2
    omega
  have hUge_card : Uge.card = 2 * m - k₀ := by
    have htot : 2 * m = Ult.card + Uge.card := by
      calc 2 * m = (Finset.univ : Finset (Fin (2 * m))).card := (Finset.card_fin (2 * m)).symm
        _ = (Ult ∪ Uge).card := by rw [hU_part]
        _ = Ult.card + Uge.card := Finset.card_union_of_disjoint hU_disj
    rw [card_filter_fin_lt hk₀] at htot
    omega
  have hRefl_part : reflectTail k₀ S = A ∪ (Uge \ B) := by
    ext i
    simp only [reflectTail, A, B, Uge, Finset.mem_union, Finset.mem_sdiff,
      Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with hlt
    · exact ⟨fun hi ↦ Or.inl ⟨hi, hlt⟩,
        fun h ↦ h.elim And.left fun ⟨hge, _⟩ ↦ (hlt.not_ge hge).elim⟩
    · exact ⟨fun hni ↦ Or.inr ⟨le_of_not_gt hlt, fun ⟨hi, _⟩ ↦ hni hi⟩,
        fun h ↦ h.elim (fun ⟨_, hlt'⟩ ↦ (hlt hlt').elim)
          fun ⟨hge, hnb⟩ hi ↦ hnb ⟨hi, hge⟩⟩
  have hRefl_disj : Disjoint A (Uge \ B) := Finset.disjoint_left.mpr fun i hiA hiC ↦ by
    simp only [A, Uge, Finset.mem_sdiff, Finset.mem_filter] at hiA hiC
    omega
  have hB_sub : B ⊆ Uge := fun i hi ↦ by
    simp only [B, Uge, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.right
  have hRefl_card : (reflectTail k₀ S).card = A.card + (2 * m - k₀ - B.card) := by
    rw [hRefl_part, Finset.card_union_of_disjoint hRefl_disj, Finset.card_sdiff_of_subset hB_sub,
      hUge_card]
  have hB_le : B.card ≤ 2 * m - k₀ := by
    rw [← hUge_card]
    exact Finset.card_le_card hB_sub
  have hwalk : latticeBridgeWalk S k₀ = 2 * (A.card : ℤ) - (k₀ : ℤ) := rfl
  rw [hRefl_card, hS_card, hwalk]
  omega

private lemma neg_one_pow_natAbs (x : ℤ) :
    (-1 : ℤ) ^ x.natAbs = if x % 2 = 0 then 1 else -1 := by
  cases x with
  | ofNat n =>
    simp only [Int.natAbs_natCast, Int.ofNat_eq_natCast]
    rw [neg_one_pow_eq_ite]
    split_ifs with hev hmod
    · rfl
    · obtain ⟨k, hk⟩ := hev; omega
    · exfalso; apply hev; refine ⟨n / 2, by omega⟩
    · rfl
  | negSucc n =>
    have hnat : (Int.negSucc n).natAbs = n + 1 := rfl
    rw [hnat, neg_one_pow_eq_ite, Int.negSucc_eq]
    by_cases hev : Even (n + 1) <;> by_cases hmod : (-((n : ℤ) + 1)) % 2 = 0 <;>
      simp only [hev, hmod, ↓reduceIte]
    · obtain ⟨k, hk⟩ := hev; omega
    · exfalso; apply hev; refine ⟨(n + 1) / 2, by omega⟩

private lemma neg_one_pow_natAbs_sub_eq_neg {ε j : ℤ} (hε : ε = 1 ∨ ε = -1) :
    (-1 : ℤ) ^ (ε - j).natAbs + (-1 : ℤ) ^ j.natAbs = 0 := by
  rw [neg_one_pow_natAbs, neg_one_pow_natAbs]
  rcases hε with rfl | rfl <;> split_ifs <;> omega

/-- **André Reflection Formula for Balanced Lattice Bridges** (Wasserman, Theorem 15.12):
the number of balanced `m`-subsets `S ⊆ Fin (2 * m)` whose partial balance `2 |S ∩ [0, k)| - k`
stays strictly inside `(-c, c)` equals
`∑ j ∈ Icc (-m) m, (-1)^|j| * C(2 * m, m + j * c)` (with out-of-range binomial terms `0`). -/
theorem latticeBridgeGoodCount_eq_alternating_sum (m c : ℕ) (hc : 0 < c) :
    (latticeBridgeGoodCount m c : ℤ) =
      ∑ j ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
        (-1 : ℤ) ^ j.natAbs *
          (if 0 ≤ (m : ℤ) + j * (c : ℤ) then
            (Nat.choose (2 * m) ((m : ℤ) + j * (c : ℤ)).toNat : ℤ)
          else 0) := by
  let U : Finset (ℤ × Finset (Fin (2 * m))) :=
    (Finset.Icc (-(m : ℤ)) (m : ℤ)) ×ˢ
      (Finset.univ : Finset (Finset (Fin (2 * m))))
  let T : Finset (ℤ × Finset (Fin (2 * m))) :=
    U.filter fun p ↦ (p.snd.card : ℤ) = (m : ℤ) + p.fst * (c : ℤ)
  let hitSet (S : Finset (Fin (2 * m))) : Finset ℕ :=
    (Finset.range (2 * m + 1)).filter fun k ↦ (c : ℤ) ≤ |latticeBridgeWalk S k|
  let B : Finset (ℤ × Finset (Fin (2 * m))) :=
    T.filter fun p ↦ 0 < (hitSet p.snd).card
  let G : Finset (ℤ × Finset (Fin (2 * m))) := T \ B
  have hT_split :
      ∑ p ∈ T, (-1 : ℤ) ^ p.fst.natAbs =
        ∑ p ∈ G, (-1 : ℤ) ^ p.fst.natAbs + ∑ p ∈ B, (-1 : ℤ) ^ p.fst.natAbs := by
    have hdisj : Disjoint G B := disjoint_sdiff_self_left
    have hunion : G ∪ B = T := sdiff_union_of_subset (Finset.filter_subset _ _)
    rw [← hunion, Finset.sum_union hdisj]
  have hG_eq : ∑ p ∈ G, (-1 : ℤ) ^ p.fst.natAbs = (latticeBridgeGoodCount m c : ℤ) := by
    let goodSets : Finset (Finset (Fin (2 * m))) :=
      (Finset.univ : Finset (Finset (Fin (2 * m)))).filter fun S ↦
        S.card = m ∧ ∀ k ≤ 2 * m, |latticeBridgeWalk S k| < (c : ℤ)
    have hG_map : G = goodSets.image (fun S ↦ ((0 : ℤ), S)) := by
      ext ⟨j, S⟩
      simp only [G, B, T, U, hitSet, goodSets, Finset.mem_sdiff, Finset.mem_filter,
        Finset.mem_product, Finset.mem_univ, Finset.mem_Icc, Finset.mem_image,
        Finset.card_pos, Finset.Nonempty, Finset.mem_range, and_true, true_and, not_exists,
        not_and, not_le]
      constructor
      · rintro ⟨⟨⟨hjlo, hjhi⟩, hcard⟩, hgood⟩
        have h2m : |latticeBridgeWalk S (2 * m)| < (c : ℤ) :=
          hgood ⟨⟨hjlo, hjhi⟩, hcard⟩ (2 * m) (by omega)
        rw [latticeBridgeWalk_two_mul, hcard] at h2m
        have hj0 : j = 0 := by
          have h1 : |2 * (j * (c : ℤ))| < (c : ℤ) := by
            have heq : 2 * ((m : ℤ) + j * (c : ℤ)) - 2 * (m : ℤ) =
                2 * (j * (c : ℤ)) := by ring
            rwa [heq] at h2m
          by_contra hjne
          have hj1 : 1 ≤ |j| := Int.one_le_abs hjne
          have hc1 : (1 : ℤ) ≤ (c : ℤ) := by omega
          have h2 : 2 * (c : ℤ) ≤ |2 * (j * (c : ℤ))| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ 2),
              abs_of_nonneg (by positivity : (0 : ℤ) ≤ (c : ℤ))]
            nlinarith
          omega
        subst hj0
        exact ⟨S, ⟨by omega, fun k hk ↦ hgood ⟨⟨hjlo, hjhi⟩, hcard⟩ k (by omega)⟩, rfl⟩
      · rintro ⟨S', ⟨hcard', hgood'⟩, heq⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact ⟨⟨⟨by omega, by omega⟩, by simp [hcard']⟩,
          fun _ k hk ↦ hgood' k (by omega)⟩
    rw [hG_map, Finset.sum_image (fun S₁ _ S₂ _ h ↦ (Prod.mk.inj h).right)]
    simp [latticeBridgeGoodCount, goodSets]
  have hhit_ne : ∀ p ∈ B, (hitSet p.snd).Nonempty := fun p hp ↦
    Finset.card_pos.mp (Finset.mem_filter.mp hp).right
  let firstHit (S : Finset (Fin (2 * m))) (hne : (hitSet S).Nonempty) : ℕ :=
    (hitSet S).min' hne
  have hfirst_spec (S : Finset (Fin (2 * m))) (hne : (hitSet S).Nonempty) :
      firstHit S hne ≤ 2 * m ∧ 0 < firstHit S hne ∧
        |latticeBridgeWalk S (firstHit S hne)| = (c : ℤ) := by
    let k₀ := firstHit S hne
    have hk₀_mem : k₀ ∈ hitSet S := Finset.min'_mem (hitSet S) hne
    have hk₀_le : k₀ ≤ 2 * m :=
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk₀_mem).left)
    have hk₀_ge : (c : ℤ) ≤ |latticeBridgeWalk S k₀| :=
      (Finset.mem_filter.mp hk₀_mem).right
    have hk₀_pos : 0 < k₀ := by
      by_contra h0
      have hk0 : k₀ = 0 := by omega
      rw [hk0, latticeBridgeWalk_zero, abs_zero] at hk₀_ge
      omega
    have hk_prev_lt : k₀ - 1 < 2 * m := by omega
    have hk_prev_not : k₀ - 1 ∉ hitSet S := by
      intro hmem
      have hmin : k₀ ≤ k₀ - 1 := Finset.min'_le (hitSet S) (k₀ - 1) hmem
      omega
    have hk_prev_abs : |latticeBridgeWalk S (k₀ - 1)| < (c : ℤ) := by
      by_contra hge
      exact hk_prev_not
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), not_lt.mp hge⟩)
    have hsucc := latticeBridgeWalk_succ S hk_prev_lt
    have hk₀_eq : k₀ - 1 + 1 = k₀ := by omega
    rw [hk₀_eq] at hsucc
    have habs : |latticeBridgeWalk S k₀| = (c : ℤ) := by
      rw [hsucc] at hk₀_ge ⊢
      rw [abs_lt] at hk_prev_abs
      by_cases hmem : (⟨k₀ - 1, hk_prev_lt⟩ : Fin (2 * m)) ∈ S
      · simp only [hmem, ↓reduceIte] at hk₀_ge ⊢
        rcases le_or_gt 0 (latticeBridgeWalk S (k₀ - 1) + 1) with hnn | hneg
        · rw [abs_of_nonneg hnn] at hk₀_ge ⊢; omega
        · rw [abs_of_neg hneg] at hk₀_ge; omega
      · simp only [hmem, ↓reduceIte] at hk₀_ge ⊢
        rcases le_or_gt 0 (latticeBridgeWalk S (k₀ - 1) + -1) with hnn | hneg
        · rw [abs_of_nonneg hnn] at hk₀_ge; omega
        · rw [abs_of_neg hneg] at hk₀_ge ⊢; omega
    exact ⟨hk₀_le, hk₀_pos, habs⟩
  let inv (p : ℤ × Finset (Fin (2 * m))) : ℤ × Finset (Fin (2 * m)) :=
    if hne : (hitSet p.snd).Nonempty then
      let k₀ := firstHit p.snd hne
      let ε : ℤ := if latticeBridgeWalk p.snd k₀ = (c : ℤ) then 1 else -1
      (ε - p.fst, reflectTail k₀ p.snd)
    else p
  have hB_sum : ∑ p ∈ B, (-1 : ℤ) ^ p.fst.natAbs = 0 := by
    refine Finset.sum_involution (fun p _ ↦ inv p) ?_ ?_ ?_ ?_
    · intro p hp
      have hne : (hitSet p.snd).Nonempty := hhit_ne p hp
      simp only [inv, hne, ↓reduceDIte]
      rw [add_comm]
      exact neg_one_pow_natAbs_sub_eq_neg
        (ε := if latticeBridgeWalk p.snd (firstHit p.snd hne) = (c : ℤ) then 1 else -1)
        (j := p.fst) (by split_ifs <;> simp)
    · intro p hp _ heq
      have hne : (hitSet p.snd).Nonempty := hhit_ne p hp
      have hfst : (inv p).fst = p.fst := congrArg Prod.fst heq
      simp only [inv, hne, ↓reduceDIte] at hfst
      have hsum := neg_one_pow_natAbs_sub_eq_neg
        (ε := if latticeBridgeWalk p.snd (firstHit p.snd hne) = (c : ℤ) then 1 else -1)
        (j := p.fst) (by split_ifs <;> simp)
      rw [hfst] at hsum
      have hne0 : (-1 : ℤ) ^ p.fst.natAbs ≠ 0 := by
        rw [neg_one_pow_natAbs]; split_ifs <;> decide
      omega
    · intro p hp
      have hne : (hitSet p.snd).Nonempty := hhit_ne p hp
      have ⟨hk₀_le, _, hk₀_abs⟩ := hfirst_spec p.snd hne
      let k₀ := firstHit p.snd hne
      let ε : ℤ := if latticeBridgeWalk p.snd k₀ = (c : ℤ) then 1 else -1
      have hwalk_eq : latticeBridgeWalk p.snd k₀ = ε * (c : ℤ) := by
        dsimp only [ε]
        split_ifs with hpos
        · rw [hpos, one_mul]
        · have hneg : latticeBridgeWalk p.snd k₀ = -(c : ℤ) := by
            rcases abs_eq (by positivity : (0 : ℤ) ≤ c) |>.mp hk₀_abs with h1 | h1
            · exact (hpos h1).elim
            · exact h1
          rw [hneg]; ring
      have hcard_p : (p.snd.card : ℤ) = (m : ℤ) + p.fst * (c : ℤ) :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hp).left).right
      have hcard_inv :
          ((reflectTail k₀ p.snd).card : ℤ) = (m : ℤ) + (ε - p.fst) * (c : ℤ) := by
        have hrefl := card_reflectTail k₀ hk₀_le p.snd
        rw [hcard_p, hwalk_eq] at hrefl
        linarith
      have hbd1 : (0 : ℤ) ≤ ((reflectTail k₀ p.snd).card : ℤ) := Int.natCast_nonneg _
      have hbd2 : ((reflectTail k₀ p.snd).card : ℤ) ≤ 2 * (m : ℤ) := by
        exact_mod_cast (Finset.card_le_univ (reflectTail k₀ p.snd)).trans_eq
          (Fintype.card_fin (2 * m))
      have hc1 : (1 : ℤ) ≤ (c : ℤ) := by omega
      have hj_lo : -(m : ℤ) ≤ ε - p.fst := by nlinarith
      have hj_hi : ε - p.fst ≤ (m : ℤ) := by nlinarith
      have hmem_hit : k₀ ∈ hitSet (reflectTail k₀ p.snd) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
        rw [latticeBridgeWalk_reflectTail_of_le k₀ p.snd le_rfl, hk₀_abs]
      simp only [inv, hne, ↓reduceDIte]
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hj_lo, hj_hi⟩, Finset.mem_univ _⟩,
          hcard_inv⟩, Finset.card_pos.mpr ⟨k₀, hmem_hit⟩⟩
    · intro p hp
      have hne : (hitSet p.snd).Nonempty := hhit_ne p hp
      let k₀ := firstHit p.snd hne
      have ⟨hk₀_le, _, hk₀_abs⟩ := hfirst_spec p.snd hne
      have hne' : (hitSet (reflectTail k₀ p.snd)).Nonempty :=
        ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by
          rw [latticeBridgeWalk_reflectTail_of_le k₀ p.snd le_rfl, hk₀_abs]⟩⟩
      have hk₀_eq : firstHit (reflectTail k₀ p.snd) hne' = k₀ := by
        refine le_antisymm ?_ ?_
        · refine Finset.min'_le _ _ (Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by omega), ?_⟩)
          rw [latticeBridgeWalk_reflectTail_of_le k₀ p.snd le_rfl, hk₀_abs]
        · refine Finset.le_min' _ _ _ fun k hk ↦ ?_
          by_contra hlt
          have hkle : k ≤ k₀ := (not_le.mp hlt).le
          have hk_hit : k ∈ hitSet p.snd := by
            refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk).left, ?_⟩
            rw [← latticeBridgeWalk_reflectTail_of_le k₀ p.snd hkle]
            exact (Finset.mem_filter.mp hk).right
          exact (not_le.mp hlt).not_ge (Finset.min'_le (hitSet p.snd) k hk_hit)
      have hinv1 : inv p =
          ((if latticeBridgeWalk p.snd k₀ = (c : ℤ) then 1 else -1) - p.fst,
            reflectTail k₀ p.snd) := by
        simp only [inv, hne, ↓reduceDIte, k₀]
      rw [hinv1]
      simp only [inv, hne', ↓reduceDIte]
      rw [hk₀_eq, latticeBridgeWalk_reflectTail_of_le k₀ p.snd le_rfl]
      exact Prod.ext (by ring) (reflectTail_involutive k₀ p.snd)
  have hT_eq :
      ∑ p ∈ T, (-1 : ℤ) ^ p.fst.natAbs =
        ∑ j ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
          (-1 : ℤ) ^ j.natAbs *
            (if 0 ≤ (m : ℤ) + j * (c : ℤ) then
              (Nat.choose (2 * m) ((m : ℤ) + j * (c : ℤ)).toNat : ℤ)
            else 0) := by
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hflt :
        ∑ S : Finset (Fin (2 * m)),
            (if (S.card : ℤ) = (m : ℤ) + j * (c : ℤ) then (-1 : ℤ) ^ j.natAbs else 0) =
          (-1 : ℤ) ^ j.natAbs *
            (((Finset.univ : Finset (Finset (Fin (2 * m)))).filter fun S ↦
              (S.card : ℤ) = (m : ℤ) + j * (c : ℤ)).card : ℤ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hflt]
    congr 1
    split_ifs with hnn
    · have heq :
          ((Finset.univ : Finset (Finset (Fin (2 * m)))).filter fun S ↦
            (S.card : ℤ) = (m : ℤ) + j * (c : ℤ)) =
            (Finset.univ : Finset (Fin (2 * m))).powersetCard
              ((m : ℤ) + j * (c : ℤ)).toNat := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
          Finset.subset_univ]
        omega
      rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    · have hempty :
          ((Finset.univ : Finset (Finset (Fin (2 * m)))).filter fun S ↦
            (S.card : ℤ) = (m : ℤ) + j * (c : ℤ)) = ∅ := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        omega
      rw [hempty, Finset.card_empty, Nat.cast_zero]
  omega

/-- Folded real-valued form of `latticeBridgeGoodCount_eq_alternating_sum` pairing `±j`:
`goodCount m c = C(2m, m) - 2 ∑_{j=1}^m (-1)^{j-1} C(2m, m + j * c)`. -/
theorem latticeBridgeGoodCount_eq_sub (m c : ℕ) (hc : 0 < c) :
    (latticeBridgeGoodCount m c : ℝ) =
      (Nat.choose (2 * m) m : ℝ) -
        2 * ∑ j ∈ Finset.Icc 1 m, ((-1 : ℝ) ^ (j - 1)) *
          (Nat.choose (2 * m) (m + j * c) : ℝ) := by
  have hint := latticeBridgeGoodCount_eq_alternating_sum m c hc
  have hreal : (latticeBridgeGoodCount m c : ℝ) =
      ∑ j ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
        ((-1 : ℝ) ^ j.natAbs) *
          (if 0 ≤ (m : ℤ) + j * (c : ℤ) then
            (Nat.choose (2 * m) ((m : ℤ) + j * (c : ℤ)).toNat : ℝ)
          else 0) := by
    have := congrArg (Int.cast : ℤ → ℝ) hint
    push_cast at this
    exact this
  let f : ℤ → ℝ := fun j ↦
    ((-1 : ℝ) ^ j.natAbs) *
      (if 0 ≤ (m : ℤ) + j * (c : ℤ) then
        (Nat.choose (2 * m) ((m : ℤ) + j * (c : ℤ)).toNat : ℝ)
      else 0)
  have hsplit : Finset.Icc (-(m : ℤ)) (m : ℤ) =
      insert (0 : ℤ) ((Finset.Icc 1 m).image (fun k : ℕ ↦ (k : ℤ)) ∪
        (Finset.Icc 1 m).image (fun k : ℕ ↦ -(k : ℤ))) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨hlo, hhi⟩
      rcases lt_trichotomy j 0 with hj | rfl | hj
      · right; right
        refine ⟨j.natAbs, ⟨by omega, by omega⟩, by omega⟩
      · left; rfl
      · right; left
        refine ⟨j.natAbs, ⟨by omega, by omega⟩, by omega⟩
    · rintro (rfl | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) <;> omega
  have h0not : (0 : ℤ) ∉ (Finset.Icc 1 m).image (fun k : ℕ ↦ (k : ℤ)) ∪
      (Finset.Icc 1 m).image (fun k : ℕ ↦ -(k : ℤ)) := by
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc, not_or, not_exists, not_and]
    constructor <;> intro k hk <;> omega
  have hdisj : Disjoint ((Finset.Icc 1 m).image (fun k : ℕ ↦ (k : ℤ)))
      ((Finset.Icc 1 m).image (fun k : ℕ ↦ -(k : ℤ))) := by
    rw [Finset.disjoint_left]
    simp only [Finset.mem_image, Finset.mem_Icc]
    rintro j ⟨k₁, hk₁, rfl⟩ ⟨k₂, hk₂, hk₂eq⟩
    omega
  rw [hreal]
  change ∑ j ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), f j = _
  rw [hsplit, Finset.sum_insert h0not, Finset.sum_union hdisj,
    Finset.sum_image (fun k₁ _ k₂ _ h ↦ by exact_mod_cast h),
    Finset.sum_image (fun k₁ _ k₂ _ h ↦ by omega)]
  have hf0 : f 0 = (Nat.choose (2 * m) m : ℝ) := by
    simp [f]
  have hfp (k : ℕ) (hk : k ∈ Finset.Icc 1 m) :
      f (k : ℤ) = -(((-1 : ℝ) ^ (k - 1)) * (Nat.choose (2 * m) (m + k * c) : ℝ)) := by
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).left
    have hnn : 0 ≤ (m : ℤ) + (k : ℤ) * (c : ℤ) := by positivity
    have hto : ((m : ℤ) + (k : ℤ) * (c : ℤ)).toNat = m + k * c := by omega
    have hpow : (-1 : ℝ) ^ (k : ℤ).natAbs = -((-1 : ℝ) ^ (k - 1)) := by
      have hk_eq : k = (k - 1) + 1 := by omega
      conv_lhs => rw [Int.natAbs_natCast, hk_eq, pow_succ]
      ring
    simp only [f, hnn, ↓reduceIte, hto, hpow]
    ring
  have hfm (k : ℕ) (hk : k ∈ Finset.Icc 1 m) :
      f (-(k : ℤ)) = -(((-1 : ℝ) ^ (k - 1)) * (Nat.choose (2 * m) (m + k * c) : ℝ)) := by
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).left
    have hpow : (-1 : ℝ) ^ (-(k : ℤ)).natAbs = -((-1 : ℝ) ^ (k - 1)) := by
      have hk_eq : k = (k - 1) + 1 := by omega
      have hna : (-(k : ℤ)).natAbs = k := by simp
      conv_lhs => rw [hna, hk_eq, pow_succ]
      ring
    dsimp only [f]
    rw [hpow]
    split_ifs with hnn
    · have hle : k * c ≤ m := by nlinarith
      have hto : ((m : ℤ) + -(k : ℤ) * (c : ℤ)).toNat = m - k * c := by
        have hkc : (-(k : ℤ)) * (c : ℤ) = -((k * c : ℕ) : ℤ) := by push_cast; ring
        rw [hkc]
        omega
      have hsymm : Nat.choose (2 * m) (m - k * c) = Nat.choose (2 * m) (m + k * c) := by
        rw [← Nat.choose_symm (by omega : m - k * c ≤ 2 * m)]
        congr 1; omega
      rw [hto, hsymm]
      ring
    · have hgt : 2 * m < m + k * c := by nlinarith
      rw [Nat.choose_eq_zero_of_lt hgt]
      simp
  rw [hf0, Finset.sum_congr rfl hfp, Finset.sum_congr rfl hfm]
  simp only [Finset.sum_neg_distrib]
  ring

private lemma choose_two_mul_add_div_eq_prod {m k : ℕ} (hm : 0 < m) (hkm : k ≤ m) :
    (Nat.choose (2 * m) (m + k) : ℝ) / (Nat.choose (2 * m) m : ℝ) =
      ∏ r ∈ Finset.range k, (((m : ℝ) - (r : ℝ)) / ((m : ℝ) + (r : ℝ) + 1)) := by
  have hden_pos : (0 : ℝ) < (Nat.choose (2 * m) m : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  induction k with
  | zero =>
    rw [add_zero, div_self hden_pos.ne', Finset.range_zero, Finset.prod_empty]
  | succ s ih =>
    have hs_lt : s < m := by omega
    have hch := Nat.choose_succ_right_eq (2 * m) (m + s)
    have hsub : 2 * m - (m + s) = m - s := by omega
    rw [hsub] at hch
    have hcast :
        (Nat.choose (2 * m) (m + (s + 1)) : ℝ) * ((m + s + 1 : ℕ) : ℝ) =
          (Nat.choose (2 * m) (m + s) : ℝ) * ((m - s : ℕ) : ℝ) := by
      exact_mod_cast hch
    have hpos1 : ((m : ℝ) + (s : ℝ) + 1) ≠ 0 := by positivity
    have hsubR : ((m - s : ℕ) : ℝ) = (m : ℝ) - (s : ℝ) := Nat.cast_sub hs_lt.le
    have hdiv :
        (Nat.choose (2 * m) (m + (s + 1)) : ℝ) / (Nat.choose (2 * m) m : ℝ) =
          ((Nat.choose (2 * m) (m + s) : ℝ) / (Nat.choose (2 * m) m : ℝ)) *
            (((m : ℝ) - (s : ℝ)) / ((m : ℝ) + (s : ℝ) + 1)) := by
      have h1 :
          (Nat.choose (2 * m) (m + (s + 1)) : ℝ) * ((m : ℝ) + (s : ℝ) + 1) =
            (Nat.choose (2 * m) (m + s) : ℝ) * ((m : ℝ) - (s : ℝ)) := by
        simpa [Nat.cast_add, add_assoc, hsubR] using hcast
      rw [div_mul_div_comm, div_eq_div_iff hden_pos.ne' (mul_ne_zero hden_pos.ne' hpos1)]
      calc (Nat.choose (2 * m) (m + (s + 1)) : ℝ) *
              ((Nat.choose (2 * m) m : ℝ) * ((m : ℝ) + (s : ℝ) + 1))
          = ((Nat.choose (2 * m) (m + (s + 1)) : ℝ) * ((m : ℝ) + (s : ℝ) + 1)) *
              (Nat.choose (2 * m) m : ℝ) := by ring
        _ = (Nat.choose (2 * m) (m + s) : ℝ) * ((m : ℝ) - (s : ℝ)) *
              (Nat.choose (2 * m) m : ℝ) := by rw [h1]
    rw [hdiv, ih hs_lt.le, Finset.prod_range_succ]

/-- **Binomial Tail Ratio Exponential Bound**:
for `m > 0` and any `k : ℕ`,
`C(2 * m, m + k) / C(2 * m, m) ≤ exp(-k² / (2 * m))`. -/
theorem binomial_ratio_le_exp (m k : ℕ) (hm : 0 < m) :
    (Nat.choose (2 * m) (m + k) : ℝ) / (Nat.choose (2 * m) m : ℝ) ≤
      Real.exp (-(k : ℝ) ^ 2 / (2 * (m : ℝ))) := by
  rcases lt_or_ge m k with hmk | hkm
  · have hzero : Nat.choose (2 * m) (m + k) = 0 :=
      Nat.choose_eq_zero_of_lt (by omega)
    rw [hzero, Nat.cast_zero, zero_div]
    exact (Real.exp_pos _).le
  rw [choose_two_mul_add_div_eq_prod hm hkm]
  have hterm (r : ℕ) (hr : r ∈ Finset.range k) :
      0 ≤ ((m : ℝ) - (r : ℝ)) / ((m : ℝ) + (r : ℝ) + 1) ∧
        ((m : ℝ) - (r : ℝ)) / ((m : ℝ) + (r : ℝ) + 1) ≤
          Real.exp (-((2 * (r : ℝ) + 1) / (2 * (m : ℝ)))) := by
    have hrk : r < k := Finset.mem_range.mp hr
    have hrm : (r : ℝ) ≤ (m : ℝ) := by exact_mod_cast (hrk.le.trans hkm)
    have hden1 : 0 < (m : ℝ) + (r : ℝ) + 1 := by positivity
    have hden2 : 0 < 2 * (m : ℝ) := by positivity
    refine ⟨div_nonneg (sub_nonneg.mpr hrm) hden1.le, ?_⟩
    have hle1 : ((m : ℝ) - (r : ℝ)) / ((m : ℝ) + (r : ℝ) + 1) =
        1 - (2 * (r : ℝ) + 1) / ((m : ℝ) + (r : ℝ) + 1) := by
      field_simp; ring
    have hle2 : (2 * (r : ℝ) + 1) / (2 * (m : ℝ)) ≤
        (2 * (r : ℝ) + 1) / ((m : ℝ) + (r : ℝ) + 1) := by
      gcongr
      have hr1 : (r : ℝ) + 1 ≤ (m : ℝ) := by
        exact_mod_cast (Nat.succ_le_of_lt (hrk.trans_le hkm))
      linarith
    have hexp := Real.add_one_le_exp (-((2 * (r : ℝ) + 1) / (2 * (m : ℝ))))
    linarith
  have hsum_odd : ∑ r ∈ Finset.range k, (2 * (r : ℝ) + 1) = (k : ℝ) ^ 2 := by
    clear hkm hterm
    induction k with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  calc ∏ r ∈ Finset.range k, ((m : ℝ) - (r : ℝ)) / ((m : ℝ) + (r : ℝ) + 1)
      ≤ ∏ r ∈ Finset.range k, Real.exp (-((2 * (r : ℝ) + 1) / (2 * (m : ℝ)))) :=
        Finset.prod_le_prod₀ (fun r hr ↦ (hterm r hr).left) (fun r hr ↦ (hterm r hr).right)
    _ = Real.exp (∑ r ∈ Finset.range k, -((2 * (r : ℝ) + 1) / (2 * (m : ℝ)))) :=
        (Real.exp_sum _ _).symm
    _ = Real.exp (-(k : ℝ) ^ 2 / (2 * (m : ℝ))) := by
        congr 1
        rw [Finset.sum_neg_distrib, ← Finset.sum_div, hsum_odd]
        ring

private lemma log_one_add_ge_sub_sq {u : ℝ} (hu : 0 ≤ u) :
    u - u ^ 2 ≤ Real.log (1 + u) := by
  let g : ℝ → ℝ := fun x ↦ Real.log (1 + x) - (x - x ^ 2)
  have hmono : MonotoneOn g (Set.Icc 0 u) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u) ?_ ?_ ?_
    · refine ContinuousOn.sub ?_ (by fun_prop)
      refine ContinuousOn.log (by fun_prop) fun x hx ↦ by linarith [hx.left]
    · refine DifferentiableOn.sub ?_ (by fun_prop)
      intro x hx
      rw [interior_Icc] at hx
      have hx1 : (1 : ℝ) + x ≠ 0 := by linarith [hx.left]
      exact (((hasDerivAt_id x).const_add 1).congr_of_eventuallyEq
        (.of_forall fun t ↦ by simp) |>.log hx1).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx1 : (1 : ℝ) + x ≠ 0 := by linarith [hx.left]
      have hd : HasDerivAt g ((1 + x)⁻¹ - (1 - 2 * x)) x := by
        have hd_log : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) (1 + x)⁻¹ x := by
          simpa [one_div] using
            (((hasDerivAt_id x).const_add 1).congr_of_eventuallyEq
              (.of_forall fun t ↦ by simp)).log hx1
        have hd_poly : HasDerivAt (fun t : ℝ ↦ t - t ^ 2) (1 - 2 * x) x :=
          (((hasDerivAt_id x).sub (hasDerivAt_pow 2 x)).congr_of_eventuallyEq
            (.of_forall fun t ↦ by simp)).congr_deriv (by simp)
        exact (hd_log.sub hd_poly).congr_of_eventuallyEq (.of_forall fun t ↦ by simp [g])
      rw [hd.deriv, sub_nonneg, inv_eq_one_div, le_div_iff₀ (by linarith [hx.left])]
      nlinarith [hx.left]
  have hg0 : g 0 ≤ g u := hmono ⟨le_rfl, hu⟩ ⟨hu, le_rfl⟩ hu
  simp only [g, add_zero, Real.log_one, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow] at hg0
  linarith

private lemma log_one_sub_ge_sub_sq {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    -u - u ^ 2 ≤ Real.log (1 - u) := by
  let g : ℝ → ℝ := fun x ↦ Real.log (1 - x) - (-x - x ^ 2)
  have hmono : MonotoneOn g (Set.Icc 0 (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) ?_ ?_ ?_
    · refine ContinuousOn.sub ?_ (by fun_prop)
      refine ContinuousOn.log (by fun_prop) fun x hx ↦ by linarith [hx.right]
    · refine DifferentiableOn.sub ?_ (by fun_prop)
      intro x hx
      rw [interior_Icc] at hx
      have hd1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x :=
        ((hasDerivAt_id x).neg.add_const 1).congr_of_eventuallyEq
          (.of_forall fun t ↦ by simp; ring)
      exact (hd1.log (by linarith [hx.right])).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx1 : 0 < 1 - x := by linarith [hx.right]
      have hd1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x :=
        ((hasDerivAt_id x).neg.add_const 1).congr_of_eventuallyEq
          (.of_forall fun t ↦ by simp; ring)
      have hd2 : HasDerivAt (fun t : ℝ ↦ -t - t ^ 2) (-1 - 2 * x) x :=
        (((hasDerivAt_id x).neg.sub (hasDerivAt_pow 2 x)).congr_of_eventuallyEq
          (.of_forall fun t ↦ by simp)).congr_deriv (by simp)
      have hd : HasDerivAt g (-1 / (1 - x) - (-1 - 2 * x)) x :=
        ((hd1.log hx1.ne').sub hd2).congr_of_eventuallyEq (.of_forall fun t ↦ by simp [g])
      rw [hd.deriv]
      have heq : (-1 : ℝ) / (1 - x) - (-1 - 2 * x) = x * (1 - 2 * x) / (1 - x) := by
        field_simp; ring
      rw [heq]
      exact div_nonneg (mul_nonneg hx.left.le (by linarith [hx.right])) hx1.le
  have hg0 : g 0 ≤ g u := hmono ⟨le_rfl, by norm_num⟩ ⟨hu0, hu1⟩ hu0
  simp only [g, sub_zero, Real.log_one, neg_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow] at hg0
  linarith

/-- **Asymptotic Binomial Tail Limit** (Wasserman, Theorem 15.12):
for fixed `j > 0` and `t > 0`, with `c_m = ⌊t * √(2 * m)⌋₊ + 1`,
`C(2 * m, m + j * c_m) / C(2 * m, m) → exp(-2 * j² * t²)`. -/
theorem tendsto_binomial_ratio_exp (j : ℕ) (_hj : 0 < j) {t : ℝ} (ht : 0 < t) :
    Tendsto
      (fun m : ℕ ↦
        (Nat.choose (2 * m) (m + j * (⌊t * √(2 * (m : ℝ))⌋₊ + 1)) : ℝ) /
          (Nat.choose (2 * m) m : ℝ))
      atTop (𝓝 (Real.exp (-2 * (j : ℝ) ^ 2 * t ^ 2))) := by
  let c : ℕ → ℕ := fun m ↦ ⌊t * √(2 * (m : ℝ))⌋₊ + 1
  let k : ℕ → ℕ := fun m ↦ j * c m
  have hc_ratio : Tendsto (fun m : ℕ ↦ (c m : ℝ) / √(2 * (m : ℝ))) atTop (𝓝 t) := by
    have hsqrt_top : Tendsto (fun m : ℕ ↦ √(2 * (m : ℝ))) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp
        ((tendsto_natCast_atTop_atTop).const_mul_atTop (by positivity : (0 : ℝ) < 2))
    have hinv : Tendsto (fun m : ℕ ↦ (√(2 * (m : ℝ)))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hsqrt_top
    have hpos : ∀ᶠ m : ℕ in atTop, 0 < √(2 * (m : ℝ)) :=
      hsqrt_top.eventually (eventually_gt_atTop 0)
    have hup : Tendsto (fun m : ℕ ↦ t + (√(2 * (m : ℝ)))⁻¹) atTop (𝓝 t) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := t)).add hinv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [hpos] with m hm
      have h1 : t * √(2 * (m : ℝ)) ≤ (c m : ℝ) := by
        have := Nat.lt_floor_add_one (t * √(2 * (m : ℝ)))
        dsimp only [c]; push_cast; linarith
      exact (le_div_iff₀ hm).mpr h1
    · filter_upwards [hpos] with m hm
      have h1 : (c m : ℝ) ≤ t * √(2 * (m : ℝ)) + 1 := by
        have := Nat.floor_le (by positivity : 0 ≤ t * √(2 * (m : ℝ)))
        dsimp only [c]; push_cast; linarith
      rw [div_le_iff₀ hm]
      have heq : (t + (√(2 * (m : ℝ)))⁻¹) * √(2 * (m : ℝ)) = t * √(2 * (m : ℝ)) + 1 := by
        rw [add_mul, inv_mul_cancel₀ hm.ne']
      linarith
  have hk_div_sqrt : Tendsto (fun m : ℕ ↦ (k m : ℝ) / √(m : ℝ)) atTop (𝓝 ((j : ℝ) * t * √2)) := by
    have heq : (fun m : ℕ ↦ (k m : ℝ) / √(m : ℝ)) =
        fun m ↦ (j : ℝ) * ((c m : ℝ) / √(2 * (m : ℝ))) * √2 := by
      ext m
      have h2m : √(2 * (m : ℝ)) = √2 * √(m : ℝ) := Real.sqrt_mul (by norm_num) _
      by_cases hm0 : m = 0
      · subst hm0; simp
      · have hsqrtm : √(m : ℝ) ≠ 0 :=
          (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0))).ne'
        have hsqrt2 : (√2 : ℝ) ≠ 0 := by positivity
        dsimp only [k]
        push_cast
        rw [h2m]
        field_simp
    rw [heq]
    exact (hc_ratio.const_mul (j : ℝ)).mul_const √2
  have hk_sq_div :
      Tendsto (fun m : ℕ ↦ (k m : ℝ) ^ 2 / (m : ℝ)) atTop (𝓝 (2 * (j : ℝ) ^ 2 * t ^ 2)) := by
    have heq : ∀ᶠ m : ℕ in atTop, (k m : ℝ) ^ 2 / (m : ℝ) = ((k m : ℝ) / √(m : ℝ)) ^ 2 := by
      filter_upwards [eventually_ge_atTop 1] with m _
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      rw [div_pow, Real.sq_sqrt hm_nn]
    refine ((hk_div_sqrt.pow 2).congr' (heq.mono fun _ h ↦ h.symm)).trans ?_
    have hlim : ((j : ℝ) * t * √2) ^ 2 = 2 * (j : ℝ) ^ 2 * t ^ 2 := by
      calc ((j : ℝ) * t * √2) ^ 2 = (j : ℝ) ^ 2 * t ^ 2 * (√2) ^ 2 := by ring
        _ = (j : ℝ) ^ 2 * t ^ 2 * 2 := by rw [Real.sq_sqrt (by norm_num)]
        _ = 2 * (j : ℝ) ^ 2 * t ^ 2 := by ring
    rw [hlim]
  have hk_cube_div : Tendsto (fun m : ℕ ↦ (k m : ℝ) ^ 3 / (m : ℝ) ^ 2) atTop (𝓝 0) := by
    have hsqrt_inv : Tendsto (fun m : ℕ ↦ (√(m : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have heq : ∀ᶠ m : ℕ in atTop,
        (k m : ℝ) ^ 3 / (m : ℝ) ^ 2 = ((k m : ℝ) / √(m : ℝ)) ^ 3 * (√(m : ℝ))⁻¹ := by
      filter_upwards [eventually_ge_atTop 1] with m hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hsqrt_pos : 0 < √(m : ℝ) := Real.sqrt_pos.mpr hm_pos
      have hpow4 : √(m : ℝ) ^ 3 * √(m : ℝ) = (m : ℝ) ^ 2 := by
        calc √(m : ℝ) ^ 3 * √(m : ℝ) = (√(m : ℝ) ^ 2) ^ 2 := by ring
          _ = (m : ℝ) ^ 2 := by rw [Real.sq_sqrt hm_pos.le]
      rw [div_pow]
      field_simp [hsqrt_pos.ne']
      rw [← hpow4]
      ring
    refine ((hk_div_sqrt.pow 3 |>.mul hsqrt_inv).congr' (heq.mono fun _ h ↦ h.symm)).trans ?_
    simp
  have hk_half : ∀ᶠ m : ℕ in atTop, 2 * k m ≤ m := by
    have hdiv : Tendsto (fun m : ℕ ↦ (k m : ℝ) / (m : ℝ)) atTop (𝓝 0) := by
      have hsqrt_inv : Tendsto (fun m : ℕ ↦ (√(m : ℝ))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      have heq : ∀ᶠ m : ℕ in atTop,
          (k m : ℝ) / (m : ℝ) = ((k m : ℝ) / √(m : ℝ)) * (√(m : ℝ))⁻¹ := by
        filter_upwards [eventually_ge_atTop 1] with m hm
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
        rw [← one_div, div_mul_div_comm, mul_one, Real.mul_self_sqrt hm_pos.le]
      simpa using (hk_div_sqrt.mul hsqrt_inv).congr' (heq.mono fun _ h ↦ h.symm)
    filter_upwards [eventually_ge_atTop 2,
      hdiv.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with m hm hlt
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hkmR : (k m : ℝ) ≤ (m : ℝ) / 4 := by
      have := (div_lt_iff₀ hm_pos).mp hlt
      linarith
    have hkm2 : 2 * (k m : ℝ) ≤ (m : ℝ) := by linarith
    exact_mod_cast hkm2
  have hlog_lim :
      Tendsto
        (fun m : ℕ ↦
          Real.log ((Nat.choose (2 * m) (m + k m) : ℝ) / (Nat.choose (2 * m) m : ℝ)))
        atTop (𝓝 (-2 * (j : ℝ) ^ 2 * t ^ 2)) := by
    have herr_bd : ∀ᶠ m : ℕ in atTop,
        |Real.log ((Nat.choose (2 * m) (m + k m) : ℝ) / (Nat.choose (2 * m) m : ℝ)) +
            (k m : ℝ) ^ 2 / (m : ℝ)| ≤ (k m : ℝ) ^ 3 / (m : ℝ) ^ 2 := by
      filter_upwards [eventually_ge_atTop 2, hk_half] with m hm hhalf
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hkm : k m ≤ m := by omega
      rw [choose_two_mul_add_div_eq_prod (by omega) hkm]
      have hpos_r (r : ℕ) (hr : r ∈ Finset.range (k m)) :
          ((m : ℝ) - (r : ℝ)) / ((m : ℝ) + (r : ℝ) + 1) ≠ 0 := by
        have hrk : r < k m := Finset.mem_range.mp hr
        have hltm : (r : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : r < m)
        have hnum : (m : ℝ) - (r : ℝ) ≠ 0 := sub_ne_zero.mpr hltm.ne'
        have hden : (m : ℝ) + (r : ℝ) + 1 ≠ 0 := by positivity
        exact div_ne_zero hnum hden
      rw [Real.log_prod hpos_r]
      have hsum_odd :
          ∑ r ∈ Finset.range (k m), ((2 * (r : ℝ) + 1) / (m : ℝ)) =
            (k m : ℝ) ^ 2 / (m : ℝ) := by
        have hodd : ∑ r ∈ Finset.range (k m), (2 * (r : ℝ) + 1) = (k m : ℝ) ^ 2 := by
          clear hhalf hm hpos_r
          induction k m with
          | zero => simp
          | succ n ih =>
            rw [Finset.sum_range_succ, ih]
            push_cast
            ring
        rw [← Finset.sum_div, hodd]
      have hdiff :
          ∑ r ∈ Finset.range (k m), Real.log (((m : ℝ) - (r : ℝ)) / ((m : ℝ) + (r : ℝ) + 1)) +
              (k m : ℝ) ^ 2 / (m : ℝ) =
            ∑ r ∈ Finset.range (k m),
              (Real.log (((m : ℝ) - (r : ℝ)) / ((m : ℝ) + (r : ℝ) + 1)) +
                (2 * (r : ℝ) + 1) / (m : ℝ)) := by
        rw [Finset.sum_add_distrib, hsum_odd]
      rw [hdiff]
      have hterm_bd (r : ℕ) (hr : r ∈ Finset.range (k m)) :
          |Real.log (((m : ℝ) - (r : ℝ)) / ((m : ℝ) + (r : ℝ) + 1)) +
              (2 * (r : ℝ) + 1) / (m : ℝ)| ≤ ((k m : ℝ) / (m : ℝ)) ^ 2 := by
        have hrk : r < k m := Finset.mem_range.mp hr
        have hrm : 2 * r ≤ m := by omega
        have hr1m : 2 * (r + 1) ≤ m := by omega
        let x : ℝ := (r : ℝ) / (m : ℝ)
        let y : ℝ := ((r : ℝ) + 1) / (m : ℝ)
        have hx0 : 0 ≤ x := by positivity
        have hx1 : x ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hm_pos (by norm_num : (0 : ℝ) < 2)]
          have : 2 * (r : ℝ) ≤ (m : ℝ) := by exact_mod_cast hrm
          linarith
        have hy0 : 0 ≤ y := by positivity
        have hy1 : y ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hm_pos (by norm_num : (0 : ℝ) < 2)]
          have : 2 * ((r : ℝ) + 1) ≤ (m : ℝ) := by exact_mod_cast hr1m
          linarith
        have hfrac : ((m : ℝ) - (r : ℝ)) / ((m : ℝ) + (r : ℝ) + 1) = (1 - x) / (1 + y) := by
          dsimp only [x, y]
          field_simp [hm_pos.ne']
          ring
        have hlog_eq : Real.log ((1 - x) / (1 + y)) = Real.log (1 - x) - Real.log (1 + y) :=
          Real.log_div (by linarith) (by linarith)
        rw [hfrac, hlog_eq]
        have hup1 : Real.log (1 - x) ≤ -x := by
          have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 - x)
          linarith
        have hlo1 : -x - x ^ 2 ≤ Real.log (1 - x) := log_one_sub_ge_sub_sq hx0 hx1
        have hup2 : Real.log (1 + y) ≤ y := by
          have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + y)
          linarith
        have hlo2 : y - y ^ 2 ≤ Real.log (1 + y) := log_one_add_ge_sub_sq hy0
        have hxy : x + y = (2 * (r : ℝ) + 1) / (m : ℝ) := by
          dsimp only [x, y]; ring
        have hx_le : x ^ 2 ≤ ((k m : ℝ) / (m : ℝ)) ^ 2 := by
          dsimp only [x]
          gcongr
        have hy_le : y ^ 2 ≤ ((k m : ℝ) / (m : ℝ)) ^ 2 := by
          dsimp only [y]
          gcongr
          exact_mod_cast hrk
        rw [abs_le]
        constructor <;> linarith
      calc |∑ r ∈ Finset.range (k m),
              (Real.log (((m : ℝ) - (r : ℝ)) / ((m : ℝ) + (r : ℝ) + 1)) +
                (2 * (r : ℝ) + 1) / (m : ℝ))|
          ≤ ∑ r ∈ Finset.range (k m),
              |Real.log (((m : ℝ) - (r : ℝ)) / ((m : ℝ) + (r : ℝ) + 1)) +
                (2 * (r : ℝ) + 1) / (m : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _r ∈ Finset.range (k m), ((k m : ℝ) / (m : ℝ)) ^ 2 :=
            Finset.sum_le_sum hterm_bd
        _ = (k m : ℝ) ^ 3 / (m : ℝ) ^ 2 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            ring
    have hdiff_zero :
        Tendsto
          (fun m : ℕ ↦
            Real.log ((Nat.choose (2 * m) (m + k m) : ℝ) / (Nat.choose (2 * m) m : ℝ)) +
              (k m : ℝ) ^ 2 / (m : ℝ))
          atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) herr_bd hk_cube_div
    have hneg_sq := hk_sq_div.neg
    have hsum := hdiff_zero.add hneg_sq
    simpa [add_sub_cancel_right] using hsum
  have hexp_eq : ∀ᶠ m : ℕ in atTop,
      Real.exp (Real.log ((Nat.choose (2 * m) (m + k m) : ℝ) / (Nat.choose (2 * m) m : ℝ))) =
        (Nat.choose (2 * m) (m + k m) : ℝ) / (Nat.choose (2 * m) m : ℝ) := by
    filter_upwards [eventually_ge_atTop 2, hk_half] with m hm hhalf
    refine Real.exp_log ?_
    have hnum : 0 < Nat.choose (2 * m) (m + k m) := Nat.choose_pos (by omega)
    have hden : 0 < Nat.choose (2 * m) m := Nat.choose_pos (by omega)
    positivity
  have hres := (Real.continuous_exp.tendsto _).comp hlog_lim
  refine hres.congr' hexp_eq

private lemma iIndepFun_sumElim_of_indepFun {Ω ι₁ ι₂ E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {μ : Measure Ω} {X : ι₁ → Ω → E} {Y : ι₂ → Ω → E}
    (hind_X : iIndepFun X μ) (hind_Y : iIndepFun Y μ)
    (hind_XY : IndepFun (fun ω i ↦ X i ω) (fun ω j ↦ Y j ω) μ) :
    iIndepFun (Sum.elim X Y) μ := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  let S₁ : Finset ι₁ := S.preimage Sum.inl Sum.inl_injective.injOn
  let S₂ : Finset ι₂ := S.preimage Sum.inr Sum.inr_injective.injOn
  have hinter : (⋂ s ∈ S, Sum.elim X Y s ⁻¹' sets s) =
      (fun ω i ↦ X i ω) ⁻¹' (Set.pi (S₁ : Set ι₁) fun i ↦ sets (.inl i)) ∩
        (fun ω j ↦ Y j ω) ⁻¹' (Set.pi (S₂ : Set ι₂) fun j ↦ sets (.inr j)) := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage, Set.mem_pi,
      Finset.mem_coe, Finset.mem_preimage, S₁, S₂]
    constructor
    · intro h
      exact ⟨fun i hi ↦ h (.inl i) hi, fun j hj ↦ h (.inr j) hj⟩
    · rintro ⟨h₁, h₂⟩ s hs
      cases s with
      | inl i => exact h₁ i hs
      | inr j => exact h₂ j hs
  have hm₁ : MeasurableSet (Set.pi (S₁ : Set ι₁) fun i ↦ sets (.inl i)) :=
    MeasurableSet.pi S₁.countable_toSet fun i hi ↦
      hsets (.inl i) (Finset.mem_preimage.mp hi)
  have hm₂ : MeasurableSet (Set.pi (S₂ : Set ι₂) fun j ↦ sets (.inr j)) :=
    MeasurableSet.pi S₂.countable_toSet fun j hj ↦
      hsets (.inr j) (Finset.mem_preimage.mp hj)
  have hpre₁ : ((fun ω i ↦ X i ω) ⁻¹' Set.pi (S₁ : Set ι₁) fun i ↦ sets (.inl i)) =
      ⋂ i ∈ S₁, X i ⁻¹' sets (.inl i) := by
    ext ω; simp
  have hpre₂ : ((fun ω j ↦ Y j ω) ⁻¹' Set.pi (S₂ : Set ι₂) fun j ↦ sets (.inr j)) =
      ⋂ j ∈ S₂, Y j ⁻¹' sets (.inr j) := by
    ext ω; simp
  have hmul₁ : μ (⋂ i ∈ S₁, X i ⁻¹' sets (.inl i)) = ∏ i ∈ S₁, μ (X i ⁻¹' sets (.inl i)) :=
    hind_X.measure_inter_preimage_eq_mul S₁ fun i hi ↦
      hsets (.inl i) (Finset.mem_preimage.mp hi)
  have hmul₂ : μ (⋂ j ∈ S₂, Y j ⁻¹' sets (.inr j)) = ∏ j ∈ S₂, μ (Y j ⁻¹' sets (.inr j)) :=
    hind_Y.measure_inter_preimage_eq_mul S₂ fun j hj ↦
      hsets (.inr j) (Finset.mem_preimage.mp hj)
  rw [hinter, hind_XY.measure_inter_preimage_eq_mul _ _ hm₁ hm₂, hpre₁, hpre₂, hmul₁, hmul₂]
  have hS_split : S = S₁.image Sum.inl ∪ S₂.image Sum.inr := by
    ext s
    cases s with
    | inl i => simp [S₁]
    | inr j => simp [S₂]
  have hS_disj : Disjoint (S₁.image Sum.inl) (S₂.image Sum.inr) := by
    rw [Finset.disjoint_left]
    simp
  conv_rhs =>
    rw [hS_split, Finset.prod_union hS_disj,
      Finset.prod_image (fun a _ b _ h ↦ Sum.inl_injective h),
      Finset.prod_image (fun a _ b _ h ↦ Sum.inr_injective h)]
  rfl

private lemma ae_injective_of_iIndepFun_nullSingletonClass {Ω ι E : Type*} [MeasurableSpace Ω]
    [Countable ι] [MeasurableSpace E] [MeasurableEq E] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : ι → Ω → E} (hind : iIndepFun Z μ) (hZ : ∀ i, AEMeasurable (Z i) μ)
    (hnull : ∀ i x, μ.map (Z i) {x} = 0) :
    ∀ᵐ ω ∂μ, Function.Injective (fun i ↦ Z i ω) := by
  have _inst : ∀ i, NullSingletonClass (μ.map (Z i)) := fun i ↦ ⟨hnull i⟩
  have _prob : ∀ i, IsProbabilityMeasure (μ.map (Z i)) := fun i ↦
    ⟨by rw [Measure.map_apply_of_aemeasurable (hZ i) MeasurableSet.univ]; simp⟩
  have hne : ∀ i j : ι, i ≠ j → ∀ᵐ ω ∂μ, Z i ω ≠ Z j ω := by
    intro i j hij
    have hdiag : MeasurableSet {p : E × E | p.fst = p.snd} :=
      measurableSet_eq_fun measurable_fst measurable_snd
    have hpair : Measurable (fun ω ↦ ((hZ i).mk (Z i) ω, (hZ j).mk (Z j) ω)) :=
      (hZ i).measurable_mk.prodMk (hZ j).measurable_mk
    have hset : {ω | ¬ Z i ω ≠ Z j ω} =ᵐ[μ]
        (fun ω ↦ ((hZ i).mk (Z i) ω, (hZ j).mk (Z j) ω)) ⁻¹' {p : E × E | p.fst = p.snd} := by
      filter_upwards [(hZ i).ae_eq_mk, (hZ j).ae_eq_mk] with ω h₁ h₂
      simp [h₁, h₂]
    have hind_ij : IndepFun (Z i) (Z j) μ := hind.indepFun hij
    have hmap_ij : μ.map (fun ω ↦ (Z i ω, Z j ω)) = (μ.map (Z i)).prod (μ.map (Z j)) :=
      hind_ij.map_prod_eq_prod_map_map (hZ i) (hZ j)
    have hmap_mk :
        μ.map (fun ω ↦ ((hZ i).mk (Z i) ω, (hZ j).mk (Z j) ω)) =
          μ.map (fun ω ↦ (Z i ω, Z j ω)) := by
      refine Measure.map_congr ?_
      filter_upwards [(hZ i).ae_eq_mk, (hZ j).ae_eq_mk] with ω h₁ h₂
      exact Prod.ext h₁.symm h₂.symm
    rw [ae_iff, measure_congr hset, ← Measure.map_apply hpair hdiag, hmap_mk, hmap_ij,
      Measure.prod_apply hdiag]
    simp [hnull]
  simp only [Function.injective_iff_pairwise_ne, Pairwise]
  refine ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ ?_
  by_cases hij : i = j
  · exact Filter.Eventually.of_forall fun _ h ↦ (h hij).elim
  · exact (hne i j hij).mono fun _ h _ ↦ h

private noncomputable def permOrderSubset (M : ℕ) (π : Equiv.Perm (Fin (2 * M))) :
    Finset (Fin (2 * M)) :=
  Finset.univ.filter fun r : Fin (2 * M) ↦ (π r).val < M

private lemma card_permOrderSubset (M : ℕ) (π : Equiv.Perm (Fin (2 * M))) :
    (permOrderSubset M π).card = M := by
  refine (Finset.card_bij
    (t := (Finset.univ : Finset (Fin (2 * M))).filter fun i : Fin (2 * M) ↦ i.val < M)
    (fun r _ ↦ π r)
    (fun r hr ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).right⟩)
    (fun _ _ _ _ h ↦ π.injective h)
    fun i hi ↦ ⟨π.symm i, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hi).right⟩, by simp⟩).trans ?_
  exact card_filter_fin_lt (by omega : M ≤ 2 * M)

private lemma permOrderSubset_fiber_card_eq (M : ℕ) (S : Finset (Fin (2 * M)))
    (hS : S.card = M) :
    ((Finset.univ : Finset (Equiv.Perm (Fin (2 * M)))).filter
      fun π ↦ permOrderSubset M π = S).card =
      ((Finset.univ : Finset (Equiv.Perm (Fin (2 * M)))).filter
        fun π ↦ permOrderSubset M π =
          (Finset.univ : Finset (Fin (2 * M))).filter fun r ↦ r.val < M).card := by
  classical
  let S₀ : Finset (Fin (2 * M)) :=
    (Finset.univ : Finset (Fin (2 * M))).filter fun r ↦ r.val < M
  have hS₀ : S₀.card = M := card_filter_fin_lt (by omega : M ≤ 2 * M)
  let a : ↥(S : Set (Fin (2 * M))) ≃ ↥(S₀ : Set (Fin (2 * M))) :=
    Fintype.equivOfCardEq (by simp [hS, hS₀])
  have hc_card : Fintype.card ↥(S : Set (Fin (2 * M)))ᶜ = M := by
    have hcard : Fintype.card ↥S = M := by simpa using hS
    have hcompl :
        Fintype.card ↥(S : Set (Fin (2 * M)))ᶜ = Fintype.card {x : Fin (2 * M) // ¬ x ∈ S} :=
      rfl
    rw [hcompl, Fintype.card_subtype_compl, Fintype.card_fin, hcard]
    omega
  have hc₀_card : Fintype.card ↥(S₀ : Set (Fin (2 * M)))ᶜ = M := by
    have hcard : Fintype.card ↥S₀ = M := by simpa using hS₀
    have hcompl :
        Fintype.card ↥(S₀ : Set (Fin (2 * M)))ᶜ = Fintype.card {x : Fin (2 * M) // ¬ x ∈ S₀} :=
      rfl
    rw [hcompl, Fintype.card_subtype_compl, Fintype.card_fin, hcard]
    omega
  let b : ↥(S : Set (Fin (2 * M)))ᶜ ≃ ↥(S₀ : Set (Fin (2 * M)))ᶜ :=
    Fintype.equivOfCardEq (hc_card.trans hc₀_card.symm)
  let τ : Equiv.Perm (Fin (2 * M)) :=
    (Equiv.Set.sumCompl (S : Set (Fin (2 * M)))).symm.trans
      ((Equiv.sumCongr a b).trans (Equiv.Set.sumCompl (S₀ : Set (Fin (2 * M)))))
  have hτ_iff (r : Fin (2 * M)) : τ r ∈ S₀ ↔ r ∈ S := by
    by_cases hr : r ∈ S
    · have heq : (Equiv.Set.sumCompl (S : Set (Fin (2 * M)))).symm r = Sum.inl ⟨r, hr⟩ := by
        rw [Equiv.symm_apply_eq]; rfl
      have ha_mem : (a ⟨r, hr⟩).val ∈ S₀ := (a ⟨r, hr⟩).property
      simp only [τ, Equiv.trans_apply, heq, Equiv.sumCongr_apply, Sum.map_inl,
        Equiv.Set.sumCompl_apply_inl, ha_mem, hr]
    · have hr' : r ∈ (S : Set (Fin (2 * M)))ᶜ := hr
      have heq : (Equiv.Set.sumCompl (S : Set (Fin (2 * M)))).symm r = Sum.inr ⟨r, hr'⟩ := by
        rw [Equiv.symm_apply_eq]; rfl
      have hnot : (b ⟨r, hr'⟩).val ∉ S₀ := (b ⟨r, hr'⟩).property
      simp only [τ, Equiv.trans_apply, heq, Equiv.sumCongr_apply, Sum.map_inr,
        Equiv.Set.sumCompl_apply_inr, hnot, hr]
  refine Finset.card_bij (fun π _ ↦ π * τ.symm) ?_ ?_ ?_
  · intro π hπ
    have hπeq : permOrderSubset M π = S := (Finset.mem_filter.mp hπ).right
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    ext r
    have h1 : (π (τ.symm r)).val < M ↔ τ.symm r ∈ S := by
      have := Finset.ext_iff.mp hπeq (τ.symm r)
      simpa [permOrderSubset] using this
    dsimp only [permOrderSubset]
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, Equiv.Perm.mul_apply, h1,
      ← hτ_iff (τ.symm r), Equiv.apply_symm_apply]
    simp [S₀]
  · intro π₁ _ π₂ _ h
    exact mul_right_cancel h
  · intro σ hσ
    have hσeq : permOrderSubset M σ = S₀ := (Finset.mem_filter.mp hσ).right
    refine ⟨σ * τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by ext x; simp⟩
    ext r
    have h1 : (σ (τ r)).val < M ↔ τ r ∈ S₀ := by
      have := Finset.ext_iff.mp hσeq (τ r)
      simpa [permOrderSubset] using this
    dsimp only [permOrderSubset]
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, Equiv.Perm.mul_apply, h1, hτ_iff]

private lemma strictMono_eq_of_range_eq {N : ℕ} {f g : Fin N → ℝ}
    (hf : StrictMono f) (hg : StrictMono g) (hrange : Set.range f = Set.range g) :
    f = g := by
  ext i
  obtain ⟨k, hk, rfl⟩ : ∃ (k : ℕ) (hk : k < N), i = ⟨k, hk⟩ := ⟨i.val, i.isLt, Fin.ext rfl⟩
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmem : f ⟨k, hk⟩ ∈ Set.range g := hrange ▸ ⟨⟨k, hk⟩, rfl⟩
      obtain ⟨j, hj⟩ := hmem
      have hji : j < ⟨k, hk⟩ := hg.lt_iff_lt.mp (hj.symm ▸ hlt)
      have hfgj : f ⟨j.val, j.isLt⟩ = g ⟨j.val, j.isLt⟩ := ih j.val hji j.isLt
      have hlt' : f ⟨j.val, j.isLt⟩ < f ⟨k, hk⟩ := hf hji
      rw [hfgj, hj] at hlt'
      exact hlt'.false
    · have hmem : g ⟨k, hk⟩ ∈ Set.range f := hrange.symm ▸ ⟨⟨k, hk⟩, rfl⟩
      obtain ⟨j, hj⟩ := hmem
      have hji : j < ⟨k, hk⟩ := hf.lt_iff_lt.mp (hj.symm ▸ hgt)
      have hfgj : f ⟨j.val, j.isLt⟩ = g ⟨j.val, j.isLt⟩ := ih j.val hji j.isLt
      have hlt' : g ⟨j.val, j.isLt⟩ < g ⟨k, hk⟩ := hg hji
      rw [← hfgj, hj] at hlt'
      exact hlt'.false

private lemma ksTwoSampleDist_on_perm_order {M : ℕ} (hM : 0 < M)
    (π : Equiv.Perm (Fin (2 * M))) (z : Fin (2 * M) → ℝ) (hz : StrictMono (z ∘ π)) :
    let e : Fin M ⊕ Fin M ≃ Fin (2 * M) := finSumFinEquiv.trans (finCongr (two_mul M).symm)
    let x₁ : Fin M → ℝ := fun i ↦ z (e (.inl i))
    let x₂ : Fin M → ℝ := fun j ↦ z (e (.inr j))
    haveI : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
    (M : ℝ) * ksTwoSampleDist x₁ x₂ =
      ((Finset.univ.sup' Finset.univ_nonempty fun k : Fin (2 * M + 1) ↦
        (latticeBridgeWalk (permOrderSubset M π) k.val).natAbs : ℕ) : ℝ) := by
  intro e x₁ x₂
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  let S : Finset (Fin (2 * M)) := permOrderSubset M π
  have he_inl (i : Fin M) : (e (.inl i)).val = i.val := by
    simp [e]
  have he_inr (j : Fin M) : (e (.inr j)).val = M + j.val := by
    simp [e, add_comm]
  have hmemS (r : Fin (2 * M)) : r ∈ S ↔ ∃ i : Fin M, π r = e (.inl i) := by
    simp only [S, permOrderSubset, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hlt
      refine ⟨⟨(π r).val, hlt⟩, Fin.ext ?_⟩
      simp [he_inl]
    · rintro ⟨i, hi⟩
      rw [hi, he_inl]
      exact i.isLt
  have hnotS (r : Fin (2 * M)) : r ∉ S ↔ ∃ j : Fin M, π r = e (.inr j) := by
    constructor
    · intro hnot
      cases h : e.symm (π r) with
      | inl i =>
        exfalso; apply hnot
        exact (hmemS r).mpr ⟨i, by rw [← h, Equiv.apply_symm_apply]⟩
      | inr j =>
        exact ⟨j, by rw [← h, Equiv.apply_symm_apply]⟩
    · rintro ⟨j, hj⟩ hr
      have hlt : (π r).val < M := (Finset.mem_filter.mp hr).right
      rw [hj, he_inr] at hlt
      omega
  have hpoint (t : ℝ) : ∃ k : Fin (2 * M + 1),
      (M : ℝ) * |Ch07.finiteEmpiricalCDF x₁ t - Ch07.finiteEmpiricalCDF x₂ t| =
        ((latticeBridgeWalk S k.val).natAbs : ℝ) := by
    let FLT : Finset (Fin (2 * M)) :=
      Finset.univ.filter fun r : Fin (2 * M) ↦ z (π r) ≤ t
    let k : ℕ := FLT.card
    have hk_le : k ≤ 2 * M := (Finset.card_le_univ FLT).trans_eq (Fintype.card_fin (2 * M))
    let Ult : Finset (Fin (2 * M)) := Finset.univ.filter fun r : Fin (2 * M) ↦ r.val < k
    have hFLT_sub : FLT ⊆ Ult := by
      intro r₀ hr₀
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra hge
      let Pre : Finset (Fin (2 * M)) := Finset.univ.filter fun r : Fin (2 * M) ↦ r.val < r₀.val
      have hPre_card : Pre.card = r₀.val := card_filter_fin_lt r₀.isLt.le
      have hr₀_mem : r₀ ∈ FLT := hr₀
      have hr₀_le : z (π r₀) ≤ t := (Finset.mem_filter.mp hr₀).right
      have hPre_sub : insert r₀ Pre ⊆ FLT := by
        intro r hr
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases Finset.mem_insert.mp hr with rfl | hrP
        · exact hr₀_le
        · have hr_lt : r < r₀ := (Finset.mem_filter.mp hrP).right
          exact (hz hr_lt).le.trans hr₀_le
      have hr₀_not : r₀ ∉ Pre := by
        simp [Pre]
      have hcard_le : r₀.val + 1 ≤ k := by
        calc r₀.val + 1 = Pre.card + 1 := by rw [hPre_card]
          _ = (insert r₀ Pre).card := (Finset.card_insert_of_notMem hr₀_not).symm
          _ ≤ FLT.card := Finset.card_le_card hPre_sub
      omega
    have hUlt_card : Ult.card = k := card_filter_fin_lt hk_le
    have hFLT_eq : FLT = Ult :=
      Finset.eq_of_subset_of_card_le hFLT_sub (by rw [hUlt_card])
    let A : Finset (Fin (2 * M)) := S.filter fun r ↦ r.val < k
    let B : Finset (Fin (2 * M)) := (Finset.univ \ S).filter fun r ↦ r.val < k
    have hA_card : (Finset.univ.filter fun i : Fin M ↦ x₁ i ≤ t).card = A.card := by
      refine Finset.card_bij (fun i _ ↦ π.symm (e (.inl i))) ?_ ?_ ?_
      · intro i hi
        have hle : z (e (.inl i)) ≤ t := (Finset.mem_filter.mp hi).right
        have hmem_flt : π.symm (e (.inl i)) ∈ FLT := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          simpa using hle
        have hmem_ult : (π.symm (e (.inl i))).val < k := by
          rw [hFLT_eq] at hmem_flt
          exact (Finset.mem_filter.mp hmem_flt).right
        refine Finset.mem_filter.mpr ⟨?_, hmem_ult⟩
        exact (hmemS _).mpr ⟨i, by simp⟩
      · intro i₁ _ i₂ _ h
        exact Sum.inl.inj (e.injective (π.symm.injective h))
      · intro r hr
        have hrS : r ∈ S := (Finset.mem_filter.mp hr).left
        have hrk : r.val < k := (Finset.mem_filter.mp hr).right
        obtain ⟨i, hi⟩ := (hmemS r).mp hrS
        have hr_flt : r ∈ FLT := by
          rw [hFLT_eq]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrk⟩
        have hle : x₁ i ≤ t := by
          have hzle : z (π r) ≤ t := (Finset.mem_filter.mp hr_flt).right
          simpa [x₁, hi] using hzle
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩,
          by rw [← hi, Equiv.symm_apply_apply]⟩
    have hB_card : (Finset.univ.filter fun j : Fin M ↦ x₂ j ≤ t).card = B.card := by
      refine Finset.card_bij (fun j _ ↦ π.symm (e (.inr j))) ?_ ?_ ?_
      · intro j hj
        have hle : z (e (.inr j)) ≤ t := (Finset.mem_filter.mp hj).right
        have hmem_flt : π.symm (e (.inr j)) ∈ FLT := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          simpa using hle
        have hmem_ult : (π.symm (e (.inr j))).val < k := by
          rw [hFLT_eq] at hmem_flt
          exact (Finset.mem_filter.mp hmem_flt).right
        refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩, hmem_ult⟩
        exact (hnotS _).mpr ⟨j, by simp⟩
      · intro j₁ _ j₂ _ h
        exact Sum.inr.inj (e.injective (π.symm.injective h))
      · intro r hr
        have hrnotS : r ∉ S := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hr).left).right
        have hrk : r.val < k := (Finset.mem_filter.mp hr).right
        obtain ⟨j, hj⟩ := (hnotS r).mp hrnotS
        have hr_flt : r ∈ FLT := by
          rw [hFLT_eq]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrk⟩
        have hle : x₂ j ≤ t := by
          have hzle : z (π r) ≤ t := (Finset.mem_filter.mp hr_flt).right
          simpa [x₂, hj] using hzle
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩,
          by rw [← hj, Equiv.symm_apply_apply]⟩
    have hAB_part : Ult = A ∪ B := by
      ext r
      simp only [Ult, A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff,
        Finset.mem_univ, true_and]
      by_cases hrS : r ∈ S <;> simp [hrS]
    have hAB_disj : Disjoint A B := Finset.disjoint_left.mpr fun r hA hB ↦ by
      simp only [A, B, Finset.mem_filter, Finset.mem_sdiff] at hA hB
      exact hB.left.right hA.left
    have hk_eq : k = A.card + B.card := by
      rw [← hUlt_card, hAB_part, Finset.card_union_of_disjoint hAB_disj]
    have hF1 : Ch07.finiteEmpiricalCDF x₁ t = (M : ℝ)⁻¹ * (A.card : ℝ) := by
      rw [Ch07.finiteEmpiricalCDF_apply, Fintype.card_fin]
      congr 1
      have hind_eq : ∑ i : Fin M, (Set.Iic t).indicator (1 : ℝ → ℝ) (x₁ i) =
          ((Finset.univ.filter fun i : Fin M ↦ x₁ i ≤ t).card : ℝ) := by
        rw [Finset.card_filter]
        push_cast
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hle : x₁ i ≤ t <;> simp [Set.mem_Iic, hle]
      rw [hind_eq, hA_card]
    have hF2 : Ch07.finiteEmpiricalCDF x₂ t = (M : ℝ)⁻¹ * (B.card : ℝ) := by
      rw [Ch07.finiteEmpiricalCDF_apply, Fintype.card_fin]
      congr 1
      have hind_eq : ∑ j : Fin M, (Set.Iic t).indicator (1 : ℝ → ℝ) (x₂ j) =
          ((Finset.univ.filter fun j : Fin M ↦ x₂ j ≤ t).card : ℝ) := by
        rw [Finset.card_filter]
        push_cast
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hle : x₂ j ≤ t <;> simp [Set.mem_Iic, hle]
      rw [hind_eq, hB_card]
    have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    have hAk : (S.filter fun r : Fin (2 * M) ↦ r.val < A.card + B.card) = A :=
      hk_eq ▸ rfl
    have hdiff : (M : ℝ) * (Ch07.finiteEmpiricalCDF x₁ t - Ch07.finiteEmpiricalCDF x₂ t) =
        ((latticeBridgeWalk S k : ℤ) : ℝ) := by
      rw [hF1, hF2, latticeBridgeWalk, hk_eq, hAk]
      push_cast
      field_simp [hM_ne]
      ring
    refine ⟨⟨k, Nat.lt_succ_of_le hk_le⟩, ?_⟩
    rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) M), ← abs_mul, hdiff,
      ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hrealize (k : Fin (2 * M + 1)) :
      ∃ t : ℝ, (M : ℝ) * |Ch07.finiteEmpiricalCDF x₁ t - Ch07.finiteEmpiricalCDF x₂ t| =
        ((latticeBridgeWalk S k.val).natAbs : ℝ) := by
    by_cases hk0 : k.val = 0
    · let t : ℝ := z (π ⟨0, by omega⟩) - 1
      have hFLT : (Finset.univ.filter fun r : Fin (2 * M) ↦ z (π r) ≤ t) = ∅ := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
          not_le]
        have hle : z (π ⟨0, by omega⟩) ≤ z (π r) :=
          hz.monotone (show (⟨0, by omega⟩ : Fin (2 * M)) ≤ r from Nat.zero_le _)
        linarith
      have hF1 : Ch07.finiteEmpiricalCDF x₁ t = 0 := by
        rw [Ch07.finiteEmpiricalCDF_apply]
        have hzero : ∀ i : Fin M, (Set.Iic t).indicator (1 : ℝ → ℝ) (x₁ i) = 0 := by
          intro i
          have hr := (Finset.eq_empty_iff_forall_notMem.mp hFLT) (π.symm (e (.inl i)))
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply,
            not_le] at hr
          simp [x₁, Set.mem_Iic, hr.not_ge]
        simp [hzero]
      have hF2 : Ch07.finiteEmpiricalCDF x₂ t = 0 := by
        rw [Ch07.finiteEmpiricalCDF_apply]
        have hzero : ∀ j : Fin M, (Set.Iic t).indicator (1 : ℝ → ℝ) (x₂ j) = 0 := by
          intro j
          have hr := (Finset.eq_empty_iff_forall_notMem.mp hFLT) (π.symm (e (.inr j)))
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply,
            not_le] at hr
          simp [x₂, Set.mem_Iic, hr.not_ge]
        simp [hzero]
      refine ⟨t, ?_⟩
      simp [hk0, hF1, hF2, latticeBridgeWalk_zero]
    · have hk_pos : 0 < k.val := Nat.pos_of_ne_zero hk0
      have hk1_lt : k.val - 1 < 2 * M := by omega
      let r₀ : Fin (2 * M) := ⟨k.val - 1, hk1_lt⟩
      let t : ℝ := z (π r₀)
      have hFLT : (Finset.univ.filter fun r : Fin (2 * M) ↦ z (π r) ≤ t) =
          Finset.univ.filter fun r : Fin (2 * M) ↦ r.val < k.val := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, t]
        have hle : z (π r) ≤ z (π r₀) ↔ r ≤ r₀ := hz.le_iff_le
        rw [hle]
        change r.val ≤ k.val - 1 ↔ r.val < k.val
        omega
      let A : Finset (Fin (2 * M)) := S.filter fun r ↦ r.val < k.val
      let B : Finset (Fin (2 * M)) := (Finset.univ \ S).filter fun r ↦ r.val < k.val
      have hA_card : (Finset.univ.filter fun i : Fin M ↦ x₁ i ≤ t).card = A.card := by
        refine Finset.card_bij (fun i _ ↦ π.symm (e (.inl i))) ?_ ?_ ?_
        · intro i hi
          have hmem :
              π.symm (e (.inl i)) ∈ Finset.univ.filter fun r : Fin (2 * M) ↦ z (π r) ≤ t := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            simpa using (Finset.mem_filter.mp hi).right
          rw [hFLT] at hmem
          exact Finset.mem_filter.mpr
            ⟨(hmemS _).mpr ⟨i, by simp⟩, (Finset.mem_filter.mp hmem).right⟩
        · intro i₁ _ i₂ _ h
          exact Sum.inl.inj (e.injective (π.symm.injective h))
        · intro r hr
          obtain ⟨i, hi⟩ := (hmemS r).mp (Finset.mem_filter.mp hr).left
          have hmem : r ∈ Finset.univ.filter fun r' : Fin (2 * M) ↦ z (π r') ≤ t := by
            rw [hFLT]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).right⟩
          have hle : x₁ i ≤ t := by
            simpa [x₁, hi] using (Finset.mem_filter.mp hmem).right
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩,
            by rw [← hi, Equiv.symm_apply_apply]⟩
      have hB_card : (Finset.univ.filter fun j : Fin M ↦ x₂ j ≤ t).card = B.card := by
        refine Finset.card_bij (fun j _ ↦ π.symm (e (.inr j))) ?_ ?_ ?_
        · intro j hj
          have hmem :
              π.symm (e (.inr j)) ∈ Finset.univ.filter fun r : Fin (2 * M) ↦ z (π r) ≤ t := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            simpa using (Finset.mem_filter.mp hj).right
          rw [hFLT] at hmem
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (hnotS _).mpr ⟨j, by simp⟩⟩,
              (Finset.mem_filter.mp hmem).right⟩
        · intro j₁ _ j₂ _ h
          exact Sum.inr.inj (e.injective (π.symm.injective h))
        · intro r hr
          obtain ⟨j, hj⟩ := (hnotS r).mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hr).left).right
          have hmem : r ∈ Finset.univ.filter fun r' : Fin (2 * M) ↦ z (π r') ≤ t := by
            rw [hFLT]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).right⟩
          have hle : x₂ j ≤ t := by
            simpa [x₂, hj] using (Finset.mem_filter.mp hmem).right
          exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩,
            by rw [← hj, Equiv.symm_apply_apply]⟩
      have hUlt_card : (Finset.univ.filter fun r : Fin (2 * M) ↦ r.val < k.val).card = k.val :=
        card_filter_fin_lt (by omega)
      have hAB_part : (Finset.univ.filter fun r : Fin (2 * M) ↦ r.val < k.val) = A ∪ B := by
        ext r
        simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff,
          Finset.mem_univ, true_and]
        by_cases hrS : r ∈ S <;> simp [hrS]
      have hAB_disj : Disjoint A B := Finset.disjoint_left.mpr fun r hA hB ↦ by
        simp only [A, B, Finset.mem_filter, Finset.mem_sdiff] at hA hB
        exact hB.left.right hA.left
      have hk_eq : k.val = A.card + B.card := by
        rw [← hUlt_card, hAB_part, Finset.card_union_of_disjoint hAB_disj]
      have hF1 : Ch07.finiteEmpiricalCDF x₁ t = (M : ℝ)⁻¹ * (A.card : ℝ) := by
        rw [Ch07.finiteEmpiricalCDF_apply, Fintype.card_fin]
        congr 1
        have hind_eq : ∑ i : Fin M, (Set.Iic t).indicator (1 : ℝ → ℝ) (x₁ i) =
            ((Finset.univ.filter fun i : Fin M ↦ x₁ i ≤ t).card : ℝ) := by
          rw [Finset.card_filter]
          push_cast
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hle : x₁ i ≤ t <;> simp [Set.mem_Iic, hle]
        rw [hind_eq, hA_card]
      have hF2 : Ch07.finiteEmpiricalCDF x₂ t = (M : ℝ)⁻¹ * (B.card : ℝ) := by
        rw [Ch07.finiteEmpiricalCDF_apply, Fintype.card_fin]
        congr 1
        have hind_eq : ∑ j : Fin M, (Set.Iic t).indicator (1 : ℝ → ℝ) (x₂ j) =
            ((Finset.univ.filter fun j : Fin M ↦ x₂ j ≤ t).card : ℝ) := by
          rw [Finset.card_filter]
          push_cast
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hle : x₂ j ≤ t <;> simp [Set.mem_Iic, hle]
        rw [hind_eq, hB_card]
      have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
      have hAk : (S.filter fun r : Fin (2 * M) ↦ r.val < A.card + B.card) = A :=
        hk_eq ▸ rfl
      have hdiff : (M : ℝ) * (Ch07.finiteEmpiricalCDF x₁ t - Ch07.finiteEmpiricalCDF x₂ t) =
          ((latticeBridgeWalk S k.val : ℤ) : ℝ) := by
        rw [hF1, hF2, latticeBridgeWalk, hk_eq, hAk]
        push_cast
        field_simp [hM_ne]
        ring
      refine ⟨t, ?_⟩
      rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) M), ← abs_mul, hdiff,
        ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  let Nsup : ℕ := Finset.univ.sup' Finset.univ_nonempty fun k : Fin (2 * M + 1) ↦
    (latticeBridgeWalk S k.val).natAbs
  have hbdd : BddAbove (Set.range fun t : ℝ ↦
      |Ch07.finiteEmpiricalCDF x₁ t - Ch07.finiteEmpiricalCDF x₂ t|) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨t, rfl⟩
    have h1' : 0 ≤ Ch07.finiteEmpiricalCDF x₁ t := by
      rw [Ch07.finiteEmpiricalCDF_apply]
      exact mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    have h1u : Ch07.finiteEmpiricalCDF x₁ t ≤ 1 := by
      rw [Ch07.finiteEmpiricalCDF_apply, Fintype.card_fin]
      calc ((M : ℕ) : ℝ)⁻¹ * ∑ i : Fin M, (Set.Iic t).indicator (1 : ℝ → ℝ) (x₁ i)
          ≤ ((M : ℕ) : ℝ)⁻¹ * ∑ _i : Fin M, (1 : ℝ) := by
            gcongr with i _
            by_cases hi : x₁ i ≤ t <;> simp [Set.mem_Iic, hi]
        _ = 1 := by
            simp [Nat.cast_ne_zero.mpr hM.ne']
    have h2' : 0 ≤ Ch07.finiteEmpiricalCDF x₂ t := by
      rw [Ch07.finiteEmpiricalCDF_apply]
      exact mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    have h2u : Ch07.finiteEmpiricalCDF x₂ t ≤ 1 := by
      rw [Ch07.finiteEmpiricalCDF_apply, Fintype.card_fin]
      calc ((M : ℕ) : ℝ)⁻¹ * ∑ j : Fin M, (Set.Iic t).indicator (1 : ℝ → ℝ) (x₂ j)
          ≤ ((M : ℕ) : ℝ)⁻¹ * ∑ _j : Fin M, (1 : ℝ) := by
            gcongr with j _
            by_cases hj : x₂ j ≤ t <;> simp [Set.mem_Iic, hj]
        _ = 1 := by
            simp [Nat.cast_ne_zero.mpr hM.ne']
    rw [abs_le]
    constructor <;> linarith
  rw [ksTwoSampleDist_eq_iSup]
  refine le_antisymm ?_ ?_
  · rw [Real.mul_iSup_of_nonneg (Nat.cast_nonneg M)]
    refine ciSup_le fun t ↦ ?_
    obtain ⟨k, hk⟩ := hpoint t
    rw [hk]
    exact_mod_cast Finset.le_sup'
      (fun k : Fin (2 * M + 1) ↦ (latticeBridgeWalk S k.val).natAbs) (Finset.mem_univ k)
  · obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      fun k : Fin (2 * M + 1) ↦ (latticeBridgeWalk S k.val).natAbs
    obtain ⟨t₀, ht₀⟩ := hrealize k₀
    have hN_eq : (Nsup : ℝ) = (M : ℝ) *
        |Ch07.finiteEmpiricalCDF x₁ t₀ - Ch07.finiteEmpiricalCDF x₂ t₀| := by
      rw [ht₀]
      exact_mod_cast hk₀
    rw [hN_eq]
    gcongr
    exact le_ciSup hbdd t₀

private lemma ksTwoSampleDist_pi_ae_pos_nat {M : ℕ} (hM : 0 < M) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] [NullSingletonClass ν] :
    let e : Fin M ⊕ Fin M ≃ Fin (2 * M) := finSumFinEquiv.trans (finCongr (two_mul M).symm)
    ∀ᵐ z ∂Measure.pi (fun _ : Fin (2 * M) ↦ ν),
      ∃ k : ℕ, 0 < k ∧
        haveI : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
        (M : ℝ) * ksTwoSampleDist (fun i : Fin M ↦ z (e (.inl i)))
          (fun j : Fin M ↦ z (e (.inr j))) = (k : ℝ) := by
  intro e
  let ρ : Measure (Fin (2 * M) → ℝ) := Measure.pi fun _ : Fin (2 * M) ↦ ν
  have hind : iIndepFun (fun k (z : Fin (2 * M) → ℝ) ↦ z k) ρ :=
    iIndepFun_pi (fun _ ↦ aemeasurable_id)
  have hnull : ∀ k x, ρ.map (fun z : Fin (2 * M) → ℝ ↦ z k) {x} = 0 := fun k x ↦ by
    rw [(measurePreserving_eval (fun _ : Fin (2 * M) ↦ ν) k).map_eq]
    exact measure_singleton x
  have hae_inj := ae_injective_of_iIndepFun_nullSingletonClass hind
    (fun k ↦ (measurable_pi_apply k).aemeasurable) hnull
  filter_upwards [hae_inj] with z hz
  let π : Equiv.Perm (Fin (2 * M)) := Tuple.sort z
  have hstrict : StrictMono (z ∘ π) :=
    (Tuple.monotone_sort z).strictMono_of_injective (hz.comp π.injective)
  have heq := ksTwoSampleDist_on_perm_order hM π z hstrict
  refine ⟨Finset.univ.sup' Finset.univ_nonempty fun k : Fin (2 * M + 1) ↦
    (latticeBridgeWalk (permOrderSubset M π) k.val).natAbs, ?_, heq⟩
  have h1_mem : (⟨1, by omega⟩ : Fin (2 * M + 1)) ∈ Finset.univ := Finset.mem_univ _
  have h1_le := Finset.le_sup' (fun k : Fin (2 * M + 1) ↦
    (latticeBridgeWalk (permOrderSubset M π) k.val).natAbs) h1_mem
  have h1_abs : (latticeBridgeWalk (permOrderSubset M π) 1).natAbs = 1 := by
    have hflt_le : ((permOrderSubset M π).filter fun i : Fin (2 * M) ↦ i.val < 1).card ≤ 1 := by
      have hsub : ((permOrderSubset M π).filter fun i : Fin (2 * M) ↦ i.val < 1) ⊆
          (Finset.univ : Finset (Fin (2 * M))).filter fun i ↦ i.val < 1 :=
        Finset.filter_subset_filter _ (Finset.subset_univ _)
      exact (Finset.card_le_card hsub).trans_eq (card_filter_fin_lt (by omega : 1 ≤ 2 * M))
    rw [latticeBridgeWalk]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hflt_le with h0 | h1
    · rw [h0]; simp
    · rw [h1]; simp
  dsimp only at h1_le
  omega

/-- **Exact Equal-Sample Combinatorial KS Formula for Any Atomless Law**
(Wasserman, Theorem 15.12): for i.i.d. draws from an atomless probability distribution `ν`
with equal sample sizes `m + 1`,
`ℙ((m + 1) * D_{m+1,m+1} < c) = 1 - 2 ∑_{j=1}^{m+1} (-1)^{j-1} C(2m+2, m+1 + jc) / C(2m+2, m+1)`. -/
theorem ksTwoSampleDist_atomless_eq_lattice_prob {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (ν : Measure ℝ) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] {U V : ℕ → Ω → ℝ}
    (hind_U : iIndepFun U μ) (hind_V : iIndepFun V μ)
    (hind_UV : IndepFun (fun ω i ↦ U i ω) (fun ω j ↦ V j ω) μ)
    (hU : ∀ i, HasLaw (U i) ν μ) (hV : ∀ j, HasLaw (V j) ν μ) (m c : ℕ) (hc : 0 < c) :
    μ.real {ω | ((m + 1 : ℕ) : ℝ) *
        ksTwoSampleDist (fun i : Fin (m + 1) ↦ U i ω) (fun j : Fin (m + 1) ↦ V j ω) <
        (c : ℝ)} =
      1 - 2 * ∑ j ∈ Finset.Icc 1 (m + 1), ((-1 : ℝ) ^ (j - 1)) *
        ((Nat.choose (2 * (m + 1)) (m + 1 + j * c) : ℝ) /
          (Nat.choose (2 * (m + 1)) (m + 1) : ℝ)) := by
  classical
  let M : ℕ := m + 1
  have hM : 0 < M := Nat.succ_pos m
  let e : Fin M ⊕ Fin M ≃ Fin (2 * M) := finSumFinEquiv.trans (finCongr (two_mul M).symm)
  let Z : Fin (2 * M) → Ω → ℝ :=
    (Sum.elim (fun i : Fin M ↦ U i.val) (fun j : Fin M ↦ V j.val)) ∘ e.symm
  have hind_U' : iIndepFun (fun i : Fin M ↦ U i.val) μ :=
    hind_U.precomp (g := (Fin.val : Fin M → ℕ)) Fin.val_injective
  have hind_V' : iIndepFun (fun j : Fin M ↦ V j.val) μ :=
    hind_V.precomp (g := (Fin.val : Fin M → ℕ)) Fin.val_injective
  have hφ : Measurable (fun (f : ℕ → ℝ) (i : Fin M) ↦ f i.val) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val
  have hψ : Measurable (fun (g : ℕ → ℝ) (j : Fin M) ↦ g j.val) :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.val
  have hind_UV' : IndepFun (fun ω (i : Fin M) ↦ U i.val ω)
      (fun ω (j : Fin M) ↦ V j.val ω) μ :=
    hind_UV.comp hφ hψ
  have hind_sum : iIndepFun (Sum.elim (fun i : Fin M ↦ U i.val)
      (fun j : Fin M ↦ V j.val)) μ :=
    iIndepFun_sumElim_of_indepFun hind_U' hind_V' hind_UV'
  have hind_Z : iIndepFun Z μ := hind_sum.precomp (g := e.symm) e.symm.injective
  have hZ_aem : ∀ k, AEMeasurable (Z k) μ := fun k ↦ by
    cases h : e.symm k with
    | inl i =>
      simpa [Z, Function.comp_def, h] using (hU i.val).aemeasurable
    | inr j =>
      simpa [Z, Function.comp_def, h] using (hV j.val).aemeasurable
  have hZ_map : ∀ k, μ.map (Z k) = ν := fun k ↦ by
    cases h : e.symm k with
    | inl i =>
      simpa [Z, Function.comp_def, h] using (hU i.val).map_eq
    | inr j =>
      simpa [Z, Function.comp_def, h] using (hV j.val).map_eq
  let ρ : Measure (Fin (2 * M) → ℝ) := Measure.pi fun _ : Fin (2 * M) ↦ ν
  have hmap_Z : μ.map (fun ω k ↦ Z k ω) = ρ := by
    rw [hind_Z.map_fun_eq_pi_map hZ_aem,
      show (fun k ↦ μ.map (Z k)) = (fun _ : Fin (2 * M) ↦ ν) from funext hZ_map]
  let x₁ : (Fin (2 * M) → ℝ) → Fin M → ℝ := fun z i ↦ z (e (.inl i))
  let x₂ : (Fin (2 * M) → ℝ) → Fin M → ℝ := fun z j ↦ z (e (.inr j))
  have hx₁_eq (ω : Ω) : x₁ (fun k ↦ Z k ω) = fun i : Fin M ↦ U i.val ω := by
    ext i; simp [x₁, Z]
  have hx₂_eq (ω : Ω) : x₂ (fun k ↦ Z k ω) = fun j : Fin M ↦ V j.val ω := by
    ext j; simp [x₂, Z]
  let f_stat : (Fin (2 * M) → ℝ) → ℝ := fun z ↦ (M : ℝ) * ksTwoSampleDist (x₁ z) (x₂ z)
  have hf_meas : Measurable f_stat := by
    let Y₁ : ℕ → (Fin (2 * M) → ℝ) → ℝ :=
      fun i z ↦ if h : i < M then z (e (.inl ⟨i, h⟩)) else 0
    let Y₂ : ℕ → (Fin (2 * M) → ℝ) → ℝ :=
      fun j z ↦ if h : j < M then z (e (.inr ⟨j, h⟩)) else 0
    have hY₁m : ∀ i, Measurable (Y₁ i) := fun i ↦ by
      by_cases h : i < M
      · simpa [Y₁, h] using measurable_pi_apply (e (.inl ⟨i, h⟩))
      · simp [Y₁, h]
    have hY₂m : ∀ j, Measurable (Y₂ j) := fun j ↦ by
      by_cases h : j < M
      · simpa [Y₂, h] using measurable_pi_apply (e (.inr ⟨j, h⟩))
      · simp [Y₂, h]
    have heq : f_stat = fun z ↦ (M : ℝ) * ksTwoSampleDist
        (fun i : Fin (m + 1) ↦ Y₁ i z) (fun j : Fin (m + 1) ↦ Y₂ j z) := by
      ext z
      have h1 : (fun i : Fin (m + 1) ↦ Y₁ i z) = x₁ z := by
        ext i
        have hi : i.val < M := i.isLt
        simp [Y₁, x₁, hi]
      have h2 : (fun j : Fin (m + 1) ↦ Y₂ j z) = x₂ z := by
        ext j
        have hj : j.val < M := j.isLt
        simp [Y₂, x₂, hj]
      simp [f_stat, h1, h2]
    rw [heq]
    exact measurable_const.mul (measurable_ksTwoSampleDist hY₁m hY₂m m m)
  have hS_meas : MeasurableSet {z : Fin (2 * M) → ℝ | f_stat z < (c : ℝ)} :=
    hf_meas measurableSet_Iio
  have hreal_map :
      μ.real {ω | ((m + 1 : ℕ) : ℝ) *
          ksTwoSampleDist (fun i : Fin (m + 1) ↦ U i ω) (fun j : Fin (m + 1) ↦ V j ω) <
          (c : ℝ)} =
        ρ.real {z : Fin (2 * M) → ℝ | f_stat z < (c : ℝ)} := by
    have hpre :
        {ω | ((m + 1 : ℕ) : ℝ) *
            ksTwoSampleDist (fun i : Fin (m + 1) ↦ U i ω) (fun j : Fin (m + 1) ↦ V j ω) <
            (c : ℝ)} =
          (fun ω k ↦ Z k ω) ⁻¹' {z : Fin (2 * M) → ℝ | f_stat z < (c : ℝ)} := by
      ext ω
      simp [f_stat, M, hx₁_eq ω, hx₂_eq ω]
    rw [hpre, measureReal_def, measureReal_def, ← hmap_Z,
      Measure.map_apply_of_aemeasurable (aemeasurable_pi_iff.mpr hZ_aem) hS_meas]
  rw [hreal_map]
  let E_perm (π : Equiv.Perm (Fin (2 * M))) : Set (Fin (2 * M) → ℝ) :=
    {z | StrictMono (z ∘ π)}
  have hE_meas (π : Equiv.Perm (Fin (2 * M))) : MeasurableSet (E_perm π) := by
    have heq : E_perm π =
        ⋂ i : Fin (2 * M), ⋂ j : Fin (2 * M),
          if i < j then {z : Fin (2 * M) → ℝ | z (π i) < z (π j)} else Set.univ := by
      ext z
      simp only [E_perm, Set.mem_iInter, StrictMono]
      constructor
      · intro h i j
        split_ifs with hij
        · exact h hij
        · trivial
      · intro h i j hij
        simpa [hij] using h i j
    rw [heq]
    refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
    split_ifs
    · exact measurableSet_lt (measurable_pi_apply (π i)) (measurable_pi_apply (π j))
    · exact MeasurableSet.univ
  have hE_prob (π : Equiv.Perm (Fin (2 * M))) : ρ (E_perm π) = ρ (E_perm 1) := by
    let mp := measurePreserving_piCongrLeft (fun _ : Fin (2 * M) ↦ ν) π.symm
    have hpre : (MeasurableEquiv.piCongrLeft (fun _ : Fin (2 * M) ↦ ℝ) π.symm) ⁻¹'
        E_perm 1 = E_perm π := by
      ext z
      simp [E_perm, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft, Function.comp_def]
    rw [← hpre, mp.measure_preimage (hE_meas 1).nullMeasurableSet]
  have hE_disj : Pairwise fun π₁ π₂ ↦ Disjoint (E_perm π₁) (E_perm π₂) := by
    intro π₁ π₂ hne
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    have hrange : Set.range (z ∘ π₁) = Set.range (z ∘ π₂) := by
      ext y
      simp only [Set.mem_range, Function.comp_apply]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨π₂.symm (π₁ i), by simpa using hi⟩,
        fun ⟨i, hi⟩ ↦ ⟨π₁.symm (π₂ i), by simpa using hi⟩⟩
    have hfun : z ∘ π₁ = z ∘ π₂ := strictMono_eq_of_range_eq hz₁ hz₂ hrange
    have hz_inj : Function.Injective z := fun a b hab ↦ by
      have ha : a = π₁ (π₁.symm a) := (π₁.apply_symm_apply a).symm
      have hb : b = π₁ (π₁.symm b) := (π₁.apply_symm_apply b).symm
      have hinj : π₁.symm a = π₁.symm b := hz₁.injective (by simpa [Function.comp_def] using hab)
      rw [ha, hb, hinj]
    exact hne (Equiv.ext fun i ↦ hz_inj (congrFun hfun i))
  have hind_ρ : iIndepFun (fun k (z : Fin (2 * M) → ℝ) ↦ z k) ρ :=
    iIndepFun_pi (fun _ ↦ aemeasurable_id)
  have hnull_ρ : ∀ k x, ρ.map (fun z : Fin (2 * M) → ℝ ↦ z k) {x} = 0 := fun k x ↦ by
    rw [(measurePreserving_eval (fun _ : Fin (2 * M) ↦ ν) k).map_eq]
    exact measure_singleton x
  have hae_inj := ae_injective_of_iIndepFun_nullSingletonClass hind_ρ
    (fun k ↦ (measurable_pi_apply k).aemeasurable) hnull_ρ
  have hE_union_ae : (⋃ π : Equiv.Perm (Fin (2 * M)), E_perm π) =ᵐ[ρ] (Set.univ : Set _) := by
    filter_upwards [hae_inj] with z hz
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact ⟨Tuple.sort z, (Tuple.monotone_sort z).strictMono_of_injective
      (hz.comp (Tuple.sort z).injective)⟩
  have hsum_univ :
      ∑ π : Equiv.Perm (Fin (2 * M)), ρ (E_perm π) = 1 := by
    have hbi : (⋃ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin (2 * M)))), E_perm π) =
        ⋃ π : Equiv.Perm (Fin (2 * M)), E_perm π := by
      simp
    rw [← measure_biUnion_finset (fun π₁ _ π₂ _ h ↦ hE_disj h) (fun π _ ↦ hE_meas π), hbi,
      measure_congr hE_union_ae, measure_univ]
  have hE1_val : ρ.real (E_perm 1) = ((Nat.factorial (2 * M) : ℕ) : ℝ)⁻¹ := by
    have h1 : ∑ _π : Equiv.Perm (Fin (2 * M)), ρ.real (E_perm 1) = 1 := by
      have hreal_sum := congrArg ENNReal.toReal hsum_univ
      rw [ENNReal.toReal_sum (fun π _ ↦ measure_ne_top ρ _), ENNReal.toReal_one] at hreal_sum
      calc ∑ _π : Equiv.Perm (Fin (2 * M)), ρ.real (E_perm 1)
          = ∑ π : Equiv.Perm (Fin (2 * M)), ρ.real (E_perm π) :=
            Finset.sum_congr rfl fun π _ ↦ by simp [measureReal_def, hE_prob π]
        _ = 1 := hreal_sum
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
      at h1
    have hfact_ne : ((Nat.factorial (2 * M) : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * M))
    exact eq_inv_of_mul_eq_one_right (by linarith)
  let goodSets : Finset (Finset (Fin (2 * M))) :=
    (Finset.univ : Finset (Finset (Fin (2 * M)))).filter fun S ↦
      S.card = M ∧ ∀ k ≤ 2 * M, |latticeBridgeWalk S k| < (c : ℤ)
  let goodPerms : Finset (Equiv.Perm (Fin (2 * M))) :=
    Finset.univ.filter fun π ↦ permOrderSubset M π ∈ goodSets
  have hgood_ae : {z : Fin (2 * M) → ℝ | f_stat z < (c : ℝ)} =ᵐ[ρ]
      ⋃ π ∈ goodPerms, E_perm π := by
    filter_upwards [hae_inj] with z hz
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · intro hlt
      let π : Equiv.Perm (Fin (2 * M)) := Tuple.sort z
      have hstrict : StrictMono (z ∘ π) :=
        (Tuple.monotone_sort z).strictMono_of_injective (hz.comp π.injective)
      have heq := ksTwoSampleDist_on_perm_order hM π z hstrict
      change f_stat z = _ at heq
      rw [heq] at hlt
      have hnat_lt :
          (Finset.univ.sup' Finset.univ_nonempty fun k : Fin (2 * M + 1) ↦
            (latticeBridgeWalk (permOrderSubset M π) k.val).natAbs) < c := by
        exact_mod_cast hlt
      refine ⟨π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, card_permOrderSubset M π, fun k hk ↦ ?_⟩⟩, hstrict⟩
      have hle := Finset.le_sup' (fun k : Fin (2 * M + 1) ↦
        (latticeBridgeWalk (permOrderSubset M π) k.val).natAbs)
        (Finset.mem_univ (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (2 * M + 1)))
      have hna_lt : (latticeBridgeWalk (permOrderSubset M π) k).natAbs < c :=
        lt_of_le_of_lt hle hnat_lt
      rw [Int.abs_eq_natAbs]
      exact Int.ofNat_lt.mpr hna_lt
    · rintro ⟨π, hπ, hstrict⟩
      have heq := ksTwoSampleDist_on_perm_order hM π z hstrict
      change f_stat z = _ at heq
      rw [heq]
      have hgood := (Finset.mem_filter.mp (Finset.mem_filter.mp hπ).right).right.right
      have hsup_lt :
          (Finset.univ.sup' Finset.univ_nonempty fun k : Fin (2 * M + 1) ↦
            (latticeBridgeWalk (permOrderSubset M π) k.val).natAbs) < c := by
        rw [Finset.sup'_lt_iff]
        intro k _
        have hlt_z := hgood k.val (Nat.lt_succ_iff.mp k.isLt)
        rw [Int.abs_eq_natAbs] at hlt_z
        exact_mod_cast hlt_z
      exact_mod_cast hsup_lt
  have hprob_good :
      ρ.real {z : Fin (2 * M) → ℝ | f_stat z < (c : ℝ)} =
        (goodPerms.card : ℝ) / ((Nat.factorial (2 * M) : ℕ) : ℝ) := by
    rw [measureReal_def, measure_congr hgood_ae,
      measure_biUnion_finset (fun π₁ _ π₂ _ h ↦ hE_disj h) (fun π _ ↦ hE_meas π),
      ENNReal.toReal_sum (fun π _ ↦ measure_ne_top ρ _)]
    calc ∑ π ∈ goodPerms, (ρ (E_perm π)).toReal
        = ∑ _π ∈ goodPerms, ((Nat.factorial (2 * M) : ℕ) : ℝ)⁻¹ :=
          Finset.sum_congr rfl fun π _ ↦ by rw [hE_prob π, ← measureReal_def, hE1_val]
      _ = (goodPerms.card : ℝ) / ((Nat.factorial (2 * M) : ℕ) : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  let S₀ : Finset (Fin (2 * M)) :=
    (Finset.univ : Finset (Fin (2 * M))).filter fun r ↦ r.val < M
  let fib (S : Finset (Fin (2 * M))) : Finset (Equiv.Perm (Fin (2 * M))) :=
    Finset.univ.filter fun π ↦ permOrderSubset M π = S
  let C : ℕ := (fib S₀).card
  have hC_pos : 0 < C := by
    dsimp only [C, fib]
    refine Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    ext r
    dsimp only [permOrderSubset, S₀]
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, Equiv.Perm.one_apply]
  have hgoodPerms_card : goodPerms.card = latticeBridgeGoodCount M c * C := by
    have hmap : goodPerms.card = ∑ S ∈ goodSets, (fib S).card := by
      have hcard := Finset.card_eq_sum_card_fiberwise
        (f := permOrderSubset M) (s := goodPerms) (t := goodSets)
        fun π hπ ↦ (Finset.mem_filter.mp hπ).right
      rw [hcard]
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      congr 1
      ext π
      simp only [goodPerms, fib, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨_, heq⟩ ↦ heq, fun heq ↦ ⟨heq ▸ hS, heq⟩⟩
    rw [hmap]
    calc ∑ S ∈ goodSets, (fib S).card
        = ∑ _S ∈ goodSets, C := Finset.sum_congr rfl fun S hS ↦
          permOrderSubset_fiber_card_eq M S (Finset.mem_filter.mp hS).right.left
      _ = goodSets.card * C := by rw [Finset.sum_const, smul_eq_mul]
      _ = latticeBridgeGoodCount M c * C := rfl
  let balSets : Finset (Finset (Fin (2 * M))) :=
    (Finset.univ : Finset (Fin (2 * M))).powersetCard M
  have hfact_card : Nat.factorial (2 * M) = Nat.choose (2 * M) M * C := by
    have hmap : (Finset.univ : Finset (Equiv.Perm (Fin (2 * M)))).card =
        ∑ S ∈ balSets, (fib S).card := by
      have hcard := Finset.card_eq_sum_card_fiberwise
        (f := permOrderSubset M) (s := Finset.univ) (t := balSets)
        fun π _ ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, card_permOrderSubset M π⟩
      rw [hcard]
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hmap
    rw [hmap]
    calc ∑ S ∈ balSets, (fib S).card
        = ∑ _S ∈ balSets, C := Finset.sum_congr rfl fun S hS ↦
          permOrderSubset_fiber_card_eq M S (Finset.mem_powersetCard.mp hS).right
      _ = balSets.card * C := by rw [Finset.sum_const, smul_eq_mul]
      _ = Nat.choose (2 * M) M * C := by
          rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hratio : (goodPerms.card : ℝ) / ((Nat.factorial (2 * M) : ℕ) : ℝ) =
      (latticeBridgeGoodCount M c : ℝ) / (Nat.choose (2 * M) M : ℝ) := by
    rw [hgoodPerms_card, hfact_card]
    push_cast
    have hC_ne : (C : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hC_pos.ne'
    rw [mul_div_mul_right _ _ hC_ne]
  rw [hprob_good, hratio, latticeBridgeGoodCount_eq_sub M c hc]
  have hden_ne : (Nat.choose (2 * M) M : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  rw [sub_div, div_self hden_ne, mul_div_assoc, Finset.sum_div]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- **Exact Equal-Sample Uniform KS Formula** (Wasserman, Theorem 15.12):
specialization of `ksTwoSampleDist_atomless_eq_lattice_prob` to i.i.d. `Uniform[0, 1]` samples. -/
theorem ksTwoSampleDist_uniform_eq_lattice_prob {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {U V : ℕ → Ω → ℝ}
    (hind_U : iIndepFun U μ) (hind_V : iIndepFun V μ)
    (hind_UV : IndepFun (fun ω i ↦ U i ω) (fun ω j ↦ V j ω) μ)
    (hU : ∀ i, HasLaw (U i) (volume.restrict (Set.Icc (0 : ℝ) 1)) μ)
    (hV : ∀ j, HasLaw (V j) (volume.restrict (Set.Icc (0 : ℝ) 1)) μ)
    (m c : ℕ) (hc : 0 < c) :
    μ.real {ω | ((m + 1 : ℕ) : ℝ) *
        ksTwoSampleDist (fun i : Fin (m + 1) ↦ U i ω) (fun j : Fin (m + 1) ↦ V j ω) <
        (c : ℝ)} =
      1 - 2 * ∑ j ∈ Finset.Icc 1 (m + 1), ((-1 : ℝ) ^ (j - 1)) *
        ((Nat.choose (2 * (m + 1)) (m + 1 + j * c) : ℝ) /
          (Nat.choose (2 * (m + 1)) (m + 1) : ℝ)) := by
  have _prob : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    ⟨by simp⟩
  have _null : NullSingletonClass (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    ⟨fun x ↦ le_bot_iff.mp ((Measure.restrict_apply_le _ _).trans_eq (measure_singleton x))⟩
  exact ksTwoSampleDist_atomless_eq_lattice_prob
    (volume.restrict (Set.Icc (0 : ℝ) 1)) hind_U hind_V hind_UV hU hV m c hc

private lemma ksTwoSampleDist_atomless_ae_pos_nat {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (ν : Measure ℝ) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] {U V : ℕ → Ω → ℝ}
    (hind_U : iIndepFun U μ) (hind_V : iIndepFun V μ)
    (hind_UV : IndepFun (fun ω i ↦ U i ω) (fun ω j ↦ V j ω) μ)
    (hU : ∀ i, HasLaw (U i) ν μ) (hV : ∀ j, HasLaw (V j) ν μ) (m : ℕ) :
    ∀ᵐ ω ∂μ, ∃ k : ℕ, 0 < k ∧
      ((m + 1 : ℕ) : ℝ) *
        ksTwoSampleDist (fun i : Fin (m + 1) ↦ U i ω) (fun j : Fin (m + 1) ↦ V j ω) =
        (k : ℝ) := by
  let M : ℕ := m + 1
  have hM : 0 < M := Nat.succ_pos m
  let e : Fin M ⊕ Fin M ≃ Fin (2 * M) := finSumFinEquiv.trans (finCongr (two_mul M).symm)
  let Z : Fin (2 * M) → Ω → ℝ :=
    (Sum.elim (fun i : Fin M ↦ U i.val) (fun j : Fin M ↦ V j.val)) ∘ e.symm
  have hind_U' : iIndepFun (fun i : Fin M ↦ U i.val) μ :=
    hind_U.precomp (g := (Fin.val : Fin M → ℕ)) Fin.val_injective
  have hind_V' : iIndepFun (fun j : Fin M ↦ V j.val) μ :=
    hind_V.precomp (g := (Fin.val : Fin M → ℕ)) Fin.val_injective
  have hφ : Measurable (fun (f : ℕ → ℝ) (i : Fin M) ↦ f i.val) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val
  have hψ : Measurable (fun (g : ℕ → ℝ) (j : Fin M) ↦ g j.val) :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.val
  have hind_UV' : IndepFun (fun ω (i : Fin M) ↦ U i.val ω)
      (fun ω (j : Fin M) ↦ V j.val ω) μ :=
    hind_UV.comp hφ hψ
  have hind_sum : iIndepFun (Sum.elim (fun i : Fin M ↦ U i.val)
      (fun j : Fin M ↦ V j.val)) μ :=
    iIndepFun_sumElim_of_indepFun hind_U' hind_V' hind_UV'
  have hind_Z : iIndepFun Z μ := hind_sum.precomp (g := e.symm) e.symm.injective
  have hZ_aem : ∀ k, AEMeasurable (Z k) μ := fun k ↦ by
    cases h : e.symm k with
    | inl i => simpa [Z, Function.comp_def, h] using (hU i.val).aemeasurable
    | inr j => simpa [Z, Function.comp_def, h] using (hV j.val).aemeasurable
  have hZ_map : ∀ k, μ.map (Z k) = ν := fun k ↦ by
    cases h : e.symm k with
    | inl i => simpa [Z, Function.comp_def, h] using (hU i.val).map_eq
    | inr j => simpa [Z, Function.comp_def, h] using (hV j.val).map_eq
  let ρ : Measure (Fin (2 * M) → ℝ) := Measure.pi fun _ : Fin (2 * M) ↦ ν
  have hlaw : HasLaw (fun ω k ↦ Z k ω) ρ μ :=
    ⟨aemeasurable_pi_iff.mpr hZ_aem, by
      rw [hind_Z.map_fun_eq_pi_map hZ_aem,
        show (fun k ↦ μ.map (Z k)) = (fun _ : Fin (2 * M) ↦ ν) from funext hZ_map]⟩
  have hae := hlaw.ae (ksTwoSampleDist_pi_ae_pos_nat hM ν)
  filter_upwards [hae] with ω ⟨k, hk_pos, hkeq⟩
  have hx₁ : (fun i : Fin M ↦ Z (e (.inl i)) ω) = fun i : Fin M ↦ U i.val ω := by
    ext i; simp [Z]
  have hx₂ : (fun j : Fin M ↦ Z (e (.inr j)) ω) = fun j : Fin M ↦ V j.val ω := by
    ext j; simp [Z]
  have hkeq' : ((m + 1 : ℕ) : ℝ) *
      ksTwoSampleDist (fun i : Fin M ↦ Z (e (.inl i)) ω)
        (fun j : Fin M ↦ Z (e (.inr j)) ω) = (k : ℝ) := hkeq
  rw [hx₁, hx₂] at hkeq'
  exact ⟨k, hk_pos, hkeq'⟩

/-- **Equal-Sample KS Convergence to the Kolmogorov CDF** (Wasserman, Theorem 15.12):
for i.i.d. samples from an atomless probability distribution `ν` with equal sample sizes `m + 1`,
`ℙ(√((m + 1) / 2) * D_{m+1,m+1} ≤ t) → K(t)` for every `t : ℝ`. -/
theorem ksTwoSampleScaled_equal_tendsto_kolmogorovCDF {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (ν : Measure ℝ) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] {U V : ℕ → Ω → ℝ}
    (hind_U : iIndepFun U μ) (hind_V : iIndepFun V μ)
    (hind_UV : IndepFun (fun ω i ↦ U i ω) (fun ω j ↦ V j ω) μ)
    (hU : ∀ i, HasLaw (U i) ν μ) (hV : ∀ j, HasLaw (V j) ν μ) (t : ℝ) :
    Tendsto
      (fun m : ℕ ↦
        μ.real {ω | ksTwoSampleScaled
          (fun i : Fin (m + 1) ↦ U i ω) (fun j : Fin (m + 1) ↦ V j ω) ≤ t})
      atTop (𝓝 (kolmogorovCDF t)) := by
  have hscale (m : ℕ) (x₁ x₂ : Fin (m + 1) → ℝ) :
      ksTwoSampleScaled x₁ x₂ =
        (((m + 1 : ℕ) : ℝ) * ksTwoSampleDist x₁ x₂) / √(2 * ((m + 1 : ℕ) : ℝ)) := by
    have hm : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
    have hsqrt_eq :
        √((((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) /
            (((m + 1 : ℕ) : ℝ) + ((m + 1 : ℕ) : ℝ))) =
          ((m + 1 : ℕ) : ℝ) / √(2 * ((m + 1 : ℕ) : ℝ)) := by
      rw [eq_div_iff (Real.sqrt_pos.mpr (by positivity)).ne', ← Real.sqrt_mul (by positivity)]
      have h1 : (((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) /
            (((m + 1 : ℕ) : ℝ) + ((m + 1 : ℕ) : ℝ)) * (2 * ((m + 1 : ℕ) : ℝ)) =
          ((m + 1 : ℕ) : ℝ) ^ 2 := by
        field_simp [hm.ne']
        ring
      rw [h1, Real.sqrt_sq hm.le]
    rw [ksTwoSampleScaled]
    push_cast at hsqrt_eq ⊢
    rw [hsqrt_eq, div_mul_eq_mul_div]
  rcases le_or_gt t 0 with ht0 | ht_pos
  · simp only [kolmogorovCDF, ht0, ↓reduceIte]
    have hzero (m : ℕ) :
        μ.real {ω | ksTwoSampleScaled
          (fun i : Fin (m + 1) ↦ U i ω) (fun j : Fin (m + 1) ↦ V j ω) ≤ t} = 0 := by
      have hae := ksTwoSampleDist_atomless_ae_pos_nat ν hind_U hind_V hind_UV hU hV m
      have hnull_evt :
          {ω | ksTwoSampleScaled
            (fun i : Fin (m + 1) ↦ U i ω) (fun j : Fin (m + 1) ↦ V j ω) ≤ t} =ᵐ[μ]
            (∅ : Set Ω) := by
        filter_upwards [hae] with ω ⟨k, hk_pos, hkeq⟩
        simp only [Set.mem_empty_iff_false, iff_false, not_le]
        rw [hscale, hkeq]
        have hpos_k : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
        have hpos_den : 0 < √(2 * ((m + 1 : ℕ) : ℝ)) :=
          Real.sqrt_pos.mpr (by positivity)
        exact lt_of_le_of_lt ht0 (div_pos hpos_k hpos_den)
      rw [measureReal_def, measure_congr hnull_evt, measure_empty, ENNReal.toReal_zero]
    simp_rw [hzero]
    exact tendsto_const_nhds
  · have hno : ¬ t ≤ 0 := not_le.mpr ht_pos
    simp only [kolmogorovCDF, hno, ↓reduceIte]
    let c : ℕ → ℕ := fun M ↦ ⌊t * √(2 * (M : ℝ))⌋₊ + 1
    have hprob_eq (m : ℕ) :
        μ.real {ω | ksTwoSampleScaled
          (fun i : Fin (m + 1) ↦ U i ω) (fun j : Fin (m + 1) ↦ V j ω) ≤ t} =
          1 - 2 * ∑' j : ℕ, ((-1 : ℝ) ^ j) *
            ((Nat.choose (2 * (m + 1)) (m + 1 + (j + 1) * c (m + 1)) : ℝ) /
              (Nat.choose (2 * (m + 1)) (m + 1) : ℝ)) := by
      have hae := ksTwoSampleDist_atomless_ae_pos_nat ν hind_U hind_V hind_UV hU hV m
      have hevt_eq :
          {ω | ksTwoSampleScaled
            (fun i : Fin (m + 1) ↦ U i ω) (fun j : Fin (m + 1) ↦ V j ω) ≤ t} =ᵐ[μ]
            {ω | ((m + 1 : ℕ) : ℝ) *
              ksTwoSampleDist (fun i : Fin (m + 1) ↦ U i ω) (fun j : Fin (m + 1) ↦ V j ω) <
              (c (m + 1) : ℝ)} := by
        filter_upwards [hae] with ω ⟨k, _, hkeq⟩
        have hden : 0 < √(2 * ((m + 1 : ℕ) : ℝ)) := Real.sqrt_pos.mpr (by positivity)
        simp only [hscale, hkeq, div_le_iff₀ hden]
        have hfl_iff : (k : ℝ) ≤ t * √(2 * ((m + 1 : ℕ) : ℝ)) ↔
            (k : ℝ) < (c (m + 1) : ℝ) := by
          have h1 : (k : ℝ) ≤ t * √(2 * ((m + 1 : ℕ) : ℝ)) ↔
              k ≤ ⌊t * √(2 * ((m + 1 : ℕ) : ℝ))⌋₊ :=
            (Nat.le_floor_iff (by positivity)).symm
          have h2 : k ≤ ⌊t * √(2 * ((m + 1 : ℕ) : ℝ))⌋₊ ↔ k < c (m + 1) := by
            dsimp only [c]; omega
          rw [h1, h2]
          exact Nat.cast_lt.symm
        exact hfl_iff
      rw [measureReal_def, measure_congr hevt_eq, ← measureReal_def,
        ksTwoSampleDist_atomless_eq_lattice_prob ν hind_U hind_V hind_UV hU hV m (c (m + 1))
          (Nat.succ_pos _)]
      congr 1
      congr 1
      let g : ℕ → ℝ := fun j ↦ ((-1 : ℝ) ^ j) *
        ((Nat.choose (2 * (m + 1)) (m + 1 + (j + 1) * c (m + 1)) : ℝ) /
          (Nat.choose (2 * (m + 1)) (m + 1) : ℝ))
      have hzero_tail : ∀ j : ℕ, m + 1 ≤ j → g j = 0 := fun j hj ↦ by
        have hc1 : 1 ≤ c (m + 1) := Nat.succ_pos _
        have hgt : 2 * (m + 1) < m + 1 + (j + 1) * c (m + 1) := by nlinarith
        simp [g, Nat.choose_eq_zero_of_lt hgt]
      have htsum : ∑' j : ℕ, g j = ∑ j ∈ Finset.range (m + 1), g j :=
        tsum_eq_sum fun j hj ↦ hzero_tail j (by simpa [Finset.mem_range] using hj)
      rw [htsum]
      have hsum_eq :
          ∑ j ∈ Finset.Icc 1 (m + 1), ((-1 : ℝ) ^ (j - 1)) *
            ((Nat.choose (2 * (m + 1)) (m + 1 + j * c (m + 1)) : ℝ) /
              (Nat.choose (2 * (m + 1)) (m + 1) : ℝ)) =
            ∑ j ∈ Finset.range (m + 1), g j := by
        refine Finset.sum_bij (fun j _ ↦ j - 1)
          (fun j hj ↦ Finset.mem_range.mpr (by
            have hmem := Finset.mem_Icc.mp hj
            omega))
          (fun a ha b hb h ↦ by
            have ha' := Finset.mem_Icc.mp ha
            have hb' := Finset.mem_Icc.mp hb
            omega)
          (fun i hi ↦ ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, Finset.mem_range.mp hi⟩, by omega⟩)
          fun j hj ↦ ?_
        have hj' := (Finset.mem_Icc.mp hj).left
        have hsub : j - 1 + 1 = j := by omega
        dsimp only [g]
        rw [hsub]
      exact hsum_eq
    simp_rw [hprob_eq]
    let f : ℕ → ℕ → ℝ := fun M j ↦ ((-1 : ℝ) ^ j) *
      ((Nat.choose (2 * M) (M + (j + 1) * c M) : ℝ) / (Nat.choose (2 * M) M : ℝ))
    let bound : ℕ → ℝ := fun j ↦ Real.exp (-((j + 1 : ℕ) : ℝ) ^ 2 * t ^ 2)
    have hbound_sum : Summable bound := by
      have hgeo : Summable (fun j : ℕ ↦ (Real.exp (-t ^ 2)) ^ j) :=
        summable_geometric_of_lt_one (Real.exp_pos _).le
          (Real.exp_lt_one_iff.mpr (by nlinarith))
      refine Summable.of_nonneg_of_le (fun j ↦ (Real.exp_pos _).le) (fun j ↦ ?_) hgeo
      have hj1 : (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) ^ 2 := by
        push_cast
        nlinarith [show (0 : ℝ) ≤ (j : ℝ) by positivity]
      calc bound j = Real.exp (-((j + 1 : ℕ) : ℝ) ^ 2 * t ^ 2) := rfl
        _ ≤ Real.exp (-(j : ℝ) * t ^ 2) := by
            rw [Real.exp_le_exp]
            nlinarith
        _ = Real.exp ((j : ℝ) * (-t ^ 2)) := by ring_nf
        _ = (Real.exp (-t ^ 2)) ^ j := by
            rw [← Real.exp_natCast_mul]
    have hf_bound (M : ℕ) (hM : 0 < M) (j : ℕ) : ‖f M j‖ ≤ bound j := by
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
      have hrat := binomial_ratio_le_exp M ((j + 1) * c M) hM
      refine hrat.trans ?_
      rw [Real.exp_le_exp]
      have hfloor : t * √(2 * (M : ℝ)) ≤ (c M : ℝ) := by
        have := Nat.lt_floor_add_one (t * √(2 * (M : ℝ)))
        dsimp only [c]; push_cast; linarith
      have hc_sq : 2 * (M : ℝ) * t ^ 2 ≤ (c M : ℝ) ^ 2 := by
        have hnn : 0 ≤ t * √(2 * (M : ℝ)) := by positivity
        have h1 : (t * √(2 * (M : ℝ))) ^ 2 ≤ (c M : ℝ) ^ 2 := by nlinarith
        calc 2 * (M : ℝ) * t ^ 2 = t ^ 2 * (√(2 * (M : ℝ))) ^ 2 := by
              rw [Real.sq_sqrt (by positivity)]; ring
          _ = (t * √(2 * (M : ℝ))) ^ 2 := by ring
          _ ≤ (c M : ℝ) ^ 2 := h1
      have hk_sq : 2 * (M : ℝ) * ((j + 1 : ℕ) : ℝ) ^ 2 * t ^ 2 ≤
          (((j + 1) * c M : ℕ) : ℝ) ^ 2 := by
        have : (((j + 1) * c M : ℕ) : ℝ) ^ 2 = ((j + 1 : ℕ) : ℝ) ^ 2 * (c M : ℝ) ^ 2 := by
          push_cast; ring
        rw [this]
        nlinarith [hc_sq, show (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) ^ 2 by positivity]
      have h2M : (0 : ℝ) < 2 * (M : ℝ) := by positivity
      have hdiv : ((j + 1 : ℕ) : ℝ) ^ 2 * t ^ 2 ≤
          (((j + 1) * c M : ℕ) : ℝ) ^ 2 / (2 * (M : ℝ)) :=
        (le_div_iff₀ h2M).mpr (by linarith)
      rw [neg_div, neg_mul]
      exact neg_le_neg hdiv
    have hf_lim (j : ℕ) :
        Tendsto (fun m : ℕ ↦ f (m + 1) j) atTop
          (𝓝 (((-1 : ℝ) ^ j) * Real.exp (-2 * ((j + 1 : ℕ) : ℝ) ^ 2 * t ^ 2))) := by
      have hbase := (tendsto_binomial_ratio_exp (j + 1) (Nat.succ_pos j) ht_pos).comp
        (tendsto_add_atTop_nat 1)
      have hlim := hbase.const_mul ((-1 : ℝ) ^ j)
      simpa [f, c, Function.comp_def, mul_assoc] using hlim
    have htsum_lim :
        Tendsto (fun m : ℕ ↦ ∑' j : ℕ, f (m + 1) j) atTop
          (𝓝 (∑' j : ℕ, ((-1 : ℝ) ^ j) * Real.exp (-2 * ((j + 1 : ℕ) : ℝ) ^ 2 * t ^ 2))) :=
      tendsto_tsum_of_dominated_convergence hbound_sum hf_lim
        (Filter.Eventually.of_forall fun m j ↦ hf_bound (m + 1) (Nat.succ_pos m) j)
    exact tendsto_const_nhds.sub (htsum_lim.const_mul 2)

/-- Specialization of `ksTwoSampleScaled_equal_tendsto_kolmogorovCDF` to `Uniform[0, 1]`
samples. -/
theorem ksTwoSampleScaled_equal_uniform_tendsto_kolmogorovCDF {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {U V : ℕ → Ω → ℝ}
    (hind_U : iIndepFun U μ) (hind_V : iIndepFun V μ)
    (hind_UV : IndepFun (fun ω i ↦ U i ω) (fun ω j ↦ V j ω) μ)
    (hU : ∀ i, HasLaw (U i) (volume.restrict (Set.Icc (0 : ℝ) 1)) μ)
    (hV : ∀ j, HasLaw (V j) (volume.restrict (Set.Icc (0 : ℝ) 1)) μ) (t : ℝ) :
    Tendsto
      (fun m : ℕ ↦
        μ.real {ω | ksTwoSampleScaled
          (fun i : Fin (m + 1) ↦ U i ω) (fun j : Fin (m + 1) ↦ V j ω) ≤ t})
      atTop (𝓝 (kolmogorovCDF t)) := by
  have _prob : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp⟩
  have _null : NullSingletonClass (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    ⟨fun x ↦ le_bot_iff.mp ((Measure.restrict_apply_le _ _).trans_eq (measure_singleton x))⟩
  exact ksTwoSampleScaled_equal_tendsto_kolmogorovCDF
    (volume.restrict (Set.Icc (0 : ℝ) 1)) hind_U hind_V hind_UV hU hV t

/-! ### Part B: Uniform Empirical Process Donsker Theorem on `C(unitInterval, ℝ)` -/

private lemma integral_centered_indicator_uniform {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {U : Ω → ℝ}
    (hU : HasLaw U (volume.restrict (Set.Icc (0 : ℝ) 1)) μ)
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    ∫ ω, ((Set.Ioc a b).indicator (1 : ℝ → ℝ) (U ω) - (b - a)) ∂μ = 0 := by
  let ν : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hν : IsProbabilityMeasure ν := ⟨by simp [ν]⟩
  let f : ℝ → ℝ := fun x ↦ (Set.Ioc a b).indicator (1 : ℝ → ℝ) x - (b - a)
  have hf_ind : Measurable ((Set.Ioc a b).indicator (1 : ℝ → ℝ)) :=
    measurable_const.indicator measurableSet_Ioc
  have hf : Measurable f := hf_ind.sub measurable_const
  have hmap : ∫ ω, f (U ω) ∂μ = ∫ x, f x ∂ν := by
    rw [← integral_map hU.aemeasurable hf.aestronglyMeasurable, hU.map_eq]
  change ∫ ω, f (U ω) ∂μ = 0
  rw [hmap]
  have hint_ind : Integrable ((Set.Ioc a b).indicator (1 : ℝ → ℝ)) ν :=
    Integrable.of_bound hf_ind.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x ↦ by
      by_cases hx : x ∈ Set.Ioc a b <;> simp [hx])
  dsimp only [f]
  rw [integral_sub hint_ind (integrable_const _)]
  have hsub : Set.Ioc a b ∩ Set.Icc (0 : ℝ) 1 = Set.Ioc a b := by
    refine Set.inter_eq_left.mpr fun x hx ↦ ⟨ha0.trans hx.1.le, hx.2.trans hb1⟩
  have hind_eq : ∫ x, (Set.Ioc a b).indicator (1 : ℝ → ℝ) x ∂ν = b - a := by
    rw [integral_indicator measurableSet_Ioc]
    simp_rw [Pi.one_apply]
    rw [setIntegral_const, smul_eq_mul, mul_one,
      measureReal_def, Measure.restrict_apply measurableSet_Ioc, hsub, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  rw [hind_eq, integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one,
    one_mul, sub_self]

private lemma integral_sq_centered_indicator_uniform {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {U : Ω → ℝ}
    (hU : HasLaw U (volume.restrict (Set.Icc (0 : ℝ) 1)) μ)
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    ∫ ω, ((Set.Ioc a b).indicator (1 : ℝ → ℝ) (U ω) - (b - a)) ^ 2 ∂μ ≤ b - a := by
  let p : ℝ := b - a
  have hp0 : 0 ≤ p := sub_nonneg.mpr hab
  have hp1 : p ≤ 1 := by linarith
  have hf_ind : Measurable ((Set.Ioc a b).indicator (1 : ℝ → ℝ)) :=
    measurable_const.indicator measurableSet_Ioc
  have hmean : ∫ ω, ((Set.Ioc a b).indicator (1 : ℝ → ℝ) (U ω) - p) ∂μ = 0 :=
    integral_centered_indicator_uniform hU ha0 hab hb1
  have hint_ind : Integrable (fun ω ↦ (Set.Ioc a b).indicator (1 : ℝ → ℝ) (U ω)) μ :=
    Integrable.of_bound (hf_ind.comp_aemeasurable hU.aemeasurable).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ by
        by_cases h : U ω ∈ Set.Ioc a b <;> simp [h])
  have hI_eq : ∫ ω, (Set.Ioc a b).indicator (1 : ℝ → ℝ) (U ω) ∂μ = p := by
    have hsub := integral_sub hint_ind (integrable_const p)
    rw [integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one,
      one_mul] at hsub
    linarith [hmean, hsub]
  have hpw : ∀ ω, ((Set.Ioc a b).indicator (1 : ℝ → ℝ) (U ω) - p) ^ 2 =
      (1 - 2 * p) * (Set.Ioc a b).indicator (1 : ℝ → ℝ) (U ω) + p ^ 2 := fun ω ↦ by
    by_cases h : U ω ∈ Set.Ioc a b
    · simp [h]
      ring
    · simp [h]
  change ∫ ω, ((Set.Ioc a b).indicator (1 : ℝ → ℝ) (U ω) - p) ^ 2 ∂μ ≤ p
  simp_rw [hpw]
  rw [integral_add (hint_ind.const_mul _) (integrable_const _), integral_const_mul, hI_eq,
    integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul]
  nlinarith [sq_nonneg p]

private lemma bernoulli_sum_fourth_moment_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {N : ℕ} {U : Fin N → Ω → ℝ}
    (hind : iIndepFun U μ) (hU : ∀ i, HasLaw (U i) (volume.restrict (Set.Icc (0 : ℝ) 1)) μ)
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    ∫ ω, (∑ i : Fin N, ((Set.Ioc a b).indicator (1 : ℝ → ℝ) (U i ω) - (b - a))) ^ 4 ∂μ ≤
      (N : ℝ) * (b - a) + 3 * ((N : ℝ) * (b - a)) ^ 2 := by
  classical
  let p : ℝ := b - a
  have hp0 : 0 ≤ p := sub_nonneg.mpr hab
  have hp1 : p ≤ 1 := by linarith
  let f : ℝ → ℝ := fun x ↦ (Set.Ioc a b).indicator (1 : ℝ → ℝ) x - p
  have hf_meas : Measurable f := (measurable_const.indicator measurableSet_Ioc).sub measurable_const
  let Z : Fin N → Ω → ℝ := fun i ω ↦ f (U i ω)
  have hZ_aem : ∀ i, AEMeasurable (Z i) μ := fun i ↦ hf_meas.comp_aemeasurable (hU i).aemeasurable
  have hZ_indep : iIndepFun Z μ := hind.comp (fun _ ↦ f) (fun _ ↦ hf_meas)
  have hZ_bd : ∀ i ω, |Z i ω| ≤ 1 := fun i ω ↦ by
    dsimp only [Z, f]
    by_cases h : U i ω ∈ Set.Ioc a b
    · rw [Set.indicator_of_mem h, Pi.one_apply, abs_le]
      exact ⟨by linarith, by linarith⟩
    · rw [Set.indicator_of_notMem h, zero_sub, abs_neg, abs_of_nonneg hp0]
      exact hp1
  have hZ_mean : ∀ i, ∫ ω, Z i ω ∂μ = 0 := fun i ↦
    integral_centered_indicator_uniform (hU i) ha0 hab hb1
  have hZ_sq : ∀ i, ∫ ω, (Z i ω) ^ 2 ∂μ ≤ p := fun i ↦
    integral_sq_centered_indicator_uniform (hU i) ha0 hab hb1
  have hZ_four : ∀ i, ∫ ω, (Z i ω) ^ 4 ∂μ ≤ p := fun i ↦ by
    have h4_le_2 : ∀ ω, (Z i ω) ^ 4 ≤ (Z i ω) ^ 2 := fun ω ↦ by
      have hsq : (Z i ω) ^ 2 ≤ 1 := by
        nlinarith [abs_le.mp (hZ_bd i ω), hZ_bd i ω]
      nlinarith [sq_nonneg (Z i ω)]
    have hi2 : Integrable (fun ω ↦ (Z i ω) ^ 2) μ :=
      Integrable.of_bound ((hZ_aem i).pow_const 2).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          nlinarith [abs_le.mp (hZ_bd i ω)])
    have hi4 : Integrable (fun ω ↦ (Z i ω) ^ 4) μ :=
      Integrable.of_bound ((hZ_aem i).pow_const 4).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          exact (h4_le_2 ω).trans (by nlinarith [abs_le.mp (hZ_bd i ω)]))
    exact (integral_mono hi4 hi2 h4_le_2).trans (hZ_sq i)
  have hS_int : ∀ (s : Finset (Fin N)) (k : ℕ),
      Integrable (fun ω ↦ (∑ i ∈ s, Z i ω) ^ k) μ := fun s k ↦ by
    refine Integrable.of_bound
      ((Finset.aemeasurable_fun_sum s fun i _ ↦ hZ_aem i).pow_const k).aestronglyMeasurable
      ((s.card : ℝ) ^ k) (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hle : |∑ i ∈ s, Z i ω| ≤ (s.card : ℝ) := by
      calc |∑ i ∈ s, Z i ω| ≤ ∑ i ∈ s, |Z i ω| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ s, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hZ_bd i ω
        _ = (s.card : ℝ) := by simp
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hle k
  have hS_prod_int : ∀ (x : Fin N) (s : Finset (Fin N)) (a₁ a₂ : ℕ),
      Integrable (fun ω ↦ (Z x ω) ^ a₁ * (∑ i ∈ s, Z i ω) ^ a₂) μ := fun x s a₁ a₂ ↦ by
    refine Integrable.of_bound
      ((((hZ_aem x).pow_const a₁).mul
        ((Finset.aemeasurable_fun_sum s fun i _ ↦ hZ_aem i).pow_const a₂)).aestronglyMeasurable)
      ((s.card : ℝ) ^ a₂) (Filter.Eventually.of_forall fun ω ↦ ?_)
    have h1 : |Z x ω| ^ a₁ ≤ 1 := pow_le_one₀ (abs_nonneg _) (hZ_bd x ω)
    have h2 : |∑ i ∈ s, Z i ω| ^ a₂ ≤ (s.card : ℝ) ^ a₂ :=
      pow_le_pow_left₀ (abs_nonneg _) (by
        calc |∑ i ∈ s, Z i ω| ≤ ∑ i ∈ s, |Z i ω| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i ∈ s, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hZ_bd i ω
          _ = (s.card : ℝ) := by simp) a₂
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_pow]
    calc |Z x ω| ^ a₁ * |∑ i ∈ s, Z i ω| ^ a₂ ≤ 1 * (s.card : ℝ) ^ a₂ :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = (s.card : ℝ) ^ a₂ := one_mul _
  have hind_claim : ∀ s : Finset (Fin N),
      (∫ ω, (∑ i ∈ s, Z i ω) ∂μ = 0) ∧
      (∫ ω, (∑ i ∈ s, Z i ω) ^ 2 ∂μ ≤ (s.card : ℝ) * p) ∧
      (∫ ω, (∑ i ∈ s, Z i ω) ^ 4 ∂μ ≤ (s.card : ℝ) * p + 3 * ((s.card : ℝ) * p) ^ 2) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp
    | insert x s hx ih =>
      rcases ih with ⟨ih1, ih2, ih4⟩
      set S : Ω → ℝ := fun ω ↦ ∑ i ∈ s, Z i ω
      have hcard : ((insert x s).card : ℝ) = (s.card : ℝ) + 1 := by
        rw [Finset.card_insert_of_notMem hx]
        push_cast
        ring
      have hsum_eq : ∀ ω, (∑ i ∈ insert x s, Z i ω) = Z x ω + S ω := fun ω ↦ by
        rw [Finset.sum_insert hx]
      have hZxS_indep : IndepFun (Z x) S μ := by
        have h := (hZ_indep.indepFun_finsetSum_of_notMem₀ hZ_aem hx).symm
        rwa [show (∑ j ∈ s, Z j) = S from funext fun ω ↦ Finset.sum_apply ω s Z] at h
      have hpow_int : ∀ k₁ k₂ : ℕ,
          ∫ ω, (Z x ω) ^ k₁ * (S ω) ^ k₂ ∂μ =
            (∫ ω, (Z x ω) ^ k₁ ∂μ) * ∫ ω, (S ω) ^ k₂ ∂μ := fun k₁ k₂ ↦ by
        have hind_k : IndepFun (fun ω ↦ (Z x ω) ^ k₁) (fun ω ↦ (S ω) ^ k₂) μ :=
          hZxS_indep.comp (measurable_id.pow_const k₁) (measurable_id.pow_const k₂)
        have hm1 : AEStronglyMeasurable (fun ω ↦ (Z x ω) ^ k₁) μ :=
          ((hZ_aem x).pow_const k₁).aestronglyMeasurable
        have hm2 : AEStronglyMeasurable (fun ω ↦ (S ω) ^ k₂) μ :=
          ((Finset.aemeasurable_fun_sum s fun i _ ↦ hZ_aem i).pow_const k₂).aestronglyMeasurable
        exact IndepFun.integral_fun_mul_eq_mul_integral hind_k hm1 hm2
      have hmean' : ∫ ω, (∑ i ∈ insert x s, Z i ω) ∂μ = 0 := by
        simp_rw [hsum_eq]
        rw [integral_add (by simpa using hS_prod_int x ∅ 1 0) (by simpa using hS_int s 1),
          hZ_mean x, ih1, add_zero]
      have hsq_exp : ∀ ω, (Z x ω + S ω) ^ 2 =
          (Z x ω) ^ 2 + (2 * (Z x ω * S ω) + (S ω) ^ 2) := fun ω ↦ by ring
      have hZxS_mean : ∫ ω, Z x ω * S ω ∂μ = 0 := by
        have h := hpow_int 1 1
        simp only [pow_one] at h
        rw [h, hZ_mean x, zero_mul]
      have hsq' : ∫ ω, (∑ i ∈ insert x s, Z i ω) ^ 2 ∂μ ≤ ((insert x s).card : ℝ) * p := by
        simp_rw [hsum_eq, hsq_exp]
        have hi_2 : Integrable (fun ω ↦ (Z x ω) ^ 2) μ := by simpa using hS_prod_int x ∅ 2 0
        have hi_11 : Integrable (fun ω ↦ Z x ω * S ω) μ := by simpa using hS_prod_int x s 1 1
        have hi_S2 : Integrable (fun ω ↦ (S ω) ^ 2) μ := hS_int s 2
        have hi_rhs : Integrable (fun ω ↦ 2 * (Z x ω * S ω) + (S ω) ^ 2) μ :=
          (hi_11.const_mul 2).add hi_S2
        rw [integral_add hi_2 hi_rhs, integral_add (hi_11.const_mul 2) hi_S2,
          integral_const_mul, hZxS_mean, mul_zero, zero_add, hcard]
        linarith [hZ_sq x, ih2]
      have h4_exp : ∀ ω, (Z x ω + S ω) ^ 4 =
          ((Z x ω) ^ 4 + (4 * ((Z x ω) ^ 3 * S ω) + 6 * ((Z x ω) ^ 2 * (S ω) ^ 2))) +
            (4 * (Z x ω * (S ω) ^ 3) + (S ω) ^ 4) := fun ω ↦ by ring
      have h31 : ∫ ω, (Z x ω) ^ 3 * S ω ∂μ = 0 := by
        have h := hpow_int 3 1
        simp only [pow_one] at h
        rw [h, ih1, mul_zero]
      have h13 : ∫ ω, Z x ω * (S ω) ^ 3 ∂μ = 0 := by
        have h := hpow_int 1 3
        simp only [pow_one] at h
        rw [h, hZ_mean x, zero_mul]
      have h22 : ∫ ω, (Z x ω) ^ 2 * (S ω) ^ 2 ∂μ ≤ (s.card : ℝ) * p ^ 2 := by
        rw [hpow_int 2 2]
        have hnn1 : 0 ≤ ∫ ω, (Z x ω) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
        have hnn2 : 0 ≤ ∫ ω, (S ω) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
        calc (∫ ω, (Z x ω) ^ 2 ∂μ) * (∫ ω, (S ω) ^ 2 ∂μ)
            ≤ p * ((s.card : ℝ) * p) := mul_le_mul (hZ_sq x) ih2 hnn2 hp0
          _ = (s.card : ℝ) * p ^ 2 := by ring
      have hfour' : ∫ ω, (∑ i ∈ insert x s, Z i ω) ^ 4 ∂μ ≤
          ((insert x s).card : ℝ) * p + 3 * (((insert x s).card : ℝ) * p) ^ 2 := by
        simp_rw [hsum_eq, h4_exp]
        have hi4 : Integrable (fun ω ↦ (Z x ω) ^ 4) μ := by simpa using hS_prod_int x ∅ 4 0
        have hi31 : Integrable (fun ω ↦ (Z x ω) ^ 3 * S ω) μ := by
          simpa using hS_prod_int x s 3 1
        have hi22 : Integrable (fun ω ↦ (Z x ω) ^ 2 * (S ω) ^ 2) μ := hS_prod_int x s 2 2
        have hi13 : Integrable (fun ω ↦ Z x ω * (S ω) ^ 3) μ := by
          simpa using hS_prod_int x s 1 3
        have hi_S4 : Integrable (fun ω ↦ (S ω) ^ 4) μ := hS_int s 4
        have hi_mid : Integrable (fun ω ↦ 4 * ((Z x ω) ^ 3 * S ω) +
            6 * ((Z x ω) ^ 2 * (S ω) ^ 2)) μ := (hi31.const_mul 4).add (hi22.const_mul 6)
        have hi_L : Integrable (fun ω ↦ (Z x ω) ^ 4 +
            (4 * ((Z x ω) ^ 3 * S ω) + 6 * ((Z x ω) ^ 2 * (S ω) ^ 2))) μ := hi4.add hi_mid
        have hi_R : Integrable (fun ω ↦ 4 * (Z x ω * (S ω) ^ 3) + (S ω) ^ 4) μ :=
          (hi13.const_mul 4).add hi_S4
        rw [integral_add hi_L hi_R, integral_add hi4 hi_mid,
          integral_add (hi31.const_mul 4) (hi22.const_mul 6),
          integral_add (hi13.const_mul 4) hi_S4,
          integral_const_mul, integral_const_mul, integral_const_mul,
          h31, h13, mul_zero, zero_add, zero_add, hcard]
        nlinarith [hZ_four x, h22, ih4, sq_nonneg p]
      exact ⟨hmean', hsq', hfour'⟩
  simpa [Z, f, p, Fintype.card_fin] using (hind_claim Finset.univ).2.2

/-- Piecewise-linear tent basis function centered at `k / N` on `unitInterval`. -/
noncomputable def tentFun (N : ℕ) (k : Fin (N + 1)) : C(unitInterval, ℝ) :=
  ⟨fun t ↦ max 0 (1 - (N : ℝ) * |(t : ℝ) - (k.val : ℝ) / (N : ℝ)|), by fun_prop⟩

/-- Normalized uniform empirical process at the grid point `k / (n + 1)`. -/
noncomputable def empiricalBridgeGrid {n : ℕ} (u : Fin (n + 1) → ℝ) (k : Fin (n + 2)) : ℝ :=
  (√((n + 1 : ℕ) : ℝ))⁻¹ * ∑ i : Fin (n + 1),
    ((Set.Ioc (0 : ℝ) ((k.val : ℝ) / ((n + 1 : ℕ) : ℝ))).indicator (1 : ℝ → ℝ) (u i) -
      (k.val : ℝ) / ((n + 1 : ℕ) : ℝ))

/-- Continuous piecewise-linearized uniform empirical bridge on `unitInterval`. -/
noncomputable def empiricalBridgePath {n : ℕ} (u : Fin (n + 1) → ℝ) : C(unitInterval, ℝ) :=
  ∑ k : Fin (n + 2), empiricalBridgeGrid u k • tentFun (n + 1) k

private noncomputable def gridPt (n : ℕ) (k : Fin (n + 2)) : unitInterval :=
  ⟨(k.val : ℝ) / ((n + 1 : ℕ) : ℝ),
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    div_le_one_of_le₀ (by exact_mod_cast Nat.le_of_lt_succ k.isLt) (Nat.cast_nonneg _)⟩

theorem empiricalBridgePath_zero {n : ℕ} (u : Fin (n + 1) → ℝ) :
    empiricalBridgePath u 0 = 0 := by
  simp only [empiricalBridgePath, ContinuousMap.coe_sum, ContinuousMap.coe_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hk : k.val = 0
  · have hzero : empiricalBridgeGrid u k = 0 := by
      simp [empiricalBridgeGrid, hk]
    rw [hzero, zero_mul]
  · have hk_ge : (1 : ℝ) ≤ (k.val : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
    have hN : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    have htent : tentFun (n + 1) k 0 = 0 := by
      simp only [tentFun, ContinuousMap.coe_mk, Set.Icc.coe_zero, zero_sub, abs_neg,
        abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hN.le), max_eq_left_iff]
      rw [mul_div_cancel₀ _ hN.ne']
      linarith
    rw [htent, mul_zero]

theorem measurable_empiricalBridgePath {n : ℕ} :
    Measurable (empiricalBridgePath (n := n)) := by
  have hgrid (k : Fin (n + 2)) :
      Measurable (fun u : Fin (n + 1) → ℝ ↦ empiricalBridgeGrid u k) := by
    refine Measurable.const_mul ?_ _
    refine Finset.measurable_sum _ fun i _ ↦ ?_
    exact ((measurable_const.indicator measurableSet_Ioc).comp
      (measurable_pi_apply i)).sub measurable_const
  refine Finset.measurable_sum _ fun k _ ↦ ?_
  exact (hgrid k).smul_const (tentFun (n + 1) k)

private lemma empiricalBridgePath_cell {n : ℕ} (u : Fin (n + 1) → ℝ) (k : Fin (n + 1))
    {t : unitInterval} (ht_lo : (k.val : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ (t : ℝ))
    (ht_hi : (t : ℝ) ≤ ((k.val + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) :
    let α : ℝ := ((n + 1 : ℕ) : ℝ) * (t : ℝ) - (k.val : ℝ)
    empiricalBridgePath u t =
      (1 - α) * empiricalBridgeGrid u k.castSucc + α * empiricalBridgeGrid u k.succ := by
  intro α
  have hN : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  have ht_hi' : (t : ℝ) ≤ ((k.val : ℝ) + 1) / ((n + 1 : ℕ) : ℝ) := by
    simpa [Nat.cast_add, Nat.cast_one] using ht_hi
  have h0 : ∀ j : Fin (n + 2), j ≠ k.castSucc → j ≠ k.succ →
      empiricalBridgeGrid u j * tentFun (n + 1) j t = 0 := by
    intro j hj1 hj2
    have hne1 : j.val ≠ k.val := fun h ↦ hj1 (Fin.ext h)
    have hne2 : j.val ≠ k.val + 1 := fun h ↦ hj2 (Fin.ext h)
    have htent : tentFun (n + 1) j t = 0 := by
      simp only [tentFun, ContinuousMap.coe_mk, max_eq_left_iff, sub_nonpos]
      rcases lt_or_gt_of_ne hne1 with hlt | hgt
      · have hle : (j.val : ℝ) + 1 ≤ (k.val : ℝ) := by
          exact_mod_cast (hlt : j.val + 1 ≤ k.val)
        have hj_le : ((j.val : ℝ) + 1) / ((n + 1 : ℕ) : ℝ) ≤
            (k.val : ℝ) / ((n + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right hle hN.le
        have hdiff : 1 / ((n + 1 : ℕ) : ℝ) ≤ (t : ℝ) - (j.val : ℝ) / ((n + 1 : ℕ) : ℝ) := by
          linarith [add_div (j.val : ℝ) 1 ((n + 1 : ℕ) : ℝ)]
        have hdiff_abs :
            1 / ((n + 1 : ℕ) : ℝ) ≤ |(t : ℝ) - (j.val : ℝ) / ((n + 1 : ℕ) : ℝ)| :=
          hdiff.trans (le_abs_self _)
        calc (1 : ℝ) = ((n + 1 : ℕ) : ℝ) * (1 / ((n + 1 : ℕ) : ℝ)) :=
              (mul_one_div_cancel hN.ne').symm
          _ ≤ ((n + 1 : ℕ) : ℝ) * |(t : ℝ) - (j.val : ℝ) / ((n + 1 : ℕ) : ℝ)| := by gcongr
      · have hge : (k.val : ℝ) + 2 ≤ (j.val : ℝ) := by
          exact_mod_cast (by omega : k.val + 2 ≤ j.val)
        have hk_le : ((k.val : ℝ) + 2) / ((n + 1 : ℕ) : ℝ) ≤
            (j.val : ℝ) / ((n + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right hge hN.le
        have hdiff : 1 / ((n + 1 : ℕ) : ℝ) ≤ (j.val : ℝ) / ((n + 1 : ℕ) : ℝ) - (t : ℝ) := by
          have h2 : (2 : ℝ) / ((n + 1 : ℕ) : ℝ) = 2 * (1 / ((n + 1 : ℕ) : ℝ)) := by ring
          linarith [add_div (k.val : ℝ) 1 ((n + 1 : ℕ) : ℝ),
            add_div (k.val : ℝ) 2 ((n + 1 : ℕ) : ℝ), h2]
        have hdiff_abs :
            1 / ((n + 1 : ℕ) : ℝ) ≤ |(t : ℝ) - (j.val : ℝ) / ((n + 1 : ℕ) : ℝ)| :=
          hdiff.trans (abs_sub_comm (t : ℝ) _ ▸ le_abs_self _)
        calc (1 : ℝ) = ((n + 1 : ℕ) : ℝ) * (1 / ((n + 1 : ℕ) : ℝ)) :=
              (mul_one_div_cancel hN.ne').symm
          _ ≤ ((n + 1 : ℕ) : ℝ) * |(t : ℝ) - (j.val : ℝ) / ((n + 1 : ℕ) : ℝ)| := by gcongr
    rw [htent, mul_zero]
  have hne : k.castSucc ≠ k.succ := Fin.ne_of_lt (by simp [Fin.lt_def])
  have hsum :
      ∑ j : Fin (n + 2), empiricalBridgeGrid u j * tentFun (n + 1) j t =
        empiricalBridgeGrid u k.castSucc * tentFun (n + 1) k.castSucc t +
          empiricalBridgeGrid u k.succ * tentFun (n + 1) k.succ t := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k.castSucc),
      ← Finset.add_sum_erase (Finset.univ.erase k.castSucc) _
        (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ k.succ⟩)]
    have hrest :
        ∑ j ∈ (Finset.univ.erase k.castSucc).erase k.succ,
            empiricalBridgeGrid u j * tentFun (n + 1) j t = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mem_erase] at hj
      exact h0 j (Finset.mem_erase.mp hj.right).left hj.left
    rw [hrest, add_zero]
  have ht0 : tentFun (n + 1) k.castSucc t = 1 - α := by
    have hnn : 0 ≤ (t : ℝ) - (k.val : ℝ) / ((n + 1 : ℕ) : ℝ) := sub_nonneg.mpr ht_lo
    have hle1 : α ≤ 1 := by
      dsimp only [α]
      have h1 : ((n + 1 : ℕ) : ℝ) * (t : ℝ) ≤ (k.val : ℝ) + 1 := by
        have := (mul_le_mul_iff_of_pos_left hN).mpr ht_hi'
        rwa [mul_div_cancel₀ _ hN.ne'] at this
      linarith
    simp only [tentFun, ContinuousMap.coe_mk, Fin.val_castSucc, abs_of_nonneg hnn]
    have hmul : 1 - ((n + 1 : ℕ) : ℝ) * ((t : ℝ) - (k.val : ℝ) / ((n + 1 : ℕ) : ℝ)) = 1 - α := by
      dsimp only [α]
      field_simp [hN.ne']
    rw [hmul, max_eq_right (by linarith)]
  have ht1 : tentFun (n + 1) k.succ t = α := by
    have hnp : (t : ℝ) - ((k.val + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ 0 := sub_nonpos.mpr ht_hi
    have h0_le : 0 ≤ α := by
      dsimp only [α]
      have h1 : (k.val : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * (t : ℝ) := by
        have := (mul_le_mul_iff_of_pos_left hN).mpr ht_lo
        rwa [mul_div_cancel₀ _ hN.ne'] at this
      linarith
    simp only [tentFun, ContinuousMap.coe_mk, Fin.val_succ, abs_of_nonpos hnp]
    have hmul :
        1 - ((n + 1 : ℕ) : ℝ) * (-((t : ℝ) - ((k.val + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))) =
          α := by
      dsimp only [α]
      push_cast
      field_simp [hN.ne']
      ring
    rw [hmul, max_eq_right h0_le]
  simp only [empiricalBridgePath, ContinuousMap.coe_sum, ContinuousMap.coe_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hsum, ht0, ht1]
  ring

private lemma grid_diff_fourth_moment_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {U : ℕ → Ω → ℝ}
    (hind : iIndepFun U μ)
    (hU : ∀ i, HasLaw (U i) (volume.restrict (Set.Icc (0 : ℝ) 1)) μ)
    (n : ℕ) (j k : Fin (n + 2)) :
    ∫ ω, (empiricalBridgeGrid (fun i : Fin (n + 1) ↦ U i.val ω) k -
        empiricalBridgeGrid (fun i : Fin (n + 1) ↦ U i.val ω) j) ^ 4 ∂μ ≤
      4 * dist (gridPt n j) (gridPt n k) ^ 2 := by
  suffices hle : ∀ a b : Fin (n + 2), a ≤ b →
      ∫ ω, (empiricalBridgeGrid (fun i : Fin (n + 1) ↦ U i.val ω) b -
          empiricalBridgeGrid (fun i : Fin (n + 1) ↦ U i.val ω) a) ^ 4 ∂μ ≤
        4 * dist (gridPt n a) (gridPt n b) ^ 2 by
    rcases le_total j k with hjk | hkj
    · exact hle j k hjk
    · have hsq : ∀ ω,
          (empiricalBridgeGrid (fun i : Fin (n + 1) ↦ U i.val ω) k -
            empiricalBridgeGrid (fun i : Fin (n + 1) ↦ U i.val ω) j) ^ 4 =
          (empiricalBridgeGrid (fun i : Fin (n + 1) ↦ U i.val ω) j -
            empiricalBridgeGrid (fun i : Fin (n + 1) ↦ U i.val ω) k) ^ 4 :=
        fun ω ↦ by ring
      simp_rw [hsq]
      rw [dist_comm]
      exact hle k j hkj
  intro a b hab
  have hN : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  let x : ℝ := (a.val : ℝ) / ((n + 1 : ℕ) : ℝ)
  let y : ℝ := (b.val : ℝ) / ((n + 1 : ℕ) : ℝ)
  have hx0 : 0 ≤ x := div_nonneg (Nat.cast_nonneg _) hN.le
  have hxy : x ≤ y := by
    dsimp only [x, y]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hab) hN.le
  have hy1 : y ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast Nat.le_of_lt_succ b.isLt) hN.le
  have hdiff_eq (u : Fin (n + 1) → ℝ) :
      empiricalBridgeGrid u b - empiricalBridgeGrid u a =
        (√((n + 1 : ℕ) : ℝ))⁻¹ * ∑ i : Fin (n + 1),
          ((Set.Ioc x y).indicator (1 : ℝ → ℝ) (u i) - (y - x)) := by
    simp only [empiricalBridgeGrid, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hind_sub : (Set.Ioc (0 : ℝ) y).indicator (1 : ℝ → ℝ) (u i) -
        (Set.Ioc (0 : ℝ) x).indicator (1 : ℝ → ℝ) (u i) =
        (Set.Ioc x y).indicator (1 : ℝ → ℝ) (u i) := by
      by_cases h1 : u i ∈ Set.Ioc (0 : ℝ) x
      · have h2 : u i ∈ Set.Ioc (0 : ℝ) y := ⟨h1.1, h1.2.trans hxy⟩
        have h3 : u i ∉ Set.Ioc x y := fun h ↦ h1.2.not_gt h.1
        simp [h1, h2, h3]
      · by_cases h2 : u i ∈ Set.Ioc (0 : ℝ) y
        · have hx_lt : x < u i := by
            by_contra hle
            exact h1 ⟨h2.1, le_of_not_gt hle⟩
          have h3 : u i ∈ Set.Ioc x y := ⟨hx_lt, h2.2⟩
          simp [h1, h2, h3]
        · have h3 : u i ∉ Set.Ioc x y := fun h ↦ h2 ⟨hx0.trans_lt h.1, h.2⟩
          simp [h1, h2, h3]
    rw [sub_sub_sub_comm, hind_sub]
  simp_rw [hdiff_eq]
  have hpow : ∀ ω, ((√((n + 1 : ℕ) : ℝ))⁻¹ * ∑ i : Fin (n + 1),
        ((Set.Ioc x y).indicator (1 : ℝ → ℝ) (U i.val ω) - (y - x))) ^ 4 =
      (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ * (∑ i : Fin (n + 1),
        ((Set.Ioc x y).indicator (1 : ℝ → ℝ) (U i.val ω) - (y - x))) ^ 4 := fun ω ↦ by
    rw [mul_pow, inv_pow, show (√((n + 1 : ℕ) : ℝ)) ^ 4 = ((n + 1 : ℕ) : ℝ) ^ 2 by
      calc (√((n + 1 : ℕ) : ℝ)) ^ 4 = ((√((n + 1 : ℕ) : ℝ)) ^ 2) ^ 2 := by ring
        _ = ((n + 1 : ℕ) : ℝ) ^ 2 := by rw [Real.sq_sqrt hN.le]]
  simp_rw [hpow, integral_const_mul]
  have hind' : iIndepFun (fun i : Fin (n + 1) ↦ U i.val) μ :=
    hind.precomp (g := (Fin.val : Fin (n + 1) → ℕ)) Fin.val_injective
  have h4 := bernoulli_sum_fourth_moment_le hind' (fun i ↦ hU i.val) hx0 hxy hy1
  have hp_dist : y - x = dist (gridPt n a) (gridPt n b) := by
    rw [Subtype.dist_eq, Real.dist_eq]
    dsimp only [gridPt, x, y]
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
  have hdiv_le : (y - x) / ((n + 1 : ℕ) : ℝ) ≤ (y - x) ^ 2 := by
    by_cases heq : a = b
    · simp [heq, x, y]
    · have hlt : a.val < b.val := lt_of_le_of_ne hab fun h ↦ heq (Fin.ext h)
      have h1_le : (1 : ℝ) ≤ (b.val : ℝ) - (a.val : ℝ) := by
        have hlt' : (a.val : ℝ) + 1 ≤ (b.val : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt hlt
        linarith
      have hsub : y - x = ((b.val : ℝ) - (a.val : ℝ)) / ((n + 1 : ℕ) : ℝ) := by
        dsimp only [x, y]; ring
      have hsq_ge : (b.val : ℝ) - (a.val : ℝ) ≤ ((b.val : ℝ) - (a.val : ℝ)) ^ 2 := by nlinarith
      rw [hsub, div_div, ← sq, div_pow]
      exact div_le_div_of_nonneg_right hsq_ge (sq_nonneg _)
  calc (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ * ∫ ω, (∑ i : Fin (n + 1),
          ((Set.Ioc x y).indicator (1 : ℝ → ℝ) (U i.val ω) - (y - x))) ^ 4 ∂μ
      ≤ (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ *
          (((n + 1 : ℕ) : ℝ) * (y - x) + 3 * (((n + 1 : ℕ) : ℝ) * (y - x)) ^ 2) := by
        gcongr
    _ = (y - x) / ((n + 1 : ℕ) : ℝ) + 3 * (y - x) ^ 2 := by
        field_simp [hN.ne']
    _ ≤ 4 * (y - x) ^ 2 := by linarith
    _ = 4 * dist (gridPt n a) (gridPt n b) ^ 2 := by rw [hp_dist]

private theorem integrable_empiricalBridgePath_sub_pow_four {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {U : ℕ → Ω → ℝ}
    (hU : ∀ i, AEMeasurable (U i) μ) (n : ℕ) (s t : unitInterval) :
    Integrable (fun ω ↦
        (empiricalBridgePath (fun i : Fin (n + 1) ↦ U i.val ω) t -
          empiricalBridgePath (fun i : Fin (n + 1) ↦ U i.val ω) s) ^ 4) μ := by
  have hm : AEMeasurable (fun ω ↦ empiricalBridgePath (fun i : Fin (n + 1) ↦ U i.val ω)) μ :=
    measurable_empiricalBridgePath.comp_aemeasurable
      (aemeasurable_pi_iff.mpr fun i ↦ hU i.val)
  have hm_diff : AEMeasurable (fun ω ↦
      (empiricalBridgePath (fun i : Fin (n + 1) ↦ U i.val ω) t -
        empiricalBridgePath (fun i : Fin (n + 1) ↦ U i.val ω) s) ^ 4) μ :=
    (((ContinuousMap.measurable_eval t).comp_aemeasurable hm).sub
      ((ContinuousMap.measurable_eval s).comp_aemeasurable hm)).pow_const 4
  have hgrid_bd (u : Fin (n + 1) → ℝ) (k : Fin (n + 2)) :
      |empiricalBridgeGrid u k| ≤ ((n + 1 : ℕ) : ℝ) := by
    have hN : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    have hs1 : (0 : ℝ) ≤ (k.val : ℝ) / ((n + 1 : ℕ) : ℝ) :=
      div_nonneg (Nat.cast_nonneg _) hN.le
    have hs2 : (k.val : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast Nat.le_of_lt_succ k.isLt) hN.le
    dsimp only [empiricalBridgeGrid]
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    have hsum :
        |∑ i : Fin (n + 1),
          ((Set.Ioc (0 : ℝ) ((k.val : ℝ) / ((n + 1 : ℕ) : ℝ))).indicator (1 : ℝ → ℝ) (u i) -
            (k.val : ℝ) / ((n + 1 : ℕ) : ℝ))| ≤ ((n + 1 : ℕ) : ℝ) := by
      calc _ ≤ ∑ i : Fin (n + 1), |(Set.Ioc (0 : ℝ) _).indicator (1 : ℝ → ℝ) (u i) - _| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin (n + 1), (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
            by_cases h : u i ∈ Set.Ioc (0 : ℝ) ((k.val : ℝ) / ((n + 1 : ℕ) : ℝ))
            · simp only [Set.indicator_of_mem h, Pi.one_apply, abs_le]
              exact ⟨by linarith, by linarith⟩
            · simp only [Set.indicator_of_notMem h, zero_sub, abs_neg, abs_of_nonneg hs1]
              exact hs2
        _ = ((n + 1 : ℕ) : ℝ) := by simp
    have hinv : (√((n + 1 : ℕ) : ℝ))⁻¹ ≤ 1 := by
      rw [inv_le_one₀ (Real.sqrt_pos.mpr hN), Real.one_le_sqrt]
      exact_mod_cast Nat.succ_pos n
    calc (√((n + 1 : ℕ) : ℝ))⁻¹ * _ ≤ 1 * ((n + 1 : ℕ) : ℝ) :=
          mul_le_mul hinv hsum (abs_nonneg _) zero_le_one
      _ = ((n + 1 : ℕ) : ℝ) := one_mul _
  have htent_bd (k : Fin (n + 2)) (x : unitInterval) : |tentFun (n + 1) k x| ≤ 1 := by
    dsimp only [tentFun, ContinuousMap.coe_mk]
    rw [abs_of_nonneg (le_max_left _ _), max_le_iff]
    have hnn : 0 ≤ ((n + 1 : ℕ) : ℝ) * |(x : ℝ) - (k.val : ℝ) / ((n + 1 : ℕ) : ℝ)| := by
      positivity
    exact ⟨zero_le_one, by linarith⟩
  let B : ℝ := (2 * ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) ^ 4
  refine Integrable.of_bound hm_diff.aestronglyMeasurable B (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hpt (x : unitInterval) :
      |empiricalBridgePath (fun i : Fin (n + 1) ↦ U i.val ω) x| ≤
        ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) := by
    simp only [empiricalBridgePath, ContinuousMap.coe_sum, ContinuousMap.coe_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    calc |∑ k : Fin (n + 2), _ * _|
        ≤ ∑ k : Fin (n + 2), |empiricalBridgeGrid _ k * tentFun (n + 1) k x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin (n + 2), ((n + 1 : ℕ) : ℝ) := Finset.sum_le_sum fun k _ ↦ by
          rw [abs_mul]
          calc _ ≤ ((n + 1 : ℕ) : ℝ) * 1 :=
                mul_le_mul (hgrid_bd _ k) (htent_bd k x) (abs_nonneg _) (Nat.cast_nonneg _)
            _ = _ := mul_one _
      _ = ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) := by
          simp
          ring
  have hdiff_bd :
      |empiricalBridgePath (fun i : Fin (n + 1) ↦ U i.val ω) t -
          empiricalBridgePath (fun i : Fin (n + 1) ↦ U i.val ω) s| ≤
        2 * ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) := by
    calc |empiricalBridgePath _ t - empiricalBridgePath _ s|
        ≤ |empiricalBridgePath _ t| + |empiricalBridgePath _ s| := abs_sub _ _
      _ ≤ _ := by linarith [hpt t, hpt s]
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) hdiff_bd 4

private theorem integral_empiricalBridgePath_sub_pow_four_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {U : ℕ → Ω → ℝ}
    (hind : iIndepFun U μ)
    (hU : ∀ i, HasLaw (U i) (volume.restrict (Set.Icc (0 : ℝ) 1)) μ)
    (n : ℕ) (s t : unitInterval) :
    ∫ ω, (empiricalBridgePath (fun i : Fin (n + 1) ↦ U i.val ω) t -
        empiricalBridgePath (fun i : Fin (n + 1) ↦ U i.val ω) s) ^ 4 ∂μ ≤
      108 * dist s t ^ 2 := by
  have hint (a b : unitInterval) : Integrable (fun ω ↦
      (empiricalBridgePath (fun i : Fin (n + 1) ↦ U i.val ω) b -
        empiricalBridgePath (fun i : Fin (n + 1) ↦ U i.val ω) a) ^ 4) μ :=
    integrable_empiricalBridgePath_sub_pow_four (fun i ↦ (hU i).aemeasurable) n a b
  have hcell : ∀ k : Fin (n + 1), ∀ a b : unitInterval,
      (k.val : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ (a : ℝ) →
      (a : ℝ) ≤ ((k.val + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) →
      (k.val : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ (b : ℝ) →
      (b : ℝ) ≤ ((k.val + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) →
      ∫ ω, (empiricalBridgePath (fun i : Fin (n + 1) ↦ U i.val ω) b -
          empiricalBridgePath (fun i : Fin (n + 1) ↦ U i.val ω) a) ^ 4 ∂μ ≤
        4 * dist a b ^ 2 := by
    intro k a b ha0 ha1 hb0 hb1
    have hN : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    have ha1' : (a : ℝ) ≤ ((k.val : ℝ) + 1) / ((n + 1 : ℕ) : ℝ) := by
      simpa [Nat.cast_add, Nat.cast_one] using ha1
    have hb1' : (b : ℝ) ≤ ((k.val : ℝ) + 1) / ((n + 1 : ℕ) : ℝ) := by
      simpa [Nat.cast_add, Nat.cast_one] using hb1
    have hdiff (u : Fin (n + 1) → ℝ) :
        (empiricalBridgePath u b - empiricalBridgePath u a) ^ 4 =
          (((n + 1 : ℕ) : ℝ) * ((b : ℝ) - (a : ℝ))) ^ 4 *
            (empiricalBridgeGrid u k.succ - empiricalBridgeGrid u k.castSucc) ^ 4 := by
      rw [empiricalBridgePath_cell u k ha0 ha1, empiricalBridgePath_cell u k hb0 hb1]
      ring
    simp_rw [hdiff, integral_const_mul]
    have hdist_le : ((n + 1 : ℕ) : ℝ) * |(b : ℝ) - (a : ℝ)| ≤ 1 := by
      have hba : |(b : ℝ) - (a : ℝ)| ≤ 1 / ((n + 1 : ℕ) : ℝ) := by
        rw [abs_le]
        constructor <;> linarith [add_div (k.val : ℝ) 1 ((n + 1 : ℕ) : ℝ)]
      calc ((n + 1 : ℕ) : ℝ) * |(b : ℝ) - (a : ℝ)|
          ≤ ((n + 1 : ℕ) : ℝ) * (1 / ((n + 1 : ℕ) : ℝ)) := by gcongr
        _ = 1 := mul_one_div_cancel hN.ne'
    have hpow_le : (((n + 1 : ℕ) : ℝ) * ((b : ℝ) - (a : ℝ))) ^ 4 ≤
        ((n + 1 : ℕ) : ℝ) ^ 2 * dist a b ^ 2 := by
      have hsq : (((n + 1 : ℕ) : ℝ) * |(b : ℝ) - (a : ℝ)|) ^ 2 ≤ 1 :=
        pow_le_one₀ (by positivity) hdist_le
      have heq : (((n + 1 : ℕ) : ℝ) * ((b : ℝ) - (a : ℝ))) ^ 4 =
          (((n + 1 : ℕ) : ℝ) * |(b : ℝ) - (a : ℝ)|) ^ 2 *
            (((n + 1 : ℕ) : ℝ) ^ 2 * dist a b ^ 2) := by
        rw [Subtype.dist_eq, Real.dist_eq, mul_pow, mul_pow, sq_abs, sq_abs]
        ring
      rw [heq]
      nlinarith [sq_nonneg (((n + 1 : ℕ) : ℝ) * dist a b)]
    have hgrid := grid_diff_fourth_moment_le hind hU n k.castSucc k.succ
    have hgrid_dist : dist (gridPt n k.castSucc) (gridPt n k.succ) = 1 / ((n + 1 : ℕ) : ℝ) := by
      rw [Subtype.dist_eq, Real.dist_eq]
      dsimp only [gridPt, Fin.val_castSucc, Fin.val_succ]
      push_cast
      rw [show ((k.val : ℝ) / ((n : ℝ) + 1) - ((k.val : ℝ) + 1) / ((n : ℝ) + 1)) =
          -(1 / ((n : ℝ) + 1)) by ring, abs_neg, abs_of_nonneg (by positivity)]
    rw [hgrid_dist, one_div, inv_pow, ← div_eq_mul_inv] at hgrid
    have hgrid' :
        ∫ ω, (empiricalBridgeGrid (fun i : Fin (n + 1) ↦ U i.val ω) k.succ -
            empiricalBridgeGrid (fun i : Fin (n + 1) ↦ U i.val ω) k.castSucc) ^ 4 ∂μ ≤
          4 / ((n + 1 : ℕ) : ℝ) ^ 2 :=
      hgrid
    have hnn_int : 0 ≤ ∫ ω, (empiricalBridgeGrid (fun i : Fin (n + 1) ↦ U i.val ω) k.succ -
        empiricalBridgeGrid (fun i : Fin (n + 1) ↦ U i.val ω) k.castSucc) ^ 4 ∂μ :=
      integral_nonneg fun _ ↦ by positivity
    calc (((n + 1 : ℕ) : ℝ) * ((b : ℝ) - (a : ℝ))) ^ 4 * _
        ≤ (((n + 1 : ℕ) : ℝ) ^ 2 * dist a b ^ 2) * (4 / ((n + 1 : ℕ) : ℝ) ^ 2) :=
          mul_le_mul hpow_le hgrid' hnn_int (by positivity)
      _ = 4 * dist a b ^ 2 := by field_simp [hN.ne']
  have hcell_idx (x : unitInterval) : ∃ k : Fin (n + 1),
      (k.val : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ (x : ℝ) ∧
        (x : ℝ) ≤ ((k.val + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) := by
    have hN : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    have hx_prod : 0 ≤ ((n + 1 : ℕ) : ℝ) * (x : ℝ) := mul_nonneg (Nat.cast_nonneg _) x.property.1
    let m : ℕ := min n ⌊((n + 1 : ℕ) : ℝ) * (x : ℝ)⌋₊
    refine ⟨⟨m, Nat.lt_succ_of_le (min_le_left _ _)⟩, ?_, ?_⟩
    · have hm_le : m ≤ ⌊((n + 1 : ℕ) : ℝ) * (x : ℝ)⌋₊ := min_le_right _ _
      have hx_ge : (m : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * (x : ℝ) :=
        (Nat.cast_le.mpr hm_le).trans (Nat.floor_le hx_prod)
      exact (div_le_iff₀ hN).mpr (by linarith)
    · rcases le_or_gt n ⌊((n + 1 : ℕ) : ℝ) * (x : ℝ)⌋₊ with hge | hlt
      · have hm_eq : m = n := min_eq_left hge
        simp only [hm_eq, div_self hN.ne']
        exact x.property.2
      · have hm_eq : m = ⌊((n + 1 : ℕ) : ℝ) * (x : ℝ)⌋₊ := min_eq_right hlt.le
        have hx_lt : ((n + 1 : ℕ) : ℝ) * (x : ℝ) < ((m + 1 : ℕ) : ℝ) := by
          rw [hm_eq]; push_cast; exact Nat.lt_floor_add_one _
        exact (le_div_iff₀ hN).mpr (by linarith [hx_lt])
  suffices hord : ∀ a b : unitInterval, a ≤ b →
      ∫ ω, (empiricalBridgePath (fun i : Fin (n + 1) ↦ U i.val ω) b -
          empiricalBridgePath (fun i : Fin (n + 1) ↦ U i.val ω) a) ^ 4 ∂μ ≤
        108 * dist a b ^ 2 by
    rcases le_total s t with hst | hts
    · exact hord s t hst
    · have hsq : ∀ ω,
          (empiricalBridgePath (fun i : Fin (n + 1) ↦ U i.val ω) t -
            empiricalBridgePath (fun i : Fin (n + 1) ↦ U i.val ω) s) ^ 4 =
          (empiricalBridgePath (fun i : Fin (n + 1) ↦ U i.val ω) s -
            empiricalBridgePath (fun i : Fin (n + 1) ↦ U i.val ω) t) ^ 4 :=
        fun ω ↦ by ring
      simp_rw [hsq]
      rw [dist_comm]
      exact hord t s hts
  intro a b hab
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp [dist_self]
  obtain ⟨j, hj0, hj1⟩ := hcell_idx a
  obtain ⟨k, hk0, hk1⟩ := hcell_idx b
  by_cases hjk : j = k
  · subst hjk
    exact (hcell j a b hj0 hj1 hk0 hk1).trans (by nlinarith [sq_nonneg (dist a b)])
  · have hN : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    have hj_lt_k : j.val < k.val := by
      by_contra hge
      have hk_lt_j : k.val < j.val :=
        lt_of_le_of_ne (Nat.le_of_not_lt hge) (fun h ↦ hjk (Fin.ext h.symm))
      have h_sep : ((k.val + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ≤
          (j.val : ℝ) / ((n + 1 : ℕ) : ℝ) := by
        gcongr; exact_mod_cast Nat.succ_le_of_lt hk_lt_j
      have hba : (b : ℝ) ≤ (a : ℝ) := hk1.trans (h_sep.trans hj0)
      exact hlt.not_ge hba
    let g₁ : unitInterval := gridPt n j.succ
    let g₂ : unitInterval := gridPt n k.castSucc
    have hag₁ : (a : ℝ) ≤ (g₁ : ℝ) := hj1
    have hg₁g₂ : (g₁ : ℝ) ≤ (g₂ : ℝ) := by
      dsimp only [g₁, g₂, gridPt, Fin.val_succ, Fin.val_castSucc]
      gcongr; exact_mod_cast Nat.succ_le_of_lt hj_lt_k
    have hg₂b : (g₂ : ℝ) ≤ (b : ℝ) := hk0
    have hsplit (ω : Ω) :
        (empiricalBridgePath (fun i : Fin (n + 1) ↦ U i.val ω) b -
            empiricalBridgePath (fun i : Fin (n + 1) ↦ U i.val ω) a) ^ 4 ≤
          27 * ((empiricalBridgePath (fun i : Fin (n + 1) ↦ U i.val ω) g₁ -
              empiricalBridgePath (fun i : Fin (n + 1) ↦ U i.val ω) a) ^ 4 +
            (empiricalBridgePath (fun i : Fin (n + 1) ↦ U i.val ω) g₂ -
              empiricalBridgePath (fun i : Fin (n + 1) ↦ U i.val ω) g₁) ^ 4 +
            (empiricalBridgePath (fun i : Fin (n + 1) ↦ U i.val ω) b -
              empiricalBridgePath (fun i : Fin (n + 1) ↦ U i.val ω) g₂) ^ 4) := by
      set x := empiricalBridgePath (fun i : Fin (n + 1) ↦ U i.val ω) g₁ -
        empiricalBridgePath (fun i : Fin (n + 1) ↦ U i.val ω) a
      set y := empiricalBridgePath (fun i : Fin (n + 1) ↦ U i.val ω) g₂ -
        empiricalBridgePath (fun i : Fin (n + 1) ↦ U i.val ω) g₁
      set z := empiricalBridgePath (fun i : Fin (n + 1) ↦ U i.val ω) b -
        empiricalBridgePath (fun i : Fin (n + 1) ↦ U i.val ω) g₂
      have hxyz : empiricalBridgePath (fun i : Fin (n + 1) ↦ U i.val ω) b -
          empiricalBridgePath (fun i : Fin (n + 1) ↦ U i.val ω) a = x + y + z := by
        dsimp only [x, y, z]; ring
      rw [hxyz]
      have h2 : (x + y + z) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) := by
        nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]
      have h4 : (x ^ 2 + y ^ 2 + z ^ 2) ^ 2 ≤ 3 * (x ^ 4 + y ^ 4 + z ^ 4) := by
        nlinarith [sq_nonneg (x ^ 2 - y ^ 2), sq_nonneg (y ^ 2 - z ^ 2), sq_nonneg (z ^ 2 - x ^ 2)]
      calc (x + y + z) ^ 4 = ((x + y + z) ^ 2) ^ 2 := by ring
        _ ≤ (3 * (x ^ 2 + y ^ 2 + z ^ 2)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h2 2
        _ = 9 * (x ^ 2 + y ^ 2 + z ^ 2) ^ 2 := by ring
        _ ≤ 9 * (3 * (x ^ 4 + y ^ 4 + z ^ 4)) := by linarith
        _ = 27 * (x ^ 4 + y ^ 4 + z ^ 4) := by ring
    have hg₁_lo : (j.val : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ (g₁ : ℝ) := by
      dsimp only [g₁, gridPt, Fin.val_succ]; gcongr; exact Nat.le_succ _
    have hg₂_hi : (g₂ : ℝ) ≤ ((k.val + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) := by
      dsimp only [g₂, gridPt, Fin.val_castSucc]; gcongr; exact Nat.le_succ _
    have hb1 := hcell j a g₁ hj0 hj1 hg₁_lo le_rfl
    have hb3 := hcell k g₂ b le_rfl hg₂_hi hk0 hk1
    have hb2 :
        ∫ ω, (empiricalBridgePath (fun i : Fin (n + 1) ↦ U i.val ω) g₂ -
            empiricalBridgePath (fun i : Fin (n + 1) ↦ U i.val ω) g₁) ^ 4 ∂μ ≤
          4 * dist g₁ g₂ ^ 2 := by
      have hg_cell (u : Fin (n + 1) → ℝ) (m : Fin (n + 2)) :
          empiricalBridgePath u (gridPt n m) = empiricalBridgeGrid u m := by
        rcases eq_or_ne m (Fin.last (n + 1)) with rfl | hm_last
        · have hm0 : (n : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ (gridPt n (Fin.last (n + 1)) : ℝ) := by
            dsimp only [gridPt]; gcongr; exact Nat.le_succ _
          have hm1 : (gridPt n (Fin.last (n + 1)) : ℝ) ≤
              ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) := by
            dsimp only [gridPt]; rfl
          have hc := empiricalBridgePath_cell u ⟨n, Nat.lt_succ_self n⟩ hm0 hm1
          have hα : ((n + 1 : ℕ) : ℝ) * (gridPt n (Fin.last (n + 1)) : ℝ) - (n : ℝ) = 1 := by
            dsimp only [gridPt]
            simp only [Fin.val_last]
            push_cast
            field_simp [hN.ne']
            ring
          have hk_eq : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)).succ = Fin.last (n + 1) :=
            Fin.ext (by simp)
          dsimp only at hc
          rw [hα, hk_eq] at hc
          linarith [hc]
        · have hm_lt : m.val < n + 1 := by
            have := m.isLt
            have hne : m.val ≠ n + 1 := fun h ↦ hm_last (Fin.ext h)
            omega
          let m' : Fin (n + 1) := ⟨m.val, hm_lt⟩
          have hm0 : (m'.val : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ (gridPt n m : ℝ) := le_rfl
          have hm1 : (gridPt n m : ℝ) ≤ ((m'.val + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) := by
            dsimp only [gridPt, m']; gcongr; exact Nat.le_succ _
          have hc := empiricalBridgePath_cell u m' hm0 hm1
          have hα : ((n + 1 : ℕ) : ℝ) * (gridPt n m : ℝ) - (m'.val : ℝ) = 0 := by
            dsimp only [gridPt, m']
            field_simp [hN.ne']
            ring
          have hm_eq : m'.castSucc = m := Fin.ext rfl
          dsimp only at hc
          rw [hα, hm_eq] at hc
          linarith [hc]
      have hgrid_swap :
          (fun ω ↦ (empiricalBridgePath (fun i : Fin (n + 1) ↦ U i.val ω) g₂ -
              empiricalBridgePath (fun i : Fin (n + 1) ↦ U i.val ω) g₁) ^ 4) =
            (fun ω ↦ (empiricalBridgeGrid (fun i : Fin (n + 1) ↦ U i.val ω) k.castSucc -
              empiricalBridgeGrid (fun i : Fin (n + 1) ↦ U i.val ω) j.succ) ^ 4) :=
        funext fun ω ↦ by simp only [g₁, g₂, hg_cell]
      rw [hgrid_swap]
      exact grid_diff_fourth_moment_le hind hU n j.succ k.castSucc
    have hi12 : Integrable (fun ω ↦
        (empiricalBridgePath (fun i : Fin (n + 1) ↦ U i.val ω) g₁ -
            empiricalBridgePath (fun i : Fin (n + 1) ↦ U i.val ω) a) ^ 4 +
          (empiricalBridgePath (fun i : Fin (n + 1) ↦ U i.val ω) g₂ -
            empiricalBridgePath (fun i : Fin (n + 1) ↦ U i.val ω) g₁) ^ 4) μ :=
      (hint a g₁).add (hint g₁ g₂)
    have hi123 : Integrable (fun ω ↦
        ((empiricalBridgePath (fun i : Fin (n + 1) ↦ U i.val ω) g₁ -
            empiricalBridgePath (fun i : Fin (n + 1) ↦ U i.val ω) a) ^ 4 +
          (empiricalBridgePath (fun i : Fin (n + 1) ↦ U i.val ω) g₂ -
            empiricalBridgePath (fun i : Fin (n + 1) ↦ U i.val ω) g₁) ^ 4) +
          (empiricalBridgePath (fun i : Fin (n + 1) ↦ U i.val ω) b -
            empiricalBridgePath (fun i : Fin (n + 1) ↦ U i.val ω) g₂) ^ 4) μ :=
      hi12.add (hint g₂ b)
    have hsum_d : dist a g₁ + dist g₁ g₂ + dist g₂ b = dist a b := by
      simp only [Subtype.dist_eq, Real.dist_eq]
      rw [abs_sub_comm (a : ℝ) g₁, abs_sub_comm (g₁ : ℝ) g₂, abs_sub_comm (g₂ : ℝ) b,
        abs_sub_comm (a : ℝ) b, abs_of_nonneg (sub_nonneg.mpr hag₁),
        abs_of_nonneg (sub_nonneg.mpr hg₁g₂), abs_of_nonneg (sub_nonneg.mpr hg₂b),
        abs_of_nonneg (sub_nonneg.mpr (hag₁.trans (hg₁g₂.trans hg₂b)))]
      ring
    have hsq_sum : dist a g₁ ^ 2 + dist g₁ g₂ ^ 2 + dist g₂ b ^ 2 ≤ dist a b ^ 2 := by
      rw [← hsum_d]
      nlinarith [dist_nonneg (x := a) (y := g₁), dist_nonneg (x := g₁) (y := g₂),
        dist_nonneg (x := g₂) (y := b)]
    calc ∫ ω, (empiricalBridgePath (fun i : Fin (n + 1) ↦ U i.val ω) b -
            empiricalBridgePath (fun i : Fin (n + 1) ↦ U i.val ω) a) ^ 4 ∂μ
        ≤ ∫ ω, 27 * ((empiricalBridgePath (fun i : Fin (n + 1) ↦ U i.val ω) g₁ -
              empiricalBridgePath (fun i : Fin (n + 1) ↦ U i.val ω) a) ^ 4 +
            (empiricalBridgePath (fun i : Fin (n + 1) ↦ U i.val ω) g₂ -
              empiricalBridgePath (fun i : Fin (n + 1) ↦ U i.val ω) g₁) ^ 4 +
            (empiricalBridgePath (fun i : Fin (n + 1) ↦ U i.val ω) b -
              empiricalBridgePath (fun i : Fin (n + 1) ↦ U i.val ω) g₂) ^ 4) ∂μ :=
          integral_mono (hint a b) (hi123.const_mul 27) hsplit
      _ = 27 * (∫ ω, (empiricalBridgePath (fun i : Fin (n + 1) ↦ U i.val ω) g₁ -
              empiricalBridgePath (fun i : Fin (n + 1) ↦ U i.val ω) a) ^ 4 ∂μ +
            ∫ ω, (empiricalBridgePath (fun i : Fin (n + 1) ↦ U i.val ω) g₂ -
              empiricalBridgePath (fun i : Fin (n + 1) ↦ U i.val ω) g₁) ^ 4 ∂μ +
            ∫ ω, (empiricalBridgePath (fun i : Fin (n + 1) ↦ U i.val ω) b -
              empiricalBridgePath (fun i : Fin (n + 1) ↦ U i.val ω) g₂) ^ 4 ∂μ) := by
          rw [integral_const_mul, integral_add hi12 (hint g₂ b),
            integral_add (hint a g₁) (hint g₁ g₂)]
      _ ≤ 27 * (4 * dist a g₁ ^ 2 + 4 * dist g₁ g₂ ^ 2 + 4 * dist g₂ b ^ 2) := by
          gcongr
      _ = 108 * (dist a g₁ ^ 2 + dist g₁ g₂ ^ 2 + dist g₂ b ^ 2) := by ring
      _ ≤ 108 * dist a b ^ 2 := by gcongr

private noncomputable def dyadicPt (m k : ℕ) (hk : k ≤ 2 ^ m) : unitInterval :=
  ⟨(k : ℝ) / (2 ^ m : ℝ),
    div_nonneg (Nat.cast_nonneg _) (by positivity),
    div_le_one_of_le₀ (by exact_mod_cast hk) (by positivity)⟩

private lemma modulus_of_dyadicModBound {f : C(unitInterval, ℝ)} {K : ℝ} (hK : 0 ≤ K)
    (hf : ∀ (m : ℕ) (k : Fin (2 ^ m)),
      |f (dyadicPt m (k.val + 1) (Nat.succ_le_of_lt k.isLt)) -
          f (dyadicPt m k.val k.isLt.le)| ≤ K * (9 / 10 : ℝ) ^ m)
    {m₀ : ℕ} {s t : unitInterval} (hst : dist s t < (1 / 2 : ℝ) ^ m₀) :
    dist (f s) (f t) ≤ 20 * K * (9 / 10 : ℝ) ^ m₀ := by
  have hchain : ∀ (d m a b : ℕ) (hab : a ≤ b) (hb : b ≤ 2 ^ (m + d)), b - a ≤ 2 ^ d →
      |f (dyadicPt (m + d) b hb) - f (dyadicPt (m + d) a (hab.trans hb))| ≤
        2 * K * ∑ j ∈ Finset.Icc m (m + d), (9 / 10 : ℝ) ^ j := by
    intro d
    induction d with
    | zero =>
      intro m a b hab hb hba
      rcases eq_or_lt_of_le hab with rfl | hlt
      · simp only [add_zero, sub_self, abs_zero]
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
      · have hsucc : b = a + 1 := by omega
        subst hsucc
        have ha_lt : a < 2 ^ (m + 0) := by simpa using hb
        have hstep := hf (m + 0) ⟨a, ha_lt⟩
        have hsum_single : ∑ j ∈ Finset.Icc m (m + 0), (9 / 10 : ℝ) ^ j = (9 / 10 : ℝ) ^ m := by
          simp
        rw [hsum_single]
        have hstep' : |f (dyadicPt (m + 0) (a + 1) hb) - f (dyadicPt (m + 0) a (hab.trans hb))| ≤
            K * (9 / 10 : ℝ) ^ m := by
          simpa using hstep
        nlinarith [show 0 ≤ K * (9 / 10 : ℝ) ^ m by positivity]
    | succ d ih =>
      intro m a b hab hb hba
      rcases eq_or_lt_of_le hab with rfl | hlt
      · simp only [sub_self, abs_zero]
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
      · let a' : ℕ := (a + 1) / 2
        let b' : ℕ := b / 2
        have ha'_le_b' : a' ≤ b' := by dsimp only [a', b']; omega
        have hb'_le : b' ≤ 2 ^ (m + d) := by
          have : 2 ^ (m + (d + 1)) = 2 * 2 ^ (m + d) := by
            rw [← add_assoc, pow_succ']
          dsimp only [b']; omega
        have hb'a' : b' - a' ≤ 2 ^ d := by
          have : 2 ^ (d + 1) = 2 * 2 ^ d := pow_succ' 2 d
          dsimp only [a', b']; omega
        have h2a_le : 2 * a' ≤ 2 ^ (m + (d + 1)) := by
          have : 2 ^ (m + (d + 1)) = 2 * 2 ^ (m + d) := by rw [← add_assoc, pow_succ']
          omega
        have h2b_le : 2 * b' ≤ 2 ^ (m + (d + 1)) := by dsimp only [b']; omega
        have hleft : |f (dyadicPt (m + (d + 1)) (2 * a') h2a_le) -
            f (dyadicPt (m + (d + 1)) a (hab.trans hb))| ≤
            K * (9 / 10 : ℝ) ^ (m + (d + 1)) := by
          rcases Nat.even_or_odd' a with ⟨q, rfl | rfl⟩
          · have hq : 2 * a' = 2 * q := by dsimp only [a']; omega
            simp only [hq, sub_self, abs_zero]
            positivity
          · have hq : 2 * a' = (2 * q + 1) + 1 := by dsimp only [a']; omega
            have ha_lt : 2 * q + 1 < 2 ^ (m + (d + 1)) := by omega
            simpa [hq] using hf (m + (d + 1)) ⟨2 * q + 1, ha_lt⟩
        have hright : |f (dyadicPt (m + (d + 1)) b hb) -
            f (dyadicPt (m + (d + 1)) (2 * b') h2b_le)| ≤
            K * (9 / 10 : ℝ) ^ (m + (d + 1)) := by
          rcases Nat.even_or_odd' b with ⟨q, rfl | rfl⟩
          · have hq : 2 * b' = 2 * q := by dsimp only [b']; omega
            simp only [hq, sub_self, abs_zero]
            positivity
          · have hq : 2 * q + 1 = 2 * b' + 1 := by dsimp only [b']; omega
            have hb_lt : 2 * b' < 2 ^ (m + (d + 1)) := by
              have hq1 : b' = q := by dsimp only [b']; omega
              have : 2 * q + 1 ≤ 2 ^ (m + (d + 1)) := hb
              omega
            simpa [hq] using hf (m + (d + 1)) ⟨2 * b', hb_lt⟩
        have heq_a : dyadicPt (m + (d + 1)) (2 * a') h2a_le =
            dyadicPt (m + d) a' (ha'_le_b'.trans hb'_le) := by
          ext; dsimp only [dyadicPt]
          rw [show m + (d + 1) = (m + d) + 1 by omega, pow_succ']
          push_cast; ring
        have heq_b : dyadicPt (m + (d + 1)) (2 * b') h2b_le = dyadicPt (m + d) b' hb'_le := by
          ext; dsimp only [dyadicPt]
          rw [show m + (d + 1) = (m + d) + 1 by omega, pow_succ']
          push_cast; ring
        have hmid := ih m a' b' ha'_le_b' hb'_le hb'a'
        have htri :
            |f (dyadicPt (m + (d + 1)) b hb) - f (dyadicPt (m + (d + 1)) a (hab.trans hb))| ≤
              |f (dyadicPt (m + (d + 1)) b hb) - f (dyadicPt (m + (d + 1)) (2 * b') h2b_le)| +
                |f (dyadicPt (m + d) b' hb'_le) -
                  f (dyadicPt (m + d) a' (ha'_le_b'.trans hb'_le))| +
                |f (dyadicPt (m + (d + 1)) (2 * a') h2a_le) -
                  f (dyadicPt (m + (d + 1)) a (hab.trans hb))| := by
          rw [← heq_a, ← heq_b]
          calc |f (dyadicPt (m + (d + 1)) b hb) - f (dyadicPt (m + (d + 1)) a (hab.trans hb))|
              ≤ |f (dyadicPt (m + (d + 1)) b hb) -
                    f (dyadicPt (m + (d + 1)) (2 * b') h2b_le)| +
                  |f (dyadicPt (m + (d + 1)) (2 * b') h2b_le) -
                    f (dyadicPt (m + (d + 1)) a (hab.trans hb))| := abs_sub_le _ _ _
            _ ≤ |f (dyadicPt (m + (d + 1)) b hb) -
                    f (dyadicPt (m + (d + 1)) (2 * b') h2b_le)| +
                  (|f (dyadicPt (m + (d + 1)) (2 * b') h2b_le) -
                      f (dyadicPt (m + (d + 1)) (2 * a') h2a_le)| +
                    |f (dyadicPt (m + (d + 1)) (2 * a') h2a_le) -
                      f (dyadicPt (m + (d + 1)) a (hab.trans hb))|) := by
                gcongr
                exact abs_sub_le _ _ _
            _ = _ := by ring
        have hsum_succ :
            ∑ j ∈ Finset.Icc m (m + (d + 1)), (9 / 10 : ℝ) ^ j =
              (∑ j ∈ Finset.Icc m (m + d), (9 / 10 : ℝ) ^ j) + (9 / 10 : ℝ) ^ (m + (d + 1)) := by
          rw [show m + (d + 1) = (m + d) + 1 by omega, Finset.sum_Icc_succ_top (by omega)]
        rw [hsum_succ]
        linarith
  have hgeo_le (m d : ℕ) :
      ∑ j ∈ Finset.Icc m (m + d), (9 / 10 : ℝ) ^ j ≤ 10 * (9 / 10 : ℝ) ^ m := by
    have hshift :
        ∑ j ∈ Finset.Icc m (m + d), (9 / 10 : ℝ) ^ j =
          (9 / 10 : ℝ) ^ m * ∑ k ∈ Finset.range (d + 1), (9 / 10 : ℝ) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun j _ ↦ j - m)
        (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega))
        (fun a ha b hb h ↦ by
          have := Finset.mem_Icc.mp ha; have := Finset.mem_Icc.mp hb; omega)
        (fun k hk ↦ ⟨m + k, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩,
          by omega⟩)
        (fun j hj ↦ by
          have hj1 := (Finset.mem_Icc.mp hj).1
          rw [← pow_add, show m + (j - m) = j by omega])
    rw [hshift, geom_sum_eq (by norm_num)]
    have hpow_pos : (0 : ℝ) < (9 / 10 : ℝ) ^ (d + 1) := by positivity
    have hfrac : ((9 / 10 : ℝ) ^ (d + 1) - 1) / (9 / 10 - 1) ≤ 10 := by
      rw [show ((9 / 10 : ℝ) ^ (d + 1) - 1) / (9 / 10 - 1) = 10 * (1 - (9 / 10 : ℝ) ^ (d + 1)) by
        ring]
      linarith
    calc (9 / 10 : ℝ) ^ m * (((9 / 10 : ℝ) ^ (d + 1) - 1) / (9 / 10 - 1))
        ≤ (9 / 10 : ℝ) ^ m * 10 := by gcongr
      _ = 10 * (9 / 10 : ℝ) ^ m := by ring
  suffices hord : ∀ x y : unitInterval, x ≤ y → dist x y < (1 / 2 : ℝ) ^ m₀ →
      |f y - f x| ≤ 20 * K * (9 / 10 : ℝ) ^ m₀ by
    rcases le_total s t with hst' | hts'
    · rw [Real.dist_eq, abs_sub_comm]
      exact hord s t hst' hst
    · rw [Real.dist_eq]
      exact hord t s hts' (dist_comm s t ▸ hst)
  intro x y hxy hdist
  let L : ℕ → ℕ := fun d ↦ m₀ + 1 + d
  let a : ℕ → ℕ := fun d ↦ ⌊(x : ℝ) * (2 ^ (L d) : ℝ)⌋₊
  let b : ℕ → ℕ := fun d ↦ ⌊(y : ℝ) * (2 ^ (L d) : ℝ)⌋₊
  have ha_le (d : ℕ) : a d ≤ b d := by
    dsimp only [a, b]
    exact Nat.floor_mono (mul_le_mul_of_nonneg_right hxy (by positivity))
  have hb_le (d : ℕ) : b d ≤ 2 ^ (L d) := by
    dsimp only [b]
    calc ⌊(y : ℝ) * (2 ^ (L d) : ℝ)⌋₊
        ≤ ⌊((2 ^ (L d) : ℕ) : ℝ)⌋₊ := Nat.floor_mono (by
          push_cast
          nlinarith [y.property.2, show (0 : ℝ) ≤ (2 ^ (L d) : ℝ) by positivity])
      _ = 2 ^ (L d) := Nat.floor_natCast _
  have hba (d : ℕ) : b d - a d ≤ 2 ^ (d + 1) := by
    have hdiff_r : (b d : ℝ) - (a d : ℝ) < (2 ^ (d + 1) : ℝ) + 1 := by
      have ha1 : (x : ℝ) * (2 ^ (L d) : ℝ) - 1 < (a d : ℝ) := by
        linarith [Nat.lt_floor_add_one ((x : ℝ) * (2 ^ (L d) : ℝ))]
      have hb1 : (b d : ℝ) ≤ (y : ℝ) * (2 ^ (L d) : ℝ) :=
        Nat.floor_le (mul_nonneg y.property.1 (by positivity))
      have hdist' : (y : ℝ) - (x : ℝ) < (1 / 2 : ℝ) ^ m₀ := by
        rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm (x : ℝ) (y : ℝ),
          abs_of_nonneg (sub_nonneg.mpr (show (x : ℝ) ≤ (y : ℝ) from hxy))] at hdist
        exact hdist
      calc (b d : ℝ) - (a d : ℝ)
          < ((y : ℝ) - (x : ℝ)) * (2 ^ (L d) : ℝ) + 1 := by linarith
        _ < (1 / 2 : ℝ) ^ m₀ * (2 ^ (L d) : ℝ) + 1 := by
            have h2_pos : (0 : ℝ) < (2 ^ (L d) : ℝ) := by positivity
            linarith [mul_lt_mul_of_pos_right hdist' h2_pos]
        _ = (2 ^ (d + 1) : ℝ) + 1 := by
            dsimp only [L]
            rw [show m₀ + 1 + d = m₀ + (d + 1) by omega, pow_add, one_div, inv_pow]
            field_simp [show (2 : ℝ) ^ m₀ ≠ 0 by positivity]
    have hnat_lt : ((b d - a d : ℕ) : ℝ) < ((2 ^ (d + 1) + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (ha_le d)]
      push_cast
      exact hdiff_r
    have hnat_lt' : b d - a d < 2 ^ (d + 1) + 1 := Nat.cast_lt.mp hnat_lt
    omega
  have hbound_d (d : ℕ) :
      |f (dyadicPt (L d) (b d) (hb_le d)) -
          f (dyadicPt (L d) (a d) ((ha_le d).trans (hb_le d)))| ≤
        20 * K * (9 / 10 : ℝ) ^ m₀ := by
    have hL : L d = m₀ + (d + 1) := by dsimp only [L]; omega
    have hch := hchain (d + 1) m₀ (a d) (b d) (ha_le d)
      (by simpa [← hL] using hb_le d) (hba d)
    have hge := hgeo_le m₀ (d + 1)
    have hb_eq : dyadicPt (L d) (b d) (hb_le d) =
        dyadicPt (m₀ + (d + 1)) (b d) (by simpa [← hL] using hb_le d) :=
      Subtype.ext (by dsimp only [dyadicPt]; rw [hL])
    have ha_eq : dyadicPt (L d) (a d) ((ha_le d).trans (hb_le d)) =
        dyadicPt (m₀ + (d + 1)) (a d) ((ha_le d).trans (by simpa [← hL] using hb_le d)) :=
      Subtype.ext (by dsimp only [dyadicPt]; rw [hL])
    calc |f (dyadicPt (L d) (b d) (hb_le d)) -
            f (dyadicPt (L d) (a d) ((ha_le d).trans (hb_le d)))|
        = |f (dyadicPt (m₀ + (d + 1)) (b d) (by simpa [← hL] using hb_le d)) -
            f (dyadicPt (m₀ + (d + 1)) (a d)
              ((ha_le d).trans (by simpa [← hL] using hb_le d)))| := by
          rw [hb_eq, ha_eq]
      _ ≤ 2 * K * ∑ j ∈ Finset.Icc m₀ (m₀ + (d + 1)), (9 / 10 : ℝ) ^ j := hch
      _ ≤ 2 * K * (10 * (9 / 10 : ℝ) ^ m₀) := by gcongr
      _ = 20 * K * (9 / 10 : ℝ) ^ m₀ := by ring
  have htend_x :
      Tendsto (fun d ↦ dyadicPt (L d) (a d) ((ha_le d).trans (hb_le d))) atTop (𝓝 x) := by
    rw [tendsto_subtype_rng]
    have hsqueeze :
        Tendsto (fun d ↦ ‖(dyadicPt (L d) (a d) ((ha_le d).trans (hb_le d)) : ℝ) - (x : ℝ)‖)
          atTop (𝓝 0) := by
      have h0 : Tendsto (fun d : ℕ ↦ ((2 : ℝ) ^ (L d))⁻¹) atTop (𝓝 0) := by
        have h1 : Tendsto (fun d : ℕ ↦ (1 / 2 : ℝ) ^ (d + (m₀ + 1))) atTop (𝓝 0) :=
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
            (tendsto_add_atTop_nat (m₀ + 1))
        simpa [L, one_div, inv_pow, add_comm] using h1
      refine squeeze_zero (g := fun d : ℕ ↦ ((2 : ℝ) ^ (L d))⁻¹)
        (fun _ ↦ norm_nonneg _) (fun d ↦ ?_) h0
      dsimp only [dyadicPt, a]
      have hpos2 : (0 : ℝ) < (2 ^ (L d) : ℝ) := by positivity
      have h1 : (⌊(x : ℝ) * (2 ^ (L d) : ℝ)⌋₊ : ℝ) ≤ (x : ℝ) * (2 ^ (L d) : ℝ) :=
        Nat.floor_le (mul_nonneg x.property.1 (by positivity))
      have h2 : (x : ℝ) * (2 ^ (L d) : ℝ) < (⌊(x : ℝ) * (2 ^ (L d) : ℝ)⌋₊ : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · rw [neg_le_sub_iff_le_add, ← one_div, ← add_div, le_div_iff₀ hpos2]
        linarith
      · have hle_x : (⌊(x : ℝ) * (2 ^ (L d) : ℝ)⌋₊ : ℝ) / (2 ^ (L d) : ℝ) ≤ (x : ℝ) :=
          (div_le_iff₀ hpos2).mpr h1
        exact (sub_nonpos.mpr hle_x).trans (by positivity)
    exact tendsto_iff_norm_sub_tendsto_zero.mpr hsqueeze
  have htend_y : Tendsto (fun d ↦ dyadicPt (L d) (b d) (hb_le d)) atTop (𝓝 y) := by
    rw [tendsto_subtype_rng]
    have hsqueeze :
        Tendsto (fun d ↦ ‖(dyadicPt (L d) (b d) (hb_le d) : ℝ) - (y : ℝ)‖) atTop (𝓝 0) := by
      have h0 : Tendsto (fun d : ℕ ↦ ((2 : ℝ) ^ (L d))⁻¹) atTop (𝓝 0) := by
        have h1 : Tendsto (fun d : ℕ ↦ (1 / 2 : ℝ) ^ (d + (m₀ + 1))) atTop (𝓝 0) :=
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
            (tendsto_add_atTop_nat (m₀ + 1))
        simpa [L, one_div, inv_pow, add_comm] using h1
      refine squeeze_zero (g := fun d : ℕ ↦ ((2 : ℝ) ^ (L d))⁻¹)
        (fun _ ↦ norm_nonneg _) (fun d ↦ ?_) h0
      dsimp only [dyadicPt, b]
      have hpos2 : (0 : ℝ) < (2 ^ (L d) : ℝ) := by positivity
      have h1 : (⌊(y : ℝ) * (2 ^ (L d) : ℝ)⌋₊ : ℝ) ≤ (y : ℝ) * (2 ^ (L d) : ℝ) :=
        Nat.floor_le (mul_nonneg y.property.1 (by positivity))
      have h2 : (y : ℝ) * (2 ^ (L d) : ℝ) < (⌊(y : ℝ) * (2 ^ (L d) : ℝ)⌋₊ : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · rw [neg_le_sub_iff_le_add, ← one_div, ← add_div, le_div_iff₀ hpos2]
        linarith
      · have hle_y : (⌊(y : ℝ) * (2 ^ (L d) : ℝ)⌋₊ : ℝ) / (2 ^ (L d) : ℝ) ≤ (y : ℝ) :=
          (div_le_iff₀ hpos2).mpr h1
        exact (sub_nonpos.mpr hle_y).trans (by positivity)
    exact tendsto_iff_norm_sub_tendsto_zero.mpr hsqueeze
  have htend_diff :
      Tendsto (fun d ↦ |f (dyadicPt (L d) (b d) (hb_le d)) -
          f (dyadicPt (L d) (a d) ((ha_le d).trans (hb_le d)))|) atTop (𝓝 |f y - f x|) :=
    ((f.continuous.tendsto y |>.comp htend_y).sub
      (f.continuous.tendsto x |>.comp htend_x)).abs
  exact le_of_tendsto htend_diff (Filter.Eventually.of_forall hbound_d)

private theorem isTightMeasureSet_of_fourth_moment_bound {ι Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : ι → Ω → C(unitInterval, ℝ)} (hY : ∀ i, AEMeasurable (Y i) μ)
    (hY0 : ∀ i, ∀ᵐ ω ∂μ, Y i ω 0 = 0) {M : ℝ≥0}
    (hY_int : ∀ i (s t : unitInterval), Integrable (fun ω ↦ dist (Y i ω s) (Y i ω t) ^ 4) μ)
    (hY_kol : ∀ i (s t : unitInterval),
      ∫ ω, dist (Y i ω s) (Y i ω t) ^ 4 ∂μ ≤ (M : ℝ) * dist s t ^ 2) :
    IsTightMeasureSet (Set.range fun i ↦ μ.map (Y i)) := by
  refine TauCeti.isTightMeasureSet_of_map_eval_of_continuity_modulus dense_univ ?_ ?_
  · intro t _
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    rcases eq_or_ne ε ⊤ with rfl | hε_top
    · refine ⟨Set.Icc (-1 : ℝ) 1, isCompact_Icc, fun _ _ ↦ le_top⟩
    · have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
      obtain ⟨R, hR_pos, hRM⟩ : ∃ R : ℝ, 0 < R ∧ (M : ℝ) / R ^ 4 ≤ ε.toReal := by
        let R := max 1 (((M : ℝ) / ε.toReal) ^ ((1 / 4 : ℝ)) + 1)
        refine ⟨R, by positivity, ?_⟩
        have hR1 : ((M : ℝ) / ε.toReal) ^ ((1 / 4 : ℝ)) < R := by
          dsimp only [R]; exact lt_max_of_lt_right (by linarith)
        have hR4 : (M : ℝ) / ε.toReal ≤ R ^ 4 := by
          calc (M : ℝ) / ε.toReal = (((M : ℝ) / ε.toReal) ^ (1 / 4 : ℝ)) ^ 4 := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
                norm_num
            _ ≤ R ^ 4 := pow_le_pow_left₀ (by positivity) hR1.le 4
        exact (div_le_iff₀ (by positivity)).mpr (by
          calc (M : ℝ) = ((M : ℝ) / ε.toReal) * ε.toReal := by field_simp [hε_pos.ne']
            _ ≤ R ^ 4 * ε.toReal := by gcongr
            _ = ε.toReal * R ^ 4 := by ring)
      refine ⟨Set.Icc (-R) R, isCompact_Icc, ?_⟩
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      dsimp only
      have heval : Measurable (fun γ : C(unitInterval, ℝ) ↦ γ t) := ContinuousMap.measurable_eval t
      rw [AEMeasurable.map_map_of_aemeasurable heval.aemeasurable (hY i),
        Measure.map_apply_of_aemeasurable (heval.comp_aemeasurable (hY i))
          measurableSet_Icc.compl]
      have hdist_le : dist t 0 ≤ 1 := by
        rw [Subtype.dist_eq, Real.dist_eq]
        simpa [Set.Icc.coe_zero, sub_zero, abs_of_nonneg t.property.1] using t.property.2
      have hmoment : ∫ ω, dist (Y i ω t) (Y i ω 0) ^ 4 ∂μ ≤ (M : ℝ) := by
        calc ∫ ω, dist (Y i ω t) (Y i ω 0) ^ 4 ∂μ
            ≤ (M : ℝ) * dist t 0 ^ 2 := hY_kol i t 0
          _ ≤ (M : ℝ) * 1 ^ 2 := by gcongr
          _ = (M : ℝ) := by ring
      let g : Ω → ℝ≥0∞ := fun ω ↦ edist (Y i ω t) (Y i ω 0) ^ (4 : ℝ)
      have hg_aem : AEMeasurable g μ :=
        ((((ContinuousMap.measurable_eval t).comp_aemeasurable (hY i)).edist
          ((ContinuousMap.measurable_eval 0).comp_aemeasurable (hY i))).pow_const 4)
      have hlint : ∫⁻ ω, g ω ∂μ ≤ ENNReal.ofReal (M : ℝ) := by
        have hg_eq : ∀ ω, g ω = ENNReal.ofReal (dist (Y i ω t) (Y i ω 0) ^ 4) := fun ω ↦ by
          dsimp only [g]
          rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by norm_num)]
          norm_cast
        simp_rw [hg_eq]
        rw [← ofReal_integral_eq_lintegral_ofReal (hY_int i t 0)
          (Filter.Eventually.of_forall fun _ ↦ by positivity)]
        exact ENNReal.ofReal_le_ofReal hmoment
      have hmarkov := mul_meas_ge_le_lintegral₀ hg_aem (ENNReal.ofReal (R ^ 4))
      have hsub : {ω | Y i ω t ∉ Set.Icc (-R) R} ∩ {ω | Y i ω 0 = 0} ⊆
          {ω | ENNReal.ofReal (R ^ 4) ≤ g ω} := by
        intro ω ⟨hnot, h0⟩
        have hgt : R < |Y i ω t| := by
          by_contra hle
          exact hnot (abs_le.mp (le_of_not_gt hle))
        have hdist : R < dist (Y i ω t) (Y i ω 0) := by
          rw [Real.dist_eq, h0, sub_zero]
          exact hgt
        dsimp only [Set.mem_ofPred_eq, g]
        rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by norm_num)]
        exact ENNReal.ofReal_le_ofReal (by
          norm_cast
          exact pow_le_pow_left₀ hR_pos.le hdist.le 4)
      have hmeas_le : μ ((fun ω ↦ Y i ω t) ⁻¹' (Set.Icc (-R) R)ᶜ) ≤
          μ {ω | ENNReal.ofReal (R ^ 4) ≤ g ω} := by
        calc μ ((fun ω ↦ Y i ω t) ⁻¹' (Set.Icc (-R) R)ᶜ)
            = μ ({ω | Y i ω t ∉ Set.Icc (-R) R} ∩ {ω | Y i ω 0 = 0}) := by
              refine (measure_congr ?_).symm
              filter_upwards [hY0 i] with ω hω
              simp [hω]
          _ ≤ μ {ω | ENNReal.ofReal (R ^ 4) ≤ g ω} := measure_mono hsub
      have hR4_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (R ^ 4) := ENNReal.ofReal_pos.mpr (by positivity)
      calc μ ((fun ω ↦ Y i ω t) ⁻¹' (Set.Icc (-R) R)ᶜ)
          ≤ μ {ω | ENNReal.ofReal (R ^ 4) ≤ g ω} := hmeas_le
        _ ≤ (∫⁻ ω, g ω ∂μ) / ENNReal.ofReal (R ^ 4) := by
            rw [ENNReal.le_div_iff_mul_le (Or.inl hR4_pos.ne') (Or.inl ENNReal.ofReal_ne_top)]
            rw [mul_comm]
            exact hmarkov
        _ ≤ ENNReal.ofReal (M : ℝ) / ENNReal.ofReal (R ^ 4) := by gcongr
        _ = ENNReal.ofReal ((M : ℝ) / R ^ 4) := by rw [← ENNReal.ofReal_div_of_pos (by positivity)]
        _ ≤ ENNReal.ofReal ε.toReal := ENNReal.ofReal_le_ofReal hRM
        _ = ε := ENNReal.ofReal_toReal hε_top
  · intro η hη ε hε
    rcases eq_or_ne ε ⊤ with rfl | hε_top
    · exact ⟨1, zero_lt_one, fun _ _ ↦ le_top⟩
    · have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
      let C₀ : ℝ≥0∞ :=
        (1 : ℝ≥0∞) * (M : ℝ≥0∞) *
          (1 - (2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ (2 : ℝ) / (9 / 10 : ℝ≥0∞) ^ (4 : ℝ))⁻¹
      have hratio_e :
          (2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ (2 : ℝ) / (9 / 10 : ℝ≥0∞) ^ (4 : ℝ) < 1 := by
        have hnn : (2 : ℝ≥0) * (1 / 2 : ℝ≥0) ^ 2 / (9 / 10 : ℝ≥0) ^ 4 < 1 := by norm_num
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
          show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
          show (1 / 2 : ℝ≥0∞) = ((1 / 2 : ℝ≥0) : ℝ≥0∞) by simp,
          show (9 / 10 : ℝ≥0∞) = ((9 / 10 : ℝ≥0) : ℝ≥0∞) by
            simp [ENNReal.coe_ofNat],
          ← ENNReal.coe_pow, ← ENNReal.coe_pow, ← ENNReal.coe_ofNat 2, ← ENNReal.coe_mul,
          ← ENNReal.coe_div (by positivity), ← ENNReal.coe_one, ENNReal.coe_lt_coe]
        exact hnn
      have hC₀_lt : C₀ < ⊤ :=
        ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.coe_lt_top)
          (ENNReal.inv_lt_top.mpr (tsub_pos_iff_lt.mpr hratio_e))
      obtain ⟨K, hK_pos, hKC₀⟩ : ∃ K : ℝ≥0, 0 < K ∧ C₀.toReal / (K : ℝ) ^ 4 ≤ ε.toReal := by
        let K₀ := (max 1 ((C₀.toReal / ε.toReal) ^ ((1 / 4 : ℝ)) + 1)).toNNReal
        have hK₀_pos : 0 < (K₀ : ℝ) := by
          rw [Real.coe_toNNReal _ (by positivity)]
          positivity
        refine ⟨K₀, by exact_mod_cast hK₀_pos, ?_⟩
        have hK₀_gt : (C₀.toReal / ε.toReal) ^ (1 / 4 : ℝ) < (K₀ : ℝ) := by
          rw [Real.coe_toNNReal _ (by positivity)]
          exact lt_max_of_lt_right (by linarith)
        have hpow : C₀.toReal / ε.toReal ≤ (K₀ : ℝ) ^ 4 := by
          calc C₀.toReal / ε.toReal = ((C₀.toReal / ε.toReal) ^ (1 / 4 : ℝ)) ^ 4 := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
                norm_num
            _ ≤ (K₀ : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) hK₀_gt.le 4
        exact (div_le_iff₀ (by positivity)).mpr (by
          calc C₀.toReal = (C₀.toReal / ε.toReal) * ε.toReal := by field_simp [hε_pos.ne']
            _ ≤ (K₀ : ℝ) ^ 4 * ε.toReal := by gcongr
            _ = ε.toReal * (K₀ : ℝ) ^ 4 := by ring)
      obtain ⟨m₀, hm₀⟩ := exists_pow_lt_of_lt_one
        (show 0 < η / (20 * (K : ℝ) + 1) by positivity) (show (9 / 10 : ℝ) < 1 by norm_num)
      have hmod_lt : 20 * (K : ℝ) * (9 / 10 : ℝ) ^ m₀ < η := by
        have h1 : (20 * (K : ℝ) + 1) * (9 / 10 : ℝ) ^ m₀ < η := by
          rwa [mul_comm, ← lt_div_iff₀ (by positivity)]
        nlinarith [show 0 ≤ (9 / 10 : ℝ) ^ m₀ by positivity]
      refine ⟨(1 / 2 : ℝ) ^ m₀, by positivity, ?_⟩
      rintro _ ⟨i, rfl⟩
      let Y' : Ω → C(unitInterval, ℝ) := (hY i).mk (Y i)
      have hY'_meas : Measurable Y' := (hY i).measurable_mk
      have hY'_ae : Y i =ᵐ[μ] Y' := (hY i).ae_eq_mk
      have hkp : ProbabilityTheory.IsKolmogorovProcess (fun t ω ↦ Y' ω t) μ 4 2 M := by
        refine
          ProbabilityTheory.IsKolmogorovProcess.of_secondCountableTopology_integral_dist_rpow_le
          (fun t ↦ (ContinuousMap.measurable_eval t).comp hY'_meas) (fun u v ↦ ?_) (fun u v ↦ ?_)
          (by norm_num) (by norm_num)
        · refine (hY_int i u v).congr ?_
          filter_upwards [hY'_ae] with ω hω
          norm_cast
          simp [hω]
        · have heq : ∫ ω, dist (Y' ω u) (Y' ω v) ^ (4 : ℝ) ∂μ =
              ∫ ω, dist (Y i ω u) (Y i ω v) ^ 4 ∂μ := by
            refine integral_congr_ae ?_
            filter_upwards [hY'_ae] with ω hω
            norm_cast
            simp [hω]
          rw [heq]
          simpa using hY_kol i u v
      let s_edge : (m : ℕ) → Fin (2 ^ m) → unitInterval :=
        fun m j ↦ dyadicPt m j.val j.isLt.le
      let t_edge : (m : ℕ) → Fin (2 ^ m) → unitInterval :=
        fun m j ↦ dyadicPt m (j.val + 1) (Nat.succ_le_of_lt j.isLt)
      have hcard : ∀ m, ((2 ^ m : ℕ) : ℝ≥0) ≤ 1 * (2 : ℝ≥0) ^ m := fun m ↦ by
        push_cast; simp
      have hedge : ∀ m j, edist (s_edge m j) (t_edge m j) ≤ ((1 / 2 : ℝ≥0) : ℝ≥0∞) ^ m :=
        fun m j ↦ by
          rw [edist_dist, Subtype.dist_eq, Real.dist_eq]
          dsimp only [s_edge, t_edge, dyadicPt]
          have hpos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
          rw [show ((j.val : ℝ) / (2 ^ m : ℝ) - ((j.val + 1 : ℕ) : ℝ) / (2 ^ m : ℝ)) =
              -(1 / (2 ^ m : ℝ)) by push_cast; ring, abs_neg, abs_of_nonneg (by positivity)]
          have hnn : ((2 : ℝ) ^ m)⁻¹ ≤ (((1 / 2 : ℝ≥0) ^ m : ℝ≥0) : ℝ) := by
            push_cast
            simp [one_div]
          rw [one_div]
          exact (ENNReal.ofReal_le_ofReal hnn).trans (by
            rw [ENNReal.ofReal_coe_nnreal, ENNReal.coe_pow])
      have hlint :=
        hkp.IsAEKolmogorovProcess.lintegral_iSup_edist_div_pow_rpow_le (c := (9 / 10 : ℝ≥0))
          hcard hedge
      let Z : Ω → ℝ≥0∞ := fun ω ↦ ⨆ m, ⨆ j : Fin (2 ^ m),
        (edist (Y' ω (s_edge m j)) (Y' ω (t_edge m j)) /
          (((9 / 10 : ℝ≥0) : ℝ≥0∞) ^ m)) ^ (4 : ℝ)
      have hZ_aem : AEMeasurable Z μ := AEMeasurable.iSup fun m ↦ AEMeasurable.iSup fun j ↦
        (((((ContinuousMap.measurable_eval (s_edge m j)).comp hY'_meas).edist
          ((ContinuousMap.measurable_eval (t_edge m j)).comp hY'_meas)).div_const _).pow_const
            4).aemeasurable
      have hZ_lint : ∫⁻ ω, Z ω ∂μ ≤ C₀ := by
        simpa [Z, C₀] using hlint
      let bad : Set C(unitInterval, ℝ) :=
        {γ | ∃ s t, dist s t < (1 / 2 : ℝ) ^ m₀ ∧ η ≤ dist (γ s) (γ t)}
      let badMeas : Set C(unitInterval, ℝ) :=
        ⋃ m : ℕ, ⋃ j : Fin (2 ^ m),
          {γ | (K : ℝ) * (9 / 10 : ℝ) ^ m < |γ (t_edge m j) - γ (s_edge m j)|}
      have hbadMeas_meas : MeasurableSet badMeas :=
        MeasurableSet.iUnion fun m ↦ MeasurableSet.iUnion fun j ↦
          measurableSet_lt measurable_const
            (continuous_abs.measurable.comp ((ContinuousMap.measurable_eval (t_edge m j)).sub
              (ContinuousMap.measurable_eval (s_edge m j))))
      have hbad_sub_meas : bad ⊆ badMeas := by
        intro γ hγ
        by_contra hnot
        have hdy : ∀ (m : ℕ) (j : Fin (2 ^ m)),
            |γ (t_edge m j) - γ (s_edge m j)| ≤ (K : ℝ) * (9 / 10 : ℝ) ^ m := by
          intro m j
          by_contra hlt
          exact hnot (Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨j, not_le.mp hlt⟩⟩)
        rcases hγ with ⟨s, t, hst, hη⟩
        have hmod := modulus_of_dyadicModBound K.coe_nonneg hdy hst
        exact (hmod.trans_lt hmod_lt).not_ge hη
      have hbad_sub : (Y' ⁻¹' badMeas) ⊆ {ω | (K : ℝ≥0∞) ^ 4 ≤ Z ω} := by
        intro ω hω
        by_contra hlt
        rw [Set.mem_ofPred_eq, not_le] at hlt
        rcases Set.mem_iUnion.mp hω with ⟨m, hm⟩
        rcases Set.mem_iUnion.mp hm with ⟨j, hj⟩
        have hj_le : (edist (Y' ω (s_edge m j)) (Y' ω (t_edge m j)) /
            (((9 / 10 : ℝ≥0) : ℝ≥0∞) ^ m)) ^ (4 : ℝ) ≤
            ⨆ j' : Fin (2 ^ m), (edist (Y' ω (s_edge m j')) (Y' ω (t_edge m j')) /
              (((9 / 10 : ℝ≥0) : ℝ≥0∞) ^ m)) ^ (4 : ℝ) :=
          le_iSup (fun j' : Fin (2 ^ m) ↦ (edist (Y' ω (s_edge m j')) (Y' ω (t_edge m j')) /
            (((9 / 10 : ℝ≥0) : ℝ≥0∞) ^ m)) ^ (4 : ℝ)) j
        have hm_le : (⨆ j' : Fin (2 ^ m), (edist (Y' ω (s_edge m j')) (Y' ω (t_edge m j')) /
            (((9 / 10 : ℝ≥0) : ℝ≥0∞) ^ m)) ^ (4 : ℝ)) ≤ Z ω :=
          le_iSup (fun m' : ℕ ↦ ⨆ j' : Fin (2 ^ m'),
            (edist (Y' ω (s_edge m' j')) (Y' ω (t_edge m' j')) /
              (((9 / 10 : ℝ≥0) : ℝ≥0∞) ^ m')) ^ (4 : ℝ)) m
        have hi : (edist (Y' ω (s_edge m j)) (Y' ω (t_edge m j)) /
            (((9 / 10 : ℝ≥0) : ℝ≥0∞) ^ m)) ^ (4 : ℝ) < (K : ℝ≥0∞) ^ 4 :=
          (hj_le.trans hm_le).trans_lt hlt
        have h1 : edist (Y' ω (s_edge m j)) (Y' ω (t_edge m j)) /
            (((9 / 10 : ℝ≥0) : ℝ≥0∞) ^ m) ≤ (K : ℝ≥0∞) := by
          have hi' : (edist (Y' ω (s_edge m j)) (Y' ω (t_edge m j)) /
              (((9 / 10 : ℝ≥0) : ℝ≥0∞) ^ m)) ^ (4 : ℝ) ≤ (K : ℝ≥0∞) ^ (4 : ℝ) := by
            exact_mod_cast hi.le
          exact (ENNReal.rpow_le_rpow_iff (show (0 : ℝ) < 4 by norm_num)).mp hi'
        have h910_ne : (((9 / 10 : ℝ≥0) : ℝ≥0∞) ^ m) ≠ 0 := by
          rw [← ENNReal.coe_pow]
          exact ENNReal.coe_ne_zero.mpr (pow_ne_zero m (by norm_num))
        have h2 : edist (Y' ω (s_edge m j)) (Y' ω (t_edge m j)) ≤
            (K : ℝ≥0∞) * (((9 / 10 : ℝ≥0) : ℝ≥0∞) ^ m) := by
          calc edist (Y' ω (s_edge m j)) (Y' ω (t_edge m j))
              = (edist (Y' ω (s_edge m j)) (Y' ω (t_edge m j)) /
                  (((9 / 10 : ℝ≥0) : ℝ≥0∞) ^ m)) * (((9 / 10 : ℝ≥0) : ℝ≥0∞) ^ m) :=
                (ENNReal.div_mul_cancel h910_ne
                  (ENNReal.pow_ne_top ENNReal.coe_ne_top)).symm
            _ ≤ (K : ℝ≥0∞) * (((9 / 10 : ℝ≥0) : ℝ≥0∞) ^ m) := by gcongr
        rw [edist_dist, Real.dist_eq, abs_sub_comm] at h2
        rw [← ENNReal.coe_pow, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_mul K.coe_nonneg,
          ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
        have hle : |Y' ω (t_edge m j) - Y' ω (s_edge m j)| ≤ (K : ℝ) * (9 / 10 : ℝ) ^ m := by
          exact_mod_cast h2
        exact hle.not_gt (Set.mem_ofPred_eq.mp hj)
      have hmap_eq : μ.map (Y i) = μ.map Y' := Measure.map_congr hY'_ae
      dsimp only
      rw [hmap_eq]
      have hK4_pos : (0 : ℝ≥0∞) < (K : ℝ≥0∞) ^ 4 := by positivity
      calc (μ.map Y') bad
          ≤ (μ.map Y') badMeas := measure_mono hbad_sub_meas
        _ = μ (Y' ⁻¹' badMeas) := Measure.map_apply hY'_meas hbadMeas_meas
        _ ≤ μ {ω | (K : ℝ≥0∞) ^ 4 ≤ Z ω} := measure_mono hbad_sub
        _ ≤ (∫⁻ ω, Z ω ∂μ) / (K : ℝ≥0∞) ^ 4 := by
            rw [ENNReal.le_div_iff_mul_le (Or.inl hK4_pos.ne')
              (Or.inl (ENNReal.pow_ne_top ENNReal.coe_ne_top)), mul_comm]
            exact mul_meas_ge_le_lintegral₀ hZ_aem ((K : ℝ≥0∞) ^ 4)
        _ ≤ C₀ / (K : ℝ≥0∞) ^ 4 := by gcongr
        _ = ENNReal.ofReal (C₀.toReal / (K : ℝ) ^ 4) := by
            rw [← ENNReal.ofReal_toReal hC₀_lt.ne,
              ENNReal.ofReal_div_of_pos (by positivity)]
            simp [ENNReal.ofReal_coe_nnreal]
        _ ≤ ENNReal.ofReal ε.toReal := ENNReal.ofReal_le_ofReal hKC₀
        _ = ε := ENNReal.ofReal_toReal hε_top

/-! ### Part B5: Uniform Grid Approximation & Convergence in Probability -/

private lemma cdf_uniform_eq (t : ℝ) :
    ProbabilityTheory.cdf (volume.restrict (Set.Icc (0 : ℝ) 1)) t =
      if t < 0 then 0 else if t ≤ 1 then t else 1 := by
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp⟩
  rw [ProbabilityTheory.cdf_eq_real, measureReal_def, Measure.restrict_apply measurableSet_Iic]
  split_ifs with h0 h1
  · have hemp : Set.Iic t ∩ Set.Icc (0 : ℝ) 1 = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, Set.mem_empty_iff_false, iff_false,
        not_and]
      intro hx h0x _
      linarith
    simp [hemp]
  · have h0' : 0 ≤ t := not_lt.mp h0
    have hinter : Set.Iic t ∩ Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) t := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
      constructor
      · rintro ⟨hxt, h0x, _⟩
        exact ⟨h0x, hxt⟩
      · rintro ⟨h0x, hxt⟩
        exact ⟨hxt, h0x, hxt.trans h1⟩
    rw [hinter, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal h0']
  · have h1' : 1 < t := not_le.mp h1
    have hinter : Set.Iic t ∩ Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) 1 := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
      constructor
      · rintro ⟨_, hx⟩
        exact hx
      · rintro ⟨h0x, hx1⟩
        exact ⟨hx1.trans h1'.le, h0x, hx1⟩
    rw [hinter, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal zero_le_one]

private lemma cdf_uniform_unitInterval (t : unitInterval) :
    ProbabilityTheory.cdf (volume.restrict (Set.Icc (0 : ℝ) 1)) (t : ℝ) = (t : ℝ) := by
  rw [cdf_uniform_eq]
  split_ifs <;> linarith [t.property.1, t.property.2]

private noncomputable def cellIdx (n : ℕ) (t : unitInterval) : Fin (n + 1) :=
  ⟨min n ⌊((n + 1 : ℕ) : ℝ) * (t : ℝ)⌋₊, Nat.lt_succ_of_le (min_le_left _ _)⟩

private lemma cellIdx_le (n : ℕ) (t : unitInterval) :
    ((cellIdx n t).val : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ (t : ℝ) := by
  have hN : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  rw [div_le_iff₀ hN]
  have h1 : ((cellIdx n t).val : ℝ) ≤ (⌊((n + 1 : ℕ) : ℝ) * (t : ℝ)⌋₊ : ℝ) := by
    exact_mod_cast min_le_right n ⌊((n + 1 : ℕ) : ℝ) * (t : ℝ)⌋₊
  have h2 : (⌊((n + 1 : ℕ) : ℝ) * (t : ℝ)⌋₊ : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * (t : ℝ) :=
    Nat.floor_le (mul_nonneg hN.le t.property.1)
  linarith

private lemma le_cellIdx_succ (n : ℕ) (t : unitInterval) :
    (t : ℝ) ≤ (((cellIdx n t).val + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) := by
  have hN : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  rw [le_div_iff₀ hN]
  dsimp only [cellIdx]
  by_cases h : n ≤ ⌊((n + 1 : ℕ) : ℝ) * (t : ℝ)⌋₊
  · rw [min_eq_left h]
    nlinarith [t.property.2]
  · rw [min_eq_right (le_of_not_ge h)]
    have hlt : ((n + 1 : ℕ) : ℝ) * (t : ℝ) < (⌊((n + 1 : ℕ) : ℝ) * (t : ℝ)⌋₊ : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    push_cast at hlt ⊢
    nlinarith

private noncomputable def empiricalBridgeGridMaxStep {n : ℕ} (u : Fin (n + 1) → ℝ) : ℝ :=
  (Finset.univ : Finset (Fin (n + 1))).sup' Finset.univ_nonempty fun k ↦
    |empiricalBridgeGrid u k.succ - empiricalBridgeGrid u k.castSucc|

private lemma empiricalBridgeGridMaxStep_nonneg {n : ℕ} (u : Fin (n + 1) → ℝ) :
    0 ≤ empiricalBridgeGridMaxStep u := by
  have h := Finset.le_sup'
    (f := fun k : Fin (n + 1) ↦ |empiricalBridgeGrid u k.succ - empiricalBridgeGrid u k.castSucc|)
    (Finset.mem_univ (0 : Fin (n + 1)))
  exact (abs_nonneg _).trans h

private lemma empiricalBridgeGrid_eq_of_pos {n : ℕ} {u : Fin (n + 1) → ℝ}
    (hu : ∀ i, 0 < u i) (k : Fin (n + 2)) :
    empiricalBridgeGrid u k =
      √((n + 1 : ℕ) : ℝ) *
        (Ch07.finiteEmpiricalCDF u ((k.val : ℝ) / ((n + 1 : ℕ) : ℝ)) -
          (k.val : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
  dsimp only [empiricalBridgeGrid]
  rw [Ch07.finiteEmpiricalCDF_apply, Fintype.card_fin]
  have hsum :
      ∑ i : Fin (n + 1),
          ((Set.Ioc (0 : ℝ) ((k.val : ℝ) / ((n + 1 : ℕ) : ℝ))).indicator (1 : ℝ → ℝ) (u i) -
            (k.val : ℝ) / ((n + 1 : ℕ) : ℝ)) =
        (∑ i : Fin (n + 1),
            (Set.Iic ((k.val : ℝ) / ((n + 1 : ℕ) : ℝ))).indicator (1 : ℝ → ℝ) (u i)) -
          ((n + 1 : ℕ) : ℝ) * ((k.val : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hle : u i ≤ (k.val : ℝ) / ((n + 1 : ℕ) : ℝ)
    · rw [Set.indicator_of_mem (s := Set.Ioc 0 ((k.val : ℝ) / ((n + 1 : ℕ) : ℝ))) ⟨hu i, hle⟩,
        Set.indicator_of_mem (s := Set.Iic ((k.val : ℝ) / ((n + 1 : ℕ) : ℝ))) hle]
    · rw [Set.indicator_of_notMem (s := Set.Ioc 0 ((k.val : ℝ) / ((n + 1 : ℕ) : ℝ)))
          (fun h ↦ hle h.2),
        Set.indicator_of_notMem (s := Set.Iic ((k.val : ℝ) / ((n + 1 : ℕ) : ℝ))) hle]
  rw [hsum]
  have hN : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hsq : (0 : ℝ) < √((n + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hN
  field_simp [hN.ne', hsq.ne']
  rw [Real.sq_sqrt hN.le]

private lemma empiricalBridgePath_approx_bound {n : ℕ} {u : Fin (n + 1) → ℝ}
    (hu : ∀ i, 0 < u i) (t : unitInterval) :
    |√((n + 1 : ℕ) : ℝ) * (Ch07.finiteEmpiricalCDF u (t : ℝ) - (t : ℝ)) -
        empiricalBridgePath u t| ≤
      2 * empiricalBridgeGridMaxStep u + 1 / √((n + 1 : ℕ) : ℝ) := by
  let k := cellIdx n t
  have ht_lo : (k.val : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ (t : ℝ) := cellIdx_le n t
  have ht_hi : (t : ℝ) ≤ ((k.val + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) := le_cellIdx_succ n t
  have hN : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hsqN : (0 : ℝ) < √((n + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hN
  have hcell := empiricalBridgePath_cell u k ht_lo ht_hi
  let α : ℝ := ((n + 1 : ℕ) : ℝ) * (t : ℝ) - (k.val : ℝ)
  have hα0 : 0 ≤ α := by
    dsimp only [α]
    have := (div_le_iff₀ hN).mp ht_lo
    linarith
  have hα1 : α ≤ 1 := by
    dsimp only [α]
    have ht_hi' : (t : ℝ) ≤ ((k.val : ℝ) + 1) / ((n + 1 : ℕ) : ℝ) := by
      simpa [Nat.cast_add, Nat.cast_one] using ht_hi
    have := (le_div_iff₀ hN).mp ht_hi'
    linarith
  have hpath_diff :
      |empiricalBridgePath u t - empiricalBridgeGrid u k.castSucc| ≤
        |empiricalBridgeGrid u k.succ - empiricalBridgeGrid u k.castSucc| := by
    have hrew : empiricalBridgePath u t - empiricalBridgeGrid u k.castSucc =
        α * (empiricalBridgeGrid u k.succ - empiricalBridgeGrid u k.castSucc) := by
      rw [hcell]
      ring
    rw [hrew, abs_mul, abs_of_nonneg hα0]
    exact mul_le_of_le_one_left (abs_nonneg _) hα1
  have hF_lo : Ch07.finiteEmpiricalCDF u ((k.val : ℝ) / ((n + 1 : ℕ) : ℝ)) ≤
      Ch07.finiteEmpiricalCDF u (t : ℝ) :=
    (ProbabilityTheory.cdf _).mono ht_lo
  have hF_hi : Ch07.finiteEmpiricalCDF u (t : ℝ) ≤
      Ch07.finiteEmpiricalCDF u (((k.val + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) :=
    (ProbabilityTheory.cdf _).mono ht_hi
  have hstep_t : (t : ℝ) - (k.val : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ 1 / ((n + 1 : ℕ) : ℝ) := by
    have ht_hi' : (t : ℝ) ≤ ((k.val : ℝ) + 1) / ((n + 1 : ℕ) : ℝ) := by
      simpa [Nat.cast_add, Nat.cast_one] using ht_hi
    linarith [add_div (k.val : ℝ) 1 ((n + 1 : ℕ) : ℝ)]
  have hgrid_eq :
      √((n + 1 : ℕ) : ℝ) *
          (Ch07.finiteEmpiricalCDF u (((k.val + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) -
            Ch07.finiteEmpiricalCDF u ((k.val : ℝ) / ((n + 1 : ℕ) : ℝ))) =
        (empiricalBridgeGrid u k.succ - empiricalBridgeGrid u k.castSucc) +
          1 / √((n + 1 : ℕ) : ℝ) := by
    rw [empiricalBridgeGrid_eq_of_pos hu k.succ, empiricalBridgeGrid_eq_of_pos hu k.castSucc]
    dsimp only [Fin.val_succ, Fin.val_castSucc]
    have hmul : √((n + 1 : ℕ) : ℝ) * (1 / ((n + 1 : ℕ) : ℝ)) = 1 / √((n + 1 : ℕ) : ℝ) := by
      field_simp [hN.ne', hsqN.ne']
      exact Real.sq_sqrt hN.le
    have hdiff_x : (((k.val + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) -
        ((k.val : ℝ) / ((n + 1 : ℕ) : ℝ)) = 1 / ((n + 1 : ℕ) : ℝ) := by
      push_cast
      ring
    calc √((n + 1 : ℕ) : ℝ) *
            (Ch07.finiteEmpiricalCDF u (((k.val + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) -
              Ch07.finiteEmpiricalCDF u ((k.val : ℝ) / ((n + 1 : ℕ) : ℝ)))
        = √((n + 1 : ℕ) : ℝ) *
            (Ch07.finiteEmpiricalCDF u (((k.val + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) -
              ((k.val + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) -
          √((n + 1 : ℕ) : ℝ) *
            (Ch07.finiteEmpiricalCDF u ((k.val : ℝ) / ((n + 1 : ℕ) : ℝ)) -
              (k.val : ℝ) / ((n + 1 : ℕ) : ℝ)) +
          √((n + 1 : ℕ) : ℝ) *
            ((((k.val + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) -
              (k.val : ℝ) / ((n + 1 : ℕ) : ℝ)) := by ring
      _ = _ := by rw [hdiff_x, hmul]
  have hG_sub :
      √((n + 1 : ℕ) : ℝ) * (Ch07.finiteEmpiricalCDF u (t : ℝ) - (t : ℝ)) -
          empiricalBridgeGrid u k.castSucc =
        √((n + 1 : ℕ) : ℝ) * (Ch07.finiteEmpiricalCDF u (t : ℝ) -
            Ch07.finiteEmpiricalCDF u ((k.val : ℝ) / ((n + 1 : ℕ) : ℝ))) -
          √((n + 1 : ℕ) : ℝ) * ((t : ℝ) - (k.val : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
    rw [empiricalBridgeGrid_eq_of_pos hu k.castSucc]
    dsimp only [Fin.val_castSucc]
    ring
  have hterm1_nn : 0 ≤ √((n + 1 : ℕ) : ℝ) * (Ch07.finiteEmpiricalCDF u (t : ℝ) -
      Ch07.finiteEmpiricalCDF u ((k.val : ℝ) / ((n + 1 : ℕ) : ℝ))) :=
    mul_nonneg hsqN.le (sub_nonneg.mpr hF_lo)
  have hterm1_le : √((n + 1 : ℕ) : ℝ) * (Ch07.finiteEmpiricalCDF u (t : ℝ) -
      Ch07.finiteEmpiricalCDF u ((k.val : ℝ) / ((n + 1 : ℕ) : ℝ))) ≤
      (empiricalBridgeGrid u k.succ - empiricalBridgeGrid u k.castSucc) +
        1 / √((n + 1 : ℕ) : ℝ) := by
    rw [← hgrid_eq]
    gcongr
  have hterm2_nn : 0 ≤ √((n + 1 : ℕ) : ℝ) * ((t : ℝ) - (k.val : ℝ) / ((n + 1 : ℕ) : ℝ)) :=
    mul_nonneg hsqN.le (sub_nonneg.mpr ht_lo)
  have hterm2_le : √((n + 1 : ℕ) : ℝ) * ((t : ℝ) - (k.val : ℝ) / ((n + 1 : ℕ) : ℝ)) ≤
      1 / √((n + 1 : ℕ) : ℝ) := by
    calc √((n + 1 : ℕ) : ℝ) * ((t : ℝ) - (k.val : ℝ) / ((n + 1 : ℕ) : ℝ))
        ≤ √((n + 1 : ℕ) : ℝ) * (1 / ((n + 1 : ℕ) : ℝ)) := by gcongr
      _ = 1 / √((n + 1 : ℕ) : ℝ) := by
          field_simp [hN.ne', hsqN.ne']
          exact Real.sq_sqrt hN.le
  have hG_abs :
      |√((n + 1 : ℕ) : ℝ) * (Ch07.finiteEmpiricalCDF u (t : ℝ) - (t : ℝ)) -
          empiricalBridgeGrid u k.castSucc| ≤
        |empiricalBridgeGrid u k.succ - empiricalBridgeGrid u k.castSucc| +
          1 / √((n + 1 : ℕ) : ℝ) := by
    rw [hG_sub, abs_le]
    constructor
    · linarith [abs_nonneg (empiricalBridgeGrid u k.succ - empiricalBridgeGrid u k.castSucc)]
    · linarith [le_abs_self (empiricalBridgeGrid u k.succ - empiricalBridgeGrid u k.castSucc)]
  have hstep_le :
      |empiricalBridgeGrid u k.succ - empiricalBridgeGrid u k.castSucc| ≤
        empiricalBridgeGridMaxStep u :=
    Finset.le_sup'
      (f := fun j : Fin (n + 1) ↦ |empiricalBridgeGrid u j.succ - empiricalBridgeGrid u j.castSucc|)
      (Finset.mem_univ k)
  calc |√((n + 1 : ℕ) : ℝ) * (Ch07.finiteEmpiricalCDF u (t : ℝ) - (t : ℝ)) -
          empiricalBridgePath u t|
      ≤ |√((n + 1 : ℕ) : ℝ) * (Ch07.finiteEmpiricalCDF u (t : ℝ) - (t : ℝ)) -
            empiricalBridgeGrid u k.castSucc| +
          |empiricalBridgeGrid u k.castSucc - empiricalBridgePath u t| := abs_sub_le _ _ _
    _ = |√((n + 1 : ℕ) : ℝ) * (Ch07.finiteEmpiricalCDF u (t : ℝ) - (t : ℝ)) -
            empiricalBridgeGrid u k.castSucc| +
          |empiricalBridgePath u t - empiricalBridgeGrid u k.castSucc| := by
        nth_rw 2 [abs_sub_comm]
    _ ≤ (|empiricalBridgeGrid u k.succ - empiricalBridgeGrid u k.castSucc| +
            1 / √((n + 1 : ℕ) : ℝ)) +
          |empiricalBridgeGrid u k.succ - empiricalBridgeGrid u k.castSucc| :=
        add_le_add hG_abs hpath_diff
    _ ≤ 2 * empiricalBridgeGridMaxStep u + 1 / √((n + 1 : ℕ) : ℝ) := by linarith

private lemma abs_iSup_abs_sub_iSup_abs_le {ι : Type*} [Nonempty ι] {f g : ι → ℝ}
    (hf : BddAbove (Set.range fun t ↦ |f t|)) (hg : BddAbove (Set.range fun t ↦ |g t|))
    {M : ℝ} (hfg : ∀ t, |f t - g t| ≤ M) :
    |(⨆ t, |f t|) - (⨆ t, |g t|)| ≤ M := by
  rw [abs_le]
  constructor
  · rw [neg_le_sub_iff_le_add]
    refine ciSup_le fun t ↦ ?_
    have hsub := abs_sub_le (g t) (f t) 0
    simp only [sub_zero] at hsub
    rw [abs_sub_comm] at hsub
    have hsup := le_ciSup hf t
    linarith [hfg t]
  · rw [sub_le_iff_le_add]
    refine ciSup_le fun t ↦ ?_
    have hsub := abs_sub_le (f t) (g t) 0
    simp only [sub_zero] at hsub
    have hsup := le_ciSup hg t
    linarith [hfg t]

private lemma finiteEmpiricalCDF_eq_zero_of_lt {n : ℕ} {u : Fin (n + 1) → ℝ}
    (hu : ∀ i, 0 ≤ u i) {x : ℝ} (hx : x < 0) :
    Ch07.finiteEmpiricalCDF u x = 0 := by
  rw [Ch07.finiteEmpiricalCDF_apply]
  have hsum : ∑ i : Fin (n + 1), (Set.Iic x).indicator (1 : ℝ → ℝ) (u i) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    exact Set.indicator_of_notMem (by simp only [Set.mem_Iic, not_le]; linarith [hu i]) _
  rw [hsum, mul_zero]

private lemma finiteEmpiricalCDF_eq_one_of_ge {n : ℕ} {u : Fin (n + 1) → ℝ}
    (hu : ∀ i, u i ≤ 1) {x : ℝ} (hx : 1 ≤ x) :
    Ch07.finiteEmpiricalCDF u x = 1 := by
  rw [Ch07.finiteEmpiricalCDF_apply, Fintype.card_fin]
  have hsum : ∑ i : Fin (n + 1), (Set.Iic x).indicator (1 : ℝ → ℝ) (u i) = ((n + 1 : ℕ) : ℝ) := by
    have hmem : ∀ i : Fin (n + 1), (Set.Iic x).indicator (1 : ℝ → ℝ) (u i) = 1 := fun i ↦ by
      rw [Set.indicator_of_mem ((hu i).trans hx), Pi.one_apply]
    simp [hmem]
  rw [hsum]
  have hpos : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hpos]

private lemma ksOneSampleScaled_uniform_eq_iSup {n : ℕ} {u : Fin (n + 1) → ℝ}
    (hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1) :
    ksOneSampleScaled u (volume.restrict (Set.Icc (0 : ℝ) 1)) =
      ⨆ t : unitInterval,
        |√((n + 1 : ℕ) : ℝ) * (Ch07.finiteEmpiricalCDF u (t : ℝ) - (t : ℝ))| := by
  have hsq : 0 ≤ √((n + 1 : ℕ) : ℝ) := Real.sqrt_nonneg _
  have hbdd : BddAbove (Set.range fun t : unitInterval ↦
      |√((n + 1 : ℕ) : ℝ) * (Ch07.finiteEmpiricalCDF u (t : ℝ) - (t : ℝ))|) := by
    refine ⟨√((n + 1 : ℕ) : ℝ), ?_⟩
    rintro _ ⟨t, rfl⟩
    dsimp only
    rw [abs_mul, abs_of_nonneg hsq]
    have hle : |Ch07.finiteEmpiricalCDF u (t : ℝ) - (t : ℝ)| ≤ 1 := by
      nth_rw 2 [← cdf_uniform_unitInterval t]
      exact ProbabilityTheory.abs_cdf_sub_cdf_le_one _ _ _
    exact mul_le_of_le_one_right hsq hle
  have hsq_eq : √((n + 1 : ℝ)) = √((n + 1 : ℕ) : ℝ) := by push_cast; rfl
  have hsq_pos : 0 < √((n + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
  apply le_antisymm
  · rw [ksOneSampleScaled, hsq_eq, ← le_div_iff₀' hsq_pos]
    refine ProbabilityTheory.kolmogorovDist_le fun x ↦ ?_
    rw [le_div_iff₀' hsq_pos]
    change √((n + 1 : ℕ) : ℝ) *
      |Ch07.finiteEmpiricalCDF u x -
        ProbabilityTheory.cdf (volume.restrict (Set.Icc (0 : ℝ) 1)) x| ≤ _
    by_cases hx0 : x < 0
    · rw [finiteEmpiricalCDF_eq_zero_of_lt (fun i ↦ (hu i).1) hx0, cdf_uniform_eq]
      split_ifs
      rw [sub_self, abs_zero, mul_zero]
      exact (abs_nonneg _).trans (le_ciSup hbdd 0)
    · by_cases hx1 : x ≤ 1
      · let t : unitInterval := ⟨x, not_lt.mp hx0, hx1⟩
        have heq : √((n + 1 : ℕ) : ℝ) *
            |Ch07.finiteEmpiricalCDF u x -
              ProbabilityTheory.cdf (volume.restrict (Set.Icc (0 : ℝ) 1)) x| =
            |√((n + 1 : ℕ) : ℝ) * (Ch07.finiteEmpiricalCDF u (t : ℝ) - (t : ℝ))| := by
          rw [abs_mul, abs_of_nonneg hsq]
          nth_rw 2 [← cdf_uniform_unitInterval t]
        rw [heq]
        exact le_ciSup hbdd t
      · have hx1' : 1 ≤ x := (not_le.mp hx1).le
        rw [finiteEmpiricalCDF_eq_one_of_ge (fun i ↦ (hu i).2) hx1', cdf_uniform_eq]
        split_ifs
        rw [sub_self, abs_zero, mul_zero]
        exact (abs_nonneg _).trans (le_ciSup hbdd 0)
  · refine ciSup_le fun t ↦ ?_
    rw [ksOneSampleScaled, hsq_eq, abs_mul, abs_of_nonneg hsq]
    nth_rw 2 [← cdf_uniform_unitInterval t]
    exact mul_le_mul_of_nonneg_left
      (ProbabilityTheory.abs_cdf_sub_cdf_le_kolmogorovDist _ _ (t : ℝ)) hsq

private lemma ksOneSampleScaled_uniform_sub_norm_le {n : ℕ} {u : Fin (n + 1) → ℝ}
    (hu : ∀ i, u i ∈ Set.Ioc (0 : ℝ) 1) :
    |ksOneSampleScaled u (volume.restrict (Set.Icc (0 : ℝ) 1)) -
        brownianBridgeSup (empiricalBridgePath u)| ≤
      2 * empiricalBridgeGridMaxStep u + 1 / √((n + 1 : ℕ) : ℝ) := by
  have hsq : 0 ≤ √((n + 1 : ℕ) : ℝ) := Real.sqrt_nonneg _
  rw [ksOneSampleScaled_uniform_eq_iSup (fun i ↦ ⟨(hu i).1.le, (hu i).2⟩),
    brownianBridgeSup, ContinuousMap.norm_eq_iSup_norm]
  simp_rw [Real.norm_eq_abs]
  have hbdd1 : BddAbove (Set.range fun t : unitInterval ↦
      |√((n + 1 : ℕ) : ℝ) * (Ch07.finiteEmpiricalCDF u (t : ℝ) - (t : ℝ))|) := by
    refine ⟨√((n + 1 : ℕ) : ℝ), ?_⟩
    rintro _ ⟨t, rfl⟩
    dsimp only
    rw [abs_mul, abs_of_nonneg hsq]
    nth_rw 2 [← cdf_uniform_unitInterval t]
    exact mul_le_of_le_one_right hsq (ProbabilityTheory.abs_cdf_sub_cdf_le_one _ _ _)
  have hbdd2 : BddAbove (Set.range fun t : unitInterval ↦ |empiricalBridgePath u t|) := by
    refine ⟨‖empiricalBridgePath u‖, ?_⟩
    rintro _ ⟨t, rfl⟩
    simpa [Real.norm_eq_abs] using (empiricalBridgePath u).norm_coe_le_norm t
  exact abs_iSup_abs_sub_iSup_abs_le hbdd1 hbdd2
    (empiricalBridgePath_approx_bound (fun i ↦ (hu i).1))

private lemma measurable_empiricalBridgeGrid {n : ℕ} (k : Fin (n + 2)) :
    Measurable fun u : Fin (n + 1) → ℝ ↦ empiricalBridgeGrid u k := by
  unfold empiricalBridgeGrid
  exact measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
    ((measurable_const.indicator measurableSet_Ioc).comp (measurable_pi_apply i)).sub
      measurable_const)

private lemma tendstoInMeasure_empiricalBridgeErr {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {U : ℕ → Ω → ℝ}
    (hind : iIndepFun U μ)
    (hU : ∀ i, HasLaw (U i) (volume.restrict (Set.Icc (0 : ℝ) 1)) μ) :
    TendstoInMeasure μ (fun n ω ↦
      2 * empiricalBridgeGridMaxStep (fun i : Fin (n + 1) ↦ U i.val ω) +
        1 / √((n + 1 : ℕ) : ℝ)) atTop 0 := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have hinv_tends : Tendsto (fun n : ℕ ↦ 1 / √((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    have hnat : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    have hsq : Tendsto (fun n : ℕ ↦ √((n + 1 : ℕ) : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp hnat
    simp_rw [one_div]
    exact tendsto_inv_atTop_zero.comp hsq
  have hev : ∀ᶠ n : ℕ in atTop, 1 / √((n + 1 : ℕ) : ℝ) < ε / 2 :=
    hinv_tends.eventually (gt_mem_nhds (half_pos hε))
  have hrate : Tendsto (fun n : ℕ ↦
      ENNReal.ofReal ((4 / (ε / 4) ^ 4) / ((n + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
    have hnat : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    have hreal : Tendsto (fun n : ℕ ↦ (4 / (ε / 4) ^ 4) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
      simp_rw [div_eq_mul_inv]
      have hmul : Tendsto (fun n : ℕ ↦ 4 * ((ε * 4⁻¹) ^ 4)⁻¹ * (((n + 1 : ℕ) : ℝ)⁻¹))
          atTop (𝓝 (4 * ((ε * 4⁻¹) ^ 4)⁻¹ * 0)) :=
        tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hnat)
      simpa using hmul
    exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal).trans (by simp)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrate
    (Filter.Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [hev] with n hn
  have hsub : {ω | ε ≤ ‖(2 * empiricalBridgeGridMaxStep (fun i : Fin (n + 1) ↦ U i.val ω) +
        1 / √((n + 1 : ℕ) : ℝ)) - (0 : Ω → ℝ) ω‖} ⊆
      ⋃ k : Fin (n + 1), {ω | ε / 4 ≤
        |empiricalBridgeGrid (fun i : Fin (n + 1) ↦ U i.val ω) k.succ -
          empiricalBridgeGrid (fun i : Fin (n + 1) ↦ U i.val ω) k.castSucc|} := by
    intro ω hω
    have h1_nn : 0 ≤ 1 / √((n + 1 : ℕ) : ℝ) := by positivity
    have hm_nn := empiricalBridgeGridMaxStep_nonneg (fun i : Fin (n + 1) ↦ U i.val ω)
    dsimp only [Set.mem_ofPred_eq, Pi.zero_apply] at hω
    rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg (by linarith)] at hω
    have hgt : ε / 4 < empiricalBridgeGridMaxStep (fun i : Fin (n + 1) ↦ U i.val ω) := by linarith
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun k : Fin (n + 1) ↦ |empiricalBridgeGrid (fun i : Fin (n + 1) ↦ U i.val ω) k.succ -
        empiricalBridgeGrid (fun i : Fin (n + 1) ↦ U i.val ω) k.castSucc|)
    exact Set.mem_iUnion.mpr ⟨k, Set.mem_ofPred_eq.mpr (by rw [← hk]; exact hgt.le)⟩
  have hU_aem : AEMeasurable (fun ω (i : Fin (n + 1)) ↦ U i.val ω) μ :=
    AEMeasurable.of_eval fun i ↦ (hU i.val).aemeasurable
  have hterm : ∀ k : Fin (n + 1),
      μ {ω | ε / 4 ≤ |empiricalBridgeGrid (fun i : Fin (n + 1) ↦ U i.val ω) k.succ -
          empiricalBridgeGrid (fun i : Fin (n + 1) ↦ U i.val ω) k.castSucc|} ≤
        ENNReal.ofReal ((4 / ((n + 1 : ℕ) : ℝ) ^ 2) / (ε / 4) ^ 4) := by
    intro k
    let g : Ω → ℝ := fun ω ↦
      (empiricalBridgeGrid (fun i : Fin (n + 1) ↦ U i.val ω) k.succ -
        empiricalBridgeGrid (fun i : Fin (n + 1) ↦ U i.val ω) k.castSucc) ^ 4
    have hg_aem : AEMeasurable g μ :=
      ((((measurable_empiricalBridgeGrid k.succ).sub
        (measurable_empiricalBridgeGrid k.castSucc)).pow_const 4).comp_aemeasurable hU_aem)
    have hg_int : Integrable g μ := by
      have hbd : ∀ ω, ‖g ω‖ ≤ (2 * ((n + 1 : ℕ) : ℝ)) ^ 4 := fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have hbd1 : ∀ m : Fin (n + 2),
            |empiricalBridgeGrid (fun i : Fin (n + 1) ↦ U i.val ω) m| ≤ ((n + 1 : ℕ) : ℝ) := by
          intro m
          dsimp only [empiricalBridgeGrid]
          rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
          have hm0 : 0 ≤ (m.val : ℝ) / ((n + 1 : ℕ) : ℝ) := by positivity
          have hm1 : (m.val : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ 1 :=
            div_le_one_of_le₀ (by exact_mod_cast Nat.le_of_lt_succ m.isLt) (by positivity)
          have hterm_bd : ∀ i : Fin (n + 1),
              |(Set.Ioc (0 : ℝ) ((m.val : ℝ) / ((n + 1 : ℕ) : ℝ))).indicator
                  (1 : ℝ → ℝ) (U i.val ω) - (m.val : ℝ) / ((n + 1 : ℕ) : ℝ)| ≤ 1 := fun i ↦ by
            by_cases hmem : U i.val ω ∈ Set.Ioc (0 : ℝ) ((m.val : ℝ) / ((n + 1 : ℕ) : ℝ))
            · rw [Set.indicator_of_mem hmem, Pi.one_apply, abs_le]
              constructor <;> linarith
            · rw [Set.indicator_of_notMem hmem, zero_sub, abs_neg, abs_of_nonneg hm0]
              exact hm1
          have hsum_bd :
              |∑ i : Fin (n + 1), ((Set.Ioc (0 : ℝ) ((m.val : ℝ) / ((n + 1 : ℕ) : ℝ))).indicator
                  (1 : ℝ → ℝ) (U i.val ω) - (m.val : ℝ) / ((n + 1 : ℕ) : ℝ))| ≤
                ((n + 1 : ℕ) : ℝ) :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              ((Finset.sum_le_sum fun i _ ↦ hterm_bd i).trans (by simp))
          have hinv_le : (√((n + 1 : ℕ) : ℝ))⁻¹ ≤ 1 := by
            have h1 : (1 : ℝ) ≤ √((n + 1 : ℕ) : ℝ) := by
              rw [← Real.sqrt_one]
              exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.succ_pos n)
            exact inv_le_one_of_one_le₀ h1
          calc (√((n + 1 : ℕ) : ℝ))⁻¹ * _
              ≤ 1 * ((n + 1 : ℕ) : ℝ) :=
                mul_le_mul hinv_le hsum_bd (abs_nonneg _) zero_le_one
            _ = ((n + 1 : ℕ) : ℝ) := one_mul _
        have hd : |empiricalBridgeGrid (fun i : Fin (n + 1) ↦ U i.val ω) k.succ -
            empiricalBridgeGrid (fun i : Fin (n + 1) ↦ U i.val ω) k.castSucc| ≤
            2 * ((n + 1 : ℕ) : ℝ) :=
          (abs_sub _ _).trans (by linarith [hbd1 k.succ, hbd1 k.castSucc])
        have h4 : g ω = |empiricalBridgeGrid (fun i : Fin (n + 1) ↦ U i.val ω) k.succ -
            empiricalBridgeGrid (fun i : Fin (n + 1) ↦ U i.val ω) k.castSucc| ^ 4 := by
          dsimp only [g]
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
        rw [h4]
        exact pow_le_pow_left₀ (abs_nonneg _) hd 4
      exact Integrable.of_bound hg_aem.aestronglyMeasurable _ (Filter.Eventually.of_forall hbd)
    have hmoment : ∫ ω, g ω ∂μ ≤ 4 / ((n + 1 : ℕ) : ℝ) ^ 2 := by
      have hgm := grid_diff_fourth_moment_le hind hU n k.castSucc k.succ
      have hdist : dist (gridPt n k.castSucc) (gridPt n k.succ) = 1 / ((n + 1 : ℕ) : ℝ) := by
        rw [Subtype.dist_eq, Real.dist_eq]
        dsimp only [gridPt, Fin.val_castSucc, Fin.val_succ]
        push_cast
        rw [show ((k.val : ℝ) / ((n : ℝ) + 1) - ((k.val : ℝ) + 1) / ((n : ℝ) + 1)) =
            -(1 / ((n : ℝ) + 1)) by ring, abs_neg, abs_of_nonneg (by positivity)]
      rw [hdist, one_div, inv_pow, ← div_eq_mul_inv] at hgm
      exact hgm
    have hsub_k : {ω | ε / 4 ≤ |empiricalBridgeGrid (fun i : Fin (n + 1) ↦ U i.val ω) k.succ -
          empiricalBridgeGrid (fun i : Fin (n + 1) ↦ U i.val ω) k.castSucc|} ⊆
        {ω | ENNReal.ofReal ((ε / 4) ^ 4) ≤ ENNReal.ofReal (g ω)} := by
      intro ω hω
      rw [Set.mem_ofPred_eq] at hω ⊢
      refine ENNReal.ofReal_le_ofReal ?_
      have heq : g ω = |empiricalBridgeGrid (fun i : Fin (n + 1) ↦ U i.val ω) k.succ -
          empiricalBridgeGrid (fun i : Fin (n + 1) ↦ U i.val ω) k.castSucc| ^ 4 := by
        dsimp only [g]
        rw [← abs_pow, abs_of_nonneg (by positivity)]
      rw [heq]
      exact pow_le_pow_left₀ (by positivity) hω 4
    have hpos4 : (0 : ℝ≥0∞) < ENNReal.ofReal ((ε / 4) ^ 4) :=
      ENNReal.ofReal_pos.mpr (by positivity)
    calc μ {ω | ε / 4 ≤ |empiricalBridgeGrid (fun i : Fin (n + 1) ↦ U i.val ω) k.succ -
            empiricalBridgeGrid (fun i : Fin (n + 1) ↦ U i.val ω) k.castSucc|}
        ≤ μ {ω | ENNReal.ofReal ((ε / 4) ^ 4) ≤ ENNReal.ofReal (g ω)} := measure_mono hsub_k
      _ ≤ (∫⁻ ω, ENNReal.ofReal (g ω) ∂μ) / ENNReal.ofReal ((ε / 4) ^ 4) := by
          rw [ENNReal.le_div_iff_mul_le (Or.inl hpos4.ne') (Or.inl ENNReal.ofReal_ne_top),
            mul_comm]
          exact mul_meas_ge_le_lintegral₀ hg_aem.ennreal_ofReal _
      _ = ENNReal.ofReal (∫ ω, g ω ∂μ) / ENNReal.ofReal ((ε / 4) ^ 4) := by
          rw [ofReal_integral_eq_lintegral_ofReal hg_int
            (Filter.Eventually.of_forall fun _ ↦ by positivity)]
      _ ≤ ENNReal.ofReal (4 / ((n + 1 : ℕ) : ℝ) ^ 2) / ENNReal.ofReal ((ε / 4) ^ 4) := by gcongr
      _ = ENNReal.ofReal ((4 / ((n + 1 : ℕ) : ℝ) ^ 2) / (ε / 4) ^ 4) := by
          rw [← ENNReal.ofReal_div_of_pos (by positivity)]
  calc μ {ω | ε ≤ ‖(2 * empiricalBridgeGridMaxStep (fun i : Fin (n + 1) ↦ U i.val ω) +
          1 / √((n + 1 : ℕ) : ℝ)) - (0 : Ω → ℝ) ω‖}
      ≤ μ (⋃ k : Fin (n + 1), {ω | ε / 4 ≤
          |empiricalBridgeGrid (fun i : Fin (n + 1) ↦ U i.val ω) k.succ -
            empiricalBridgeGrid (fun i : Fin (n + 1) ↦ U i.val ω) k.castSucc|}) :=
        measure_mono hsub
    _ ≤ ∑ k : Fin (n + 1), μ {ω | ε / 4 ≤
          |empiricalBridgeGrid (fun i : Fin (n + 1) ↦ U i.val ω) k.succ -
            empiricalBridgeGrid (fun i : Fin (n + 1) ↦ U i.val ω) k.castSucc|} :=
        measure_iUnion_fintype_le _ _
    _ ≤ ∑ _k : Fin (n + 1), ENNReal.ofReal ((4 / ((n + 1 : ℕ) : ℝ) ^ 2) / (ε / 4) ^ 4) :=
        Finset.sum_le_sum fun k _ ↦ hterm k
    _ = ((n + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((4 / ((n + 1 : ℕ) : ℝ) ^ 2) / (ε / 4) ^ 4) := by
        simp
    _ = ENNReal.ofReal ((4 / (ε / 4) ^ 4) / ((n + 1 : ℕ) : ℝ)) := by
        rw [← ENNReal.ofReal_natCast (n + 1), ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1
        have hN : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hN]

private lemma ae_mem_Ioc_of_hasLaw_uniform {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {U : Ω → ℝ}
    (hU : HasLaw U (volume.restrict (Set.Icc (0 : ℝ) 1)) μ) :
    ∀ᵐ ω ∂μ, U ω ∈ Set.Ioc (0 : ℝ) 1 := by
  have h0 : μ (U ⁻¹' (Set.Ioc (0 : ℝ) 1)ᶜ) = 0 := by
    rw [← Measure.map_apply_of_aemeasurable hU.aemeasurable measurableSet_Ioc.compl, hU.map_eq,
      Measure.restrict_apply measurableSet_Ioc.compl]
    have hinter : (Set.Ioc (0 : ℝ) 1)ᶜ ∩ Set.Icc (0 : ℝ) 1 = {0} := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_Ioc, Set.mem_Icc,
        Set.mem_singleton_iff, not_and]
      constructor
      · rintro ⟨h1, h0x, hx1⟩
        exact le_antisymm (not_lt.mp fun hlt ↦ (h1 hlt) hx1) h0x
      · rintro rfl
        exact ⟨fun h ↦ absurd h (lt_irrefl _), le_rfl, zero_le_one⟩
    rw [hinter, Real.volume_singleton]
  exact ae_iff.mpr h0

private lemma tendstoInMeasure_ksOneSampleScaled_sub_norm {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {U : ℕ → Ω → ℝ}
    (hind : iIndepFun U μ)
    (hU : ∀ i, HasLaw (U i) (volume.restrict (Set.Icc (0 : ℝ) 1)) μ) :
    TendstoInMeasure μ (fun n ω ↦
      ksOneSampleScaled (fun i : Fin (n + 1) ↦ U i.val ω) (volume.restrict (Set.Icc (0 : ℝ) 1)) -
        brownianBridgeSup (empiricalBridgePath (fun i : Fin (n + 1) ↦ U i.val ω))) atTop 0 := by
  have herr := tendstoInMeasure_iff_norm.mp (tendstoInMeasure_empiricalBridgeErr hind hU)
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (herr ε hε)
    (Filter.Eventually.of_forall fun _ ↦ bot_le)
    (Filter.Eventually.of_forall fun n ↦ ?_)
  have hae : ∀ᵐ ω ∂μ, ∀ i : Fin (n + 1), U i.val ω ∈ Set.Ioc (0 : ℝ) 1 :=
    ae_all_iff.mpr fun i ↦ ae_mem_Ioc_of_hasLaw_uniform (hU i.val)
  calc μ {ω | ε ≤ ‖ksOneSampleScaled (fun i : Fin (n + 1) ↦ U i.val ω)
            (volume.restrict (Set.Icc (0 : ℝ) 1)) -
            brownianBridgeSup (empiricalBridgePath (fun i : Fin (n + 1) ↦ U i.val ω)) -
            (0 : Ω → ℝ) ω‖}
      ≤ μ {ω | ε ≤ ‖(2 * empiricalBridgeGridMaxStep (fun i : Fin (n + 1) ↦ U i.val ω) +
          1 / √((n + 1 : ℕ) : ℝ)) - (0 : Ω → ℝ) ω‖} := by
        refine measure_mono_ae ?_
        filter_upwards [hae] with ω hω hε_le
        have h1_nn : 0 ≤ 1 / √((n + 1 : ℕ) : ℝ) := by positivity
        have hm_nn : 0 ≤ empiricalBridgeGridMaxStep (fun i : Fin (n + 1) ↦ U i.val ω) :=
          empiricalBridgeGridMaxStep_nonneg (fun i : Fin (n + 1) ↦ U i.val ω)
        dsimp only [Set.mem_ofPred_eq, Pi.zero_apply] at hε_le ⊢
        rw [sub_zero, Real.norm_eq_abs] at hε_le ⊢
        rw [abs_of_nonneg (by linarith)]
        exact hε_le.trans (ksOneSampleScaled_uniform_sub_norm_le hω)

private lemma tendstoInMeasure_eval_empiricalBridgePath_sub {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {U : ℕ → Ω → ℝ}
    (hind : iIndepFun U μ)
    (hU : ∀ i, HasLaw (U i) (volume.restrict (Set.Icc (0 : ℝ) 1)) μ)
    {m : ℕ} (s : Fin m → unitInterval) :
    TendstoInMeasure μ (fun n ω ↦
      (WithLp.toLp 2 fun j : Fin m ↦
          empiricalBridgePath (fun i : Fin (n + 1) ↦ U i.val ω) (s j)) -
        (WithLp.toLp 2 fun j : Fin m ↦
          √((n + 1 : ℕ) : ℝ) *
            (Ch07.finiteEmpiricalCDF (fun i : Fin (n + 1) ↦ U i.val ω) (s j : ℝ) - (s j : ℝ))))
      atTop 0 := by
  have herr := tendstoInMeasure_iff_norm.mp (tendstoInMeasure_empiricalBridgeErr hind hU)
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  by_cases hm : m = 0
  · subst hm
    have hemp : ∀ n : ℕ, {ω | ε ≤ ‖(WithLp.toLp 2 fun j : Fin 0 ↦
          empiricalBridgePath (fun i : Fin (n + 1) ↦ U i.val ω) (s j)) -
        (WithLp.toLp 2 fun j : Fin 0 ↦
          √((n + 1 : ℕ) : ℝ) *
            (Ch07.finiteEmpiricalCDF (fun i : Fin (n + 1) ↦ U i.val ω) (s j : ℝ) - (s j : ℝ))) -
        (0 : Ω → EuclideanSpace ℝ (Fin 0)) ω‖} = ∅ := fun n ↦ by
      ext ω
      simp only [Set.mem_ofPred_eq, Pi.zero_apply, sub_zero, Set.mem_empty_iff_false, iff_false,
        not_le]
      rw [show (WithLp.toLp 2 fun j : Fin 0 ↦
            empiricalBridgePath (fun i : Fin (n + 1) ↦ U i.val ω) (s j)) -
          (WithLp.toLp 2 fun j : Fin 0 ↦
            √((n + 1 : ℕ) : ℝ) *
              (Ch07.finiteEmpiricalCDF (fun i : Fin (n + 1) ↦ U i.val ω) (s j : ℝ) -
                (s j : ℝ))) = (0 : EuclideanSpace ℝ (Fin 0)) from Subsingleton.elim _ _,
        norm_zero]
      exact hε
    simp_rw [hemp, measure_empty]
    exact tendsto_const_nhds
  · have hm_pos : (0 : ℝ) < √(m : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (herr (ε / √(m : ℝ)) (div_pos hε hm_pos))
      (Filter.Eventually.of_forall fun _ ↦ bot_le)
      (Filter.Eventually.of_forall fun n ↦ ?_)
    have hae : ∀ᵐ ω ∂μ, ∀ i : Fin (n + 1), U i.val ω ∈ Set.Ioc (0 : ℝ) 1 :=
      ae_all_iff.mpr fun i ↦ ae_mem_Ioc_of_hasLaw_uniform (hU i.val)
    refine measure_mono_ae ?_
    filter_upwards [hae] with ω hω hω_le
    dsimp only [Set.mem_ofPred_eq, Pi.zero_apply] at hω_le ⊢
    rw [sub_zero] at hω_le ⊢
    let E : ℝ := 2 * empiricalBridgeGridMaxStep (fun i : Fin (n + 1) ↦ U i.val ω) +
      1 / √((n + 1 : ℕ) : ℝ)
    have hE_nn : 0 ≤ E := by
      dsimp only [E]
      linarith [empiricalBridgeGridMaxStep_nonneg (fun i : Fin (n + 1) ↦ U i.val ω),
        show 0 ≤ 1 / √((n + 1 : ℕ) : ℝ) by positivity]
    have hnorm_le :
        ‖(WithLp.toLp 2 fun j : Fin m ↦
            empiricalBridgePath (fun i : Fin (n + 1) ↦ U i.val ω) (s j)) -
          (WithLp.toLp 2 fun j : Fin m ↦
            √((n + 1 : ℕ) : ℝ) *
              (Ch07.finiteEmpiricalCDF (fun i : Fin (n + 1) ↦ U i.val ω)
                (s j : ℝ) - (s j : ℝ)))‖ ≤ √(m : ℝ) * E := by
      rw [EuclideanSpace.norm_eq]
      calc √(∑ j : Fin m, ‖empiricalBridgePath (fun i : Fin (n + 1) ↦ U i.val ω) (s j) -
              √((n + 1 : ℕ) : ℝ) *
                (Ch07.finiteEmpiricalCDF (fun i : Fin (n + 1) ↦ U i.val ω) (s j : ℝ) -
                  (s j : ℝ))‖ ^ 2)
          ≤ √(∑ _j : Fin m, E ^ 2) := by
            refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ ↦ ?_)
            rw [Real.norm_eq_abs, abs_sub_comm]
            exact pow_le_pow_left₀ (abs_nonneg _)
              (empiricalBridgePath_approx_bound (fun i ↦ (hω i).1) (s j)) 2
        _ = √((m : ℝ) * E ^ 2) := by simp
        _ = √(m : ℝ) * E := by rw [Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_sq hE_nn]
    rw [Real.norm_eq_abs, abs_of_nonneg hE_nn]
    exact (div_le_iff₀' hm_pos).mpr (hω_le.trans hnorm_le)

/-! ### Part B6: Finite-Dimensional CLT & Uniform Empirical Process Donsker Theorem -/

private lemma integral_Iic_indicator_uniform {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {U : Ω → ℝ}
    (hU : HasLaw U (volume.restrict (Set.Icc (0 : ℝ) 1)) μ) (t : unitInterval) :
    ∫ ω, (Set.Iic (t : ℝ)).indicator (1 : ℝ → ℝ) (U ω) ∂μ = (t : ℝ) := by
  have hf : Measurable ((Set.Iic (t : ℝ)).indicator (1 : ℝ → ℝ)) :=
    measurable_const.indicator measurableSet_Iic
  rw [← integral_map hU.aemeasurable hf.aestronglyMeasurable, hU.map_eq,
    integral_indicator measurableSet_Iic]
  simp_rw [Pi.one_apply]
  have hsub : Set.Iic (t : ℝ) ∩ Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) (t : ℝ) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
    constructor
    · rintro ⟨hxt, h0x, _⟩
      exact ⟨h0x, hxt⟩
    · rintro ⟨h0x, hxt⟩
      exact ⟨hxt, h0x, hxt.trans t.property.2⟩
  rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
    Measure.restrict_apply measurableSet_Iic, hsub, Real.volume_Icc, sub_zero,
    ENNReal.toReal_ofReal t.property.1]

private theorem empiricalBridgePath_fidi_tendstoInDistribution {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {U : ℕ → Ω → ℝ}
    (hind : iIndepFun U μ)
    (hU : ∀ i, HasLaw (U i) (volume.restrict (Set.Icc (0 : ℝ) 1)) μ)
    {m : ℕ} (s : Fin m → unitInterval) :
    TendstoInDistribution (fun n ω ↦
        WithLp.toLp 2 fun j : Fin m ↦
          empiricalBridgePath (fun i : Fin (n + 1) ↦ U i.val ω) (s j))
      atTop id (fun _ ↦ μ)
      (multivariateGaussian 0
        (Matrix.of fun j k : Fin m ↦ min (s j : ℝ) (s k : ℝ) - (s j : ℝ) * (s k : ℝ))) := by
  let φ : ℝ → EuclideanSpace ℝ (Fin m) := fun x ↦
    WithLp.toLp 2 fun j : Fin m ↦ (Set.Iic (s j : ℝ)).indicator (1 : ℝ → ℝ) x
  have hφ_meas : Measurable φ :=
    (WithLp.measurable_toLp 2 _).comp
      (measurable_pi_iff.mpr fun j ↦
        (measurable_const.indicator measurableSet_Iic : Measurable fun x : ℝ ↦
          (Set.Iic (s j : ℝ)).indicator (1 : ℝ → ℝ) x))
  let X : ℕ → Ω → EuclideanSpace ℝ (Fin m) := fun i ω ↦ φ (U i ω)
  have hX_aem : ∀ i, AEMeasurable (X i) μ := fun i ↦ hφ_meas.comp_aemeasurable (hU i).aemeasurable
  have hX_ind : iIndepFun X μ := hind.comp (fun _ ↦ φ) (fun _ ↦ hφ_meas)
  have hX_law : ∀ i, Measure.map (X i) μ = Measure.map (X 0) μ := fun i ↦ by
    change Measure.map (φ ∘ U i) μ = Measure.map (φ ∘ U 0) μ
    rw [← AEMeasurable.map_map_of_aemeasurable hφ_meas.aemeasurable (hU i).aemeasurable,
      ← AEMeasurable.map_map_of_aemeasurable hφ_meas.aemeasurable (hU 0).aemeasurable,
      (hU i).map_eq, (hU 0).map_eq]
  have hX_ident : ∀ i, IdentDistrib (X i) (X 0) μ μ :=
    fun i ↦ ⟨hX_aem i, hX_aem 0, hX_law i⟩
  have hX_bd : ∀ ω, ‖X 0 ω‖ ≤ √(m : ℝ) := fun ω ↦ by
    rw [EuclideanSpace.norm_eq]
    calc √(∑ j : Fin m, ‖(Set.Iic (s j : ℝ)).indicator (1 : ℝ → ℝ) (U 0 ω)‖ ^ 2)
        ≤ √(∑ _j : Fin m, (1 : ℝ) ^ 2) := by
          refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ ↦ ?_)
          by_cases h : U 0 ω ∈ Set.Iic (s j : ℝ) <;> simp [h]
      _ = √(m : ℝ) := by simp
  have hX_mem : MemLp (X 0) 2 μ :=
    MemLp.of_bound (hX_aem 0).aestronglyMeasurable (√(m : ℝ)) (Filter.Eventually.of_forall hX_bd)
  have hX_int : Integrable (X 0) μ := hX_mem.integrable (by norm_num)
  have hm0 : ∫ ω, X 0 ω ∂μ = WithLp.toLp 2 fun j : Fin m ↦ (s j : ℝ) := by
    apply PiLp.ext
    intro j
    have hproj := (EuclideanSpace.proj (𝕜 := ℝ) j).integral_comp_comm hX_int
    simpa [X, φ] using hproj.symm.trans (integral_Iic_indicator_uniform (hU 0) (s j))
  have hcov : TauCeti.covMatrix (μ.map (X 0)) =
      Matrix.of fun j k : Fin m ↦ min (s j : ℝ) (s k : ℝ) - (s j : ℝ) * (s k : ℝ) := by
    ext j k
    rw [TauCeti.covMatrix_apply, Matrix.of_apply]
    rw [ProbabilityTheory.covariance_map_fun (by fun_prop) (by fun_prop) (hX_aem 0)]
    have hmem_j : MemLp (fun ω ↦ (Set.Iic (s j : ℝ)).indicator (1 : ℝ → ℝ) (U 0 ω)) 2 μ :=
      MemLp.of_bound
        ((measurable_const.indicator measurableSet_Iic).comp_aemeasurable
          (hU 0).aemeasurable).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun ω ↦ by
          by_cases h : U 0 ω ∈ Set.Iic (s j : ℝ) <;> simp [h])
    have hmem_k : MemLp (fun ω ↦ (Set.Iic (s k : ℝ)).indicator (1 : ℝ → ℝ) (U 0 ω)) 2 μ :=
      MemLp.of_bound
        ((measurable_const.indicator measurableSet_Iic).comp_aemeasurable
          (hU 0).aemeasurable).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun ω ↦ by
          by_cases h : U 0 ω ∈ Set.Iic (s k : ℝ) <;> simp [h])
    change cov[fun ω ↦ (Set.Iic (s j : ℝ)).indicator (1 : ℝ → ℝ) (U 0 ω),
      fun ω ↦ (Set.Iic (s k : ℝ)).indicator (1 : ℝ → ℝ) (U 0 ω); μ] = _
    rw [ProbabilityTheory.covariance_eq_sub hmem_j hmem_k,
      integral_Iic_indicator_uniform (hU 0) (s j),
      integral_Iic_indicator_uniform (hU 0) (s k)]
    have hprod : (fun ω ↦ (Set.Iic (s j : ℝ)).indicator (1 : ℝ → ℝ) (U 0 ω) *
        (Set.Iic (s k : ℝ)).indicator (1 : ℝ → ℝ) (U 0 ω)) =
        fun ω ↦ (Set.Iic ((min (s j) (s k) : unitInterval) : ℝ)).indicator (1 : ℝ → ℝ) (U 0 ω) := by
      funext ω
      by_cases h1 : U 0 ω ≤ (s j : ℝ) <;> by_cases h2 : U 0 ω ≤ (s k : ℝ) <;>
        simp [Set.mem_Iic, h1, h2]
    change ∫ ω, (Set.Iic (s j : ℝ)).indicator (1 : ℝ → ℝ) (U 0 ω) *
        (Set.Iic (s k : ℝ)).indicator (1 : ℝ → ℝ) (U 0 ω) ∂μ - (s j : ℝ) * (s k : ℝ) = _
    rw [hprod, integral_Iic_indicator_uniform (hU 0) (min (s j) (s k))]
    rfl
  have hclt0 :=
    TauCeti.tendstoInDistribution_inv_sqrt_smul_sum_sub_euclidean hX_ident hX_ind hX_mem
      (Z := id) HasLaw.id
  rw [hcov] at hclt0
  have hclt1 : TendstoInDistribution
      (fun n ω ↦ (√((n + 1 : ℕ) : ℝ))⁻¹ •
        ∑ i ∈ Finset.range (n + 1), (X i ω - ∫ ω', X 0 ω' ∂μ))
      atTop id (fun _ ↦ μ)
      (multivariateGaussian 0
        (Matrix.of fun j k : Fin m ↦ min (s j : ℝ) (s k : ℝ) - (s j : ℝ) * (s k : ℝ))) :=
    { forall_aemeasurable := fun n ↦ hclt0.forall_aemeasurable (n + 1)
      aemeasurable_limit := hclt0.aemeasurable_limit
      tendsto := hclt0.tendsto.comp (tendsto_add_atTop_nat 1) }
  have hfun_eq : ∀ n ω,
      (√((n + 1 : ℕ) : ℝ))⁻¹ • ∑ i ∈ Finset.range (n + 1), (X i ω - ∫ ω', X 0 ω' ∂μ) =
        WithLp.toLp 2 fun j : Fin m ↦
          √((n + 1 : ℕ) : ℝ) *
            (Ch07.finiteEmpiricalCDF (fun i : Fin (n + 1) ↦ U i.val ω) (s j : ℝ) - (s j : ℝ)) := by
    intro n ω
    apply PiLp.ext
    intro j
    rw [hm0]
    have hev : ((((√((n + 1 : ℕ) : ℝ))⁻¹ •
          ∑ i ∈ Finset.range (n + 1), (X i ω - WithLp.toLp 2 fun k ↦ (s k : ℝ))) :
          EuclideanSpace ℝ (Fin m)).ofLp j) =
        (√((n + 1 : ℕ) : ℝ))⁻¹ *
          ∑ i ∈ Finset.range (n + 1), ((Set.Iic (s j : ℝ)).indicator (1 : ℝ → ℝ) (U i ω) -
            (s j : ℝ)) := by
      have hproj : ∀ v : EuclideanSpace ℝ (Fin m), v.ofLp j = (EuclideanSpace.proj (𝕜 := ℝ) j) v :=
        fun _ ↦ rfl
      rw [hproj, map_smul, map_sum, smul_eq_mul]
      congr 1
    rw [hev, WithLp.ofLp_toLp, Ch07.finiteEmpiricalCDF_apply, Fintype.card_fin]
    have hsum_ind :
        ∑ i ∈ Finset.range (n + 1),
            ((Set.Iic (s j : ℝ)).indicator (1 : ℝ → ℝ) (U i ω) - (s j : ℝ)) =
          (∑ i : Fin (n + 1), (Set.Iic (s j : ℝ)).indicator (1 : ℝ → ℝ) (U i.val ω)) -
            ((n + 1 : ℕ) : ℝ) * (s j : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      congr 1
      exact (Fin.sum_univ_eq_sum_range
        (fun i ↦ (Set.Iic (s j : ℝ)).indicator (1 : ℝ → ℝ) (U i ω)) (n + 1)).symm
    rw [hsum_ind]
    have hN : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hsq : (0 : ℝ) < √((n + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hN
    field_simp [hN.ne', hsq.ne']
    rw [Real.sq_sqrt hN.le]
  have hclt_emp :
      TendstoInDistribution (fun n ω ↦
          WithLp.toLp 2 fun j : Fin m ↦
            √((n + 1 : ℕ) : ℝ) *
              (Ch07.finiteEmpiricalCDF (fun i : Fin (n + 1) ↦ U i.val ω) (s j : ℝ) - (s j : ℝ)))
        atTop id (fun _ ↦ μ)
        (multivariateGaussian 0
          (Matrix.of fun j k : Fin m ↦ min (s j : ℝ) (s k : ℝ) - (s j : ℝ) * (s k : ℝ))) := by
    have heq : (fun n ω ↦ (√((n + 1 : ℕ) : ℝ))⁻¹ •
          ∑ i ∈ Finset.range (n + 1), (X i ω - ∫ ω', X 0 ω' ∂μ)) =
        fun n ω ↦ WithLp.toLp 2 fun j : Fin m ↦
          √((n + 1 : ℕ) : ℝ) *
            (Ch07.finiteEmpiricalCDF (fun i : Fin (n + 1) ↦ U i.val ω) (s j : ℝ) - (s j : ℝ)) := by
      funext n ω
      exact hfun_eq n ω
    rwa [← heq]
  have hB_aem : ∀ n, AEMeasurable (fun ω ↦
      WithLp.toLp 2 fun j : Fin m ↦
        empiricalBridgePath (fun i : Fin (n + 1) ↦ U i.val ω) (s j)) μ := fun n ↦ by
    have hev : Measurable fun γ : C(unitInterval, ℝ) ↦ WithLp.toLp 2 fun j : Fin m ↦ γ (s j) :=
      (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun j ↦
        ContinuousMap.measurable_eval (s j))
    exact (hev.comp measurable_empiricalBridgePath).comp_aemeasurable
      (AEMeasurable.of_eval fun i ↦ (hU i.val).aemeasurable)
  exact tendstoInDistribution_of_tendstoInMeasure_sub
    (fun n ω ↦ WithLp.toLp 2 fun j : Fin m ↦
      empiricalBridgePath (fun i : Fin (n + 1) ↦ U i.val ω) (s j))
    id hclt_emp (tendstoInMeasure_eval_empiricalBridgePath_sub hind hU s) hB_aem

/-- **Donsker's Theorem for the Uniform Empirical Process** on `C(unitInterval, ℝ)`:
the piecewise-linear uniform empirical bridge process converges weakly in `C([0, 1], ℝ)` to
`TauCeti.standardBrownianBridgeMeasure`. -/
theorem empiricalBridgePath_tendstoInDistribution_brownianBridge {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {U : ℕ → Ω → ℝ}
    (hind : iIndepFun U μ)
    (hU : ∀ i, HasLaw (U i) (volume.restrict (Set.Icc (0 : ℝ) 1)) μ) :
    TendstoInDistribution (fun n ω ↦ empiricalBridgePath (fun i : Fin (n + 1) ↦ U i.val ω))
      atTop id (fun _ ↦ μ) TauCeti.standardBrownianBridgeMeasure := by
  let B : ℕ → Ω → C(unitInterval, ℝ) :=
    fun n ω ↦ empiricalBridgePath (fun i : Fin (n + 1) ↦ U i.val ω)
  have hB_aem : ∀ n, AEMeasurable (B n) μ := fun n ↦
    measurable_empiricalBridgePath.comp_aemeasurable
      (AEMeasurable.of_eval fun i ↦ (hU i.val).aemeasurable)
  have h_tight : IsTightMeasureSet (Set.range fun n ↦ μ.map (B n)) :=
    isTightMeasureSet_of_fourth_moment_bound hB_aem
      (fun n ↦ Filter.Eventually.of_forall fun ω ↦ empiricalBridgePath_zero _)
      (M := 108)
      (fun n s t ↦ by
        have h := integrable_empiricalBridgePath_sub_pow_four (fun i ↦ (hU i).aemeasurable) n t s
        have h4 : ∀ ω, dist (B n ω s) (B n ω t) ^ 4 =
            (B n ω s - B n ω t) ^ 4 := fun ω ↦ by
          rw [Real.dist_eq, ← abs_pow, abs_of_nonneg (by positivity)]
        simp_rw [h4]
        simpa [B] using h)
      (fun n s t ↦ by
        have h := integral_empiricalBridgePath_sub_pow_four_le hind hU n t s
        have h4 : ∀ ω, dist (B n ω s) (B n ω t) ^ 4 =
            (B n ω s - B n ω t) ^ 4 := fun ω ↦ by
          rw [Real.dist_eq, ← abs_pow, abs_of_nonneg (by positivity)]
        simp_rw [h4]
        simpa [B, dist_comm] using h)
  let P : ℕ → ProbabilityMeasure C(unitInterval, ℝ) :=
    fun n ↦ ⟨μ.map (B n), ⟨by
      rw [Measure.map_apply_of_aemeasurable (hB_aem n) MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩⟩
  let Q₀ : ProbabilityMeasure C(unitInterval, ℝ) :=
    ⟨TauCeti.standardBrownianBridgeMeasure, inferInstance⟩
  have hcomp : IsCompact (closure (Set.range P)) := by
    refine isCompact_closure_of_isTightMeasureSet ?_
    have h_eq : {((ν : ProbabilityMeasure C(unitInterval, ℝ)) : Measure C(unitInterval, ℝ)) |
        ν ∈ Set.range P} = Set.range fun n ↦ μ.map (B n) := by
      ext m
      constructor
      · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
        exact ⟨n, rfl⟩
      · rintro ⟨n, rfl⟩
        exact ⟨P n, ⟨n, rfl⟩, rfl⟩
    rw [h_eq]
    exact h_tight
  have htend : Tendsto P atTop (𝓝 Q₀) := by
    refine hcomp.tendsto_nhds_of_unique_mapClusterPt
      (Filter.Eventually.of_forall fun n ↦ subset_closure ⟨n, rfl⟩) fun Q _ hQ ↦ ?_
    obtain ⟨𝔘, h𝔘, hQ𝔘⟩ := mapClusterPt_iff_ultrafilter.mp hQ
    apply ProbabilityMeasure.toMeasure_injective
    change (Q : Measure C(unitInterval, ℝ)) = TauCeti.standardBrownianBridgeMeasure
    refine TauCeti.eq_standardBrownianBridgeMeasure_iff.mpr fun m s ↦ ?_
    let E_s : C(unitInterval, ℝ) → EuclideanSpace ℝ (Fin m) :=
      fun γ ↦ WithLp.toLp 2 fun j : Fin m ↦ γ (s j)
    have hE_cont : Continuous E_s :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ continuous_eval_const (s j))
    have hmap_lim : Tendsto (fun n ↦ (P n).map E_s) 𝔘 (𝓝 (Q.map E_s)) :=
      ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous P Q hQ𝔘 hE_cont
    have hfidi := (empiricalBridgePath_fidi_tendstoInDistribution hind hU s).tendsto.mono_left h𝔘
    have hP_eq : ∀ n, (P n).map E_s =
        ⟨μ.map (fun ω ↦ E_s (B n ω)), ⟨by
          have hcomp_aem : AEMeasurable (fun ω ↦ E_s (B n ω)) μ :=
            hE_cont.measurable.comp_aemeasurable (hB_aem n)
          rw [Measure.map_apply_of_aemeasurable hcomp_aem MeasurableSet.univ,
            Set.preimage_univ, measure_univ]⟩⟩ := fun n ↦ by
      apply ProbabilityMeasure.toMeasure_injective
      change ((P n).map E_s : Measure (EuclideanSpace ℝ (Fin m))) = μ.map (fun ω ↦ E_s (B n ω))
      simp only [P]
      exact AEMeasurable.map_map_of_aemeasurable hE_cont.measurable.aemeasurable (hB_aem n)
    have hlim_eq : Q.map E_s =
        ⟨multivariateGaussian 0
            (Matrix.of fun j k : Fin m ↦ min (s j : ℝ) (s k : ℝ) - (s j : ℝ) * (s k : ℝ)),
          inferInstance⟩ := by
      refine tendsto_nhds_unique hmap_lim ?_
      have hG_eq :
          (⟨(multivariateGaussian 0
              (Matrix.of fun j k : Fin m ↦ min (s j : ℝ) (s k : ℝ) - (s j : ℝ) * (s k : ℝ))).map
              id, inferInstance⟩ : ProbabilityMeasure (EuclideanSpace ℝ (Fin m))) =
            ⟨multivariateGaussian 0
              (Matrix.of fun j k : Fin m ↦ min (s j : ℝ) (s k : ℝ) - (s j : ℝ) * (s k : ℝ)),
              inferInstance⟩ :=
        ProbabilityMeasure.toMeasure_injective Measure.map_id
      rw [hG_eq] at hfidi
      exact hfidi.congr fun n ↦ (hP_eq n).symm
    exact congrArg ProbabilityMeasure.toMeasure hlim_eq
  exact {
    forall_aemeasurable := hB_aem
    aemeasurable_limit := aemeasurable_id
    tendsto := by simpa [P, Q₀, Measure.map_id] using htend
  }

/-- **One-Sample Kolmogorov–Smirnov Convergence in Distribution for Uniform `[0, 1]` Samples**:
`√(n + 1) sup_t |F̂ₙ(t) - t|` converges in distribution to `‖B‖_∞`, where `B` is the standard
Brownian bridge on `[0, 1]`. -/
theorem ksOneSampleScaled_uniform_tendstoInDistribution_brownianBridgeSup
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U : ℕ → Ω → ℝ} (hind : iIndepFun U μ)
    (hU : ∀ i, HasLaw (U i) (volume.restrict (Set.Icc (0 : ℝ) 1)) μ) :
    TendstoInDistribution
      (fun n ω ↦ ksOneSampleScaled (fun i : Fin (n + 1) ↦ U i.val ω)
        (volume.restrict (Set.Icc (0 : ℝ) 1)))
      atTop brownianBridgeSup (fun _ ↦ μ) TauCeti.standardBrownianBridgeMeasure := by
  have hdonsker := empiricalBridgePath_tendstoInDistribution_brownianBridge hind hU
  have hnorm : TendstoInDistribution
      (fun n ω ↦ brownianBridgeSup (empiricalBridgePath (fun i : Fin (n + 1) ↦ U i.val ω)))
      atTop brownianBridgeSup (fun _ ↦ μ) TauCeti.standardBrownianBridgeMeasure :=
    hdonsker.continuous_comp continuous_norm
  have hae_meas : ∀ n, AEMeasurable
      (fun ω ↦ ksOneSampleScaled (fun i : Fin (n + 1) ↦ U i.val ω)
        (volume.restrict (Set.Icc (0 : ℝ) 1))) μ := fun n ↦
    aemeasurable_ksOneSampleScaled (fun i ↦ (hU i).aemeasurable) n _
  exact tendstoInDistribution_of_tendstoInMeasure_sub
    (fun n ω ↦ ksOneSampleScaled (fun i : Fin (n + 1) ↦ U i.val ω)
      (volume.restrict (Set.Icc (0 : ℝ) 1)))
    brownianBridgeSup hnorm (tendstoInMeasure_ksOneSampleScaled_sub_norm hind hU) hae_meas

/-! ### Part C: Unequal-Sample Two-Sample KS Convergence & General Atomless Theorem 15.12 -/

private lemma norm_exp_ofReal_mul_I_sub_le (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ ≤ |a - b| := by
  have hmul : Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I) =
      Complex.exp ((b : ℂ) * Complex.I) *
        (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hmul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
    Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (by norm_num)]
  calc (2 : ℝ) * |Real.sin ((a - b) / 2)|
      ≤ 2 * |(a - b) / 2| := mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num)
    _ = |a - b| := by
        rw [abs_div, abs_two]
        ring

private lemma abs_le_one_add_pow_four (x : ℝ) : |x| ≤ 1 + x ^ 4 := by
  rcases le_total |x| 1 with h | h
  · linarith [show 0 ≤ x ^ 4 by positivity]
  · have h2 : |x| ^ 2 ≤ |x| ^ 4 := by
      have hp : 1 ≤ |x| ^ 2 := by nlinarith
      nlinarith
    have h4 : |x| ^ 4 = x ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
    nlinarith [sq_nonneg (|x| - 1)]

private lemma norm_toLp_le_sum_abs {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) :
    ‖v‖ ≤ ∑ j : Fin m, |v.ofLp j| := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  refine ⟨Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, ?_⟩
  have hsum : ∀ j ∈ (Finset.univ : Finset (Fin m)),
      ‖v.ofLp j‖ ^ 2 ≤ |v.ofLp j| * ∑ k : Fin m, |v.ofLp k| := fun j hj ↦ by
    rw [Real.norm_eq_abs, sq]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun k : Fin m ↦ |v.ofLp k|) (fun _ _ ↦ abs_nonneg _) hj)
      (abs_nonneg _)
  calc ∑ j : Fin m, ‖v.ofLp j‖ ^ 2
      ≤ ∑ j : Fin m, |v.ofLp j| * ∑ k : Fin m, |v.ofLp k| := Finset.sum_le_sum hsum
    _ = (∑ j : Fin m, |v.ofLp j|) ^ 2 := by rw [← Finset.sum_mul, sq]

private lemma norm_eval_empiricalBridgePath_L1_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {U : ℕ → Ω → ℝ}
    (hind : iIndepFun U μ)
    (hU : ∀ i, HasLaw (U i) (volume.restrict (Set.Icc (0 : ℝ) 1)) μ)
    {m : ℕ} (s : Fin m → unitInterval) (n : ℕ) :
    Integrable (fun ω ↦ ‖WithLp.toLp 2 fun j : Fin m ↦
        empiricalBridgePath (fun i : Fin (n + 1) ↦ U i.val ω) (s j)‖) μ ∧
      ∫ ω, ‖WithLp.toLp 2 fun j : Fin m ↦
          empiricalBridgePath (fun i : Fin (n + 1) ↦ U i.val ω) (s j)‖ ∂μ ≤
        (m : ℝ) * 109 := by
  have hint_j : ∀ j : Fin m, Integrable (fun ω ↦
      (empiricalBridgePath (fun i : Fin (n + 1) ↦ U i.val ω) (s j) -
        empiricalBridgePath (fun i : Fin (n + 1) ↦ U i.val ω) 0) ^ 4) μ := fun j ↦
    integrable_empiricalBridgePath_sub_pow_four (fun i ↦ (hU i).aemeasurable) n 0 (s j)
  have hint_abs : ∀ j : Fin m, Integrable (fun ω ↦
      |empiricalBridgePath (fun i : Fin (n + 1) ↦ U i.val ω) (s j)|) μ := fun j ↦ by
    have ha : AEMeasurable (fun ω ↦
        |empiricalBridgePath (fun i : Fin (n + 1) ↦ U i.val ω) (s j)|) μ :=
      (continuous_abs.measurable.comp ((ContinuousMap.measurable_eval (s j)).comp
        measurable_empiricalBridgePath)).comp_aemeasurable
          (AEMeasurable.of_eval fun i ↦ (hU i.val).aemeasurable)
    refine Integrable.mono' ((integrable_const (1 : ℝ)).add (hint_j j)) ha.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp only [Real.norm_eq_abs, abs_abs, Pi.add_apply, empiricalBridgePath_zero, sub_zero]
    exact abs_le_one_add_pow_four _
  have hint_sum : Integrable (fun ω ↦ ∑ j : Fin m,
      |empiricalBridgePath (fun i : Fin (n + 1) ↦ U i.val ω) (s j)|) μ :=
    integrable_finsetSum _ fun j _ ↦ hint_abs j
  have hZ_aem : AEMeasurable (fun ω ↦ ‖WithLp.toLp 2 fun j : Fin m ↦
      empiricalBridgePath (fun i : Fin (n + 1) ↦ U i.val ω) (s j)‖) μ :=
    ((continuous_norm.measurable.comp ((WithLp.measurable_toLp 2 (Fin m → ℝ)).comp
      (measurable_pi_iff.mpr fun j ↦ ContinuousMap.measurable_eval (s j)))).comp
        measurable_empiricalBridgePath).comp_aemeasurable
          (AEMeasurable.of_eval fun i ↦ (hU i.val).aemeasurable)
  have hint_norm : Integrable (fun ω ↦ ‖WithLp.toLp 2 fun j : Fin m ↦
      empiricalBridgePath (fun i : Fin (n + 1) ↦ U i.val ω) (s j)‖) μ := by
    refine Integrable.mono' hint_sum hZ_aem.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact norm_toLp_le_sum_abs _
  refine ⟨hint_norm, ?_⟩
  have hterm : ∀ j : Fin m, ∫ ω,
      |empiricalBridgePath (fun i : Fin (n + 1) ↦ U i.val ω) (s j)| ∂μ ≤ 109 := fun j ↦ by
    have h4 := integral_empiricalBridgePath_sub_pow_four_le hind hU n 0 (s j)
    simp_rw [empiricalBridgePath_zero, sub_zero] at h4
    have hdist : dist (s j) 0 ≤ 1 := by
      rw [Subtype.dist_eq, Real.dist_eq]
      simpa [Set.Icc.coe_zero, sub_zero, abs_of_nonneg (s j).property.1] using (s j).property.2
    have hdist' : dist 0 (s j) ≤ 1 := (dist_comm _ _).trans_le hdist
    have hdist_sq : dist 0 (s j) ^ 2 ≤ 1 := by
      have h0 : 0 ≤ dist 0 (s j) := dist_nonneg
      nlinarith
    have h4' : ∫ ω, (empiricalBridgePath (fun i : Fin (n + 1) ↦ U i.val ω) (s j)) ^ 4 ∂μ ≤ 108 :=
      h4.trans (by nlinarith)
    calc ∫ ω, |empiricalBridgePath (fun i : Fin (n + 1) ↦ U i.val ω) (s j)| ∂μ
        ≤ ∫ ω, (1 + (empiricalBridgePath (fun i : Fin (n + 1) ↦ U i.val ω) (s j)) ^ 4) ∂μ := by
          refine integral_mono (hint_abs j) ((integrable_const (1 : ℝ)).add (by
            simpa [empiricalBridgePath_zero, sub_zero] using hint_j j)) fun ω ↦ ?_
          exact abs_le_one_add_pow_four _
      _ = 1 + ∫ ω, (empiricalBridgePath (fun i : Fin (n + 1) ↦ U i.val ω) (s j)) ^ 4 ∂μ := by
          rw [integral_add (integrable_const 1) (by
            simpa [empiricalBridgePath_zero, sub_zero] using hint_j j),
            integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul]
      _ ≤ 1 + 108 := by linarith
      _ = 109 := by norm_num
  calc ∫ ω, ‖WithLp.toLp 2 fun j : Fin m ↦
          empiricalBridgePath (fun i : Fin (n + 1) ↦ U i.val ω) (s j)‖ ∂μ
      ≤ ∫ ω, ∑ j : Fin m, |empiricalBridgePath (fun i : Fin (n + 1) ↦ U i.val ω) (s j)| ∂μ :=
        integral_mono hint_norm hint_sum fun ω ↦ norm_toLp_le_sum_abs _
    _ = ∑ j : Fin m, ∫ ω, |empiricalBridgePath (fun i : Fin (n + 1) ↦ U i.val ω) (s j)| ∂μ :=
        integral_finsetSum _ fun j _ ↦ hint_abs j
    _ ≤ ∑ _j : Fin m, (109 : ℝ) := Finset.sum_le_sum fun j _ ↦ hterm j
    _ = (m : ℝ) * 109 := by simp

private lemma tendsto_charFun_smul_of_tendsto_of_L1_bound
    {ι Ω : Type*} {m : ℕ} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : ι → Ω → EuclideanSpace ℝ (Fin m)} {l : Filter ι}
    {ν : Measure (EuclideanSpace ℝ (Fin m))} [IsProbabilityMeasure ν]
    (hZ : TendstoInDistribution Z l id (fun _ ↦ μ) ν)
    {c : ι → ℝ} {c₀ : ℝ} (hc : Tendsto c l (𝓝 c₀))
    {C : ℝ} (_hC : 0 ≤ C) (hL1 : ∀ i, Integrable (fun ω ↦ ‖Z i ω‖) μ ∧ ∫ ω, ‖Z i ω‖ ∂μ ≤ C)
    (ξ : EuclideanSpace ℝ (Fin m)) :
    Tendsto (fun i ↦ charFun (μ.map (fun ω ↦ c i • Z i ω)) ξ) l
      (𝓝 (charFun ν (c₀ • ξ))) := by
  have hchar_c : ∀ i, charFun (μ.map (fun ω ↦ c i • Z i ω)) ξ =
      ∫ ω, Complex.exp ((⟪Z i ω, c i • ξ⟫ : ℂ) * Complex.I) ∂μ := fun i ↦ by
    have ha : AEMeasurable (fun ω ↦ c i • Z i ω) μ :=
      (hZ.forall_aemeasurable i).const_smul (c i)
    rw [charFun_apply, integral_map ha (by fun_prop)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [real_inner_smul_left, ← real_inner_smul_right]
  have hchar_0 : ∀ i, charFun (μ.map (Z i)) (c₀ • ξ) =
      ∫ ω, Complex.exp ((⟪Z i ω, c₀ • ξ⟫ : ℂ) * Complex.I) ∂μ := fun i ↦ by
    rw [charFun_apply, integral_map (hZ.forall_aemeasurable i) (by fun_prop)]
  have htend_base : Tendsto (fun i ↦ charFun (μ.map (Z i)) (c₀ • ξ)) l
      (𝓝 (charFun ν (c₀ • ξ))) := by
    have hf := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hZ.tendsto
      (BoundedContinuousFunction.innerProbChar (c₀ • ξ))
    simpa [ProbabilityMeasure.coe_mk, ← charFun_eq_integral_innerProbChar, Measure.map_id] using hf
  have hdiff_tends : Tendsto (fun i ↦
      charFun (μ.map (fun ω ↦ c i • Z i ω)) ξ - charFun (μ.map (Z i)) (c₀ • ξ)) l (𝓝 0) := by
    have hbd_rate : Tendsto (fun i ↦ |c i - c₀| * ‖ξ‖ * C) l (𝓝 0) := by
      have hsub := (tendsto_iff_norm_sub_tendsto_zero.mp hc).mul_const (‖ξ‖ * C)
      simpa [Real.norm_eq_abs, mul_assoc] using hsub
    refine squeeze_zero_norm (fun i ↦ ?_) hbd_rate
    rw [hchar_c i, hchar_0 i]
    have hExpInt : ∀ a : EuclideanSpace ℝ (Fin m),
        Integrable (fun ω ↦ Complex.exp ((⟪Z i ω, a⟫ : ℂ) * Complex.I)) μ := fun a ↦ by
      have hf : Continuous fun z : EuclideanSpace ℝ (Fin m) ↦
          Complex.exp ((⟪z, a⟫ : ℂ) * Complex.I) := by fun_prop
      exact Integrable.of_bound
        (hf.measurable.comp_aemeasurable (hZ.forall_aemeasurable i)).aestronglyMeasurable
        1 (Filter.Eventually.of_forall fun ω ↦ by rw [Complex.norm_exp_ofReal_mul_I])
    have hi1 := hExpInt (c i • ξ)
    have hi2 := hExpInt (c₀ • ξ)
    rw [← integral_sub hi1 hi2]
    calc ‖∫ ω, (Complex.exp ((⟪Z i ω, c i • ξ⟫ : ℂ) * Complex.I) -
            Complex.exp ((⟪Z i ω, c₀ • ξ⟫ : ℂ) * Complex.I)) ∂μ‖
        ≤ ∫ ω, ‖Complex.exp ((⟪Z i ω, c i • ξ⟫ : ℂ) * Complex.I) -
            Complex.exp ((⟪Z i ω, c₀ • ξ⟫ : ℂ) * Complex.I)‖ ∂μ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ ω, |c i - c₀| * ‖ξ‖ * ‖Z i ω‖ ∂μ := by
          refine integral_mono (hi1.sub hi2).norm ((hL1 i).1.const_mul _) fun ω ↦ ?_
          have hstep1 := norm_exp_ofReal_mul_I_sub_le ⟪Z i ω, c i • ξ⟫ ⟪Z i ω, c₀ • ξ⟫
          have hdiff : ⟪Z i ω, c i • ξ⟫ - ⟪Z i ω, c₀ • ξ⟫ = (c i - c₀) * ⟪Z i ω, ξ⟫ := by
            rw [← inner_sub_right, ← sub_smul, real_inner_smul_right]
          have hstep2 : |⟪Z i ω, c i • ξ⟫ - ⟪Z i ω, c₀ • ξ⟫| ≤ |c i - c₀| * ‖ξ‖ * ‖Z i ω‖ := by
            rw [hdiff, abs_mul]
            calc |c i - c₀| * |⟪Z i ω, ξ⟫|
                ≤ |c i - c₀| * (‖Z i ω‖ * ‖ξ‖) :=
                  mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
              _ = |c i - c₀| * ‖ξ‖ * ‖Z i ω‖ := by ring
          exact hstep1.trans hstep2
      _ = |c i - c₀| * ‖ξ‖ * ∫ ω, ‖Z i ω‖ ∂μ := integral_const_mul _ _
      _ ≤ |c i - c₀| * ‖ξ‖ * C := by gcongr; exact (hL1 i).2
  have hsum : (fun i ↦ charFun (μ.map (fun ω ↦ c i • Z i ω)) ξ) =
      fun i ↦ (charFun (μ.map (fun ω ↦ c i • Z i ω)) ξ - charFun (μ.map (Z i)) (c₀ • ξ)) +
        charFun (μ.map (Z i)) (c₀ • ξ) := funext fun _ ↦ (sub_add_cancel _ _).symm
  rw [hsum]
  simpa using hdiff_tends.add htend_base

private noncomputable def twoSampleWeight₁ (n₁ n₂ : ℕ) : ℝ :=
  ((n₂ + 1 : ℕ) : ℝ) / (((n₁ + 1 : ℕ) : ℝ) + ((n₂ + 1 : ℕ) : ℝ))

private noncomputable def twoSampleWeight₂ (n₁ n₂ : ℕ) : ℝ :=
  ((n₁ + 1 : ℕ) : ℝ) / (((n₁ + 1 : ℕ) : ℝ) + ((n₂ + 1 : ℕ) : ℝ))

private lemma twoSampleWeight_props (n₁ n₂ : ℕ) :
    0 ≤ twoSampleWeight₁ n₁ n₂ ∧ twoSampleWeight₁ n₁ n₂ ≤ 1 ∧
      0 ≤ twoSampleWeight₂ n₁ n₂ ∧ twoSampleWeight₂ n₁ n₂ ≤ 1 ∧
      twoSampleWeight₁ n₁ n₂ + twoSampleWeight₂ n₁ n₂ = 1 := by
  dsimp only [twoSampleWeight₁, twoSampleWeight₂]
  have h1 : (0 : ℝ) < ((n₁ + 1 : ℕ) : ℝ) := by positivity
  have h2 : (0 : ℝ) < ((n₂ + 1 : ℕ) : ℝ) := by positivity
  refine ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity),
    by positivity, div_le_one_of_le₀ (by linarith) (by positivity), ?_⟩
  field_simp
  ring

private lemma posSemidef_bridgeCovMatrix {m : ℕ} (s : Fin m → unitInterval) :
    (Matrix.of fun j k : Fin m ↦ min (s j : ℝ) (s k : ℝ) - (s j : ℝ) * (s k : ℝ)).PosSemidef := by
  let ν : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hν : IsProbabilityMeasure ν := ⟨by simp [ν]⟩
  let φ : ℝ → EuclideanSpace ℝ (Fin m) := fun x ↦
    WithLp.toLp 2 fun j : Fin m ↦ (Set.Iic (s j : ℝ)).indicator (1 : ℝ → ℝ) x
  have hφ_meas : Measurable φ :=
    (WithLp.measurable_toLp 2 _).comp
      (measurable_pi_iff.mpr fun j ↦
        (measurable_const.indicator measurableSet_Iic : Measurable fun x : ℝ ↦
          (Set.Iic (s j : ℝ)).indicator (1 : ℝ → ℝ) x))
  have hφ_bd : ∀ x, ‖φ x‖ ≤ √(m : ℝ) := fun x ↦ by
    rw [EuclideanSpace.norm_eq]
    calc √(∑ j : Fin m, ‖(Set.Iic (s j : ℝ)).indicator (1 : ℝ → ℝ) x‖ ^ 2)
        ≤ √(∑ _j : Fin m, (1 : ℝ) ^ 2) := by
          refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ ↦ ?_)
          by_cases h : x ∈ Set.Iic (s j : ℝ) <;> simp [h]
      _ = √(m : ℝ) := by simp
  have hφ_mem : MemLp φ 2 ν :=
    MemLp.of_bound hφ_meas.aestronglyMeasurable (√(m : ℝ)) (Filter.Eventually.of_forall hφ_bd)
  have hcov : TauCeti.covMatrix (ν.map φ) =
      Matrix.of fun j k : Fin m ↦ min (s j : ℝ) (s k : ℝ) - (s j : ℝ) * (s k : ℝ) := by
    ext j k
    rw [TauCeti.covMatrix_apply, Matrix.of_apply,
      ProbabilityTheory.covariance_map_fun (by fun_prop) (by fun_prop) hφ_meas.aemeasurable]
    have hmem_j : MemLp (fun x ↦ (Set.Iic (s j : ℝ)).indicator (1 : ℝ → ℝ) x) 2 ν :=
      MemLp.of_bound (measurable_const.indicator measurableSet_Iic).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun x ↦ by
          by_cases h : x ∈ Set.Iic (s j : ℝ) <;> simp [h])
    have hmem_k : MemLp (fun x ↦ (Set.Iic (s k : ℝ)).indicator (1 : ℝ → ℝ) x) 2 ν :=
      MemLp.of_bound (measurable_const.indicator measurableSet_Iic).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun x ↦ by
          by_cases h : x ∈ Set.Iic (s k : ℝ) <;> simp [h])
    change cov[fun x ↦ (Set.Iic (s j : ℝ)).indicator (1 : ℝ → ℝ) x,
      fun x ↦ (Set.Iic (s k : ℝ)).indicator (1 : ℝ → ℝ) x; ν] = _
    have hlaw : HasLaw (id : ℝ → ℝ) ν ν := HasLaw.id
    have hI : ∀ u : unitInterval,
        ∫ x, (Set.Iic (u : ℝ)).indicator (1 : ℝ → ℝ) x ∂ν = (u : ℝ) := fun u ↦ by
      simpa using integral_Iic_indicator_uniform hlaw u
    rw [ProbabilityTheory.covariance_eq_sub hmem_j hmem_k, hI (s j), hI (s k)]
    have hprod : (fun x ↦ (Set.Iic (s j : ℝ)).indicator (1 : ℝ → ℝ) x *
        (Set.Iic (s k : ℝ)).indicator (1 : ℝ → ℝ) x) =
        fun x ↦ (Set.Iic ((min (s j) (s k) : unitInterval) : ℝ)).indicator (1 : ℝ → ℝ) x := by
      funext x
      by_cases h1 : x ≤ (s j : ℝ) <;> by_cases h2 : x ≤ (s k : ℝ) <;>
        simp [Set.mem_Iic, h1, h2]
    change ∫ x, (Set.Iic (s j : ℝ)).indicator (1 : ℝ → ℝ) x *
        (Set.Iic (s k : ℝ)).indicator (1 : ℝ → ℝ) x ∂ν - (s j : ℝ) * (s k : ℝ) = _
    rw [hprod, hI (min (s j) (s k))]
    rfl
  rw [← hcov]
  exact TauCeti.posSemidef_covMatrix_map hφ_mem

private lemma sub_pow_four_le {a b : ℝ} : (a - b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := by
  have h1 : (a - b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a + b)]
  have h2 : (a ^ 2 + b ^ 2) ^ 2 ≤ 2 * (a ^ 4 + b ^ 4) := by nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]
  calc (a - b) ^ 4
      = ((a - b) ^ 2) ^ 2 := by ring
    _ ≤ (2 * (a ^ 2 + b ^ 2)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ = 4 * (a ^ 2 + b ^ 2) ^ 2 := by ring
    _ ≤ 8 * (a ^ 4 + b ^ 4) := by linarith

private theorem twoSampleBridgePath_tendstoInDistribution_brownianBridge
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U V : ℕ → Ω → ℝ}
    (hind_U : iIndepFun U μ) (hind_V : iIndepFun V μ)
    (hind_UV : IndepFun (fun ω i ↦ U i ω) (fun ω j ↦ V j ω) μ)
    (hU : ∀ i, HasLaw (U i) (volume.restrict (Set.Icc (0 : ℝ) 1)) μ)
    (hV : ∀ j, HasLaw (V j) (volume.restrict (Set.Icc (0 : ℝ) 1)) μ) :
    TendstoInDistribution (fun p : ℕ × ℕ ↦ fun ω ↦
        √(twoSampleWeight₁ p.fst p.snd) •
            empiricalBridgePath (fun i : Fin (p.fst + 1) ↦ U i.val ω) -
          √(twoSampleWeight₂ p.fst p.snd) •
            empiricalBridgePath (fun j : Fin (p.snd + 1) ↦ V j.val ω))
      (atTop ×ˢ atTop) id (fun _ ↦ μ) TauCeti.standardBrownianBridgeMeasure := by
  let B₁ : ℕ → Ω → C(unitInterval, ℝ) :=
    fun n ω ↦ empiricalBridgePath (fun i : Fin (n + 1) ↦ U i.val ω)
  let B₂ : ℕ → Ω → C(unitInterval, ℝ) :=
    fun n ω ↦ empiricalBridgePath (fun j : Fin (n + 1) ↦ V j.val ω)
  let H : ℕ × ℕ → Ω → C(unitInterval, ℝ) := fun p ω ↦
    √(twoSampleWeight₁ p.fst p.snd) • B₁ p.fst ω -
      √(twoSampleWeight₂ p.fst p.snd) • B₂ p.snd ω
  have hB₁_aem : ∀ n, AEMeasurable (B₁ n) μ := fun n ↦
    measurable_empiricalBridgePath.comp_aemeasurable
      (AEMeasurable.of_eval fun i ↦ (hU i.val).aemeasurable)
  have hB₂_aem : ∀ n, AEMeasurable (B₂ n) μ := fun n ↦
    measurable_empiricalBridgePath.comp_aemeasurable
      (AEMeasurable.of_eval fun j ↦ (hV j.val).aemeasurable)
  have hH_aem : ∀ p, AEMeasurable (H p) μ := fun p ↦
    ((hB₁_aem p.fst).const_smul (√(twoSampleWeight₁ p.fst p.snd))).sub
      ((hB₂_aem p.snd).const_smul (√(twoSampleWeight₂ p.fst p.snd)))
  have hH0 : ∀ p, ∀ᵐ ω ∂μ, H p ω 0 = 0 := fun p ↦
    Filter.Eventually.of_forall fun ω ↦ by
      simp [H, B₁, B₂, empiricalBridgePath_zero]
  have hdist4 : ∀ a b : ℝ, dist a b ^ 4 = (a - b) ^ 4 := fun a b ↦
    calc dist a b ^ 4 = (|a - b| ^ 2) ^ 2 := by rw [Real.dist_eq]; ring
      _ = ((a - b) ^ 2) ^ 2 := by rw [sq_abs]
      _ = (a - b) ^ 4 := by ring
  have hH_pw : ∀ p (s t : unitInterval) (ω : Ω), dist (H p ω s) (H p ω t) ^ 4 ≤
      8 * ((B₁ p.fst ω t - B₁ p.fst ω s) ^ 4 + (B₂ p.snd ω t - B₂ p.snd ω s) ^ 4) :=
    fun p s t ω ↦ by
      have hw := twoSampleWeight_props p.fst p.snd
      have hdiff_H : H p ω s - H p ω t =
          √(twoSampleWeight₂ p.fst p.snd) * (B₂ p.snd ω t - B₂ p.snd ω s) -
            √(twoSampleWeight₁ p.fst p.snd) * (B₁ p.fst ω t - B₁ p.fst ω s) := by
        simp only [H, ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul]
        ring
      have h14 : (√(twoSampleWeight₁ p.fst p.snd) * (B₁ p.fst ω t - B₁ p.fst ω s)) ^ 4 ≤
          (B₁ p.fst ω t - B₁ p.fst ω s) ^ 4 := by
        have hp1 : √(twoSampleWeight₁ p.fst p.snd) ^ 4 = twoSampleWeight₁ p.fst p.snd ^ 2 := by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hw.1]
        rw [mul_pow, hp1]
        exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ hw.1 hw.2.1)
      have h24 : (√(twoSampleWeight₂ p.fst p.snd) * (B₂ p.snd ω t - B₂ p.snd ω s)) ^ 4 ≤
          (B₂ p.snd ω t - B₂ p.snd ω s) ^ 4 := by
        have hp2 : √(twoSampleWeight₂ p.fst p.snd) ^ 4 = twoSampleWeight₂ p.fst p.snd ^ 2 := by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hw.2.2.1]
        rw [mul_pow, hp2]
        exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ hw.2.2.1 hw.2.2.2.1)
      rw [hdist4, hdiff_H]
      exact sub_pow_four_le.trans (mul_le_mul_of_nonneg_left (by linarith) (by norm_num))
  have hH_int : ∀ p (s t : unitInterval), Integrable (fun ω ↦ dist (H p ω s) (H p ω t) ^ 4) μ :=
    fun p s t ↦ by
      have ha : AEMeasurable (fun ω ↦ dist (H p ω s) (H p ω t) ^ 4) μ :=
        (((ContinuousMap.measurable_eval s).comp_aemeasurable (hH_aem p)).dist
          ((ContinuousMap.measurable_eval t).comp_aemeasurable (hH_aem p))).pow_const 4
      have hi1 := integrable_empiricalBridgePath_sub_pow_four (fun i ↦ (hU i).aemeasurable)
        p.fst s t
      have hi2 := integrable_empiricalBridgePath_sub_pow_four (fun j ↦ (hV j).aemeasurable)
        p.snd s t
      refine Integrable.mono' ((hi1.add hi2).const_mul 8) ha.aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact hH_pw p s t ω
  have hH_kol : ∀ p (s t : unitInterval),
      ∫ ω, dist (H p ω s) (H p ω t) ^ 4 ∂μ ≤ ((1728 : ℝ≥0) : ℝ) * dist s t ^ 2 :=
    fun p s t ↦ by
      have hi1 : Integrable (fun ω ↦ (B₁ p.fst ω t - B₁ p.fst ω s) ^ 4) μ :=
        integrable_empiricalBridgePath_sub_pow_four (fun i ↦ (hU i).aemeasurable) p.fst s t
      have hi2 : Integrable (fun ω ↦ (B₂ p.snd ω t - B₂ p.snd ω s) ^ 4) μ :=
        integrable_empiricalBridgePath_sub_pow_four (fun j ↦ (hV j).aemeasurable) p.snd s t
      have hm1 : ∫ ω, (B₁ p.fst ω t - B₁ p.fst ω s) ^ 4 ∂μ ≤ 108 * dist s t ^ 2 :=
        integral_empiricalBridgePath_sub_pow_four_le hind_U hU p.fst s t
      have hm2 : ∫ ω, (B₂ p.snd ω t - B₂ p.snd ω s) ^ 4 ∂μ ≤ 108 * dist s t ^ 2 :=
        integral_empiricalBridgePath_sub_pow_four_le hind_V hV p.snd s t
      calc ∫ ω, dist (H p ω s) (H p ω t) ^ 4 ∂μ
          ≤ ∫ ω, 8 * ((B₁ p.fst ω t - B₁ p.fst ω s) ^ 4 +
              (B₂ p.snd ω t - B₂ p.snd ω s) ^ 4) ∂μ :=
            integral_mono (hH_int p s t) ((hi1.add hi2).const_mul 8) (hH_pw p s t)
        _ = 8 * (∫ ω, (B₁ p.fst ω t - B₁ p.fst ω s) ^ 4 ∂μ +
              ∫ ω, (B₂ p.snd ω t - B₂ p.snd ω s) ^ 4 ∂μ) := by
            rw [integral_const_mul, integral_add hi1 hi2]
        _ ≤ 8 * (108 * dist s t ^ 2 + 108 * dist s t ^ 2) := by
            gcongr
        _ = ((1728 : ℝ≥0) : ℝ) * dist s t ^ 2 := by push_cast; ring
  have h_tight : IsTightMeasureSet (Set.range fun p ↦ μ.map (H p)) :=
    isTightMeasureSet_of_fourth_moment_bound hH_aem hH0 (M := 1728) hH_int hH_kol
  let P : ℕ × ℕ → ProbabilityMeasure C(unitInterval, ℝ) :=
    fun p ↦ ⟨μ.map (H p), ⟨by
      rw [Measure.map_apply_of_aemeasurable (hH_aem p) MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩⟩
  let Q₀ : ProbabilityMeasure C(unitInterval, ℝ) :=
    ⟨TauCeti.standardBrownianBridgeMeasure, inferInstance⟩
  have hcomp : IsCompact (closure (Set.range P)) := by
    refine isCompact_closure_of_isTightMeasureSet ?_
    have h_eq : {((ν : ProbabilityMeasure C(unitInterval, ℝ)) : Measure C(unitInterval, ℝ)) |
        ν ∈ Set.range P} = Set.range fun p ↦ μ.map (H p) := by
      ext m
      constructor
      · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
        exact ⟨p, rfl⟩
      · rintro ⟨p, rfl⟩
        exact ⟨P p, ⟨p, rfl⟩, rfl⟩
    rw [h_eq]
    exact h_tight
  have htend : Tendsto P (atTop ×ˢ atTop) (𝓝 Q₀) := by
    refine hcomp.tendsto_nhds_of_unique_mapClusterPt
      (Filter.Eventually.of_forall fun p ↦ subset_closure ⟨p, rfl⟩) fun Q _ hQ ↦ ?_
    obtain ⟨𝔘, h𝔘, hQ𝔘⟩ := mapClusterPt_iff_ultrafilter.mp hQ
    have hmem_Icc : ∀ᶠ x in ((𝔘.map fun p : ℕ × ℕ ↦ twoSampleWeight₁ p.fst p.snd :
        Ultrafilter ℝ) : Filter ℝ), x ∈ Set.Icc (0 : ℝ) 1 := by
      rw [Ultrafilter.coe_map, Filter.eventually_map]
      exact Filter.Eventually.of_forall fun p : ℕ × ℕ ↦
        ⟨(twoSampleWeight_props p.fst p.snd).1, (twoSampleWeight_props p.fst p.snd).2.1⟩
    obtain ⟨p₀, hp₀_mem, hp₀_lim⟩ := isCompact_Icc.ultrafilter_le_nhds
      (𝔘.map fun p : ℕ × ℕ ↦ twoSampleWeight₁ p.fst p.snd) (Filter.le_principal_iff.mpr hmem_Icc)
    have hw₁_lim : Tendsto (fun p : ℕ × ℕ ↦ twoSampleWeight₁ p.fst p.snd) 𝔘 (𝓝 p₀) := by
      rwa [Ultrafilter.coe_map] at hp₀_lim
    have hw₂_lim : Tendsto (fun p : ℕ × ℕ ↦ twoSampleWeight₂ p.fst p.snd) 𝔘 (𝓝 (1 - p₀)) := by
      have heq : (fun p : ℕ × ℕ ↦ twoSampleWeight₂ p.fst p.snd) =
          fun p ↦ 1 - twoSampleWeight₁ p.fst p.snd := funext fun p ↦ by
        linarith [(twoSampleWeight_props p.fst p.snd).2.2.2.2]
      rw [heq]
      exact tendsto_const_nhds.sub hw₁_lim
    have hfst_le : Filter.map Prod.fst (𝔘 : Filter (ℕ × ℕ)) ≤ atTop :=
      le_trans (Filter.map_mono h𝔘) Filter.tendsto_fst
    have hsnd_le : Filter.map Prod.snd (𝔘 : Filter (ℕ × ℕ)) ≤ atTop :=
      le_trans (Filter.map_mono h𝔘) Filter.tendsto_snd
    apply ProbabilityMeasure.toMeasure_injective
    change (Q : Measure C(unitInterval, ℝ)) = TauCeti.standardBrownianBridgeMeasure
    refine TauCeti.eq_standardBrownianBridgeMeasure_iff.mpr fun m s ↦ ?_
    let E_s : C(unitInterval, ℝ) → EuclideanSpace ℝ (Fin m) :=
      fun γ ↦ WithLp.toLp 2 fun j : Fin m ↦ γ (s j)
    have hE_cont : Continuous E_s :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ continuous_eval_const (s j))
    let covS : Matrix (Fin m) (Fin m) ℝ :=
      Matrix.of fun j k : Fin m ↦ min (s j : ℝ) (s k : ℝ) - (s j : ℝ) * (s k : ℝ)
    have hcovS_psd : covS.PosSemidef := posSemidef_bridgeCovMatrix s
    have hmap_lim : Tendsto (fun p ↦ (P p).map E_s) 𝔘 (𝓝 (Q.map E_s)) :=
      ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous P Q hQ𝔘 hE_cont
    have hP_eq : ∀ p, ((P p).map E_s : Measure (EuclideanSpace ℝ (Fin m))) =
        μ.map (fun ω ↦ E_s (H p ω)) := fun p ↦ by
      simp only [P]
      exact AEMeasurable.map_map_of_aemeasurable hE_cont.measurable.aemeasurable (hH_aem p)
    have hZ₁_tends : TendstoInDistribution (fun p ω ↦ E_s (B₁ p.fst ω)) (𝔘 : Filter (ℕ × ℕ))
        id (fun _ ↦ μ) (multivariateGaussian 0 covS) := by
      have hf := empiricalBridgePath_fidi_tendstoInDistribution hind_U hU s
      exact { forall_aemeasurable := fun p ↦ hf.forall_aemeasurable p.fst
              aemeasurable_limit := aemeasurable_id
              tendsto := hf.tendsto.mono_left hfst_le }
    have hZ₂_tends : TendstoInDistribution (fun p ω ↦ E_s (B₂ p.snd ω)) (𝔘 : Filter (ℕ × ℕ))
        id (fun _ ↦ μ) (multivariateGaussian 0 covS) := by
      have hf := empiricalBridgePath_fidi_tendstoInDistribution hind_V hV s
      exact { forall_aemeasurable := fun p ↦ hf.forall_aemeasurable p.snd
              aemeasurable_limit := aemeasurable_id
              tendsto := hf.tendsto.mono_left hsnd_le }
    have hL1₁ : ∀ p : ℕ × ℕ, Integrable (fun ω ↦ ‖E_s (B₁ p.fst ω)‖) μ ∧
        ∫ ω, ‖E_s (B₁ p.fst ω)‖ ∂μ ≤ (m : ℝ) * 109 := fun p ↦
      norm_eval_empiricalBridgePath_L1_le hind_U hU s p.fst
    have hL1₂ : ∀ p : ℕ × ℕ, Integrable (fun ω ↦ ‖E_s (B₂ p.snd ω)‖) μ ∧
        ∫ ω, ‖E_s (B₂ p.snd ω)‖ ∂μ ≤ (m : ℝ) * 109 := fun p ↦
      norm_eval_empiricalBridgePath_L1_le hind_V hV s p.snd
    apply Measure.ext_of_charFun
    funext ξ
    have hlhs : Tendsto (fun p ↦ charFun (μ.map (fun ω ↦ E_s (H p ω))) ξ) 𝔘
        (𝓝 (charFun (Q.map E_s : Measure (EuclideanSpace ℝ (Fin m))) ξ)) := by
      have hf := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hmap_lim
        (BoundedContinuousFunction.innerProbChar ξ)
      refine hf.congr fun p ↦ ?_
      simp only [← charFun_eq_integral_innerProbChar]
      rw [hP_eq p]
    have hprod : ∀ p : ℕ × ℕ, charFun (μ.map (fun ω ↦ E_s (H p ω))) ξ =
        charFun (μ.map (fun ω ↦ √(twoSampleWeight₁ p.fst p.snd) • E_s (B₁ p.fst ω))) ξ *
          charFun (μ.map (fun ω ↦ (-√(twoSampleWeight₂ p.fst p.snd)) • E_s (B₂ p.snd ω))) ξ :=
      fun p ↦ by
        let X₁ : Ω → EuclideanSpace ℝ (Fin m) :=
          fun ω ↦ √(twoSampleWeight₁ p.fst p.snd) • E_s (B₁ p.fst ω)
        let X₂ : Ω → EuclideanSpace ℝ (Fin m) :=
          fun ω ↦ (-√(twoSampleWeight₂ p.fst p.snd)) • E_s (B₂ p.snd ω)
        have hEH : (fun ω ↦ E_s (H p ω)) = fun ω ↦ X₁ ω + X₂ ω := funext fun ω ↦ by
          apply PiLp.ext
          intro j
          simp only [E_s, H, X₁, X₂, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            ContinuousMap.sub_apply, ContinuousMap.smul_apply]
          ring
        have hind_BB : IndepFun (fun ω ↦ E_s (B₁ p.fst ω)) (fun ω ↦ E_s (B₂ p.snd ω)) μ := by
          let f₁ : (ℕ → ℝ) → EuclideanSpace ℝ (Fin m) :=
            fun u ↦ E_s (empiricalBridgePath fun i : Fin (p.fst + 1) ↦ u i.val)
          let f₂ : (ℕ → ℝ) → EuclideanSpace ℝ (Fin m) :=
            fun v ↦ E_s (empiricalBridgePath fun j : Fin (p.snd + 1) ↦ v j.val)
          have hf₁ : Measurable f₁ := hE_cont.measurable.comp
            (measurable_empiricalBridgePath.comp (Measurable.of_eval fun i ↦ measurable_pi_apply _))
          have hf₂ : Measurable f₂ := hE_cont.measurable.comp
            (measurable_empiricalBridgePath.comp (Measurable.of_eval fun j ↦ measurable_pi_apply _))
          exact hind_UV.comp hf₁ hf₂
        have hind_X : IndepFun X₁ X₂ μ :=
          hind_BB.comp (continuous_const_smul _).measurable (continuous_const_smul _).measurable
        let g : EuclideanSpace ℝ (Fin m) → ℂ := fun z ↦ Complex.exp ((⟪z, ξ⟫ : ℂ) * Complex.I)
        have hg_cont : Continuous g := Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
            continuous_const)
        have hind_g : IndepFun (fun ω ↦ g (X₁ ω)) (fun ω ↦ g (X₂ ω)) μ :=
          hind_X.comp hg_cont.measurable hg_cont.measurable
        have hX₁_aem : AEMeasurable X₁ μ :=
          (hE_cont.measurable.comp_aemeasurable (hB₁_aem p.fst)).const_smul
            (√(twoSampleWeight₁ p.fst p.snd))
        have hX₂_aem : AEMeasurable X₂ μ :=
          (hE_cont.measurable.comp_aemeasurable (hB₂_aem p.snd)).const_smul
            (-√(twoSampleWeight₂ p.fst p.snd))
        have hm1 : AEStronglyMeasurable (fun ω ↦ g (X₁ ω)) μ :=
          (hg_cont.measurable.comp_aemeasurable hX₁_aem).aestronglyMeasurable
        have hm2 : AEStronglyMeasurable (fun ω ↦ g (X₂ ω)) μ :=
          (hg_cont.measurable.comp_aemeasurable hX₂_aem).aestronglyMeasurable
        change charFun (μ.map (fun ω ↦ E_s (H p ω))) ξ =
          charFun (μ.map X₁) ξ * charFun (μ.map X₂) ξ
        have hX_sum_aem : AEMeasurable (fun ω ↦ X₁ ω + X₂ ω) μ := hX₁_aem.add hX₂_aem
        rw [hEH, charFun_apply, charFun_apply, charFun_apply]
        change ∫ x, g x ∂(μ.map (fun ω ↦ X₁ ω + X₂ ω)) =
          (∫ x, g x ∂(μ.map X₁)) * ∫ x, g x ∂(μ.map X₂)
        rw [integral_map hX_sum_aem hg_cont.aestronglyMeasurable,
          integral_map hX₁_aem hg_cont.aestronglyMeasurable,
          integral_map hX₂_aem hg_cont.aestronglyMeasurable]
        have hg_add : (fun ω ↦ g (X₁ ω + X₂ ω)) = fun ω ↦ g (X₁ ω) * g (X₂ ω) :=
          funext fun ω ↦ by
            simp only [g, inner_add_left, Complex.ofReal_add, add_mul, Complex.exp_add]
        rw [hg_add]
        exact IndepFun.integral_fun_mul_eq_mul_integral hind_g hm1 hm2
    have hrhs1 := tendsto_charFun_smul_of_tendsto_of_L1_bound hZ₁_tends
      (Real.continuous_sqrt.continuousAt.tendsto.comp hw₁_lim) (by positivity) hL1₁ ξ
    have hrhs2 := tendsto_charFun_smul_of_tendsto_of_L1_bound hZ₂_tends
      ((Real.continuous_sqrt.continuousAt.tendsto.comp hw₂_lim).neg) (by positivity) hL1₂ ξ
    have hrhs : Tendsto (fun p ↦ charFun (μ.map (fun ω ↦ E_s (H p ω))) ξ) 𝔘
        (𝓝 (charFun (multivariateGaussian 0 covS) (√p₀ • ξ) *
          charFun (multivariateGaussian 0 covS) ((-√(1 - p₀)) • ξ))) := by
      simp_rw [hprod]
      exact hrhs1.mul hrhs2
    have huniq := tendsto_nhds_unique hlhs hrhs
    change charFun (Q.map E_s : Measure (EuclideanSpace ℝ (Fin m))) ξ =
      charFun (multivariateGaussian 0 covS) ξ
    rw [huniq, charFun_multivariateGaussian hcovS_psd, charFun_multivariateGaussian hcovS_psd,
      charFun_multivariateGaussian hcovS_psd, ← Complex.exp_add]
    congr 1
    simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
    have hdot1 : (√p₀ • ξ).ofLp ⬝ᵥ covS *ᵥ (√p₀ • ξ).ofLp =
        p₀ * (ξ.ofLp ⬝ᵥ covS *ᵥ ξ.ofLp) := by
      have heq1 : (√p₀ • ξ).ofLp = √p₀ • ξ.ofLp := rfl
      rw [heq1, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
        ← mul_assoc, Real.mul_self_sqrt hp₀_mem.1]
    have hdot2 : ((-√(1 - p₀)) • ξ).ofLp ⬝ᵥ covS *ᵥ ((-√(1 - p₀)) • ξ).ofLp =
        (1 - p₀) * (ξ.ofLp ⬝ᵥ covS *ᵥ ξ.ofLp) := by
      have heq2 : ((-√(1 - p₀)) • ξ).ofLp = (-√(1 - p₀)) • ξ.ofLp := rfl
      rw [heq2, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
        ← mul_assoc, neg_mul_neg, Real.mul_self_sqrt (sub_nonneg.mpr hp₀_mem.2)]
    rw [hdot1, hdot2]
    push_cast
    ring
  exact {
    forall_aemeasurable := hH_aem
    aemeasurable_limit := aemeasurable_id
    tendsto := by simpa [P, Q₀, Measure.map_id] using htend
  }

private lemma ksTwoSampleScaled_uniform_eq_iSup {n₁ n₂ : ℕ}
    {u : Fin (n₁ + 1) → ℝ} {v : Fin (n₂ + 1) → ℝ}
    (hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1) (hv : ∀ j, v j ∈ Set.Icc (0 : ℝ) 1) :
    ksTwoSampleScaled u v =
      ⨆ t : unitInterval,
        |√(twoSampleWeight₁ n₁ n₂) *
            (√((n₁ + 1 : ℕ) : ℝ) * (Ch07.finiteEmpiricalCDF u (t : ℝ) - (t : ℝ))) -
          √(twoSampleWeight₂ n₁ n₂) *
            (√((n₂ + 1 : ℕ) : ℝ) * (Ch07.finiteEmpiricalCDF v (t : ℝ) - (t : ℝ)))| := by
  have hc1 : √(twoSampleWeight₁ n₁ n₂) * √((n₁ + 1 : ℕ) : ℝ) =
      √(((n₁ + 1 : ℝ) * (n₂ + 1 : ℝ)) / ((n₁ + 1 : ℝ) + (n₂ + 1 : ℝ))) := by
    have h1 : 0 ≤ twoSampleWeight₁ n₁ n₂ := (twoSampleWeight_props n₁ n₂).1
    rw [← Real.sqrt_mul h1]
    congr 1
    dsimp only [twoSampleWeight₁]
    push_cast
    field_simp
  have hc2 : √(twoSampleWeight₂ n₁ n₂) * √((n₂ + 1 : ℕ) : ℝ) =
      √(((n₁ + 1 : ℝ) * (n₂ + 1 : ℝ)) / ((n₁ + 1 : ℝ) + (n₂ + 1 : ℝ))) := by
    have h2 : 0 ≤ twoSampleWeight₂ n₁ n₂ := (twoSampleWeight_props n₁ n₂).2.2.1
    rw [← Real.sqrt_mul h2]
    congr 1
    dsimp only [twoSampleWeight₂]
    push_cast
    field_simp
  have hpoint : ∀ x : ℝ,
      √(twoSampleWeight₁ n₁ n₂) *
          (√((n₁ + 1 : ℕ) : ℝ) * (Ch07.finiteEmpiricalCDF u x - x)) -
        √(twoSampleWeight₂ n₁ n₂) *
          (√((n₂ + 1 : ℕ) : ℝ) * (Ch07.finiteEmpiricalCDF v x - x)) =
        √(((n₁ + 1 : ℝ) * (n₂ + 1 : ℝ)) / ((n₁ + 1 : ℝ) + (n₂ + 1 : ℝ))) *
          (Ch07.finiteEmpiricalCDF u x - Ch07.finiteEmpiricalCDF v x) := fun x ↦ by
    calc √(twoSampleWeight₁ n₁ n₂) *
            (√((n₁ + 1 : ℕ) : ℝ) * (Ch07.finiteEmpiricalCDF u x - x)) -
          √(twoSampleWeight₂ n₁ n₂) *
            (√((n₂ + 1 : ℕ) : ℝ) * (Ch07.finiteEmpiricalCDF v x - x))
        = (√(twoSampleWeight₁ n₁ n₂) * √((n₁ + 1 : ℕ) : ℝ)) *
            (Ch07.finiteEmpiricalCDF u x - x) -
          (√(twoSampleWeight₂ n₁ n₂) * √((n₂ + 1 : ℕ) : ℝ)) *
            (Ch07.finiteEmpiricalCDF v x - x) := by ring
      _ = _ := by rw [hc1, hc2]; ring
  simp_rw [hpoint]
  let c : ℝ := √(((n₁ + 1 : ℝ) * (n₂ + 1 : ℝ)) / ((n₁ + 1 : ℝ) + (n₂ + 1 : ℝ)))
  have hc_pos : 0 < c := by
    dsimp only [c]
    exact Real.sqrt_pos.mpr (by positivity)
  have hbdd : BddAbove (Set.range fun t : unitInterval ↦
      |c * (Ch07.finiteEmpiricalCDF u (t : ℝ) - Ch07.finiteEmpiricalCDF v (t : ℝ))|) := by
    refine ⟨c, ?_⟩
    rintro _ ⟨t, rfl⟩
    dsimp only
    rw [abs_mul, abs_of_nonneg hc_pos.le]
    exact mul_le_of_le_one_right hc_pos.le (ProbabilityTheory.abs_cdf_sub_cdf_le_one _ _ _)
  apply le_antisymm
  · rw [ksTwoSampleScaled, ← le_div_iff₀' hc_pos, ksTwoSampleDist]
    refine ProbabilityTheory.kolmogorovDist_le fun x ↦ ?_
    rw [le_div_iff₀' hc_pos]
    change c * |Ch07.finiteEmpiricalCDF u x - Ch07.finiteEmpiricalCDF v x| ≤ _
    by_cases hx0 : x < 0
    · rw [finiteEmpiricalCDF_eq_zero_of_lt (fun i ↦ (hu i).1) hx0,
        finiteEmpiricalCDF_eq_zero_of_lt (fun j ↦ (hv j).1) hx0, sub_self, abs_zero, mul_zero]
      exact (abs_nonneg _).trans (le_ciSup hbdd 0)
    · by_cases hx1 : x ≤ 1
      · let t : unitInterval := ⟨x, not_lt.mp hx0, hx1⟩
        rw [← abs_of_nonneg hc_pos.le, ← abs_mul]
        exact le_ciSup hbdd t
      · have hx1' : 1 ≤ x := (not_le.mp hx1).le
        rw [finiteEmpiricalCDF_eq_one_of_ge (fun i ↦ (hu i).2) hx1',
          finiteEmpiricalCDF_eq_one_of_ge (fun j ↦ (hv j).2) hx1', sub_self, abs_zero, mul_zero]
        exact (abs_nonneg _).trans (le_ciSup hbdd 0)
  · refine ciSup_le fun t ↦ ?_
    rw [ksTwoSampleScaled, ksTwoSampleDist, abs_mul, abs_of_nonneg hc_pos.le]
    exact mul_le_mul_of_nonneg_left
      (ProbabilityTheory.abs_cdf_sub_cdf_le_kolmogorovDist _ _ (t : ℝ)) hc_pos.le

private lemma ksTwoSampleScaled_uniform_sub_norm_le {n₁ n₂ : ℕ}
    {u : Fin (n₁ + 1) → ℝ} {v : Fin (n₂ + 1) → ℝ}
    (hu : ∀ i, u i ∈ Set.Ioc (0 : ℝ) 1) (hv : ∀ j, v j ∈ Set.Ioc (0 : ℝ) 1) :
    |ksTwoSampleScaled u v - brownianBridgeSup
        (√(twoSampleWeight₁ n₁ n₂) • empiricalBridgePath u -
          √(twoSampleWeight₂ n₁ n₂) • empiricalBridgePath v)| ≤
      (2 * empiricalBridgeGridMaxStep u + 1 / √((n₁ + 1 : ℕ) : ℝ)) +
        (2 * empiricalBridgeGridMaxStep v + 1 / √((n₂ + 1 : ℕ) : ℝ)) := by
  have hw := twoSampleWeight_props n₁ n₂
  have hc1_le : √(twoSampleWeight₁ n₁ n₂) ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hw.2.1
  have hc2_le : √(twoSampleWeight₂ n₁ n₂) ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hw.2.2.2.1
  rw [ksTwoSampleScaled_uniform_eq_iSup (fun i ↦ ⟨(hu i).1.le, (hu i).2⟩)
    (fun j ↦ ⟨(hv j).1.le, (hv j).2⟩), brownianBridgeSup, ContinuousMap.norm_eq_iSup_norm]
  simp_rw [Real.norm_eq_abs]
  let f : unitInterval → ℝ := fun t ↦
    √(twoSampleWeight₁ n₁ n₂) *
        (√((n₁ + 1 : ℕ) : ℝ) * (Ch07.finiteEmpiricalCDF u (t : ℝ) - (t : ℝ))) -
      √(twoSampleWeight₂ n₁ n₂) *
        (√((n₂ + 1 : ℕ) : ℝ) * (Ch07.finiteEmpiricalCDF v (t : ℝ) - (t : ℝ)))
  let g : unitInterval → ℝ := fun t ↦
    (√(twoSampleWeight₁ n₁ n₂) • empiricalBridgePath u -
      √(twoSampleWeight₂ n₁ n₂) • empiricalBridgePath v) t
  have hbdd1 : BddAbove (Set.range fun t : unitInterval ↦ |f t|) := by
    refine ⟨√((n₁ + 1 : ℕ) : ℝ) + √((n₂ + 1 : ℕ) : ℝ), ?_⟩
    rintro _ ⟨t, rfl⟩
    dsimp only [f]
    have hb1 : |Ch07.finiteEmpiricalCDF u (t : ℝ) - (t : ℝ)| ≤ 1 := by
      nth_rw 2 [← cdf_uniform_unitInterval t]
      exact ProbabilityTheory.abs_cdf_sub_cdf_le_one _ _ _
    have hb2 : |Ch07.finiteEmpiricalCDF v (t : ℝ) - (t : ℝ)| ≤ 1 := by
      nth_rw 2 [← cdf_uniform_unitInterval t]
      exact ProbabilityTheory.abs_cdf_sub_cdf_le_one _ _ _
    calc |√(twoSampleWeight₁ n₁ n₂) *
            (√((n₁ + 1 : ℕ) : ℝ) * (Ch07.finiteEmpiricalCDF u (t : ℝ) - (t : ℝ))) -
          √(twoSampleWeight₂ n₁ n₂) *
            (√((n₂ + 1 : ℕ) : ℝ) * (Ch07.finiteEmpiricalCDF v (t : ℝ) - (t : ℝ)))|
        ≤ |√(twoSampleWeight₁ n₁ n₂) *
              (√((n₁ + 1 : ℕ) : ℝ) * (Ch07.finiteEmpiricalCDF u (t : ℝ) - (t : ℝ)))| +
            |√(twoSampleWeight₂ n₁ n₂) *
              (√((n₂ + 1 : ℕ) : ℝ) * (Ch07.finiteEmpiricalCDF v (t : ℝ) - (t : ℝ)))| :=
          abs_sub _ _
      _ = √(twoSampleWeight₁ n₁ n₂) *
              (√((n₁ + 1 : ℕ) : ℝ) * |Ch07.finiteEmpiricalCDF u (t : ℝ) - (t : ℝ)|) +
            √(twoSampleWeight₂ n₁ n₂) *
              (√((n₂ + 1 : ℕ) : ℝ) * |Ch07.finiteEmpiricalCDF v (t : ℝ) - (t : ℝ)|) := by
          simp only [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      _ ≤ 1 * (√((n₁ + 1 : ℕ) : ℝ) * 1) + 1 * (√((n₂ + 1 : ℕ) : ℝ) * 1) := by gcongr
      _ = √((n₁ + 1 : ℕ) : ℝ) + √((n₂ + 1 : ℕ) : ℝ) := by ring
  have hbdd2 : BddAbove (Set.range fun t : unitInterval ↦ |g t|) := by
    refine ⟨‖√(twoSampleWeight₁ n₁ n₂) • empiricalBridgePath u -
        √(twoSampleWeight₂ n₁ n₂) • empiricalBridgePath v‖, ?_⟩
    rintro _ ⟨t, rfl⟩
    simpa [g, Real.norm_eq_abs] using
      (√(twoSampleWeight₁ n₁ n₂) • empiricalBridgePath u -
        √(twoSampleWeight₂ n₁ n₂) • empiricalBridgePath v).norm_coe_le_norm t
  refine abs_iSup_abs_sub_iSup_abs_le (f := f) (g := g) hbdd1 hbdd2 fun t ↦ ?_
  have hrew : f t - g t =
      √(twoSampleWeight₁ n₁ n₂) *
          (√((n₁ + 1 : ℕ) : ℝ) * (Ch07.finiteEmpiricalCDF u (t : ℝ) - (t : ℝ)) -
            empiricalBridgePath u t) -
        √(twoSampleWeight₂ n₁ n₂) *
          (√((n₂ + 1 : ℕ) : ℝ) * (Ch07.finiteEmpiricalCDF v (t : ℝ) - (t : ℝ)) -
            empiricalBridgePath v t) := by
    dsimp only [f, g]
    simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul]
    ring
  rw [hrew]
  calc |√(twoSampleWeight₁ n₁ n₂) *
          (√((n₁ + 1 : ℕ) : ℝ) * (Ch07.finiteEmpiricalCDF u (t : ℝ) - (t : ℝ)) -
            empiricalBridgePath u t) -
        √(twoSampleWeight₂ n₁ n₂) *
          (√((n₂ + 1 : ℕ) : ℝ) * (Ch07.finiteEmpiricalCDF v (t : ℝ) - (t : ℝ)) -
            empiricalBridgePath v t)|
      ≤ √(twoSampleWeight₁ n₁ n₂) *
            |√((n₁ + 1 : ℕ) : ℝ) * (Ch07.finiteEmpiricalCDF u (t : ℝ) - (t : ℝ)) -
              empiricalBridgePath u t| +
          √(twoSampleWeight₂ n₁ n₂) *
            |√((n₂ + 1 : ℕ) : ℝ) * (Ch07.finiteEmpiricalCDF v (t : ℝ) - (t : ℝ)) -
              empiricalBridgePath v t| := by
        refine (abs_sub _ _).trans_eq ?_
        simp only [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    _ ≤ 1 * (2 * empiricalBridgeGridMaxStep u + 1 / √((n₁ + 1 : ℕ) : ℝ)) +
          1 * (2 * empiricalBridgeGridMaxStep v + 1 / √((n₂ + 1 : ℕ) : ℝ)) :=
        add_le_add
          (mul_le_mul hc1_le (empiricalBridgePath_approx_bound (fun i ↦ (hu i).1) t)
            (abs_nonneg _) zero_le_one)
          (mul_le_mul hc2_le (empiricalBridgePath_approx_bound (fun j ↦ (hv j).1) t)
            (abs_nonneg _) zero_le_one)
    _ = _ := by ring

/-- **Two-Sample Kolmogorov–Smirnov Convergence in Distribution for Uniform `[0, 1]` Samples**
(Wasserman, Theorem 15.12): for independent i.i.d. `Uniform[0, 1]` samples along `atTop ×ˢ atTop`,
`√((n₁ + 1)(n₂ + 1) / (n₁ + n₂ + 2)) D_{n₁+1, n₂+1}` converges in distribution to `‖B‖_∞`. -/
theorem ksTwoSampleScaled_uniform_tendstoInDistribution_brownianBridgeSup
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U V : ℕ → Ω → ℝ}
    (hind_U : iIndepFun U μ) (hind_V : iIndepFun V μ)
    (hind_UV : IndepFun (fun ω i ↦ U i ω) (fun ω j ↦ V j ω) μ)
    (hU : ∀ i, HasLaw (U i) (volume.restrict (Set.Icc (0 : ℝ) 1)) μ)
    (hV : ∀ j, HasLaw (V j) (volume.restrict (Set.Icc (0 : ℝ) 1)) μ) :
    TendstoInDistribution
      (fun p : ℕ × ℕ ↦ fun ω ↦ ksTwoSampleScaled (fun i : Fin (p.fst + 1) ↦ U i.val ω)
        (fun j : Fin (p.snd + 1) ↦ V j.val ω))
      (atTop ×ˢ atTop) brownianBridgeSup (fun _ ↦ μ) TauCeti.standardBrownianBridgeMeasure := by
  have hbridge :=
    twoSampleBridgePath_tendstoInDistribution_brownianBridge hind_U hind_V hind_UV hU hV
  have hnorm : TendstoInDistribution
      (fun p : ℕ × ℕ ↦ fun ω ↦ brownianBridgeSup
        (√(twoSampleWeight₁ p.fst p.snd) •
            empiricalBridgePath (fun i : Fin (p.fst + 1) ↦ U i.val ω) -
          √(twoSampleWeight₂ p.fst p.snd) •
            empiricalBridgePath (fun j : Fin (p.snd + 1) ↦ V j.val ω)))
      (atTop ×ˢ atTop) brownianBridgeSup (fun _ ↦ μ) TauCeti.standardBrownianBridgeMeasure :=
    hbridge.continuous_comp continuous_norm
  have herr_U := tendstoInMeasure_iff_norm.mp (tendstoInMeasure_empiricalBridgeErr hind_U hU)
  have herr_V := tendstoInMeasure_iff_norm.mp (tendstoInMeasure_empiricalBridgeErr hind_V hV)
  have hsub_tends : TendstoInMeasure μ (fun p : ℕ × ℕ ↦ fun ω ↦
      ksTwoSampleScaled (fun i : Fin (p.fst + 1) ↦ U i.val ω)
          (fun j : Fin (p.snd + 1) ↦ V j.val ω) -
        brownianBridgeSup
          (√(twoSampleWeight₁ p.fst p.snd) •
              empiricalBridgePath (fun i : Fin (p.fst + 1) ↦ U i.val ω) -
            √(twoSampleWeight₂ p.fst p.snd) •
              empiricalBridgePath (fun j : Fin (p.snd + 1) ↦ V j.val ω)))
      (atTop ×ˢ atTop) 0 := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    have hsum_tends : Tendsto (fun p : ℕ × ℕ ↦
        μ {ω | ε / 2 ≤ ‖(2 * empiricalBridgeGridMaxStep (fun i : Fin (p.fst + 1) ↦ U i.val ω) +
            1 / √((p.fst + 1 : ℕ) : ℝ)) - (0 : Ω → ℝ) ω‖} +
          μ {ω | ε / 2 ≤ ‖(2 * empiricalBridgeGridMaxStep (fun j : Fin (p.snd + 1) ↦ V j.val ω) +
            1 / √((p.snd + 1 : ℕ) : ℝ)) - (0 : Ω → ℝ) ω‖})
        (atTop ×ˢ atTop) (𝓝 0) := by
      have h1 := (herr_U (ε / 2) (half_pos hε)).comp
        (Filter.tendsto_fst (f := (atTop : Filter ℕ)) (g := (atTop : Filter ℕ)))
      have h2 := (herr_V (ε / 2) (half_pos hε)).comp
        (Filter.tendsto_snd (f := (atTop : Filter ℕ)) (g := (atTop : Filter ℕ)))
      simpa using h1.add h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_tends
      (Filter.Eventually.of_forall fun _ ↦ bot_le) (Filter.Eventually.of_forall fun p ↦ ?_)
    have haeU : ∀ᵐ ω ∂μ, ∀ i : Fin (p.fst + 1), U i.val ω ∈ Set.Ioc (0 : ℝ) 1 :=
      ae_all_iff.mpr fun i ↦ ae_mem_Ioc_of_hasLaw_uniform (hU i.val)
    have haeV : ∀ᵐ ω ∂μ, ∀ j : Fin (p.snd + 1), V j.val ω ∈ Set.Ioc (0 : ℝ) 1 :=
      ae_all_iff.mpr fun j ↦ ae_mem_Ioc_of_hasLaw_uniform (hV j.val)
    calc μ {ω | ε ≤ ‖ksTwoSampleScaled (fun i : Fin (p.fst + 1) ↦ U i.val ω)
              (fun j : Fin (p.snd + 1) ↦ V j.val ω) -
              brownianBridgeSup
                (√(twoSampleWeight₁ p.fst p.snd) •
                    empiricalBridgePath (fun i : Fin (p.fst + 1) ↦ U i.val ω) -
                  √(twoSampleWeight₂ p.fst p.snd) •
                    empiricalBridgePath (fun j : Fin (p.snd + 1) ↦ V j.val ω)) -
              (0 : Ω → ℝ) ω‖}
        ≤ μ ({ω | ε / 2 ≤ ‖(2 * empiricalBridgeGridMaxStep
                (fun i : Fin (p.fst + 1) ↦ U i.val ω) +
              1 / √((p.fst + 1 : ℕ) : ℝ)) - (0 : Ω → ℝ) ω‖} ∪
            {ω | ε / 2 ≤ ‖(2 * empiricalBridgeGridMaxStep
                (fun j : Fin (p.snd + 1) ↦ V j.val ω) +
              1 / √((p.snd + 1 : ℕ) : ℝ)) - (0 : Ω → ℝ) ω‖}) := by
          refine measure_mono_ae ?_
          filter_upwards [haeU, haeV] with ω hωU hωV hε_le
          simp only [Set.mem_union, Set.mem_ofPred_eq, Pi.zero_apply, sub_zero,
            Real.norm_eq_abs] at hε_le ⊢
          have hmU := empiricalBridgeGridMaxStep_nonneg (fun i : Fin (p.fst + 1) ↦ U i.val ω)
          have hmV := empiricalBridgeGridMaxStep_nonneg (fun j : Fin (p.snd + 1) ↦ V j.val ω)
          have h1U : 0 ≤ 1 / √((p.fst + 1 : ℕ) : ℝ) := by positivity
          have h1V : 0 ≤ 1 / √((p.snd + 1 : ℕ) : ℝ) := by positivity
          rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
          have hle := hε_le.trans (ksTwoSampleScaled_uniform_sub_norm_le hωU hωV)
          by_contra hnot
          push Not at hnot
          linarith
      _ ≤ _ := measure_union_le _ _
  have hae_meas : ∀ p : ℕ × ℕ, AEMeasurable
      (fun ω ↦ ksTwoSampleScaled (fun i : Fin (p.fst + 1) ↦ U i.val ω)
        (fun j : Fin (p.snd + 1) ↦ V j.val ω)) μ := fun p ↦
    aemeasurable_ksTwoSampleScaled (fun i ↦ (hU i).aemeasurable) (fun j ↦ (hV j).aemeasurable)
      p.fst p.snd
  exact tendstoInDistribution_of_tendstoInMeasure_sub
    (fun p : ℕ × ℕ ↦ fun ω ↦ ksTwoSampleScaled (fun i : Fin (p.fst + 1) ↦ U i.val ω)
      (fun j : Fin (p.snd + 1) ↦ V j.val ω))
    brownianBridgeSup hnorm hsub_tends hae_meas

/-! ### Part C2: Identification of `cdf (standardBrownianBridgeMeasure.map brownianBridgeSup)` -/

/-- Continuity of `kolmogorovCDF` on `(0, ∞)`. -/
theorem continuousOn_kolmogorovCDF_Ioi : ContinuousOn kolmogorovCDF (Set.Ioi 0) := by
  have hIci : ∀ a : ℝ, 0 < a → ContinuousOn (fun t ↦
      1 - 2 * ∑' j : ℕ, ((-1 : ℝ) ^ j) * Real.exp (-2 * ((j + 1 : ℕ) : ℝ) ^ 2 * t ^ 2))
      (Set.Ici a) := by
    intro a ha
    let r : ℝ := Real.exp (-2 * a ^ 2)
    have hr0 : 0 ≤ r := (Real.exp_pos _).le
    have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [sq_pos_of_pos ha])
    have hsum_u : Summable fun j : ℕ ↦ r ^ (j + 1) :=
      (summable_geometric_of_lt_one hr0 hr1).comp_injective Nat.succ_injective
    have htsum_cont : ContinuousOn (fun t ↦ ∑' j : ℕ, ((-1 : ℝ) ^ j) *
        Real.exp (-2 * ((j + 1 : ℕ) : ℝ) ^ 2 * t ^ 2)) (Set.Ici a) := by
      refine continuousOn_tsum (fun j ↦ (Continuous.continuousOn (by fun_prop))) hsum_u ?_
      intro j t ht
      have hsq : a ^ 2 ≤ t ^ 2 := by nlinarith [show a ≤ t from ht]
      have hj1 : ((j + 1 : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) ^ 2 := by
        have hge1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
        nlinarith
      have hexp : Real.exp (-2 * ((j + 1 : ℕ) : ℝ) ^ 2 * t ^ 2) ≤
          Real.exp (((j + 1 : ℕ) : ℝ) * (-2 * a ^ 2)) := by
        refine Real.exp_le_exp.mpr ?_
        have hpos_j : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
        nlinarith [sq_nonneg t]
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos (Real.exp_pos _)]
      exact hexp.trans_eq (by
        rw [Real.exp_natCast_mul])
    exact continuousOn_const.sub (continuousOn_const.mul htsum_cont)
  intro t ht
  have ha : 0 < t / 2 := half_pos ht
  have ht_mem : t ∈ Set.Ioi (t / 2) := half_lt_self ht
  have hcon_at : ContinuousAt (fun x ↦
      1 - 2 * ∑' j : ℕ, ((-1 : ℝ) ^ j) * Real.exp (-2 * ((j + 1 : ℕ) : ℝ) ^ 2 * x ^ 2)) t :=
    (hIci (t / 2) ha).continuousAt (Ici_mem_nhds ht_mem)
  have hcon_kol : ContinuousAt kolmogorovCDF t := by
    refine hcon_at.congr ?_
    filter_upwards [Ioi_mem_nhds ht] with x hx
    simp [kolmogorovCDF, (hx : 0 < x).not_ge]
  exact hcon_kol.continuousWithinAt

private lemma tendstoInDistribution_comp {ι κ Ω Ω' E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace E]
    [TopologicalSpace E] [OpensMeasurableSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {l : Filter ι} {l' : Filter κ} {X : ι → Ω → E} {Z : Ω' → E} {f : κ → ι}
    (h : TendstoInDistribution X l Z (fun _ ↦ μ) μ') (hf : Tendsto f l' l) :
    TendstoInDistribution (fun k ↦ X (f k)) l' Z (fun _ ↦ μ) μ' where
  forall_aemeasurable k := h.forall_aemeasurable (f k)
  aemeasurable_limit := h.aemeasurable_limit
  tendsto := h.tendsto.comp hf

/-- **Exact CDF Identity**: the CDF of `‖B‖_∞` under `TauCeti.standardBrownianBridgeMeasure` equals
the classical alternating Kolmogorov series `kolmogorovCDF t` at every `t : ℝ`. -/
theorem brownianBridgeSup_cdf_eq_kolmogorovCDF (t : ℝ) :
    ProbabilityTheory.cdf (TauCeti.standardBrownianBridgeMeasure.map brownianBridgeSup) t =
      kolmogorovCDF t := by
  let νB : Measure ℝ := TauCeti.standardBrownianBridgeMeasure.map brownianBridgeSup
  have hνB : IsProbabilityMeasure νB := ⟨by
    rw [Measure.map_apply measurable_brownianBridgeSup MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  change ProbabilityTheory.cdf νB t = kolmogorovCDF t
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hemp : brownianBridgeSup ⁻¹' Set.Iic t = ∅ := by
      ext γ
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le,
        brownianBridgeSup]
      exact ht.trans_le (norm_nonneg _)
    rw [ProbabilityTheory.cdf_eq_real, measureReal_def,
      Measure.map_apply measurable_brownianBridgeSup measurableSet_Iic, hemp, measure_empty,
      ENNReal.toReal_zero]
    simp [kolmogorovCDF, ht.le]
  · simp only [kolmogorovCDF, le_rfl, ↓reduceIte]
    let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    have hsub :
        brownianBridgeSup ⁻¹' Set.Iic 0 ⊆ (fun γ : C(unitInterval, ℝ) ↦ γ half) ⁻¹' {0} := by
      intro γ hγ
      have h0 : ‖γ‖ ≤ 0 := hγ
      have hγ0 : γ = 0 := norm_le_zero_iff.mp h0
      simp [hγ0]
    have hlaw := TauCeti.hasLaw_eval_standardBrownianBridgeMeasure half
    have hvar_ne : unitInterval.toNNReal half * unitInterval.toNNReal (unitInterval.symm half) ≠
        0 := by
      have h1 : (unitInterval.toNNReal half : ℝ) = 1 / 2 := rfl
      have h2 : (unitInterval.toNNReal (unitInterval.symm half) : ℝ) = 1 / 2 := by
        simp [unitInterval.toNNReal, half, unitInterval.symm]
        norm_num
        rfl
      intro heq
      have heq' : (unitInterval.toNNReal half : ℝ) *
          (unitInterval.toNNReal (unitInterval.symm half) : ℝ) = 0 := by
        exact_mod_cast heq
      rw [h1, h2] at heq'
      norm_num at heq'
    have : NullSingletonClass
        (gaussianReal 0
          (unitInterval.toNNReal half * unitInterval.toNNReal (unitInterval.symm half))) :=
      nullSingletonClass_gaussianReal hvar_ne
    have hhalf0 : TauCeti.standardBrownianBridgeMeasure
        ((fun γ : C(unitInterval, ℝ) ↦ γ half) ⁻¹' {0}) = 0 := by
      rw [← Measure.map_apply_of_aemeasurable hlaw.aemeasurable (measurableSet_singleton 0),
        hlaw.map_eq, measure_singleton]
    have hmeas0 : νB (Set.Iic 0) = 0 := by
      rw [Measure.map_apply measurable_brownianBridgeSup measurableSet_Iic]
      exact measure_mono_null hsub hhalf0
    rw [ProbabilityTheory.cdf_eq_real, measureReal_def, hmeas0, ENNReal.toReal_zero]
  · let νU : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    have hνU : IsProbabilityMeasure νU := ⟨by simp [νU]⟩
    let Ω₀ : Type := (ℕ ⊕ ℕ) → ℝ
    let μ₀ : Measure Ω₀ := Measure.infinitePi (fun _ : ℕ ⊕ ℕ ↦ νU)
    have hμ₀ : IsProbabilityMeasure μ₀ := inferInstance
    let U₀ : ℕ → Ω₀ → ℝ := fun i ω ↦ ω (Sum.inl i)
    let V₀ : ℕ → Ω₀ → ℝ := fun j ω ↦ ω (Sum.inr j)
    have hind_all : iIndepFun (fun k (ω : Ω₀) ↦ ω k) μ₀ :=
      TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ⊕ ℕ ↦ νU)
    have hind_U₀ : iIndepFun U₀ μ₀ := hind_all.precomp Sum.inl_injective
    have hind_V₀ : iIndepFun V₀ μ₀ := hind_all.precomp Sum.inr_injective
    have hind_UV₀ : IndepFun (fun ω i ↦ U₀ i ω) (fun ω j ↦ V₀ j ω) μ₀ := by
      refine TauCeti.Probability.indepFun_comp_infinitePi (fun _ : ℕ ⊕ ℕ ↦ νU) ?_
      exact Set.disjoint_left.mpr fun _ ⟨i, hi⟩ ⟨j, hj⟩ ↦ by subst hi; cases hj
    have hU₀ : ∀ i, HasLaw (U₀ i) νU μ₀ := fun i ↦
      ⟨(measurable_pi_apply (Sum.inl i)).aemeasurable, Measure.infinitePi_map_eval _ _⟩
    have hV₀ : ∀ j, HasLaw (V₀ j) νU μ₀ := fun j ↦
      ⟨(measurable_pi_apply (Sum.inr j)).aemeasurable, Measure.infinitePi_map_eval _ _⟩
    have hC1_diag := tendstoInDistribution_comp
      (ksTwoSampleScaled_uniform_tendstoInDistribution_brownianBridgeSup
        hind_U₀ hind_V₀ hind_UV₀ hU₀ hV₀)
      (Filter.tendsto_id.prodMk Filter.tendsto_id)
    have hcont_pts : ∀ s : ℝ, 0 < s → ContinuousAt (ProbabilityTheory.cdf νB) s →
        ProbabilityTheory.cdf νB s = kolmogorovCDF s := fun s _ hs ↦ by
      have hA := ksTwoSampleScaled_equal_uniform_tendsto_kolmogorovCDF
        hind_U₀ hind_V₀ hind_UV₀ hU₀ hV₀ s
      have hB := hC1_diag.tendsto_cdf_of_continuousAt hs
      have hA' : Tendsto (fun n : ℕ ↦
          ProbabilityTheory.cdf (μ₀.map fun ω ↦ ksTwoSampleScaled
            (fun i : Fin (n + 1) ↦ U₀ i.val ω)
            (fun j : Fin (n + 1) ↦ V₀ j.val ω)) s)
          atTop (𝓝 (kolmogorovCDF s)) := by
        refine hA.congr fun n ↦ ?_
        have hae : AEMeasurable (fun ω ↦ ksTwoSampleScaled
            (fun i : Fin (n + 1) ↦ U₀ i.val ω)
            (fun j : Fin (n + 1) ↦ V₀ j.val ω)) μ₀ :=
          aemeasurable_ksTwoSampleScaled (fun i ↦ (hU₀ i).aemeasurable)
            (fun j ↦ (hV₀ j).aemeasurable) n n
        have : IsProbabilityMeasure (μ₀.map fun ω ↦ ksTwoSampleScaled
            (fun i : Fin (n + 1) ↦ U₀ i.val ω)
            (fun j : Fin (n + 1) ↦ V₀ j.val ω)) :=
          ⟨by rw [Measure.map_apply_of_aemeasurable hae MeasurableSet.univ,
            Set.preimage_univ, measure_univ]⟩
        rw [ProbabilityTheory.cdf_eq_real, measureReal_def, measureReal_def,
          Measure.map_apply_of_aemeasurable hae measurableSet_Iic]
        rfl
      have hB' : Tendsto (fun n : ℕ ↦
          ProbabilityTheory.cdf (μ₀.map fun ω ↦ ksTwoSampleScaled
            (fun i : Fin (n + 1) ↦ U₀ i.val ω)
            (fun j : Fin (n + 1) ↦ V₀ j.val ω)) s)
          atTop (𝓝 (ProbabilityTheory.cdf νB s)) :=
        hB.congr fun _ ↦ rfl
      exact tendsto_nhds_unique hB' hA'
    have hcnt : Set.Countable {x : ℝ | ¬ContinuousAt (ProbabilityTheory.cdf νB) x} :=
      Set.countable_coe_iff.mpr (ProbabilityTheory.cdf νB).mono.countable_not_continuousAt
    have hnull : volume {x : ℝ | ¬ContinuousAt (ProbabilityTheory.cdf νB) x} = 0 :=
      Set.Countable.measure_zero hcnt volume
    have hseq : ∀ k : ℕ, ∃ s : ℝ, t < s ∧ s < t + 1 / ((k + 1 : ℕ) : ℝ) ∧
        ContinuousAt (ProbabilityTheory.cdf νB) s := fun k ↦ by
      by_contra hno
      push Not at hno
      have hsub : Set.Ioo t (t + 1 / ((k + 1 : ℕ) : ℝ)) ⊆
          {x : ℝ | ¬ContinuousAt (ProbabilityTheory.cdf νB) x} := fun x hx ↦ hno x hx.1 hx.2
      have hzero : volume (Set.Ioo t (t + 1 / ((k + 1 : ℕ) : ℝ))) = 0 :=
        measure_mono_null hsub hnull
      rw [Real.volume_Ioo, add_sub_cancel_left] at hzero
      have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / ((k + 1 : ℕ) : ℝ)) :=
        ENNReal.ofReal_pos.mpr (by positivity)
      exact hpos.ne' hzero
    choose s hs_gt hs_lt hs_cont using hseq
    have hs_tends : Tendsto s atTop (𝓝 t) := by
      have hrate : Tendsto (fun k : ℕ ↦ t + 1 / ((k + 1 : ℕ) : ℝ)) atTop (𝓝 (t + 0)) := by
        refine tendsto_const_nhds.add ?_
        simp_rw [one_div]
        exact tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      rw [add_zero] at hrate
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrate
        (fun k ↦ (hs_gt k).le) (fun k ↦ (hs_lt k).le)
    have hs_within_Ici : Tendsto s atTop (𝓝[Set.Ici t] t) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within s hs_tends
        (Filter.Eventually.of_forall fun k ↦ (hs_gt k).le)
    have hlim_B : Tendsto (fun k ↦ ProbabilityTheory.cdf νB (s k)) atTop
        (𝓝 (ProbabilityTheory.cdf νB t)) :=
      ((ProbabilityTheory.cdf νB).right_continuous t).tendsto.comp hs_within_Ici
    have hs_within_Ioi : Tendsto s atTop (𝓝[Set.Ioi 0] t) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within s hs_tends
        (Filter.Eventually.of_forall fun k ↦ ht.trans (hs_gt k))
    have hlim_K : Tendsto (fun k ↦ kolmogorovCDF (s k)) atTop (𝓝 (kolmogorovCDF t)) :=
      (continuousOn_kolmogorovCDF_Ioi t ht).tendsto.comp hs_within_Ioi
    have heq_s : ∀ k, ProbabilityTheory.cdf νB (s k) = kolmogorovCDF (s k) := fun k ↦
      hcont_pts (s k) (ht.trans (hs_gt k)) (hs_cont k)
    exact tendsto_nhds_unique (hlim_B.congr fun k ↦ heq_s k) hlim_K

/-- Global continuity of the Kolmogorov limiting CDF `kolmogorovCDF` on `ℝ`. -/
theorem continuous_kolmogorovCDF : Continuous kolmogorovCDF := by
  have heq : kolmogorovCDF =
      ProbabilityTheory.cdf (TauCeti.standardBrownianBridgeMeasure.map brownianBridgeSup) :=
    funext fun t ↦ (brownianBridgeSup_cdf_eq_kolmogorovCDF t).symm
  rw [heq]
  have h1 : ∀ t ∈ Set.Iio (0 : ℝ),
      ContinuousAt (ProbabilityTheory.cdf
        (TauCeti.standardBrownianBridgeMeasure.map brownianBridgeSup)) t := fun t ht ↦ by
    have hcon : ContinuousAt (fun _ : ℝ ↦ (0 : ℝ)) t := continuousAt_const
    refine hcon.congr ?_
    filter_upwards [Iio_mem_nhds ht] with x hx
    rw [brownianBridgeSup_cdf_eq_kolmogorovCDF]
    simp [kolmogorovCDF, (hx : x < 0).le]
  have h2 : ∀ t ∈ Set.Ioi (0 : ℝ),
      ContinuousAt (ProbabilityTheory.cdf
        (TauCeti.standardBrownianBridgeMeasure.map brownianBridgeSup)) t := fun t ht ↦ by
    have hcon := continuousOn_kolmogorovCDF_Ioi.continuousAt (Ioi_mem_nhds ht)
    exact hcon.congr (Filter.Eventually.of_forall fun x ↦
      (brownianBridgeSup_cdf_eq_kolmogorovCDF x).symm)
  have h0 : ContinuousAt (ProbabilityTheory.cdf
      (TauCeti.standardBrownianBridgeMeasure.map brownianBridgeSup)) 0 := by
    let F_B := ProbabilityTheory.cdf (TauCeti.standardBrownianBridgeMeasure.map brownianBridgeSup)
    rw [F_B.mono.continuousAt_iff_leftLim_eq_rightLim, (F_B.right_continuous 0).rightLim_eq]
    have hval0 : F_B 0 = 0 := by
      rw [show F_B 0 = _ from rfl, brownianBridgeSup_cdf_eq_kolmogorovCDF 0, kolmogorovCDF]
      simp
    have hleft : Function.leftLim F_B 0 = 0 := by
      refine le_antisymm ?_ ?_
      · exact (F_B.mono.leftLim_le le_rfl).trans_eq hval0
      · have h0' : (0 : ℝ) ≤ F_B (-1) := ProbabilityTheory.cdf_nonneg _ _
        exact h0'.trans (F_B.mono.le_leftLim (by norm_num))
    exact hleft.trans hval0.symm
  refine continuous_iff_continuousAt.mpr fun t ↦ ?_
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · exact h1 t ht
  · exact h0
  · exact h2 t ht

/-- The limiting supremum norm distribution `standardBrownianBridgeMeasure.map brownianBridgeSup`
is atomless (`NullSingletonClass`). -/
theorem nullSingletonClass_map_brownianBridgeSup :
    NullSingletonClass (TauCeti.standardBrownianBridgeMeasure.map brownianBridgeSup) := by
  have : IsProbabilityMeasure (TauCeti.standardBrownianBridgeMeasure.map brownianBridgeSup) := ⟨by
    rw [Measure.map_apply measurable_brownianBridgeSup MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  refine (Measure.continuous_cdf_iff _).mp ?_
  have heq :
      ProbabilityTheory.cdf (TauCeti.standardBrownianBridgeMeasure.map brownianBridgeSup) =
        kolmogorovCDF :=
    funext brownianBridgeSup_cdf_eq_kolmogorovCDF
  rw [heq]
  exact continuous_kolmogorovCDF

/-! ### Part C3: Probability Integral Transform & General Atomless Theorem 15.12 -/

private lemma ae_good_pit (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν] :
    ∀ᵐ z ∂ν, 0 < ProbabilityTheory.cdf ν z ∧ ProbabilityTheory.cdf ν z < 1 ∧
      ν.quantile (ProbabilityTheory.cdf ν z) = z := by
  have hq := Measure.quantile_cdf_ae ν
  have hmap := Measure.cdf_map_eq_volume_restrict ν
  have hc0 : ν (ProbabilityTheory.cdf ν ⁻¹' {0}) = 0 := by
    rw [← Measure.map_apply (ProbabilityTheory.cdf ν).mono.measurable (measurableSet_singleton 0),
      hmap, Measure.restrict_apply (measurableSet_singleton 0)]
    exact measure_mono_null Set.inter_subset_left Real.volume_singleton
  have hc1 : ν (ProbabilityTheory.cdf ν ⁻¹' {1}) = 0 := by
    rw [← Measure.map_apply (ProbabilityTheory.cdf ν).mono.measurable (measurableSet_singleton 1),
      hmap, Measure.restrict_apply (measurableSet_singleton 1)]
    exact measure_mono_null Set.inter_subset_left Real.volume_singleton
  have hne0 : ∀ᵐ z ∂ν, ProbabilityTheory.cdf ν z ≠ 0 := by
    have heq0 : {z : ℝ | ¬ProbabilityTheory.cdf ν z ≠ 0} = ProbabilityTheory.cdf ν ⁻¹' {0} := by
      ext z; simp
    exact ae_iff.mpr (heq0 ▸ hc0)
  have hne1 : ∀ᵐ z ∂ν, ProbabilityTheory.cdf ν z ≠ 1 := by
    have heq1 : {z : ℝ | ¬ProbabilityTheory.cdf ν z ≠ 1} = ProbabilityTheory.cdf ν ⁻¹' {1} := by
      ext z; simp
    exact ae_iff.mpr (heq1 ▸ hc1)
  filter_upwards [hq, hne0, hne1] with z hqz hz0 hz1
  refine ⟨lt_of_le_of_ne (ProbabilityTheory.cdf_nonneg ν z) hz0.symm,
    lt_of_le_of_ne (ProbabilityTheory.cdf_le_one ν z) hz1, ?_⟩
  simpa using hqz

private lemma finiteEmpiricalCDF_eq_zero_of_all_lt {m : ℕ} {y : Fin (m + 1) → ℝ} {u : ℝ}
    (hy : ∀ i, u < y i) : Ch07.finiteEmpiricalCDF y u = 0 := by
  rw [Ch07.finiteEmpiricalCDF_apply]
  convert mul_zero ((Fintype.card (Fin (m + 1)) : ℝ)⁻¹)
  exact Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem (Set.notMem_Iic.mpr (hy i)) _

private lemma finiteEmpiricalCDF_eq_one_of_all_le {m : ℕ} {y : Fin (m + 1) → ℝ} {u : ℝ}
    (hy : ∀ i, y i ≤ u) : Ch07.finiteEmpiricalCDF y u = 1 := by
  rw [Ch07.finiteEmpiricalCDF_apply, Fintype.card_fin]
  have hsum : ∑ i : Fin (m + 1), (Set.Iic u).indicator 1 (y i) = ((m + 1 : ℕ) : ℝ) := by
    simp [Set.indicator_of_mem (Set.mem_Iic.mpr (hy _))]
  rw [hsum, inv_mul_cancel₀ (by positivity)]

private lemma ksTwoSampleDist_pit_eq_of_good {n₁ n₂ : ℕ} (ν : Measure ℝ)
    [IsProbabilityMeasure ν] [NullSingletonClass ν]
    {x₁ : Fin (n₁ + 1) → ℝ} {x₂ : Fin (n₂ + 1) → ℝ}
    (hx₁ : ∀ i, 0 < ProbabilityTheory.cdf ν (x₁ i) ∧ ProbabilityTheory.cdf ν (x₁ i) < 1 ∧
      ν.quantile (ProbabilityTheory.cdf ν (x₁ i)) = x₁ i)
    (hx₂ : ∀ j, 0 < ProbabilityTheory.cdf ν (x₂ j) ∧ ProbabilityTheory.cdf ν (x₂ j) < 1 ∧
      ν.quantile (ProbabilityTheory.cdf ν (x₂ j)) = x₂ j) :
    ksTwoSampleDist (fun i ↦ ProbabilityTheory.cdf ν (x₁ i))
        (fun j ↦ ProbabilityTheory.cdf ν (x₂ j)) =
      ksTwoSampleDist x₁ x₂ := by
  have hle₁ : ∀ i (t : ℝ), x₁ i ≤ t ↔
      ProbabilityTheory.cdf ν (x₁ i) ≤ ProbabilityTheory.cdf ν t := fun i t ↦ by
    have h := Measure.quantile_le_iff ν (hx₁ i).1 (hx₁ i).2.1 (x := t)
    rwa [(hx₁ i).2.2] at h
  have hle₂ : ∀ j (t : ℝ), x₂ j ≤ t ↔
      ProbabilityTheory.cdf ν (x₂ j) ≤ ProbabilityTheory.cdf ν t := fun j t ↦ by
    have h := Measure.quantile_le_iff ν (hx₂ j).1 (hx₂ j).2.1 (x := t)
    rwa [(hx₂ j).2.2] at h
  have hF₁ : ∀ t : ℝ,
      Ch07.finiteEmpiricalCDF (fun i ↦ ProbabilityTheory.cdf ν (x₁ i)) (ProbabilityTheory.cdf ν t) =
        Ch07.finiteEmpiricalCDF x₁ t := fun t ↦ by
    simp only [Ch07.finiteEmpiricalCDF_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : x₁ i ≤ t
    · rw [Set.indicator_of_mem ((hle₁ i t).mp h), Set.indicator_of_mem h]; rfl
    · rw [Set.indicator_of_notMem (fun hc ↦ h ((hle₁ i t).mpr hc)), Set.indicator_of_notMem h]
  have hF₂ : ∀ t : ℝ,
      Ch07.finiteEmpiricalCDF (fun j ↦ ProbabilityTheory.cdf ν (x₂ j)) (ProbabilityTheory.cdf ν t) =
        Ch07.finiteEmpiricalCDF x₂ t := fun t ↦ by
    simp only [Ch07.finiteEmpiricalCDF_apply]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h : x₂ j ≤ t
    · rw [Set.indicator_of_mem ((hle₂ j t).mp h), Set.indicator_of_mem h]; rfl
    · rw [Set.indicator_of_notMem (fun hc ↦ h ((hle₂ j t).mpr hc)), Set.indicator_of_notMem h]
  rw [ksTwoSampleDist, ksTwoSampleDist]
  apply le_antisymm
  · refine ProbabilityTheory.kolmogorovDist_le fun u ↦ ?_
    change |Ch07.finiteEmpiricalCDF (fun i ↦ ProbabilityTheory.cdf ν (x₁ i)) u -
        Ch07.finiteEmpiricalCDF (fun j ↦ ProbabilityTheory.cdf ν (x₂ j)) u| ≤ _
    by_cases hu0 : u ≤ 0
    · rw [finiteEmpiricalCDF_eq_zero_of_all_lt (fun i ↦ lt_of_le_of_lt hu0 (hx₁ i).1),
        finiteEmpiricalCDF_eq_zero_of_all_lt (fun j ↦ lt_of_le_of_lt hu0 (hx₂ j).1),
        sub_self, abs_zero]
      exact (abs_nonneg _).trans (ProbabilityTheory.abs_cdf_sub_cdf_le_kolmogorovDist _ _ 0)
    · by_cases hu1 : u < 1
      · let t : ℝ := ν.quantile u
        have ht : ProbabilityTheory.cdf ν t = u :=
          Measure.cdf_quantile_of_noAtoms ν (not_le.mp hu0) hu1
        rw [← ht, hF₁ t, hF₂ t]
        exact ProbabilityTheory.abs_cdf_sub_cdf_le_kolmogorovDist _ _ t
      · have hu1' : 1 ≤ u := not_lt.mp hu1
        rw [finiteEmpiricalCDF_eq_one_of_all_le
            (fun i ↦ (ProbabilityTheory.cdf_le_one ν (x₁ i)).trans hu1'),
          finiteEmpiricalCDF_eq_one_of_all_le
            (fun j ↦ (ProbabilityTheory.cdf_le_one ν (x₂ j)).trans hu1'),
          sub_self, abs_zero]
        exact (abs_nonneg _).trans (ProbabilityTheory.abs_cdf_sub_cdf_le_kolmogorovDist _ _ 0)
  · refine ProbabilityTheory.kolmogorovDist_le fun t ↦ ?_
    change |Ch07.finiteEmpiricalCDF x₁ t - Ch07.finiteEmpiricalCDF x₂ t| ≤ _
    rw [← hF₁ t, ← hF₂ t]
    exact ProbabilityTheory.abs_cdf_sub_cdf_le_kolmogorovDist _ _ (ProbabilityTheory.cdf ν t)

private lemma ksOneSampleScaled_pit_eq_of_good {n : ℕ} (ν : Measure ℝ)
    [IsProbabilityMeasure ν] [NullSingletonClass ν] {x : Fin (n + 1) → ℝ}
    (hx : ∀ i, 0 < ProbabilityTheory.cdf ν (x i) ∧ ProbabilityTheory.cdf ν (x i) < 1 ∧
      ν.quantile (ProbabilityTheory.cdf ν (x i)) = x i) :
    ksOneSampleScaled (fun i ↦ ProbabilityTheory.cdf ν (x i))
        (volume.restrict (Set.Icc (0 : ℝ) 1)) =
      ksOneSampleScaled x ν := by
  have hle : ∀ i (t : ℝ), x i ≤ t ↔
      ProbabilityTheory.cdf ν (x i) ≤ ProbabilityTheory.cdf ν t := fun i t ↦ by
    have h := Measure.quantile_le_iff ν (hx i).1 (hx i).2.1 (x := t)
    rwa [(hx i).2.2] at h
  have hF : ∀ t : ℝ,
      Ch07.finiteEmpiricalCDF (fun i ↦ ProbabilityTheory.cdf ν (x i)) (ProbabilityTheory.cdf ν t) =
        Ch07.finiteEmpiricalCDF x t := fun t ↦ by
    simp only [Ch07.finiteEmpiricalCDF_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : x i ≤ t
    · rw [Set.indicator_of_mem ((hle i t).mp h), Set.indicator_of_mem h]; rfl
    · rw [Set.indicator_of_notMem (fun hc ↦ h ((hle i t).mpr hc)), Set.indicator_of_notMem h]
  rw [ksOneSampleScaled, ksOneSampleScaled]
  congr 1
  apply le_antisymm
  · refine ProbabilityTheory.kolmogorovDist_le fun u ↦ ?_
    change |Ch07.finiteEmpiricalCDF (fun i ↦ ProbabilityTheory.cdf ν (x i)) u -
        ProbabilityTheory.cdf (volume.restrict (Set.Icc (0 : ℝ) 1)) u| ≤ _
    by_cases hu0 : u ≤ 0
    · have hc0 : ProbabilityTheory.cdf (volume.restrict (Set.Icc (0 : ℝ) 1)) u = 0 := by
        rw [cdf_uniform_eq]
        split_ifs <;> linarith
      rw [finiteEmpiricalCDF_eq_zero_of_all_lt (fun i ↦ lt_of_le_of_lt hu0 (hx i).1),
        hc0, sub_self, abs_zero]
      exact (abs_nonneg _).trans (ProbabilityTheory.abs_cdf_sub_cdf_le_kolmogorovDist _ _ 0)
    · by_cases hu1 : u < 1
      · have hcu : ProbabilityTheory.cdf (volume.restrict (Set.Icc (0 : ℝ) 1)) u = u := by
          rw [cdf_uniform_eq]
          split_ifs with h1 h2
          · exfalso; linarith
          · rfl
          · exfalso; linarith
        let t : ℝ := ν.quantile u
        have ht : ProbabilityTheory.cdf ν t = u :=
          Measure.cdf_quantile_of_noAtoms ν (not_le.mp hu0) hu1
        rw [hcu, ← ht, hF t]
        exact ProbabilityTheory.abs_cdf_sub_cdf_le_kolmogorovDist _ _ t
      · have hu1' : 1 ≤ u := not_lt.mp hu1
        have hc1 : ProbabilityTheory.cdf (volume.restrict (Set.Icc (0 : ℝ) 1)) u = 1 := by
          rw [cdf_uniform_eq]
          split_ifs <;> linarith
        rw [finiteEmpiricalCDF_eq_one_of_all_le
            (fun i ↦ (ProbabilityTheory.cdf_le_one ν (x i)).trans hu1'),
          hc1, sub_self, abs_zero]
        exact (abs_nonneg _).trans (ProbabilityTheory.abs_cdf_sub_cdf_le_kolmogorovDist _ _ 0)
  · refine ProbabilityTheory.kolmogorovDist_le fun t ↦ ?_
    change |Ch07.finiteEmpiricalCDF x t - ProbabilityTheory.cdf ν t| ≤ _
    have hct : ProbabilityTheory.cdf (volume.restrict (Set.Icc (0 : ℝ) 1))
        (ProbabilityTheory.cdf ν t) = ProbabilityTheory.cdf ν t := by
      rw [cdf_uniform_eq]
      split_ifs with h1 h2
      · exfalso
        linarith [ProbabilityTheory.cdf_nonneg ν t]
      · rfl
      · exact absurd (ProbabilityTheory.cdf_le_one ν t) h2
    calc |Ch07.finiteEmpiricalCDF x t - ProbabilityTheory.cdf ν t|
        = |Ch07.finiteEmpiricalCDF (fun i ↦ ProbabilityTheory.cdf ν (x i))
              (ProbabilityTheory.cdf ν t) -
            ProbabilityTheory.cdf (volume.restrict (Set.Icc (0 : ℝ) 1))
              (ProbabilityTheory.cdf ν t)| := by rw [hF t, hct]
      _ ≤ _ := ProbabilityTheory.abs_cdf_sub_cdf_le_kolmogorovDist _ _ (ProbabilityTheory.cdf ν t)

private lemma ae_pit_good_sample {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ν : Measure ℝ} [IsProbabilityMeasure ν] [NullSingletonClass ν]
    {X : ℕ → Ω → ℝ} (hX : ∀ i, HasLaw (X i) ν μ) (n : ℕ) :
    ∀ᵐ ω ∂μ, ∀ i : Fin (n + 1),
      0 < ProbabilityTheory.cdf ν (X i.val ω) ∧
        ProbabilityTheory.cdf ν (X i.val ω) < 1 ∧
        ν.quantile (ProbabilityTheory.cdf ν (X i.val ω)) = X i.val ω := by
  refine ae_all_iff.mpr fun i ↦ ?_
  have hgood : ∀ᵐ y ∂μ.map (X i.val),
      0 < ProbabilityTheory.cdf ν y ∧ ProbabilityTheory.cdf ν y < 1 ∧
        ν.quantile (ProbabilityTheory.cdf ν y) = y := by
    rw [(hX i.val).map_eq]
    exact ae_good_pit ν
  exact ae_of_ae_map (hX i.val).aemeasurable hgood

private lemma tendsto_measureReal_le_kolmogorovCDF_of_tendstoInDistribution
    {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : ι → Ω → ℝ} {l : Filter ι}
    (hT : TendstoInDistribution T l brownianBridgeSup (fun _ ↦ μ)
      TauCeti.standardBrownianBridgeMeasure)
    (t : ℝ) :
    Tendsto (fun i ↦ μ.real {ω | T i ω ≤ t}) l (𝓝 (kolmogorovCDF t)) := by
  have : NullSingletonClass (TauCeti.standardBrownianBridgeMeasure.map brownianBridgeSup) :=
    nullSingletonClass_map_brownianBridgeSup
  have hcdf := hT.tendsto_cdf t
  rw [brownianBridgeSup_cdf_eq_kolmogorovCDF t] at hcdf
  refine hcdf.congr fun i ↦ ?_
  have hae := hT.forall_aemeasurable i
  have : IsProbabilityMeasure (μ.map (T i)) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hae MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  rw [ProbabilityTheory.cdf_eq_real, measureReal_def, measureReal_def,
    Measure.map_apply_of_aemeasurable hae measurableSet_Iic]
  rfl

private lemma tendsto_measureReal_gt_kolmogorovCDF_of_tendstoInDistribution
    {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : ι → Ω → ℝ} {l : Filter ι}
    (hT : TendstoInDistribution T l brownianBridgeSup (fun _ ↦ μ)
      TauCeti.standardBrownianBridgeMeasure)
    (t : ℝ) :
    Tendsto (fun i ↦ μ.real {ω | t < T i ω}) l (𝓝 (1 - kolmogorovCDF t)) := by
  have hle := tendsto_measureReal_le_kolmogorovCDF_of_tendstoInDistribution hT t
  have hcompl : ∀ i, μ.real {ω | t < T i ω} = 1 - μ.real {ω | T i ω ≤ t} := fun i ↦ by
    have hae := hT.forall_aemeasurable i
    have : IsProbabilityMeasure (μ.map (T i)) :=
      ⟨by rw [Measure.map_apply_of_aemeasurable hae MeasurableSet.univ, Set.preimage_univ,
        measure_univ]⟩
    have hpre1 : μ.real {ω | t < T i ω} = (μ.map (T i)).real (Set.Ioi t) := by
      rw [measureReal_def, measureReal_def, Measure.map_apply_of_aemeasurable hae measurableSet_Ioi]
      rfl
    have hpre2 : μ.real {ω | T i ω ≤ t} = (μ.map (T i)).real (Set.Iic t) := by
      rw [measureReal_def, measureReal_def, Measure.map_apply_of_aemeasurable hae measurableSet_Iic]
      rfl
    rw [hpre1, hpre2, ← Set.compl_Iic, measureReal_compl measurableSet_Iic, measureReal_def,
      measure_univ, ENNReal.toReal_one]
  exact (tendsto_const_nhds.sub hle).congr fun i ↦ (hcompl i).symm

/-- **Two-Sample Kolmogorov–Smirnov Convergence in Distribution for Continuous Null `ν`**
(Wasserman, Theorem 15.12): for independent i.i.d. samples from any atomless probability measure
`ν`, `√((n₁ + 1)(n₂ + 1) / (n₁ + n₂ + 2)) D_{n₁+1, n₂+1}` converges in distribution to `‖B‖_∞`. -/
theorem ksTwoSampleScaled_tendstoInDistribution_brownianBridgeSup
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure ℝ} [IsProbabilityMeasure ν] [NullSingletonClass ν]
    {X₁ X₂ : ℕ → Ω → ℝ}
    (hind_X₁ : iIndepFun X₁ μ) (hind_X₂ : iIndepFun X₂ μ)
    (hind_X : IndepFun (fun ω i ↦ X₁ i ω) (fun ω j ↦ X₂ j ω) μ)
    (hX₁ : ∀ i, HasLaw (X₁ i) ν μ) (hX₂ : ∀ j, HasLaw (X₂ j) ν μ) :
    TendstoInDistribution
      (fun p : ℕ × ℕ ↦ fun ω ↦ ksTwoSampleScaled (fun i : Fin (p.fst + 1) ↦ X₁ i.val ω)
        (fun j : Fin (p.snd + 1) ↦ X₂ j.val ω))
      (atTop ×ˢ atTop) brownianBridgeSup (fun _ ↦ μ) TauCeti.standardBrownianBridgeMeasure := by
  let U : ℕ → Ω → ℝ := fun i ω ↦ ProbabilityTheory.cdf ν (X₁ i ω)
  let V : ℕ → Ω → ℝ := fun j ω ↦ ProbabilityTheory.cdf ν (X₂ j ω)
  have hcdf_meas : Measurable (ProbabilityTheory.cdf ν) := (ProbabilityTheory.cdf ν).mono.measurable
  have hpi_meas : Measurable (fun x : ℕ → ℝ ↦ fun i ↦ ProbabilityTheory.cdf ν (x i)) :=
    measurable_pi_iff.mpr fun i ↦ hcdf_meas.comp (measurable_pi_apply i)
  have hind_U : iIndepFun U μ := hind_X₁.comp (fun _ ↦ ProbabilityTheory.cdf ν) fun _ ↦ hcdf_meas
  have hind_V : iIndepFun V μ := hind_X₂.comp (fun _ ↦ ProbabilityTheory.cdf ν) fun _ ↦ hcdf_meas
  have hind_UV : IndepFun (fun ω i ↦ U i ω) (fun ω j ↦ V j ω) μ :=
    hind_X.comp hpi_meas hpi_meas
  have hU : ∀ i, HasLaw (U i) (volume.restrict (Set.Icc (0 : ℝ) 1)) μ := fun i ↦
    HasLaw.comp ⟨hcdf_meas.aemeasurable, Measure.cdf_map_eq_volume_restrict ν⟩ (hX₁ i)
  have hV : ∀ j, HasLaw (V j) (volume.restrict (Set.Icc (0 : ℝ) 1)) μ := fun j ↦
    HasLaw.comp ⟨hcdf_meas.aemeasurable, Measure.cdf_map_eq_volume_restrict ν⟩ (hX₂ j)
  have hUnif :=
    ksTwoSampleScaled_uniform_tendstoInDistribution_brownianBridgeSup hind_U hind_V hind_UV hU hV
  have hXY : ∀ p : ℕ × ℕ,
      (fun ω ↦ ksTwoSampleScaled (fun i : Fin (p.fst + 1) ↦ U i.val ω)
        (fun j : Fin (p.snd + 1) ↦ V j.val ω)) =ᵐ[μ]
      (fun ω ↦ ksTwoSampleScaled (fun i : Fin (p.fst + 1) ↦ X₁ i.val ω)
        (fun j : Fin (p.snd + 1) ↦ X₂ j.val ω)) := fun p ↦ by
    filter_upwards [ae_pit_good_sample hX₁ p.fst, ae_pit_good_sample hX₂ p.snd] with ω hω₁ hω₂
    simp only [ksTwoSampleScaled, U, V]
    rw [ksTwoSampleDist_pit_eq_of_good ν hω₁ hω₂]
  exact hUnif.congr hXY .rfl

/-- **Two-Sample Kolmogorov–Smirnov Limiting CDF Convergence** (Wasserman, Theorem 15.12):
for independent i.i.d. samples from any atomless probability measure `ν` and any `t : ℝ`,
`P(√((n₁ + 1)(n₂ + 1) / (n₁ + n₂ + 2)) D_{n₁+1, n₂+1} ≤ t) → K(t)` as `n₁, n₂ → ∞`. -/
theorem ksTwoSampleScaled_tendsto_kolmogorovCDF
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure ℝ} [IsProbabilityMeasure ν] [NullSingletonClass ν]
    {X₁ X₂ : ℕ → Ω → ℝ}
    (hind_X₁ : iIndepFun X₁ μ) (hind_X₂ : iIndepFun X₂ μ)
    (hind_X : IndepFun (fun ω i ↦ X₁ i ω) (fun ω j ↦ X₂ j ω) μ)
    (hX₁ : ∀ i, HasLaw (X₁ i) ν μ) (hX₂ : ∀ j, HasLaw (X₂ j) ν μ)
    (t : ℝ) :
    Tendsto (fun p : ℕ × ℕ ↦ μ.real
      {ω | ksTwoSampleScaled (fun i : Fin (p.fst + 1) ↦ X₁ i.val ω)
        (fun j : Fin (p.snd + 1) ↦ X₂ j.val ω) ≤ t})
      (atTop ×ˢ atTop) (𝓝 (kolmogorovCDF t)) :=
  tendsto_measureReal_le_kolmogorovCDF_of_tendstoInDistribution
    (ksTwoSampleScaled_tendstoInDistribution_brownianBridgeSup hind_X₁ hind_X₂ hind_X hX₁ hX₂) t

/-- **Sequential Two-Sample Kolmogorov–Smirnov Limiting CDF Convergence** (Wasserman, Theorem
15.12): along any sequences `n₁ k → ∞`, `n₂ k → ∞`, the scaled two-sample KS CDF converges pointwise
to `kolmogorovCDF t`. -/
theorem ksTwoSampleScaled_seq_tendsto_kolmogorovCDF
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure ℝ} [IsProbabilityMeasure ν] [NullSingletonClass ν]
    {X₁ X₂ : ℕ → Ω → ℝ}
    (hind_X₁ : iIndepFun X₁ μ) (hind_X₂ : iIndepFun X₂ μ)
    (hind_X : IndepFun (fun ω i ↦ X₁ i ω) (fun ω j ↦ X₂ j ω) μ)
    (hX₁ : ∀ i, HasLaw (X₁ i) ν μ) (hX₂ : ∀ j, HasLaw (X₂ j) ν μ)
    {n₁ n₂ : ℕ → ℕ} (hn₁ : Tendsto n₁ atTop atTop) (hn₂ : Tendsto n₂ atTop atTop)
    (t : ℝ) :
    Tendsto (fun k ↦ μ.real
      {ω | ksTwoSampleScaled (fun i : Fin (n₁ k + 1) ↦ X₁ i.val ω)
        (fun j : Fin (n₂ k + 1) ↦ X₂ j.val ω) ≤ t})
      atTop (𝓝 (kolmogorovCDF t)) := by
  refine ((ksTwoSampleScaled_tendsto_kolmogorovCDF hind_X₁ hind_X₂ hind_X hX₁ hX₂ t).comp
    (hn₁.prodMk hn₂)).congr fun k ↦ ?_
  dsimp only [Function.comp_apply]

/-- **Two-Sample Kolmogorov–Smirnov Asymptotic Tail Probability** (Wasserman, Theorem 15.12):
under the null hypothesis `H₀ : F₁ = F₂ = ν`, the exceedance probability satisfies
`P(√((n₁ + 1)(n₂ + 1) / (n₁ + n₂ + 2)) D_{n₁+1, n₂+1} > t) → 1 - K(t)`. -/
theorem ksTwoSample_asymptotic_tail
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure ℝ} [IsProbabilityMeasure ν] [NullSingletonClass ν]
    {X₁ X₂ : ℕ → Ω → ℝ}
    (hind_X₁ : iIndepFun X₁ μ) (hind_X₂ : iIndepFun X₂ μ)
    (hind_X : IndepFun (fun ω i ↦ X₁ i ω) (fun ω j ↦ X₂ j ω) μ)
    (hX₁ : ∀ i, HasLaw (X₁ i) ν μ) (hX₂ : ∀ j, HasLaw (X₂ j) ν μ)
    (t : ℝ) :
    Tendsto (fun p : ℕ × ℕ ↦ μ.real
      {ω | t < ksTwoSampleScaled (fun i : Fin (p.fst + 1) ↦ X₁ i.val ω)
        (fun j : Fin (p.snd + 1) ↦ X₂ j.val ω)})
      (atTop ×ˢ atTop) (𝓝 (1 - kolmogorovCDF t)) :=
  tendsto_measureReal_gt_kolmogorovCDF_of_tendstoInDistribution
    (ksTwoSampleScaled_tendstoInDistribution_brownianBridgeSup hind_X₁ hind_X₂ hind_X hX₁ hX₂) t

/-- **Two-Sample Kolmogorov–Smirnov Asymptotic Level-`α` Test** (Wasserman, Theorem 15.12):
when `t` is the `(1 - α)` quantile of the Kolmogorov distribution (`kolmogorovCDF t = 1 - α`),
rejecting `H₀` when `√((n₁ + 1)(n₂ + 1) / (n₁ + n₂ + 2)) D_{n₁+1, n₂+1} > t` has asymptotic
type I error probability `α`. -/
theorem ksTwoSample_asymptotic_level
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure ℝ} [IsProbabilityMeasure ν] [NullSingletonClass ν]
    {X₁ X₂ : ℕ → Ω → ℝ}
    (hind_X₁ : iIndepFun X₁ μ) (hind_X₂ : iIndepFun X₂ μ)
    (hind_X : IndepFun (fun ω i ↦ X₁ i ω) (fun ω j ↦ X₂ j ω) μ)
    (hX₁ : ∀ i, HasLaw (X₁ i) ν μ) (hX₂ : ∀ j, HasLaw (X₂ j) ν μ)
    {α t : ℝ} (ht : kolmogorovCDF t = 1 - α) :
    Tendsto (fun p : ℕ × ℕ ↦ μ.real
      {ω | t < ksTwoSampleScaled (fun i : Fin (p.fst + 1) ↦ X₁ i.val ω)
        (fun j : Fin (p.snd + 1) ↦ X₂ j.val ω)})
      (atTop ×ˢ atTop) (𝓝 α) := by
  have h := ksTwoSample_asymptotic_tail hind_X₁ hind_X₂ hind_X hX₁ hX₂ t
  rwa [ht, sub_sub_cancel] at h

/-- **One-Sample Kolmogorov–Smirnov Convergence in Distribution for Continuous `ν`**:
for i.i.d. samples from any atomless probability measure `ν`,
`√(n + 1) sup_x |F̂_{n+1}(x) - F_ν(x)|` converges in distribution to `‖B‖_∞`. -/
theorem ksOneSampleScaled_tendstoInDistribution_brownianBridgeSup
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure ℝ} [IsProbabilityMeasure ν] [NullSingletonClass ν]
    {X : ℕ → Ω → ℝ} (hind_X : iIndepFun X μ) (hX : ∀ i, HasLaw (X i) ν μ) :
    TendstoInDistribution
      (fun n ω ↦ ksOneSampleScaled (fun i : Fin (n + 1) ↦ X i.val ω) ν)
      atTop brownianBridgeSup (fun _ ↦ μ) TauCeti.standardBrownianBridgeMeasure := by
  let U : ℕ → Ω → ℝ := fun i ω ↦ ProbabilityTheory.cdf ν (X i ω)
  have hcdf_meas : Measurable (ProbabilityTheory.cdf ν) := (ProbabilityTheory.cdf ν).mono.measurable
  have hind_U : iIndepFun U μ := hind_X.comp (fun _ ↦ ProbabilityTheory.cdf ν) fun _ ↦ hcdf_meas
  have hU : ∀ i, HasLaw (U i) (volume.restrict (Set.Icc (0 : ℝ) 1)) μ := fun i ↦
    HasLaw.comp ⟨hcdf_meas.aemeasurable, Measure.cdf_map_eq_volume_restrict ν⟩ (hX i)
  have hUnif := ksOneSampleScaled_uniform_tendstoInDistribution_brownianBridgeSup hind_U hU
  have hXY : ∀ n : ℕ,
      (fun ω ↦ ksOneSampleScaled (fun i : Fin (n + 1) ↦ U i.val ω)
        (volume.restrict (Set.Icc (0 : ℝ) 1))) =ᵐ[μ]
      (fun ω ↦ ksOneSampleScaled (fun i : Fin (n + 1) ↦ X i.val ω) ν) := fun n ↦ by
    filter_upwards [ae_pit_good_sample hX n] with ω hω
    simpa only [U] using ksOneSampleScaled_pit_eq_of_good ν hω
  exact hUnif.congr hXY .rfl

/-- **One-Sample Kolmogorov–Smirnov Limiting CDF Convergence**:
for i.i.d. samples from any atomless probability measure `ν` and any `t : ℝ`,
`P(√(n + 1) sup_x |F̂_{n+1}(x) - F_ν(x)| ≤ t) → K(t)` as `n → ∞`. -/
theorem ksOneSampleScaled_tendsto_kolmogorovCDF
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure ℝ} [IsProbabilityMeasure ν] [NullSingletonClass ν]
    {X : ℕ → Ω → ℝ} (hind_X : iIndepFun X μ) (hX : ∀ i, HasLaw (X i) ν μ) (t : ℝ) :
    Tendsto (fun n ↦ μ.real
      {ω | ksOneSampleScaled (fun i : Fin (n + 1) ↦ X i.val ω) ν ≤ t})
      atTop (𝓝 (kolmogorovCDF t)) :=
  tendsto_measureReal_le_kolmogorovCDF_of_tendstoInDistribution
    (ksOneSampleScaled_tendstoInDistribution_brownianBridgeSup hind_X hX) t

end TwoSampleKSLimit

end AllOfStatistics.Ch15
