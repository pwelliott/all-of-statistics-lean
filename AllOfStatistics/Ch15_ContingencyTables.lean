/-
Copyright (c) 2026 All of Statistics Formalization Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: All of Statistics Formalization Contributors
-/
module

public import AllOfStatistics.Ch05_Convergence
public import AllOfStatistics.Ch07_EmpiricalCDF
public import AllOfStatistics.Ch14_Multivariate
public import AllOfStatistics.Ch19_LogLinearModels
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Probability.Cdf.KolmogorovDist
public import TauCeti.Probability.Distributions.Gaussian.ChiSquared

import AllOfStatistics.Ch01_Probability
import AllOfStatistics.Ch02_RandomVariables
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Logic.Equiv.Fin.Basic
import TauCeti.LinearAlgebra.Matrix.PosDef.Basic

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
* `AllOfStatistics.Ch15.ksTwoSampleDist_le_add_kolmogorovDist`: two-sample KS triangle bound via
  one-sample KS/DKW errors (Wasserman, Theorem 15.12).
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
(Wasserman, Theorems 15.3 & 15.9):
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
(Wasserman, Theorems 15.4 & 15.9):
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

end AllOfStatistics.Ch15
