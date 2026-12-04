# All of Statistics in Lean 4

[![Lean CI](https://github.com/pwelliott/all-of-statistics-lean/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/pwelliott/all-of-statistics-lean/actions/workflows/lean_action_ci.yml)
[![Blueprint](https://github.com/pwelliott/all-of-statistics-lean/actions/workflows/blueprint.yml/badge.svg)](https://pwelliott.github.io/all-of-statistics-lean/)

A Lean 4 formalization of Larry Wasserman's *All of Statistics: A Concise Course in Statistical Inference*, built on **[Tau Ceti](https://github.com/TauCetiProject/TauCeti)** and **[Mathlib](https://github.com/leanprover-community/mathlib4)**, with a [`leanblueprint`](https://github.com/PatrickMassot/leanblueprint) companion.

<!-- BEGIN GENERATED: status (scripts/gen_docs.py) -->
<p align="center">
  <img src="docs/progress.svg" alt="Formalization progress: 200 of 244 numbered results proved, 44 partial, 0 not yet formalized" width="820">
</p>

<p align="center"><b>200 / 244</b> numbered definitions, lemmas &amp; theorems proved (82%) · <b>44</b> partial · <b>0</b> not yet formalized</p>
<!-- END GENERATED: status -->

<p align="center">
  <a href="#full-index"><b>📑 Full index</b></a> ·
  <a href="https://pwelliott.github.io/all-of-statistics-lean/"><b>Blueprint</b></a> ·
  <a href="https://pwelliott.github.io/all-of-statistics-lean/dep_graph_document.html"><b>Dependency graph</b></a> ·
  <a href="FIDELITY.md"><b>Fidelity notes</b></a> ·
  <a href="ROADMAP.md"><b>Roadmap</b></a> ·
  <a href="CONTRIBUTING.md"><b>Contributing</b></a>
</p>

## How it's verified

- **Statements are checked by people.** Every definition and theorem statement is reviewed side by side against the textbook, with regularity conditions and Mathlib/Tau Ceti conventions stated explicitly. An item is marked ✅ only when the Lean statement matches the book without gaps; anything weaker is 🚧 and explained in [`FIDELITY.md`](FIDELITY.md).
- **Proofs are checked by Lean.** CI builds everything with warnings as errors, replays it through the kernel, and audits axioms: zero `sorry`, standard axioms only.
- **Existing library results are reused.** Where a theorem already exists in Mathlib or Tau Ceti (e.g. Cramér–Rao, Neyman–Pearson, Benjamini–Hochberg, James–Stein, the multivariate CLT), Wasserman's statement is bridged to it; otherwise it is proved here.

## Quick start

Requires [elan](https://github.com/leanprover/elan) and, for editing, VS Code with the [Lean 4 extension](https://marketplace.visualstudio.com/items?itemName=leanprover.lean4).

```bash
git clone https://github.com/pwelliott/all-of-statistics-lean.git
cd all-of-statistics-lean
lake build
```

Each chapter is a single module, `AllOfStatistics/ChNN_<Topic>.lean`. See [`CONTRIBUTING.md`](CONTRIBUTING.md) for the Tau Ceti cache, the blueprint, and how to update this README.

## Progress by chapter

<!-- BEGIN GENERATED: progress-table (scripts/gen_docs.py) -->
Click a chapter to jump to its entries in the [full index](#full-index). ✅ proved · 🚧 partial (see [`FIDELITY.md`](FIDELITY.md)) · ⬜ not yet formalized.

| Ch. | Title | Progress | ✅ | 🚧 | ⬜ | Total |
| ---: | --- | --- | :---: | :---: | :---: | :---: |
| | **Part I: Probability** | | | | | |
| 1 | [Probability](#ch-01) | 🟩🟩🟩🟩🟩🟩🟩🟩🟩🟩 | 8 | 0 | 0 | 8 |
| 2 | [Random Variables](#ch-02) | 🟩🟩🟩🟩🟩🟩🟩🟩🟩🟨 | 18 | 2 | 0 | 20 |
| 3 | [Expectation](#ch-03) | 🟩🟩🟩🟩🟩🟩🟩🟩🟩🟩 | 19 | 0 | 0 | 19 |
| 4 | [Inequalities](#ch-04) | 🟩🟩🟩🟩🟩🟩🟩🟩🟩🟩 | 7 | 0 | 0 | 7 |
| 5 | [Convergence of Random Variables](#ch-05) | 🟩🟩🟩🟩🟩🟩🟩🟩🟩🟩 | 15 | 0 | 0 | 15 |
| | **Part II: Statistical Inference** | | | | | |
| 6 | [Models, Statistical Inference and Learning](#ch-06) | 🟩🟩🟩🟩🟩🟩🟨🟨🟨🟨 | 3 | 2 | 0 | 5 |
| 7 | [Estimating the CDF and Statistical Functionals](#ch-07) | 🟩🟩🟩🟩🟩🟩🟩🟩🟩🟨 | 6 | 1 | 0 | 7 |
| 8 | [The Bootstrap](#ch-08) | 🟨🟨🟨🟨🟨🟨🟨🟨🟨🟨 | 0 | 1 | 0 | 1 |
| 9 | [Parametric Inference](#ch-09) | 🟩🟩🟩🟩🟩🟩🟩🟩🟩🟩 | 20 | 1 | 0 | 21 |
| 10 | [Hypothesis Testing and p-values](#ch-10) | 🟩🟩🟩🟩🟩🟨🟨🟨🟨🟨 | 9 | 8 | 0 | 17 |
| 11 | [Bayesian Inference](#ch-11) | 🟨🟨🟨🟨🟨🟨🟨🟨🟨🟨 | 0 | 1 | 0 | 1 |
| 12 | [Statistical Decision Theory](#ch-12) | 🟩🟩🟩🟩🟩🟩🟩🟩🟨🟨 | 11 | 3 | 0 | 14 |
| | **Part III: Statistical Models and Methods** | | | | | |
| 13 | [Linear and Logistic Regression](#ch-13) | 🟩🟩🟩🟩🟩🟩🟩🟩🟩🟩 | 10 | 0 | 0 | 10 |
| 14 | [Multivariate Models](#ch-14) | 🟩🟩🟨🟨🟨🟨🟨🟨🟨🟨 | 1 | 5 | 0 | 6 |
| 15 | [Inference About Independence](#ch-15) | 🟩🟩🟩🟩🟩🟩🟩🟩🟩🟨 | 8 | 1 | 0 | 9 |
| 16 | [Causal Inference](#ch-16) | 🟩🟩🟩🟩🟩🟩🟩🟩🟩🟩 | 4 | 0 | 0 | 4 |
| 17 | [Directed Graphs and Conditional Independence](#ch-17) | 🟩🟩🟩🟩🟩🟩🟩🟩🟩🟩 | 6 | 0 | 0 | 6 |
| 18 | [Undirected Graphs](#ch-18) | 🟩🟩🟩🟩🟩🟩🟩🟩🟩🟩 | 2 | 0 | 0 | 2 |
| 19 | [Log-Linear Models](#ch-19) | 🟩🟩🟩🟩🟩🟩🟩🟩🟩🟩 | 8 | 0 | 0 | 8 |
| 20 | [Nonparametric Curve Estimation](#ch-20) | 🟩🟩🟩🟩🟩🟩🟩🟨🟨🟨 | 10 | 5 | 0 | 15 |
| 21 | [Smoothing Using Orthogonal Functions](#ch-21) | 🟩🟩🟩🟩🟩🟩🟩🟩🟨🟨 | 6 | 2 | 0 | 8 |
| 22 | [Classification](#ch-22) | 🟩🟩🟩🟩🟩🟩🟩🟩🟩🟨 | 15 | 2 | 0 | 17 |
| 23 | [Probability Redux: Stochastic Processes](#ch-23) | 🟩🟩🟩🟩🟩🟩🟨🟨🟨🟨 | 13 | 10 | 0 | 23 |
| 24 | [Simulation Methods](#ch-24) | 🟩🟩🟩🟩🟩🟩🟩🟩🟩🟩 | 1 | 0 | 0 | 1 |
| | **All chapters** | 🟩🟩🟩🟩🟩🟩🟩🟩🟨🟨 | **200** | **44** | **0** | **244** |
<!-- END GENERATED: progress-table -->

## License

[Apache 2.0](LICENSE), the same as Mathlib. Item references (e.g. Theorem 5.8) follow the numbering in Wasserman's textbook.

## Full index

<!-- BEGIN GENERATED: full-index (scripts/gen_docs.py) -->
Every numbered **Definition**, **Lemma** and **Theorem** in Wasserman's *All of Statistics* (Chapters 1–24), with links to the Lean declarations that formalize it. Rows whose reference is not a plain number (e.g. `§2.2`) are unnumbered supporting results and are not counted in the totals. Informal examples, rules of thumb and exercises are omitted.

> [!NOTE]
> This section is generated from [`docs/index.json`](docs/index.json) by [`scripts/gen_docs.py`](scripts/gen_docs.py). Edit the JSON, not this README — see [`CONTRIBUTING.md`](CONTRIBUTING.md#updating-the-index-and-progress-chart).

### Part I: Probability

<a id="ch-01"></a>

#### Chapter 1: Probability

8/8 proved · 1 supporting result · Module: [`AllOfStatistics/Ch01_Probability.lean`](AllOfStatistics/Ch01_Probability.lean) — Probability axioms, inclusion–exclusion, Boole bounds, continuity, independence, Law of Total Probability, Bayes' Theorem, First Borel–Cantelli.

| Ref | Kind | Name / Topic | Status | Lean |
| --- | --- | --- | --- | --- |
| 1.5 | Definition | Probability distribution axioms (P ≥ 0, P(Ω) = 1, countable additivity) | ✅ Proved | [`prob_empty`](AllOfStatistics/Ch01_Probability.lean#L48), [`prob_mono`](AllOfStatistics/Ch01_Probability.lean#L54), [`prob_le_one`](AllOfStatistics/Ch01_Probability.lean#L59) (Via `IsProbabilityMeasure` + derived consequences) |
| 1.6 | Lemma | Complement, empty set, monotonicity, inclusion–exclusion & Boole bounds | ✅ Proved | [`prob_compl`](AllOfStatistics/Ch01_Probability.lean#L64), [`prob_union_add_inter`](AllOfStatistics/Ch01_Probability.lean#L71), [`prob_union_real_eq_add_sub`](AllOfStatistics/Ch01_Probability.lean#L78), [`prob_union_le`](AllOfStatistics/Ch01_Probability.lean#L85), [`prob_biUnion_le`](AllOfStatistics/Ch01_Probability.lean#L92), [`prob_iUnion_le`](AllOfStatistics/Ch01_Probability.lean#L99) |
| 1.8 | Theorem | Continuity of probabilities from below and above | ✅ Proved | [`tendsto_prob_iUnion_of_monotone`](AllOfStatistics/Ch01_Probability.lean#L111), [`tendsto_prob_iInter_of_antitone`](AllOfStatistics/Ch01_Probability.lean#L118) |
| 1.9 | Definition | Independent events (pairwise and mutual) | ✅ Proved | [`prob_inter_eq_mul_of_indepSet`](AllOfStatistics/Ch01_Probability.lean#L131), [`indepSet_compl_right`](AllOfStatistics/Ch01_Probability.lean#L137), [`indepSet_compl_left`](AllOfStatistics/Ch01_Probability.lean#L146) (Via `ProbabilityTheory.IndepSet` + complement closure) |
| 1.12 | Definition | Conditional probability P(A \| B) | ✅ Proved | [`prob_inter_eq_cond_mul`](AllOfStatistics/Ch01_Probability.lean#L167) (Via `ProbabilityTheory.cond`) |
| 1.14 | Lemma | Independence conditioning P(A \| B) = P(A) & multiplication rule | ✅ Proved | [`prob_cond_eq_of_indepSet`](AllOfStatistics/Ch01_Probability.lean#L156), [`prob_inter_eq_cond_mul`](AllOfStatistics/Ch01_Probability.lean#L167) |
| 1.16 | Theorem | Law of Total Probability | ✅ Proved | [`law_of_total_probability_two`](AllOfStatistics/Ch01_Probability.lean#L174), [`law_of_total_probability_finset`](AllOfStatistics/Ch01_Probability.lean#L220), [`law_of_total_probability_countable`](AllOfStatistics/Ch01_Probability.lean#L183) |
| 1.17 | Theorem | Bayes' Theorem | ✅ Proved | [`bayes_theorem`](AllOfStatistics/Ch01_Probability.lean#L240), [`bayes_theorem_finset`](AllOfStatistics/Ch01_Probability.lean#L251) |
| Ch. 1 (extra) | Lemma | First Borel–Cantelli Lemma (∑ P(A_n) < ∞ ⇒ P(limsup A_n) = 0) | ✅ Proved | [`prob_limsup_eq_zero_of_tsum_lt_top`](AllOfStatistics/Ch01_Probability.lean#L266) |

<a id="ch-02"></a>

#### Chapter 2: Random Variables

18/20 proved, 2 partial · 3 supporting results · Module: [`AllOfStatistics/Ch02_RandomVariables.lean`](AllOfStatistics/Ch02_RandomVariables.lean) — Random variables, CDF characterization (incl. Stieltjes converse), PMFs, continuous & discrete joint/marginal/conditional distributions, quantile functions, inverse transform sampling, named distribution closures, independence factorization, rectangle factorization converse, density transformations, i.i.d. samples.

| Ref | Kind | Name / Topic | Status | Lean |
| --- | --- | --- | --- | --- |
| 2.1 | Definition | Random variable X : Ω → ℝ | ✅ Proved | [`IsRandomVariable`](AllOfStatistics/Ch02_RandomVariables.lean#L146), [`isRandomVariable_iff_preimage_Iic`](AllOfStatistics/Ch02_RandomVariables.lean#L152) |
| 2.5 | Definition | Cumulative distribution function (CDF) F_X(x) = P(X ≤ x) | ✅ Proved | [`cdf_eq_real`](AllOfStatistics/Ch02_RandomVariables.lean#L60) (Via `ProbabilityTheory.cdf`) |
| 2.7 | Theorem | Uniqueness of probability distribution determined by CDF | ✅ Proved | [`eq_of_cdf`](AllOfStatistics/Ch02_RandomVariables.lean#L66) |
| 2.8 | Theorem | Characterization of a CDF (nondecreasing, limits 0/1, right-continuous) | ✅ Proved | [`cdf_mono`](AllOfStatistics/Ch02_RandomVariables.lean#L72), [`cdf_right_continuous`](AllOfStatistics/Ch02_RandomVariables.lean#L77), [`cdf_tendsto_atBot`](AllOfStatistics/Ch02_RandomVariables.lean#L83), [`cdf_tendsto_atTop`](AllOfStatistics/Ch02_RandomVariables.lean#L89), [`exists_unique_measure_cdf_eq`](AllOfStatistics/Ch02_RandomVariables.lean#L171), [`cdf_characterization`](AllOfStatistics/Ch02_RandomVariables.lean#L189) |
| 2.9 | Definition | Discrete random variable & probability mass function (PMF) | ✅ Proved | [`pmf`](AllOfStatistics/Ch02_RandomVariables.lean#L533), [`IsDiscreteRV`](AllOfStatistics/Ch02_RandomVariables.lean#L539), [`hasSum_pmf_of_countable_support`](AllOfStatistics/Ch02_RandomVariables.lean#L563), [`tsum_pmf_of_countable_support`](AllOfStatistics/Ch02_RandomVariables.lean#L594) |
| 2.11 | Definition | Continuous random variable & probability density function (PDF) | ✅ Proved | [`cdf_continuous_of_hasDensity`](AllOfStatistics/Ch02_RandomVariables.lean#L113), [`cdf_sub_eq_integral_of_hasDensity`](AllOfStatistics/Ch02_RandomVariables.lean#L121), [`prob_Ioc_eq_integral_of_hasDensity`](AllOfStatistics/Ch02_RandomVariables.lean#L130), [`hasDerivAt_cdf_of_hasDensity`](AllOfStatistics/Ch02_RandomVariables.lean#L138) (Via `TauCeti.HasDensity`) |
| 2.15 | Lemma | Point-mass jumps, interval probabilities & upper tails via CDF | ✅ Proved | [`prob_Ioc_eq_cdf_sub`](AllOfStatistics/Ch02_RandomVariables.lean#L95), [`prob_Ioi_eq_one_sub_cdf`](AllOfStatistics/Ch02_RandomVariables.lean#L102), [`prob_singleton_eq_cdf_sub_leftLim`](AllOfStatistics/Ch02_RandomVariables.lean#L108) |
| 2.16 | Definition | Inverse CDF / quantile function F⁻¹(q) & equality in distribution | ✅ Proved | [`quantile_le_iff_le_cdf`](AllOfStatistics/Ch02_RandomVariables.lean#L210) (Via `Measure.quantile`) |
| 2.19 | Definition | Joint PDF of bivariate continuous random variables (X, Y) | ✅ Proved | [`HasJointPDF`](AllOfStatistics/Ch02_RandomVariables.lean#L699), [`prob_mem_prod_eq_integral_jointPDF`](AllOfStatistics/Ch02_RandomVariables.lean#L705), [`hasDensity_prod_of_indepFun`](AllOfStatistics/Ch02_RandomVariables.lean#L364) |
| 2.23 | Definition | Marginal PMFs for discrete (X, Y) | ✅ Proved | [`jointPMF`](AllOfStatistics/Ch02_RandomVariables.lean#L602), [`marginalPMF_fst_eq_tsum`](AllOfStatistics/Ch02_RandomVariables.lean#L609), [`marginalPMF_snd_eq_tsum`](AllOfStatistics/Ch02_RandomVariables.lean#L641) |
| 2.25 | Definition | Marginal PDFs for continuous (X, Y) | ✅ Proved | [`marginalPDF_fst`](AllOfStatistics/Ch02_RandomVariables.lean#L716), [`marginalPDF_snd`](AllOfStatistics/Ch02_RandomVariables.lean#L720), [`hasDensity_fst_marginalPDF`](AllOfStatistics/Ch02_RandomVariables.lean#L724), [`hasDensity_snd_marginalPDF`](AllOfStatistics/Ch02_RandomVariables.lean#L760) |
| 2.29 | Definition | Independent random variables | ✅ Proved | [`indepFun_iff_map_prod_eq_prod_map`](AllOfStatistics/Ch02_RandomVariables.lean#L336), [`cdf_joint_eq_mul_of_indepFun`](AllOfStatistics/Ch02_RandomVariables.lean#L346) |
| 2.30 | Theorem | Factorization of joint PDF iff random variables are independent | ✅ Proved | [`hasDensity_prod_of_indepFun`](AllOfStatistics/Ch02_RandomVariables.lean#L364), [`hasDensity_pi_of_iIndepFun`](AllOfStatistics/Ch02_RandomVariables.lean#L393), [`indepFun_of_hasDensity_prod`](AllOfStatistics/Ch02_RandomVariables.lean#L817), [`indepFun_iff_hasDensity_prod`](AllOfStatistics/Ch02_RandomVariables.lean#L841) |
| 2.33 | Theorem | Product factorization f(x,y) = g(x)h(y) on a rectangle implies independence | ✅ Proved | [`indepFun_of_hasDensity_mul`](AllOfStatistics/Ch02_RandomVariables.lean#L857), [`indepFun_of_hasDensity_mul_on_rect`](AllOfStatistics/Ch02_RandomVariables.lean#L974) |
| 2.35 | Definition | Conditional PMF f_{X\|Y}(x \| y) | ✅ Proved | [`condPMF`](AllOfStatistics/Ch02_RandomVariables.lean#L674), [`condPMF_nonneg`](AllOfStatistics/Ch02_RandomVariables.lean#L679), [`tsum_condPMF_eq_one`](AllOfStatistics/Ch02_RandomVariables.lean#L687) |
| 2.36 | Definition | Conditional PDF f_{X\|Y}(x \| y) | ✅ Proved | [`condPDF`](AllOfStatistics/Ch02_RandomVariables.lean#L801), [`condPDF_nonneg`](AllOfStatistics/Ch02_RandomVariables.lean#L804), [`integral_condPDF_eq_one`](AllOfStatistics/Ch02_RandomVariables.lean#L808) |
| 2.41 | Definition | Independent and identically distributed (i.i.d.) random sample | ✅ Proved | [`IsIIDSample`](AllOfStatistics/Ch02_RandomVariables.lean#L998), [`isIIDSample_iff_identDistrib`](AllOfStatistics/Ch02_RandomVariables.lean#L1011), [`IsIIDSample.map_fun_eq_pi`](AllOfStatistics/Ch02_RandomVariables.lean#L1017) |
| 2.42 | Lemma | Multinomial marginal distribution is Binomial(n, p_j) | ✅ Proved | [`multinomial_marginal_binomial`](AllOfStatistics/Ch14_Multivariate.lean#L708) |
| 2.43 | Theorem | Multivariate Normal affine representation X = μ + Σ^{1/2} Z & standardization | 🚧 Partial | [`mvn_eq_add_sqrt_stdGaussian`](AllOfStatistics/Ch14_Multivariate.lean#L225) (Forward representation proved; standardization & χ²_k pending; [details](FIDELITY.md#ref-243)) |
| 2.44 | Theorem | Multivariate Normal marginal, conditional & linear-transform distributions | 🚧 Partial | [`mvn_affine`](AllOfStatistics/Ch14_Multivariate.lean#L207), [`mvn_linear`](AllOfStatistics/Ch14_Multivariate.lean#L216), [`mvn_marginal_coord`](AllOfStatistics/Ch14_Multivariate.lean#L251), [`mvn_indep_block_iff`](AllOfStatistics/Ch14_Multivariate.lean#L259) (Affine/linear transforms, marginals & block independence proved; conditional MVN pending; [details](FIDELITY.md#ref-244)) |
| §2.2 / §2.11 | Theorem | Inverse transform sampling & probability integral transform | ✅ Proved | [`inverse_transform_sampling`](AllOfStatistics/Ch02_RandomVariables.lean#L217), [`hasLaw_quantile_of_isUniform`](AllOfStatistics/Ch02_RandomVariables.lean#L223), [`probability_integral_transform`](AllOfStatistics/Ch02_RandomVariables.lean#L239) |
| §2.4–2.5 | Theorem | Affine/convolution closures of Gaussian, Poisson & Binomial laws | ✅ Proved | [`gaussianReal_map_affine`](AllOfStatistics/Ch02_RandomVariables.lean#L252), [`hasLaw_add_gaussianReal`](AllOfStatistics/Ch02_RandomVariables.lean#L263), [`poissonMeasure_conv`](AllOfStatistics/Ch02_RandomVariables.lean#L273), [`hasLaw_add_poissonMeasure`](AllOfStatistics/Ch02_RandomVariables.lean#L279), [`binomial_conv`](AllOfStatistics/Ch02_RandomVariables.lean#L296), [`hasLaw_add_binomial`](AllOfStatistics/Ch02_RandomVariables.lean#L302) |
| §2.11 | Theorem | CDFs & densities under strictly monotone, affine & smooth transforms | ✅ Proved | [`cdf_strictMono_transform`](AllOfStatistics/Ch02_RandomVariables.lean#L409), [`cdf_orderIso_transform`](AllOfStatistics/Ch02_RandomVariables.lean#L441), [`hasDensity_affine_of_hasDensity`](AllOfStatistics/Ch02_RandomVariables.lean#L449), [`hasDensity_map_equiv_of_hasDerivAt`](AllOfStatistics/Ch02_RandomVariables.lean#L479) |

<a id="ch-03"></a>

#### Chapter 3: Expectation

19/19 proved · 2 supporting results · Module: [`AllOfStatistics/Ch03_Expectation.lean`](AllOfStatistics/Ch03_Expectation.lean) — Expectation, moment existence monotonicity, LOTUS, linearity, variance/sd/covariance/correlation (incl. `|ρ| = 1` affine iff & weighted sums), sample moments, conditional expectation/variance & Eve's law, MGFs & uniqueness, covariance matrix positivity.

| Ref | Kind | Name / Topic | Status | Lean |
| --- | --- | --- | --- | --- |
| 3.1 | Definition | Expected value (mean / first moment) of X | ✅ Proved | [`expectation`](AllOfStatistics/Ch03_Expectation.lean#L342), [`expectation_eq_integral`](AllOfStatistics/Ch03_Expectation.lean#L346), [`expectation_continuous_eq_integral`](AllOfStatistics/Ch03_Expectation.lean#L353), [`expectation_discrete_eq_tsum`](AllOfStatistics/Ch03_Expectation.lean#L362), [`expectation_indicator`](AllOfStatistics/Ch03_Expectation.lean#L96) |
| 3.6 | Theorem | Rule of the Lazy Statistician (LOTUS): E[r(X)] = ∫ r(x) dF_X(x) | ✅ Proved | [`lotus_pushforward`](AllOfStatistics/Ch03_Expectation.lean#L67), [`lotus_hasDensity`](AllOfStatistics/Ch03_Expectation.lean#L76), [`lotus_hasDensity_mul`](AllOfStatistics/Ch03_Expectation.lean#L87) |
| 3.10 | Theorem | Existence of k-th moment implies existence of lower j-th moments | ✅ Proved | [`memLp_of_memLp_ge`](AllOfStatistics/Ch03_Expectation.lean#L399), [`integrable_abs_pow_of_le`](AllOfStatistics/Ch03_Expectation.lean#L406) |
| 3.11 | Theorem | Linearity of expectation E[∑ a_i X_i] = ∑ a_i E[X_i] | ✅ Proved | [`expectation_affine`](AllOfStatistics/Ch03_Expectation.lean#L104), [`expectation_finset_sum`](AllOfStatistics/Ch03_Expectation.lean#L113) |
| 3.13 | Theorem | Expectation of product of independent random variables | ✅ Proved | [`expectation_mul_of_indepFun`](AllOfStatistics/Ch03_Expectation.lean#L122) |
| 3.14 | Definition | Variance σ² = E[(X - μ)²] and standard deviation | ✅ Proved | [`stdDev`](AllOfStatistics/Ch03_Expectation.lean#L422), [`variance_eq_sub_sq`](AllOfStatistics/Ch03_Expectation.lean#L135), [`variance_eq_integral_sq_sub_mean`](AllOfStatistics/Ch03_Expectation.lean#L439) |
| 3.15 | Theorem | Variance identities: V(X) = E[X²] - μ², V(aX+b) = a²V(X), independent sums | ✅ Proved | [`variance_eq_sub_sq`](AllOfStatistics/Ch03_Expectation.lean#L135), [`variance_affine`](AllOfStatistics/Ch03_Expectation.lean#L144), [`variance_finset_sum_of_indep`](AllOfStatistics/Ch03_Expectation.lean#L176) |
| 3.17 | Theorem | Sample mean E[X̄_n] = μ, V(X̄_n) = σ²/n & sample variance E[S_n²] = σ² | ✅ Proved | [`integral_sampleMean_pi`](AllOfStatistics/Ch03_Expectation.lean#L229), [`variance_sampleMean_pi`](AllOfStatistics/Ch03_Expectation.lean#L238), [`integral_sampleVariance_pi`](AllOfStatistics/Ch03_Expectation.lean#L248), [`sampleVariance`](AllOfStatistics/Ch03_Expectation.lean#L223) |
| 3.18 | Definition | Covariance Cov(X, Y) and Pearson correlation ρ(X, Y) | ✅ Proved | [`correlation`](AllOfStatistics/Ch03_Expectation.lean#L200) |
| 3.19 | Theorem | Covariance identity, \|ρ(X,Y)\| ≤ 1, linear ρ = ±1 & independent zero covariance | ✅ Proved | [`covariance_eq_sub`](AllOfStatistics/Ch03_Expectation.lean#L152), [`covariance_eq_zero_of_indepFun`](AllOfStatistics/Ch03_Expectation.lean#L159), [`abs_covariance_le_sqrt_mul`](AllOfStatistics/Ch03_Expectation.lean#L187), [`abs_correlation_le_one`](AllOfStatistics/Ch03_Expectation.lean#L208), [`abs_correlation_eq_one_iff`](AllOfStatistics/Ch03_Expectation.lean#L471), [`correlation_eq_one_iff`](AllOfStatistics/Ch03_Expectation.lean#L509), [`correlation_eq_neg_one_iff`](AllOfStatistics/Ch03_Expectation.lean#L527) |
| 3.20 | Theorem | Variance of sums/differences and general linear combinations with Cov(X_i, X_j) | ✅ Proved | [`variance_add`](AllOfStatistics/Ch03_Expectation.lean#L168), [`variance_sub_eq`](AllOfStatistics/Ch03_Expectation.lean#L550), [`variance_finset_sum_of_indep`](AllOfStatistics/Ch03_Expectation.lean#L176), [`variance_weighted_sum`](AllOfStatistics/Ch03_Expectation.lean#L557), [`variance_weighted_sum_split`](AllOfStatistics/Ch03_Expectation.lean#L570) |
| 3.21 | Lemma | Mean and covariance matrix of aᵀX and AX | ✅ Proved | [`expectation_dotProduct_rv`](AllOfStatistics/Ch14_Multivariate.lean#L77), [`variance_dotProduct_rv`](AllOfStatistics/Ch14_Multivariate.lean#L87), [`expectation_mulVec_rv`](AllOfStatistics/Ch14_Multivariate.lean#L112), [`covMatrix_mulVec_rv`](AllOfStatistics/Ch14_Multivariate.lean#L120), [`posSemidef_covMatrix_map`](AllOfStatistics/Ch03_Expectation.lean#L331) |
| 3.22 | Definition | Conditional expectation E[X \| Y = y] | ✅ Proved | [`condExpectation`](AllOfStatistics/Ch03_Expectation.lean#L615), [`condExpectationContinuous`](AllOfStatistics/Ch03_Expectation.lean#L631), [`integral_condExpectationContinuous_mul_marginalPDF`](AllOfStatistics/Ch03_Expectation.lean#L636) |
| 3.24 | Theorem | Rule of Iterated Expectations: E[E[Y \| X]] = E[Y] | ✅ Proved | [`law_of_iterated_expectations`](AllOfStatistics/Ch03_Expectation.lean#L267), [`condExp_condExp_tower`](AllOfStatistics/Ch03_Expectation.lean#L276) |
| 3.26 | Definition | Conditional variance V(Y \| X = x) | ✅ Proved | [`condVariance`](AllOfStatistics/Ch03_Expectation.lean#L665), [`condVariance_nonneg_ae`](AllOfStatistics/Ch03_Expectation.lean#L669), [`condVariance_eq_sub_sq`](AllOfStatistics/Ch03_Expectation.lean#L674) |
| 3.27 | Theorem | Law of Total Variance (Eve's Law): V(Y) = E[V(Y \| X)] + V(E[Y \| X]) | ✅ Proved | [`law_of_total_variance`](AllOfStatistics/Ch03_Expectation.lean#L289), [`conditional_law_of_total_variance`](AllOfStatistics/Ch03_Expectation.lean#L299) |
| 3.29 | Definition | Moment generating function (MGF) ψ_X(t) = E[e^{tX}] | ✅ Proved | [`mgfFun`](AllOfStatistics/Ch03_Expectation.lean#L681), [`mgfFun_zero`](AllOfStatistics/Ch03_Expectation.lean#L685), [`deriv_mgfFun_zero`](AllOfStatistics/Ch03_Expectation.lean#L690), [`iteratedDeriv_mgfFun_zero`](AllOfStatistics/Ch03_Expectation.lean#L695) |
| 3.31 | Lemma | MGF properties: affine transformation & sum of independent variables | ✅ Proved | [`mgf_affine`](AllOfStatistics/Ch03_Expectation.lean#L313), [`mgf_add_of_indepFun`](AllOfStatistics/Ch03_Expectation.lean#L321) |
| 3.33 | Theorem | MGF uniqueness theorem on an open neighborhood of 0 | ✅ Proved | [`measure_eq_of_mgf_eventuallyEq`](AllOfStatistics/Ch03_Expectation.lean#L703), [`identDistrib_of_mgf_eventuallyEq`](AllOfStatistics/Ch03_Expectation.lean#L712), [`identDistrib_of_mgf_eq_on_Ioo`](AllOfStatistics/Ch03_Expectation.lean#L732) |
| §3.3 | Definition | Bessel-corrected sample variance S² | ✅ Proved | [`sampleVariance`](AllOfStatistics/Ch03_Expectation.lean#L223) |
| §3.4 | Theorem | Positive semidefiniteness of covariance matrix Cov(X) | ✅ Proved | [`posSemidef_covMatrix_map`](AllOfStatistics/Ch03_Expectation.lean#L331) |

<a id="ch-04"></a>

#### Chapter 4: Inequalities

7/7 proved · 4 supporting results · Module: [`AllOfStatistics/Ch04_Inequalities.lean`](AllOfStatistics/Ch04_Inequalities.lean) — Markov, Chebyshev, Chernoff, Hoeffding, Bernstein, McDiarmid, Mill's inequality, Cauchy–Schwarz, Jensen, and KL divergence nonnegativity.

| Ref | Kind | Name / Topic | Status | Lean |
| --- | --- | --- | --- | --- |
| 4.1 | Theorem | Markov's Inequality | ✅ Proved | [`markov_inequality`](AllOfStatistics/Ch04_Inequalities.lean#L63) |
| 4.2 | Theorem | Chebyshev's Inequality | ✅ Proved | [`chebyshev_inequality`](AllOfStatistics/Ch04_Inequalities.lean#L71), [`chebyshev_second_moment`](AllOfStatistics/Ch04_Inequalities.lean#L81) |
| 4.4 | Theorem | Hoeffding's Inequality (general bounded independent zero-mean sum) | ✅ Proved | [`hoeffding_lemma`](AllOfStatistics/Ch04_Inequalities.lean#L112), [`hoeffding_inequality_sum_upper`](AllOfStatistics/Ch04_Inequalities.lean#L150), [`hoeffding_inequality_sum_two_sided`](AllOfStatistics/Ch04_Inequalities.lean#L165), [`hoeffding_inequality_mean`](AllOfStatistics/Ch04_Inequalities.lean#L182) |
| 4.5 | Theorem | Hoeffding's Inequality (Bernoulli sample mean & confidence band) | ✅ Proved | [`hoeffding_inequality_mean_const_mean`](AllOfStatistics/Ch04_Inequalities.lean#L210) |
| 4.7 | Theorem | Mill's Inequality for standard Normal tails | ✅ Proved | [`mills_inequality_upper`](AllOfStatistics/Ch04_Inequalities.lean#L358), [`mills_inequality_two_sided`](AllOfStatistics/Ch04_Inequalities.lean#L372), [`mills_inequality`](AllOfStatistics/Ch04_Inequalities.lean#L406) |
| 4.8 | Theorem | Cauchy–Schwarz Inequality for random variables | ✅ Proved | [`cauchy_schwarz_rv_sq`](AllOfStatistics/Ch04_Inequalities.lean#L295), [`cauchy_schwarz_rv`](AllOfStatistics/Ch04_Inequalities.lean#L302) |
| 4.9 | Theorem | Jensen's Inequality for convex and concave functions | ✅ Proved | [`jensen_inequality`](AllOfStatistics/Ch04_Inequalities.lean#L312), [`sq_expectation_le_expectation_sq`](AllOfStatistics/Ch04_Inequalities.lean#L323) |
| §4.1 / §4.4 | Theorem | Chernoff upper- and lower-tail MGF bounds | ✅ Proved | [`chernoff_upper_bound`](AllOfStatistics/Ch04_Inequalities.lean#L95), [`chernoff_lower_bound`](AllOfStatistics/Ch04_Inequalities.lean#L103) |
| Ch. 4 (supp.) | Theorem | Bernstein's inequality (upper & two-sided tails) | ✅ Proved | [`bernstein_inequality_upper`](AllOfStatistics/Ch04_Inequalities.lean#L232), [`bernstein_inequality_two_sided`](AllOfStatistics/Ch04_Inequalities.lean#L246) |
| Ch. 4 (supp.) | Theorem | McDiarmid's bounded-differences inequality (upper & two-sided) | ✅ Proved | [`mcdiarmid_inequality_upper`](AllOfStatistics/Ch04_Inequalities.lean#L259), [`mcdiarmid_inequality_two_sided`](AllOfStatistics/Ch04_Inequalities.lean#L275) |
| §9.5 / Gibbs | Theorem | KL divergence nonnegativity (Gibbs' inequality) & D_KL = 0 iff μ = ν | ✅ Proved | [`klDiv_nonneg`](AllOfStatistics/Ch04_Inequalities.lean#L332), [`integral_llr_nonneg`](AllOfStatistics/Ch04_Inequalities.lean#L339), [`klDiv_eq_zero_iff`](AllOfStatistics/Ch04_Inequalities.lean#L347) |

<a id="ch-05"></a>

#### Chapter 5: Convergence of Random Variables

15/15 proved · Module: [`AllOfStatistics/Ch05_Convergence.lean`](AllOfStatistics/Ch05_Convergence.lean) — Modes of convergence, probability/`L²` arithmetic, continuous mapping, Slutsky's theorem, WLLN, SLLN, univariate/multivariate/Studentized CLTs, Berry–Esseen inequality, Vitali/AUI expectation convergence, MGF continuity, univariate & multivariate Delta Method.

| Ref | Kind | Name / Topic | Status | Lean |
| --- | --- | --- | --- | --- |
| 5.1 | Definition | Modes of convergence (in probability, in distribution, almost sure) | ✅ Proved | [`TendstoInProb`](AllOfStatistics/Ch05_Convergence.lean#L537), [`TendstoInDist`](AllOfStatistics/Ch05_Convergence.lean#L543), [`TendstoAE`](AllOfStatistics/Ch05_Convergence.lean#L552), [`tendstoInProb_iff_forall_eps`](AllOfStatistics/Ch05_Convergence.lean#L559) |
| 5.2 | Definition | Convergence in quadratic mean (L²) | ✅ Proved | [`TendstoInQM`](AllOfStatistics/Ch05_Convergence.lean#L568), [`tendstoInQM_iff_eLpNorm`](AllOfStatistics/Ch05_Convergence.lean#L575), [`tendstoInMeasure_of_tendsto_l2`](AllOfStatistics/Ch05_Convergence.lean#L272) |
| 5.4 | Theorem | Convergence hierarchy: qm → P → dist, and dist to constant → P | ✅ Proved | [`tendstoInMeasure_of_tendsto_l2`](AllOfStatistics/Ch05_Convergence.lean#L272), [`tendstoInDistribution_of_tendstoInMeasure`](AllOfStatistics/Ch05_Convergence.lean#L316), [`tendstoInMeasure_const_of_tendstoInDistribution_const`](AllOfStatistics/Ch05_Convergence.lean#L330) |
| 5.5 | Theorem | Arithmetic of convergence, Slutsky's Theorem & Continuous Mapping Theorem | ✅ Proved | [`tendstoInProb_add`](AllOfStatistics/Ch05_Convergence.lean#L702), [`tendstoInProb_sub`](AllOfStatistics/Ch05_Convergence.lean#L711), [`tendstoInProb_const_mul`](AllOfStatistics/Ch05_Convergence.lean#L720), [`tendstoInProb_mul`](AllOfStatistics/Ch05_Convergence.lean#L728), [`tendstoInProb_div`](AllOfStatistics/Ch05_Convergence.lean#L779), [`tendstoInQM_add`](AllOfStatistics/Ch05_Convergence.lean#L791), [`tendstoInQM_const_mul`](AllOfStatistics/Ch05_Convergence.lean#L822), [`slutsky_add`](AllOfStatistics/Ch05_Convergence.lean#L209), [`slutsky_mul`](AllOfStatistics/Ch05_Convergence.lean#L219), [`slutsky_div`](AllOfStatistics/Ch05_Convergence.lean#L231), [`continuous_mapping_prob`](AllOfStatistics/Ch05_Convergence.lean#L373), [`continuous_mapping_dist`](AllOfStatistics/Ch05_Convergence.lean#L411), [`continuous_mapping_ae`](AllOfStatistics/Ch05_Convergence.lean#L363) |
| 5.6 | Theorem | Weak Law of Large Numbers (WLLN) | ✅ Proved | [`weak_law_of_large_numbers`](AllOfStatistics/Ch05_Convergence.lean#L253) |
| 5.8 | Theorem | Central Limit Theorem (CLT) | ✅ Proved | [`central_limit_theorem`](AllOfStatistics/Ch05_Convergence.lean#L440), [`central_limit_theorem_standardized`](AllOfStatistics/Ch05_Convergence.lean#L464) |
| 5.10 | Theorem | Studentized Central Limit Theorem with sample standard deviation S_n | ✅ Proved | [`sampleMeanNat`](AllOfStatistics/Ch05_Convergence.lean#L890), [`sampleVarNat`](AllOfStatistics/Ch05_Convergence.lean#L894), [`sampleVarNat_tendsto_ae`](AllOfStatistics/Ch05_Convergence.lean#L914), [`studentized_clt`](AllOfStatistics/Ch05_Convergence.lean#L979) |
| 5.11 | Theorem | Berry–Esseen Inequality | ✅ Proved | [`berry_esseen_pointwise`](AllOfStatistics/Ch05_Convergence.lean#L2836), [`berry_esseen`](AllOfStatistics/Ch05_Convergence.lean#L2909) |
| 5.12 | Theorem | Multivariate Central Limit Theorem | ✅ Proved | [`multivariate_central_limit_theorem`](AllOfStatistics/Ch05_Convergence.lean#L500) |
| 5.13 | Theorem | Univariate Delta Method | ✅ Proved | [`delta_method_real`](AllOfStatistics/Ch05_Convergence.lean#L158), [`delta_method_gaussianReal`](AllOfStatistics/Ch05_Convergence.lean#L173) |
| 5.15 | Theorem | Multivariate Delta Method | ✅ Proved | [`delta_method`](AllOfStatistics/Ch05_Convergence.lean#L70) |
| 5.17 | Theorem | Convergence implications: a.s. → P, qm → L¹ → P | ✅ Proved | [`tendstoInMeasure_of_tendsto_ae`](AllOfStatistics/Ch05_Convergence.lean#L301), [`tendsto_l1_of_tendsto_l2`](AllOfStatistics/Ch05_Convergence.lean#L849), [`tendstoInMeasure_of_tendsto_l1`](AllOfStatistics/Ch05_Convergence.lean#L866), [`tendstoInMeasure_of_tendsto_l2`](AllOfStatistics/Ch05_Convergence.lean#L272) |
| 5.18 | Theorem | Strong Law of Large Numbers (SLLN) | ✅ Proved | [`strong_law_of_large_numbers`](AllOfStatistics/Ch05_Convergence.lean#L428) |
| 5.19 | Theorem | Convergence of expectations under asymptotic uniform integrability | ✅ Proved | [`AsympUnifIntegrable`](AllOfStatistics/Ch05_Convergence.lean#L1021), [`asympUnifIntegrable_of_uniformIntegrable`](AllOfStatistics/Ch05_Convergence.lean#L1028), [`tendsto_integral_of_tendstoInDistribution_of_asympUnifIntegrable`](AllOfStatistics/Ch05_Convergence.lean#L1080), [`tendsto_integral_of_tendstoInMeasure_of_unifIntegrable`](AllOfStatistics/Ch05_Convergence.lean#L1268) |
| 5.20 | Lemma | MGF continuity lemma (convergence of MGFs → convergence in distribution) | ✅ Proved | [`tendsto_of_tendsto_mgf`](AllOfStatistics/Ch05_Convergence.lean#L1282), [`tendstoInDistribution_of_tendsto_mgf`](AllOfStatistics/Ch05_Convergence.lean#L1419) |

### Part II: Statistical Inference

<a id="ch-06"></a>

#### Chapter 6: Models, Statistical Inference and Learning

3/5 proved, 2 partial · 1 supporting result · Module: [`AllOfStatistics/Ch06_Models.lean`](AllOfStatistics/Ch06_Models.lean) — Parametric statistical models, bias, MSE, Tau Ceti risk bridge, Bias–Variance Decomposition, consistency, Normal asymptotic CIs.

| Ref | Kind | Name / Topic | Status | Lean |
| --- | --- | --- | --- | --- |
| 6.7 | Definition | Consistency of a point estimator θ̂_n →^P θ | ✅ Proved | [`IsWeaklyConsistent`](AllOfStatistics/Ch06_Models.lean#L120) |
| 6.9 | Theorem | Bias–Variance Decomposition: MSE = bias² + V(θ̂_n) | ✅ Proved | [`mse_eq_bias_sq_add_variance`](AllOfStatistics/Ch06_Models.lean#L82) |
| 6.10 | Theorem | Consistency from vanishing bias and standard error (MSE → 0) | ✅ Proved | [`isWeaklyConsistent_of_mse_tendsto_zero`](AllOfStatistics/Ch06_Models.lean#L168) |
| 6.12 | Definition | Asymptotic Normality of an estimator | 🚧 Partial | [`IsAsymptoticallyNormal`](AllOfStatistics/Ch06_Models.lean#L195) (Fixed `(Ω, μ)` rather than `ℕ`-indexed sample spaces; [details](FIDELITY.md#ref-612)) |
| 6.16 | Theorem | Normal-based asymptotic confidence interval | 🚧 Partial | [`normalConfidenceInterval`](AllOfStatistics/Ch06_Models.lean#L224), [`normalConfidenceInterval_asymptotic_coverage`](AllOfStatistics/Ch06_Models.lean#L313), [`hasAsymptoticCoverage_normalConfidenceInterval`](AllOfStatistics/Ch06_Models.lean#L323) (Plugged-in `se n` assumed without Slutsky via consistent `se_hat_n / se_n →^P 1`; [details](FIDELITY.md#ref-616)) |
| §6.3 | Definition | Bias, MSE, TauCeti risk bridge, asymptotic coverage & level | ✅ Proved | [`bias`](AllOfStatistics/Ch06_Models.lean#L57), [`mse`](AllOfStatistics/Ch06_Models.lean#L63), [`mse_eq_tauceti_risk`](AllOfStatistics/Ch06_Models.lean#L70), [`HasAsymptoticCoverage`](AllOfStatistics/Ch06_Models.lean#L128), [`HasAsymptoticLevel`](AllOfStatistics/Ch06_Models.lean#L139) |

<a id="ch-07"></a>

#### Chapter 7: Estimating the CDF and Statistical Functionals

6/7 proved, 1 partial · 1 supporting result · Module: [`AllOfStatistics/Ch07_EmpiricalCDF.lean`](AllOfStatistics/Ch07_EmpiricalCDF.lean) — Empirical CDF mean/variance/MSE/weak & strong consistency, arbitrary-law Glivenko–Cantelli (`quantileGrid`), Hoeffding-net DKW inequality, plug-in & linear functionals.

| Ref | Kind | Name / Topic | Status | Lean |
| --- | --- | --- | --- | --- |
| 7.1 | Definition | Empirical distribution function F̂_n(x) | ✅ Proved | [`empiricalCDF`](AllOfStatistics/Ch07_EmpiricalCDF.lean#L70), [`finiteEmpiricalCDF`](AllOfStatistics/Ch07_EmpiricalCDF.lean#L76), [`empiricalCDF_apply`](AllOfStatistics/Ch07_EmpiricalCDF.lean#L96) |
| 7.3 | Theorem | Pointwise mean, variance, MSE & consistency of the empirical CDF | ✅ Proved | [`integral_empiricalCDF_eq_cdf`](AllOfStatistics/Ch07_EmpiricalCDF.lean#L152), [`variance_empiricalCDF`](AllOfStatistics/Ch07_EmpiricalCDF.lean#L322), [`mse_empiricalCDF`](AllOfStatistics/Ch07_EmpiricalCDF.lean#L361), [`empiricalCDF_weakly_consistent`](AllOfStatistics/Ch07_EmpiricalCDF.lean#L395), [`empiricalCDF_tendsto_ae`](AllOfStatistics/Ch07_EmpiricalCDF.lean#L176) |
| 7.4 | Theorem | Glivenko–Cantelli Theorem (uniform SLLN / convergence in P) | ✅ Proved | [`quantileGrid`](AllOfStatistics/Ch07_EmpiricalCDF.lean#L459), [`kolmogorovDist_le_add_of_quantileGrid`](AllOfStatistics/Ch07_EmpiricalCDF.lean#L474), [`glivenko_cantelli`](AllOfStatistics/Ch07_EmpiricalCDF.lean#L693), [`glivenko_cantelli_tendstoInMeasure`](AllOfStatistics/Ch07_EmpiricalCDF.lean#L859) (Holds for arbitrary distributions, including atoms) |
| 7.5 | Theorem | Dvoretzky–Kiefer–Wolfowitz (DKW) Inequality | 🚧 Partial | [`dkw_inequality_finite`](AllOfStatistics/Ch07_EmpiricalCDF.lean#L990), [`dkw_inequality`](AllOfStatistics/Ch07_EmpiricalCDF.lean#L1112), [`dkw_inequality_tendsto_zero`](AllOfStatistics/Ch07_EmpiricalCDF.lean#L1137) (Proves explicit Hoeffding-net bound `(8 / ε) * exp(-m ε² / 2)` for `m ≥ 1` rather than Massart's tight constant `2 exp(-2 n ε²)`) |
| 7.7 | Definition | Plug-in estimator θ̂_n = T(F̂_n) of a statistical functional | ✅ Proved | [`plugInFunctional`](AllOfStatistics/Ch07_EmpiricalCDF.lean#L1162) |
| 7.8 | Definition | Linear statistical functional T(F) = ∫ r(x) dF(x) | ✅ Proved | [`linearFunctional`](AllOfStatistics/Ch07_EmpiricalCDF.lean#L1167) |
| 7.9 | Theorem | Plug-in estimator for a linear functional: n⁻¹ ∑ r(X_i) | ✅ Proved | [`plugIn_linearFunctional_eq`](AllOfStatistics/Ch07_EmpiricalCDF.lean#L1174), [`plugIn_linearFunctional_unbiased`](AllOfStatistics/Ch07_EmpiricalCDF.lean#L1213), [`plugIn_linearFunctional_variance`](AllOfStatistics/Ch07_EmpiricalCDF.lean#L1275) |
| §7.1 | Lemma | Measurability of Kolmogorov distance d_K(F̂_n, ν) | ✅ Proved | [`measurable_kolmogorovDist_empirical`](AllOfStatistics/Ch07_EmpiricalCDF.lean#L123), [`aemeasurable_kolmogorovDist_empirical`](AllOfStatistics/Ch07_EmpiricalCDF.lean#L827) |

<a id="ch-08"></a>

#### Chapter 8: The Bootstrap

0/1 proved, 1 partial · 1 supporting result · Module: [`AllOfStatistics/Ch08_Bootstrap.lean`](AllOfStatistics/Ch08_Bootstrap.lean) — Nonparametric bootstrap measure, exact bootstrap variance of the sample mean, and asymptotic coverage of pivotal bootstrap confidence intervals.

| Ref | Kind | Name / Topic | Status | Lean |
| --- | --- | --- | --- | --- |
| 8.3 | Theorem | Asymptotic coverage of the pivotal bootstrap confidence interval | 🚧 Partial | [`pivotalBootstrapCI`](AllOfStatistics/Ch08_Bootstrap.lean#L340), [`pivotalBootstrapCI_asymptotic_coverage`](AllOfStatistics/Ch08_Bootstrap.lean#L909), [`hasAsymptoticCoverage_pivotalBootstrapCI`](AllOfStatistics/Ch08_Bootstrap.lean#L1039) (Assumes studentized weak limit `r_n(T_n - θ) →ᵈ G` and bootstrap consistency `d_K(H*_n, H_n) →^P 0` rather than deriving consistency from empirical-process smoothness) |
| §8.2 | Theorem | Nonparametric bootstrap measure & exact bootstrap variance of X̄^* | ✅ Proved | [`bootstrapMeasure`](AllOfStatistics/Ch08_Bootstrap.lean#L70), [`bootstrapEmpiricalVariance`](AllOfStatistics/Ch08_Bootstrap.lean#L208), [`integral_sampleMean_bootstrapMeasure`](AllOfStatistics/Ch08_Bootstrap.lean#L103), [`variance_sampleMean_bootstrapMeasure`](AllOfStatistics/Ch08_Bootstrap.lean#L162), [`bootstrap_variance_plugin`](AllOfStatistics/Ch08_Bootstrap.lean#L241), [`measurable_bootstrapMeasure`](AllOfStatistics/Ch08_Bootstrap.lean#L278) |

<a id="ch-09"></a>

#### Chapter 9: Parametric Inference

20/21 proved, 1 partial · 1 supporting result · Module: [`AllOfStatistics/Ch09_Parametric.lean`](AllOfStatistics/Ch09_Parametric.lean) — MoM consistency & asymptotic normality, likelihood/KL consistency, score/Fisher info, 1D & multiparameter MLE asymptotics/Wald CI/ARE/delta method, Cramér–Rao, sufficiency, Factorization, Rao–Blackwell, exponential families.

| Ref | Kind | Name / Topic | Status | Lean |
| --- | --- | --- | --- | --- |
| 9.3 | Definition | Method of moments estimator | ✅ Proved | [`sampleMoment`](AllOfStatistics/Ch09_Parametric.lean#L224), [`sampleMomentVec`](AllOfStatistics/Ch09_Parametric.lean#L228), [`popMoment`](AllOfStatistics/Ch09_Parametric.lean#L233), [`popMomentVec`](AllOfStatistics/Ch09_Parametric.lean#L237), [`IsMethodOfMoments`](AllOfStatistics/Ch09_Parametric.lean#L251) |
| 9.6 | Theorem | Existence, consistency & asymptotic normality of method of moments | ✅ Proved | [`methodOfMoments_weakly_consistent`](AllOfStatistics/Ch09_Parametric.lean#L368), [`methodOfMoments_asymptotically_normal`](AllOfStatistics/Ch09_Parametric.lean#L460), [`methodOfMoments_asymptotically_normal_of_jacobian`](AllOfStatistics/Ch09_Parametric.lean#L657), [`methodOfMoments_exists_consistent_and_asymptotically_normal`](AllOfStatistics/Ch09_Parametric.lean#L3190) |
| 9.7 | Definition | Likelihood and log-likelihood functions L_n(θ), l_n(θ) | ✅ Proved | [`likelihoodProd`](AllOfStatistics/Ch09_Parametric.lean#L697), [`logLikelihoodSum`](AllOfStatistics/Ch09_Parametric.lean#L703), [`log_likelihoodProd_eq_logLikelihoodSum`](AllOfStatistics/Ch09_Parametric.lean#L707) |
| 9.8 | Definition | Maximum likelihood estimator (MLE) | ✅ Proved | [`IsMLE`](AllOfStatistics/Ch09_Parametric.lean#L190), [`isMLE_logLikelihoodSum_of_likelihoodProd`](AllOfStatistics/Ch09_Parametric.lean#L719), [`isMLE_likelihoodProd_iff_logLikelihoodSum`](AllOfStatistics/Ch09_Parametric.lean#L730) |
| 9.13 | Theorem | Consistency of the MLE under KL identifiability & uniform convergence | ✅ Proved | [`mle_weakly_consistent_of_logLikelihoodSum`](AllOfStatistics/Ch09_Parametric.lean#L843), [`mle_weakly_consistent`](AllOfStatistics/Ch09_Parametric.lean#L876), [`mle_weakly_consistent_klDiv`](AllOfStatistics/Ch09_Parametric.lean#L892), [`uniform_lln_of_compact`](AllOfStatistics/Ch09_Parametric.lean#L3341), [`mle_weakly_consistent_of_compact`](AllOfStatistics/Ch09_Parametric.lean#L3597), [`mle_weakly_consistent_of_compactSpace`](AllOfStatistics/Ch09_Parametric.lean#L3703) |
| 9.14 | Theorem | Equivariance (invariance) of the MLE under reparameterization | ✅ Proved | [`isMLE_comp_of_equiv`](AllOfStatistics/Ch09_Parametric.lean#L197), [`profileLikelihood`](AllOfStatistics/Ch09_Parametric.lean#L3109), [`isMLE_profileLikelihood_on_range`](AllOfStatistics/Ch09_Parametric.lean#L3126), [`isMLE_profileLikelihood_of_surjective`](AllOfStatistics/Ch09_Parametric.lean#L3138), [`isMLE_profileLikelihood_of_nonneg`](AllOfStatistics/Ch09_Parametric.lean#L3146) |
| 9.16 | Definition | Score function s(X; θ) and Fisher information I_n(θ), I(θ) | ✅ Proved | [`scoreFunction`](AllOfStatistics/Ch09_Parametric.lean#L922), [`sampleScore`](AllOfStatistics/Ch09_Parametric.lean#L926), [`sampleFisherInfo`](AllOfStatistics/Ch09_Parametric.lean#L932), [`variance_scoreFunction_eq_fisherInformation`](AllOfStatistics/Ch09_Parametric.lean#L1020) |
| 9.17 | Theorem | Additivity I_n(θ) = n I(θ) & negative second-derivative formula for I(θ) | ✅ Proved | [`fisherInfo_iIndep_add`](AllOfStatistics/Ch09_Parametric.lean#L1066), [`fisherInfo_iIndep_add_fin`](AllOfStatistics/Ch09_Parametric.lean#L1111), [`fisherInfo_eq_neg_expectation_second_deriv`](AllOfStatistics/Ch09_Parametric.lean#L1253) |
| 9.18 | Theorem | Asymptotic Normality of the MLE | ✅ Proved | [`score_central_limit_theorem`](AllOfStatistics/Ch09_Parametric.lean#L1278), [`mle_asymptotically_normal_of_taylor`](AllOfStatistics/Ch09_Parametric.lean#L1325), [`mle_asymptotically_normal`](AllOfStatistics/Ch09_Parametric.lean#L1416), [`sampleScore_eq_zero_of_isLocalMax`](AllOfStatistics/Ch09_Parametric.lean#L3826), [`sampleScore_eq_zero_of_isMLE`](AllOfStatistics/Ch09_Parametric.lean#L3845), [`uniform_hessian_tendstoInMeasure_of_lipschitz`](AllOfStatistics/Ch09_Parametric.lean#L3858), [`uniform_hessian_tendstoInMeasure_of_third_deriv`](AllOfStatistics/Ch09_Parametric.lean#L4020), [`mle_asymptotically_normal_of_third_deriv`](AllOfStatistics/Ch09_Parametric.lean#L4045), [`mle_studentized_of_continuousAt_fisherInfo`](AllOfStatistics/Ch09_Parametric.lean#L4094) |
| 9.19 | Theorem | Asymptotic MLE confidence interval θ̂_n ± z_{α/2} se | ✅ Proved | [`mleStdErr`](AllOfStatistics/Ch09_Parametric.lean#L1576), [`mle_studentized_asymptotically_normal`](AllOfStatistics/Ch09_Parametric.lean#L1591), [`mle_asymptotic_ci_coverage`](AllOfStatistics/Ch09_Parametric.lean#L1656), [`hasAsymptoticCoverage_mle_ci`](AllOfStatistics/Ch09_Parametric.lean#L1676), [`normalConfidenceInterval_asymptotic_coverage_of_eventually_pos_indexed`](AllOfStatistics/Ch09_Parametric.lean#L4117), [`mle_studentized_asymptotically_normal_indexed`](AllOfStatistics/Ch09_Parametric.lean#L4163), [`mle_asymptotic_ci_coverage_indexed`](AllOfStatistics/Ch09_Parametric.lean#L4253), [`mle_asymptotic_ci_coverage_plugin`](AllOfStatistics/Ch09_Parametric.lean#L4278), [`hasAsymptoticCoverage_mle_ci_indexed`](AllOfStatistics/Ch09_Parametric.lean#L4300), [`hasAsymptoticCoverage_mle_ci_indexed_plugin`](AllOfStatistics/Ch09_Parametric.lean#L4333) |
| 9.23 | Theorem | Asymptotic efficiency / optimality of the MLE (ARE ≤ 1) | 🚧 Partial | [`asymptoticRelativeEfficiency`](AllOfStatistics/Ch09_Parametric.lean#L1701), [`are_le_one_of_le`](AllOfStatistics/Ch09_Parametric.lean#L1704), [`are_le_one_of_cramer_rao`](AllOfStatistics/Ch09_Parametric.lean#L1895), [`cramer_rao_isMinimumVarianceUnbiasedEstimator`](AllOfStatistics/Ch09_Parametric.lean#L1947) (Proves `ARE ≤ 1` vs. eventually finite-sample locally unbiased estimators satisfying Cramér–Rao regularity (`n Var(U_n) → σ²`) and UMVU for CR attainment; general Hájek–Le Cam local asymptotic minimax / Le Cam superefficiency exceptional-set bound pending) |
| 9.24 | Theorem | Delta Method for MLEs τ̂_n = g(θ̂_n) | ✅ Proved | [`mle_delta_method`](AllOfStatistics/Ch09_Parametric.lean#L1962), [`mleDeltaStdErr`](AllOfStatistics/Ch09_Parametric.lean#L4354), [`mle_delta_method_studentized`](AllOfStatistics/Ch09_Parametric.lean#L4360), [`mle_delta_method_ci_coverage`](AllOfStatistics/Ch09_Parametric.lean#L4490), [`mle_delta_method_ci_coverage_plugin`](AllOfStatistics/Ch09_Parametric.lean#L4544) |
| 9.27 | Theorem | Multiparameter asymptotic Normality of the MLE & marginal SE | ✅ Proved | [`vecScore`](AllOfStatistics/Ch09_Parametric.lean#L1979), [`fisherInfoMatrix`](AllOfStatistics/Ch09_Parametric.lean#L1987), [`score_vec_central_limit_theorem`](AllOfStatistics/Ch09_Parametric.lean#L2027), [`mle_multiparameter_asymptotically_normal`](AllOfStatistics/Ch09_Parametric.lean#L2083), [`mle_multiparameter_marginal_asymptotically_normal`](AllOfStatistics/Ch09_Parametric.lean#L2275), [`vecHessianEntry`](AllOfStatistics/Ch09_Parametric.lean#L4576), [`vecScore_eq_zero_of_isMLE`](AllOfStatistics/Ch09_Parametric.lean#L4584), [`mle_multiparameter_asymptotically_normal_of_hessian_lipschitz`](AllOfStatistics/Ch09_Parametric.lean#L4626), [`mle_multiparameter_asymptotically_normal_of_isMLE_and_third_deriv`](AllOfStatistics/Ch09_Parametric.lean#L5037), [`mleMarginalStdErr`](AllOfStatistics/Ch09_Parametric.lean#L5094), [`mle_multiparameter_marginal_studentized`](AllOfStatistics/Ch09_Parametric.lean#L5100), [`mle_multiparameter_marginal_ci_coverage`](AllOfStatistics/Ch09_Parametric.lean#L5192) |
| 9.28 | Theorem | Multiparameter Delta Method for MLEs | ✅ Proved | [`mle_multiparameter_delta_method_real`](AllOfStatistics/Ch09_Parametric.lean#L2306), [`mle_multiparameter_delta_method`](AllOfStatistics/Ch09_Parametric.lean#L2368), [`mleMultiparameterDeltaStdErr`](AllOfStatistics/Ch09_Parametric.lean#L5223), [`mle_multiparameter_delta_method_studentized`](AllOfStatistics/Ch09_Parametric.lean#L5232), [`mle_multiparameter_delta_method_ci_coverage`](AllOfStatistics/Ch09_Parametric.lean#L5394), [`mle_multiparameter_delta_method_fisherInfo_ci_coverage`](AllOfStatistics/Ch09_Parametric.lean#L5482) |
| 9.31 | Lemma | Zero mean score identity E_θ[s(X; θ)] = 0 | ✅ Proved | [`expectation_score_eq_zero`](AllOfStatistics/Ch09_Parametric.lean#L996) |
| 9.32 | Definition | Sufficient statistic via likelihood equivalence relation | ✅ Proved | [`IsSufficientStatistic`](AllOfStatistics/Ch09_Parametric.lean#L5545), [`LikelihoodEquiv`](AllOfStatistics/Ch09_Parametric.lean#L5554), [`RefinesLikelihoodPartition`](AllOfStatistics/Ch09_Parametric.lean#L5569), [`isSufficientStatistic_iff_condExp`](AllOfStatistics/Ch09_Parametric.lean#L2408), [`isSufficientStatistic_exists_kernel`](AllOfStatistics/Ch09_Parametric.lean#L2420), [`refinesLikelihoodPartition_of_factorization`](AllOfStatistics/Ch09_Parametric.lean#L5577), [`ae_refinesLikelihoodPartition_of_isSufficientStatistic`](AllOfStatistics/Ch09_Parametric.lean#L5590), [`isSufficientStatistic_iff_refinesLikelihoodPartition_of_countable`](AllOfStatistics/Ch09_Parametric.lean#L5631) |
| 9.35 | Definition | Minimal sufficient statistic | ✅ Proved | [`IsMinimalSufficientStatistic`](AllOfStatistics/Ch09_Parametric.lean#L5548), [`likelihoodRatio_isMinimalSufficient`](AllOfStatistics/Ch09_Parametric.lean#L2430), [`isMinimalSufficientStatistic_of_likelihoodEquiv_of_countable`](AllOfStatistics/Ch09_Parametric.lean#L5720) |
| 9.36 | Theorem | Minimal sufficiency partition characterization | ✅ Proved | [`IsLikelihoodPartition`](AllOfStatistics/Ch09_Parametric.lean#L5574), [`minimalSufficient_likelihoodRatio`](AllOfStatistics/Ch09_Parametric.lean#L2441), [`isMinimalSufficientStatistic_iff_likelihoodEquiv_of_countable`](AllOfStatistics/Ch09_Parametric.lean#L5911), [`minimalSufficient_iff_likelihoodRatio_factorization`](AllOfStatistics/Ch09_Parametric.lean#L5957) |
| 9.40 | Theorem | Neyman–Fisher Factorization Theorem | ✅ Proved | [`neyman_fisher_factorization`](AllOfStatistics/Ch09_Parametric.lean#L2466), [`exists_factorization_of_isSufficientStatistic`](AllOfStatistics/Ch09_Parametric.lean#L2478) |
| 9.42 | Theorem | Rao–Blackwell Theorem | ✅ Proved | [`raoBlackwellMap`](AllOfStatistics/Ch09_Parametric.lean#L2495), [`raoBlackwellEstimator`](AllOfStatistics/Ch09_Parametric.lean#L2500), [`rao_blackwell_of_condExp`](AllOfStatistics/Ch09_Parametric.lean#L2508), [`rao_blackwell`](AllOfStatistics/Ch09_Parametric.lean#L2551), [`rao_blackwell_general`](AllOfStatistics/Ch09_Parametric.lean#L5985) |
| 9.47 | Theorem | Mean and variance of sufficient statistics in exponential families | ✅ Proved | [`expFamily_mean_eq_fderiv_logPartition`](AllOfStatistics/Ch09_Parametric.lean#L2974), [`expFamily_mean_eq_grad_logPartition`](AllOfStatistics/Ch09_Parametric.lean#L3003), [`expFamily_covMatrix_eq_hessian_logPartition`](AllOfStatistics/Ch09_Parametric.lean#L3036), [`expFamily_var_eq_second_deriv_logPartition`](AllOfStatistics/Ch09_Parametric.lean#L3065) |
| §9.7–9.8 | Theorem | Cramér–Rao Lower Bound (regular density model & local unbiasedness) | ✅ Proved | [`RegularDensityModel`](AllOfStatistics/Ch09_Parametric.lean#L69), [`cramer_rao_of_hasDerivAt`](AllOfStatistics/Ch09_Parametric.lean#L87), [`cramer_rao_unbiased`](AllOfStatistics/Ch09_Parametric.lean#L156), [`cramer_rao_mse_unbiased`](AllOfStatistics/Ch09_Parametric.lean#L171) |

<a id="ch-10"></a>

#### Chapter 10: Hypothesis Testing and p-values

9/17 proved, 8 partial · Module: [`AllOfStatistics/Ch10_Testing.lean`](AllOfStatistics/Ch10_Testing.lean) — Test size, Wald test size/power/duality, valid p-values & uniform null, Pearson χ² GoF (simple & composite `χ²_{k-1-s}`), LRT & Wilks' Theorem (`χ²_{r-q}`), Bonferroni FWER, Benjamini–Hochberg FDR control, Neyman–Pearson.

| Ref | Kind | Name / Topic | Status | Lean |
| --- | --- | --- | --- | --- |
| 10.1 | Definition | Power function β(θ), size α & level α of a hypothesis test | 🚧 Partial | [`testSize`](AllOfStatistics/Ch10_Testing.lean#L169) (`⨆` defaults to `0` on empty `H₀`; `HasTestLevel ↔ testSize ≤ α` bridge pending; [details](FIDELITY.md#ref-101)) |
| 10.3 | Definition | Wald test statistic and rejection rule | ✅ Proved | [`waldStat`](AllOfStatistics/Ch10_Testing.lean#L174), [`waldRejectionRegion`](AllOfStatistics/Ch10_Testing.lean#L179), [`waldTest`](AllOfStatistics/Ch10_Testing.lean#L183) |
| 10.4 | Theorem | Asymptotic size α of the Wald test | 🚧 Partial | [`waldTest_asymptotic_size`](AllOfStatistics/Ch10_Testing.lean#L227) (Assumes plugged-in `se n` on fixed `(Ω, μ)` without Slutsky; [details](FIDELITY.md#ref-104)) |
| 10.6 | Theorem | Approximate power of the Wald test at θ_* ≠ θ_0 | 🚧 Partial | [`waldTest_exact_normal_power`](AllOfStatistics/Ch10_Testing.lean#L249) (Exact finite-sample Normal only; asymptotic/consistency pending; [details](FIDELITY.md#ref-106)) |
| 10.10 | Theorem | Duality between the size-α Wald test and 1 - α confidence intervals | ✅ Proved | [`confidence_test_duality`](AllOfStatistics/Ch10_Testing.lean#L132), [`wald_reject_iff_not_mem_closed_interval`](AllOfStatistics/Ch10_Testing.lean#L302), [`wald_reject_ge_iff_not_mem_normalCI`](AllOfStatistics/Ch10_Testing.lean#L312) |
| 10.11 | Definition | Definition of p-value as infimum rejection level | 🚧 Partial | [`IsValidPValue`](AllOfStatistics/Ch10_Testing.lean#L79) (Defines super-uniform validity rather than infimum rejection level `inf {α : Xⁿ ∈ R_α}`; [details](FIDELITY.md#ref-1011)) |
| 10.12 | Theorem | p-value formula for nested rejection regions T(Xⁿ) ≥ c_α | 🚧 Partial | [`hasTestLevel_of_isValidPValue`](AllOfStatistics/Ch10_Testing.lean#L87) (Valid p-value yields level-`α` test; `sup_θ P_θ(T ≥ t)` formula pending; [details](FIDELITY.md#ref-1012)) |
| 10.13 | Theorem | Two-sided Wald p-value 2 Φ(-\|w\|) | 🚧 Partial | [`waldPValue`](AllOfStatistics/Ch10_Testing.lean#L322), [`waldPValue_eq_tail_prob`](AllOfStatistics/Ch10_Testing.lean#L327), [`waldPValue_le_iff`](AllOfStatistics/Ch10_Testing.lean#L340) (Defined directly rather than via Def. 10.11 `sInf`; [details](FIDELITY.md#ref-1013)) |
| 10.14 | Theorem | Uniform(0, 1) null distribution of continuous p-values | ✅ Proved | [`pvalue_uniform_of_continuous_cdf`](AllOfStatistics/Ch10_Testing.lean#L357), [`pvalue_cdf_eq_self`](AllOfStatistics/Ch10_Testing.lean#L396) |
| 10.16 | Definition | Pearson's χ² goodness-of-fit statistic | ✅ Proved | [`pearsonGoFStat`](AllOfStatistics/Ch10_Testing.lean#L809), [`pearsonGoFStat_eq_mul_sum`](AllOfStatistics/Ch10_Testing.lean#L814), [`pearsonGoFStat_nonneg`](AllOfStatistics/Ch10_Testing.lean#L824), [`pearsonGoFStat_eq_zero_iff`](AllOfStatistics/Ch10_Testing.lean#L831) |
| 10.17 | Theorem | Asymptotic χ²_{k-1} null distribution & test for Pearson's χ² | ✅ Proved | [`pearsonGoF_tendstoInDistribution`](AllOfStatistics/Ch10_Testing.lean#L847), [`pearsonGoFRejectionRegion`](AllOfStatistics/Ch10_Testing.lean#L874), [`pearsonGoFTest`](AllOfStatistics/Ch10_Testing.lean#L880), [`pearsonGoFTest_asymptotic_size`](AllOfStatistics/Ch10_Testing.lean#L887) (i.i.d. one-hot `Multinomial(1, p)` sums; fixed `(Ω, μ)`) |
| 10.21 | Definition | Likelihood ratio test (LRT) statistic λ | ✅ Proved | [`lrtRatio`](AllOfStatistics/Ch10_Testing.lean#L917), [`lrtStat`](AllOfStatistics/Ch10_Testing.lean#L922), [`logLrtStat`](AllOfStatistics/Ch10_Testing.lean#L927), [`logLrtStat_nonneg`](AllOfStatistics/Ch10_Testing.lean#L932), [`one_le_lrtRatio`](AllOfStatistics/Ch10_Testing.lean#L943), [`lrtStat_nonneg`](AllOfStatistics/Ch10_Testing.lean#L959), [`logLrtStat_eq_of_isMLE`](AllOfStatistics/Ch10_Testing.lean#L973), [`lrtStat_likelihoodProd_eq_logLrtStat`](AllOfStatistics/Ch10_Testing.lean#L1010) |
| 10.22 | Theorem | Wilks' Theorem (asymptotic χ²_{r-q} distribution of the LRT) | 🚧 Partial | [`wilks_chiSquared_of_quad_approx`](AllOfStatistics/Ch10_Testing.lean#L1201), [`wilks_theorem_simple_1d`](AllOfStatistics/Ch10_Testing.lean#L1340), [`wilks_theorem_simple_1d_logLrtStat`](AllOfStatistics/Ch10_Testing.lean#L1557), [`wilks_theorem_multiparameter`](AllOfStatistics/Ch10_Testing.lean#L2227), [`wilksRejectionRegion`](AllOfStatistics/Ch10_Testing.lean#L2345), [`wilksTest`](AllOfStatistics/Ch10_Testing.lean#L2350), [`wilks_lrt_test_asymptotic_size`](AllOfStatistics/Ch10_Testing.lean#L2357), [`wilks_simple_1d_test_asymptotic_size`](AllOfStatistics/Ch10_Testing.lean#L2437) (1D point-null derived from differentiability & uniform Hessian convergence; multiparameter composite null assumes `o_p(1)` score/LL Taylor remainders directly, like 9.27) |
| 10.24 | Theorem | Bonferroni FWER control at level α | ✅ Proved | [`bonferroni_fwer_control`](AllOfStatistics/Ch10_Testing.lean#L101) |
| 10.26 | Theorem | Benjamini–Hochberg (BH) FDR control theorem | 🚧 Partial | [`bhRejected`](AllOfStatistics/Ch10_Testing.lean#L416), [`bhFDP`](AllOfStatistics/Ch10_Testing.lean#L421), [`bhFDR`](AllOfStatistics/Ch10_Testing.lean#L427), [`benjamini_hochberg_card_eq`](AllOfStatistics/Ch10_Testing.lean#L142), [`benjamini_hochberg_fdr_control`](AllOfStatistics/Ch10_Testing.lean#L557) (Independent case proved; Benjamini–Yekutieli dependent case omitted; [details](FIDELITY.md#ref-1026)) |
| 10.29 | Theorem | Goodness-of-fit χ² test with s estimated parameters (χ²_{k-1-s}) | ✅ Proved | [`pearsonGoFCompositeRejectionRegion`](AllOfStatistics/Ch10_Testing.lean#L3354), [`pearsonGoFCompositeTest`](AllOfStatistics/Ch10_Testing.lean#L3361), [`pearsonGoF_composite_tendstoInDistribution`](AllOfStatistics/Ch10_Testing.lean#L3582), [`pearsonGoF_composite_test_asymptotic_size`](AllOfStatistics/Ch10_Testing.lean#L3647) |
| 10.30 | Theorem | Neyman–Pearson Lemma (most powerful size-α test for simple hypotheses) | ✅ Proved | [`neyman_pearson_lemma`](AllOfStatistics/Ch10_Testing.lean#L151) |

<a id="ch-11"></a>

#### Chapter 11: Bayesian Inference

0/1 proved, 1 partial · 1 supporting result · Module: [`AllOfStatistics/Ch11_Bayes.lean`](AllOfStatistics/Ch11_Bayes.lean) — Posterior mean optimality under squared error, conjugate Normal–Normal posterior formulas, Scheffé's theorem, contraction & Bernstein–von Mises (`KL`, TV, Kolmogorov, weak) + Laplace bridge.

| Ref | Kind | Name / Topic | Status | Lean |
| --- | --- | --- | --- | --- |
| 11.5 | Theorem | Bernstein–von Mises Theorem (asymptotic Normality of the posterior) | 🚧 Partial | [`posterior_contracts_to_truth_ae`](AllOfStatistics/Ch11_Bayes.lean#L891), [`bernstein_von_mises_kl_ae`](AllOfStatistics/Ch11_Bayes.lean#L1117), [`bernstein_von_mises_tvDist_ae`](AllOfStatistics/Ch11_Bayes.lean#L1133), [`bernstein_von_mises_kolmogorov_ae`](AllOfStatistics/Ch11_Bayes.lean#L1192), [`bernstein_von_mises_weak_ae`](AllOfStatistics/Ch11_Bayes.lean#L1215), [`bernstein_von_mises_gaussian`](AllOfStatistics/Ch11_Bayes.lean#L1263), [`laplace_bernstein_von_mises_bridge`](AllOfStatistics/Ch11_Bayes.lean#L1310) (Proves conjugate Normal–Normal KL/TV/Kolmogorov/weak BvM plus a dominated Laplace bridge; general non-Gaussian likelihood LAN expansion not derived from third derivatives) |
| Ch. 11 | Theorem | Posterior mean measurability, Pythagorean risk identity & L² optimality | ✅ Proved | [`posteriorMean`](AllOfStatistics/Ch11_Bayes.lean#L62), [`integral_risk_posteriorMean_eq_add`](AllOfStatistics/Ch11_Bayes.lean#L253), [`integral_risk_posteriorMean_le`](AllOfStatistics/Ch11_Bayes.lean#L278), [`ae_eq_posteriorMean_of_integral_risk_le`](AllOfStatistics/Ch11_Bayes.lean#L315), [`normalPosteriorVar`](AllOfStatistics/Ch11_Bayes.lean#L344), [`normalPosteriorMean`](AllOfStatistics/Ch11_Bayes.lean#L350) |

<a id="ch-12"></a>

#### Chapter 12: Statistical Decision Theory

11/14 proved, 3 partial · 2 supporting results · Module: [`AllOfStatistics/Ch12_DecisionTheory.lean`](AllOfStatistics/Ch12_DecisionTheory.lean) — Minimaxity, admissibility, Blyth's method, finite complete class theorem, univariate Gaussian sample-mean admissibility & minimaxity (`L²` & convex even loss), James–Stein dominance and Gaussian MLE inadmissibility (`p ≥ 3`).

| Ref | Kind | Name / Topic | Status | Lean |
| --- | --- | --- | --- | --- |
| 12.1 | Definition | Frequentist risk R(θ, θ̂) = E_θ[L(θ, θ̂)] & MSE decomposition | 🚧 Partial | [`maxRisk`](AllOfStatistics/Ch12_DecisionTheory.lean#L57), [`mse_eq_tauceti_risk`](AllOfStatistics/Ch06_Models.lean#L70) (Links `maxRisk` (Def. 12.4) & MSE bridge rather than a `Ch12` `TauCeti.risk` alias; [details](FIDELITY.md#ref-121)) |
| 12.4 | Definition | Maximum risk and Bayes risk r(f, θ̂) | ✅ Proved | [`maxRisk`](AllOfStatistics/Ch12_DecisionTheory.lean#L57), [`bayesRisk`](AllOfStatistics/Ch12_DecisionTheory.lean#L62) |
| 12.6 | Definition | Bayes rule minimizing Bayes risk | ✅ Proved | [`isBayesRule_risk_iff_isBayesEstimator`](AllOfStatistics/Ch12_DecisionTheory.lean#L70), [`posteriorMean_isBayesRule`](AllOfStatistics/Ch11_Bayes.lean#L295) |
| 12.7 | Theorem | Posterior risk minimization characterization of Bayes rules | 🚧 Partial | [`isBayesRule_risk_iff_isBayesEstimator`](AllOfStatistics/Ch12_DecisionTheory.lean#L70) (Bridges prior-averaged risk only, without posterior `IsArgminEstimator` characterization; [details](FIDELITY.md#ref-127)) |
| 12.8 | Theorem | Bayes estimators under squared error (posterior mean), L¹, and 0–1 loss | 🚧 Partial | [`integral_risk_posteriorMean_le`](AllOfStatistics/Ch11_Bayes.lean#L278) (Squared-error Bayes optimality of posterior mean in `Ch11_Bayes.lean`; `L¹`/`0–1` pending; [details](FIDELITY.md#ref-128)) |
| 12.10 | Theorem | Minimaxity via least-favorable prior (R(θ, θ̂^f) ≤ r(f, θ̂^f)) | ✅ Proved | [`isMinimaxRule_of_isBayesRule_of_risk_le`](AllOfStatistics/Ch12_DecisionTheory.lean#L86) |
| 12.11 | Theorem | Constant-risk Bayes rule is minimax | ✅ Proved | [`isMinimaxRule_of_isBayesRule_const_risk`](AllOfStatistics/Ch12_DecisionTheory.lean#L98) |
| 12.14 | Theorem | Minimaxity of the Gaussian sample mean X̄ for well-behaved losses | ✅ Proved | [`isMinimaxRule_of_limiting_bayes`](AllOfStatistics/Ch12_DecisionTheory.lean#L1269), [`gaussianSampleMean_isMinimax_convex_even_loss`](AllOfStatistics/Ch12_DecisionTheory.lean#L1416), [`gaussian1D_id_isMinimax_convex_even_loss`](AllOfStatistics/Ch12_DecisionTheory.lean#L1689) (Proved for all convex, even, nonnegative `L¹` losses, incl. squared error, `L¹`, `Lᵖ`, Huber) |
| 12.17 | Definition | Inadmissibility and admissibility of estimators | ✅ Proved | [`IsStronglyInadmissible`](AllOfStatistics/Ch12_DecisionTheory.lean#L153), [`isAdmissible_of_unique_bayes`](AllOfStatistics/Ch12_DecisionTheory.lean#L113) (Admissibility (`TauCeti.IsAdmissibleRisk`), unique Bayes & strong inadmissibility) |
| 12.19 | Theorem | Full-support Bayes rules with continuous risk are admissible | ✅ Proved | [`isAdmissible_of_isBayesRule_continuous`](AllOfStatistics/Ch12_DecisionTheory.lean#L123), [`isAdmissible_of_unique_bayes`](AllOfStatistics/Ch12_DecisionTheory.lean#L113) |
| 12.20 | Theorem | Admissibility of the univariate Gaussian sample mean under squared error | ✅ Proved | [`continuous_gaussianSampleRisk_sq`](AllOfStatistics/Ch12_DecisionTheory.lean#L587), [`gaussianSampleMean_isAdmissible_sqError`](AllOfStatistics/Ch12_DecisionTheory.lean#L1067), [`gaussian1D_id_isAdmissible_sqError`](AllOfStatistics/Ch12_DecisionTheory.lean#L1202) |
| 12.21 | Theorem | Constant-risk admissible estimator is minimax | ✅ Proved | [`isMinimaxRule_of_isAdmissible_const_risk`](AllOfStatistics/Ch12_DecisionTheory.lean#L131) |
| 12.22 | Theorem | Minimaxity of the univariate Gaussian sample mean under squared error | ✅ Proved | [`gaussianSampleMean_isMinimax_sqError`](AllOfStatistics/Ch12_DecisionTheory.lean#L1236), [`gaussian1D_id_isMinimax_sqError`](AllOfStatistics/Ch12_DecisionTheory.lean#L1249) |
| 12.23 | Theorem | Minimax rules are not strongly inadmissible | ✅ Proved | [`IsStronglyInadmissible`](AllOfStatistics/Ch12_DecisionTheory.lean#L153), [`not_isStronglyInadmissible_of_isMinimaxRule`](AllOfStatistics/Ch12_DecisionTheory.lean#L158) |
| §12.6 | Theorem | Blyth's admissible limit theorem & finite complete class theorem | ✅ Proved | [`isAdmissible_of_blyth`](AllOfStatistics/Ch12_DecisionTheory.lean#L174), [`complete_class_finite`](AllOfStatistics/Ch12_DecisionTheory.lean#L187) |
| §12.7 | Theorem | Stein's Paradox: James–Stein risk dominance & Gaussian MLE inadmissibility (p ≥ 3) | ✅ Proved | [`jamesSteinEstimator`](AllOfStatistics/Ch12_DecisionTheory.lean#L200), [`james_stein_dominates_mle`](AllOfStatistics/Ch12_DecisionTheory.lean#L240), [`mle_not_isAdmissibleRisk_of_three_le`](AllOfStatistics/Ch12_DecisionTheory.lean#L309) |

### Part III: Statistical Models and Methods

<a id="ch-13"></a>

#### Chapter 13: Linear and Logistic Regression

10/10 proved · 1 supporting result · Module: [`AllOfStatistics/Ch13_Regression.lean`](AllOfStatistics/Ch13_Regression.lean) — Simple & multiple OLS, Gaussian MLE equivalence, Gauss–Markov BLUE, linear-model consistency, Lindeberg CLT & Studentized CIs, prediction intervals, optimism & Mallows' `C_p`.

| Ref | Kind | Name / Topic | Status | Lean |
| --- | --- | --- | --- | --- |
| 13.1 | Definition | Simple linear regression model | ✅ Proved | [`slrObjective`](AllOfStatistics/Ch13_Regression.lean#L187), [`slr_ols_mean_and_cov`](AllOfStatistics/Ch13_Regression.lean#L429) |
| 13.3 | Definition | Least squares estimates minimizing RSS | ✅ Proved | [`slrObjective`](AllOfStatistics/Ch13_Regression.lean#L187), [`slr_ols_unique_minimizer`](AllOfStatistics/Ch13_Regression.lean#L310) |
| 13.4 | Theorem | Closed-form simple OLS slope/intercept & unbiased σ̂² estimator | ✅ Proved | [`slrBeta0`](AllOfStatistics/Ch13_Regression.lean#L197), [`slrBeta1`](AllOfStatistics/Ch13_Regression.lean#L192), [`slrRSS`](AllOfStatistics/Ch13_Regression.lean#L201), [`slrSigmaSqHat`](AllOfStatistics/Ch13_Regression.lean#L205), [`slr_ols_unique_minimizer`](AllOfStatistics/Ch13_Regression.lean#L310), [`slr_sigmaSqHat_unbiased`](AllOfStatistics/Ch13_Regression.lean#L573) |
| 13.7 | Theorem | Equivalence of OLS and MLE under Gaussian errors | ✅ Proved | [`slrGaussianLogLik`](AllOfStatistics/Ch13_Regression.lean#L689), [`slr_ols_eq_mle`](AllOfStatistics/Ch13_Regression.lean#L697) |
| 13.8 | Theorem | Conditional mean and covariance matrix of simple OLS estimators | ✅ Proved | [`slr_ols_mean_and_cov`](AllOfStatistics/Ch13_Regression.lean#L429) |
| 13.9 | Theorem | Consistency, asymptotic Normality & CIs for simple OLS estimators | ✅ Proved | [`slr_ols_weakly_consistent_of_model`](AllOfStatistics/Ch13_Regression.lean#L883), [`slr_beta1_asymptotically_normal`](AllOfStatistics/Ch13_Regression.lean#L1213), [`slr_beta0_asymptotically_normal`](AllOfStatistics/Ch13_Regression.lean#L1268), [`slr_beta1_isAsymptoticallyNormal`](AllOfStatistics/Ch13_Regression.lean#L1490), [`slr_beta0_isAsymptoticallyNormal`](AllOfStatistics/Ch13_Regression.lean#L1514), [`slr_sigmaSqHat_weakly_consistent`](AllOfStatistics/Ch13_Regression.lean#L2056), [`slr_sqrt_sigmaSqHat_weakly_consistent`](AllOfStatistics/Ch13_Regression.lean#L2221), [`slr_beta1_studentized_asymptotically_normal`](AllOfStatistics/Ch13_Regression.lean#L2387), [`slr_beta0_studentized_asymptotically_normal`](AllOfStatistics/Ch13_Regression.lean#L2466), [`slr_beta1_ci_asymptotic_coverage`](AllOfStatistics/Ch13_Regression.lean#L2543), [`slr_beta0_ci_asymptotic_coverage`](AllOfStatistics/Ch13_Regression.lean#L2625) |
| 13.11 | Theorem | Approximate 1 - α prediction interval for a new response Y_* | ✅ Proved | [`slr_prediction_variance`](AllOfStatistics/Ch13_Regression.lean#L738), [`slrPredHat`](AllOfStatistics/Ch13_Regression.lean#L2657), [`slrPredStdErr`](AllOfStatistics/Ch13_Regression.lean#L2662), [`slrPredictionInterval`](AllOfStatistics/Ch13_Regression.lean#L2667), [`slr_prediction_error_hasLaw_gaussian`](AllOfStatistics/Ch13_Regression.lean#L2726), [`slr_prediction_interval_exact_coverage`](AllOfStatistics/Ch13_Regression.lean#L2776), [`slr_prediction_interval_asymptotic_coverage_gaussian`](AllOfStatistics/Ch13_Regression.lean#L2905), [`slr_prediction_interval_asymptotic_coverage`](AllOfStatistics/Ch13_Regression.lean#L2947), [`slr_prediction_interval_asymptotic_coverage_of_model`](AllOfStatistics/Ch13_Regression.lean#L3077) |
| 13.13 | Theorem | Multiple regression OLS normal equations (XᵀX)⁻¹XᵀY & covariance | ✅ Proved | [`multipleOLS`](AllOfStatistics/Ch13_Regression.lean#L3137), [`ols_minimizer_iff_normal_eq`](AllOfStatistics/Ch13_Regression.lean#L120), [`multipleOLS_unique_minimizer`](AllOfStatistics/Ch13_Regression.lean#L3144), [`multipleOLS_mean_and_covMatrix`](AllOfStatistics/Ch13_Regression.lean#L3178), [`gauss_markov_blue`](AllOfStatistics/Ch13_Regression.lean#L3246) |
| 13.15 | Theorem | Downward bias of training error as an estimate of prediction risk | ✅ Proved | [`training_error_optimism_and_bias`](AllOfStatistics/Ch13_Regression.lean#L3315) |
| 13.18 | Theorem | AIC model selection as approximately unbiased risk estimator | ✅ Proved | [`linearSmootherCp`](AllOfStatistics/Ch13_Regression.lean#L3380), [`linearSmoother_cp_unbiased`](AllOfStatistics/Ch13_Regression.lean#L3389) (Exact unbiasedness of Mallows' `C_p` / Gaussian AIC smoother risk estimator) |
| Ch. 13 | Theorem | Gauss–Markov Theorem (OLS is BLUE among linear unbiased estimators) | ✅ Proved | [`olsObjective`](AllOfStatistics/Ch13_Regression.lean#L93), [`multipleOLS`](AllOfStatistics/Ch13_Regression.lean#L3137), [`gauss_markov_blue`](AllOfStatistics/Ch13_Regression.lean#L3246) |

<a id="ch-14"></a>

#### Chapter 14: Multivariate Models

1/6 proved, 5 partial · Module: [`AllOfStatistics/Ch14_Multivariate.lean`](AllOfStatistics/Ch14_Multivariate.lean) — Affine mean/covariance transforms, MVN properties & joint MLE, Multinomial moments, MLE & asymptotic Normality.

| Ref | Kind | Name / Topic | Status | Lean |
| --- | --- | --- | --- | --- |
| 14.1 | Theorem | Mean and variance of affine transforms aᵀX and AX | 🚧 Partial | [`rvMeanVec`](AllOfStatistics/Ch14_Multivariate.lean#L66), [`rvCovMatrix`](AllOfStatistics/Ch14_Multivariate.lean#L71), [`expectation_dotProduct_rv`](AllOfStatistics/Ch14_Multivariate.lean#L77), [`variance_dotProduct_rv`](AllOfStatistics/Ch14_Multivariate.lean#L87), [`expectation_mulVec_rv`](AllOfStatistics/Ch14_Multivariate.lean#L112), [`covMatrix_mulVec_rv`](AllOfStatistics/Ch14_Multivariate.lean#L120) (Linear transforms `aᵀX`, `AX` proved; additive shift `+ b` pending; [details](FIDELITY.md#ref-141)) |
| 14.2 | Theorem | Multivariate Normal affine representation, whitening & linear functionals | 🚧 Partial | [`mvn_affine`](AllOfStatistics/Ch14_Multivariate.lean#L207), [`mvn_linear`](AllOfStatistics/Ch14_Multivariate.lean#L216), [`mvn_eq_add_sqrt_stdGaussian`](AllOfStatistics/Ch14_Multivariate.lean#L225), [`mvn_mean_eq`](AllOfStatistics/Ch14_Multivariate.lean#L238), [`mvn_covMatrix_eq`](AllOfStatistics/Ch14_Multivariate.lean#L244), [`mvn_marginal_coord`](AllOfStatistics/Ch14_Multivariate.lean#L251), [`mvn_indep_block_iff`](AllOfStatistics/Ch14_Multivariate.lean#L259) (Affine/linear transforms, square-root representation, moments, marginals & block independence proved; conditional MVN & inverse whitening pending; [details](FIDELITY.md#ref-142)) |
| 14.3 | Theorem | MLE of Multivariate Normal mean X̄ and covariance S (MLE scaling) | 🚧 Partial | [`mvnSampleMean`](AllOfStatistics/Ch14_Multivariate.lean#L374), [`mvnSampleCov`](AllOfStatistics/Ch14_Multivariate.lean#L379), [`mvnLogLik`](AllOfStatistics/Ch14_Multivariate.lean#L386), [`mvn_mle_mean_unique_minimizer`](AllOfStatistics/Ch14_Multivariate.lean#L441), [`mvn_mle_joint_le`](AllOfStatistics/Ch14_Multivariate.lean#L504) (Global joint optimality & `X̄` uniqueness proved; `S` uniqueness pending; [details](FIDELITY.md#ref-143)) |
| 14.4 | Theorem | Multinomial marginals, mean vector np, and covariance matrix | ✅ Proved | [`multinomial_marginal_binomial`](AllOfStatistics/Ch14_Multivariate.lean#L708), [`multinomial_mean`](AllOfStatistics/Ch14_Multivariate.lean#L714), [`multinomial_variance`](AllOfStatistics/Ch14_Multivariate.lean#L729), [`multinomial_covariance`](AllOfStatistics/Ch14_Multivariate.lean#L739), [`multinomial_covMatrix`](AllOfStatistics/Ch14_Multivariate.lean#L748) |
| 14.5 | Theorem | MLE of Multinomial cell probabilities p̂ = X / n | 🚧 Partial | [`multinomialMLE`](AllOfStatistics/Ch14_Multivariate.lean#L757), [`multinomial_mle_maximizes_logLik`](AllOfStatistics/Ch14_Multivariate.lean#L779) (Global optimality proved; uniqueness `q = p̂` pending; [details](FIDELITY.md#ref-145)) |
| 14.6 | Theorem | Asymptotic Normality of the Multinomial MLE | 🚧 Partial | [`multinomial_mle_asymptotically_normal`](AllOfStatistics/Ch14_Multivariate.lean#L921) (Stated for i.i.d. one-hot sums without explicit `Multinomial(n, p)` convolution bridge; [details](FIDELITY.md#ref-146)) |

<a id="ch-15"></a>

#### Chapter 15: Inference About Independence

8/9 proved, 1 partial · Module: [`AllOfStatistics/Ch15_ContingencyTables.lean`](AllOfStatistics/Ch15_ContingencyTables.lean) — 2×2 and general finite I×J contingency table χ²/G² independence tests, delta-method odds ratios, discrete–continuous CDFs, two-sample KS distance, rare-disease limit.

| Ref | Kind | Name / Topic | Status | Lean |
| --- | --- | --- | --- | --- |
| 15.1 | Definition | Odds ratio ψ and log odds ratio γ in a 2×2 table | ✅ Proved | [`oddsRatio`](AllOfStatistics/Ch15_ContingencyTables.lean#L106), [`logOddsRatio`](AllOfStatistics/Ch15_ContingencyTables.lean#L111) |
| 15.2 | Theorem | Independence equivalence in 2×2 tables (Y ⫫ Z ⇔ ψ = 1 ⇔ γ = 0) | ✅ Proved | [`indep_iff_oddsRatio_eq_one`](AllOfStatistics/Ch15_ContingencyTables.lean#L129), [`indep_iff_logOddsRatio_eq_zero`](AllOfStatistics/Ch15_ContingencyTables.lean#L179) |
| 15.3 | Theorem | 2×2 Likelihood ratio test for independence (G² ~ χ²₁) | ✅ Proved | [`lrtStatistic`](AllOfStatistics/Ch15_ContingencyTables.lean#L196), [`chiSq_lrt_nonneg`](AllOfStatistics/Ch15_ContingencyTables.lean#L314), [`lrt_eq_zero_iff_indep`](AllOfStatistics/Ch15_ContingencyTables.lean#L347), [`lrtStatistic_asymptotically_chiSq`](AllOfStatistics/Ch15_ContingencyTables.lean#L1498) |
| 15.4 | Theorem | Pearson's χ² test for independence in 2×2 tables | ✅ Proved | [`pearsonChiSq`](AllOfStatistics/Ch15_ContingencyTables.lean#L190), [`chiSq_lrt_nonneg`](AllOfStatistics/Ch15_ContingencyTables.lean#L314), [`chiSq_eq_zero_iff_indep`](AllOfStatistics/Ch15_ContingencyTables.lean#L327), [`pearsonChiSq_asymptotically_chiSq`](AllOfStatistics/Ch15_ContingencyTables.lean#L1176) |
| 15.6 | Theorem | MLEs and delta-method standard errors for ψ and γ | ✅ Proved | [`logOddsRatio_mle_asymptotically_normal`](AllOfStatistics/Ch15_ContingencyTables.lean#L721), [`oddsRatio_mle_asymptotically_normal`](AllOfStatistics/Ch15_ContingencyTables.lean#L864) |
| 15.9 | Theorem | Likelihood ratio test for independence in I × J contingency tables | ✅ Proved | [`lrtStatistic`](AllOfStatistics/Ch15_ContingencyTables.lean#L196), [`pearsonChiSq`](AllOfStatistics/Ch15_ContingencyTables.lean#L190), [`chiSq_lrt_nonneg`](AllOfStatistics/Ch15_ContingencyTables.lean#L314), [`lrt_eq_zero_iff_indep`](AllOfStatistics/Ch15_ContingencyTables.lean#L347), [`abs_lrtStatistic_sub_pearsonChiSq_le`](AllOfStatistics/Ch15_ContingencyTables.lean#L490), [`indepLogLinearSubspace`](AllOfStatistics/Ch15_ContingencyTables.lean#L2196), [`finrank_indepLogLinearSubspace`](AllOfStatistics/Ch15_ContingencyTables.lean#L2223), [`pearsonChiSq_IJ_asymptotically_chiSq`](AllOfStatistics/Ch15_ContingencyTables.lean#L2736), [`lrtStatistic_IJ_asymptotically_chiSq`](AllOfStatistics/Ch15_ContingencyTables.lean#L2802), [`pearsonChiSq_IJ_asymptotically_chiSq_of_hasLaw`](AllOfStatistics/Ch15_ContingencyTables.lean#L2950), [`lrtStatistic_IJ_asymptotically_chiSq_of_hasLaw`](AllOfStatistics/Ch15_ContingencyTables.lean#L3029) |
| 15.11 | Theorem | Independence of discrete Y and continuous Z via equality of CDFs | ✅ Proved | [`condCDF`](AllOfStatistics/Ch15_ContingencyTables.lean#L1823), [`discrete_continuous_indep_iff_eq_cdf`](AllOfStatistics/Ch15_ContingencyTables.lean#L1831), [`discrete_continuous_indep_iff_condCDF_eq_cdf`](AllOfStatistics/Ch15_ContingencyTables.lean#L1928) |
| 15.12 | Theorem | Two-sample Kolmogorov–Smirnov test limiting distribution | 🚧 Partial | [`ksTwoSampleDist`](AllOfStatistics/Ch15_ContingencyTables.lean#L1958), [`ksTwoSampleDist_eq_iSup`](AllOfStatistics/Ch15_ContingencyTables.lean#L1965), [`ksTwoSampleDist_le_add_kolmogorovDist`](AllOfStatistics/Ch15_ContingencyTables.lean#L1994), [`measurable_ksTwoSampleDist`](AllOfStatistics/Ch15_ContingencyTables.lean#L2027) (Two-sample KS distance, measurability & finite-sample triangle bounds formalized; Brownian-bridge limit pending) |
| 15.13 | Theorem | Rare-disease approximation of relative risk by the odds ratio | ✅ Proved | [`relativeRisk`](AllOfStatistics/Ch15_ContingencyTables.lean#L2068), [`relativeRisk_div_oddsRatio`](AllOfStatistics/Ch15_ContingencyTables.lean#L2074), [`rare_disease_oddsRatio_approx_relRisk`](AllOfStatistics/Ch15_ContingencyTables.lean#L2150) |

<a id="ch-16"></a>

#### Chapter 16: Causal Inference

4/4 proved · 1 supporting result · Module: [`AllOfStatistics/Ch16_CausalInference.lean`](AllOfStatistics/Ch16_CausalInference.lean) — Potential outcomes, confounded counterexamples, randomization ATE/CATE identification, back-door adjustment, TauCeti MAR bridge & AIPW double robustness.

| Ref | Kind | Name / Topic | Status | Lean |
| --- | --- | --- | --- | --- |
| 16.1 | Theorem | Association is not causation (θ ≠ α in general) | ✅ Proved | [`condMeanDiff`](AllOfStatistics/Ch16_CausalInference.lean#L241), [`association_not_causation`](AllOfStatistics/Ch16_CausalInference.lean#L298) |
| 16.3 | Theorem | Randomization eliminates confounding (θ = α and consistent estimation) | ✅ Proved | [`ate_eq_diff_cond_exp_of_indep`](AllOfStatistics/Ch16_CausalInference.lean#L98), [`cond_exp_eq_exp_of_indep`](AllOfStatistics/Ch16_CausalInference.lean#L70), [`ate_eq_condMeanDiff_of_indep`](AllOfStatistics/Ch16_CausalInference.lean#L246) |
| 16.4 | Theorem | Randomization identifies conditional causal effect θ(x) = r(x) | ✅ Proved | [`cate`](AllOfStatistics/Ch16_CausalInference.lean#L355), [`condMeanDiffGiven`](AllOfStatistics/Ch16_CausalInference.lean#L361), [`randomization_cond_causal_effect`](AllOfStatistics/Ch16_CausalInference.lean#L417), [`cond_causal_effect_not_identifiable_without_randomization`](AllOfStatistics/Ch16_CausalInference.lean#L455) |
| 16.6 | Theorem | Back-door / conditional ignorability adjustment formula for θ(x) | ✅ Proved | [`backdoor_adjustment_formula`](AllOfStatistics/Ch16_CausalInference.lean#L821), [`backdoor_adjustment_cate`](AllOfStatistics/Ch16_CausalInference.lean#L877), [`condIndep_isMissingAtRandom_of_finite`](AllOfStatistics/Ch16_CausalInference.lean#L654) |
| §16.4 | Theorem | AIPW double robustness & causal mean identification under ignorability | ✅ Proved | [`obsOutcome`](AllOfStatistics/Ch16_CausalInference.lean#L59), [`ate`](AllOfStatistics/Ch16_CausalInference.lean#L63), [`aipw_double_robustness_bridge`](AllOfStatistics/Ch16_CausalInference.lean#L125), [`aipw_causal_mean_eq`](AllOfStatistics/Ch16_CausalInference.lean#L206) |

<a id="ch-17"></a>

#### Chapter 17: Directed Graphs and Conditional Independence

6/6 proved · 1 supporting result · Module: [`AllOfStatistics/Ch17_GraphicalModels.lean`](AllOfStatistics/Ch17_GraphicalModels.lean) — Graphoid axioms, recursive DAG factorization ↔ local Markov equivalence, d-separation soundness & completeness + faithfulness, Verma–Pearl Markov equivalence.

| Ref | Kind | Name / Topic | Status | Lean |
| --- | --- | --- | --- | --- |
| 17.1 | Definition | Conditional independence X ⫫ Y \| Z | ✅ Proved | [`condIndep_symmetry`](AllOfStatistics/Ch17_GraphicalModels.lean#L340), [`condIndep_graphoid_axioms`](AllOfStatistics/Ch17_GraphicalModels.lean#L381) (Via `TauCeti.GraphicalModel.CondIndep`) |
| 17.2 | Theorem | Graphoid / conditional independence axioms | ✅ Proved | [`IsSemiGraphoid`](AllOfStatistics/Ch17_GraphicalModels.lean#L311), [`IsGraphoid`](AllOfStatistics/Ch17_GraphicalModels.lean#L327), [`condIndep_semigraphoid`](AllOfStatistics/Ch17_GraphicalModels.lean#L362), [`condIndep_intersection_pos`](AllOfStatistics/Ch17_GraphicalModels.lean#L372), [`condIndep_graphoid_axioms`](AllOfStatistics/Ch17_GraphicalModels.lean#L381) |
| 17.3 | Definition | Distribution Markov (factorizes) over a DAG G | ✅ Proved | [`DAG`](AllOfStatistics/Ch17_GraphicalModels.lean#L48), [`FactorsOverDAG`](AllOfStatistics/Ch17_GraphicalModels.lean#L88), [`factorsOverDAG_sum_eq_one`](AllOfStatistics/Ch17_GraphicalModels.lean#L639) |
| 17.6 | Theorem | Local Markov condition equivalence to DAG factorization | ✅ Proved | [`IsLocalMarkovDAG`](AllOfStatistics/Ch17_GraphicalModels.lean#L516), [`factorsOverDAG_iff_localMarkov`](AllOfStatistics/Ch17_GraphicalModels.lean#L851) |
| 17.10 | Theorem | d-separation theorem (faithful Markov distributions) | ✅ Proved | [`IsDSeparated`](AllOfStatistics/Ch17_GraphicalModels.lean#L898), [`isDSeparated_iff_isMoralSeparated`](AllOfStatistics/Ch17_GraphicalModels.lean#L1834), [`d_separation_sound`](AllOfStatistics/Ch17_GraphicalModels.lean#L2180), [`d_separation_complete`](AllOfStatistics/Ch17_GraphicalModels.lean#L4532), [`d_separation_iff_forall_factorsOverDAG`](AllOfStatistics/Ch17_GraphicalModels.lean#L4564), [`d_separation_iff_forall_factorsOverDAG_pi`](AllOfStatistics/Ch17_GraphicalModels.lean#L4580), [`IsFaithful`](AllOfStatistics/Ch17_GraphicalModels.lean#L4598), [`IsFaithfulPi`](AllOfStatistics/Ch17_GraphicalModels.lean#L4605), [`IsFaithfulDisjoint`](AllOfStatistics/Ch17_GraphicalModels.lean#L4613), [`d_separation_iff_condIndep_of_faithful`](AllOfStatistics/Ch17_GraphicalModels.lean#L4622), [`d_separation_iff_condIndep_of_faithful_pi`](AllOfStatistics/Ch17_GraphicalModels.lean#L4630), [`d_separation_iff_condIndep_of_faithfulDisjoint`](AllOfStatistics/Ch17_GraphicalModels.lean#L4638), [`exists_pos_nonfaithful_distribution_iff`](AllOfStatistics/Ch17_GraphicalModels.lean#L4754) |
| 17.13 | Theorem | Markov equivalence of DAGs via skeleton & unshielded colliders | ✅ Proved | [`IsUnshieldedCollider`](AllOfStatistics/Ch17_GraphicalModels.lean#L2195), [`MarkovEquivalent`](AllOfStatistics/Ch17_GraphicalModels.lean#L3243), [`markovEquivalent_iff_sameSkeletonAndColliders`](AllOfStatistics/Ch17_GraphicalModels.lean#L3768), [`sameDSeparations_iff_sameSkeletonAndColliders`](AllOfStatistics/Ch17_GraphicalModels.lean#L3783) |
| §17.3 | Definition | Finite DAG structure & 3-node Markov chain conditional independence | ✅ Proved | [`DAG`](AllOfStatistics/Ch17_GraphicalModels.lean#L48), [`chainDAG3`](AllOfStatistics/Ch17_GraphicalModels.lean#L258), [`markov_chain_condIndep`](AllOfStatistics/Ch17_GraphicalModels.lean#L211), [`condIndep_of_factorsOver_chainDAG3`](AllOfStatistics/Ch17_GraphicalModels.lean#L263) |

<a id="ch-18"></a>

#### Chapter 18: Undirected Graphs

2/2 proved · 1 supporting result · Module: [`AllOfStatistics/Ch18_UndirectedGraphs.lean`](AllOfStatistics/Ch18_UndirectedGraphs.lean) — Pairwise/local/global Markov properties on undirected graphs, positive-law equivalence, and Hammersley–Clifford via Möbius potentials for finite discrete laws and strictly positive measurable densities on general product measure spaces (including ℝ^p Gaussian graphical models and CondIndepFun).

| Ref | Kind | Name / Topic | Status | Lean |
| --- | --- | --- | --- | --- |
| 18.1 | Theorem | Graph separation implies conditional independence under pairwise Markov | ✅ Proved | [`IsSeparated`](AllOfStatistics/Ch18_UndirectedGraphs.lean#L82), [`IsPairwiseMarkov`](AllOfStatistics/Ch18_UndirectedGraphs.lean#L125), [`IsGlobalMarkov`](AllOfStatistics/Ch18_UndirectedGraphs.lean#L139), [`IsPairwiseMarkov.isGlobalMarkov_of_pos`](AllOfStatistics/Ch18_UndirectedGraphs.lean#L422), [`GibbsFactorizes.isGlobalMarkov`](AllOfStatistics/Ch18_UndirectedGraphs.lean#L641), [`DensityIsPairwiseMarkov`](AllOfStatistics/Ch18_UndirectedGraphs.lean#L1689), [`DensityIsGlobalMarkov`](AllOfStatistics/Ch18_UndirectedGraphs.lean#L1699), [`DensityIsPairwiseMarkov.isGlobalMarkov_of_pos`](AllOfStatistics/Ch18_UndirectedGraphs.lean#L1963), [`densityCondIndep_imp_condIndepFun`](AllOfStatistics/Ch18_UndirectedGraphs.lean#L2514) |
| 18.3 | Theorem | Equivalence of pairwise and global Markov properties for positive laws | ✅ Proved | [`pairwiseMarkov_iff_globalMarkov_of_pos`](AllOfStatistics/Ch18_UndirectedGraphs.lean#L430), [`localMarkov_iff_globalMarkov_of_pos`](AllOfStatistics/Ch18_UndirectedGraphs.lean#L437), [`densityPairwiseMarkov_iff_globalMarkov_of_pos`](AllOfStatistics/Ch18_UndirectedGraphs.lean#L1974), [`densityLocalMarkov_iff_globalMarkov_of_pos`](AllOfStatistics/Ch18_UndirectedGraphs.lean#L1987) |
| §18.3 | Theorem | Hammersley–Clifford Theorem (Gibbs clique factorization ↔ Markov properties) | ✅ Proved | [`IsClique`](AllOfStatistics/Ch18_UndirectedGraphs.lean#L460), [`GibbsFactorizes`](AllOfStatistics/Ch18_UndirectedGraphs.lean#L468), [`hammersley_clifford`](AllOfStatistics/Ch18_UndirectedGraphs.lean#L1153), [`gibbsFactorizes_iff_globalMarkov_of_pos`](AllOfStatistics/Ch18_UndirectedGraphs.lean#L1160), [`gibbsFactorizes_iff_localMarkov_of_pos`](AllOfStatistics/Ch18_UndirectedGraphs.lean#L1167), [`MeasurableGibbsFactorizes`](AllOfStatistics/Ch18_UndirectedGraphs.lean#L2015), [`density_hammersley_clifford`](AllOfStatistics/Ch18_UndirectedGraphs.lean#L2438), [`density_gibbsFactorizes_iff_globalMarkov_of_pos`](AllOfStatistics/Ch18_UndirectedGraphs.lean#L2446), [`ggm_gibbsFactorizes_and_globalMarkov`](AllOfStatistics/Ch18_UndirectedGraphs.lean#L3272) |

<a id="ch-19"></a>

#### Chapter 19: Log-Linear Models

8/8 proved · Module: [`AllOfStatistics/Ch19_LogLinearModels.lean`](AllOfStatistics/Ch19_LogLinearModels.lean) — Möbius log-linear expansion & uniqueness, Lemma 19.5 / Thm 19.4, graphical vs. hierarchical (`K₃` counterexample), deviance monotonicity & composite/hierarchical Wilks `χ²_ν`.

| Ref | Kind | Name / Topic | Status | Lean |
| --- | --- | --- | --- | --- |
| 19.1 | Theorem | Hierarchical log-linear expansion of a positive joint PMF | ✅ Proved | [`mobiusLogLinearCoeff`](AllOfStatistics/Ch19_LogLinearModels.lean#L79), [`log_linear_expansion`](AllOfStatistics/Ch19_LogLinearModels.lean#L238), [`log_linear_unique`](AllOfStatistics/Ch19_LogLinearModels.lean#L300) |
| 19.4 | Theorem | Conditional independence criterion via vanishing cross ψ-terms | ✅ Proved | [`condIndep_iff_cross_psi_zero`](AllOfStatistics/Ch19_LogLinearModels.lean#L543) |
| 19.5 | Lemma | Product factorization characterization of X_b ⫫ X_c \| X_a | ✅ Proved | [`condIndep_iff_factorization`](AllOfStatistics/Ch19_LogLinearModels.lean#L502) |
| 19.6 | Definition | Graphical log-linear model | ✅ Proved | [`interactionGraph`](AllOfStatistics/Ch19_LogLinearModels.lean#L678), [`IsGraphicalModel`](AllOfStatistics/Ch19_LogLinearModels.lean#L687), [`isGraphicalModel_iff_exists_simpleGraph`](AllOfStatistics/Ch19_LogLinearModels.lean#L692) |
| 19.8 | Definition | Hierarchical log-linear model | ✅ Proved | [`IsHierarchicalModel`](AllOfStatistics/Ch19_LogLinearModels.lean#L664), [`downwardClosure`](AllOfStatistics/Ch19_LogLinearModels.lean#L658), [`isHierarchicalModel_downwardClosure`](AllOfStatistics/Ch19_LogLinearModels.lean#L668) |
| 19.9 | Lemma | Every graphical log-linear model is hierarchical | ✅ Proved | [`graphical_is_hierarchical`](AllOfStatistics/Ch19_LogLinearModels.lean#L729), [`hierarchical_not_graphical_counterexample`](AllOfStatistics/Ch19_LogLinearModels.lean#L743) |
| 19.13 | Definition | Deviance of a log-linear submodel | ✅ Proved | [`tableLogLik`](AllOfStatistics/Ch19_LogLinearModels.lean#L795), [`saturatedLogLik`](AllOfStatistics/Ch19_LogLinearModels.lean#L804), [`submodelLogLik`](AllOfStatistics/Ch19_LogLinearModels.lean#L874), [`deviance`](AllOfStatistics/Ch19_LogLinearModels.lean#L881), [`deviance_nonneg`](AllOfStatistics/Ch19_LogLinearModels.lean#L896), [`deviance_antitone_in_model`](AllOfStatistics/Ch19_LogLinearModels.lean#L910), [`deviance_eq_two_sum_log_ratio`](AllOfStatistics/Ch19_LogLinearModels.lean#L1032) |
| 19.14 | Theorem | Asymptotic χ²_ν null distribution of the deviance | ✅ Proved | [`wilks_subspace_chiSquared`](AllOfStatistics/Ch19_LogLinearModels.lean#L1355), [`wilks_deviance_of_quad_approx`](AllOfStatistics/Ch19_LogLinearModels.lean#L1395), [`birch_orthogonality_of_submodel_mle`](AllOfStatistics/Ch19_LogLinearModels.lean#L1957), [`submodel_mle_exists_of_pos`](AllOfStatistics/Ch19_LogLinearModels.lean#L2114), [`submodel_mle_consistent_of_pos`](AllOfStatistics/Ch19_LogLinearModels.lean#L2248), [`finrank_orth_whitenedModelSpace`](AllOfStatistics/Ch19_LogLinearModels.lean#L2465), [`pearson_submodel_tendstoInDistribution`](AllOfStatistics/Ch19_LogLinearModels.lean#L2804), [`deviance_submodel_tendstoInDistribution`](AllOfStatistics/Ch19_LogLinearModels.lean#L2967), [`finrank_logLinearSubspace`](AllOfStatistics/Ch19_LogLinearModels.lean#L3606), [`hierarchical_deviance_tendstoInDistribution`](AllOfStatistics/Ch19_LogLinearModels.lean#L3821), [`hierarchical_deviance_tendstoInDistribution_of_isHierarchical`](AllOfStatistics/Ch19_LogLinearModels.lean#L4186) |

<a id="ch-20"></a>

#### Chapter 20: Nonparametric Curve Estimation

10/15 proved, 5 partial · Module: [`AllOfStatistics/Ch20_Nonparametric.lean`](AllOfStatistics/Ch20_Nonparametric.lean) — ISE/MISE decomposition, histograms (`C^{1,1}` bias, `h_* ≍ n^{-1/3}`, LOOCV & shortcut, simultaneous bands), KDE bounds/CV/Stone grid reduction, Nadaraya–Watson & hat-matrix LOOCV.

| Ref | Kind | Name / Topic | Status | Lean |
| --- | --- | --- | --- | --- |
| 20.1 | Lemma | Integrated squared error & MISE = ∫ bias² + ∫ variance | ✅ Proved | [`ise`](AllOfStatistics/Ch20_Nonparametric.lean#L66), [`mise`](AllOfStatistics/Ch20_Nonparametric.lean#L71), [`lintegral_ise_swap`](AllOfStatistics/Ch20_Nonparametric.lean#L79), [`mise_eq_int_bias_sq_add_int_variance`](AllOfStatistics/Ch20_Nonparametric.lean#L98) |
| 20.3 | Theorem | Mean and variance of histogram density estimator | ✅ Proved | [`histogramEstimator`](AllOfStatistics/Ch20_Nonparametric.lean#L283), [`histMeanDensity`](AllOfStatistics/Ch20_Nonparametric.lean#L291), [`histogram_mean_and_variance`](AllOfStatistics/Ch20_Nonparametric.lean#L455), [`histogram_mise_decomp`](AllOfStatistics/Ch20_Nonparametric.lean#L535), [`histogram_bias_sq_bound_of_lipschitz`](AllOfStatistics/Ch20_Nonparametric.lean#L819) |
| 20.4 | Theorem | MISE expansion and optimal binwidth h_* ≍ n⁻¹/³ for histograms | 🚧 Partial | [`asympHistMISE`](AllOfStatistics/Ch20_Nonparametric.lean#L908), [`histOptimalBinWidth`](AllOfStatistics/Ch20_Nonparametric.lean#L913), [`histogram_mise_optimal_binwidth`](AllOfStatistics/Ch20_Nonparametric.lean#L920), [`histogram_asymp_bias_of_lipschitz_deriv`](AllOfStatistics/Ch20_Nonparametric.lean#L991) (Proves `C^{1,1}` bias asymptotic with explicit `O(h³)` bound and exact `O(n^{-2/3})` minimization of `asympHistMISE`; combined variance remainder in one MISE theorem pending) |
| 20.5 | Definition | Cross-validation risk estimator Ĵ(h) for histograms | ✅ Proved | [`histogramLOO`](AllOfStatistics/Ch20_Nonparametric.lean#L1269), [`histogramCV`](AllOfStatistics/Ch20_Nonparametric.lean#L1276) |
| 20.6 | Theorem | Approximate unbiasedness of histogram cross-validation | ✅ Proved | [`histogram_cv_unbiased`](AllOfStatistics/Ch20_Nonparametric.lean#L1304) |
| 20.7 | Theorem | Exact algebraic shortcut formula for histogram cross-validation score | ✅ Proved | [`histogram_cv_shortcut`](AllOfStatistics/Ch20_Nonparametric.lean#L1574) |
| 20.9 | Definition | Confidence band / envelope for density estimation | ✅ Proved | [`IsDensityConfidenceBand`](AllOfStatistics/Ch20_Nonparametric.lean#L1664), [`HasAsymptoticDensityConfidenceBand`](AllOfStatistics/Ch20_Nonparametric.lean#L1675), [`histConfidenceHalfWidth`](AllOfStatistics/Ch20_Nonparametric.lean#L1684), [`histBandLower`](AllOfStatistics/Ch20_Nonparametric.lean#L1689), [`histBandUpper`](AllOfStatistics/Ch20_Nonparametric.lean#L1694) |
| 20.10 | Theorem | Simultaneous histogram confidence band using √(m) asymptotics | 🚧 Partial | [`histogram_confidence_band`](AllOfStatistics/Ch20_Nonparametric.lean#L1731), [`histogram_confidence_band_normal`](AllOfStatistics/Ch20_Nonparametric.lean#L1894), [`histogram_confidence_band_asymptotic`](AllOfStatistics/Ch20_Nonparametric.lean#L2023) (Proves asymptotic simultaneous band for `histMeanDensity ν m` at fixed bin count `m` via CLT + Delta method + Bonferroni; decreasing `h_n → 0` bias-envelope band for `f` pending) |
| 20.12 | Definition | Kernel density estimator (KDE) | ✅ Proved | [`scaledKernel`](AllOfStatistics/Ch20_Nonparametric.lean#L2359), [`kde_integral_eq_one`](AllOfStatistics/Ch20_Nonparametric.lean#L2372), [`kde_conv_measure_bridge`](AllOfStatistics/Ch20_Nonparametric.lean#L2381), [`kde_expectation_eq_conv`](AllOfStatistics/Ch20_Nonparametric.lean#L2471) |
| 20.14 | Theorem | KDE MISE expansion and optimal bandwidth h_* ≍ n⁻¹/⁵ | 🚧 Partial | [`kde_bias_bound`](AllOfStatistics/Ch20_Nonparametric.lean#L2491), [`kde_variance_bound`](AllOfStatistics/Ch20_Nonparametric.lean#L2721), [`kde_integrated_variance_bound`](AllOfStatistics/Ch20_Nonparametric.lean#L2754), [`asympKDEMISE`](AllOfStatistics/Ch20_Nonparametric.lean#L2873), [`kdeOptimalBandwidth`](AllOfStatistics/Ch20_Nonparametric.lean#L2878), [`kde_mise_optimal_bandwidth`](AllOfStatistics/Ch20_Nonparametric.lean#L2885) (Proves bias/variance bounds and exact `O(n^{-4/5})` minimization of `asympKDEMISE`; `C²` Taylor remainder assembly into full MISE asymptotic pending) |
| 20.15 | Theorem | KDE leave-one-out cross-validation score and unbiasedness | ✅ Proved | [`kdeLOO`](AllOfStatistics/Ch20_Nonparametric.lean#L2951), [`kdeCV`](AllOfStatistics/Ch20_Nonparametric.lean#L2956), [`kdeCV_unbiased`](AllOfStatistics/Ch20_Nonparametric.lean#L2963) |
| 20.16 | Theorem | Stone's Theorem (asymptotic optimality of KDE cross-validation) | 🚧 Partial | [`stone_oracle_ratio_bound`](AllOfStatistics/Ch20_Nonparametric.lean#L3362), [`stone_cv_optimality`](AllOfStatistics/Ch20_Nonparametric.lean#L3401) (Proves oracle-ratio reduction `ISE(h_cv) / inf ISE →ᵖ 1` over finite bandwidth grids `H_n` assuming uniform relative CV and stochastic ISE convergence) |
| 20.20 | Definition | Nadaraya–Watson kernel regression estimator | ✅ Proved | [`nwWeight`](AllOfStatistics/Ch20_Nonparametric.lean#L3491), [`linearSmoother`](AllOfStatistics/Ch20_Nonparametric.lean#L3496), [`nadarayaWatson`](AllOfStatistics/Ch20_Nonparametric.lean#L3501) |
| 20.21 | Theorem | MISE expansion for Nadaraya–Watson regression | 🚧 Partial | [`mse_linearSmoother`](AllOfStatistics/Ch20_Nonparametric.lean#L3532), [`nadarayaWatson_mse`](AllOfStatistics/Ch20_Nonparametric.lean#L3582), [`nadarayaWatson_bias_bound`](AllOfStatistics/Ch20_Nonparametric.lean#L3596) (Proves exact fixed-design MSE decomposition and compact-support Lipschitz bias bound; full `O(h⁴ + (nh)⁻¹)` asymptotic MISE expansion pending) |
| 20.22 | Theorem | Hat-matrix shortcut for leave-one-out regression cross-validation | ✅ Proved | [`linearSmootherLOO`](AllOfStatistics/Ch20_Nonparametric.lean#L3640), [`nadarayaWatsonLOO`](AllOfStatistics/Ch20_Nonparametric.lean#L3644), [`linearSmoother_loocv_shortcut`](AllOfStatistics/Ch20_Nonparametric.lean#L3652), [`nadarayaWatson_loocv_shortcut`](AllOfStatistics/Ch20_Nonparametric.lean#L3677) |

<a id="ch-21"></a>

#### Chapter 21: Smoothing Using Orthogonal Functions

6/8 proved, 2 partial · 1 supporting result · Module: [`AllOfStatistics/Ch21_OrthogonalFunctions.lean`](AllOfStatistics/Ch21_OrthogonalFunctions.lean) — Series density coeff moments/`L²` risk/Stein unbiased risk/bands, Gaussian sequence ellipsoid minimax bridge, series regression risk & CI, Haar wavelets & universal thresholding.

| Ref | Kind | Name / Topic | Status | Lean |
| --- | --- | --- | --- | --- |
| 21.4 | Theorem | Mean and variance of orthogonal series coefficient estimators β̂_j | ✅ Proved | [`IsOrthonormalSystem`](AllOfStatistics/Ch21_OrthogonalFunctions.lean#L64), [`seriesDensityTrueCoeff`](AllOfStatistics/Ch21_OrthogonalFunctions.lean#L70), [`seriesDensityCoeff`](AllOfStatistics/Ch21_OrthogonalFunctions.lean#L76), [`seriesDensityEstimator`](AllOfStatistics/Ch21_OrthogonalFunctions.lean#L82), [`seriesDensity_coeff_mean_var`](AllOfStatistics/Ch21_OrthogonalFunctions.lean#L90) |
| 21.5 | Theorem | L² risk formula & unbiased Stein risk estimate for series density | ✅ Proved | [`seriesDensity_l2_error_identity`](AllOfStatistics/Ch21_OrthogonalFunctions.lean#L144), [`seriesDensity_risk_formula`](AllOfStatistics/Ch21_OrthogonalFunctions.lean#L237), [`seriesDensity_risk_formula_tsum`](AllOfStatistics/Ch21_OrthogonalFunctions.lean#L325), [`seriesDensitySteinRisk`](AllOfStatistics/Ch21_OrthogonalFunctions.lean#L346), [`seriesDensityRiskHat`](AllOfStatistics/Ch21_OrthogonalFunctions.lean#L354), [`seriesDensity_stein_risk_unbiased`](AllOfStatistics/Ch21_OrthogonalFunctions.lean#L421) |
| 21.6 | Theorem | Approximate 1 - α confidence band for orthogonal series density | 🚧 Partial | [`seriesDensity_confidence_band`](AllOfStatistics/Ch21_OrthogonalFunctions.lean#L538), [`seriesDensity_pointwise_clt_interval`](AllOfStatistics/Ch21_OrthogonalFunctions.lean#L650) (Proves Hoeffding envelope band for truncated `f_J` and pointwise CLT interval at fixed `t, J`; simultaneous asymptotic `L²`/supremum band pending) |
| 21.8 | Theorem | Asymptotic normality of nonparametric regression coefficients β̂_j | ✅ Proved | [`IsDiscreteOrthonormalOn`](AllOfStatistics/Ch21_OrthogonalFunctions.lean#L875), [`isDiscreteOrthonormalOn_stdBasis`](AllOfStatistics/Ch21_OrthogonalFunctions.lean#L880), [`seriesRegCoeff`](AllOfStatistics/Ch21_OrthogonalFunctions.lean#L901), [`seriesRegEstimator`](AllOfStatistics/Ch21_OrthogonalFunctions.lean#L906), [`seriesReg_coeff_gaussian`](AllOfStatistics/Ch21_OrthogonalFunctions.lean#L1092), [`seriesReg_coeff_clt`](AllOfStatistics/Ch21_OrthogonalFunctions.lean#L1137), [`seriesReg_coeff_fixedDesign_clt_of_lindeberg`](AllOfStatistics/Ch21_OrthogonalFunctions.lean#L1166), [`seriesReg_coeff_fixedDesign_clt`](AllOfStatistics/Ch21_OrthogonalFunctions.lean#L1247), [`seriesReg_coeff_fixedDesign_clt_of_orthonormal`](AllOfStatistics/Ch21_OrthogonalFunctions.lean#L1411) |
| 21.9 | Theorem | Series regression risk R(J) bias–variance expansion | ✅ Proved | [`seriesReg_coeff_mean_var_cov`](AllOfStatistics/Ch21_OrthogonalFunctions.lean#L917), [`seriesReg_risk_formula`](AllOfStatistics/Ch21_OrthogonalFunctions.lean#L1439), [`seriesReg_risk_formula_general`](AllOfStatistics/Ch21_OrthogonalFunctions.lean#L1602), [`seriesReg_risk_formula_complete`](AllOfStatistics/Ch21_OrthogonalFunctions.lean#L1723) |
| 21.11 | Theorem | Approximate 1 - α confidence band for series regression | 🚧 Partial | [`seriesReg_confidence_band`](AllOfStatistics/Ch21_OrthogonalFunctions.lean#L1791) (Proves exact coverage under independent Gaussian errors at fixed truncation `J`; asymptotic simultaneous band for `r` pending) |
| 21.13 | Theorem | Haar wavelet orthonormal basis for L²(0, 1) | ✅ Proved | [`haarPhi`](AllOfStatistics/Ch21_OrthogonalFunctions.lean#L1911), [`haarMother`](AllOfStatistics/Ch21_OrthogonalFunctions.lean#L1923), [`haarPsi`](AllOfStatistics/Ch21_OrthogonalFunctions.lean#L1927), [`haar_orthonormal`](AllOfStatistics/Ch21_OrthogonalFunctions.lean#L2023), [`haarHilbertBasis`](AllOfStatistics/Ch21_OrthogonalFunctions.lean#L2880), [`orthonormal_haarBasisFun`](AllOfStatistics/Ch21_OrthogonalFunctions.lean#L2334), [`haar_span_orthogonal_eq_bot`](AllOfStatistics/Ch21_OrthogonalFunctions.lean#L2612), [`haar_dense_span`](AllOfStatistics/Ch21_OrthogonalFunctions.lean#L2884), [`haar_parseval`](AllOfStatistics/Ch21_OrthogonalFunctions.lean#L2891), [`haar_hasSum_expansion`](AllOfStatistics/Ch21_OrthogonalFunctions.lean#L2896) |
| 21.15 | Theorem | Universal wavelet thresholding zeroes pure noise with probability → 1 | ✅ Proved | [`universalThreshold`](AllOfStatistics/Ch21_OrthogonalFunctions.lean#L2905), [`gaussianReal_abs_gt_lt`](AllOfStatistics/Ch21_OrthogonalFunctions.lean#L2911), [`universal_threshold_zeroes_noise_bound`](AllOfStatistics/Ch21_OrthogonalFunctions.lean#L2975), [`universal_threshold_zeroes_noise`](AllOfStatistics/Ch21_OrthogonalFunctions.lean#L3017), [`hardThreshold`](AllOfStatistics/Ch21_OrthogonalFunctions.lean#L3037), [`softThreshold`](AllOfStatistics/Ch21_OrthogonalFunctions.lean#L3041), [`universal_threshold_hard_soft_zeroes_noise`](AllOfStatistics/Ch21_OrthogonalFunctions.lean#L3049) |
| §21.2 | Theorem | Gaussian sequence model truncation risk & Sobolev ellipsoid minimax upper bound | ✅ Proved | [`gaussSeqRisk_truncation`](AllOfStatistics/Ch21_OrthogonalFunctions.lean#L776), [`gaussSeqMinimax_ellipsoid_le`](AllOfStatistics/Ch21_OrthogonalFunctions.lean#L805) |

<a id="ch-22"></a>

#### Chapter 22: Classification

15/17 proved, 2 partial · Module: [`AllOfStatistics/Ch22_Classification.lean`](AllOfStatistics/Ch22_Classification.lean) — Binary & multiclass Bayes optimality, QDA/LDA optimality & Fisher's LDA, finite PAC bounds, VC dimension & Sauer–Shelah, Rademacher VC inequality, Radon VC dim `d + 1`, SVM margin uniqueness/weak duality/KKT.

| Ref | Kind | Name / Topic | Status | Lean |
| --- | --- | --- | --- | --- |
| 22.3 | Definition | True classification error rate L(h) and empirical error rate L̂_n(h) | ✅ Proved | [`classRisk`](AllOfStatistics/Ch22_Classification.lean#L57), [`classRisk_eq_integral`](AllOfStatistics/Ch22_Classification.lean#L89), [`classLoss`](AllOfStatistics/Ch22_Classification.lean#L150), [`empiricalClassRisk`](AllOfStatistics/Ch22_Classification.lean#L199), [`integral_empiricalClassRisk_eq_classRisk`](AllOfStatistics/Ch22_Classification.lean#L206) |
| 22.4 | Definition | Bayes classification rule h^*(x) | ✅ Proved | [`bayesClassifier`](AllOfStatistics/Ch22_Classification.lean#L63), [`measurable_bayesClassifier`](AllOfStatistics/Ch22_Classification.lean#L67) |
| 22.5 | Theorem | Optimality of the Bayes classifier: L(h^*) ≤ L(h) | ✅ Proved | [`classRisk_bayesClassifier_le`](AllOfStatistics/Ch22_Classification.lean#L134), [`classRisk_bayesClassifier_eq_integral_min`](AllOfStatistics/Ch22_Classification.lean#L121) |
| 22.6 | Theorem | Multiclass Bayes rule via posterior class probabilities | ✅ Proved | [`multiclassRisk`](AllOfStatistics/Ch22_Classification.lean#L255), [`IsMulticlassCondProb`](AllOfStatistics/Ch22_Classification.lean#L260), [`multiclassBayesClassifier`](AllOfStatistics/Ch22_Classification.lean#L316), [`multiclassRisk_eq_integral`](AllOfStatistics/Ch22_Classification.lean#L339), [`multiclassBayesRisk_le`](AllOfStatistics/Ch22_Classification.lean#L399) |
| 22.7 | Theorem | Gaussian quadratic discriminant rule (QDA) via Mahalanobis distance | ✅ Proved | [`qdaScore`](AllOfStatistics/Ch22_Classification.lean#L445), [`qdaClassifier`](AllOfStatistics/Ch22_Classification.lean#L460), [`gaussianMixJointMeasure`](AllOfStatistics/Ch22_Classification.lean#L516), [`gaussianPosteriorProb`](AllOfStatistics/Ch22_Classification.lean#L524), [`qda_optimal_of_gaussian`](AllOfStatistics/Ch22_Classification.lean#L716) |
| 22.9 | Theorem | Multiclass QDA and linear discriminant analysis (LDA) rules | ✅ Proved | [`ldaScore`](AllOfStatistics/Ch22_Classification.lean#L453), [`ldaClassifier`](AllOfStatistics/Ch22_Classification.lean#L466), [`lda_eq_qda_of_shared_cov`](AllOfStatistics/Ch22_Classification.lean#L772), [`ldaClassifier_eq_qdaClassifier`](AllOfStatistics/Ch22_Classification.lean#L792), [`lda_optimal_of_gaussian`](AllOfStatistics/Ch22_Classification.lean#L826) |
| 22.10 | Theorem | Fisher's linear discriminant direction w = S_W⁻¹ (X̄_0 - X̄_1) | ✅ Proved | [`binaryLdaLinear`](AllOfStatistics/Ch22_Classification.lean#L841), [`fisherRayleighQuotient`](AllOfStatistics/Ch22_Classification.lean#L855), [`fisher_lda_maximizer`](AllOfStatistics/Ch22_Classification.lean#L863) |
| 22.16 | Theorem | Uniform convergence (Hoeffding + union bound) over finite hypothesis class | ✅ Proved | [`finite_class_uniform_hoeffding`](AllOfStatistics/Ch22_Classification.lean#L963) |
| 22.17 | Theorem | PAC error confidence bound for finite hypothesis class | ✅ Proved | [`finite_class_pac_bound`](AllOfStatistics/Ch22_Classification.lean#L990) |
| 22.18 | Theorem | Vapnik–Chervonenkis (VC) inequality for set systems | 🚧 Partial | [`vc_inequality_of_measurable`](AllOfStatistics/Ch22_Classification.lean#L1778), [`vc_inequality_countable`](AllOfStatistics/Ch22_Classification.lean#L1931) (Proves full Rademacher symmetrization VC bound for countable `H` and measurability-assumed supremum version; uncountable outer-measure extension pending) |
| 22.19 | Theorem | VC generalization error bound and confidence interval for classifiers | 🚧 Partial | [`vc_generalization_bound`](AllOfStatistics/Ch22_Classification.lean#L1978) (Proves uniform polynomial VC bound & ERM oracle bound for countable classes `H`) |
| 22.20 | Definition | Vapnik–Chervonenkis (VC) dimension | ✅ Proved | [`Shatters`](AllOfStatistics/Ch22_Classification.lean#L1059), [`traceFamily`](AllOfStatistics/Ch22_Classification.lean#L1063), [`shatterCoeff`](AllOfStatistics/Ch22_Classification.lean#L1071), [`vcDim`](AllOfStatistics/Ch22_Classification.lean#L1076) |
| 22.21 | Theorem | Sauer–Shelah polynomial shatter bound s(A, n) ≤ n^v + 1 | ✅ Proved | [`sauer_shelah_bound`](AllOfStatistics/Ch22_Classification.lean#L1231) |
| 22.26 | Theorem | VC-dimension of linear classifiers in ℝ^d is d + 1 | ✅ Proved | [`linearHalfspaces`](AllOfStatistics/Ch22_Classification.lean#L2050), [`euclideanHalfspaces`](AllOfStatistics/Ch22_Classification.lean#L2054), [`vcDim_linearClassifiers`](AllOfStatistics/Ch22_Classification.lean#L2164), [`vcDim_euclideanHalfspaces`](AllOfStatistics/Ch22_Classification.lean#L2203) |
| 22.27 | Lemma | Linear separability characterization via margin constraints Y_i H(x_i) ≥ 1 | ✅ Proved | [`LinearlySeparable`](AllOfStatistics/Ch22_Classification.lean#L2233), [`SvmFeasible`](AllOfStatistics/Ch22_Classification.lean#L2239), [`MarginSeparable`](AllOfStatistics/Ch22_Classification.lean#L2244), [`linearlySeparable_iff_margin_ge_one`](AllOfStatistics/Ch22_Classification.lean#L2253), [`svm_geometric_margin_bound`](AllOfStatistics/Ch22_Classification.lean#L2285) |
| 22.28 | Theorem | Maximum-margin separating hyperplane quadratic optimization | ✅ Proved | [`exists_maxMargin_minimizer`](AllOfStatistics/Ch22_Classification.lean#L2403), [`maxMargin_unique`](AllOfStatistics/Ch22_Classification.lean#L2318), [`maxMargin_bias_unique`](AllOfStatistics/Ch22_Classification.lean#L2347), [`exists_svm_kkt_multipliers`](AllOfStatistics/Ch22_Classification.lean#L2631), [`svm_strong_duality`](AllOfStatistics/Ch22_Classification.lean#L2831) |
| 22.29 | Theorem | Dual expansion of the maximum-margin hyperplane in support vectors | ✅ Proved | [`svmDualObj`](AllOfStatistics/Ch22_Classification.lean#L2533), [`svmDualObj_eq_gram`](AllOfStatistics/Ch22_Classification.lean#L2539), [`svm_weak_duality`](AllOfStatistics/Ch22_Classification.lean#L2557), [`svm_kkt_dual_optimal`](AllOfStatistics/Ch22_Classification.lean#L2589), [`exists_svm_kkt_multipliers`](AllOfStatistics/Ch22_Classification.lean#L2631), [`svm_strong_duality`](AllOfStatistics/Ch22_Classification.lean#L2831), [`svm_support_vector_bias`](AllOfStatistics/Ch22_Classification.lean#L2855), [`svm_exists_support_vector`](AllOfStatistics/Ch22_Classification.lean#L2873), [`svm_dual_classifier_eq`](AllOfStatistics/Ch22_Classification.lean#L2892) |

<a id="ch-23"></a>

#### Chapter 23: Probability Redux: Stochastic Processes

13/23 proved, 10 partial · Module: [`AllOfStatistics/Ch23_StochasticProcesses.lean`](AllOfStatistics/Ch23_StochasticProcesses.lean) — Markov chains (Chapman–Kolmogorov, recurrence, decomposition, detailed balance, ergodic theorem, transition-matrix MLE consistency & martingale-CLT normality) and Poisson processes.

| Ref | Kind | Name / Topic | Status | Lean |
| --- | --- | --- | --- | --- |
| 23.5 | Definition | Markov chain definition via Markov property | 🚧 Partial | [`markov_property_condExp`](AllOfStatistics/Ch23_StochasticProcesses.lean#L68), [`markov_property_event`](AllOfStatistics/Ch23_StochasticProcesses.lean#L79) (Proved for canonical `markovChainLaw ν κ` rather than arbitrary processes; [details](FIDELITY.md#ref-235)) |
| 23.6 | Definition | Transition probabilities p_{ij} and transition matrix P | ✅ Proved | [`transitionProb`](AllOfStatistics/Ch23_StochasticProcesses.lean#L89), [`nStepTransitionProb`](AllOfStatistics/Ch23_StochasticProcesses.lean#L94) |
| 23.9 | Theorem | Chapman–Kolmogorov equations P^{(m+n)} = P^{(m)} P^{(n)} | ✅ Proved | [`chapman_kolmogorov`](AllOfStatistics/Ch23_StochasticProcesses.lean#L100), [`chapman_kolmogorov_discrete`](AllOfStatistics/Ch23_StochasticProcesses.lean#L107) |
| 23.10 | Lemma | Marginal distribution evolution μ_n = μ_0 P^n | ✅ Proved | [`marginal_distribution_eq`](AllOfStatistics/Ch23_StochasticProcesses.lean#L114), [`marginal_prob_discrete`](AllOfStatistics/Ch23_StochasticProcesses.lean#L121) |
| 23.11 | Definition | Accessibility (i → j) and communication (i ↔ j) in Markov chains | ✅ Proved | [`Reaches`](AllOfStatistics/Ch23_StochasticProcesses.lean#L134), [`Communicates`](AllOfStatistics/Ch23_StochasticProcesses.lean#L138) |
| 23.12 | Theorem | Equivalence classes of the communication relation | ✅ Proved | [`communicates_equivalence`](AllOfStatistics/Ch23_StochasticProcesses.lean#L144), [`isIrreducible_iff_forall_communicates`](AllOfStatistics/Ch23_StochasticProcesses.lean#L150), [`communicatingClass_partition`](AllOfStatistics/Ch23_StochasticProcesses.lean#L158) |
| 23.14 | Definition | Recurrent vs. transient state | ✅ Proved | [`recurrence_series_criterion`](AllOfStatistics/Ch23_StochasticProcesses.lean#L177) (Via `Kernel.IsRecurrent` & `Kernel.IsTransient`) |
| 23.15 | Theorem | Series criterion for recurrence (∑ p_{ii}(n) = ∞) vs. transience | ✅ Proved | [`recurrence_series_criterion`](AllOfStatistics/Ch23_StochasticProcesses.lean#L177) |
| 23.16 | Theorem | Class property of recurrence/transience & existence in finite chains | ✅ Proved | [`recurrence_facts`](AllOfStatistics/Ch23_StochasticProcesses.lean#L188) |
| 23.17 | Theorem | State-space decomposition into transient and closed irreducible sets | ✅ Proved | [`decomposition_theorem`](AllOfStatistics/Ch23_StochasticProcesses.lean#L201) |
| 23.19 | Lemma | Null recurrence implies p_{ii}^n → 0 | 🚧 Partial | [`tendsto_zero_of_isNullRecurrent`](AllOfStatistics/Ch23_StochasticProcesses.lean#L236), [`state_recurrence_trichotomy`](AllOfStatistics/Ch23_StochasticProcesses.lean#L227) (Proved for irreducible aperiodic chains; periodic-subsequence extension pending; [details](FIDELITY.md#ref-2319)) |
| 23.20 | Lemma | Every recurrent state in a finite Markov chain is positive recurrent | ✅ Proved | [`isPositiveRecurrent_of_isRecurrent_of_finite`](AllOfStatistics/Ch23_StochasticProcesses.lean#L249) |
| 23.21 | Lemma | Periodicity is a class property under communication | ✅ Proved | [`period_eq_of_communicates`](AllOfStatistics/Ch23_StochasticProcesses.lean#L257) |
| 23.22 | Definition | Ergodic state and ergodic Markov chain | ✅ Proved | [`IsErgodicState`](AllOfStatistics/Ch23_StochasticProcesses.lean#L269), [`IsErgodicChain`](AllOfStatistics/Ch23_StochasticProcesses.lean#L274), [`isErgodicChain_iff_of_isIrreducible`](AllOfStatistics/Ch23_StochasticProcesses.lean#L280) |
| 23.23 | Definition | Stationary (invariant) distribution π = π P | 🚧 Partial | [`IsStationaryDistribution`](AllOfStatistics/Ch23_StochasticProcesses.lean#L286), [`stationary_iff_shift_measurePreserving`](AllOfStatistics/Ch23_StochasticProcesses.lean#L292) (Omits `IsProbabilityMeasure π`, allowing `π = 0`; [details](FIDELITY.md#ref-2323)) |
| 23.24 | Definition | Limiting distribution of a Markov chain | 🚧 Partial | [`HasLimitingDistribution`](AllOfStatistics/Ch23_StochasticProcesses.lean#L302) (Omits `IsProbabilityMeasure π`, allowing `π = 0` on transient/null chains; [details](FIDELITY.md#ref-2324)) |
| 23.25 | Theorem | Ergodic theorem & convergence to unique stationary distribution | 🚧 Partial | [`ergodic_markov_chain_convergence`](AllOfStatistics/Ch23_StochasticProcesses.lean#L380) (Ergodic average restricted to bounded `g` rather than `L¹(π)`; `π_j = 1/m_j` unexposed; [details](FIDELITY.md#ref-2325)) |
| 23.26 | Theorem | Detailed balance (reversibility) implies stationarity | 🚧 Partial | [`invariant_of_detailed_balance`](AllOfStatistics/Ch23_StochasticProcesses.lean#L309) (Concludes `κ.Invariant π` without `IsProbabilityMeasure π`; [details](FIDELITY.md#ref-2326)) |
| 23.31 | Theorem | Consistency and asymptotic Normality of transition matrix MLE | ✅ Proved | [`transitionMLE`](AllOfStatistics/Ch23_StochasticProcesses.lean#L650), [`markovTransitionLogLik`](AllOfStatistics/Ch23_StochasticProcesses.lean#L656), [`transitionMLE_maximizes_logLik`](AllOfStatistics/Ch23_StochasticProcesses.lean#L832), [`transitionMLE_tendsto_ae`](AllOfStatistics/Ch23_StochasticProcesses.lean#L1308), [`transitionMLE_weakly_consistent`](AllOfStatistics/Ch23_StochasticProcesses.lean#L1371), [`transitionMLE_asymptotically_normal`](AllOfStatistics/Ch23_StochasticProcesses.lean#L1512), [`transitionMLE_sqrt_departure_asymptotically_normal`](AllOfStatistics/Ch23_StochasticProcesses.lean#L1605), [`transitionMLE_studentized_asymptotically_normal`](AllOfStatistics/Ch23_StochasticProcesses.lean#L1671), [`transitionMLE_ergodic_asymptotics`](AllOfStatistics/Ch23_StochasticProcesses.lean#L1751) |
| 23.32 | Definition | Inhomogeneous Poisson process axioms | 🚧 Partial | [`poisson_random_measure_increments_and_moments`](AllOfStatistics/Ch23_StochasticProcesses.lean#L566), [`homogeneous_poisson_process_of_exp_sojourn`](AllOfStatistics/Ch23_StochasticProcesses.lean#L596) (Via `IsPoissonRandomMeasure` rather than infinitesimal axioms; [details](FIDELITY.md#ref-2332)) |
| 23.33 | Theorem | Poisson distribution of increments & moments via integrated intensity | 🚧 Partial | [`poisson_random_measure_increments_and_moments`](AllOfStatistics/Ch23_StochasticProcesses.lean#L566) (Poisson increments, independence, mean & variance proved via `Λ = ∫ λ`; continuity/rare-jumps axiom bridge pending; [details](FIDELITY.md#ref-2333)) |
| 23.34 | Definition | Homogeneous Poisson process with constant rate λ | 🚧 Partial | [`homogeneous_poisson_process_of_exp_sojourn`](AllOfStatistics/Ch23_StochasticProcesses.lean#L596) (Constructed via `Exp(r)` renewal process rather than Def. 23.32 constant-rate axioms; [details](FIDELITY.md#ref-2334)) |
| 23.35 | Theorem | Exponential sojourn times S_k and Gamma waiting times W_n | 🚧 Partial | [`homogeneous_poisson_process_of_exp_sojourn`](AllOfStatistics/Ch23_StochasticProcesses.lean#L596), [`occurrence_times_and_gaps_identDistrib`](AllOfStatistics/Ch23_StochasticProcesses.lean#L621) (Permits `r = 0`; uses shape-rate `gammaMeasure` vs. Wasserman's shape-scale; [details](FIDELITY.md#ref-2335)) |

<a id="ch-24"></a>

#### Chapter 24: Simulation Methods

1/1 proved · 3 supporting results · Module: [`AllOfStatistics/Ch24_Simulation.lean`](AllOfStatistics/Ch24_Simulation.lean) — Basic Monte Carlo (SLLN/CLT), optimal importance sampling variance theorem, and Metropolis–Hastings detailed balance & stationarity.

| Ref | Kind | Name / Topic | Status | Lean |
| --- | --- | --- | --- | --- |
| 24.5 | Theorem | Optimal importance sampling proposal density g^*(x) ∝ \|h(x)\| f(x) | ✅ Proved | [`optimalImportanceDensity`](AllOfStatistics/Ch24_Simulation.lean#L198), [`importanceSampling_second_moment_ge`](AllOfStatistics/Ch24_Simulation.lean#L241), [`importanceSampling_optimal_second_moment`](AllOfStatistics/Ch24_Simulation.lean#L267), [`importanceSampling_optimal_variance`](AllOfStatistics/Ch24_Simulation.lean#L315) |
| §24.2 | Theorem | Basic Monte Carlo unbiasedness, variance O(1/n), SLLN & CLT | ✅ Proved | [`mcEstimate`](AllOfStatistics/Ch24_Simulation.lean#L49), [`mcEstimate_unbiased`](AllOfStatistics/Ch24_Simulation.lean#L56), [`mcEstimate_variance`](AllOfStatistics/Ch24_Simulation.lean#L74), [`mcEstimate_tendsto_ae`](AllOfStatistics/Ch24_Simulation.lean#L103), [`mcEstimate_clt`](AllOfStatistics/Ch24_Simulation.lean#L123) |
| §24.3 | Theorem | Importance sampling unbiasedness & finite/measurable lower bound | ✅ Proved | [`importanceWeight`](AllOfStatistics/Ch24_Simulation.lean#L148), [`importanceSampling_integral_eq`](AllOfStatistics/Ch24_Simulation.lean#L160), [`importanceSampling_unbiased`](AllOfStatistics/Ch24_Simulation.lean#L177) |
| §24.4 | Theorem | Metropolis–Hastings Markovicity, detailed balance & stationarity | 🚧 Partial | [`metropolisHastings_isMarkovKernel`](AllOfStatistics/Ch24_Simulation.lean#L383), [`metropolisHastings_isReversible_iff`](AllOfStatistics/Ch24_Simulation.lean#L391), [`metropolisHastings_invariant_of_reversible`](AllOfStatistics/Ch24_Simulation.lean#L400), [`mh_detailed_balance`](AllOfStatistics/Ch24_Simulation.lean#L420), [`mh_kernel_invariant`](AllOfStatistics/Ch24_Simulation.lean#L449) (Concrete MH finite-state only; continuous `ℝᵈ` & ergodicity bridge pending; [details](FIDELITY.md#section-244)) |

### Appendix: Shared Foundations

<a id="foundations"></a>

#### Shared Foundations (not a book chapter)

4 supporting results · Module: [`AllOfStatistics/Foundations/StochasticOrder.lean`](AllOfStatistics/Foundations/StochasticOrder.lean) — Shared `o_p` and `O_p` stochastic order calculus (`IsLittleOP`, `IsBigOP`, algebra, tightness).

| Ref | Kind | Name / Topic | Status | Lean |
| --- | --- | --- | --- | --- |
| Foundations | Definition | Stochastic order notation o_p(r_i) and O_p(r_i) | ✅ Proved | [`IsLittleOP`](AllOfStatistics/Foundations/StochasticOrder.lean#L45), [`IsBigOP`](AllOfStatistics/Foundations/StochasticOrder.lean#L50) |
| Foundations | Theorem | Equivalence o_p(1) ↔ convergence in probability & scaled rates | ✅ Proved | [`isLittleOP_one_iff_tendstoInMeasure`](AllOfStatistics/Foundations/StochasticOrder.lean#L63), [`isLittleOP_iff_tendstoInMeasure_inv_smul`](AllOfStatistics/Foundations/StochasticOrder.lean#L84), [`isBigOP_iff_inv_smul`](AllOfStatistics/Foundations/StochasticOrder.lean#L262) |
| Foundations | Lemma | Stochastic order algebra (addition, products, O_p·o_p, O_p·O_p) | ✅ Proved | [`IsLittleOP.isBigOP`](AllOfStatistics/Foundations/StochasticOrder.lean#L103), [`IsLittleOP.add`](AllOfStatistics/Foundations/StochasticOrder.lean#L111), [`IsBigOP.add`](AllOfStatistics/Foundations/StochasticOrder.lean#L133), [`IsBigOP.smul_tendsto_zero`](AllOfStatistics/Foundations/StochasticOrder.lean#L156), [`IsBigOP.smul_isLittleOP`](AllOfStatistics/Foundations/StochasticOrder.lean#L186), [`IsBigOP.mul_isLittleOP`](AllOfStatistics/Foundations/StochasticOrder.lean#L220), [`IsBigOP.smul_isBigOP`](AllOfStatistics/Foundations/StochasticOrder.lean#L227), [`IsBigOP.mul_isBigOP`](AllOfStatistics/Foundations/StochasticOrder.lean#L255) |
| Foundations | Theorem | a.e. & L² convergence → o_p(1); weak convergence → O_p(1) tightness | ✅ Proved | [`IsLittleOP.of_tendsto_ae`](AllOfStatistics/Foundations/StochasticOrder.lean#L287), [`IsLittleOP.of_tendsto_l2`](AllOfStatistics/Foundations/StochasticOrder.lean#L299), [`IsBigOP.of_tendstoInDistribution`](AllOfStatistics/Foundations/StochasticOrder.lean#L326) |
<!-- END GENERATED: full-index -->
