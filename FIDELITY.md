# Textbook Fidelity & Partial-Status Notes

Under this project's strict textbook-fidelity standard, an entry in [`README.md`](README.md) (generated from [`docs/index.json`](docs/index.json)) is marked `✅ Proved` only when the Lean statement matches Larry Wasserman's *All of Statistics: A Concise Course in Statistical Inference* without substantive gaps, scope reductions, or definition mismatches.

Any item with a **Major**, **Moderate**, or **Minor** caveat is documented below with its severity, Lean declarations, what is currently proved, the textbook gap or scope restriction, and what remains (or which open PR closes it).

## Repository Snapshot (`main` @ `8be544b`, PRs #1–#24 Merged)

- **Index progress on `main`:** **`241 / 244`** numbered results `✅ Proved` (`99%`), **`3`** `🚧 Partial` (`15.12`, `22.18`, `22.19`), **`0`** `⬜ Not yet formalized`, plus **`29 / 29`** unnumbered supporting results `✅ Proved` (`25` in Chapters 1–24 + `4` in `AllOfStatistics/Foundations`).
- **Open PR awaiting merge:** [**PR #25**](https://github.com/pwelliott/all-of-statistics-lean/pull/25) (`wave-6/ch15-ch22-complete`, all CI checks green, cleanly mergeable onto `main` @ `8be544b`) closes the last **`3`** `🚧 Partial` entries (`15.12`, `22.18`, `22.19`), bringing [`docs/index.json`](docs/index.json) to **`244 / 244` (`100%`)**.
- **Resolved fidelity closures on `main`:** **`77`** audited items are closed and merged on `main` across PRs #9–#24, including **`30 / 30`** historical Wave 2 `FIDELITY.md` partials ([Section 3](#section-3-resolved-historical-wave-2-fidelitymd-register-30--30-closed-on-main)) and all **`10 / 10` Major** items (`10.11`, `12.7`, `13.18`, `16.4`, `20.16`, `23.23`, `23.24`, `23.26`, `23.32`, `23.34`). **`0` Major open caveats remain on `main`.**
- **Audit status:** Independent strict-fidelity audits are complete for Wave 2 (PR #4), Wave 3 (`Ch13`, `Ch15`–`Ch19`), and Wave 4 (`Ch07`–`Ch09`, `Ch11`, `Ch20`–`Ch22`); a full-repo Wave 6A audit across Waves 1, 5, and 6 (`Foundations` + `Ch01`–`Ch24`) is in progress.
- **Line-link policy:** Active open entries in Sections 1–2 cite exact `origin/main` (`8be544b`) `#Lnnn` line anchors; resolved archive tables in Sections 3–4 cite module links and verified Lean declaration names so historical entries remain valid as files evolve.

---

## Section 1: Active `🚧 Partial` Items in `docs/index.json` on `main` (3 Items — Closed in CI-Green PR #25)

| Ref | Chapter | Topic | Severity | Status on `main` | Closing PR |
| --- | :---: | --- | :---: | :---: | :---: |
| [15.12](#ref-1512) | Ch. 15 | Two-sample Kolmogorov–Smirnov limiting distribution | Moderate | `🚧 Partial` | [PR #25](https://github.com/pwelliott/all-of-statistics-lean/pull/25) (CI green) |
| [22.18](#ref-2218) | Ch. 22 | Vapnik–Chervonenkis (VC) inequality for set systems | Moderate | `🚧 Partial` | [PR #25](https://github.com/pwelliott/all-of-statistics-lean/pull/25) (CI green) |
| [22.19](#ref-2219) | Ch. 22 | VC generalization error bound and CI for classifiers | Moderate | `🚧 Partial` | [PR #25](https://github.com/pwelliott/all-of-statistics-lean/pull/25) (CI green) |

### Ref 15.12

- **Topic:** Two-sample Kolmogorov–Smirnov test limiting distribution (Theorem 15.12)
- **Severity:** Moderate (`🚧 Partial` on `main`; closed in CI-green [PR #25](https://github.com/pwelliott/all-of-statistics-lean/pull/25))
- **Lean Declarations on `main`:** [`ksTwoSampleDist`](AllOfStatistics/Ch15_ContingencyTables.lean#L1958), [`ksTwoSampleDist_eq_iSup`](AllOfStatistics/Ch15_ContingencyTables.lean#L1965), [`ksTwoSampleDist_le_add_kolmogorovDist`](AllOfStatistics/Ch15_ContingencyTables.lean#L1994), [`measurable_ksTwoSampleDist`](AllOfStatistics/Ch15_ContingencyTables.lean#L2027)
- **What Is Proved on `main`:** Defines the two-sample KS distance `ksTwoSampleDist`, proves its supremum characterization, triangle bounds to the true CDF, and measurability.
- **Why Partial on `main`:** Does not yet prove the weak-convergence limit $\sqrt{\frac{n_1 n_2}{n_1 + n_2}} D_{n_1,n_2} \xrightarrow{d} \sup_{t \in [0, 1]} |B(t)| \sim H(t)$ or asymptotic level-$\alpha$ test calibration.
- **Closing Work (PR #25):** Adds `kolmogorovCDF`, `brownianBridgeSup`, `ksTwoSampleScaled`, `ksOneSampleScaled`, `empiricalBridgePath`, `ksTwoSampleScaled_equal_tendsto_kolmogorovCDF`, `empiricalBridgePath_tendstoInDistribution_brownianBridge`, `brownianBridgeSup_cdf_eq_kolmogorovCDF`, `ksTwoSampleScaled_tendstoInDistribution_brownianBridgeSup`, `ksTwoSampleScaled_tendsto_kolmogorovCDF`, `ksTwoSample_asymptotic_tail`, `ksTwoSample_asymptotic_level`, and `ksOneSampleScaled_tendsto_kolmogorovCDF` (equal-sample lattice path limit, functional Donsker Brownian-bridge convergence, alternating Kolmogorov series CDF for $\|B\|_\infty$, arbitrary unbalanced $(n_1, n_2 \to \infty)$ convergence for continuous atomless distributions, and one-sample KS limit).

### Ref 22.18

- **Topic:** Vapnik–Chervonenkis (VC) inequality for set systems (Theorem 22.18)
- **Severity:** Moderate (`🚧 Partial` on `main`; closed in CI-green [PR #25](https://github.com/pwelliott/all-of-statistics-lean/pull/25))
- **Lean Declarations on `main`:** [`vc_inequality_of_measurable`](AllOfStatistics/Ch22_Classification.lean#L1778), [`vc_inequality_countable`](AllOfStatistics/Ch22_Classification.lean#L1931)
- **What Is Proved on `main`:** Full Rademacher symmetrization VC bound `8 S(A, n) exp(-n ε² / 32)` for countable collections `H` and for general collections under an explicit ghost-supremum measurability assumption.
- **Why Partial on `main`:** Uncountable function/set classes without ghost-sample measurability (such as linear halfspaces over $\mathbb{R}^d$) are not handled via outer measure / separable approximation on `main`.
- **Closing Work (PR #25):** Adds `HasCountableSetApproximant`, `vc_symmetrization_outer`, `vc_inequality_setSystem_of_separable`, `vc_inequality_setSystem_countable`, `vc_inequality_setSystem_of_vcDim`, `vc_inequality_setSystem_iSup_of_separable`, `hasCountableSetApproximant_linearHalfspaces`, and `linearHalfspaces_vc_inequality_setSystem` (outer-measure symmetrization, separable & uncountable-supremum VC bounds, and uncountable $\mathbb{R}^d$ linear-halfspace instantiation).

### Ref 22.19

- **Topic:** VC generalization error bound and confidence interval for classifiers (Theorem 22.19)
- **Severity:** Moderate (`🚧 Partial` on `main`; closed in CI-green [PR #25](https://github.com/pwelliott/all-of-statistics-lean/pull/25))
- **Lean Declarations on `main`:** [`vc_generalization_bound`](AllOfStatistics/Ch22_Classification.lean#L1978)
- **What Is Proved on `main`:** Uniform polynomial VC generalization CI and empirical risk minimization (ERM) oracle bound for countable classifier classes `H`.
- **Why Partial on `main`:** Restricted to countable classifier classes `H` on `main`; uncountable separable/outer-measure classifier classes and concrete linear halfspaces are pending.
- **Closing Work (PR #25):** Adds `HasCountableSampleApproximant`, `vc_inequality_of_separable`, `vc_inequality_iSup_of_separable`, `vc_generalization_bound_of_separable`, `linearHalfspaceClassifiers`, `euclideanHalfspaceClassifiers`, `linearHalfspaceClassifiers_vc_generalization_bound`, and `euclideanHalfspaceClassifiers_vc_generalization_bound`.

---

## Section 2: Remaining Open Audited Caveats on `main` (13 Items: 0 Major, 6 Moderate, 7 Minor)

The 13 items below are currently marked `✅ Proved` in [`docs/index.json`](docs/index.json) on `main` (`8be544b`) and were flagged by the independent Wave 3/4 strict-fidelity audit or explicit index notes. Their status in `docs/index.json` is left untouched in this PR so `FIDELITY.md` can merge cleanly alongside PR #25 and the pending Wave 6A full-repo audit consolidation.

| Ref | Chapter | Source Wave | Topic | Severity | Core Caveat |
| --- | :---: | :---: | --- | :---: | --- |
| [10.17](#ref-1017) | Ch. 10 | Wave 5B | Pearson $\chi^2$ goodness-of-fit test ($T \rightsquigarrow \chi^2_{k-1}$) | Minor | One-hot `Multinomial(1, p)` sums on fixed `(Ω, μ)`; no `Multinomial(n, p)` bridge |
| [15.3](#ref-153) | Ch. 15 | Wave 3 | $2 \times 2$ LRT for independence ($G^2 \rightsquigarrow \chi^2_1$) | Minor | Omits level-$\alpha$ rule/size, LRT derivation, `Multinomial(n, p)` bridge & docstring ref |
| [15.4](#ref-154) | Ch. 15 | Wave 3 | $2 \times 2$ Pearson $\chi^2$ test for independence | Minor | Omits level-$\alpha$ rule/size, `Multinomial(n, p)` bridge & docstring ref |
| [15.6](#ref-156) | Ch. 15 | Wave 3 | MLEs & delta-method SEs for $\psi$ and $\gamma$ | Minor | Omits MLE proof, plug-in SEs + Slutsky, and `Multinomial(n, p)` bridge |
| [17.1](#ref-171) | Ch. 17 | Wave 3 | Conditional independence $X \perp\!\!\!\perp Y \mid Z$ | Moderate | Finite-alphabet discrete coordinate tables only; unnormalized `p`; no `Ch17` alias |
| [17.2](#ref-172) | Ch. 17 | Wave 3 | Graphoid / conditional independence axioms | Moderate | Coordinate projections only in parts (2)–(3); finite-state discrete tables only |
| [17.3](#ref-173) | Ch. 17 | Wave 3 | Distribution Markov (factorizes) over a DAG $G$ | Moderate | Finite-alphabet discrete PMFs only; omits continuous PDFs / Markov kernels |
| [17.6](#ref-176) | Ch. 17 | Wave 3 | Local Markov condition ↔ DAG factorization | Moderate | Finite-alphabet discrete tables only; omits continuous densities / Markov kernels |
| [17.10](#ref-1710) | Ch. 17 | Wave 3 / 6B | d-separation soundness, completeness & faithfulness | Moderate | Completeness/faithfulness closed in PR #15, but finite-alphabet discrete tables only |
| [17.13](#ref-1713) | Ch. 17 | Wave 3 | Markov equivalence via skeleton & unshielded colliders | Moderate | `MarkovEquivalent` quantifies only over finite-alphabet discrete `FactorsOverDAG` |
| [19.13](#ref-1913) | Ch. 19 | Wave 3 | Deviance of a log-linear submodel | Minor | Empty `sSup` when `∅ ∉ M`; `IsSubmodelMLE` excludes zero-count boundary MLEs |
| [20.9](#ref-209) | Ch. 20 | Wave 4 | Confidence band / envelope for density estimation | Minor | Fixes single `(Ω, P)` and static `f : ℝ → ℝ`; bundles Thm. 20.10 constructors |
| [22.10](#ref-2210) | Ch. 22 | Wave 4 | Fisher's LDA direction $w = S_W^{-1}(\bar X_0 - \bar X_1)$ | Minor | Abstract Rayleigh-quotient `≤` only; omits sample scatter bridge & scaling uniqueness |

### Ref 10.17

- **Topic:** Pearson's $\chi^2$ goodness-of-fit test (Theorem 10.17)
- **Severity:** Minor
- **Lean Declarations:** [`pearsonGoF_tendstoInDistribution`](AllOfStatistics/Ch10_Testing.lean#L847), [`pearsonGoFRejectionRegion`](AllOfStatistics/Ch10_Testing.lean#L874), [`pearsonGoFTest`](AllOfStatistics/Ch10_Testing.lean#L880), [`pearsonGoFTest_asymptotic_size`](AllOfStatistics/Ch10_Testing.lean#L887)
- **What Is Proved:** $\chi^2_{k-1}$ limiting distribution of `pearsonGoFStat`, the rejection region, and asymptotic level-$\alpha$ size of `pearsonGoFTest`.
- **Why Partial:** Already flagged in [`docs/index.json`](docs/index.json): stated for i.i.d. one-hot `Multinomial(1, p)` draws on a fixed probability space `(Ω, μ)` rather than arbitrary sample-size-indexed cell count vectors `N_n ~ Multinomial(n, p)` (compare `Ch14.multinomial_mle_asymptotically_normal_of_hasLaw`).
- **What Remains:** Add an indexed-space corollary taking `HasLaw (N n) (multinomialMeasure n p) (P n)`.

### Ref 15.3

- **Topic:** $2 \times 2$ Likelihood ratio test for independence ($G^2 \rightsquigarrow \chi^2_1$) (Theorem 15.3)
- **Severity:** Minor
- **Lean Declarations:** [`lrtStatistic`](AllOfStatistics/Ch15_ContingencyTables.lean#L196), [`chiSq_lrt_nonneg`](AllOfStatistics/Ch15_ContingencyTables.lean#L314), [`lrt_eq_zero_iff_indep`](AllOfStatistics/Ch15_ContingencyTables.lean#L347), [`lrtStatistic_asymptotically_chiSq`](AllOfStatistics/Ch15_ContingencyTables.lean#L1498)
- **What Is Proved:** Exact nonnegativity, zero-iff-independence, and `n * lrtStatistic (pHatTable Y n) →ᵈ chiSquaredMeasure 1` for i.i.d. one-hot `Multinomial(1, p)` draws from a positive independent $2 \times 2$ distribution.
- **Why Partial:** (1) Omits an explicit $2 \times 2$ level-$\alpha$ rejection rule $T > \chi^2_{1,\alpha}$ and asymptotic size $\to \alpha$ theorem; (2) defines `lrtStatistic` directly by formula rather than deriving it as the multinomial likelihood ratio $2(\ell(\hat p) - \ell(\hat p_0))$; (3) uses fixed `(Ω, μ)` one-hot `Multinomial(1, p)` draws (though `15.9`'s `lrtStatistic_IJ_asymptotically_chiSq_of_hasLaw` covers general finite `I × J` `Multinomial(n, p)`); (4) the docstring above [`lrtStatistic_asymptotically_chiSq`](AllOfStatistics/Ch15_ContingencyTables.lean#L1498) mis-cites `15.4` & `15.9`.
- **What Remains:** Derive `lrtStatistic` from the multinomial likelihood ratio, expose the $2 \times 2$ $\chi^2_{1,\alpha}$ test and asymptotic size, bridge directly to `multinomialMeasure n p`, and fix the docstring citation.

### Ref 15.4

- **Topic:** Pearson's $\chi^2$ test for independence in $2 \times 2$ tables (Theorem 15.4)
- **Severity:** Minor
- **Lean Declarations:** [`pearsonChiSq`](AllOfStatistics/Ch15_ContingencyTables.lean#L190), [`chiSq_lrt_nonneg`](AllOfStatistics/Ch15_ContingencyTables.lean#L314), [`chiSq_eq_zero_iff_indep`](AllOfStatistics/Ch15_ContingencyTables.lean#L327), [`pearsonChiSq_asymptotically_chiSq`](AllOfStatistics/Ch15_ContingencyTables.lean#L1176)
- **What Is Proved:** Exact nonnegativity, zero-iff-independence, and `n * pearsonChiSq (pHatTable Y n) →ᵈ chiSquaredMeasure 1` under $2 \times 2$ independence.
- **Why Partial:** (1) Omits the explicit $2 \times 2$ $\chi^2_{1,\alpha}$ rejection rule and asymptotic size $\to \alpha$ theorem; (2) uses fixed `(Ω, μ)` one-hot `Multinomial(1, p)` draws; (3) the docstring above [`pearsonChiSq_asymptotically_chiSq`](AllOfStatistics/Ch15_ContingencyTables.lean#L1176) mis-cites `15.3` & `15.9`.
- **What Remains:** Define the $2 \times 2$ $\chi^2_{1,\alpha}$ test with asymptotic size, bridge to `multinomialMeasure n p`, and fix the docstring citation.

### Ref 15.6

- **Topic:** MLEs and delta-method standard errors for $\psi$ and $\gamma$ (Theorem 15.6)
- **Severity:** Minor
- **Lean Declarations:** [`logOddsRatio_mle_asymptotically_normal`](AllOfStatistics/Ch15_ContingencyTables.lean#L721), [`oddsRatio_mle_asymptotically_normal`](AllOfStatistics/Ch15_ContingencyTables.lean#L864)
- **What Is Proved:** Delta-method asymptotic Normality $\sqrt{n}(\hat\gamma_n - \gamma) \xrightarrow{d} N(0, \sum p_i^{-1})$ and $\sqrt{n}(\hat\psi_n - \psi) \xrightarrow{d} N(0, \psi^2 \sum p_i^{-1})$ for i.i.d. one-hot draws.
- **Why Partial:** (1) Does not formally link $(\hat\psi, \hat\gamma)$ to `Ch14.multinomial_mle_maximizes_logLik` as MLEs; (2) omits the plug-in estimated standard errors $\widehat{\mathrm{se}}(\hat\gamma) = \sqrt{\sum X_{ij}^{-1}}$ and $\widehat{\mathrm{se}}(\hat\psi) = \hat\psi\,\widehat{\mathrm{se}}(\hat\gamma)$ and Slutsky studentized convergence / CIs; (3) uses fixed `(Ω, μ)` one-hot `Multinomial(1, p)` draws.
- **What Remains:** Prove the MLE equivariance property, define $\widehat{\mathrm{se}}(\hat\gamma)$ and $\widehat{\mathrm{se}}(\hat\psi)$ with Slutsky studentization, and bridge to `multinomialMeasure n p`.

### Ref 17.1

- **Topic:** Conditional independence $X \perp\!\!\!\perp Y \mid Z$ (Definition 17.1)
- **Severity:** Moderate
- **Lean Declarations:** [`condIndep_symmetry`](AllOfStatistics/Ch17_GraphicalModels.lean#L340), [`condIndep_graphoid_axioms`](AllOfStatistics/Ch17_GraphicalModels.lean#L381) (underlying: `TauCeti.GraphicalModel.CondIndep`)
- **What Is Proved:** Cleared-denominator finite-table conditional independence `margin p S * margin p (A ∪ B ∪ S) = margin p (A ∪ S) * margin p (B ∪ S)` for `p : (∀ v, X v) → ℝ≥0` on `[Fintype V]` and `[∀ v, Fintype (X v)]`.
- **Why Partial:** Restricted to finite-alphabet discrete coordinate tables (omits continuous PDFs and general measurable random variables via `CondIndepFun`); `p` is unnormalized; no dedicated `Ch17` general-RV definition is exported.
- **What Remains:** Export a general `Ch17` conditional independence definition for arbitrary discrete/continuous random variables (`CondIndepFun` / density factorization) and bridge to `TauCeti.GraphicalModel.CondIndep`.

### Ref 17.2

- **Topic:** Graphoid / conditional independence axioms (Theorem 17.2)
- **Severity:** Moderate
- **Lean Declarations:** [`IsSemiGraphoid`](AllOfStatistics/Ch17_GraphicalModels.lean#L311), [`IsGraphoid`](AllOfStatistics/Ch17_GraphicalModels.lean#L327), [`condIndep_semigraphoid`](AllOfStatistics/Ch17_GraphicalModels.lean#L362), [`condIndep_intersection_pos`](AllOfStatistics/Ch17_GraphicalModels.lean#L372), [`condIndep_graphoid_axioms`](AllOfStatistics/Ch17_GraphicalModels.lean#L381)
- **What Is Proved:** All five coordinate-subset graphoid properties on finite-alphabet discrete tables (with intersection assuming disjoint blocks and strictly positive PMFs).
- **Why Partial:** Parts (2)–(3) (`condIndep_decomposition`, `condIndep_weakUnion`) only cover coordinate subsets `B ⊆ B ∪ D`, not arbitrary measurable transforms $U = h(X)$ as in Wasserman Theorem 17.2, and the scope is restricted to finite-alphabet discrete tables.
- **What Remains:** Prove all five implications for general discrete/continuous random variables, including arbitrary measurable functions $U = h(X)$ in decomposition and weak union.

### Ref 17.3

- **Topic:** Distribution Markov (factorizes) over a DAG $G$ (Definition 17.3)
- **Severity:** Moderate
- **Lean Declarations:** [`DAG`](AllOfStatistics/Ch17_GraphicalModels.lean#L48), [`FactorsOverDAG`](AllOfStatistics/Ch17_GraphicalModels.lean#L88), [`factorsOverDAG_sum_eq_one`](AllOfStatistics/Ch17_GraphicalModels.lean#L639)
- **What Is Proved:** Ranked finite DAG structure, normalized CPT factorization `FactorsOverDAG`, and automatic normalization `∑ x, p x = 1`.
- **Why Partial:** Restricted to finite-alphabet discrete tables `[∀ v, Fintype (X v)]`; omits continuous joint densities $f(x) = \prod_i f(x_i \mid x_{\mathrm{pa}(i)})$ and general Markov kernels (by contrast, `Ch18` was extended to general positive product-measure densities in PR #13).
- **What Remains:** Define recursive DAG density/kernel factorization on general product measure spaces and bridge to `FactorsOverDAG`.

### Ref 17.6

- **Topic:** Local Markov condition equivalence to DAG factorization (Theorem 17.6)
- **Severity:** Moderate
- **Lean Declarations:** [`IsLocalMarkovDAG`](AllOfStatistics/Ch17_GraphicalModels.lean#L516), [`factorsOverDAG_iff_localMarkov`](AllOfStatistics/Ch17_GraphicalModels.lean#L851)
- **What Is Proved:** Exact equivalence `FactorsOverDAG G p ↔ IsLocalMarkovDAG G p` for normalized finite-alphabet discrete distributions without requiring positivity.
- **Why Partial:** Restricted to finite-alphabet discrete tables `[∀ v, Fintype (X v)]`; omits continuous densities and general probability kernels.
- **What Remains:** Extend the DAG factorization ↔ local Markov equivalence to continuous densities / Markov kernels.

### Ref 17.10

- **Topic:** d-separation theorem (soundness, completeness & faithfulness) (Theorem 17.10)
- **Severity:** Moderate (completeness & faithfulness closed in [PR #15](https://github.com/pwelliott/all-of-statistics-lean/pull/15); finite-alphabet scope caveat remains)
- **Lean Declarations:** [`IsDSeparated`](AllOfStatistics/Ch17_GraphicalModels.lean#L898), [`isDSeparated_iff_isMoralSeparated`](AllOfStatistics/Ch17_GraphicalModels.lean#L1834), [`d_separation_sound`](AllOfStatistics/Ch17_GraphicalModels.lean#L2180), [`d_separation_complete`](AllOfStatistics/Ch17_GraphicalModels.lean#L4532), [`d_separation_iff_forall_factorsOverDAG`](AllOfStatistics/Ch17_GraphicalModels.lean#L4564), [`IsFaithful`](AllOfStatistics/Ch17_GraphicalModels.lean#L4598), [`d_separation_iff_condIndep_of_faithful`](AllOfStatistics/Ch17_GraphicalModels.lean#L4622)
- **What Is Proved:** Active-trail d-separation, ancestral moralization equivalence, finite-state soundness, active-trail completeness over non-degenerate finite alphabets, exact `d_separation_iff_forall_factorsOverDAG`, and faithfulness characterization `IsFaithful` / `d_separation_iff_condIndep_of_faithful`.
- **Why Partial:** Completeness and faithfulness were resolved in PR #15, but all Markov/CI statements in `Ch17` still quantify only over finite-alphabet discrete `FactorsOverDAG` tables rather than continuous densities / general probability distributions.
- **What Remains:** Extend d-separation soundness (and completeness/faithfulness bridges) to continuous densities / general probability kernels.

### Ref 17.13

- **Topic:** Markov equivalence of DAGs via skeleton & unshielded colliders (Theorem 17.13)
- **Severity:** Moderate
- **Lean Declarations:** [`IsUnshieldedCollider`](AllOfStatistics/Ch17_GraphicalModels.lean#L2195), [`MarkovEquivalent`](AllOfStatistics/Ch17_GraphicalModels.lean#L3243), [`markovEquivalent_iff_sameSkeletonAndColliders`](AllOfStatistics/Ch17_GraphicalModels.lean#L3768), [`sameDSeparations_iff_sameSkeletonAndColliders`](AllOfStatistics/Ch17_GraphicalModels.lean#L3783)
- **What Is Proved:** Full three-way equivalence between `MarkovEquivalent G₁ G₂`, `SameDSeparations G₁ G₂`, and `SameSkeletonAndUnshieldedColliders G₁ G₂` (quantifying genuinely over `FactorsOverDAG` distributions, with explicit Boolean necessity witnesses).
- **Why Partial:** Inherited from `Ref 17.3` / `17.6`: [`MarkovEquivalent`](AllOfStatistics/Ch17_GraphicalModels.lean#L3243) quantifies only over finite-alphabet discrete `FactorsOverDAG` laws, omitting continuous-density DAG Markov families for the sufficiency direction.
- **What Remains:** Extend the `SameDSeparations → MarkovEquivalent` sufficiency direction to continuous densities once `17.3`, `17.6`, and `17.10` support them.

### Ref 19.13

- **Topic:** Deviance of a log-linear submodel (Definition 19.13)
- **Severity:** Minor
- **Lean Declarations:** [`InLogLinearModel`](AllOfStatistics/Ch19_LogLinearModels.lean#L652), [`tableLogLik`](AllOfStatistics/Ch19_LogLinearModels.lean#L795), [`saturatedLogLik`](AllOfStatistics/Ch19_LogLinearModels.lean#L804), [`submodelLogLik`](AllOfStatistics/Ch19_LogLinearModels.lean#L874), [`deviance`](AllOfStatistics/Ch19_LogLinearModels.lean#L881), [`deviance_nonneg`](AllOfStatistics/Ch19_LogLinearModels.lean#L896), [`deviance_antitone_in_model`](AllOfStatistics/Ch19_LogLinearModels.lean#L910), [`IsSubmodelMLE`](AllOfStatistics/Ch19_LogLinearModels.lean#L1023), [`deviance_eq_two_sum_log_ratio`](AllOfStatistics/Ch19_LogLinearModels.lean#L1032)
- **What Is Proved:** Multinomial table log-likelihood, Gibbs-optimal saturated likelihood, submodel supremum log-likelihood, deviance, nonnegativity/antitonicity (under `∅ ∈ M`), and `2 ∑ n log(n/(N q̂))` at interior submodel MLEs.
- **Why Partial:** (1) Because normalized PMFs require $\sum_x p(x) = 1$, leaving `∅ ∉ M` on $\ge 2$ cells forces the intercept $\psi_\emptyset$ to vanish, making `InLogLinearModel x₀ M q` empty so `submodelLogLik` returns `sSup ∅ = 0` (can yield negative deviance; `deviance_nonneg` guards with `∅ ∈ M`); (2) [`IsSubmodelMLE`](AllOfStatistics/Ch19_LogLinearModels.lean#L1023) requires strictly positive `∀ x, 0 < qHat x`, excluding boundary MLEs forced by zero cell counts.
- **What Remains:** Exempt `∅` from the zero-interaction constraint in `InLogLinearModel` (so normalization fixes $\psi_\emptyset$ automatically), and extend `IsSubmodelMLE` / `deviance_eq_two_sum_log_ratio` to boundary MLEs (`0 ≤ qHat` with `0 < qHat x` when `n x ≠ 0`).

### Ref 20.9

- **Topic:** Confidence band / envelope for density estimation (Definition 20.9)
- **Severity:** Minor
- **Lean Declarations:** [`IsDensityConfidenceBand`](AllOfStatistics/Ch20_Nonparametric.lean#L1688), [`HasAsymptoticDensityConfidenceBand`](AllOfStatistics/Ch20_Nonparametric.lean#L1699), [`histConfidenceHalfWidth`](AllOfStatistics/Ch20_Nonparametric.lean#L1708), [`histBandLower`](AllOfStatistics/Ch20_Nonparametric.lean#L1713), [`histBandUpper`](AllOfStatistics/Ch20_Nonparametric.lean#L1718)
- **What Is Proved:** Finite-sample and asymptotic simultaneous density confidence band predicates (including `IsProbabilityMeasure P` and measurability) plus the variance-stabilized square-root histogram band constructors.
- **Why Partial:** [`HasAsymptoticDensityConfidenceBand`](AllOfStatistics/Ch20_Nonparametric.lean#L1699) fixes a single `(Ω, P)` (rather than `ℕ`-indexed `(Ω n, P n)`) and takes a static `f : ℝ → ℝ` (so growing-bin surrogates `histMeanDensity ν (m n)` require separate statements); [`docs/index.json`](docs/index.json) also bundles Theorem 20.10's histogram band constructors under `20.9`.
- **What Remains:** Add an `ℕ`-indexed `(Ω n, P n)` and sequence-indexed `f : ℕ → ℝ → ℝ` variant, and group `histConfidenceHalfWidth` / `histBandLower` / `histBandUpper` with Theorem `20.10`.

### Ref 22.10

- **Topic:** Fisher's linear discriminant direction $w = S_W^{-1}(\bar X_0 - \bar X_1)$ (Theorem 22.10)
- **Severity:** Minor
- **Lean Declarations:** [`binaryLdaLinear`](AllOfStatistics/Ch22_Classification.lean#L841), [`fisherRayleighQuotient`](AllOfStatistics/Ch22_Classification.lean#L855), [`fisher_lda_maximizer`](AllOfStatistics/Ch22_Classification.lean#L863)
- **What Is Proved:** Global `≤` optimality of `S_W⁻¹ δ` for the abstract Rayleigh quotient `⟪w, δ⟫² / ⟪w, S_W w⟫`, plus the binary LDA affine discriminant boundary [`binaryLdaLinear`](AllOfStatistics/Ch22_Classification.lean#L841) (Theorem 22.9).
- **Why Partial:** (1) Takes abstract `(S_W, δ)` without defining empirical class means $\bar X_0, \bar X_1$ / within-class sample scatter $S_W = S_0 + S_1$ or bridging the 1D projected ratio $(\bar Z_0 - \bar Z_1)^2 / (s_0^2 + s_1^2)$; (2) proves `≤` optimality without equality-case uniqueness up to nonzero scalar multiplication (`J(w) = J(w_*) ↔ ∃ c ≠ 0, w = c • w_*`); (3) `binaryLdaLinear` is grouped in [`docs/index.json`](docs/index.json) under `22.10` rather than `22.9`.
- **What Remains:** Define empirical scatter $S_W, S_B$, bridge the 1D projected ratio, prove equality-case uniqueness up to nonzero scaling, and move `binaryLdaLinear` to `22.9`.

### Documented Conventions & Minor Residual Notes

- **Ref 20.15** ([`Ch20_Nonparametric.lean`](AllOfStatistics/Ch20_Nonparametric.lean)): [PR #20](https://github.com/pwelliott/all-of-statistics-lean/pull/20) closed the Moderate caveat by defining [`kernelSelfConv`](AllOfStatistics/Ch20_Nonparametric.lean#L7266) and proving the exact pairwise convolution shortcut [`kdeCV_eq_double_sum`](AllOfStatistics/Ch20_Nonparametric.lean#L7273) alongside [`kdeCV_unbiased`](AllOfStatistics/Ch20_Nonparametric.lean#L2987); only Wasserman's approximate $K^* = K^{(2)} - 2K$ form (replacing $n(n-1)$ by $n^2$ plus $2K(0)/(nh)$) and Gaussian-kernel $\phi_{0,2}$ specialization are omitted as minor algebraic corollaries.
- **Ref 23.35** ([`Ch23_StochasticProcesses.lean`](AllOfStatistics/Ch23_StochasticProcesses.lean)): [PR #19](https://github.com/pwelliott/all-of-statistics-lean/pull/19) added strictly positive rate (`0 < r`) versions (`homogeneous_poisson_process_of_exp_sojourn_pos`, `occurrence_times_and_gaps_identDistrib_pos`) and explicitly documented that Mathlib/Tau Ceti's `gammaMeasure n r` uses the **shape-rate** parameterization $(n, \lambda)$ corresponding to Wasserman's **shape-scale** $\mathrm{Gamma}(n, 1/\lambda)$ (`arrival_mean_var_gamma`).

---

## Section 3: Resolved Historical Wave 2 `FIDELITY.md` Register (30 / 30 Closed on `main`)

Every item originally flagged in the Wave 2 strict-fidelity audit ([PR #4](https://github.com/pwelliott/all-of-statistics-lean/pull/4), `30` total including **`7` Major**) has been closed and merged into `main`.

| Ref | Original Severity | Closing PR | Module | Verified Closing Declarations on `main` |
| --- | :---: | :---: | --- | --- |
| 2.43 | Moderate | [PR #9](https://github.com/pwelliott/all-of-statistics-lean/pull/9) | [`Ch14_Multivariate.lean`](AllOfStatistics/Ch14_Multivariate.lean) | `mvn_eq_add_sqrt_stdGaussian`, `mvn_whitening`, `mvn_mahalanobis_chiSquared` |
| 2.44 | Pre-existing | [PR #9](https://github.com/pwelliott/all-of-statistics-lean/pull/9) | [`Ch14_Multivariate.lean`](AllOfStatistics/Ch14_Multivariate.lean) | `mvn_affine`, `mvn_linear`, `mvn_marginal_coord`, `mvn_indep_block_iff`, `mvn_condDistrib`, `mvn_condDistrib_of_posDef` |
| 6.12 | Minor | [PR #9](https://github.com/pwelliott/all-of-statistics-lean/pull/9) | [`Ch06_Models.lean`](AllOfStatistics/Ch06_Models.lean) | `IsAsymptoticallyNormal`, `IsAsymptoticallyNormalIndexed`, `isAsymptoticallyNormal_iff_indexed` |
| 6.16 | Minor | [PR #9](https://github.com/pwelliott/all-of-statistics-lean/pull/9) | [`Ch06_Models.lean`](AllOfStatistics/Ch06_Models.lean) | `normalConfidenceInterval_asymptotic_coverage_indexed`, `isAsymptoticallyNormalIndexed_of_slutsky`, `normalConfidenceInterval_asymptotic_coverage_of_slutsky`, `hasAsymptoticCoverage_normalConfidenceInterval_of_slutsky` |
| 10.1 | Minor | [PR #18](https://github.com/pwelliott/all-of-statistics-lean/pull/18) | [`Ch10_Testing.lean`](AllOfStatistics/Ch10_Testing.lean) | `IsStatisticalTest`, `testPower`, `HasTestLevel`, `testSize`, `hasTestLevel_iff_testSize_le` |
| 10.4 | Minor | [PR #18](https://github.com/pwelliott/all-of-statistics-lean/pull/18) | [`Ch10_Testing.lean`](AllOfStatistics/Ch10_Testing.lean) | `waldTest_asymptotic_size`, `waldTest_asymptotic_size_indexed`, `waldTest_asymptotic_size_of_slutsky`, `waldTest_asymptotic_size_indexed_of_slutsky` |
| 10.6 | Moderate | [PR #18](https://github.com/pwelliott/all-of-statistics-lean/pull/18) | [`Ch10_Testing.lean`](AllOfStatistics/Ch10_Testing.lean) | `waldTest_exact_normal_power`, `waldTest_asymptotic_power_local`, `waldTest_consistent` |
| 10.11 | **Major** | [PR #18](https://github.com/pwelliott/all-of-statistics-lean/pull/18) | [`Ch10_Testing.lean`](AllOfStatistics/Ch10_Testing.lean) | `IsValidPValue`, `IsNestedRejectionRegions`, `pValueFromNested`, `isValidPValue_pValueFromNested`, `isValidPValue_iff_exists_nested` |
| 10.12 | Pre-existing | [PR #18](https://github.com/pwelliott/all-of-statistics-lean/pull/18) | [`Ch10_Testing.lean`](AllOfStatistics/Ch10_Testing.lean) | `hasTestLevel_of_isValidPValue`, `tailSupPValue`, `isValidPValue_tailSupPValue`, `pValueFromNested_ge_threshold_eq_tailSup` |
| 10.13 | Minor | [PR #18](https://github.com/pwelliott/all-of-statistics-lean/pull/18) | [`Ch10_Testing.lean`](AllOfStatistics/Ch10_Testing.lean) | `waldPValue`, `waldPValue_eq_tail_prob`, `waldPValue_le_iff`, `waldPValue_eq_pValueFromNested` |
| 10.26 | Moderate | [PR #18](https://github.com/pwelliott/all-of-statistics-lean/pull/18) | [`Ch10_Testing.lean`](AllOfStatistics/Ch10_Testing.lean) | `benjamini_hochberg_card_eq`, `benjamini_hochberg_fdr_control`, `harmonicSum`, `benjamini_yekutieli_fdr_control` |
| 12.1 | Minor | [PR #18](https://github.com/pwelliott/all-of-statistics-lean/pull/18) | [`Ch12_DecisionTheory.lean`](AllOfStatistics/Ch12_DecisionTheory.lean) | `frequentistRisk`, `frequentistRisk_sq_eq_mse`, `frequentistRisk_sq_eq_bias_sq_add_variance`, `mse_eq_tauceti_risk` |
| 12.7 | **Major** | [PR #18](https://github.com/pwelliott/all-of-statistics-lean/pull/18) | [`Ch12_DecisionTheory.lean`](AllOfStatistics/Ch12_DecisionTheory.lean) | `posteriorExpectedLoss`, `IsPosteriorRiskMinimizer`, `isBayesRule_of_isArgminEstimator`, `bayesRisk_eq_integral_posteriorExpectedLoss`, `isBayesRule_of_isPosteriorRiskMinimizer`, `ae_isPosteriorRiskMinimizer_of_isBayesRule` |
| 12.8 | Pre-existing | [PR #18](https://github.com/pwelliott/all-of-statistics-lean/pull/18) | [`Ch12_DecisionTheory.lean`](AllOfStatistics/Ch12_DecisionTheory.lean) | `posteriorMean_isBayesRule_sqLoss`, `IsMedian`, `exists_isMedian`, `posteriorMedian_isBayesRule_absLoss`, `zeroOneLoss`, `posteriorMode_isBayesRule_zeroOneLoss`, `posteriorMode_isBayesRule_zeroOneLoss_of_countable` |
| 14.1 | Minor | [PR #9](https://github.com/pwelliott/all-of-statistics-lean/pull/9) | [`Ch14_Multivariate.lean`](AllOfStatistics/Ch14_Multivariate.lean) | `expectation_dotProduct_add_rv`, `variance_dotProduct_add_rv`, `expectation_affine_rv`, `covMatrix_affine_rv` |
| 14.2 | Pre-existing | [PR #9](https://github.com/pwelliott/all-of-statistics-lean/pull/9) | [`Ch14_Multivariate.lean`](AllOfStatistics/Ch14_Multivariate.lean) | `multivariateGaussian_zero_one_eq_stdGaussian`, `mvn_whitening`, `mvn_mahalanobis_chiSquared`, `mvn_condDistrib`, `mvn_condDistrib_of_posDef` |
| 14.3 | Minor | [PR #9](https://github.com/pwelliott/all-of-statistics-lean/pull/9) | [`Ch14_Multivariate.lean`](AllOfStatistics/Ch14_Multivariate.lean) | `mvnSampleMean`, `mvnSampleCov`, `mvnLogLik`, `mvn_mle_mean_unique_minimizer`, `mvn_mle_joint_le`, `mvn_mle_joint_unique` |
| 14.5 | Minor | [PR #9](https://github.com/pwelliott/all-of-statistics-lean/pull/9) | [`Ch14_Multivariate.lean`](AllOfStatistics/Ch14_Multivariate.lean) | `multinomialMLE`, `multinomial_mle_maximizes_logLik`, `multinomial_mle_unique` |
| 14.6 | Minor | [PR #9](https://github.com/pwelliott/all-of-statistics-lean/pull/9) | [`Ch14_Multivariate.lean`](AllOfStatistics/Ch14_Multivariate.lean) | `multinomial_mle_asymptotically_normal`, `hasLaw_sum_multinomialMeasure_one`, `multinomial_mle_asymptotically_normal_of_hasLaw` |
| 23.5 | Minor | [PR #19](https://github.com/pwelliott/all-of-statistics-lean/pull/19) | [`Ch23_StochasticProcesses.lean`](AllOfStatistics/Ch23_StochasticProcesses.lean) | `IsMarkovChain`, `isMarkovChain_iff_hasLaw_markovChainLaw`, `isMarkovChain_of_hasLaw`, `isMarkovChain_coord`, `isMarkovChain_iff_finite_path_product` |
| 23.19 | Pre-existing | [PR #19](https://github.com/pwelliott/all-of-statistics-lean/pull/19) | [`Ch23_StochasticProcesses.lean`](AllOfStatistics/Ch23_StochasticProcesses.lean) | `tendsto_zero_of_isNullRecurrent`, `state_recurrence_trichotomy`, `tendsto_zero_of_isNullRecurrent_general`, `tendsto_zero_mul_period_of_isNullRecurrent` |
| 23.23 | **Major** | [PR #19](https://github.com/pwelliott/all-of-statistics-lean/pull/19) | [`Ch23_StochasticProcesses.lean`](AllOfStatistics/Ch23_StochasticProcesses.lean) | `IsStationaryDistribution`, `not_isStationaryDistribution_zero`, `isStationaryDistribution_iff_shift_measurePreserving` |
| 23.24 | **Major** | [PR #19](https://github.com/pwelliott/all-of-statistics-lean/pull/19) | [`Ch23_StochasticProcesses.lean`](AllOfStatistics/Ch23_StochasticProcesses.lean) | `HasLimitingDistribution`, `not_hasLimitingDistribution_zero`, `ergodic_markov_chain_convergence` |
| 23.25 | Moderate | [PR #19](https://github.com/pwelliott/all-of-statistics-lean/pull/19) | [`Ch23_StochasticProcesses.lean`](AllOfStatistics/Ch23_StochasticProcesses.lean) | `ergodic_markov_chain_convergence`, `stationary_prob_eq_inv_meanReturnTime`, `ergodic_average_tendsto_ae_of_integrable`, `ergodic_markov_chain_convergence_integrable` |
| 23.26 | **Major** | [PR #19](https://github.com/pwelliott/all-of-statistics-lean/pull/19) | [`Ch23_StochasticProcesses.lean`](AllOfStatistics/Ch23_StochasticProcesses.lean) | `invariant_of_detailed_balance`, `isStationaryDistribution_of_detailed_balance`, `isStationaryDistribution_of_detailed_balance_real` |
| 23.32 | **Major** | [PR #19](https://github.com/pwelliott/all-of-statistics-lean/pull/19) | [`Ch23_StochasticProcesses.lean`](AllOfStatistics/Ch23_StochasticProcesses.lean) | `intensityMeasure`, `integratedIntensity`, `intensityMeasure_Ioc_eq`, `IsInhomogeneousPoissonProcess`, `IsInhomogeneousPoissonProcess.isPoissonRandomMeasure_of_count` |
| 23.33 | Pre-existing | [PR #19](https://github.com/pwelliott/all-of-statistics-lean/pull/19) | [`Ch23_StochasticProcesses.lean`](AllOfStatistics/Ch23_StochasticProcesses.lean) | `IsInhomogeneousPoissonProcess.hasLaw_sub_poissonMeasure`, `IsInhomogeneousPoissonProcess.hasLaw_and_moments_sub`, `isInhomogeneousPoissonProcess_of_isPoissonRandomMeasure` |
| 23.34 | **Major** | [PR #19](https://github.com/pwelliott/all-of-statistics-lean/pull/19) | [`Ch23_StochasticProcesses.lean`](AllOfStatistics/Ch23_StochasticProcesses.lean) | `IsHomogeneousPoissonProcess`, `IsHomogeneousPoissonProcess.hasLaw_sub_poissonMeasure`, `isHomogeneousPoissonProcess_iff_stationary_small_time`, `isHomogeneousPoissonProcess_renewalCountNat` |
| 23.35 | Minor | [PR #19](https://github.com/pwelliott/all-of-statistics-lean/pull/19) | [`Ch23_StochasticProcesses.lean`](AllOfStatistics/Ch23_StochasticProcesses.lean) | `homogeneous_poisson_process_of_exp_sojourn`, `occurrence_times_and_gaps_identDistrib`, `arrival_mean_var_gamma`, `homogeneous_poisson_process_of_exp_sojourn_pos`, `occurrence_times_and_gaps_identDistrib_pos` |
| §24.4 | Moderate | [PR #10](https://github.com/pwelliott/all-of-statistics-lean/pull/10) | [`Ch24_Simulation.lean`](AllOfStatistics/Ch24_Simulation.lean) | `mhDensityAcceptance`, `mhDensityProposalKernel`, `mhDensityKernel`, `mhDensityKernel_isMarkov`, `mhDensityKernel_isReversible`, `mhDensityKernel_invariant`, `mh_ergodic_convergence` |

*Note: PRs #9 and #10 were Lean-only merges whose `docs/index.json` entries were synced in [PR #17](https://github.com/pwelliott/all-of-statistics-lean/pull/17).*

---

## Section 4: Resolved Wave 3, Wave 4 & Wave 5 Audited Items (47 Closed on `main`)

The 47 audited items below (including **`3` Major** items: `13.18`, `16.4`, `20.16`) were flagged as pre-existing partials or newly identified caveats during Wave 3, Wave 4, and Wave 5 and have since been closed and merged into `main`.

| Ref | Wave | Prior Severity | Closing PR | Module | Verified Closing Declarations on `main` |
| --- | :---: | :---: | :---: | --- | --- |
| 7.5 | Wave 4 | Pre-existing | [PR #23](https://github.com/pwelliott/all-of-statistics-lean/pull/23) | [`Ch07_EmpiricalCDF.lean`](AllOfStatistics/Ch07_EmpiricalCDF.lean) | `dkw_massart_finite`, `dkw_massart`, `dkw_one_sided_upper_finite`, `dkw_one_sided_lower_finite`, `dkw_massart_confidence_band` |
| 8.3 | Wave 4 | Pre-existing | [PR #21](https://github.com/pwelliott/all-of-statistics-lean/pull/21) | [`Ch08_Bootstrap.lean`](AllOfStatistics/Ch08_Bootstrap.lean) | `pivotalBootstrapCI`, `bootstrap_sampleMean_kolmogorov_tendsto_zero_ae`, `pivotalBootstrapCI_sampleMean_asymptotic_coverage`, `bootstrap_smooth_sampleMean_kolmogorov_tendsto_zero_ae`, `pivotalBootstrapCI_smooth_sampleMean_asymptotic_coverage`, `hasAsymptoticCoverage_pivotalBootstrapCI_sampleMean` |
| 9.6 | Wave 4 | Pre-existing | [PR #16](https://github.com/pwelliott/all-of-statistics-lean/pull/16) | [`Ch09_Parametric.lean`](AllOfStatistics/Ch09_Parametric.lean) | `methodOfMoments_weakly_consistent`, `methodOfMoments_asymptotically_normal`, `methodOfMoments_asymptotically_normal_of_jacobian`, `methodOfMoments_exists_consistent_and_asymptotically_normal` |
| 9.13 | Wave 4 | Moderate | [PR #16](https://github.com/pwelliott/all-of-statistics-lean/pull/16) | [`Ch09_Parametric.lean`](AllOfStatistics/Ch09_Parametric.lean) | `mle_weakly_consistent_klDiv`, `uniform_lln_of_compact`, `mle_weakly_consistent_of_compact`, `mle_weakly_consistent_of_compactSpace` |
| 9.14 | Wave 4 | Minor | [PR #16](https://github.com/pwelliott/all-of-statistics-lean/pull/16) | [`Ch09_Parametric.lean`](AllOfStatistics/Ch09_Parametric.lean) | `isMLE_comp_of_equiv`, `profileLikelihood`, `isMLE_profileLikelihood_on_range`, `isMLE_profileLikelihood_of_surjective`, `isMLE_profileLikelihood_of_nonneg` |
| 9.18 | Wave 4 | Moderate | [PR #16](https://github.com/pwelliott/all-of-statistics-lean/pull/16) | [`Ch09_Parametric.lean`](AllOfStatistics/Ch09_Parametric.lean) | `sampleScore_eq_zero_of_isMLE`, `uniform_hessian_tendstoInMeasure_of_lipschitz`, `uniform_hessian_tendstoInMeasure_of_third_deriv`, `mle_asymptotically_normal_of_third_deriv`, `mle_studentized_of_continuousAt_fisherInfo` |
| 9.19 | Wave 4 | Minor | [PR #16](https://github.com/pwelliott/all-of-statistics-lean/pull/16) | [`Ch09_Parametric.lean`](AllOfStatistics/Ch09_Parametric.lean) | `normalConfidenceInterval_asymptotic_coverage_of_eventually_pos_indexed`, `mle_studentized_asymptotically_normal_indexed`, `mle_asymptotic_ci_coverage_indexed`, `mle_asymptotic_ci_coverage_plugin`, `hasAsymptoticCoverage_mle_ci_indexed_plugin` |
| 9.23 | Wave 4 | Pre-existing | [PR #23](https://github.com/pwelliott/all-of-statistics-lean/pull/23) | [`Ch09_Parametric.lean`](AllOfStatistics/Ch09_Parametric.lean) | `SmoothRegularModelOn`, `van_trees_inequality_iid`, `hajek_leCam_local_asymptotic_minimax`, `are_le_one_of_regular_estimator`, `leCam_superefficiency_ae`, `hajek_convolution_second_moment_le_real` |
| 9.24 | Wave 4 | Moderate | [PR #16](https://github.com/pwelliott/all-of-statistics-lean/pull/16) | [`Ch09_Parametric.lean`](AllOfStatistics/Ch09_Parametric.lean) | `mle_delta_method`, `mleDeltaStdErr`, `mle_delta_method_studentized`, `mle_delta_method_ci_coverage`, `mle_delta_method_ci_coverage_plugin` |
| 9.27 | Wave 4 | Pre-existing | [PR #16](https://github.com/pwelliott/all-of-statistics-lean/pull/16) | [`Ch09_Parametric.lean`](AllOfStatistics/Ch09_Parametric.lean) | `vecScore_eq_zero_of_isMLE`, `mle_multiparameter_asymptotically_normal_of_hessian_lipschitz`, `mle_multiparameter_asymptotically_normal_of_isMLE_and_third_deriv`, `mleMarginalStdErr`, `mle_multiparameter_marginal_studentized`, `mle_multiparameter_marginal_ci_coverage` |
| 9.28 | Wave 4 | Moderate | [PR #16](https://github.com/pwelliott/all-of-statistics-lean/pull/16) | [`Ch09_Parametric.lean`](AllOfStatistics/Ch09_Parametric.lean) | `mleMultiparameterDeltaStdErr`, `mle_multiparameter_delta_method_studentized`, `mle_multiparameter_delta_method_ci_coverage`, `mle_multiparameter_delta_method_fisherInfo_ci_coverage` |
| 9.32 | Wave 4 | Minor | [PR #16](https://github.com/pwelliott/all-of-statistics-lean/pull/16) | [`Ch09_Parametric.lean`](AllOfStatistics/Ch09_Parametric.lean) | `IsSufficientStatistic`, `LikelihoodEquiv`, `RefinesLikelihoodPartition`, `refinesLikelihoodPartition_of_factorization`, `isSufficientStatistic_iff_refinesLikelihoodPartition_of_countable` |
| 9.35 | Wave 4 | Pre-existing | [PR #16](https://github.com/pwelliott/all-of-statistics-lean/pull/16) | [`Ch09_Parametric.lean`](AllOfStatistics/Ch09_Parametric.lean) | `IsMinimalSufficientStatistic`, `likelihoodRatio_isMinimalSufficient`, `isMinimalSufficientStatistic_of_likelihoodEquiv_of_countable` |
| 9.36 | Wave 4 | Pre-existing | [PR #16](https://github.com/pwelliott/all-of-statistics-lean/pull/16) | [`Ch09_Parametric.lean`](AllOfStatistics/Ch09_Parametric.lean) | `IsLikelihoodPartition`, `minimalSufficient_likelihoodRatio`, `isMinimalSufficientStatistic_iff_likelihoodEquiv_of_countable`, `minimalSufficient_iff_likelihoodRatio_factorization` |
| 9.42 | Wave 4 | Pre-existing | [PR #16](https://github.com/pwelliott/all-of-statistics-lean/pull/16) | [`Ch09_Parametric.lean`](AllOfStatistics/Ch09_Parametric.lean) | `raoBlackwellMap`, `raoBlackwellEstimator`, `rao_blackwell_of_condExp`, `rao_blackwell`, `rao_blackwell_general` |
| 10.22 | Wave 5B | Pre-existing | [PR #22](https://github.com/pwelliott/all-of-statistics-lean/pull/22) | [`Ch10_Testing.lean`](AllOfStatistics/Ch10_Testing.lean) | `vecScore_starProjection_eq_zero_of_isConstrainedMLE`, `wilks_theorem_multiparameter_of_hessian_lipschitz`, `wilks_theorem_multiparameter_of_isMLE_and_third_deriv`, `wilks_lrt_test_asymptotic_size_of_hessian_lipschitz` |
| 11.5 | Wave 4 | Pre-existing | [PR #22](https://github.com/pwelliott/all-of-statistics-lean/pull/22) | [`Ch11_Bayes.lean`](AllOfStatistics/Ch11_Bayes.lean) | `laplace_bernstein_von_mises_local_tail`, `bayesPosteriorDensityMeasure`, `rescaled_bayesPosterior_eq`, `bernstein_von_mises_of_hessian_lipschitz_ae`, `bernstein_von_mises_of_third_deriv_ae` |
| 13.1 | Wave 3 | Moderate | [PR #24](https://github.com/pwelliott/all-of-statistics-lean/pull/24) | [`Ch13_Regression.lean`](AllOfStatistics/Ch13_Regression.lean) | `IsSimpleLinearRegression`, `IsSimpleLinearRegression.condExp_response`, `IsSimpleLinearRegression.unconditional_moments`, `IsSimpleLinearRegression.of_fixedDesign` |
| 13.7 | Wave 3 | Minor | [PR #24](https://github.com/pwelliott/all-of-statistics-lean/pull/24) | [`Ch13_Regression.lean`](AllOfStatistics/Ch13_Regression.lean) | `slr_ols_eq_mle_joint_unique`, `slrGaussianDensity`, `slrGaussianLogLik_eq_logLikelihoodSum`, `slr_ols_isMLE_gaussian` |
| 13.8 | Wave 3 | Minor | [PR #24](https://github.com/pwelliott/all-of-statistics-lean/pull/24) | [`Ch13_Regression.lean`](AllOfStatistics/Ch13_Regression.lean) | `slrBeta0StdErrHat`, `slrBeta1StdErrHat`, `slr_ols_covMatrix`, `slr_ols_condMean_and_condCov` |
| 13.9 | Wave 3 | Pre-existing | [PR #15](https://github.com/pwelliott/all-of-statistics-lean/pull/15) | [`Ch13_Regression.lean`](AllOfStatistics/Ch13_Regression.lean) | `slr_ols_weakly_consistent_of_model`, `slr_beta1_asymptotically_normal`, `slr_beta0_asymptotically_normal`, `slr_sigmaSqHat_weakly_consistent`, `slr_beta1_ci_asymptotic_coverage`, `slr_beta0_ci_asymptotic_coverage` |
| 13.11 | Wave 3 | Pre-existing | [PR #15](https://github.com/pwelliott/all-of-statistics-lean/pull/15) | [`Ch13_Regression.lean`](AllOfStatistics/Ch13_Regression.lean) | `slrPredHat`, `slrPredStdErr`, `slrPredictionInterval`, `slr_prediction_interval_exact_coverage`, `slr_prediction_interval_asymptotic_coverage_of_model` |
| 13.13 | Wave 3 | Moderate | [PR #24](https://github.com/pwelliott/all-of-statistics-lean/pull/24) | [`Ch13_Regression.lean`](AllOfStatistics/Ch13_Regression.lean) | `hatMatrix`, `multipleRSS`, `multipleSigmaSqHat`, `multipleOLS_sigmaSqHat_unbiased`, `multipleOLS_hasLaw_multivariateGaussian`, `multipleOLS_asymptotically_normal` |
| 13.18 | Wave 3 | **Major** | [PR #24](https://github.com/pwelliott/all-of-statistics-lean/pull/24) | [`Ch13_Regression.lean`](AllOfStatistics/Ch13_Regression.lean) | `aicScore`, `expectedLogLik`, `expectedLogLik_sub_eq_klDiv`, `aic_optimism_tendstoInDistribution_chiSquared`, `aic_asymptotically_unbiased_of_hessian_lipschitz`, `aic_klDiv_asymptotically_unbiased`, `gaussianLinearModelAIC`, `gaussianLinearModelAIC_eq_sub_cp`, `gaussianLinearModelAIC_unbiased_kl_predictive` |
| 15.9 | Wave 3 | Pre-existing | [PR #15](https://github.com/pwelliott/all-of-statistics-lean/pull/15) | [`Ch15_ContingencyTables.lean`](AllOfStatistics/Ch15_ContingencyTables.lean) | `indepLogLinearSubspace`, `finrank_indepLogLinearSubspace`, `pearsonChiSq_IJ_asymptotically_chiSq`, `lrtStatistic_IJ_asymptotically_chiSq`, `pearsonChiSq_IJ_asymptotically_chiSq_of_hasLaw`, `lrtStatistic_IJ_asymptotically_chiSq_of_hasLaw` |
| 16.3 | Wave 3 | Moderate | [PR #10](https://github.com/pwelliott/all-of-statistics-lean/pull/10) | [`Ch16_CausalInference.lean`](AllOfStatistics/Ch16_CausalInference.lean) | `ate_eq_condMeanDiff_of_indep`, `diffInMeansEst`, `diffInMeansEst_tendsto_ae`, `diffInMeansEst_weakly_consistent` |
| 16.4 | Wave 3 | **Major** | [PR #10](https://github.com/pwelliott/all-of-statistics-lean/pull/10) | [`Ch16_CausalInference.lean`](AllOfStatistics/Ch16_CausalInference.lean) | `causalRegression`, `obsOutcomeGen`, `obsRegressionAtom`, `randomization_causalRegression_eq_condExp`, `randomization_causalRegression_eq_atom`, `causalRegression_ne_obsRegression_without_randomization` |
| 16.6 | Wave 3 | Moderate | [PR #10](https://github.com/pwelliott/all-of-statistics-lean/pull/10) | [`Ch16_CausalInference.lean`](AllOfStatistics/Ch16_CausalInference.lean) | `backdoor_adjustment_general`, `backdoorPlugInEst`, `backdoor_plugIn_consistent`, `backdoor_plugIn_consistent_of_uniform` |
| §16.4 | Wave 3 | Minor | [PR #10](https://github.com/pwelliott/all-of-statistics-lean/pull/10) | [`Ch16_CausalInference.lean`](AllOfStatistics/Ch16_CausalInference.lean) | `aipw_double_robustness_bridge`, `aipw_causal_mean_eq`, `aipw_ate_double_robustness`, `simpsons_paradox` |
| 18.1 | Wave 3 | Moderate | [PR #13](https://github.com/pwelliott/all-of-statistics-lean/pull/13) | [`Ch18_UndirectedGraphs.lean`](AllOfStatistics/Ch18_UndirectedGraphs.lean) | `DensityIsPairwiseMarkov`, `DensityIsGlobalMarkov`, `DensityIsPairwiseMarkov.isGlobalMarkov_of_pos`, `densityCondIndep_imp_condIndepFun` |
| 18.3 | Wave 3 | Moderate | [PR #13](https://github.com/pwelliott/all-of-statistics-lean/pull/13) | [`Ch18_UndirectedGraphs.lean`](AllOfStatistics/Ch18_UndirectedGraphs.lean) | `pairwiseMarkov_iff_globalMarkov_of_pos`, `localMarkov_iff_globalMarkov_of_pos`, `densityPairwiseMarkov_iff_globalMarkov_of_pos`, `densityLocalMarkov_iff_globalMarkov_of_pos` |
| §18.3 | Wave 3 | Moderate | [PR #13](https://github.com/pwelliott/all-of-statistics-lean/pull/13) | [`Ch18_UndirectedGraphs.lean`](AllOfStatistics/Ch18_UndirectedGraphs.lean) | `hammersley_clifford`, `MeasurableGibbsFactorizes`, `density_hammersley_clifford`, `density_gibbsFactorizes_iff_globalMarkov_of_pos`, `ggm_gibbsFactorizes_and_globalMarkov` |
| 19.14 | Wave 3 | Pre-existing | [PR #15](https://github.com/pwelliott/all-of-statistics-lean/pull/15) | [`Ch19_LogLinearModels.lean`](AllOfStatistics/Ch19_LogLinearModels.lean) | `birch_orthogonality_of_submodel_mle`, `submodel_mle_exists_of_pos`, `submodel_mle_consistent_of_pos`, `finrank_orth_whitenedModelSpace`, `deviance_submodel_tendstoInDistribution`, `hierarchical_deviance_tendstoInDistribution` |
| 20.4 | Wave 4 | Pre-existing | [PR #20](https://github.com/pwelliott/all-of-statistics-lean/pull/20) | [`Ch20_Nonparametric.lean`](AllOfStatistics/Ch20_Nonparametric.lean) | `histogram_asymp_bias_of_lipschitz_deriv`, `histogram_variance_sub_inv_le`, `histogram_mise_expansion`, `histogram_mise_asymptotic`, `histogram_mise_optimal_rate` |
| 20.10 | Wave 4 | Pre-existing | [PR #20](https://github.com/pwelliott/all-of-statistics-lean/pull/20) | [`Ch20_Nonparametric.lean`](AllOfStatistics/Ch20_Nonparametric.lean) | `histTrueBandLower`, `histTrueBandUpper`, `histogram_confidence_band_growing_asymptotic`, `histogram_confidence_band_true_density_asymptotic`, `histogram_confidence_band_true_density_finite` |
| 20.14 | Wave 4 | Pre-existing | [PR #20](https://github.com/pwelliott/all-of-statistics-lean/pull/20) | [`Ch20_Nonparametric.lean`](AllOfStatistics/Ch20_Nonparametric.lean) | `kde_mise_decomp`, `kde_mise_optimal_bandwidth`, `kde_integrated_bias_sq_asymptotic`, `kde_mise_asymptotic`, `kde_mise_optimal_rate` |
| 20.15 | Wave 4 | Moderate | [PR #20](https://github.com/pwelliott/all-of-statistics-lean/pull/20) | [`Ch20_Nonparametric.lean`](AllOfStatistics/Ch20_Nonparametric.lean) | `kdeLOO`, `kdeCV`, `kernelSelfConv`, `kdeCV_unbiased`, `kdeCV_eq_double_sum` |
| 20.16 | Wave 4 | **Major** | [PR #20](https://github.com/pwelliott/all-of-statistics-lean/pull/20) | [`Ch20_Nonparametric.lean`](AllOfStatistics/Ch20_Nonparametric.lean) | `stone_oracle_ratio_bound`, `stone_cv_optimality`, `stone_kde_cv_optimality`, `stone_kde_cv_optimality_geometric_grid` |
| 20.21 | Wave 4 | Pre-existing | [PR #20](https://github.com/pwelliott/all-of-statistics-lean/pull/20) | [`Ch20_Nonparametric.lean`](AllOfStatistics/Ch20_Nonparametric.lean) | `nwQuantileGrid`, `nwAsympBiasCoeff`, `nwAsympMISE`, `nadarayaWatson_asymptotic_mse`, `nadarayaWatson_asymptotic_mise`, `nadarayaWatson_optimal_rate`, `nadarayaWatson_mise_eq_integral_mse` |
| 21.6 | Wave 4 | Pre-existing | [PR #21](https://github.com/pwelliott/all-of-statistics-lean/pull/21) | [`Ch21_OrthogonalFunctions.lean`](AllOfStatistics/Ch21_OrthogonalFunctions.lean) | `seriesDensity_coeff_vec_clt`, `seriesDensity_mahalanobis_tendsto_chiSquared`, `seriesDensity_simultaneous_asymptotic_band`, `seriesDensity_simultaneous_asymptotic_band_true`, `seriesDensity_simultaneous_asymptotic_band_plugin` |
| 21.8 | Wave 4 | Pre-existing | [PR #14](https://github.com/pwelliott/all-of-statistics-lean/pull/14) | [`Ch21_OrthogonalFunctions.lean`](AllOfStatistics/Ch21_OrthogonalFunctions.lean) | `IsDiscreteOrthonormalOn`, `seriesReg_coeff_fixedDesign_clt_of_lindeberg`, `seriesReg_coeff_fixedDesign_clt`, `seriesReg_coeff_fixedDesign_clt_of_orthonormal` |
| 21.9 | Wave 4 | Pre-existing | [PR #14](https://github.com/pwelliott/all-of-statistics-lean/pull/14) | [`Ch21_OrthogonalFunctions.lean`](AllOfStatistics/Ch21_OrthogonalFunctions.lean) | `seriesReg_coeff_mean_var_cov`, `seriesReg_risk_formula`, `seriesReg_risk_formula_general`, `seriesReg_risk_formula_complete` |
| 21.11 | Wave 4 | Pre-existing | [PR #21](https://github.com/pwelliott/all-of-statistics-lean/pull/21) | [`Ch21_OrthogonalFunctions.lean`](AllOfStatistics/Ch21_OrthogonalFunctions.lean) | `seriesReg_gaussian_simultaneous_band`, `seriesReg_fixedDesign_l2_tendsto_chiSquared`, `seriesReg_simultaneous_asymptotic_band`, `seriesReg_simultaneous_asymptotic_band_studentized`, `seriesReg_simultaneous_asymptotic_band_true` |
| 21.13 | Wave 4 | Pre-existing | [PR #14](https://github.com/pwelliott/all-of-statistics-lean/pull/14) | [`Ch21_OrthogonalFunctions.lean`](AllOfStatistics/Ch21_OrthogonalFunctions.lean) | `haarHilbertBasis`, `orthonormal_haarBasisFun`, `haar_span_orthogonal_eq_bot`, `haar_dense_span`, `haar_parseval`, `haar_hasSum_expansion` |
| §21.2 | Wave 4 | Minor | [PR #21](https://github.com/pwelliott/all-of-statistics-lean/pull/21) | [`Ch21_OrthogonalFunctions.lean`](AllOfStatistics/Ch21_OrthogonalFunctions.lean) | `gaussSeqRisk_truncation`, `gaussSeqMinimax_ellipsoid_le`, `gaussSeqMinimax_sobolev_ellipsoid_le`, `gaussSeqMinimax_sobolev_rate_sampleSize` |
| 22.28 | Wave 4 | Pre-existing | [PR #14](https://github.com/pwelliott/all-of-statistics-lean/pull/14) | [`Ch22_Classification.lean`](AllOfStatistics/Ch22_Classification.lean) | `exists_maxMargin_minimizer`, `maxMargin_unique`, `maxMargin_bias_unique`, `exists_svm_kkt_multipliers`, `svm_strong_duality` |
| 22.29 | Wave 4 | Pre-existing | [PR #14](https://github.com/pwelliott/all-of-statistics-lean/pull/14) | [`Ch22_Classification.lean`](AllOfStatistics/Ch22_Classification.lean) | `svm_weak_duality`, `svm_kkt_dual_optimal`, `exists_svm_kkt_multipliers`, `svm_strong_duality`, `svm_support_vector_bias`, `svm_dual_classifier_eq` |

---

## Section 5: Full-Book Audit Coverage Matrix (Waves 1–6)

| Wave | Modules Covered | Strict-Fidelity Audit Status | Outcome Summary |
| --- | --- | --- | --- |
| **Wave 1** | [`Foundations`](AllOfStatistics/Foundations/StochasticOrder.lean), `Ch01`–`Ch05` | In progress (Wave 6A full-repo audit) | Completed in PR #8 (`0` pending); awaiting Wave 6A final report |
| **Wave 2** | `Ch06`, `Ch10`, `Ch12`, `Ch14`, `Ch23`, `Ch24` (+ `2.43`–`2.44`) | Complete ([PR #4](https://github.com/pwelliott/all-of-statistics-lean/pull/4)) | **`30 / 30`** flagged items closed on `main` (PRs #9, #10, #18, #19) |
| **Wave 3** | `Ch13`, `Ch15`–`Ch19` | Complete (independent audit) | `16` items closed (PRs #10/#17, #13, #15, #24); `15.12` closed in PR #25; `10` Mod/Min open |
| **Wave 4** | `Ch07`–`Ch09`, `Ch11`, `Ch20`–`Ch22` | Complete (independent audit) | `30` items closed (PRs #14, #16, #20–#23); `22.18`–`22.19` in PR #25; `2` Min open |
| **Wave 5** | `Ch02`–`Ch05`, `Ch10`, `Ch12`, `Ch23` | In progress (Wave 6A full-repo audit) | `10.22` closed in PR #22; `10.17` Minor note documented in Section 2 |
| **Wave 6** | All 25 modules (PRs #9–#25 closures) | In progress (Wave 6A full-repo audit) | Full-repo independent audit across `25` modules / `268` items on `main` running |
