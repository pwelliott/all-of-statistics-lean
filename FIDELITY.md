# Textbook Fidelity & Partial-Status Notes

Under this project's strict textbook-fidelity standard, an entry in [`README.md`](README.md) (generated from [`docs/index.json`](docs/index.json)) is marked `✅ Proved` only when the Lean statement matches Larry Wasserman's *All of Statistics: A Concise Course in Statistical Inference* without substantive gaps, scope reductions, or definition mismatches.

Any item with a **Major**, **Moderate**, or **Minor** caveat is documented below with its severity, Lean declarations, what is currently proved, the textbook gap or scope restriction, and what remains (or which open PR closes it).

## Repository Snapshot (`main` @ `5b40c7c`, PRs #1–#25, #27, #28 Merged)

- **Index progress on `main`:** **`244 / 244`** numbered results `✅ Proved` (`100%`), **`0`** `🚧 Partial`, **`0`** `⬜ Not yet formalized`, plus **`29 / 29`** unnumbered supporting results (`25` in Chapters 1–24 + `4` in `AllOfStatistics/Foundations`) = **`273 / 273`** total entries in [`docs/index.json`](docs/index.json) (reached `100%` index completion in [PR #25](https://github.com/pwelliott/all-of-statistics-lean/pull/25), `933f800`).
- **Active PR targeting the last Major caveat:** [**PR #29**](https://github.com/pwelliott/all-of-statistics-lean/pull/29) (`wave-6/ch22-fidelity`) closes **Major `22.28`** and **Minor `22.29`** in [`Ch22_Classification.lean`](AllOfStatistics/Ch22_Classification.lean).
- **Open audited caveats on `main` (`26` items):** **`1` Major** (`22.28`, closing in open [PR #29](https://github.com/pwelliott/all-of-statistics-lean/pull/29)), **`11` Moderate** (`15.6`, `17.1`, `17.2`, `17.3`, `17.6`, `17.10`, `17.13`, `20.4`, `20.16`, `20.21`, `§24.4`), and **`14` Minor** (`6.10`, `9.3`, `10.14`, `12.7`, `13.8`, `13.18`, `15.3`, `15.4`, `19.13`, `20.9`, `21.8`, `22.10`, `22.29` [closing in PR #29], `§24.3`).
- **Recent fidelity closures merged on `main`:**
  - [**PR #27**](https://github.com/pwelliott/all-of-statistics-lean/pull/27) (`5b40c7c`, Wave 6G) closed **Major `2.9`** (`IsDiscreteRV`), **Moderate `4.9`** (concave & arbitrary-convex-domain 1D Jensen), and all **`9` Part I Minors** (`1.9`, `1.12`, `2.15`, `3.13`, `3.21`, `3.31`, `4.5`, `5.1`, `5.15`).
  - [**PR #28**](https://github.com/pwelliott/all-of-statistics-lean/pull/28) (`89a6edb`, Wave 6C Part 9) closed **`4` Moderates** (`9.36`, `10.6`, `10.24`, `16.6`) and **`5` Minors** (`6.16`, `7.5` doc, `9.23` doc, `10.17`, `10.29`).
- **Audit status:** Independent strict-fidelity audits are complete for Wave 2 (PR #4), Wave 3 (`Ch13`, `Ch15`–`Ch19`), Wave 4 (`Ch07`–`Ch09`, `Ch11`, `Ch20`–`Ch22`), **Wave 6A Part 1** (all `25` modules / `268` proved + `5` partial = `273` entries on `f7ee336`), **Wave 6A Part 2** (delta audit of PRs #23–#26 on `8be544b`, confirming PR #25 `0` findings and PR #24 closing Majors `13.1` & `13.18`), and PR #27 (`statement-auditor` `34/34 PASS`). Post-merge PR #28 (`89a6edb`) and open PR #29 await optional delta verification.
- **Line-link policy:** Active open entries in Section 2 cite exact `origin/main` (`5b40c7c`) `#Lnnn` line anchors; resolved archive tables in Sections 3–4 cite module links and verified Lean declaration names so historical entries remain valid as files evolve.

---

## Section 1: Active `🚧 Partial` Items in `docs/index.json` on `main` (0 Items)

There are **`0`** active `🚧 Partial` entries remaining in [`docs/index.json`](docs/index.json) on `main` (`5b40c7c`): all **`244 / 244`** numbered entries (`100%`) and **`29 / 29`** unnumbered supporting entries (**`273 / 273`** total) are `✅ Proved`. The last three `🚧 Partial` entries (`15.12`, `22.18`, `22.19`) were closed cleanly (`0` Wave 6A Part 2 findings) in [**PR #25**](https://github.com/pwelliott/all-of-statistics-lean/pull/25) (`933f800`) and are recorded in [Section 4](#section-4-resolved-wave-1-3-4-5--6-audited-closures-on-main).

---

## Section 2: Remaining Open Audited Caveats on `main` (26 Items: 1 Major, 11 Moderate, 14 Minor)

All 26 items below are marked `✅ Proved` in [`docs/index.json`](docs/index.json) on `main` (`5b40c7c`) and carry residual caveats verified by Wave 3/4 or Wave 6A Parts 1–2. (Severity counts: **`1` Major** + **`11` Moderate** + **`14` Minor** = **`26` total**.)

| Ref | Chapter | Audit Source | Topic | Severity | Core Caveat / Closing Status |
| --- | :---: | :---: | --- | :---: | --- |
| [22.28](#ref-2228) | Ch. 22 | Wave 6A | Max-margin hyperplane equivalence & $w \neq 0$ | **Major** | Omits geometric margin $\leftrightarrow$ QP equivalence; closing in [PR #29](https://github.com/pwelliott/all-of-statistics-lean/pull/29) |
| [15.6](#ref-156) | Ch. 15 | Wave 3 / 6A | MLEs & delta-method SEs for $\psi$ and $\gamma$ | Moderate | Omits MLE equivariance, plug-in SEs + Slutsky, & indexed `HasLaw` |
| [17.1](#ref-171) | Ch. 17 | Wave 3 / 6A | Conditional independence $X \perp\!\!\!\perp Y \mid Z$ | Moderate | Finite-alphabet discrete coordinate tables only; no `CondIndepFun` |
| [17.2](#ref-172) | Ch. 17 | Wave 3 / 6A | Graphoid / conditional independence axioms | Moderate | Coordinate projections only in (2)–(3); finite-alphabet tables only |
| [17.3](#ref-173) | Ch. 17 | Wave 3 / 6A | Distribution Markov (factorizes) over a DAG $G$ | Moderate | Finite-alphabet discrete PMFs only; omits continuous PDFs / kernels |
| [17.6](#ref-176) | Ch. 17 | Wave 3 / 6A | Local Markov condition $\leftrightarrow$ DAG factorization | Moderate | Finite-alphabet discrete tables only; omits continuous PDFs / kernels |
| [17.10](#ref-1710) | Ch. 17 | Wave 3 / 6A | d-separation soundness, completeness & faithfulness | Moderate | Finite-alphabet discrete `FactorsOverDAG` only (completeness closed) |
| [17.13](#ref-1713) | Ch. 17 | Wave 3 / 6A | Markov equivalence via skeleton & unshielded colliders | Moderate | `MarkovEquivalent` quantifies only over finite-alphabet discrete DAGs |
| [20.4](#ref-204) | Ch. 20 | Wave 6A | Histogram MISE asymptotics & optimal bin width | Moderate | Assumes $C^{1,1}([0,1])$ (Lipschitz $f'$) instead of $W^{1,2}/C^1$ |
| [20.16](#ref-2016) | Ch. 20 | Wave 6A | Stone's KDE cross-validation optimality theorem | Moderate | Restricted to finite bandwidth grids $H_n$ (e.g. dyadic); no $\inf_{h>0}$ |
| [20.21](#ref-2021) | Ch. 20 | Wave 6A | Local-constant (Nadaraya–Watson) MISE asymptotics | Moderate | Deterministic quantile grid, compact Lipschitz $K$, $n h_n^2 \to \infty$ |
| [§24.4](#ref-244) | Ch. 24 | Wave 6A | Metropolis–Hastings algorithm & ergodicity | Moderate | `[Fintype ι]` MH ergodicity only; lacks normalized stationary prob. |
| [6.10](#ref-610) | Ch. 6 | Wave 6A | MSE $\to 0$ / bias–variance consistency | Minor | Lacks direct wrapper taking `bias → 0 ∧ variance → 0` |
| [9.3](#ref-93) | Ch. 9 | Wave 6A | Method of Moments estimator definition | Minor | `docs/index.json` omits `IsMethodOfMomentsOn` & characterization |
| [10.14](#ref-1014) | Ch. 10 | Wave 6A | Uniform$(0, 1)$ distribution of continuous p-values | Minor | Inline `1 - cdf (P.map T) (T ω)` not bridged to `tailSupPValue` |
| [12.7](#ref-127) | Ch. 12 | Wave 6A | Bayes rule minimizes posterior expected loss | Minor | Standalone `IsPosteriorRiskMinimizer` lacks `Integrable`; `f_star` |
| [13.8](#ref-138) | Ch. 13 | Wave 6A (PR #24) | Properties of least-squares estimators (SLR) | Minor | `slr_ols_condMean_and_condCov` takes pointwise `0 < slrSxx (X ω)` |
| [13.18](#ref-1318) | Ch. 13 | Wave 6A (PR #24) | AIC parametric KL risk & Gaussian $C_p$ equivalence | Minor | `aic_asymptotically_unbiased_of_hessian_lipschitz` local `ball` log int. |
| [15.3](#ref-153) | Ch. 15 | Wave 3 / 6A | $2 \times 2$ LRT for independence ($G^2 \rightsquigarrow \chi^2_1$) | Minor | Index omits `lrtStatistic_IJ_*_of_hasLaw`; level-$\alpha$ & docstring |
| [15.4](#ref-154) | Ch. 15 | Wave 3 / 6A | $2 \times 2$ Pearson $\chi^2$ test for independence | Minor | Index omits `pearsonChiSq_IJ_*_of_hasLaw`; level-$\alpha$ & docstring |
| [19.13](#ref-1913) | Ch. 19 | Wave 3 | Deviance of a log-linear submodel | Minor | Empty `sSup` when $\emptyset \notin M$; `IsSubmodelMLE` excludes $0$ cells |
| [20.9](#ref-209) | Ch. 20 | Wave 4 | Confidence band / envelope for density estimation | Minor | Fixed `(Ω, P)` & static `f : ℝ → ℝ`; bundles Thm. 20.10 helpers |
| [21.8](#ref-218) | Ch. 21 | Wave 6A | Series regression estimators & asymptotic Normality | Minor | `docs/index.json` omits `seriesReg_coeff_mean_var_cov` & MVN CLT |
| [22.10](#ref-2210) | Ch. 22 | Wave 4 | Fisher's LDA direction $w = S_W^{-1}(\bar X_0 - \bar X_1)$ | Minor | Abstract Rayleigh-quotient `≤` only; omits scatter & uniqueness |
| [22.29](#ref-2229) | Ch. 22 | Wave 6A | Dual SVM formulation & support vectors | Minor | Omits universal dual-maximizer recovery; closing in [PR #29](https://github.com/pwelliott/all-of-statistics-lean/pull/29) |
| [§24.3](#ref-243) | Ch. 24 | Wave 6A | Importance sampling estimator & unbiasedness | Minor | Omits LLN / variance corollaries; `importanceEstimate` & index title |

---

### Major Open Caveat (1 Item)

#### Ref 22.28

- **Topic:** Maximum-margin separating hyperplane equivalence (Theorem 22.28)
- **Severity:** **Major** *(actively closing in open [PR #29](https://github.com/pwelliott/all-of-statistics-lean/pull/29))*
- **Lean Declarations:** [`maxMargin_unique`](AllOfStatistics/Ch22_Classification.lean#L3725), [`maxMargin_bias_unique`](AllOfStatistics/Ch22_Classification.lean#L3754), [`exists_maxMargin_minimizer`](AllOfStatistics/Ch22_Classification.lean#L3810), [`exists_svm_kkt_multipliers`](AllOfStatistics/Ch22_Classification.lean#L4038), [`svm_strong_duality`](AllOfStatistics/Ch22_Classification.lean#L4238)
- **What Is Proved:** Existence and uniqueness of the $\lVert w \rVert^2$ minimizer over `SvmFeasible x y`, KKT multipliers, and strong duality.
- **Why Partial:** (1) Does not define point-to-hyperplane Euclidean distance `Metric.infDist (x i) {z | ⟪w, z⟫ + b = 0}` or `geometricMargin x y w b = min_i y_i (⟪w, x_i⟫ + b) / ‖w‖`, and does not prove the bidirectional equivalence between maximizing geometric margin over strictly separating hyperplanes ($w \neq 0$) and solving the margin-1 QP; (2) when all labels share the same sign, `exists_maxMargin_minimizer` returns `(0, b₀)` with `w = 0`.
- **What Remains:** Define point-to-hyperplane distance and `geometricMargin`, exclude degenerate single-sign `w = 0`, and prove bidirectional max-margin $\leftrightarrow$ QP equivalence (in progress in [PR #29](https://github.com/pwelliott/all-of-statistics-lean/pull/29)).

---

### Moderate Open Caveats (11 Items)

#### Ref 15.6

- **Topic:** MLEs and delta-method standard errors for $\psi$ and $\gamma$ (Theorem 15.6)
- **Severity:** Moderate *(upgraded from Wave 3 Minor in Wave 6A)*
- **Lean Declarations:** [`logOddsRatio_mle_asymptotically_normal`](AllOfStatistics/Ch15_ContingencyTables.lean#L760), [`oddsRatio_mle_asymptotically_normal`](AllOfStatistics/Ch15_ContingencyTables.lean#L903)
- **What Is Proved:** Unstudentized delta-method asymptotic Normality $\sqrt{n}(\hat\gamma_n - \gamma) \xrightarrow{d} N(0, \sum p_i^{-1})$ and $\sqrt{n}(\hat\psi_n - \psi) \xrightarrow{d} N(0, \psi^2 \sum p_i^{-1})$ using true `p.weights` for i.i.d. one-hot draws on fixed `(Ω, μ)`.
- **Why Partial:** (1) Does not prove MLE equivariance linking $(\hat\psi, \hat\gamma)$ to `Ch14.multinomial_mle_maximizes_logLik`; (2) omits the empirical plug-in standard errors $\widehat{\mathrm{se}}(\hat\gamma) = \sqrt{\sum X_{ij}^{-1}}$ and $\widehat{\mathrm{se}}(\hat\psi) = \hat\psi\,\widehat{\mathrm{se}}(\hat\gamma)$ and Slutsky Studentized convergence / CIs; (3) lacks an indexed `HasLaw (X n) (multinomialMeasure n p)` bridge.
- **What Remains:** Add MLE equivariance, define $\widehat{\mathrm{se}}(\hat\gamma)$ and $\widehat{\mathrm{se}}(\hat\psi)$ with Slutsky Studentization/CI, and bridge to indexed `multinomialMeasure n p`.

#### Ref 17.1

- **Topic:** Conditional independence $X \perp\!\!\!\perp Y \mid Z$ (Definition 17.1)
- **Severity:** Moderate
- **Lean Declarations:** [`condIndep_symmetry`](AllOfStatistics/Ch17_GraphicalModels.lean#L340), [`condIndep_graphoid_axioms`](AllOfStatistics/Ch17_GraphicalModels.lean#L381) (underlying: `TauCeti.GraphicalModel.CondIndep`)
- **What Is Proved:** Cleared-denominator finite-table conditional independence `margin p S * margin p (A ∪ B ∪ S) = margin p (A ∪ S) * margin p (B ∪ S)` for `p : (∀ v, X v) → ℝ≥0` on `[Fintype V]` and `[∀ v, Fintype (X v)]`.
- **Why Partial:** Restricted to finite-alphabet discrete coordinate tables (omits continuous PDFs and general measurable random variables via `CondIndepFun`); `p` is unnormalized; no dedicated `Ch17` general-RV CI definition is exported.
- **What Remains:** Export a general `Ch17` conditional independence definition for arbitrary discrete/continuous random variables (`CondIndepFun` / density factorization) and bridge to `TauCeti.GraphicalModel.CondIndep`.

#### Ref 17.2

- **Topic:** Graphoid / conditional independence axioms (Theorem 17.2)
- **Severity:** Moderate
- **Lean Declarations:** [`IsSemiGraphoid`](AllOfStatistics/Ch17_GraphicalModels.lean#L311), [`IsGraphoid`](AllOfStatistics/Ch17_GraphicalModels.lean#L327), [`condIndep_semigraphoid`](AllOfStatistics/Ch17_GraphicalModels.lean#L362), [`condIndep_intersection_pos`](AllOfStatistics/Ch17_GraphicalModels.lean#L372), [`condIndep_graphoid_axioms`](AllOfStatistics/Ch17_GraphicalModels.lean#L381)
- **What Is Proved:** All five coordinate-subset graphoid properties on finite-alphabet discrete tables (with intersection assuming disjoint blocks and strictly positive PMFs).
- **Why Partial:** Parts (2)–(3) (`condIndep_decomposition`, `condIndep_weakUnion`) cover only coordinate subsets `B ⊆ B ∪ D`, not arbitrary measurable transforms $U = h(X)$ as in Wasserman Theorem 17.2, and the scope is restricted to finite-alphabet discrete tables.
- **What Remains:** Prove all five implications for general discrete/continuous random variables, including arbitrary measurable functions $U = h(X)$ in decomposition and weak union.

#### Ref 17.3

- **Topic:** Distribution Markov (factorizes) over a DAG $G$ (Definition 17.3)
- **Severity:** Moderate
- **Lean Declarations:** [`DAG`](AllOfStatistics/Ch17_GraphicalModels.lean#L48), [`FactorsOverDAG`](AllOfStatistics/Ch17_GraphicalModels.lean#L88), [`factorsOverDAG_sum_eq_one`](AllOfStatistics/Ch17_GraphicalModels.lean#L639)
- **What Is Proved:** Ranked finite DAG structure, normalized CPT factorization `FactorsOverDAG`, and automatic normalization `∑ x, p x = 1`.
- **Why Partial:** Restricted to finite-alphabet discrete tables `[∀ v, Fintype (X v)]`; omits continuous joint densities $f(x) = \prod_i f(x_i \mid x_{\mathrm{pa}(i)})$ and general Markov kernels (by contrast, `Ch18` was extended to general positive product-measure densities in PR #13).
- **What Remains:** Define recursive DAG density/kernel factorization on general product measure spaces and bridge to `FactorsOverDAG`.

#### Ref 17.6

- **Topic:** Local Markov condition equivalence to DAG factorization (Theorem 17.6)
- **Severity:** Moderate
- **Lean Declarations:** [`IsLocalMarkovDAG`](AllOfStatistics/Ch17_GraphicalModels.lean#L516), [`factorsOverDAG_iff_localMarkov`](AllOfStatistics/Ch17_GraphicalModels.lean#L851)
- **What Is Proved:** Exact equivalence `FactorsOverDAG G p ↔ IsLocalMarkovDAG G p` for normalized finite-alphabet discrete distributions without requiring positivity.
- **Why Partial:** Restricted to finite-alphabet discrete tables `[∀ v, Fintype (X v)]`; omits continuous densities and general probability kernels.
- **What Remains:** Extend the DAG factorization $\leftrightarrow$ local Markov equivalence to continuous densities / Markov kernels.

#### Ref 17.10

- **Topic:** d-separation theorem (soundness, completeness & faithfulness) (Theorem 17.10)
- **Severity:** Moderate *(completeness & faithfulness closed in [PR #15](https://github.com/pwelliott/all-of-statistics-lean/pull/15); finite-alphabet scope caveat remains)*
- **Lean Declarations:** [`IsDSeparated`](AllOfStatistics/Ch17_GraphicalModels.lean#L898), [`isDSeparated_iff_isMoralSeparated`](AllOfStatistics/Ch17_GraphicalModels.lean#L1834), [`d_separation_sound`](AllOfStatistics/Ch17_GraphicalModels.lean#L2180), [`d_separation_complete`](AllOfStatistics/Ch17_GraphicalModels.lean#L4532), [`d_separation_iff_forall_factorsOverDAG`](AllOfStatistics/Ch17_GraphicalModels.lean#L4564), [`IsFaithful`](AllOfStatistics/Ch17_GraphicalModels.lean#L4598), [`d_separation_iff_condIndep_of_faithful`](AllOfStatistics/Ch17_GraphicalModels.lean#L4622)
- **What Is Proved:** Active-trail d-separation, ancestral moralization equivalence, finite-state soundness, active-trail completeness over non-degenerate finite alphabets, exact `d_separation_iff_forall_factorsOverDAG`, and faithfulness characterization `IsFaithful` / `d_separation_iff_condIndep_of_faithful`.
- **Why Partial:** Completeness and faithfulness were resolved in PR #15, but all Markov/CI statements in `Ch17` still quantify only over finite-alphabet discrete `FactorsOverDAG` tables rather than continuous densities / general probability distributions (`CondIndepFun`).
- **What Remains:** Extend d-separation soundness (and completeness/faithfulness bridges) to continuous densities / general probability kernels.

#### Ref 17.13

- **Topic:** Markov equivalence of DAGs via skeleton & unshielded colliders (Theorem 17.13)
- **Severity:** Moderate
- **Lean Declarations:** [`IsUnshieldedCollider`](AllOfStatistics/Ch17_GraphicalModels.lean#L2195), [`MarkovEquivalent`](AllOfStatistics/Ch17_GraphicalModels.lean#L3243), [`markovEquivalent_iff_sameSkeletonAndColliders`](AllOfStatistics/Ch17_GraphicalModels.lean#L3768), [`sameDSeparations_iff_sameSkeletonAndColliders`](AllOfStatistics/Ch17_GraphicalModels.lean#L3783)
- **What Is Proved:** Full three-way equivalence between `MarkovEquivalent G₁ G₂`, `SameDSeparations G₁ G₂`, and `SameSkeletonAndUnshieldedColliders G₁ G₂` (quantifying genuinely over `FactorsOverDAG` distributions, with explicit Boolean necessity witnesses).
- **Why Partial:** Inherited from `Ref 17.3` / `17.6`: [`MarkovEquivalent`](AllOfStatistics/Ch17_GraphicalModels.lean#L3243) quantifies only over finite-alphabet discrete `FactorsOverDAG` laws, omitting continuous-density DAG Markov families for the sufficiency direction (and [`docs/index.json`](docs/index.json) could also expose `factorsOverDAG_iff_of_markovEquivalent` & `markovEquivalent_iff_sameDSeparations`).
- **What Remains:** Extend the `SameDSeparations → MarkovEquivalent` sufficiency direction to continuous densities once `17.3`, `17.6`, and `17.10` support them.

#### Ref 20.4

- **Topic:** Histogram MISE asymptotics & optimal bin width (Theorem 20.4)
- **Severity:** Moderate *(Wave 6A Part 1 Moderate vs. Part 2 D4 regularity note)*
- **Lean Declarations:** [`histogram_mise_expansion`](AllOfStatistics/Ch20_Nonparametric.lean#L3905), [`histogram_mise_asymptotic`](AllOfStatistics/Ch20_Nonparametric.lean#L3961), [`histogram_mise_optimal_rate`](AllOfStatistics/Ch20_Nonparametric.lean#L4174)
- **What Is Proved:** Exact $O(h^2 + (nh)^{-1})$ MISE expansion, asymptotic equivalence $\mathrm{MISE} \sim \frac{h^2}{12}\int_0^1 (f')^2 + \frac{1}{nh}$, and optimal $O(n^{-2/3})$ rate on `[0, 1]` under Lipschitz `f'` ($C^{1,1}([0,1])$).
- **Why Partial:** Inherits a $C^{1,1}([0,1])$ assumption (Lipschitz derivative `f'`) rather than Wasserman's Sobolev assumption $\int (f')^2 < \infty$ ($W^{1,2}$) or $C^1([0,1])$, excluding triangular densities and $f(x) = \frac{5}{2}x^{3/2}$. *(Adjudication note: Wave 6A Part 1 flagged $C^{1,1}$ as Moderate regularity strengthening; Part 2 D4 considered bounded-second-derivative / Lipschitz-$f'$ regularity an acceptable textbook premise.)*
- **What Remains:** Weaken Lipschitz `f'` to `C^1([0, 1])` / `W^{1,2}([0, 1])` using integral remainder / Lebesgue differentiation bounds.

#### Ref 20.16

- **Topic:** Stone's KDE cross-validation optimality theorem (Theorem 20.16)
- **Severity:** Moderate *(note: finite-grid oracle ratio is proved cleanly, so Wave 2 Major is resolved, while a Moderate finite-grid caveat remains)*
- **Lean Declarations:** [`stone_oracle_ratio_bound`](AllOfStatistics/Ch20_Nonparametric.lean#L3386), [`stone_cv_optimality`](AllOfStatistics/Ch20_Nonparametric.lean#L3425), [`stone_kde_cv_optimality`](AllOfStatistics/Ch20_Nonparametric.lean#L9818), [`stone_kde_cv_optimality_geometric_grid`](AllOfStatistics/Ch20_Nonparametric.lean#L10000)
- **What Is Proved:** Concrete Stone ratio convergence $\mathrm{ISE}(\hat h_{\mathrm{CV}}) / \inf_{h \in H_n} \mathrm{ISE}(h) \xrightarrow{P} 1$ for finite bandwidth grids `H : ℕ → Finset ℝ` satisfying `sup H_n → 0` and `∑_{h ∈ H_n} (h + n⁻¹) → 0` (instantiated concretely by geometric grids).
- **Why Partial:** Restricts both the CV selector and the oracle benchmark to finite grids `H_n` (and `stoneGeometricGrid` uses fixed ratio $1/2$, leaving a constant factor gap to the continuous oracle $\inf_{h > 0} \mathrm{ISE}(h)$) without continuous-bandwidth chaining.
- **What Remains:** Bridge fine polynomial/logarithmic bandwidth nets to $\inf_{h \in [h_{\min}, h_{\max}]} \mathrm{ISE}(h)$ via kernel modulus-of-continuity chaining.

#### Ref 20.21

- **Topic:** Local-constant (Nadaraya–Watson) MISE asymptotics & optimal rate (Theorem 20.21)
- **Severity:** Moderate
- **Lean Declarations:** [`nwQuantileGrid`](AllOfStatistics/Ch20_Nonparametric.lean#L10789), [`nadarayaWatson_asymptotic_mse`](AllOfStatistics/Ch20_Nonparametric.lean#L11673), [`nadarayaWatson_asymptotic_mise`](AllOfStatistics/Ch20_Nonparametric.lean#L12073), [`nadarayaWatson_optimal_rate`](AllOfStatistics/Ch20_Nonparametric.lean#L12549)
- **What Is Proved:** Exact leading bias $\frac{1}{2}\mu_2(K)(r'' + 2 r' f' / f)$ and variance $\sigma^2 R(K) / (n h f)$, asymptotic MISE on interior $[a, b] \subset (0, 1)$, Tonelli MISE equivalence, and achievable $O(n^{-4/5})$ rate.
- **Why Partial:** Hardcoded to the deterministic quantile design `nwQuantileGrid G n` ($C^1$ design density / $C^2$ CDF rather than random i.i.d. covariates $X_i \sim f$), assumes compactly supported Lipschitz nonnegative kernels (excluding Gaussian kernels), and requires $n h_n^2 \to \infty$ rather than $n h_n \to \infty$.
- **What Remains:** Add random-design i.i.d. covariate conditioning ($X_i \sim f$, conditioning on design or empirical density ratio) under $n h_n \to \infty$ and fast-decaying non-compact kernels.

#### Ref §24.4

- **Topic:** Metropolis–Hastings algorithm & ergodicity (Section 24.4)
- **Severity:** Moderate *(finite-state MH ergodicity & normalized stationary probability corollary)*
- **Lean Declarations:** [`mhDensityKernel_invariant`](AllOfStatistics/Ch24_Simulation.lean#L610), [`mh_ergodic_convergence`](AllOfStatistics/Ch24_Simulation.lean#L638)
- **What Is Proved:** Markov property, detailed balance / reversibility, and $\pi$-invariance of general and density-based Metropolis–Hastings kernels (`mhDensityKernel`), plus finite-state total-variation / Cesàro ergodic convergence `mh_ergodic_convergence`.
- **Why Partial:** `mh_ergodic_convergence` restricts to `[Fintype ι]` (omitting countable discrete $L^1$ / a.s. ergodicity via `Ch23.ergodic_markov_chain_convergence_integrable` and continuous-state $\mathbb{R}^d$ MH convergence), and lacks a normalized probability-measure `IsProbabilityMeasure` / `IsStationaryDistribution` corollary for `mhDensityKernel_invariant`.
- **What Remains:** Add countable discrete MH ergodicity via `Ch23.ergodic_markov_chain_convergence_integrable` and a normalized stationary probability distribution corollary for `mhDensityKernel`.

---

### Minor Open Caveats (14 Items)

#### Ref 6.10

- **Topic:** Convergence via MSE $\to 0$ / bias–variance consistency (Theorem 6.10)
- **Lean Declarations:** [`isWeaklyConsistent_of_mse_tendsto_zero`](AllOfStatistics/Ch06_Models.lean#L168)
- **Caveat:** Proves weak consistency from `mse → 0`, without exporting a convenience wrapper taking Wasserman's literal hypotheses `bias → 0 ∧ variance → 0` (combining with Bias–Variance Decomposition).

#### Ref 9.3

- **Topic:** Method of Moments estimator definition (Definition 9.3)
- **Lean Declarations:** [`sampleMoment`](AllOfStatistics/Ch09_Parametric.lean#L230), [`IsMethodOfMomentsOn`](AllOfStatistics/Ch09_Parametric.lean#L251), [`IsMethodOfMoments`](AllOfStatistics/Ch09_Parametric.lean#L257), [`isMethodOfMoments_iff_forall_moment`](AllOfStatistics/Ch09_Parametric.lean#L267)
- **Caveat:** Index metadata only — [`docs/index.json`](docs/index.json) omits `IsMethodOfMomentsOn` and `isMethodOfMoments_iff_forall_moment`, which are already proved in [`Ch09_Parametric.lean`](AllOfStatistics/Ch09_Parametric.lean).

#### Ref 10.14

- **Topic:** Uniform$(0, 1)$ distribution of continuous p-values (Theorem 10.14)
- **Lean Declarations:** [`pvalue_uniform_of_continuous_cdf`](AllOfStatistics/Ch10_Testing.lean#L393), [`pvalue_cdf_eq_self`](AllOfStatistics/Ch10_Testing.lean#L432)
- **Caveat:** Proves Uniform$(0, 1)$ law for the inline expression `1 - cdf (P.map T) (T ω)` without bridging it directly to `tailSupPValue` (Theorem 10.12) or `pValueFromNested` (Definition 10.11).

#### Ref 12.7

- **Topic:** Bayes rule minimizes posterior expected loss (Theorem 12.7)
- **Lean Declarations:** [`posteriorExpectedLoss`](AllOfStatistics/Ch12_DecisionTheory.lean#L1774), [`IsPosteriorRiskMinimizer`](AllOfStatistics/Ch12_DecisionTheory.lean#L1781), [`ae_isPosteriorRiskMinimizer_of_isBayesRule`](AllOfStatistics/Ch12_DecisionTheory.lean#L1982)
- **Caveat:** (1) Standalone `IsPosteriorRiskMinimizer` compares raw Bochner `posteriorExpectedLoss` values without an `Integrable` guard (downstream Bayes-rule theorems explicitly assume `hf_int`); (2) converse `ae_isPosteriorRiskMinimizer_of_isBayesRule` assumes an existing pointwise minimizer `f_star`.

#### Ref 13.8

- **Topic:** Properties of least-squares estimators in simple linear regression (Theorem 13.8)
- **Lean Declarations:** [`slr_ols_condMean_and_condCov`](AllOfStatistics/Ch13_Regression.lean#L3654)
- **Caveat:** Wave 6A Part 2 polish note on PR #24: `slr_ols_condMean_and_condCov` takes `(hx_pos : ∀ ω, 0 < slrSxx (X ω))` pointwise rather than `∀ᵐ ω ∂μ, 0 < slrSxx (X ω)`, whereas its conclusions are `=ᵐ[μ]`.

#### Ref 13.18

- **Topic:** AIC parametric KL predictive accuracy & Gaussian $C_p$ equivalence (Theorem 13.18)
- **Lean Declarations:** [`aic_asymptotically_unbiased_of_hessian_lipschitz`](AllOfStatistics/Ch13_Regression.lean#L5791), [`aic_klDiv_asymptotically_unbiased`](AllOfStatistics/Ch13_Regression.lean#L5917)
- **Caveat:** Wave 6A Part 2 polish note on PR #24: unlike `aic_klDiv_asymptotically_unbiased` (which explicitly takes `hlog_hat_int`), `aic_asymptotically_unbiased_of_hessian_lipschitz` proves log-density integrability only inside `Metric.ball θ₀ r_ball` rather than taking global integrability at `θ_hat n ω` outside the ball.

#### Ref 15.3

- **Topic:** $2 \times 2$ Likelihood ratio test for independence ($G^2 \rightsquigarrow \chi^2_1$) (Theorem 15.3)
- **Lean Declarations:** [`lrtStatistic`](AllOfStatistics/Ch15_ContingencyTables.lean#L235), [`lrtStatistic_asymptotically_chiSq`](AllOfStatistics/Ch15_ContingencyTables.lean#L1537)
- **Caveat:** (1) Omits explicit $2 \times 2$ level-$\alpha$ rejection rule $T > \chi^2_{1,\alpha}$ and multinomial LRT derivation; (2) uses fixed `(Ω, μ)` one-hot draws (`15.9`'s `lrtStatistic_IJ_asymptotically_chiSq_of_hasLaw` covers `HasLaw (multinomialMeasure n p)` on general finite `I × J`, and is omitted from [`docs/index.json`](docs/index.json) under `15.3`); (3) docstring at [`Ch15_ContingencyTables.lean#L1533`](AllOfStatistics/Ch15_ContingencyTables.lean#L1533) cites `15.4` instead of `15.3`.

#### Ref 15.4

- **Topic:** Pearson's $\chi^2$ test for independence in $2 \times 2$ tables (Theorem 15.4)
- **Lean Declarations:** [`pearsonChiSq`](AllOfStatistics/Ch15_ContingencyTables.lean#L229), [`pearsonChiSq_asymptotically_chiSq`](AllOfStatistics/Ch15_ContingencyTables.lean#L1215)
- **Caveat:** (1) Omits explicit $2 \times 2$ $\chi^2_{1,\alpha}$ test and asymptotic size $\to \alpha$ theorem; (2) uses fixed `(Ω, μ)` one-hot draws (`pearsonChiSq_IJ_asymptotically_chiSq_of_hasLaw` exists in `15.9`); (3) docstring at [`Ch15_ContingencyTables.lean#L1211`](AllOfStatistics/Ch15_ContingencyTables.lean#L1211) cites `15.3` instead of `15.4`.

#### Ref 19.13

- **Topic:** Deviance of a log-linear submodel (Definition 19.13)
- **Lean Declarations:** [`InLogLinearModel`](AllOfStatistics/Ch19_LogLinearModels.lean#L652), [`submodelLogLik`](AllOfStatistics/Ch19_LogLinearModels.lean#L874), [`deviance`](AllOfStatistics/Ch19_LogLinearModels.lean#L881), [`deviance_nonneg`](AllOfStatistics/Ch19_LogLinearModels.lean#L896), [`IsSubmodelMLE`](AllOfStatistics/Ch19_LogLinearModels.lean#L1023), [`deviance_eq_two_sum_log_ratio`](AllOfStatistics/Ch19_LogLinearModels.lean#L1032)
- **Caveat:** Leaving `∅ ∉ M` on $\ge 2$ cells makes `InLogLinearModel` empty (`submodelLogLik` falls back to `sSup ∅ = 0`, guarded by `∅ ∈ M` in `deviance_nonneg`), and [`IsSubmodelMLE`](AllOfStatistics/Ch19_LogLinearModels.lean#L1023) requires strictly positive `∀ x, 0 < qHat x`, excluding boundary MLEs with zero cell counts.

#### Ref 20.9

- **Topic:** Confidence band / envelope for density estimation (Definition 20.9)
- **Lean Declarations:** [`IsDensityConfidenceBand`](AllOfStatistics/Ch20_Nonparametric.lean#L1688), [`HasAsymptoticDensityConfidenceBand`](AllOfStatistics/Ch20_Nonparametric.lean#L1699), [`histConfidenceHalfWidth`](AllOfStatistics/Ch20_Nonparametric.lean#L1708), [`histBandLower`](AllOfStatistics/Ch20_Nonparametric.lean#L1713), [`histBandUpper`](AllOfStatistics/Ch20_Nonparametric.lean#L1718)
- **Caveat:** [`HasAsymptoticDensityConfidenceBand`](AllOfStatistics/Ch20_Nonparametric.lean#L1699) fixes a single `(Ω, P)` and static `f : ℝ → ℝ` (so growing-bin surrogates use separate statements); [`docs/index.json`](docs/index.json) also bundles Theorem 20.10's histogram band constructors under `20.9`.

#### Ref 21.8

- **Topic:** Series regression estimators & asymptotic Normality (Theorem 21.8)
- **Lean Declarations:** [`IsDiscreteOrthonormalOn`](AllOfStatistics/Ch21_OrthogonalFunctions.lean#L1742), [`seriesReg_coeff_mean_var_cov`](AllOfStatistics/Ch21_OrthogonalFunctions.lean#L1784), [`seriesReg_fixedDesign_multivariate_clt`](AllOfStatistics/Ch21_OrthogonalFunctions.lean#L2946)
- **Caveat:** Index metadata only — [`docs/index.json`](docs/index.json) under `21.8` omits `seriesReg_coeff_mean_var_cov` and `seriesReg_fixedDesign_multivariate_clt`, both already proved in [`Ch21_OrthogonalFunctions.lean`](AllOfStatistics/Ch21_OrthogonalFunctions.lean).

#### Ref 22.10

- **Topic:** Fisher's linear discriminant direction $w = S_W^{-1}(\bar X_0 - \bar X_1)$ (Theorem 22.10)
- **Lean Declarations:** [`binaryLdaLinear`](AllOfStatistics/Ch22_Classification.lean#L869), [`fisherRayleighQuotient`](AllOfStatistics/Ch22_Classification.lean#L883), [`fisher_lda_maximizer`](AllOfStatistics/Ch22_Classification.lean#L891)
- **Caveat:** Takes abstract `(S_W, δ)` without empirical scatter $S_W = S_0 + S_1$, proves `≤` optimality without equality-case uniqueness up to nonzero scalar multiples, and groups `binaryLdaLinear` (eq. 22.9) under `22.10` in [`docs/index.json`](docs/index.json).

#### Ref 22.29

- **Topic:** Dual SVM formulation & support vectors (Theorem 22.29)
- **Lean Declarations:** [`svmDualObj`](AllOfStatistics/Ch22_Classification.lean#L3940), [`svm_weak_duality`](AllOfStatistics/Ch22_Classification.lean#L3964), [`svm_kkt_dual_optimal`](AllOfStatistics/Ch22_Classification.lean#L3996), [`exists_svm_kkt_multipliers`](AllOfStatistics/Ch22_Classification.lean#L4038), [`svm_strong_duality`](AllOfStatistics/Ch22_Classification.lean#L4238), [`svm_support_vector_bias`](AllOfStatistics/Ch22_Classification.lean#L4262), [`svm_dual_classifier_eq`](AllOfStatistics/Ch22_Classification.lean#L4299)
- **Caveat:** *(Actively closing in open [PR #29](https://github.com/pwelliott/all-of-statistics-lean/pull/29))* `svm_strong_duality` proves existence of *some* optimal primal/dual pair `(w*, b*, α*)`, without proving that *every* dual maximizer `α̂` recovers `w*` and vanishes off support vectors when support vectors are linearly dependent.

#### Ref §24.3

- **Topic:** Importance sampling estimator & unbiasedness (Section 24.3)
- **Lean Declarations:** [`importanceWeight`](AllOfStatistics/Ch24_Simulation.lean#L148), [`importanceEstimate`](AllOfStatistics/Ch24_Simulation.lean#L153), [`importanceSampling_integral_eq`](AllOfStatistics/Ch24_Simulation.lean#L160), [`importanceSampling_unbiased`](AllOfStatistics/Ch24_Simulation.lean#L177)
- **Caveat:** Proves unbiasedness, omitting LLN consistency and variance / second-moment identities (unlike `§24.2`); [`docs/index.json`](docs/index.json) omits `importanceEstimate` and references a variance lower bound belonging to `24.5`.

---

### Documented Conventions & Minor Residual Notes

- **Ref 20.15** ([`Ch20_Nonparametric.lean`](AllOfStatistics/Ch20_Nonparametric.lean)): [PR #20](https://github.com/pwelliott/all-of-statistics-lean/pull/20) closed the Moderate caveat by defining [`kernelSelfConv`](AllOfStatistics/Ch20_Nonparametric.lean#L7266) and proving [`kdeCV_eq_double_sum`](AllOfStatistics/Ch20_Nonparametric.lean#L7273) alongside [`kdeCV_unbiased`](AllOfStatistics/Ch20_Nonparametric.lean#L2987); only Wasserman's approximate $K^* = K^{(2)} - 2K$ form (replacing $n(n-1)$ by $n^2$ plus $2K(0)/(nh)$) and Gaussian-kernel $\phi_{0,2}$ specialization are omitted as minor algebraic corollaries.
- **Ref 23.35** ([`Ch23_StochasticProcesses.lean`](AllOfStatistics/Ch23_StochasticProcesses.lean)): [PR #19](https://github.com/pwelliott/all-of-statistics-lean/pull/19) added strictly positive rate (`0 < r`) versions (`homogeneous_poisson_process_of_exp_sojourn_pos`, `occurrence_times_and_gaps_identDistrib_pos`) and documented that Mathlib/Tau Ceti's `gammaMeasure n r` uses the **shape-rate** parameterization $(n, \lambda)$ corresponding to Wasserman's **shape-scale** $\mathrm{Gamma}(n, 1/\lambda)$ (`arrival_mean_var_gamma`).

---

## Section 3: Resolved Historical Wave 2 `FIDELITY.md` Register (30 / 30 Closed on `main`)

Every item originally flagged in the Wave 2 strict-fidelity audit ([PR #4](https://github.com/pwelliott/all-of-statistics-lean/pull/4), `30` total including **`7` Major**) has been closed and merged into `main`. Where Wave 6A Parts 1–2 identified a residual follow-up note (`12.7` Minor, `§24.4` Moderate), it is cross-referenced to [Section 2](#section-2-remaining-open-audited-caveats-on-main-26-items-1-major-11-moderate-14-minor).

| Ref | Original Severity | Closing PR(s) | Module | Verified Closing Declarations on `main` |
| --- | :---: | :---: | --- | --- |
| 2.43 | Moderate | [PR #9](https://github.com/pwelliott/all-of-statistics-lean/pull/9) | [`Ch14_Multivariate.lean`](AllOfStatistics/Ch14_Multivariate.lean) | `mvn_eq_add_sqrt_stdGaussian`, `mvn_whitening`, `mvn_mahalanobis_chiSquared` |
| 2.44 | Pre-existing | [PR #9](https://github.com/pwelliott/all-of-statistics-lean/pull/9) | [`Ch14_Multivariate.lean`](AllOfStatistics/Ch14_Multivariate.lean) | `mvn_affine`, `mvn_linear`, `mvn_marginal_coord`, `mvn_indep_block_iff`, `mvn_condDistrib`, `mvn_condDistrib_of_posDef` |
| 6.12 | Minor | [PR #9](https://github.com/pwelliott/all-of-statistics-lean/pull/9) | [`Ch06_Models.lean`](AllOfStatistics/Ch06_Models.lean) | `IsAsymptoticallyNormal`, `IsAsymptoticallyNormalIndexed`, `isAsymptoticallyNormal_iff_indexed` |
| 6.16 | Minor | [PR #9](https://github.com/pwelliott/all-of-statistics-lean/pull/9), [PR #28](https://github.com/pwelliott/all-of-statistics-lean/pull/28) | [`Ch06_Models.lean`](AllOfStatistics/Ch06_Models.lean) | `normalConfidenceInterval_asymptotic_coverage_indexed`, `isAsymptoticallyNormalIndexed_of_slutsky`, `normalConfidenceInterval_asymptotic_coverage_of_eventually_pos_indexed`, `normalConfidenceInterval_asymptotic_coverage_of_slutsky_indexed`, `hasAsymptoticCoverage_normalConfidenceInterval_of_slutsky` |
| 10.1 | Minor | [PR #18](https://github.com/pwelliott/all-of-statistics-lean/pull/18) | [`Ch10_Testing.lean`](AllOfStatistics/Ch10_Testing.lean) | `IsStatisticalTest`, `testPower`, `HasTestLevel`, `testSize`, `hasTestLevel_iff_testSize_le` |
| 10.4 | Minor | [PR #18](https://github.com/pwelliott/all-of-statistics-lean/pull/18) | [`Ch10_Testing.lean`](AllOfStatistics/Ch10_Testing.lean) | `waldTest_asymptotic_size`, `waldTest_asymptotic_size_indexed`, `waldTest_asymptotic_size_of_slutsky`, `waldTest_asymptotic_size_indexed_of_slutsky` |
| 10.6 | Moderate | [PR #18](https://github.com/pwelliott/all-of-statistics-lean/pull/18), [PR #28](https://github.com/pwelliott/all-of-statistics-lean/pull/28) | [`Ch10_Testing.lean`](AllOfStatistics/Ch10_Testing.lean) | `waldTest_exact_normal_power`, `waldTest_asymptotic_power_local`, `waldTest_consistent`, `waldTest_asymptotic_power_local_indexed`, `waldTest_asymptotic_power_local_indexed_of_slutsky`, `waldTest_consistent_indexed`, `waldTest_consistent_indexed_of_slutsky` |
| 10.11 | **Major** | [PR #18](https://github.com/pwelliott/all-of-statistics-lean/pull/18) | [`Ch10_Testing.lean`](AllOfStatistics/Ch10_Testing.lean) | `IsValidPValue`, `IsNestedRejectionRegions`, `pValueFromNested`, `isValidPValue_pValueFromNested`, `isValidPValue_iff_exists_nested` |
| 10.12 | Pre-existing | [PR #18](https://github.com/pwelliott/all-of-statistics-lean/pull/18) | [`Ch10_Testing.lean`](AllOfStatistics/Ch10_Testing.lean) | `hasTestLevel_of_isValidPValue`, `tailSupPValue`, `isValidPValue_tailSupPValue`, `pValueFromNested_ge_threshold_eq_tailSup` |
| 10.13 | Minor | [PR #18](https://github.com/pwelliott/all-of-statistics-lean/pull/18) | [`Ch10_Testing.lean`](AllOfStatistics/Ch10_Testing.lean) | `waldPValue`, `waldPValue_eq_tail_prob`, `waldPValue_le_iff`, `waldPValue_eq_pValueFromNested` |
| 10.26 | Moderate | [PR #18](https://github.com/pwelliott/all-of-statistics-lean/pull/18) | [`Ch10_Testing.lean`](AllOfStatistics/Ch10_Testing.lean) | `benjamini_hochberg_card_eq`, `benjamini_hochberg_fdr_control`, `harmonicSum`, `benjamini_yekutieli_fdr_control` |
| 12.1 | Minor | [PR #18](https://github.com/pwelliott/all-of-statistics-lean/pull/18) | [`Ch12_DecisionTheory.lean`](AllOfStatistics/Ch12_DecisionTheory.lean) | `frequentistRisk`, `frequentistRisk_sq_eq_mse`, `frequentistRisk_sq_eq_bias_sq_add_variance`, `Ch06.mse_eq_tauceti_risk` |
| 12.7 | **Major** | [PR #18](https://github.com/pwelliott/all-of-statistics-lean/pull/18) | [`Ch12_DecisionTheory.lean`](AllOfStatistics/Ch12_DecisionTheory.lean) | `posteriorExpectedLoss`, `IsPosteriorRiskMinimizer`, `isBayesRule_of_isArgminEstimator`, `bayesRisk_eq_integral_posteriorExpectedLoss`, `isBayesRule_of_isPosteriorRiskMinimizer`, `ae_isPosteriorRiskMinimizer_of_isBayesRule` *(residual Minor note in [Ref 12.7](#ref-127))* |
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
| §24.4 | Moderate | [PR #10](https://github.com/pwelliott/all-of-statistics-lean/pull/10) | [`Ch24_Simulation.lean`](AllOfStatistics/Ch24_Simulation.lean) | `mhDensityAcceptance`, `mhDensityProposalKernel`, `mhDensityKernel`, `mhDensityKernel_isMarkov`, `mhDensityKernel_isReversible`, `mhDensityKernel_invariant`, `mh_ergodic_convergence` *(residual Moderate scope note in [Ref §24.4](#ref-244))* |

*Note: PRs #9 and #10 were Lean-only merges whose `docs/index.json` entries were synced in [PR #17](https://github.com/pwelliott/all-of-statistics-lean/pull/17).*

---

## Section 4: Resolved Wave 1, 3, 4, 5 & 6 Audited Closures on `main`

The items below were closed across Waves 3–6 and merged onto `main` (`5b40c7c`), including PR #25 (`933f800`), PR #27 (`5b40c7c`, Wave 6G Part I closures), and PR #28 (`89a6edb`, Wave 6C Part 9 closures). Items with a residual Section 2 note (such as `13.8`, `13.18`, `20.4`, `20.16`, `20.21`, `22.28`, `22.29`) are explicitly cross-referenced below.

| Ref | Wave / Target | Prior Severity | Closing PR(s) | Module | Verified Closing Declarations on `main` |
| --- | :---: | :---: | :---: | --- | --- |
| 1.9 | Wave 1 / 6A | Minor | [PR #27](https://github.com/pwelliott/all-of-statistics-lean/pull/27) | [`Ch01_Probability.lean`](AllOfStatistics/Ch01_Probability.lean) | `indepSet_iff_prob_inter_eq_mul`, `iIndepSet_iff_prob_biInter_eq_prod`, `prob_biInter_eq_prod_of_iIndepSet` |
| 1.12 | Wave 1 / 6A | Minor | [PR #27](https://github.com/pwelliott/all-of-statistics-lean/pull/27) | [`Ch01_Probability.lean`](AllOfStatistics/Ch01_Probability.lean) | `prob_cond_eq_div`, `prob_cond_real_eq_div` |
| 2.9 | Wave 1 / 6A | **Major** | [PR #27](https://github.com/pwelliott/all-of-statistics-lean/pull/27) | [`Ch02_RandomVariables.lean`](AllOfStatistics/Ch02_RandomVariables.lean) | `IsDiscreteRV`, `hasSum_pmf_of_isDiscreteRV`, `tsum_pmf_of_isDiscreteRV`, `not_isDiscreteRV_of_noAtoms` |
| 2.15 | Wave 1 / 6A | Minor | [PR #27](https://github.com/pwelliott/all-of-statistics-lean/pull/27) | [`Ch02_RandomVariables.lean`](AllOfStatistics/Ch02_RandomVariables.lean) | `prob_Ioo_eq_cdf_sub_of_continuous_cdf`, `prob_Ico_eq_cdf_sub_of_continuous_cdf`, `prob_Icc_eq_cdf_sub_of_continuous_cdf`, `prob_intervals_eq_cdf_sub_of_continuous_cdf` |
| 3.13 | Wave 1 / 6A | Minor | [PR #27](https://github.com/pwelliott/all-of-statistics-lean/pull/27) | [`Ch03_Expectation.lean`](AllOfStatistics/Ch03_Expectation.lean) | `expectation_finset_prod_of_iIndepFun`, `expectation_prod_of_iIndepFun` |
| 3.21 | Wave 1 / 6A | Minor | [PR #27](https://github.com/pwelliott/all-of-statistics-lean/pull/27) | [`Ch14_Multivariate.lean`](AllOfStatistics/Ch14_Multivariate.lean) | `expectation_dotProduct_add_rv`, `variance_dotProduct_add_rv`, `expectation_affine_rv`, `covMatrix_affine_rv` |
| 3.31 | Wave 1 / 6A | Minor | [PR #27](https://github.com/pwelliott/all-of-statistics-lean/pull/27) | [`Ch03_Expectation.lean`](AllOfStatistics/Ch03_Expectation.lean) | `mgf_finset_sum_of_iIndepFun`, `mgf_finset_sum_of_identDistrib` |
| 4.5 | Wave 1 / 6A | Minor | [PR #27](https://github.com/pwelliott/all-of-statistics-lean/pull/27) | [`Ch04_Inequalities.lean`](AllOfStatistics/Ch04_Inequalities.lean) | `hoeffding_inequality_bernoulli`, `hoeffding_confidence_interval`, `hoeffding_confidence_interval_bernoulli` |
| 4.9 | Wave 1 / 6A | Moderate | [PR #27](https://github.com/pwelliott/all-of-statistics-lean/pull/27) | [`Ch04_Inequalities.lean`](AllOfStatistics/Ch04_Inequalities.lean) | `jensen_inequality_concave`, `jensen_inequality_real`, `jensen_inequality_concave_real`, `expectation_log_le_log_expectation`, `inv_expectation_le_expectation_inv` |
| 5.1 | Wave 1 / 6A | Minor | [PR #27](https://github.com/pwelliott/all-of-statistics-lean/pull/27) | [`Ch05_Convergence.lean`](AllOfStatistics/Ch05_Convergence.lean) | `TendstoInDistIndexed`, `tendstoInDistIndexed_iff_tendsto_cdf`, `tendstoInDist_iff_tendsto_cdf`, `tendstoInDistIndexed_iff_tendsto_cdf_of_noAtoms` |
| 5.15 | Wave 1 / 6A | Minor | [PR #27](https://github.com/pwelliott/all-of-statistics-lean/pull/27) | [`Ch05_Convergence.lean`](AllOfStatistics/Ch05_Convergence.lean) | `delta_method_multivariateGaussian_real`, `delta_method_multivariateGaussian` |
| 7.5 | Wave 4 / 6A | Pre-existing / Minor | [PR #23](https://github.com/pwelliott/all-of-statistics-lean/pull/23), [PR #28](https://github.com/pwelliott/all-of-statistics-lean/pull/28) | [`Ch07_EmpiricalCDF.lean`](AllOfStatistics/Ch07_EmpiricalCDF.lean) | `dkw_massart_finite`, `dkw_massart`, `dkw_one_sided_upper_finite`, `dkw_one_sided_lower_finite`, `dkw_massart_confidence_band` |
| 8.3 | Wave 4 | Pre-existing | [PR #21](https://github.com/pwelliott/all-of-statistics-lean/pull/21) | [`Ch08_Bootstrap.lean`](AllOfStatistics/Ch08_Bootstrap.lean) | `pivotalBootstrapCI`, `bootstrap_sampleMean_kolmogorov_tendsto_zero_ae`, `pivotalBootstrapCI_sampleMean_asymptotic_coverage`, `bootstrap_smooth_sampleMean_kolmogorov_tendsto_zero_ae`, `pivotalBootstrapCI_smooth_sampleMean_asymptotic_coverage`, `hasAsymptoticCoverage_pivotalBootstrapCI_sampleMean` |
| 9.6 | Wave 4 | Pre-existing | [PR #16](https://github.com/pwelliott/all-of-statistics-lean/pull/16) | [`Ch09_Parametric.lean`](AllOfStatistics/Ch09_Parametric.lean) | `methodOfMoments_weakly_consistent`, `methodOfMoments_asymptotically_normal`, `methodOfMoments_asymptotically_normal_of_jacobian`, `methodOfMoments_exists_consistent_and_asymptotically_normal` |
| 9.13 | Wave 4 | Moderate | [PR #16](https://github.com/pwelliott/all-of-statistics-lean/pull/16) | [`Ch09_Parametric.lean`](AllOfStatistics/Ch09_Parametric.lean) | `mle_weakly_consistent_klDiv`, `uniform_lln_of_compact`, `mle_weakly_consistent_of_compact`, `mle_weakly_consistent_of_compactSpace` |
| 9.14 | Wave 4 | Minor | [PR #16](https://github.com/pwelliott/all-of-statistics-lean/pull/16) | [`Ch09_Parametric.lean`](AllOfStatistics/Ch09_Parametric.lean) | `isMLE_comp_of_equiv`, `profileLikelihood`, `isMLE_profileLikelihood_on_range`, `isMLE_profileLikelihood_of_surjective`, `isMLE_profileLikelihood_of_nonneg` |
| 9.18 | Wave 4 | Moderate | [PR #16](https://github.com/pwelliott/all-of-statistics-lean/pull/16) | [`Ch09_Parametric.lean`](AllOfStatistics/Ch09_Parametric.lean) | `sampleScore_eq_zero_of_isMLE`, `uniform_hessian_tendstoInMeasure_of_lipschitz`, `uniform_hessian_tendstoInMeasure_of_third_deriv`, `mle_asymptotically_normal_of_third_deriv`, `mle_studentized_of_continuousAt_fisherInfo` |
| 9.19 | Wave 4 | Minor | [PR #16](https://github.com/pwelliott/all-of-statistics-lean/pull/16) | [`Ch09_Parametric.lean`](AllOfStatistics/Ch09_Parametric.lean) | `normalConfidenceInterval_asymptotic_coverage_of_eventually_pos_indexed`, `mle_studentized_asymptotically_normal_indexed`, `mle_asymptotic_ci_coverage_indexed`, `mle_asymptotic_ci_coverage_plugin`, `hasAsymptoticCoverage_mle_ci_indexed_plugin` |
| 9.23 | Wave 4 / 6A | Pre-existing / Minor | [PR #23](https://github.com/pwelliott/all-of-statistics-lean/pull/23), [PR #28](https://github.com/pwelliott/all-of-statistics-lean/pull/28) | [`Ch09_Parametric.lean`](AllOfStatistics/Ch09_Parametric.lean) | `SmoothRegularModelOn`, `van_trees_inequality_iid`, `hajek_leCam_local_asymptotic_minimax`, `are_le_one_of_regular_estimator`, `leCam_superefficiency_ae`, `hajek_convolution_second_moment_le_real` |
| 9.24 | Wave 4 | Moderate | [PR #16](https://github.com/pwelliott/all-of-statistics-lean/pull/16) | [`Ch09_Parametric.lean`](AllOfStatistics/Ch09_Parametric.lean) | `mle_delta_method`, `mleDeltaStdErr`, `mle_delta_method_studentized`, `mle_delta_method_ci_coverage`, `mle_delta_method_ci_coverage_plugin` |
| 9.27 | Wave 4 | Pre-existing | [PR #16](https://github.com/pwelliott/all-of-statistics-lean/pull/16) | [`Ch09_Parametric.lean`](AllOfStatistics/Ch09_Parametric.lean) | `vecScore_eq_zero_of_isMLE`, `mle_multiparameter_asymptotically_normal_of_hessian_lipschitz`, `mle_multiparameter_asymptotically_normal_of_isMLE_and_third_deriv`, `mleMarginalStdErr`, `mle_multiparameter_marginal_studentized`, `mle_multiparameter_marginal_ci_coverage` |
| 9.28 | Wave 4 | Moderate | [PR #16](https://github.com/pwelliott/all-of-statistics-lean/pull/16) | [`Ch09_Parametric.lean`](AllOfStatistics/Ch09_Parametric.lean) | `mleMultiparameterDeltaStdErr`, `mle_multiparameter_delta_method_studentized`, `mle_multiparameter_delta_method_ci_coverage`, `mle_multiparameter_delta_method_fisherInfo_ci_coverage` |
| 9.32 | Wave 4 | Minor | [PR #16](https://github.com/pwelliott/all-of-statistics-lean/pull/16) | [`Ch09_Parametric.lean`](AllOfStatistics/Ch09_Parametric.lean) | `IsSufficientStatistic`, `LikelihoodEquiv`, `RefinesLikelihoodPartition`, `refinesLikelihoodPartition_of_factorization`, `isSufficientStatistic_iff_refinesLikelihoodPartition_of_countable` |
| 9.35 | Wave 4 / 6A | Pre-existing / Minor | [PR #16](https://github.com/pwelliott/all-of-statistics-lean/pull/16), [PR #28](https://github.com/pwelliott/all-of-statistics-lean/pull/28) | [`Ch09_Parametric.lean`](AllOfStatistics/Ch09_Parametric.lean) | `IsMinimalSufficientStatistic`, `likelihoodRatio_isMinimalSufficient`, `isMinimalSufficientStatistic_of_likelihoodEquiv_of_countable`, `countableMixtureDensity`, `countableMixture_dominates_of_dense_continuous`, `likelihoodRatio_isMinimalSufficient_of_separable` |
| 9.36 | Wave 4 / 6A | Moderate | [PR #16](https://github.com/pwelliott/all-of-statistics-lean/pull/16), [PR #28](https://github.com/pwelliott/all-of-statistics-lean/pull/28) | [`Ch09_Parametric.lean`](AllOfStatistics/Ch09_Parametric.lean) | `IsLikelihoodPartition`, `minimalSufficient_likelihoodRatio`, `isMinimalSufficientStatistic_iff_likelihoodEquiv_of_countable`, `minimalSufficient_iff_likelihoodRatio_factorization`, `isMinimalSufficientStatistic_of_countable_subfamily_factor`, `minimalSufficient_iff_likelihoodRatio_of_separable`, `exists_countable_subfamily_minimalSufficient_of_separableSpace` |
| 9.42 | Wave 4 | Pre-existing | [PR #16](https://github.com/pwelliott/all-of-statistics-lean/pull/16) | [`Ch09_Parametric.lean`](AllOfStatistics/Ch09_Parametric.lean) | `raoBlackwellMap`, `raoBlackwellEstimator`, `rao_blackwell_of_condExp`, `rao_blackwell`, `rao_blackwell_general` |
| 10.17 | Wave 5B / 6A | Minor | [PR #28](https://github.com/pwelliott/all-of-statistics-lean/pull/28) | [`Ch10_Testing.lean`](AllOfStatistics/Ch10_Testing.lean) | `hasLaw_sum_multinomialMeasure_one_fintype`, `pearsonGoF_tendstoInDistribution_of_hasLaw`, `pearsonGoFTest_asymptotic_size_of_hasLaw` |
| 10.22 | Wave 5B | Pre-existing | [PR #22](https://github.com/pwelliott/all-of-statistics-lean/pull/22) | [`Ch10_Testing.lean`](AllOfStatistics/Ch10_Testing.lean) | `vecScore_starProjection_eq_zero_of_isConstrainedMLE`, `wilks_theorem_multiparameter_of_hessian_lipschitz`, `wilks_theorem_multiparameter_of_isMLE_and_third_deriv`, `wilks_lrt_test_asymptotic_size_of_hessian_lipschitz` |
| 10.24 | Wave 5B / 6A | Moderate | [PR #28](https://github.com/pwelliott/all-of-statistics-lean/pull/28) | [`Ch10_Testing.lean`](AllOfStatistics/Ch10_Testing.lean) | `bonferroni_fwer_control`, `bonferroni_fwer_control_subset` |
| 10.29 | Wave 5B / 6A | Minor | [PR #28](https://github.com/pwelliott/all-of-statistics-lean/pull/28) | [`Ch10_Testing.lean`](AllOfStatistics/Ch10_Testing.lean) | `pearsonGoF_composite_tendstoInDistribution_of_hasLaw`, `pearsonGoF_composite_test_asymptotic_size_of_hasLaw` |
| 11.5 | Wave 4 | Pre-existing | [PR #22](https://github.com/pwelliott/all-of-statistics-lean/pull/22) | [`Ch11_Bayes.lean`](AllOfStatistics/Ch11_Bayes.lean) | `laplace_bernstein_von_mises_local_tail`, `bayesPosteriorDensityMeasure`, `rescaled_bayesPosterior_eq`, `bernstein_von_mises_of_hessian_lipschitz_ae`, `bernstein_von_mises_of_third_deriv_ae` |
| 13.1 | Wave 3 / 6A | **Major** | [PR #24](https://github.com/pwelliott/all-of-statistics-lean/pull/24) | [`Ch13_Regression.lean`](AllOfStatistics/Ch13_Regression.lean) | `IsSimpleLinearRegression`, `IsSimpleLinearRegression.condExp_response`, `IsSimpleLinearRegression.unconditional_moments`, `IsSimpleLinearRegression.of_fixedDesign` |
| 13.7 | Wave 3 | Minor | [PR #24](https://github.com/pwelliott/all-of-statistics-lean/pull/24) | [`Ch13_Regression.lean`](AllOfStatistics/Ch13_Regression.lean) | `slr_ols_eq_mle_joint_unique`, `slrGaussianDensity`, `slrGaussianLogLik_eq_logLikelihoodSum`, `slr_ols_isMLE_gaussian` |
| 13.8 | Wave 3 | Minor | [PR #24](https://github.com/pwelliott/all-of-statistics-lean/pull/24) | [`Ch13_Regression.lean`](AllOfStatistics/Ch13_Regression.lean) | `slrBeta0StdErrHat`, `slrBeta1StdErrHat`, `slr_ols_covMatrix`, `slr_ols_condMean_and_condCov` *(residual Minor note in [Ref 13.8](#ref-138))* |
| 13.9 | Wave 3 | Pre-existing | [PR #15](https://github.com/pwelliott/all-of-statistics-lean/pull/15) | [`Ch13_Regression.lean`](AllOfStatistics/Ch13_Regression.lean) | `slr_ols_weakly_consistent_of_model`, `slr_beta1_asymptotically_normal`, `slr_beta0_asymptotically_normal`, `slr_sigmaSqHat_weakly_consistent`, `slr_beta1_ci_asymptotic_coverage`, `slr_beta0_ci_asymptotic_coverage` |
| 13.11 | Wave 3 | Pre-existing | [PR #15](https://github.com/pwelliott/all-of-statistics-lean/pull/15) | [`Ch13_Regression.lean`](AllOfStatistics/Ch13_Regression.lean) | `slrPredHat`, `slrPredStdErr`, `slrPredictionInterval`, `slr_prediction_interval_exact_coverage`, `slr_prediction_interval_asymptotic_coverage_of_model` |
| 13.13 | Wave 3 / 6A | Moderate | [PR #24](https://github.com/pwelliott/all-of-statistics-lean/pull/24) | [`Ch13_Regression.lean`](AllOfStatistics/Ch13_Regression.lean) | `hatMatrix`, `multipleRSS`, `multipleSigmaSqHat`, `multipleOLS_sigmaSqHat_unbiased`, `multipleOLS_hasLaw_multivariateGaussian`, `multipleOLS_asymptotically_normal` |
| 13.18 | Wave 3 / 6A | **Major** | [PR #24](https://github.com/pwelliott/all-of-statistics-lean/pull/24) | [`Ch13_Regression.lean`](AllOfStatistics/Ch13_Regression.lean) | `aicScore`, `expectedLogLik`, `expectedLogLik_sub_eq_klDiv`, `aic_optimism_tendstoInDistribution_chiSquared`, `aic_asymptotically_unbiased_of_hessian_lipschitz`, `aic_klDiv_asymptotically_unbiased`, `gaussianLinearModelAIC`, `gaussianLinearModelAIC_eq_sub_cp`, `gaussianLinearModelAIC_unbiased_kl_predictive` *(residual Minor note in [Ref 13.18](#ref-1318))* |
| 15.9 | Wave 3 | Pre-existing | [PR #15](https://github.com/pwelliott/all-of-statistics-lean/pull/15) | [`Ch15_ContingencyTables.lean`](AllOfStatistics/Ch15_ContingencyTables.lean) | `indepLogLinearSubspace`, `finrank_indepLogLinearSubspace`, `pearsonChiSq_IJ_asymptotically_chiSq`, `lrtStatistic_IJ_asymptotically_chiSq`, `pearsonChiSq_IJ_asymptotically_chiSq_of_hasLaw`, `lrtStatistic_IJ_asymptotically_chiSq_of_hasLaw` |
| 15.12 | Wave 3 | Moderate | [PR #25](https://github.com/pwelliott/all-of-statistics-lean/pull/25) | [`Ch15_ContingencyTables.lean`](AllOfStatistics/Ch15_ContingencyTables.lean) | `kolmogorovCDF`, `brownianBridgeSup`, `ksTwoSampleScaled`, `ksOneSampleScaled`, `empiricalBridgePath`, `ksTwoSampleScaled_equal_tendsto_kolmogorovCDF`, `empiricalBridgePath_tendstoInDistribution_brownianBridge`, `brownianBridgeSup_cdf_eq_kolmogorovCDF`, `continuous_kolmogorovCDF`, `ksTwoSampleScaled_tendstoInDistribution_brownianBridgeSup`, `ksTwoSampleScaled_tendsto_kolmogorovCDF`, `ksTwoSampleScaled_seq_tendsto_kolmogorovCDF`, `ksTwoSample_asymptotic_tail`, `ksTwoSample_asymptotic_level`, `ksOneSampleScaled_tendstoInDistribution_brownianBridgeSup`, `ksOneSampleScaled_tendsto_kolmogorovCDF` |
| 16.3 | Wave 3 | Moderate | [PR #10](https://github.com/pwelliott/all-of-statistics-lean/pull/10) | [`Ch16_CausalInference.lean`](AllOfStatistics/Ch16_CausalInference.lean) | `ate_eq_condMeanDiff_of_indep`, `diffInMeansEst`, `diffInMeansEst_tendsto_ae`, `diffInMeansEst_weakly_consistent` |
| 16.4 | Wave 3 | **Major** | [PR #10](https://github.com/pwelliott/all-of-statistics-lean/pull/10) | [`Ch16_CausalInference.lean`](AllOfStatistics/Ch16_CausalInference.lean) | `causalRegression`, `obsOutcomeGen`, `obsRegressionAtom`, `randomization_causalRegression_eq_condExp`, `randomization_causalRegression_eq_atom`, `causalRegression_ne_obsRegression_without_randomization` |
| 16.6 | Wave 3 / 6A | Moderate | [PR #10](https://github.com/pwelliott/all-of-statistics-lean/pull/10), [PR #28](https://github.com/pwelliott/all-of-statistics-lean/pull/28) | [`Ch16_CausalInference.lean`](AllOfStatistics/Ch16_CausalInference.lean) | `backdoor_adjustment_general`, `backdoorPlugInEst`, `backdoor_plugIn_consistent`, `backdoor_plugIn_consistent_of_uniform`, `condCausalRegression`, `stronglyMeasurable_condCausalRegression`, `setIntegral_obsOutcome_eq_condCausalRegression`, `condExp_obsOutcome_eq_condCausalRegression`, `backdoor_adjustment_continuous`, `backdoor_adjustment_continuous_of_condExp`, `backdoor_adjustment_continuous_of_pos_density`, `backdoor_adjustment_continuous_everywhere` |
| §16.4 | Wave 3 | Minor | [PR #10](https://github.com/pwelliott/all-of-statistics-lean/pull/10) | [`Ch16_CausalInference.lean`](AllOfStatistics/Ch16_CausalInference.lean) | `aipw_double_robustness_bridge`, `aipw_causal_mean_eq`, `aipw_ate_double_robustness`, `simpsons_paradox` |
| 18.1 | Wave 3 | Moderate | [PR #13](https://github.com/pwelliott/all-of-statistics-lean/pull/13) | [`Ch18_UndirectedGraphs.lean`](AllOfStatistics/Ch18_UndirectedGraphs.lean) | `DensityIsPairwiseMarkov`, `DensityIsGlobalMarkov`, `DensityIsPairwiseMarkov.isGlobalMarkov_of_pos`, `densityCondIndep_imp_condIndepFun` |
| 18.3 | Wave 3 | Moderate | [PR #13](https://github.com/pwelliott/all-of-statistics-lean/pull/13) | [`Ch18_UndirectedGraphs.lean`](AllOfStatistics/Ch18_UndirectedGraphs.lean) | `pairwiseMarkov_iff_globalMarkov_of_pos`, `localMarkov_iff_globalMarkov_of_pos`, `densityPairwiseMarkov_iff_globalMarkov_of_pos`, `densityLocalMarkov_iff_globalMarkov_of_pos` |
| §18.3 | Wave 3 | Moderate | [PR #13](https://github.com/pwelliott/all-of-statistics-lean/pull/13) | [`Ch18_UndirectedGraphs.lean`](AllOfStatistics/Ch18_UndirectedGraphs.lean) | `hammersley_clifford`, `MeasurableGibbsFactorizes`, `density_hammersley_clifford`, `density_gibbsFactorizes_iff_globalMarkov_of_pos`, `ggm_gibbsFactorizes_and_globalMarkov` |
| 19.14 | Wave 3 | Pre-existing | [PR #15](https://github.com/pwelliott/all-of-statistics-lean/pull/15) | [`Ch19_LogLinearModels.lean`](AllOfStatistics/Ch19_LogLinearModels.lean) | `birch_orthogonality_of_submodel_mle`, `submodel_mle_exists_of_pos`, `submodel_mle_consistent_of_pos`, `finrank_orth_whitenedModelSpace`, `deviance_submodel_tendstoInDistribution`, `hierarchical_deviance_tendstoInDistribution` |
| 20.4 | Wave 4 | Pre-existing | [PR #20](https://github.com/pwelliott/all-of-statistics-lean/pull/20) | [`Ch20_Nonparametric.lean`](AllOfStatistics/Ch20_Nonparametric.lean) | `histogram_asymp_bias_of_lipschitz_deriv`, `histogram_variance_sub_inv_le`, `histogram_mise_expansion`, `histogram_mise_asymptotic`, `histogram_mise_optimal_rate` *(residual $C^{1,1}$ note in [Ref 20.4](#ref-204))* |
| 20.10 | Wave 4 | Pre-existing | [PR #20](https://github.com/pwelliott/all-of-statistics-lean/pull/20) | [`Ch20_Nonparametric.lean`](AllOfStatistics/Ch20_Nonparametric.lean) | `histTrueBandLower`, `histTrueBandUpper`, `histogram_confidence_band_growing_asymptotic`, `histogram_confidence_band_true_density_asymptotic`, `histogram_confidence_band_true_density_finite` |
| 20.14 | Wave 4 | Pre-existing | [PR #20](https://github.com/pwelliott/all-of-statistics-lean/pull/20) | [`Ch20_Nonparametric.lean`](AllOfStatistics/Ch20_Nonparametric.lean) | `kde_mise_decomp`, `kde_mise_optimal_bandwidth`, `kde_integrated_bias_sq_asymptotic`, `kde_mise_asymptotic`, `kde_mise_optimal_rate` |
| 20.15 | Wave 4 | Moderate | [PR #20](https://github.com/pwelliott/all-of-statistics-lean/pull/20) | [`Ch20_Nonparametric.lean`](AllOfStatistics/Ch20_Nonparametric.lean) | `kdeLOO`, `kdeCV`, `kernelSelfConv`, `kdeCV_unbiased`, `kdeCV_eq_double_sum` |
| 20.16 | Wave 4 | **Major** | [PR #20](https://github.com/pwelliott/all-of-statistics-lean/pull/20) | [`Ch20_Nonparametric.lean`](AllOfStatistics/Ch20_Nonparametric.lean) | `stone_oracle_ratio_bound`, `stone_cv_optimality`, `stone_kde_cv_optimality`, `stone_kde_cv_optimality_geometric_grid` *(residual finite-grid note in [Ref 20.16](#ref-2016))* |
| 20.21 | Wave 4 | Pre-existing | [PR #20](https://github.com/pwelliott/all-of-statistics-lean/pull/20) | [`Ch20_Nonparametric.lean`](AllOfStatistics/Ch20_Nonparametric.lean) | `nwQuantileGrid`, `nwAsympBiasCoeff`, `nwAsympMISE`, `nadarayaWatson_asymptotic_mse`, `nadarayaWatson_asymptotic_mise`, `nadarayaWatson_optimal_rate`, `nadarayaWatson_mise_eq_integral_mse` *(residual fixed-design note in [Ref 20.21](#ref-2021))* |
| 21.6 | Wave 4 | Pre-existing | [PR #21](https://github.com/pwelliott/all-of-statistics-lean/pull/21) | [`Ch21_OrthogonalFunctions.lean`](AllOfStatistics/Ch21_OrthogonalFunctions.lean) | `seriesDensity_coeff_vec_clt`, `seriesDensity_mahalanobis_tendsto_chiSquared`, `seriesDensity_simultaneous_asymptotic_band`, `seriesDensity_simultaneous_asymptotic_band_true`, `seriesDensity_simultaneous_asymptotic_band_plugin` |
| 21.8 | Wave 4 | Pre-existing | [PR #14](https://github.com/pwelliott/all-of-statistics-lean/pull/14) | [`Ch21_OrthogonalFunctions.lean`](AllOfStatistics/Ch21_OrthogonalFunctions.lean) | `IsDiscreteOrthonormalOn`, `seriesReg_coeff_fixedDesign_clt_of_lindeberg`, `seriesReg_coeff_fixedDesign_clt`, `seriesReg_coeff_fixedDesign_clt_of_orthonormal` *(residual index note in [Ref 21.8](#ref-218))* |
| 21.9 | Wave 4 | Pre-existing | [PR #14](https://github.com/pwelliott/all-of-statistics-lean/pull/14) | [`Ch21_OrthogonalFunctions.lean`](AllOfStatistics/Ch21_OrthogonalFunctions.lean) | `seriesReg_coeff_mean_var_cov`, `seriesReg_risk_formula`, `seriesReg_risk_formula_general`, `seriesReg_risk_formula_complete` |
| 21.11 | Wave 4 | Pre-existing | [PR #21](https://github.com/pwelliott/all-of-statistics-lean/pull/21) | [`Ch21_OrthogonalFunctions.lean`](AllOfStatistics/Ch21_OrthogonalFunctions.lean) | `seriesReg_gaussian_simultaneous_band`, `seriesReg_fixedDesign_l2_tendsto_chiSquared`, `seriesReg_simultaneous_asymptotic_band`, `seriesReg_simultaneous_asymptotic_band_studentized`, `seriesReg_simultaneous_asymptotic_band_true` |
| 21.13 | Wave 4 | Pre-existing | [PR #14](https://github.com/pwelliott/all-of-statistics-lean/pull/14) | [`Ch21_OrthogonalFunctions.lean`](AllOfStatistics/Ch21_OrthogonalFunctions.lean) | `haarHilbertBasis`, `orthonormal_haarBasisFun`, `haar_span_orthogonal_eq_bot`, `haar_dense_span`, `haar_parseval`, `haar_hasSum_expansion` |
| §21.2 | Wave 4 | Minor | [PR #21](https://github.com/pwelliott/all-of-statistics-lean/pull/21) | [`Ch21_OrthogonalFunctions.lean`](AllOfStatistics/Ch21_OrthogonalFunctions.lean) | `gaussSeqRisk_truncation`, `gaussSeqMinimax_ellipsoid_le`, `gaussSeqMinimax_sobolev_ellipsoid_le`, `gaussSeqMinimax_sobolev_rate_sampleSize` |
| 22.18 | Wave 4 | Moderate | [PR #25](https://github.com/pwelliott/all-of-statistics-lean/pull/25) | [`Ch22_Classification.lean`](AllOfStatistics/Ch22_Classification.lean) | `HasCountableSetApproximant`, `vc_symmetrization_outer`, `vc_inequality_setSystem_of_separable`, `vc_inequality_setSystem_countable`, `vc_inequality_setSystem_of_vcDim`, `vc_inequality_setSystem_iSup_of_separable`, `hasCountableSetApproximant_linearHalfspaces`, `linearHalfspaces_vc_inequality_setSystem` |
| 22.19 | Wave 4 | Moderate | [PR #25](https://github.com/pwelliott/all-of-statistics-lean/pull/25) | [`Ch22_Classification.lean`](AllOfStatistics/Ch22_Classification.lean) | `HasCountableSampleApproximant`, `vc_inequality_of_separable`, `vc_inequality_iSup_of_separable`, `vc_generalization_bound`, `vc_generalization_bound_of_separable`, `linearHalfspaceClassifiers`, `euclideanHalfspaceClassifiers`, `linearHalfspaceClassifiers_vc_generalization_bound`, `euclideanHalfspaceClassifiers_vc_generalization_bound` |
| 22.28 | Wave 4 | Pre-existing | [PR #14](https://github.com/pwelliott/all-of-statistics-lean/pull/14) | [`Ch22_Classification.lean`](AllOfStatistics/Ch22_Classification.lean) | `exists_maxMargin_minimizer`, `maxMargin_unique`, `maxMargin_bias_unique`, `exists_svm_kkt_multipliers`, `svm_strong_duality` *(open Major in [Ref 22.28](#ref-2228); closing in [PR #29](https://github.com/pwelliott/all-of-statistics-lean/pull/29))* |
| 22.29 | Wave 4 | Pre-existing | [PR #14](https://github.com/pwelliott/all-of-statistics-lean/pull/14) | [`Ch22_Classification.lean`](AllOfStatistics/Ch22_Classification.lean) | `svm_weak_duality`, `svm_kkt_dual_optimal`, `exists_svm_kkt_multipliers`, `svm_strong_duality`, `svm_support_vector_bias`, `svm_dual_classifier_eq` *(open Minor in [Ref 22.29](#ref-2229); closing in [PR #29](https://github.com/pwelliott/all-of-statistics-lean/pull/29))* |

---

## Section 5: Full-Book Audit Coverage Matrix (Waves 1–6)

| Wave | Modules Covered | Strict-Fidelity Audit Status | Outcome Summary |
| --- | --- | --- | --- |
| **Wave 1** | [`Foundations`](AllOfStatistics/Foundations/StochasticOrder.lean), `Ch01`–`Ch05` | Complete (PR #8 + Wave 6A Part 1 + PR #27) | All Part I audit findings (`Major 2.9`, `Mod 4.9`, 9 Minors) closed in [PR #27](https://github.com/pwelliott/all-of-statistics-lean/pull/27) |
| **Wave 2** | `Ch06`, `Ch10`, `Ch12`, `Ch14`, `Ch23`, `Ch24` (+ `2.43`–`2.44`) | Complete ([PR #4](https://github.com/pwelliott/all-of-statistics-lean/pull/4) + Wave 6A) | **`30 / 30`** flagged items closed on `main` (PRs #9, #10, #18, #19, #28) |
| **Wave 3** | `Ch13`, `Ch15`–`Ch19` | Complete (Wave 3 + Wave 6A Parts 1–2) | Closed in PRs #10/#17, #13, #15, #24, #25, #28; `15.6` & `Ch17` (`17.1`–`17.13`) open Mod |
| **Wave 4** | `Ch07`–`Ch09`, `Ch11`, `Ch20`–`Ch22` | Complete (Wave 4 + Wave 6A Parts 1–2) | Closed in PRs #14, #16, #20–#23, #25, #28; `Ch20` (`20.4`/`20.16`/`20.21`) Mod; `22.28`–`22.29` in [PR #29](https://github.com/pwelliott/all-of-statistics-lean/pull/29) |
| **Wave 5** | `Ch02`–`Ch05`, `Ch10`, `Ch12`, `Ch23` | Complete (Wave 6A Part 1 + PR #27/#28) | `10.17`, `10.22`, `10.24`, `10.29` closed in PRs #22 & #28; `10.14` & `12.7` Minor open |
| **Wave 6** | All 25 modules (`Foundations` + `Ch01`–`Ch24`) | Complete (Wave 6A Parts 1–2, `f7ee336` + PRs #23–#25) | `273` entries audited (`244` numbered + `29` unnumbered); **`0` `sorryAx`**, `1` Major (`22.28`, [PR #29](https://github.com/pwelliott/all-of-statistics-lean/pull/29)), `11` Mod, `14` Min |
