# Textbook Fidelity & Partial-Status Notes

Under this project's strict textbook-fidelity standard, an entry in [`README.md`](README.md) is marked `✅ Proved` only when the Lean statement matches Larry Wasserman's *All of Statistics: A Concise Course in Statistical Inference* without substantive gaps, scope reductions, or definition mismatches.

Any item with a **Major**, **Moderate**, or **Minor** caveat is marked `🚧 Partial` and documented below with its severity, Lean declarations, what is currently proved, why it is marked partial, and what remains to reach `✅ Proved`.

> **Scope:** This audit covers **Wave 2** ([`Ch06_Models.lean`](AllOfStatistics/Ch06_Models.lean), [`Ch10_Testing.lean`](AllOfStatistics/Ch10_Testing.lean), [`Ch12_DecisionTheory.lean`](AllOfStatistics/Ch12_DecisionTheory.lean), [`Ch14_Multivariate.lean`](AllOfStatistics/Ch14_Multivariate.lean), [`Ch23_StochasticProcesses.lean`](AllOfStatistics/Ch23_StochasticProcesses.lean), [`Ch24_Simulation.lean`](AllOfStatistics/Ch24_Simulation.lean), plus cross-referenced Chapter 2 items implemented in [`Ch14_Multivariate.lean`](AllOfStatistics/Ch14_Multivariate.lean)). Pre-existing Wave 1 partials in other chapters retain their inline notes in [`README.md`](README.md) and will be audited and consolidated in subsequent passes.

## Summary of Wave 2 Partial Items

| Ref | Chapter | Topic | Severity | Notes |
| --- | --- | --- | --- | --- |
| [2.43](#ref-243) | Ch. 2 / Ch. 14 | MVN affine representation & standardization | Moderate | Forward representation only; no $\Sigma^{-1/2}(X-\mu) \sim N(0,I)$ or $\chi^2_k$ |
| [2.44](#ref-244) | Ch. 2 / Ch. 14 | MVN marginal, conditional & linear transforms | Pre-existing Partial | Conditional MVN distribution pending |
| [6.12](#ref-612) | Ch. 6 | Asymptotic Normality definition | Minor | Fixed `(Ω, μ)` rather than `ℕ`-indexed sample spaces |
| [6.16](#ref-616) | Ch. 6 | Normal-based asymptotic confidence interval | Minor | Plugged-in `se n` assumed instead of Slutsky via $\widehat{\mathrm{se}}_n/\mathrm{se}_n \xrightarrow{P} 1$ |
| [10.1](#ref-101) | Ch. 10 | Power function, size & level of a test | Minor | `⨆` in `ℝ` defaults to `0` on empty `H₀`; no `HasTestLevel ↔ testSize ≤ α` bridge |
| [10.4](#ref-104) | Ch. 10 | Asymptotic size of the Wald test | Minor | Plugged-in `se n` assumed without Slutsky; fixed `(Ω, μ)` |
| [10.6](#ref-106) | Ch. 10 | Power of the Wald test at $\theta_* \neq \theta_0$ | Moderate | Exact finite-sample Normal only; no local asymptotic power or consistency |
| [10.11](#ref-1011) | Ch. 10 | Definition of p-value as infimum rejection level | Major | Defines super-uniform validity rather than $\inf\{\alpha : X^n \in R_\alpha\}$ |
| [10.12](#ref-1012) | Ch. 10 | p-value formula for nested rejection regions | Pre-existing Partial | Proves level-`α` test from validity; `sup_θ P_θ(T ≥ t)` formula pending |
| [10.13](#ref-1013) | Ch. 10 | Two-sided Wald p-value $2\Phi(-\|w\|)$ | Minor | Defined directly rather than derived as $\inf\{\alpha : x \in R_\alpha\}$ |
| [10.26](#ref-1026) | Ch. 10 | Benjamini–Hochberg FDR control theorem | Moderate | Independent case proved; Benjamini–Yekutieli ($C_m$) dependent case omitted |
| [12.1](#ref-121) | Ch. 12 | Frequentist risk definition & MSE bridge | Minor | `README.md` links `maxRisk` (Def. 12.4) instead of a `Ch12` `TauCeti.risk` alias |
| [12.7](#ref-127) | Ch. 12 | Posterior risk characterization of Bayes rules | Major | Bridges prior-averaged risk only (`IsArgminEstimator` posterior characterization unused) |
| [12.8](#ref-128) | Ch. 12 / Ch. 11 | Bayes estimators under $L^2$, $L^1$, and 0–1 loss | Pre-existing Partial | Squared-error posterior mean proved; $L^1$ median & 0–1 mode pending |
| [14.1](#ref-141) | Ch. 14 | Mean and covariance of affine transforms | Minor | Covers $a^T X$ and $AX$ without additive shift $+ b$ |
| [14.2](#ref-142) | Ch. 14 | MVN affine, whitening & linear functionals | Pre-existing Partial | Conditional MVN and inverse whitening pending |
| [14.3](#ref-143) | Ch. 14 | MVN MLE $(\bar X, S)$ | Minor | Global `≤` optimality proved; uniqueness proved for $\bar X$ only, not $S$ |
| [14.5](#ref-145) | Ch. 14 | Multinomial MLE $\hat p = X/n$ | Minor | Global `≤` optimality proved; uniqueness $q = \hat p$ omitted |
| [14.6](#ref-146) | Ch. 14 | Asymptotic Normality of Multinomial MLE | Minor | Stated for i.i.d. one-hot sums without `Multinomial(n, p)` convolution bridge |
| [23.5](#ref-235) | Ch. 23 | Markov chain definition via Markov property | Minor | Proves property on `markovChainLaw ν κ` instead of a predicate on arbitrary processes |
| [23.19](#ref-2319) | Ch. 23 | Null recurrence implies $p_{ii}^n \to 0$ | Pre-existing Partial | Proved for irreducible aperiodic chains; periodic case pending |
| [23.23](#ref-2323) | Ch. 23 | Stationary distribution $\pi = \pi P$ | Major | Omits `IsProbabilityMeasure π`, allowing `π = 0` or unnormalized measures |
| [23.24](#ref-2324) | Ch. 23 | Limiting distribution of a Markov chain | Major | Omits `IsProbabilityMeasure π`, allowing `π = 0` on transient/null chains |
| [23.25](#ref-2325) | Ch. 23 | Ergodic theorem & convergence to stationary law | Moderate | Restricted to bounded $g$ rather than $L^1(\pi)$; omits $\pi_j = 1/m_j$ in conclusion |
| [23.26](#ref-2326) | Ch. 23 | Detailed balance implies stationarity | Major | Concludes `κ.Invariant π` without `IsProbabilityMeasure π` (tied to Def. 23.23) |
| [23.32](#ref-2332) | Ch. 23 | Inhomogeneous Poisson process axioms | Major | Assumes Poisson random measure counts directly instead of infinitesimal axioms |
| [23.33](#ref-2333) | Ch. 23 | Poisson increments & moments from axioms | Pre-existing Partial | Unwraps `IsPoissonRandomMeasure`; derivation from infinitesimal axioms pending |
| [23.34](#ref-2334) | Ch. 23 | Homogeneous Poisson process with rate $\lambda$ | Major | Characterized via `Exp(r)` renewal process instead of Def. 23.32 constant-rate axioms |
| [23.35](#ref-2335) | Ch. 23 | Exponential sojourn & Gamma waiting times | Minor | Permits `r = 0`; `gammaMeasure` is shape-rate vs. Wasserman's shape-scale notation |
| [§24.4](#section-244) | Ch. 24 | Metropolis–Hastings algorithm & stationarity | Moderate | Concrete construction finite-state only; continuous $\mathbb{R}^d$ & ergodicity link pending |

---

## Detailed Notes

### Ref 2.43

- **Topic:** Multivariate Normal affine representation $X = \mu + \Sigma^{1/2} Z$ & standardization (Theorem 2.43)
- **Severity:** Moderate
- **Lean Declarations:** [`mvn_eq_add_sqrt_stdGaussian`](AllOfStatistics/Ch14_Multivariate.lean#L152)
- **What Is Proved:** Forward representation `multivariateGaussian m S = (stdGaussian ...).map (fun z ↦ m + (CFC.sqrt S) z)` for positive semidefinite `S`.
- **Why Partial:** Does not prove the converse standardization $\Sigma^{-1/2}(X - \mu) \sim N(0, I)$ or the Mahalanobis quadratic form $(X - \mu)^T \Sigma^{-1}(X - \mu) \sim \chi^2_k$.
- **What Remains:** Add the standardization corollary from `mvn_affine` for positive definite `S`, plus the $\chi^2_k$ law of the squared norm of standard Gaussian vectors.

### Ref 2.44

- **Topic:** Multivariate Normal marginal, conditional & linear-transform distributions (Theorem 2.44)
- **Severity:** Pre-existing Partial
- **Lean Declarations:** [`mvn_affine`](AllOfStatistics/Ch14_Multivariate.lean#L134), [`mvn_linear`](AllOfStatistics/Ch14_Multivariate.lean#L143), [`mvn_marginal_coord`](AllOfStatistics/Ch14_Multivariate.lean#L178), [`mvn_indep_block_iff`](AllOfStatistics/Ch14_Multivariate.lean#L186)
- **What Is Proved:** Affine/linear transforms, coordinate marginals, and block independence iff zero cross-covariance.
- **Why Partial:** Conditional MVN distribution $X_a \mid X_b = x_b \sim N(\mu_a + \Sigma_{ab}\Sigma_{bb}^{-1}(x_b - \mu_b),\, \Sigma_{aa} - \Sigma_{ab}\Sigma_{bb}^{-1}\Sigma_{ba})$ is not yet formalized.
- **What Remains:** Formalize the Schur-complement conditional MVN kernel/distribution.

### Ref 6.12

- **Topic:** Asymptotic Normality of an estimator (Definition 6.12)
- **Severity:** Minor
- **Lean Declarations:** [`IsAsymptoticallyNormal`](AllOfStatistics/Ch06_Models.lean#L195)
- **What Is Proved:** Defines $(\hat\theta_n - \theta)/\mathrm{se}_n \xrightarrow{d} N(0, 1)$ on a fixed probability space `(Ω, μ)`.
- **Why Partial:** Fixes a single probability space `(Ω, μ)` for all `n`, so it cannot directly take sample-size-indexed observation spaces `X : ℕ → Type*` / `P : ∀ n, Measure (X n)` without lifting to an infinite sequence space (unlike `HasAsymptoticCoverage` and `hasAsymptoticCoverage_normalConfidenceInterval`).
- **What Remains:** Generalize `IsAsymptoticallyNormal` (or add an indexed variant) over `X : ℕ → Type*` and `μ : ∀ n, Measure (X n)`.

### Ref 6.16

- **Topic:** Normal-based asymptotic confidence interval (Theorem 6.16)
- **Severity:** Minor
- **Lean Declarations:** [`normalConfidenceInterval`](AllOfStatistics/Ch06_Models.lean#L206), [`normalConfidenceInterval_asymptotic_coverage`](AllOfStatistics/Ch06_Models.lean#L271), [`hasAsymptoticCoverage_normalConfidenceInterval`](AllOfStatistics/Ch06_Models.lean#L292)
- **What Is Proved:** Asymptotic coverage $1 - \alpha$ of $(\hat\theta - z_{\alpha/2}\,\mathrm{se},\, \hat\theta + z_{\alpha/2}\,\mathrm{se})$ given $(\hat\theta_n - \theta)/\mathrm{se}_n \xrightarrow{d} N(0, 1)$.
- **Why Partial:** Assumes asymptotic Normality directly with the plugged-in standard error `se n` rather than deriving it via Slutsky's theorem from deterministic $\mathrm{se}_n$ and a consistent estimator $\widehat{\mathrm{se}}_n / \mathrm{se}_n \xrightarrow{P} 1$.
- **What Remains:** Add a Slutsky-based corollary taking `(θ_hat n - θ) / se n →ᵈ N(0, 1)` and `se_hat n / se n →ᵖ 1`.

### Ref 10.1

- **Topic:** Power function $\beta(\theta)$, size $\alpha$, and level $\alpha$ of a hypothesis test (Definition 10.1)
- **Severity:** Minor
- **Lean Declarations:** [`testSize`](AllOfStatistics/Ch10_Testing.lean#L147) (building on `TauCeti.testPower`, `TauCeti.HasTestLevel`, `TauCeti.IsStatisticalTest`)
- **What Is Proved:** Defines `testSize P H₀ φ := ⨆ θ : H₀, TauCeti.testPower P φ θ.val`.
- **Why Partial:** Uses `⨆` in `ℝ` (which defaults to `0` if `H₀` is empty), does not expose/re-export `testPower` or `HasTestLevel` directly in `AllOfStatistics.Ch10`, and omits the equivalence lemma `HasTestLevel P H₀ α φ ↔ IsStatisticalTest φ ∧ testSize P H₀ φ ≤ α` (for nonempty `H₀`).
- **What Remains:** Add explicit `Ch10` aliases for power/level and prove the `HasTestLevel ↔ testSize ≤ α` bridge lemma under `H₀.Nonempty`.

### Ref 10.4

- **Topic:** Asymptotic size $\alpha$ of the Wald test (Theorem 10.4)
- **Severity:** Minor
- **Lean Declarations:** [`waldTest_asymptotic_size`](AllOfStatistics/Ch10_Testing.lean#L205)
- **What Is Proved:** Under `IsAsymptoticallyNormal μ θ_hat se θ₀` and `α ∈ (0, 1)`, rejection probability converges to `α`.
- **Why Partial:** Assumes asymptotic Normality directly with the plugged-in `se n` rather than deriving it via Slutsky's theorem from consistent $\widehat{\mathrm{se}}_n / \mathrm{se}_n \xrightarrow{P} 1$, and inherits `IsAsymptoticallyNormal`'s fixed `(Ω, μ)`.
- **What Remains:** Add a Slutsky-based corollary and indexed-space version.

### Ref 10.6

- **Topic:** Approximate power of the Wald test at $\theta_* \neq \theta_0$ (Theorem 10.6)
- **Severity:** Moderate
- **Lean Declarations:** [`waldTest_exact_normal_power`](AllOfStatistics/Ch10_Testing.lean#L227)
- **What Is Proved:** Exact power identity $1 - \Phi((\theta_0 - \theta_*)/\mathrm{se} + z_{\alpha/2}) + \Phi((\theta_0 - \theta_*)/\mathrm{se} - z_{\alpha/2})$ for exact finite-sample Normal $\hat\theta \sim N(\theta_*, \mathrm{se}^2)$ with fixed known `se > 0`.
- **Why Partial:** Covers the exact Normal case only; does not prove the asymptotic power approximation for asymptotically Normal $\hat\theta_n$ (or local alternatives) or consistency $\beta_n(\theta_*) \to 1$ as $\mathrm{se}_n \to 0$.
- **What Remains:** Prove asymptotic power under local alternatives and test consistency as $\mathrm{se}_n \to 0$.

### Ref 10.11

- **Topic:** Definition of p-value as infimum rejection level (Definition 10.11)
- **Severity:** Major
- **Lean Declarations:** [`IsValidPValue`](AllOfStatistics/Ch10_Testing.lean#L57)
- **What Is Proved:** Defines super-uniform validity `(P θ).real {x | p x ≤ α} ≤ α` for all `θ ∈ H₀` and `α ∈ [0, 1]`.
- **Why Partial:** Wasserman Def. 10.11 defines the p-value of a nested family of rejection regions $\{R_\alpha\}$ as $p(X^n) = \inf\{\alpha : X^n \in R_\alpha\}$. `IsValidPValue` instead encodes super-uniform validity, which is a derived property rather than the infimum definition (making [`hasTestLevel_of_isValidPValue`](AllOfStatistics/Ch10_Testing.lean#L65) a 4-line unfolding).
- **What Remains:** Define `pValueFromNested R x := sInf {α ∈ Set.Ioo 0 1 | x ∈ R α}` and prove its validity and equivalence to `IsValidPValue` for right-continuous nested test families.

### Ref 10.12

- **Topic:** p-value formula for nested rejection regions $T(X^n) \ge c_\alpha$ (Theorem 10.12)
- **Severity:** Pre-existing Partial
- **Lean Declarations:** [`hasTestLevel_of_isValidPValue`](AllOfStatistics/Ch10_Testing.lean#L65)
- **What Is Proved:** A valid p-value yields a level-`α` test `{x | p x ≤ α}`.
- **Why Partial:** Does not prove Wasserman's formula $p(x^n) = \sup_{\theta \in \Theta_0} \mathbb{P}_\theta(T(X^n) \ge T(x^n))$ from the infimum definition (Def. 10.11).
- **What Remains:** Prove the `sup_θ P_θ(T ≥ t)` identity once Def. 10.11 is defined via `sInf`.

### Ref 10.13

- **Topic:** Two-sided Wald p-value $2\Phi(-|w|)$ (Theorem 10.13)
- **Severity:** Minor
- **Lean Declarations:** [`waldPValue`](AllOfStatistics/Ch10_Testing.lean#L300), [`waldPValue_eq_tail_prob`](AllOfStatistics/Ch10_Testing.lean#L305), [`waldPValue_le_iff`](AllOfStatistics/Ch10_Testing.lean#L318)
- **What Is Proved:** Defines `waldPValue w = 2 * Φ(-|w|)`, equals $\mathbb{P}(|Z| > |w|)$, and satisfies `waldPValue w ≤ α ↔ z_{α/2} ≤ |w|`.
- **Why Partial:** Defined directly rather than derived as $\inf\{\alpha : x \in R_\alpha\}$ from an explicit Def. 10.11 `sInf` definition.
- **What Remains:** Prove `waldPValue (waldStat ...) = pValueFromNested (waldRejectionRegion ...)` once Def. 10.11 is formalized.

### Ref 10.26

- **Topic:** Benjamini–Hochberg (BH) FDR control theorem (Theorem 10.26)
- **Severity:** Moderate
- **Lean Declarations:** [`bhRejected`](AllOfStatistics/Ch10_Testing.lean#L394), [`bhFDP`](AllOfStatistics/Ch10_Testing.lean#L399), [`bhFDR`](AllOfStatistics/Ch10_Testing.lean#L405), [`benjamini_hochberg_card_eq`](AllOfStatistics/Ch10_Testing.lean#L120), [`benjamini_hochberg_fdr_control`](AllOfStatistics/Ch10_Testing.lean#L535)
- **What Is Proved:** Full leave-one-out decoupling proof of $\mathrm{FDR} \le (|H_0|/m)\alpha \le \alpha$ for mutually independent valid p-values (with verified equivalence between `Nat.findGreatest` and Wasserman's order-statistic formulation).
- **Why Partial:** Omits the second half of Wasserman Theorem 10.26 (Benjamini–Yekutieli FDR control under arbitrary dependence using $C_m = \sum_{j=1}^m 1/j$).
- **What Remains:** Prove the Benjamini–Yekutieli ($C_m = \sum_{j=1}^m 1/j$) bound under arbitrary dependence.

### Ref 12.1

- **Topic:** Frequentist risk $R(\theta, \hat\theta) = \mathbb{E}_\theta[L(\theta, \hat\theta)]$ & MSE decomposition (Definition 12.1)
- **Severity:** Minor
- **Lean Declarations:** [`maxRisk`](AllOfStatistics/Ch12_DecisionTheory.lean#L43), [`mse_eq_tauceti_risk`](AllOfStatistics/Ch06_Models.lean#L70)
- **What Is Proved:** `TauCeti.risk` defines frequentist risk and `mse_eq_tauceti_risk` bridges squared-error risk to `Ch06.mse`.
- **Why Partial:** [`README.md`](README.md) links Def. 12.1 to `maxRisk` (which is Def. 12.4) rather than a dedicated `Ch12` frequentist-risk alias/wrapper for `TauCeti.risk`.
- **What Remains:** Add an explicit `Ch12.frequentistRisk` alias for `TauCeti.risk` and link it in [`README.md`](README.md).

### Ref 12.7

- **Topic:** Posterior risk minimization characterization of Bayes rules (Theorem 12.7)
- **Severity:** Major
- **Lean Declarations:** [`isBayesRule_risk_iff_isBayesEstimator`](AllOfStatistics/Ch12_DecisionTheory.lean#L56)
- **What Is Proved:** Equivalence between `TauCeti.IsBayesRule` (prior-averaged real risk) and Mathlib's `IsBayesEstimator` (prior-averaged `ℝ≥0∞` risk) for bounded nonnegative measurable loss `L θ a ≤ C`.
- **Why Partial:** Neither side of `isBayesRule_risk_iff_isBayesEstimator` involves the posterior distribution `(P†π) x` or conditional posterior expected loss; Mathlib's `IsBayesEstimator` is itself defined via prior-averaged risk (`avgRisk = bayesRisk`). Also restricted to bounded loss `L θ a ≤ C`, excluding unbounded squared-error loss on `ℝ`.
- **What Remains:** Compose Mathlib's `ProbabilityTheory.IsArgminEstimator.isBayesEstimator` (which genuinely minimizes posterior expected loss `∫⁻ θ, ℓ θ (f x) ∂(P†π) x` a.e.) with `TauCeti.IsBayesRule`, and relax boundedness where integrable.

### Ref 12.8

- **Topic:** Bayes estimators under squared error (posterior mean), $L^1$, and 0–1 loss (Theorem 12.8)
- **Severity:** Pre-existing Partial
- **Lean Declarations:** [`integral_risk_posteriorMean_le`](AllOfStatistics/Ch11_Bayes.lean#L255)
- **What Is Proved:** Squared-error Bayes optimality of the posterior mean in `Ch11_Bayes.lean`.
- **Why Partial:** Posterior median under $L^1$ loss and posterior mode under 0–1 loss are pending.
- **What Remains:** Prove Bayes optimality of the posterior median ($L^1$) and posterior mode (0–1 loss).

### Ref 14.1

- **Topic:** Mean and variance of affine transforms $a^T X$ and $AX$ (Theorem 14.1 / Lemma 3.21)
- **Severity:** Minor
- **Lean Declarations:** [`rvMeanVec`](AllOfStatistics/Ch14_Multivariate.lean#L50), [`rvCovMatrix`](AllOfStatistics/Ch14_Multivariate.lean#L55), [`expectation_dotProduct_rv`](AllOfStatistics/Ch14_Multivariate.lean#L61), [`variance_dotProduct_rv`](AllOfStatistics/Ch14_Multivariate.lean#L71), [`expectation_mulVec_rv`](AllOfStatistics/Ch14_Multivariate.lean#L96), [`covMatrix_mulVec_rv`](AllOfStatistics/Ch14_Multivariate.lean#L104)
- **What Is Proved:** Mean and variance/covariance formulas for linear forms $a^T X$ and matrix products $AX$.
- **Why Partial:** Omits the additive shift $+ b$ for general affine transforms $AX + b$ (mean $A\mu + b$, covariance $A\Sigma A^T$).
- **What Remains:** Add the affine-shift corollaries for `fun ω ↦ A *ᵥ X ω + b`.

### Ref 14.2

- **Topic:** Multivariate Normal affine representation, whitening & linear functionals (Theorem 14.2)
- **Severity:** Pre-existing Partial
- **Lean Declarations:** [`mvn_affine`](AllOfStatistics/Ch14_Multivariate.lean#L134), [`mvn_linear`](AllOfStatistics/Ch14_Multivariate.lean#L143), [`mvn_eq_add_sqrt_stdGaussian`](AllOfStatistics/Ch14_Multivariate.lean#L152), [`mvn_mean_eq`](AllOfStatistics/Ch14_Multivariate.lean#L165), [`mvn_covMatrix_eq`](AllOfStatistics/Ch14_Multivariate.lean#L171), [`mvn_marginal_coord`](AllOfStatistics/Ch14_Multivariate.lean#L178), [`mvn_indep_block_iff`](AllOfStatistics/Ch14_Multivariate.lean#L186)
- **What Is Proved:** Affine/linear transforms, forward square-root representation $X = \mu + \Sigma^{1/2} Z$, mean, covariance, coordinate marginals, and block independence.
- **Why Partial:** Conditional MVN distribution is pending, and inverse whitening $\Sigma^{-1/2}(X - \mu) \sim N(0, I)$ / Mahalanobis $\chi^2_k$ (see [`Ref 2.43`](#ref-243)) are not yet stated.
- **What Remains:** Add inverse whitening corollary and conditional MVN distribution.

### Ref 14.3

- **Topic:** MLE of Multivariate Normal mean $\bar X$ and covariance $S$ (MLE scaling) (Theorem 14.3)
- **Severity:** Minor
- **Lean Declarations:** [`mvnSampleMean`](AllOfStatistics/Ch14_Multivariate.lean#L199), [`mvnSampleCov`](AllOfStatistics/Ch14_Multivariate.lean#L204), [`mvnLogLik`](AllOfStatistics/Ch14_Multivariate.lean#L211), [`mvn_mle_mean_unique_minimizer`](AllOfStatistics/Ch14_Multivariate.lean#L266), [`mvn_mle_joint_le`](AllOfStatistics/Ch14_Multivariate.lean#L329)
- **What Is Proved:** Global joint log-likelihood optimality `≤` via spectral KL divergence and uniqueness of the mean minimizer $\hat\mu = \bar X$.
- **Why Partial:** Uniqueness of the covariance maximizer $\hat\Sigma = S$ (strict inequality when $(\mu, V) \neq (\bar X, S)$) is not yet proved.
- **What Remains:** Prove the equality condition in `trace_sub_card_sub_log_det_nonneg` (`log λ = λ - 1 ↔ λ = 1`) to yield joint uniqueness.

### Ref 14.5

- **Topic:** MLE of Multinomial cell probabilities $\hat p = X / n$ (Theorem 14.5)
- **Severity:** Minor
- **Lean Declarations:** [`multinomialMLE`](AllOfStatistics/Ch14_Multivariate.lean#L446), [`multinomial_mle_maximizes_logLik`](AllOfStatistics/Ch14_Multivariate.lean#L468)
- **What Is Proved:** Nonnegativity, simplex sum-to-1, and global log-likelihood maximization `≤` via Gibbs' inequality (handling zero counts cleanly).
- **Why Partial:** Uniqueness of the maximizer ($q = \hat p$ when equality holds) is not yet proved.
- **What Remains:** Add the equality-case uniqueness lemma from strictness of `log t ≤ t - 1`.

### Ref 14.6

- **Topic:** Asymptotic Normality of the Multinomial MLE (Theorem 14.6)
- **Severity:** Minor
- **Lean Declarations:** [`multinomial_mle_asymptotically_normal`](AllOfStatistics/Ch14_Multivariate.lean#L515)
- **What Is Proved:** $\sqrt{n}(\hat p_n - p) \xrightarrow{d} N(0, \mathrm{diag}(p) - pp^T)$ for $\hat p_n = n^{-1}\sum_{i<n} Y_i$ with i.i.d. one-hot `Multinomial(1, p)` draws $Y_i$.
- **Why Partial:** Stated directly for sums of i.i.d. `Multinomial(1, p)` draws without explicitly stating the convolution equivalence $\sum_{i<n} Y_i \sim \mathrm{Multinomial}(n, p)$.
- **What Remains:** Add the convolution lemma linking sums of i.i.d. `Multinomial(1, p)` draws to `multinomialMeasure n p`.

### Ref 23.5

- **Topic:** Markov chain definition via Markov property (Definition 23.5)
- **Severity:** Minor
- **Lean Declarations:** [`markov_property_condExp`](AllOfStatistics/Ch23_StochasticProcesses.lean#L60), [`markov_property_event`](AllOfStatistics/Ch23_StochasticProcesses.lean#L71)
- **What Is Proved:** Conditional-expectation and event-level Markov properties for the canonical path law `markovChainLaw ν κ`.
- **Why Partial:** Proves the Markov property as theorems about the canonical constructed law `markovChainLaw ν κ` rather than defining a predicate `IsMarkovChain` on arbitrary stochastic processes `X : ℕ → Ω → α`.
- **What Remains:** Define a general `IsMarkovChain` predicate on arbitrary processes `(X_n)` and show canonical coordinate projections under `markovChainLaw ν κ` satisfy it.

### Ref 23.19

- **Topic:** Null recurrence implies $p_{ii}^n \to 0$ (Lemma 23.19)
- **Severity:** Pre-existing Partial
- **Lean Declarations:** [`tendsto_zero_of_isNullRecurrent`](AllOfStatistics/Ch23_StochasticProcesses.lean#L228), [`state_recurrence_trichotomy`](AllOfStatistics/Ch23_StochasticProcesses.lean#L219)
- **What Is Proved:** $p_{ij}(n) \to 0$ for irreducible aperiodic null-recurrent chains, plus the transient / null-recurrent / positive-recurrent trichotomy.
- **Why Partial:** Periodic chains (without aperiodicity) are not yet covered.
- **What Remains:** Extend `tendsto_zero_of_isNullRecurrent` to periodic null-recurrent chains.

### Ref 23.23

- **Topic:** Stationary (invariant) distribution $\pi = \pi P$ (Definition 23.23)
- **Severity:** Major
- **Lean Declarations:** [`IsStationaryDistribution`](AllOfStatistics/Ch23_StochasticProcesses.lean#L278), [`stationary_iff_shift_measurePreserving`](AllOfStatistics/Ch23_StochasticProcesses.lean#L284)
- **What Is Proved:** Aliases `κ.Invariant π` and proves equivalence with measure-preservation of the path shift.
- **Why Partial:** Omits `IsProbabilityMeasure π`. Because `Invariant.zero` and `Invariant.smul` hold for kernels, the zero measure `π = 0` and arbitrary unnormalized multiples satisfy `IsStationaryDistribution κ π` vacuously (whereas Wasserman requires $\pi_i \ge 0$ and $\sum_i \pi_i = 1$). Note: Theorem 23.25 (`ergodic_markov_chain_convergence`) explicitly requires `IsProbabilityMeasure π` in its conclusion, so Theorem 23.25 itself is not vacuous.
- **What Remains:** Conjoin `IsProbabilityMeasure π` into `IsStationaryDistribution κ π`.

### Ref 23.24

- **Topic:** Limiting distribution of a Markov chain (Definition 23.24)
- **Severity:** Major
- **Lean Declarations:** [`HasLimitingDistribution`](AllOfStatistics/Ch23_StochasticProcesses.lean#L294)
- **What Is Proved:** Defines `∀ i j, ((κ ^ n) i).real {j} → π.real {j}` independently of starting state `i`.
- **Why Partial:** Omits `IsProbabilityMeasure π`, so every transient or null-recurrent chain vacuously satisfies `HasLimitingDistribution κ 0` with the zero measure `π = 0`.
- **What Remains:** Conjoin `IsProbabilityMeasure π` into `HasLimitingDistribution κ π`.

### Ref 23.25

- **Topic:** Ergodic theorem & convergence to unique stationary distribution (Theorem 23.25)
- **Severity:** Moderate
- **Lean Declarations:** [`ergodic_markov_chain_convergence`](AllOfStatistics/Ch23_StochasticProcesses.lean#L372)
- **What Is Proved:** Existence/uniqueness of a stationary probability distribution `π`, convergence `((κ ^ n) i).real {j} → π.real {j}`, total variation convergence, and a.s. ergodic average convergence $\frac{1}{N}\sum_{n=1}^N g(X_n) \to \int g\,d\pi$ on countable state spaces for **bounded** observables `g` (`∀ x, |g x| ≤ M`).
- **Why Partial:** Wasserman Theorem 23.25 states the ergodic theorem for all $g \in L^1(\pi)$ ($\sum |g(j)|\pi_j < \infty$), which is strictly more general on countably infinite state spaces; also $\pi_j = 1 / m_j$ (used internally at [`L321`](AllOfStatistics/Ch23_StochasticProcesses.lean#L321)) is not exposed in the public conclusion.
- **What Remains:** Extend the ergodic average from bounded `g` to `Integrable g π` (e.g., via $L^1$ truncation / Birkhoff) and expose `π.real {j} = (meanReturnTime κ j)⁻¹` in the conclusion.

### Ref 23.26

- **Topic:** Detailed balance (reversibility) implies stationarity (Theorem 23.26)
- **Severity:** Major
- **Lean Declarations:** [`invariant_of_detailed_balance`](AllOfStatistics/Ch23_StochasticProcesses.lean#L301)
- **What Is Proved:** On countable discrete spaces, `∀ x y, π {x} * κ x {y} = π {y} * κ y {x}` implies `κ.Invariant π`.
- **Why Partial:** Tied to [`Ref 23.23`](#ref-2323) — proves kernel measure invariance `κ.Invariant π` without requiring `IsProbabilityMeasure π`, so probability normalization is not enforced by the statement.
- **What Remains:** State a probability-measure version concluding `IsStationaryDistribution κ π` once `IsProbabilityMeasure π` is added to Def. 23.23.

### Ref 23.32

- **Topic:** Inhomogeneous Poisson process axioms (Definition 23.32)
- **Severity:** Major
- **Lean Declarations:** [`poisson_random_measure_increments_and_moments`](AllOfStatistics/Ch23_StochasticProcesses.lean#L558), [`homogeneous_poisson_process_of_exp_sojourn`](AllOfStatistics/Ch23_StochasticProcesses.lean#L588)
- **What Is Proved:** Works via `TauCeti.Probability.IsPoissonRandomMeasure P N Λ`, which assumes independent `poissonMeasure (Λ A)` counts on disjoint measurable sets.
- **Why Partial:** Wasserman Def. 23.32 defines an inhomogeneous Poisson process via the **infinitesimal/orderly axioms** ($X(0)=0$, independent increments, $\mathbb{P}(\Delta X = 1) = \lambda(t)h + o(h)$, $\mathbb{P}(\Delta X \ge 2) = o(h)$). Using `IsPoissonRandomMeasure` bakes the Poisson increment distribution directly into the definition, and no explicit intensity-function wrapper $\Lambda = \mathrm{volume.withDensity}(\lambda)$ is defined.
- **What Remains:** Define an explicit infinitesimal-axiom predicate for counting processes with intensity $\lambda(t)$ and connect it to `IsPoissonRandomMeasure`.

### Ref 23.33

- **Topic:** Poisson distribution of increments & moments via integrated intensity (Theorem 23.33)
- **Severity:** Pre-existing Partial
- **Lean Declarations:** [`poisson_random_measure_increments_and_moments`](AllOfStatistics/Ch23_StochasticProcesses.lean#L558)
- **What Is Proved:** Unwraps `IsPoissonRandomMeasure` to obtain independent `poissonMeasure (Λ A)` counts with mean and variance equal to `(Λ A).toReal`.
- **Why Partial:** Does not derive the Poisson increment law from Wasserman's infinitesimal/orderly axioms (Def. 23.32); it assumes `IsPoissonRandomMeasure`.
- **What Remains:** Prove Poisson increments from the infinitesimal axioms (ODE / Kolmogorov forward equations or thinning/subdivision limit).

### Ref 23.34

- **Topic:** Homogeneous Poisson process with constant rate $\lambda$ (Definition 23.34)
- **Severity:** Major
- **Lean Declarations:** [`homogeneous_poisson_process_of_exp_sojourn`](AllOfStatistics/Ch23_StochasticProcesses.lean#L588)
- **What Is Proved:** Constructs a homogeneous Poisson process of rate `r` from i.i.d. `Exp(r)` sojourn times via `renewalCountNat` and `IsPoissonRandomMeasure` with intensity `r • nnvolume`.
- **Why Partial:** Characterizes homogeneous Poisson processes via an exponential renewal construction rather than defining them as the constant-intensity $\lambda(t) \equiv \lambda$ special case of Def. 23.32's infinitesimal axioms (and does not provide a standalone `IsHomogeneousPoissonProcess` definition).
- **What Remains:** Define `IsHomogeneousPoissonProcess` as the constant-rate specialization of Def. 23.32 and link it to `homogeneous_poisson_process_of_exp_sojourn`.

### Ref 23.35

- **Topic:** Exponential sojourn times $S_k$ and Gamma waiting times $W_n$ (Theorem 23.35)
- **Severity:** Minor
- **Lean Declarations:** [`homogeneous_poisson_process_of_exp_sojourn`](AllOfStatistics/Ch23_StochasticProcesses.lean#L588), [`occurrence_times_and_gaps_identDistrib`](AllOfStatistics/Ch23_StochasticProcesses.lean#L613)
- **What Is Proved:** Both directions — i.i.d. `Exp(r)` sojourn times yield `renewalCountNat` with `Gamma(n, r)` arrivals, and any homogeneous Poisson random measure of rate `r` has ordered occurrence times and gaps identically distributed to those Gamma arrivals and exponential sojourns.
- **Why Partial:** Two minor caveats: (1) `r : ℝ≥0` permits `r = 0` whereas Wasserman assumes strictly positive rate $\lambda > 0$; (2) `gammaMeasure n r` uses the **shape-rate** parameterization $(n, \lambda)$ rather than Wasserman's **shape-scale** notation $\mathrm{Gamma}(n, 1/\lambda)$ (mathematically identical distribution with mean $n/\lambda$ and variance $n/\lambda^2$, documented here to prevent confusion).
- **What Remains:** Restrict (or note) `0 < r` and document the shape-rate vs. shape-scale equivalence explicitly in the Lean docstring.

### Section 24.4

- **Topic:** Metropolis–Hastings Markovicity, detailed balance & stationarity (Section 24.4, unnumbered)
- **Severity:** Moderate
- **Lean Declarations:** [`metropolisHastings_isMarkovKernel`](AllOfStatistics/Ch24_Simulation.lean#L377), [`metropolisHastings_isReversible_iff`](AllOfStatistics/Ch24_Simulation.lean#L385), [`metropolisHastings_invariant_of_reversible`](AllOfStatistics/Ch24_Simulation.lean#L394), [`mh_acceptance_bounds`](AllOfStatistics/Ch24_Simulation.lean#L405), [`mh_detailed_balance`](AllOfStatistics/Ch24_Simulation.lean#L414), [`mh_kernel_isMarkov`](AllOfStatistics/Ch24_Simulation.lean#L422), [`mh_kernel_isReversible`](AllOfStatistics/Ch24_Simulation.lean#L432), [`mh_kernel_invariant`](AllOfStatistics/Ch24_Simulation.lean#L443)
- **What Is Proved:** Concrete MH acceptance ratio $\min(1, \frac{\pi(y)q(y,x)}{\pi(x)q(x,y)})$, Markovicity, detailed balance, and stationarity on **finite state spaces** (`[Fintype ι]`), plus abstract `Kernel.metropolisHastings` invariance assuming reversibility of the accepted part `Q.withDensity a`.
- **Why Partial:** Continuous-density MH on $\mathbb{R}^d$ (proving reversibility of `Q.withDensity a` from target/proposal densities $f, q$ w.r.t. Lebesgue measure — Wasserman's primary §24.4 setting) is not yet proved, and MH stationarity is not yet chained with Chapter 23's ergodic theorem to conclude MCMC convergence.
- **What Remains:** Prove reversibility/detailed balance for continuous densities on measurable spaces and compose with Chapter 23's ergodic theorem for MCMC convergence.
