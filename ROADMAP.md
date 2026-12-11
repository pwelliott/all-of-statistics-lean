# Roadmap: Formalizing *All of Statistics* in Lean 4 (on Tau Ceti + Mathlib4)

This roadmap is organized **architecture-first**: rather than formalizing Chapter 1 → 24 blindly and risking costly refactors when later chapters expose awkward definitions, we align on **8 shared building blocks** (audited against `TauCeti` `main-2026-12-02` + `Mathlib4` `v4.37.0-rc1`), run **5 fast cross-chapter "fail-fast" spikes** to stress-test those interfaces, and then execute chapters in dependency waves using our **Statement-Review Gate**.

## Locked-In Project Conventions
1. **Theorem scope:** Formalize all definitions, numbered theorems/lemmas, and key named results (e.g., Gauss–Markov, Hammersley–Clifford, Pinsker); skip informal data-analysis heuristics and diagnostic rules of thumb.
2. **Staged sharp constants:** For analytically heavy tight constants (e.g., Massart's $2e^{-2n\varepsilon^2}$ constant in the Ch. 7 DKW inequality), prove a clean exponential bound early to unblock downstream chapters, while tracking the exact textbook constant as a Wave 4 completion milestone in the blueprint.
3. **Human-verified statements, kernel-verified proofs:** Every chapter passes a Statement-Review Gate (plain-English + Lean signatures + explicit regularity hypotheses) and an automated `#print axioms` audit (standard axioms only, zero `sorryAx`).

---

## 1. The 8 Shared Building Blocks

1. **Models & Real Densities:** Use bare functions `P : Θ → Measure X` for frequentist APIs (matching Tau Ceti's `risk`, `testPower`, `HasTestLevel`, `HasConfidenceCoverage`, `fisherInformation`) and `P : Kernel Θ X` (which coerces to `Θ → Measure X`) for Bayesian/prior integration. Use `TauCeti.HasDensity P μ f` for real-valued densities.
2. **Two-Layer Sample Representation:** Define finite-sample statistics on `x : κ → X` (`[Fintype κ]` or `Fin n → X`) under `Measure.pi`, and specialize to prefixes of `X : ℕ → Ω → X` (`iIndepFun` + `IdentDistrib`) for $n \to \infty$ asymptotics (matching `TauCeti.Probability.Process.EmpiricalMeasure` and `KernelDensity`).
3. **Convergence & Stochastic Order Calculus:** Build on Mathlib's `TendstoInMeasure` and `TendstoInDistribution` (which already include Continuous Mapping, Slutsky, SLLN, and 1D/Lindeberg/Multivariate CLT via Mathlib + Tau Ceti), adding reusable `IsLittleOP` ($o_p$), `IsBigOP` ($O_p$), and Univariate/Multivariate Delta Method over normed spaces.
4. **Empirical Measure, Empirical CDF & Bootstrap:** Define $\hat{F}_n$ via `ProbabilityTheory.cdf (TauCeti.Probability.empiricalMeasure ...)` so $\sup_x |\hat{F}_n(x) - F(x)|$ is `TauCeti.kolmogorovDist`. Model the nonparametric bootstrap conditional on `x : Fin n → α` via `Measure.pi (fun _ => empiricalMeasureOfFintype x)`.
5. **Finite-Sample & Asymptotic Testing / Confidence Sets:** Extend Tau Ceti's finite-sample `HasTestLevel` and `HasConfidenceCoverage` with `HasAsymptoticLevel`, `HasAsymptoticCoverage`, and `IsValidPValue`.
6. **Decision Theory & Bayes:** Standardize on `ℝ`-valued loss and `TauCeti.risk`, bridging to Mathlib's `ℝ≥0∞`-valued `avgRisk` / `IsBayesEstimator` and `Kernel.Posterior` via `TauCeti.ofReal_integral_risk_eq_avgRisk`.
7. **Part III Domain Spines:**
   - Ch. 13–14: `EuclideanSpace ℝ (Fin p)` + `Matrix` + `Mathlib.Probability.Distributions.Gaussian.Multivariate` + `TauCeti.Statistics.GaussianSample`.
   - Ch. 16: General potential outcomes on `(Ω, P)` bridging to `TauCeti.Statistics.MissingData.{MissingAtRandom, AugmentedIPW}`.
   - Ch. 17–19: Finite variable sets on `TauCeti.Probability.GraphicalModel.{CondIndep, ChainRule, Intersection}` + `SimpleGraph` / DAGs.
   - Ch. 20–24: `TauCeti.Statistics.Nonparametric.*`, `TauCeti.Statistics.Learning.*` + `PACBayes.*` + `Mathlib.Combinatorics.SetFamily.Shatter`, `TauCeti.Probability.MarkovChain.*`, and `TauCeti.Statistics.Bayes.MetropolisHastings`.
8. **MLE Quadratic Expansion & Constrained Wilks Interface:** Shared local quadratic log-likelihood expansion $\ell_n(\hat\theta_n) - \ell_n(\theta_0) = \frac{1}{2} n (\hat\theta_n - \theta_0)^\top I(\theta_0)(\hat\theta_n - \theta_0) + o_p(1)$ + score CLT + subspace projection $\chi^2_\nu$ reduction (paired with `Ch19.wilks_subspace_chiSquared` / `wilks_deviance_of_quad_approx`), bridging Ch. 9 (`9.18`/`9.27`/`9.28`), Ch. 10 (`10.21`–`10.22`, `10.29`), Ch. 11 (`11.5`), Ch. 15 (`15.9`), Ch. 19 (`19.14`), and Ch. 23 (`23.31`).

---

## 2. Phase 0: Five "Fail-Fast" Architectural Spikes

| Spike | Cross-Chapter Boundary | Canary Theorems to State & Prove | Status |
| :--- | :--- | :--- | :--- |
| **Spike 1** | Ch. 5 ↔ Ch. 9 ↔ Ch. 15 | `IsLittleOP` / `IsBigOP` + **Univariate & Multivariate Delta Method** on `TendstoInDistribution` + Slutsky | Completed |
| **Spike 2** | Ch. 7 ↔ Ch. 8 ↔ Ch. 20 | `empiricalCDF` via `TauCeti.empiricalMeasure` + `cdf`; measurability of `kolmogorovDist` via $\mathbb{Q}$; bootstrap mean = sample mean | Completed |
| **Spike 3** | Ch. 6 ↔ Ch. 9 ↔ Ch. 10 | Refactor `Ch06_Models` to `P : Θ → Measure X`; `HasAsymptoticCoverage` & `IsValidPValue`; bridge Cramér–Rao, Neyman–Pearson, Benjamini–Hochberg; draft MLE regularity bundle | Completed |
| **Spike 4** | Ch. 11 ↔ Ch. 12 | Posterior mean minimizes squared-error Bayes risk (`Kernel.Posterior` + `TauCeti.risk`); bridge `TauCeti.james_stein_risk_eq_and_lt` | Completed |
| **Spike 5** | Ch. 13, 16–17, 22 | OLS normal equations (`EuclideanSpace`); randomization identifies ATE (Ch. 16); d-separation stub on `GraphicalModel.CondIndep` (Ch. 17); Bayes optimal classifier (`Learning.Risk`) | Completed |

### Phase 0 Fail-Fast Findings

Running Spikes 1–5 end-to-end resolved four architectural and Lean 4.37 issues up front:

1. **Drop `ParametricModel` wrapper (`Ch06` ↔ `Ch09` ↔ `Ch10` ↔ `Ch11`):** Replacing `Ch06.ParametricModel` with bare `P : Θ → Measure X` (for frequentist APIs) and `Kernel Θ X` (which coerces to `Θ → Measure X` for Bayesian integration) eliminates boilerplate coercions across Tau Ceti's `risk`, `HasTestLevel`, `HasConfidenceCoverage`, and `fisherInformation`.
2. **Bochner junk-value trap in Bayes squared-error risk (`Ch11`):** Requiring only fiberwise `Integrable (risk δ) π` fails to rule out Bochner `0` junk values when an estimator has infinite integral on positive-measure fibers `P θ`. Standardizing on joint `L²(π ⊗ₘ P)` integrability (`Integrable (fun z : ℝ × X ↦ (δ z.2 - z.1)^2) (π ⊗ₘ P)`) closes this loophole cleanly and yields both `IsBayesRule` and `(P ∘ₘ π)`-a.e. uniqueness.
3. **Division-by-zero avoidance in `o_p` / `O_p` (`StochasticOrder`):** Defining `IsLittleOP` and `IsBigOP` via `M * |r i| < ‖X i ω‖` avoids dividing by `r i = 0` on early indices (e.g. `r n = (√n)⁻¹` at `n = 0`) and guarantees `0 = o_p(0)` and `0 = O_p(0)`.
4. **Lean 4.37 `module` opacity notes:** Under Lean 4.37's module system (`@[expose]` vs `public section`), definitions in `public section` (such as `TauCeti.Probability.empiricalMeasure`) are opaque across module boundaries, so downstream proofs must rewrite through `*_apply` API lemmas rather than unfolding with `rfl`. Additionally, modules privately imported by Tau Ceti (e.g., `TauCeti.Probability.Distributions.Gaussian.Multivariate` inside `JamesStein`) must be explicitly imported when referenced in downstream theorem statements or proofs.
5. **Adversarial statement-audit fixes before Gate sign-off:** Weakened `Ch09.cramer_rao_unbiased` and `Ch09.cramer_rao_mse_unbiased` from global `∀ t : ℝ` unbiasedness to local unbiasedness `∀ᶠ t in 𝓝 θ` (unblocking restricted-parameter models); restricted `Ch12.mle_not_isAdmissibleRisk_of_three_le` to `GaussianL2Estimator p` so non-$L^2$ Bochner `0` junk risks cannot satisfy admissibility domination; and generalized `Ch05.delta_method_gaussianReal` to allow a separate target probability space `(Ω'', μ'')` for `W`.
6. **Stress-tested elimination of remaining inherited caveats (`Ch06` & `Ch09`):** Standardized `Ch06.HasAsymptoticCoverage` and `HasAsymptoticLevel` on sample-size-indexed observation spaces `X : ℕ → Type*` with an explicit `Prop` conjunct `(∀ n θ, IsProbabilityMeasure (P n θ))` (eliminating infinite-measure Bochner junk while supporting both fixed `Ω` and growing `Fin (n + 1) → α` / conditional laws without typeclass boilerplate); and localized `Ch09.RegularDensityModel.prob` / `.hasDensity` to `∀ᶠ t in 𝓝 θ` via an internal piecewise extension to `TauCeti`, validated on $\mathrm{Bernoulli}(p)$ for $p \in (0, 1)$ without dummy density wrappers.

---

## 3. Execution Waves (Chapters 1–24)

- **Wave 1 — Part I Complete (Ch. 1–5):** *(Complete)* Probability, random variables & distributions, expectation & moments, concentration inequalities, convergence & asymptotics (`Foundations/StochasticOrder.lean`, `Ch01`–`Ch05`).
- **Wave 2 — Core Inference & High-Leverage Tau Ceti Bridges (Ch. 6, 10, 12, 14, 23, 24):** *(Complete)* Normal asymptotic CIs, Wald tests & p-values & BH FDR control, decision theory & Blyth/complete class & James–Stein, MVN & Multinomial distributions/MLEs, Markov chains & Poisson processes, Monte Carlo & importance sampling & Metropolis–Hastings.
- **Wave 3 — Modeling & Graphical/Causal Core (Ch. 13, 15, 16, 17, 18, 19):** *(Complete)* Simple/multiple OLS & Gauss–Markov & Mallows' $C_p$, contingency tables ($\chi^2$/$G^2$, delta-method odds ratios, 2-sample KS, rare-disease limit), causal inference & randomization & back-door adjustment & AIPW, DAG local Markov & d-separation soundness & Verma–Pearl Markov equivalence, undirected Markov equivalences & Hammersley–Clifford, log-linear Möbius expansion & deviance & Wilks $\chi^2_\nu$.
- **Wave 4 — Deep Analytic Pillars (Ch. 7, 8, 9, 11, 20, 21, 22):** *(Complete)* Glivenko–Cantelli & Hoeffding-net DKW & plug-in functionals, bootstrap variance plug-in & scaled pivotal CI, MoM / MLE consistency & asymptotic Normality / Fisher information / sufficiency / exponential families, conjugate Gaussian Bernstein–von Mises & Laplace bridge, histogram / KDE / Nadaraya–Watson estimation & CV, orthogonal series estimation / Gaussian sequence bridge / Haar wavelets / universal thresholding, multiclass Bayes / QDA / LDA / Fisher LDA / PAC & VC bounds / Radon VC dimension & SVM duality (remaining sharp constants & full-textbook closures tracked below in Waves 5–6).
- **Wave 5 — Book Completion (28 Remaining Pending Numbered Items Across Waves 1–2):** *(Complete — 0 Pending)*
  - **Wave 5A (16 foundational Part I items + 10 Part I pre-existing partials):** *(Complete — PR #8)* Ch. 2 (`2.1`, `2.8` Stieltjes converse, `2.9`, `2.19`, `2.23`, `2.25`, `2.30` factorization converse, `2.33` rectangle independence, `2.35`, `2.36`, `2.41`), Ch. 3 (`3.1`, `3.10`, `3.14`, `3.19` exact $|\rho|=1$, `3.20` weighted linear combination variance, `3.22`, `3.26`, `3.29`), Ch. 4 (`4.7` Mill's inequality), Ch. 5 (`5.1`, `5.2`, `5.5`, `5.10` Studentized CLT, `5.17`, `5.19` Vitali UI convergence).
  - **Wave 5B (12 substantive missing theorems):** *(Complete)* Ch. 3/5 MGF uniqueness & continuity (`3.33` via `TauCeti.Measure.ext_of_mgf`, `5.20` via Prokhorov tightness + `ext_of_mgf`), Ch. 5 Berry–Esseen (`5.11` via Chen–Shao Stein's method on `TauCeti.Probability.steinSolution`), Ch. 10 Pearson $\chi^2$ & Wilks LRT (`10.16`, `10.17`, `10.21`, `10.22`, `10.29`), Ch. 12 univariate Gaussian sample mean minimaxity & admissibility (`12.14`, `12.20`, `12.22` via Blyth + `NormalPosterior`), Ch. 23 Markov transition-matrix MLE (`23.31`).
- **Wave 6 — Strict Textbook-Fidelity Hardening, Sharp Constants & Final Release (`244/244 ✅ Proved` on `main` @ `9683a44`):**
  - **Wave 6A:** *(Complete through PR #34)* Independent strict-fidelity audits of Waves 1–6 (Parts 1–5) into [`FIDELITY.md`](FIDELITY.md) under the same bar applied to Wave 2 (`0` Major, `4` Moderate, `8` Minor remaining on `9683a44`).
  - **Wave 6B:** *(Complete — PR #15)* Closed Wave 3 pre-existing partials (`13.9`, `13.11`, `15.9`, `17.10`, `19.14`).
  - **Wave 6C:** *(30/30 Wave 2 + Wave 6A closures merged in PRs #9, #10, #13, #16, #18, #21, #23, #24, #28, #30, #32–#34)* Closed all 30 Wave 2 `FIDELITY.md` entries and subsequent audit findings (`Ch17`/`Ch18` Wave 6C Part 14 in progress for `17.1`, `17.2`, `17.13`).
  - **Wave 6D–6G:** *(Complete — PRs #14, #19, #20, #22, #25, #27, #29, #31)* Closed all remaining partials and sharp constants (`7.5` Massart $2e^{-2n\varepsilon^2}$ DKW, `9.23` Van Trees / Hájek–Le Cam, `15.12` Smirnov Brownian-bridge two-sample KS limit, `22.18`–`22.19` separable/outer-measure VC, `22.28` geometric-margin SVM equivalence, `Ch17` general-measure/Gaussian DAGs, Part I `Major 2.9` & `Mod 4.9`), reaching **`244/244 ✅ Proved`** in [`README.md`](README.md) with `2,329/2,329` standard-only axioms (`0` `sorryAx`).
  - **Wave 6H & Final Release Gate:** *(In progress)* Weakened $W^{1,2}/C^1$ histogram regularity (`20.4`), continuous-bandwidth Stone CV (`20.16`), random-design Nadaraya–Watson (`20.21`), boundary log-linear MLEs (`19.13`), and final `FIDELITY.md` + CI verification.
