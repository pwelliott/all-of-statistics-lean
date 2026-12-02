# All of Statistics in Lean 4

A Lean 4 formalization of Larry Wasserman's *All of Statistics: A Concise Course in Statistical Inference*, built on top of **[Tau Ceti](https://github.com/TauCetiProject/TauCeti)** and **Mathlib4**, with a `leanblueprint` companion.

## Workflow: Human-Verified Statements, Machine-Verified Proofs

- **Definitions & theorem statements** are reviewed side-by-side against Wasserman's textbook (with explicit regularity conditions and Mathlib/Tau Ceti conventions documented clearly).
- **Proofs** are machine-checked by Lean's kernel with zero `sorry` and standard axioms only (verified via `#print axioms`).
- Where a theorem already lives in Mathlib or Tau Ceti (e.g., Cramér–Rao, Neyman–Pearson, Benjamini–Hochberg, James–Stein, multivariate CLT, Markov chain mixing), we bridge Wasserman's statement cleanly to the library theorem; where a result is missing, we prove it directly.

## Project Layout

- `AllOfStatistics.lean` — Root module importing all formalized chapters.
- `AllOfStatistics/Ch01_Probability.lean` — Chapter 1: Probability axioms, conditional probability, Law of Total Probability, Bayes' Theorem.
- `AllOfStatistics/Ch06_Models.lean` — Chapter 6: Parametric statistical models, bias, MSE, bridge to `TauCeti.risk`, and the Bias–Variance Decomposition.
- `blueprint/` — LaTeX blueprint (`leanblueprint`) linking informal theorem statements and dependency graphs to Lean declarations.
- `scripts/lake-cache.toml` — Lake cache service configuration for Tau Ceti's trusted public artifact cache (`https://trusted-cache.taucetiproject.org`).
- `lakefile.toml` & `lean-toolchain` — Pinned to Lean `v4.37.0-rc1` and Tau Ceti's security-audited nightly snapshot `main-2026-12-02`.

## Getting Started Locally

1. **Open this folder as your workspace** in VS Code (or your editor) with the **Lean 4** extension (`leanprover.lean4`).
2. **Build the project**:
   ```bash
   lake build
   ```
3. **Refresh caches** (only needed if you bump `lean-toolchain` or the Tau Ceti pin):
   ```bash
   lake exe cache get
   LAKE_CONFIG=scripts/lake-cache.toml lake cache get \
     --package=TauCeti --service=tauceti-trusted \
     --repo=TauCetiProject/TauCeti --mappings-only
   ```

## Working with the Blueprint

`blueprint/src/content.tex` maps each definition and theorem from the book to its Lean name using `\lean{...}`, `\uses{...}`, and `\leanok`.

- **Via GitHub Actions (no local TeX install needed):** Push to GitHub and enable GitHub Pages (Source: *GitHub Actions*). `.github/workflows/blueprint.yml` automatically builds and publishes the web blueprint and interactive dependency graph.
- **Locally (optional):** With Python, Graphviz, and TeX Live installed:
  ```bash
  pip install leanblueprint
  leanblueprint web
  leanblueprint serve
  ```
