# Contributing

## Repository layout

| Path | Contents |
| --- | --- |
| [`AllOfStatistics.lean`](AllOfStatistics.lean) | Root module; must import every file under `AllOfStatistics/` (checked in CI). |
| `AllOfStatistics/ChNN_<Topic>.lean` | One module per textbook chapter, namespaced `AllOfStatistics.ChNN`. |
| [`AllOfStatistics/Foundations/`](AllOfStatistics/Foundations) | Shared infrastructure used across chapters (e.g. the `o_p` / `O_p` stochastic order calculus). |
| [`docs/index.json`](docs/index.json) | **Source of truth** for item status: one entry per textbook definition, lemma and theorem. |
| [`scripts/gen_docs.py`](scripts/gen_docs.py) | Generates the README progress sections, the full index and [`docs/progress.svg`](docs/progress.svg). |
| [`FIDELITY.md`](FIDELITY.md) | Why each 🚧 Partial item is not yet ✅ Proved, and what remains. |
| [`ROADMAP.md`](ROADMAP.md) | Architecture, shared building blocks and the chapter wave plan. |
| [`blueprint/`](blueprint) | `leanblueprint` sources linking informal statements to Lean declarations. |
| [`scripts/lake-cache.toml`](scripts/lake-cache.toml) | Lake cache service config for Tau Ceti's trusted artifact cache (`https://trusted-cache.taucetiproject.org`). |
| `lakefile.toml`, `lean-toolchain` | Pinned to Lean `v4.37.0-rc1` and Tau Ceti's security-audited snapshot `main-2026-12-02`. |

## Building

```bash
lake build
```

If you bump `lean-toolchain` or the Tau Ceti pin, refresh the caches:

```bash
lake exe cache get
LAKE_CONFIG=scripts/lake-cache.toml lake cache get \
  --package=TauCeti --service=tauceti-trusted \
  --repo=TauCetiProject/TauCeti --mappings-only
```

## Verification standard

- **Statement review.** Each definition and theorem statement is compared side by side with the textbook. Regularity conditions and Mathlib/Tau Ceti conventions must be explicit.
- **✅ Proved** means the Lean statement matches the book with no substantive gaps, scope reductions or definition mismatches. Anything weaker is **🚧 Partial** and needs an entry in [`FIDELITY.md`](FIDELITY.md), with a note in `docs/index.json` linking to it.
- **Proofs.** CI ([`lean_action_ci.yml`](.github/workflows/lean_action_ci.yml)) builds with warnings as errors, replays the environment through the kernel (`leanchecker`) and audits axioms across all declarations: no `sorry`, standard axioms only.

## Updating the index and progress chart

The README's progress chart, chapter table and **Full index** are generated, so don't edit them by hand. Instead:

1. Edit [`docs/index.json`](docs/index.json). Each item looks like this:

   ```json
   {
     "ref": "5.8",
     "kind": "Theorem",
     "topic": "Central Limit Theorem (CLT)",
     "status": "proved",
     "lean": ["central_limit_theorem", "central_limit_theorem_standardized"],
     "note": "Optional caveat; link details with [details](FIDELITY.md#ref-58)"
   }
   ```

   - `status` is `proved`, `partial` or `todo`. `proved` and `partial` items need at least one `lean` declaration.
   - `ref` is the book's number (`"5.8"`) for counted items. Anything else (e.g. `"§2.2"`, `"Ch. 4 (supp.)"`) marks an unnumbered supporting result, which is listed but not counted.
   - `lean` names can be short (`central_limit_theorem`) or partly qualified (`IsBigOP.add`). They are looked up first in the chapter's own module and then in all files. If a name is ambiguous, qualify it as `"AllOfStatistics/Ch14_Multivariate.lean:mvn_affine"`.
2. Regenerate:

   ```bash
   python3 scripts/gen_docs.py
   ```

   Source line numbers are found automatically, so moving or editing Lean code only requires rerunning the script.
3. Commit `docs/index.json`, `README.md` and `docs/progress.svg` together.

The [Docs workflow](.github/workflows/docs.yml) runs `python3 scripts/gen_docs.py --check` on every PR. It fails if the generated files are stale, a listed declaration doesn't exist, or a `FIDELITY.md#…` link points to a missing section.

## Blueprint

`blueprint/src/content.tex` maps definitions and theorems to Lean names with `\lean{...}`, `\uses{...}` and `\leanok`.

- **On GitHub:** with GitHub Pages enabled (Source: *GitHub Actions*), [`blueprint.yml`](.github/workflows/blueprint.yml) builds and publishes the web blueprint and dependency graph on every push to `main`.
- **Locally** (needs Python, Graphviz and TeX Live):

  ```bash
  pip install leanblueprint
  leanblueprint web
  leanblueprint serve
  ```
