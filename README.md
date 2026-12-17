# A $2n+4\sqrt{n}-\ln n-51$ lower bound for 2-CNF encodings of $\amo$

[![Palomar Verified (PALOMAR-2026-12-05-000094)](https://img.shields.io/badge/Palomar-Verified-2ea44f)](https://palomar-registry.org/entry?id=PALOMAR-2026-12-05-000094&version=1) [![Palomar Mechanical Preflight](https://github.com/linh-math-proofs/krapivin-2cnf-at-most-one/actions/workflows/palomar-preflight.yml/badge.svg)](https://github.com/linh-math-proofs/krapivin-2cnf-at-most-one/actions/workflows/palomar-preflight.yml)

**Author:** Linh V. H. Le (ORCID: [0009-0009-4743-5806](https://orcid.org/0009-0009-4743-5806))  
**Palomar Registry (Lean-verified):** [PALOMAR-2026-12-05-000094](https://palomar-registry.org/entry?id=PALOMAR-2026-12-05-000094&version=1)  
**Zenodo Archive (Concept DOI):** [https://doi.org/10.5281/zenodo.24845262](https://doi.org/10.5281/zenodo.24845262)  
**Source Problem:** [arXiv:2603.28954](https://arxiv.org/abs/2603.28954)  
**Read:** [Overview](SKETCH.pdf) · [Research Note](NOTE.pdf) · [Review Guide](REVIEW_GUIDE.md) · [Palomar Registry](https://palomar-registry.org/entry?id=PALOMAR-2026-12-05-000094&version=1)

## Quick Idea (Overview)

[![Research Overview](OVERVIEW.png)](SKETCH.pdf)

**Download:** [Overview PDF](https://github.com/linh-math-proofs/krapivin-2cnf-at-most-one/raw/main/SKETCH.pdf) · [Research Note PDF](https://github.com/linh-math-proofs/krapivin-2cnf-at-most-one/raw/main/NOTE.pdf) · [Preview PDFs on Zenodo](https://doi.org/10.5281/zenodo.24845262)

Krapivin, Przybocki, and Subercaseaux (2026) conjectured that every $2$-CNF encoding of $\amo(x_1,\dots,x_n)$, with any number of auxiliary variables, has at least $2n+4\sqrt n-o(\sqrt n)$ clauses, so that Chen's product encoding is essentially optimal among $2$-CNF encodings. We confirm this by proving that every $2$-CNF encoding of $\amo(x_1,\dots,x_n)$ ($n\ge 1$) has at least $2n+4\sqrt n-\ln n-51$ clauses. The proof deletes, in one induction step, all inputs that force the auxiliary literal forced by the fewest inputs, and uses closure of the models of a $2$-CNF under coordinatewise majority to show that this number of inputs is at most $\sqrt n$. In addition to the self-contained proof below, the combinatorial recursion and the asymptotic bound $2n+4\sqrt n-o(\sqrt n)$ are machine-checked in Lean 4 using only standard axioms.

- **Axioms.** Every verified theorem depends only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). There is no `sorry`, no `native_decide`, and no custom axiom in any proof module (`Defs.lean`, `Solution.lean`, and helper modules); `Challenge.lean` holds `sorry` stubs by design as the challenge specification.
- **Versions.** Lean `v4.35.0` (`leanprover/lean4:v4.35.0`) and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.
- **Size.** 9 Lean modules (1,896 lines total), including the 178-line standalone specification [`Challenge.lean`](Challenge.lean).

## What is proved

The formal statement is fixed in [`Challenge.lean`](Challenge.lean) (178 lines, SHA-256 `897291740882a7b6…`), which imports only Mathlib and contains the definitions, sanity anchors, and target theorem statement(s). What a human reviewer must check is only `Challenge.lean` and the Mathlib definitions it uses; Lean's kernel checks everything else.

| declaration | role | module |
|---|---|---|
| `KPS2603.answer` | exported answer / definition | [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) |
| `KPS2603.main_target` | main verified theorem | [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) |

See [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) for the verbatim specification, module map, and full trust-base audit.

## Verification status

| check | result |
|---|---|
| Palomar Registry | VERIFIED — independently re-checked and registered as [`PALOMAR-2026-12-05-000094`](https://palomar-registry.org/entry?id=PALOMAR-2026-12-05-000094&version=1). |
| Lean kernel & Comparator | PASS — verified with `lake build`, `leanchecker`, and `lake comparator --paranoid` (`0` `sorry` in proof modules; axioms: `propext`, `Quot.sound`, `Classical.choice`). |
| Static anti-cheating scan | PASS (`files=9 violations=0`) — comment-stripped scan for `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, and metaprogramming (`Challenge.lean` target stubs exempt from `sorry` only). |
| Frozen specification digests | `Challenge.lean` `897291740882a7b6…`, `Defs.lean` `35616be31b4a4109…` (full SHA-256 in [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md)). |
| GitHub Actions preflight | [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml) runs Palomar Mechanical Preflight on `main`. |
| Companion computational sanity check | PASS — [`scripts/verify_amo.py`](scripts/verify_amo.py) (finite/numerical checks accompanying the paper proof, not a formal proof; Python 3 standard library only). |

## How to verify

**Prerequisites:**
- **Lean / elan:** Install [elan](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.35.0` from `lean-toolchain`). Allow ~7 GB of disk space for the prebuilt Mathlib `.olean` cache.
- **Comparator (optional full replay):** On Linux, `lake comparator --paranoid` uses `bubblewrap` (`bwrap`, e.g. `sudo apt install bubblewrap`).
- **Python 3.10+:** Standard library only (no third-party packages required).

```bash
git clone https://github.com/linh-math-proofs/krapivin-2cnf-at-most-one
cd krapivin-2cnf-at-most-one
lake exe cache get   # fetch prebuilt Mathlib .olean files
lake build
lake env lean --stdin <<< $'import Solution\n#print axioms KPS2603.main_target'
lake comparator --paranoid   # independent kernel & spec-equivalence check (Linux + bwrap)
python3 scripts/verify_amo.py
```

## Repository layout

| path | what |
|---|---|
| [`SKETCH.pdf`](SKETCH.pdf) / [`SKETCH.tex`](SKETCH.tex) | Short standalone Overview of the result, obstruction, and proof mechanism |
| [`NOTE.pdf`](NOTE.pdf) / [`NOTE.tex`](NOTE.tex) | Complete self-contained Research Note (PDF and LaTeX source) |
| [`Challenge.lean`](Challenge.lean) | **Trusted specification** (standalone problem definitions, sanity anchors, and target theorem) |
| [`Defs.lean`](Defs.lean) | Shared definitions imported by proof modules (matching the definitions in `Challenge.lean`) |
| [`Solution.lean`](Solution.lean) | Top-level Lean 4 proof assembly |
| [`AMOAnalysis.lean`](AMOAnalysis.lean), [`AMOKey.lean`](AMOKey.lean), [`AMOLemma2.lean`](AMOLemma2.lean), [`AMOLemma4.lean`](AMOLemma4.lean), [`AMOReg.lean`](AMOReg.lean), [`AMOStep.lean`](AMOStep.lean) | Supporting Lean 4 proof modules |
| [`comparator.json`](comparator.json) | Comparator target declarations and permitted axiom list |
| [`formalization.yaml`](formalization.yaml) | Machine-readable formalization metadata (Palomar / Mathlib initiative schema v0.4) |
| `lean-toolchain`, `lakefile.toml`, `lake-manifest.json` | Pinned Lean toolchain and Mathlib dependency versions |
| [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) | Human review guide: verbatim specification, module map, anti-cheating scan, and trust base |
| [`scripts/verify_amo.py`](scripts/verify_amo.py) | Independent standalone verification script(s) |
| [`CITATION.cff`](CITATION.cff), [`LICENSE`](LICENSE) | Citation metadata and Apache-2.0 license |

## Trust base

You trust:
- the Lean `v4.35.0` kernel;
- Mathlib (`56a005855ea1`) and its pinned dependencies in `lake-manifest.json`;
- [`Challenge.lean`](Challenge.lean) (or the top-level theorem statements) and the Mathlib definitions it uses.

All proof modules are compiled from source and checked by Lean's kernel.

## Notes

- **AI assistance.** The proof search, computational verification, Lean formalization, and exposition were developed with extensive assistance from AI language models. AI systems are not authors; the author takes full responsibility for the released work.

## License

This repository is licensed under the Apache License, Version 2.0 (SPDX: `Apache-2.0`); see [`LICENSE`](LICENSE).

## Citation

Citation metadata is also provided in [`CITATION.cff`](CITATION.cff):

```bibtex
@misc{le_2026_krapivin_2cnf_at_most_one,
  author       = {Linh V. H. Le},
  title        = {A 2n+4n- n-51 lower bound for 2-CNF encodings of},
  year         = {2026},
  doi          = {10.5281/zenodo.24845262},
  url          = {https://doi.org/10.5281/zenodo.24845262}
}
```
