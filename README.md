# lean-earth-science

[![Lean](https://github.com/richardsondx/lean-earth-science/actions/workflows/lean.yml/badge.svg)](https://github.com/richardsondx/lean-earth-science/actions/workflows/lean.yml)
[![Lean 4](https://img.shields.io/badge/Lean-v4.36.0-blue)](https://github.com/leanprover/lean4/releases/tag/v4.36.0)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](https://opensource.org/licenses/MIT)

Earth science in Lean: checked definitions for layers, minerals, plates, and water flows.

## Where it sits

| **UPSTREAM** · [Mathlib](https://github.com/leanprover-community/mathlib4) ↑ |
| --- |
| Mathlib gives the base: analysis, geometry, and probability. This library builds on that base. |
| **THIS PROGRAM** · [Science in Lean](https://github.com/richardsondx/science-in-lean) |
| This library is one of the nine libraries of Science in Lean. The floor of earth science comes first. |
| **ADJACENT** · [Physics in Lean](https://github.com/richardsondx/physics-in-lean) → · [Physlib](https://github.com/leanprover-community/physlib) → · [CSLib](https://github.com/leanprover/cslib) → · [lean-climate-science](https://github.com/richardsondx/lean-climate-science) → · [lean-astronomy](https://github.com/richardsondx/lean-astronomy) → |
| Physics in Lean, Physlib, and CSLib cover physics and computer science. Climate science builds on earth science. This library is separate from all of them. It builds the checked layer for layers, minerals, plates, and water flows. |

## Part of Science in Lean

This project is part of [Science in Lean](https://github.com/richardsondx/science-in-lean). Science in Lean builds the Lean libraries that the sciences need. Lean checks every definition in the program.

## Phases

- Floor: the first definitions, so a claim in this field can be stated in Lean.
- Core: the main textbook results for each part of the coverage tree.
- Advanced: research level results, with no fixed end date.

The full phase list sits in [COVERAGE.md](COVERAGE.md).

## Charter

Steward maintains this repo under [CHARTER.md](CHARTER.md). The charter sets the health bounds: CI green, sorry count 0, and axioms inside the allowlist only.

## License

MIT. See [LICENSE](LICENSE).
