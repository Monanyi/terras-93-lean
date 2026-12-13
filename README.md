# Terras first-coefficient crossing: 97 odd runs in Lean 4

I use ChatGPT in this independent project to work on open math problems and share results others can verify.

**Current result:** Under three explicitly stated literature inputs, every finite first coefficient crossing of the shortcut Collatz map with at most **97 maximal odd-input runs** is a strict descent. This is a partial result for Terras's stopping-time conjecture, not a proof of Collatz.

[97-run paper (PDF)](paper/terras97.pdf) · [LaTeX](paper/terras97.tex) · [Lean theorem](Terras93/Case97.lean) · [CI](https://github.com/Monanyi/terras-93-lean/actions/workflows/lean.yml)

The [public 81-run preprint by De Jesús](https://hexagonmath.org/2611.00459v4) is the comparison point. The proof reuses the six weighted two-run bounds, inspired by [Alick's two-rise chain for Collatz cycles](https://github.com/justinalick/collatz-m-cycles-101-lean). It rules out the remaining equal-return case by narrowing it to one period pair and checking a congruence on four short run lengths.

## Reproduce the 97-run result

The versions of Lean and Mathlib are fixed by `lean-toolchain` and `lake-manifest.json`. Install [Elan](https://lean-lang.org/install/), then run from the repository root:

```sh
lake exe cache get Mathlib.Analysis.SpecialFunctions.Log.Deriv \
  Mathlib.Analysis.SpecialFunctions.Pow.Real Mathlib.Tactic
lake build
lake env lean -j1 -s65536 -DElab.async=false Terras93/Case97.lean
python3 paper/verify-terras-97.py
```

The Lean proof checks all 959,276 candidates admitted by the final residue guards, using kernel reduction. Its final `#print axioms` reports only `propext`, `Classical.choice`, and `Quot.sound` for `Terras93.Case97.terras97`. No `native_decide` axiom is used by this theorem. The independent Python script checks the exact arithmetic, including a wider, unpruned residue domain. It does not check the entire theorem.

| External premise | Source |
| --- | --- |
| First-crossing descent for starts through 28 × 10¹⁸ | [Rozier–Terracol, Corollary 5.4](https://arxiv.org/html/2502.00948v5) |
| Uniform trajectory peak bound through the stated record seed | [Bařina, §6](https://doi.org/10.1007/s11227-025-07337-0) |
| Rhin's linear-form bound | [Rozier–Terracol, Proposition 6.3](https://arxiv.org/html/2502.00948v5) |

## Reuse in Lean

The congruence checks in `Terras93/Case97.lean` bound pairs of odd runs by accounting for the even steps between them. `Terras93/RunBudgets.lean` and `Terras93/RestartBudget.lean` combine bounds after cutting the trajectory at selected starting points; `Terras93/Farey.lean` turns rational brackets into lower bounds on the logarithmic gap.

## Verified versions

| Odd-run bound | Manuscript | Lean proof | Independent arithmetic check |
| --- | --- | --- | --- |
| 97 | [PDF](paper/terras97.pdf) | [Case97.lean](Terras93/Case97.lean) | [Python](paper/verify-terras-97.py) |
| 96 | [PDF](paper/terras96.pdf) | [Case96.lean](Terras93/Case96.lean) | [Python](paper/verify-terras-96.py) |
| 95 | [PDF](paper/terras95.pdf) | [Case95.lean](Terras93/Case95.lean) | [Python](paper/verify-terras-95.py) |
| 94 | [PDF](paper/terras94.pdf) | [Case94.lean](Terras93/Case94.lean) | [Python](paper/verify-terras-94.py) |
| 93 | [PDF](paper/terras93.pdf) | [Main.lean](Terras93/Main.lean) | [JavaScript](paper/verify-terras-93.js) |

The 94-, 95-, 96-, and 97-run theorems use only the three standard Lean axioms listed above. The archived 93-run proof uses a compiled certificate disclosed by `lake env lean Audit.lean`.

## Status and license

This is public research in progress, not a journal publication or a solution of the Collatz conjecture. The [license scope](LICENSE-SCOPE.md) specifies which original code and reproducibility scripts carry [Apache-2.0](LICENSE). The manuscripts are excluded.
