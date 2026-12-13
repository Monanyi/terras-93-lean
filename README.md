# Terras first-coefficient crossing: 98 odd runs in Lean 4

I use ChatGPT in this independent project to work on open math problems and share results others can verify.

**Current result:** Under three explicitly stated literature inputs, for every integer **n ≥ 2**, if the shortcut Collatz map has a finite first coefficient crossing with at most **98 maximal odd-input runs**, the orbit is strictly below n at that crossing. This is a partial result for Terras's stopping-time conjecture, not a proof of Collatz.

[98-run paper (PDF)](paper/terras98.pdf) · [LaTeX](paper/terras98.tex) · [Lean theorem](Terras93/Case98.lean) · [CI](https://github.com/Monanyi/terras-93-lean/actions/workflows/lean.yml)

The [public 81-run preprint by De Jesús](https://hexagonmath.org/2611.00459v4) is a comparison point for the same odd-run metric. In the 98-run proof, if the bound for a pair of runs does not apply, a certified check of the following pair lets the proof skip a height layer and bound all four runs together.

## Reproduce the 98-run result

The versions of Lean and Mathlib are fixed by `lean-toolchain` and `lake-manifest.json`. Install [Elan](https://lean-lang.org/install/), then run from the repository root:

```sh
lake exe cache get Mathlib.Analysis.SpecialFunctions.Log.Deriv \
  Mathlib.Analysis.SpecialFunctions.Pow.Real Mathlib.Tactic
lake build Terras93.SetupBounds Terras93.RestartBudget \
  Terras93.Rhin Terras93.SearchCoverage Terras93.WeightedWitness
lake env lean -j1 -s65536 -DElab.async=false Terras93/Case98.lean
python3 paper/verify-terras-98.py
node paper/verify-terras-98.js
```

The final `#print axioms` for `Terras93.Case98.terras98` reports only `propext`, `Classical.choice`, and `Quot.sound`. The three literature inputs remain explicit theorem parameters. Lean checks the finite certificates by kernel reduction without `native_decide`. The standalone Python and JavaScript scripts independently check arithmetic and residue bounds; neither is a substitute for the full Lean check.

| External premise | Source |
| --- | --- |
| First-crossing descent for starts through 28 × 10¹⁸ | [Rozier–Terracol, Corollary 5.4](https://arxiv.org/html/2502.00948v5) |
| Uniform trajectory peak bound through the stated record seed | [Bařina, §6](https://doi.org/10.1007/s11227-025-07337-0) |
| Rhin's linear-form bound | [Rozier–Terracol, Proposition 6.3](https://arxiv.org/html/2502.00948v5) |

## Reuse in Lean

The congruence checks in `Terras93/Case98.lean` bound pairs of odd runs and the four-run exceptions by accounting for the even steps between them. `Terras93/RunBudgets.lean` and `Terras93/RestartBudget.lean` combine bounds after cutting the trajectory at selected starting points; `Terras93/Farey.lean` turns rational brackets into lower bounds on the logarithmic gap.

## Verified versions

Run the archived `CaseNN.lean` files as standalone snapshots; some reuse declaration names and should not be imported together.

| Odd-run bound | Manuscript | Lean proof | Independent arithmetic check |
| --- | --- | --- | --- |
| 98 | [PDF](paper/terras98.pdf) | [Case98.lean](Terras93/Case98.lean) | [Python](paper/verify-terras-98.py) · [JavaScript](paper/verify-terras-98.js) |
| 97 | [PDF](paper/terras97.pdf) | [Case97.lean](Terras93/Case97.lean) | [Python](paper/verify-terras-97.py) |
| 96 | [PDF](paper/terras96.pdf) | [Case96.lean](Terras93/Case96.lean) | [Python](paper/verify-terras-96.py) |
| 95 | [PDF](paper/terras95.pdf) | [Case95.lean](Terras93/Case95.lean) | [Python](paper/verify-terras-95.py) |
| 94 | [PDF](paper/terras94.pdf) | [Case94.lean](Terras93/Case94.lean) | [Python](paper/verify-terras-94.py) |
| 93 | [PDF](paper/terras93.pdf) | [Main.lean](Terras93/Main.lean) | [JavaScript](paper/verify-terras-93.js) |

The 94-, 95-, 96-, 97-, and 98-run theorems use only the three standard Lean axioms listed above. The archived 93-run proof uses a compiled certificate disclosed by `lake env lean Audit.lean`.

## Status and license

This is public research in progress, not a journal publication or a solution of the Collatz conjecture. The [license scope](LICENSE-SCOPE.md) specifies which original code and reproducibility scripts carry [Apache-2.0](LICENSE). The manuscripts are excluded.
