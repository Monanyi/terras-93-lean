# Terras first-coefficient crossing: 94 odd runs in Lean 4

I use ChatGPT in this independent project to work on open math problems and share results others can verify.

**Current result:** Under three explicitly stated literature inputs, every finite first coefficient crossing of the shortcut Collatz map with at most **94 maximal odd-input runs** is a strict descent. This is a partial result for Terras's stopping-time conjecture, not a proof of Collatz.

[94-run paper (PDF)](paper/terras94.pdf) · [LaTeX](paper/terras94.tex) · [Lean theorem](Terras93/Case94.lean) · [CI](https://github.com/Monanyi/terras-93-lean/actions/workflows/lean.yml)

The [public 81-run preprint by De Jesús](https://hexagonmath.org/2611.00459v4) is the comparison point. The repository preserves the [previous 93-run paper](paper/terras93.pdf) for reference. The 94-run proof replaces the earlier compiled triple certificate with four exact two-run bounds, inspired by [Alick's two-rise chain for Collatz cycles](https://github.com/justinalick/collatz-m-cycles-101-lean).

## Reproduce the 94-run result

The versions of Lean and Mathlib are fixed by `lean-toolchain` and `lake-manifest.json`. Install [Elan](https://lean-lang.org/install/), then run from the repository root:

```sh
lake exe cache get Mathlib.Analysis.SpecialFunctions.Log.Deriv \
  Mathlib.Analysis.SpecialFunctions.Pow.Real Mathlib.Tactic
lake build
lake env lean -j1 -s65536 -DElab.async=false Terras93/Case94.lean
python3 paper/verify-terras-94.py
```

The Lean file checks 190,770 finite residue cases through kernel reduction. Its final `#print axioms` reports only `propext`, `Classical.choice`, and `Quot.sound` for `Terras93.Case94.terras94`. No `native_decide` axiom is used by this theorem. The independent Python script checks the finite arithmetic, not the full theorem.

| External premise | Source |
| --- | --- |
| First-crossing descent for starts through 28 × 10¹⁸ | [Rozier–Terracol, Corollary 5.4](https://arxiv.org/html/2502.00948v5) |
| Uniform trajectory peak bound through the stated record seed | [Bařina, §6](https://doi.org/10.1007/s11227-025-07337-0) |
| Rhin's linear-form bound | [Rozier–Terracol, Proposition 6.3](https://arxiv.org/html/2502.00948v5) |

## Reuse in Lean

`Terras93/Case94.lean` contains the two-run congruence sieve and a proof that its checked guards bound actual trajectories. The reusable lemmas live alongside `Terras93/RunBudgets.lean` and `Terras93/RestartBudget.lean`, which bound odd steps in a segment and combine bounds after cutting an orbit at selected starts. `Terras93/Farey.lean` turns rational brackets into lower bounds on the logarithmic gap. See the paper for definitions and the precise hypotheses.

## Reproduce the archived 93-run result

Install [Elan](https://lean-lang.org/install/). The exact Lean version is pinned by `lean-toolchain`, and the exact Mathlib revision by `lakefile.toml` and `lake-manifest.json`.

```sh
lake exe cache get Mathlib.Analysis.SpecialFunctions.Log.Deriv \
  Mathlib.Analysis.SpecialFunctions.Pow.Real Mathlib.Tactic
lake build
lake env lean Audit.lean
node paper/verify-terras-93.js
```

The historical 93-run theorem unfolds `Target93` to strict descent `orbit n k < n` whenever `2 ≤ n`, `FirstCrossing n k`, and `runCount n k ≤ 93`.

### What the 93-run proof checks

- The orbit and odd/even runs, first-crossing decomposition and ordered restart cuts.
- The local pair/triple congruences, exact witness soundness, and exhaustive loop-guard coverage. The weighted test uses Lean's **compiled `native_decide`** computation. Its generated axiom is disclosed by `Audit.lean`; the proof is not presented as kernel-reduction-only.
- Log series enclosures, Farey brackets, the height and restart budgets, and the contradiction in the main theorem. No value from the JavaScript verifier is inserted as an axiom.
- The record trajectory in Lean kernel-checkable chunks. The separate JavaScript script checks the same experiment, including 3,827 pair comparisons and 1,728,052 weighted triple comparisons.

The external inputs in the table above are ordinary parameters of the theorem, not silently postulated assertions. No sources use `sorry` or `admit`. The compiler trust boundary is documented in the [Lean validation manual](https://lean-lang.org/doc/reference/latest/ValidatingProofs/).

This public research draft has not been submitted to a journal.

## Status and license

This is a public research draft. It has not been submitted to a journal or externally peer reviewed. The [license scope](LICENSE-SCOPE.md) lists the original code and verification scripts covered by [Apache-2.0](LICENSE). The papers (PDF, LaTeX, and Markdown) are not included in that grant.
