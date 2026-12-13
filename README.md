# Terras's first coefficient crossing: 93 odd runs

A research draft and an end-to-end Lean 4 proof of a **conditional finite-run result**. This does not solve the Collatz conjecture or rule out first-crossing failures with 94 or more odd runs. No external mathematical or editorial review is claimed.

The main Lean theorem is `Terras93.terras93`. It gives the stated result from three explicit mathematical hypotheses:

1. **PublishedSeedRange:** the coefficient-stopping comparison up to 28 × 10¹⁸, from [Rozier–Terracol, Corollary 5.4](https://arxiv.org/html/2502.00948v5).
2. **PublishedRecordBound:** the uniform peak bound up to Bařina's stated record seed, from [Bařina, §6](https://doi.org/10.1007/s11227-025-07337-0). Lean verifies the record seed's own 1,027-step trajectory, not the uniform bound for all smaller seeds.
3. **PublishedRhin:** Rhin's linear-form lower bound, in the form stated by [Rozier–Terracol, Proposition 6.3](https://arxiv.org/html/2502.00948v5).

The proof is a strengthening of the 81-run bound in [De Jesús, Theorem 8](https://hexagonmath.org/2611.00459v4). This is a comparison against that work, not a claim of priority over the full literature. See [the paper draft](paper/proof-terras-93.md) for the argument.

## Reproduce

Install [Elan](https://lean-lang.org/install/). The exact Lean version is pinned by `lean-toolchain`, and the exact Mathlib revision by `lakefile.toml` and `lake-manifest.json`.

```sh
lake exe cache get Mathlib.Analysis.SpecialFunctions.Log.Deriv \
  Mathlib.Analysis.SpecialFunctions.Pow.Real Mathlib.Tactic
lake build
lake env lean Audit.lean
node paper/verify-terras-93.js
```

The root theorem unfolds `Target93` to strict descent `orbit n k < n` whenever `2 ≤ n`, `FirstCrossing n k`, and `runCount n k ≤ 93`.

## What is checked

- The orbit and odd/even runs, first-crossing decomposition and ordered restart cuts.
- The local pair/triple congruences, exact witness soundness, and exhaustive loop-guard coverage. The weighted test uses Lean's **compiled `native_decide`** computation. Its generated axiom is disclosed by `Audit.lean`; the proof is not presented as kernel-reduction-only.
- Log series enclosures, Farey brackets, the height and restart budgets, and the contradiction in the main theorem. No value from the JavaScript verifier is inserted as an axiom.
- The record trajectory in Lean kernel-checkable chunks. The separate JavaScript script checks the same experiment, including 3,827 pair comparisons and 1,728,052 weighted triple comparisons.

The external inputs above are ordinary parameters of the main theorem, not silently postulated assertions. No sources use `sorry` or `admit`. The compiler trust boundary is documented in the [Lean validation manual](https://lean-lang.org/doc/reference/latest/ValidatingProofs/).

This public research draft has not been submitted to a journal.

## License

The original Lean source and arithmetic reproduction script are licensed under [Apache-2.0](LICENSE). The manuscript (PDF, LaTeX, and Markdown) is not covered by this grant. See [license scope](LICENSE-SCOPE.md) for the exact paths and third-party notices.
