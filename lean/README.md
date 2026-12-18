# Lean proofs: 3D Ising critical exponents match across the phase transition, as Widom and Kadanoff predicted

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_3d-ising-widom-kadanoff-exponents).

Lean 4 proves, with Lean's three standard axioms only and no custom axioms, the real-variable arguments of the paper, from the cited results, standard properties of the Ising model, and the paper's Ising-model estimates, which enter as explicit hypotheses:

- **Theorem 1.1 (i)–(iii)**: the specific heat `C(β_c − t) = t^(−α + o(1))` and the ordered energy fluctuation `S⁺(β_c + t) = t^(−α + o(1))` with `α = (2 − 3ν)_+`, the internal energy with exponent `1 − α` on both sides of the critical point, and the bond–bond covariance `n^(−2E + o(1))` in the window.
- **Theorem 1.2**: the low-temperature correlation length and susceptibility, `ξ'(β_c + t) = t^(−ν + o(1))` and `χ'(β_c + t) = t^(−γ + o(1))`. The deepest version takes Proposition 3.8 in its printed form and replaces Proposition 3.29 by the inputs of its proof.
- **Theorem 4.1**: Widom's surface-tension law `τ(β_c + t) = t^(2ν + o(1))`.
- **Corollary 1.3**: the scaling identities and strict inequalities after substitution; **Remarks 1.4 and 4.2**: `E ≤ 3 − 2Δ < 2` and `E ≤ 1 + 2Δ`.
- **Proposition 2.7**, the lower bounds of **Proposition 3.2**, **Lemma 3.3**, the exponent form of **Proposition 4.5**, and **Proposition 4.9**.

The Ising model on `ℤ³` and the critical conformal field theory are not in Lean's library, so the estimates that rest on them are not formalized. What is proved, what each result assumes, and the definitions: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It fetches the compiled Mathlib library, builds every proof, checks the hashes of the frozen statement files, and compares the axioms that Lean reports for each theorem with [AUDIT.md](AUDIT.md). It ends with these lines:

       Audited 25 distinct declarations across 26 mapped rows (11 unmapped).
       PASS Published AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
