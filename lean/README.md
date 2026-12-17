# Lean proofs: algebraic and combinatorial steps of Galois base change after an odd-degree extension for ordinary forms and of companions over CM fields

This folder proves in Lean 4 selected group-theoretic, linear-algebraic, number-theoretic and combinatorial steps of the paper's proofs that can be stated with Lean's mathematical library: the normal-subgroup, commutator and invariant-subspace arguments for the residual image, the simple spectra and the choice of scalars, the numerical choices behind the two levels and the Dwork character, the odd degree of the field B, the cyclic fixed field of the ascent, the recovery of monodromy strings and of the weights at infinity, the positivity of the companions, the odd prefix products of the tower and the intermediate-field decomposition, the Euler factor of a cycle, and the determinant identity in the proof of Lemma 8.1. Every theorem is proved outright, with its hypotheses stated in full. Theorems A, B, C and D themselves are not formalized.

What is proved, and what is outside the formalization: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It fetches the compiled Mathlib library, builds every proof, checks the hashes of the frozen statement files, and compares the axioms that Lean reports for each theorem with [AUDIT.md](AUDIT.md). It ends with these lines:

       Audited 29 distinct declarations across 29 mapped rows (25 unmapped).
       PASS Published AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
