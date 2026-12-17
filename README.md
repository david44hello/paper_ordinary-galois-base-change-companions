# One Odd-Degree Step Unlocks Galois Base Change in Every Rank

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v201` (December 17, 2026)  
**Zenodo Concept DOI:** [10.5281/zenodo.25318503](https://doi.org/10.5281/zenodo.25318503)

This repository contains the frozen manuscript (`v201`), public LaTeX source, and Lean 4 formalization companion (`lean/` and `comparator/`) for *One Odd-Degree Step Unlocks Galois Base Change in Every Rank*.

## Summary

For a CM number field `F` and `n >= 2`, we prove strong cuspidal base change in every rank after a single totally real odd-degree extension `B/ℚ`, independent of the lift, its weights, and its ramification, for every regular algebraic cuspidal representation of `GL_n` over `F` whose Galois representation at one prime `p > 2(n+1)` is ordinary with large residual image (`SL_n(k)` and non-CM projective field), without self-duality or conjugate self-duality. Base change holds over every CM extension `X` of `FB` whose normal closure over `FB` is solvable over `X` (including every CM Galois extension of `FB`), matching full local parameters including monodromy at every place. Under ordinary automorphy lifting hypotheses we also construct genuine semisimple companions over `F` at every coefficient prime, build one odd-degree tower serving all such residual data simultaneously, and establish completed Rankin–Selberg functional equations over `F` with no zeros on `Re(s) >= 1`.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/ordinary_galois_base_change_companions_v201.pdf` | Frozen `v201` manuscript PDF (19 pages) |
| `paper/ordinary_galois_base_change_companions.tex` | Public LaTeX source for `v201` |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization (`OrdinaryBaseChange`, `29` unconditional `PROVED` declarations across `16` `.lean` files, `0` custom axioms) |
| `comparator/` | Sandboxed `lake comparator` challenge file (`Challenge.lean`), configuration (`comparator.json`), and verification guide (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, repository metadata, and frozen statement digest |

## Lean 4 Verification Scope

- **Scope (`29` unconditional `PROVED` declarations, `0` conditional `PROVED GIVEN`, `0` custom axioms; Theorems A–D and Propositions 2.1, 3.1, 4.1, 5.1 kept in paper):** Key group-theoretic, combinatorial, and algebraic steps of the proofs are verified in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) and checked with `lake comparator` using `nanoda 0.4.32`, including the normal-subgroup, commutator, and invariant-subspace steps in Proposition 2.1; the simple-spectrum steps of Section 2.2; the numerical choices of Sections 2.3, 3.1, and 3.2; the odd degree of `B` in Section 3.3; the recovery of monodromy strings and weights at infinity in Sections 5.1 and 5.2; the positivity step for companions in Section 6.3; and the determinant identity in the proof of Lemma 8.1. See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`comparator/README.md`](comparator/README.md) for verification instructions and theorem-by-theorem mappings.

## How to Verify

From the repository root:

```bash
sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS
(cd lean && bash scripts/check.sh)
```

For the sandboxed comparator check, see [`comparator/README.md`](comparator/README.md).

## License

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).
