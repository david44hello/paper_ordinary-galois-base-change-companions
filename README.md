# One Odd-Degree Step Unlocks Galois Base Change in Every Rank

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v2  
**Permanent record:** https://mathpreprints.org/KRJWT.ZOLOQ  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25562890  
**Zenodo (all versions):** https://doi.org/10.5281/zenodo.25318503  
**Hexagon:** https://hexagonmath.org/2612.03351  

## Summary

For a CM number field `F` and `n >= 2`, we prove strong cuspidal base change in every rank after a single totally real odd-degree extension `B/ℚ`, independent of the lift, its weights, and its ramification, for every regular algebraic cuspidal representation of `GL_n` over `F` whose Galois representation at one prime `p > 2(n+1)` is ordinary with large residual image (`SL_n(k)` and non-CM projective field), without self-duality or conjugate self-duality. Base change holds over every CM extension `X` of `FB` whose normal closure over `FB` is solvable over `X` (including every CM Galois extension of `FB`), matching full local parameters including monodromy at every place. Under ordinary automorphy lifting hypotheses we also construct genuine semisimple companions over `F` at every coefficient prime, build one odd-degree tower serving all such residual data simultaneously, and establish completed Rankin–Selberg functional equations over `F` with no zeros on `Re(s) >= 1`.

## Repository Contents

- `paper/ordinary_galois_base_change_companions_v2.pdf` — Frozen `v2` manuscript PDF (19 pages).
- `paper/ordinary_galois_base_change_companions_v2.tex` — Standalone public LaTeX source for `v2`.
- `lean/`, `comparator/` — Pure-Mathlib Lean 4 companion and `lake comparator` challenge harness (pinned at tag [`v2`](https://github.com/david44hello/paper_ordinary-galois-base-change-companions/tree/v2/lean), Apache License 2.0).

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_ordinary-galois-base-change-companions/tree/v2/lean (checked with `lake comparator` using `nanoda` 0.4.32). All 29 checked statements (29 abstract pure-Mathlib group-theoretic, combinatorial, and algebraic lemmas proved under their explicit hypotheses: normal-subgroup, commutator, and invariant-subspace lemmas for Section 2.1, simple-spectrum lemmas for Section 2.2, numerical choices for Sections 2.3, 3.1, and 3.2, the odd-degree lemma for Section 3.3, commutator and cyclic fixed-field lemmas for Section 4, monodromy-string and gamma-shift recovery for Sections 5.1 and 5.2, the positivity lemma for Section 6.3, odd unbounded degrees and subfields for Section 7, and the Euler-factor and determinant identities for Section 8) are proved unconditionally using only Lean's three standard axioms. Instantiation of the abstract group-theoretic hypotheses for the paper's specific linear groups in Section 2.1 including trivial centralizer and generation with the center, Theorems A–D, Propositions 2.1, 3.1, 4.1, and 5.1, Corollary 4.2, Lemma 8.1, and the automorphic, Galois-representation, Chebotarev, Gauss-sum, and analytic Rankin–Selberg arguments are not formalized as stated.

## License

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 11:32:50 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981310** (`2026-12-23 13:40:58 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
