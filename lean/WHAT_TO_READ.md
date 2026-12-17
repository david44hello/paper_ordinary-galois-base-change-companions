# What to read

This folder proves in Lean 4 selected steps of the paper's proofs that can be stated with Lean's mathematical library (Mathlib): group theory and the invariant-subspace argument for the residual image (§2.1), simple spectra (§2.2), the choice of scalars and exponents (§2.3), the numerical choices of §3.1 and §3.2, the odd degree of B (§3.3), two algebraic steps of Proposition 4.1, the cyclic fixed field of §4.2, the recovery of monodromy strings (§5.1) and of the weights at infinity (§5.2), the positivity of the companions (§6.3), the degrees of the tower (§7.1), the intermediate fields of §7.2, the Euler factor of a cycle used in §§5.2, 6.2 and 8.2, and the determinant identity in the proof of Lemma 8.1. Theorems A, B, C and D themselves are not formalized: they concern regular algebraic cuspidal automorphic representations, their Galois representations, base change and Rankin–Selberg L-functions, which are not in Mathlib. Every Lean theorem here is proved outright, with its hypotheses stated in full. No result of another paper is assumed, and the Lean files contain no axioms of their own.

The paper's claims are listed in [CLAIM_MAP.tsv](CLAIM_MAP.tsv): the Lean theorem for each formalized step, or what is outside the formalization. The statements are in [OrdinaryBaseChange/Paper/Statements.lean](OrdinaryBaseChange/Paper/Statements.lean) and the shared definitions in [OrdinaryBaseChange/Defs.lean](OrdinaryBaseChange/Defs.lean): the matrix units `E_ij`, the strings and their supports of §5.1, the sets `I_h` and `𝓑` of §3.2, and the cyclic operator of Lemma 8.1. [AUDIT.md](AUDIT.md) lists the axioms Lean reports for each theorem: only `propext`, `Classical.choice` and `Quot.sound`.

## Proved

- `prop_2_1_normal_contains` (§2.1): if a normal subgroup S of Q is a simple group with trivial centralizer in Q, every nontrivial normal subgroup of Q contains S.
- `prop_2_1_derived` (§2.1): if S ≤ N, S is perfect and every commutator of Q lies in S, then [N, N] = S.
- `prop_2_1_perfect_center` (§2.1): in a perfect group, a subgroup that generates the group together with the center has derived subgroup the whole group.
- `prop_2_1_sl_invariant` (§2.1, enormity): over a field in which 2 and n ≥ 2 are nonzero, a nonzero subspace of trace-zero n × n matrices that is stable under conjugation by 1 + E_ij and 1 − E_ij for all i ≠ j contains every trace-zero matrix.
- `sec_2_2_factor_one` (§2.2): a surjective homomorphism from a finite product of groups onto a noncommutative simple group kills all but exactly one coordinate.
- `sec_2_2_simultaneous_orbit` (§2.2): for finitely many surjections from one group onto the same noncommutative simple group S and any s ∈ S, one element maps in every coordinate to the image of s under an automorphism of S (repeated kernels allowed).
- `sec_2_2_distinct_powers` (§2.2; proof of Proposition 4.1): if (t²)^m ≠ 1 for 0 < m < n in a commutative group, then t^(n−1), t^(n−3), …, t^(1−n) are distinct and their product is 1.
- `sec_2_2_primitive_diagonal` (§2.2): for a generator u of the units of a finite field of characteristic p > 2(n + 1), the entries u^(n−1), u^(n−3), …, u^(1−n) are distinct with product 1.
- `sec_2_3_scalar_value` (§2.3): c^n ≠ 1 for a generator c of (ℤ/p)^× and 1 ≤ n < p − 1.
- `sec_2_3_exponent` (§2.3): for a prime p > n some exponent is divisible by n! and congruent to 1 modulo p.
- `sec_3_1_q_choice` (§3.1): for a prime q ≡ 1 mod 4Nn, −1 is a square modulo q and ℤ/q has exactly n n-th roots of unity.
- `sec_3_1_legendre_invariants` (§3.1): the Weierstrass curve y² = x(x − 1)(x − b) over ℤ has Δ = 16 b² (b − 1)² and c₄ = 16 (b² − b + 1); at an odd prime ℓ dividing b exactly once, Δ has ℓ-adic valuation 2 and ℓ does not divide c₄.
- `sec_3_1_trace_zero` (§3.1): for a prime z ≡ 3 mod 4, the sum over x ∈ ℤ/z of the quadratic character of x(x − 1)(x + 1) is 0.
- `sec_3_2_residue_set` (§3.2): for odd N > 100n + 100 and n ≥ 2, the set 𝓑 has n elements with sum 0 modulo N, and the residues outside −𝓑 together with n zeros are N exponents with sum 0 modulo N.
- `sec_3_2_quotient_power` (§3.2): x^n a^(−2m) = (x a^(1−n))^n with m = n(n − 1)/2, in any commutative group.
- `sec_3_3_odd_degree` (§3.3): for a finite Galois extension J/K and a Sylow 2-subgroup P of its Galois group, the fixed field of P has odd degree over K.
- `prop_4_1_commutator` (proof of Proposition 4.1): u(x) c u(−x) c = u(2x) for c = diag(1, −1) and u(x) the upper unipotent 2 × 2 matrix, over any commutative ring.
- `prop_4_1_sym_spectrum` (proof of Proposition 4.1): for a prime q > 2n the numbers n − 1 − 2i (0 ≤ i < n) are distinct modulo q, and for 0 ≤ i with i + 1 < n the steps i + 1 and n − 1 − i are nonzero modulo q.
- `sec_4_2_cyclic_fixed` (§4.2): for a finite Galois extension Z/K and σ in its Galois group, Z is Galois over the fixed field of ⟨σ⟩, with cyclic Galois group.
- `sec_5_1_nested` (§5.1): two strings whose exponents differ by integers and whose centers lie in (−1/2, 1/2) are nested.
- `sec_5_1_strings_determined` (§5.1): a finite multiset of strings with centers in (−1/2, 1/2) is determined by the multiset of its exponents.
- `sec_5_2_elementary_solvable` (§5.2): every subgroup of the product of a cyclic group and a finite p-group is solvable.
- `sec_5_2_gamma_shifts` (§5.2): two finite multisets A, B of real numbers are equal when, at every real x, the number of a ∈ A with x ∈ −a − ℕ equals the number of b ∈ B with x ∈ −b − ℕ (equal pole multiplicities of the gamma products).
- `sec_5_2_angular_recovery` (§5.2): if m exceeds twice every absolute angular integer, the pooled multisets of |k + m_v|, with m_v = m at one place v₀ and 0 elsewhere, determine the signed multiset of angular integers at v₀.
- `sec_6_3_positivity` (§6.3): for representations P, B of a group with a topology on finite-dimensional spaces over a field, with P semisimple, there is an open normal subgroup K of finite index such that, for every open normal subgroup H of finite index with HK the whole group, a splitting P|H ≅ B|H ⊕ U by a representation U of H comes from a semisimple representation D of the whole group with P ≅ B ⊕ D through the same splitting.
- `sec_7_1_odd_unbounded` (§7.1): odd degrees divisible by 3 have odd prefix products of size at least 3^j.
- `sec_7_2_subfield` (§7.2): for intermediate fields U and V of a field extension with V finite Galois, every intermediate field Z with U ≤ Z ≤ UV equals U V₀ for an intermediate field V₀ ≤ V (namely V₀ = Z ∩ V). The paper's disjointness of V from U is not needed.
- `sec_8_2_euler_factor` (§§5.2, 6.2 and 8.2): for the cyclic operator C on f ≥ 1 copies with return map A, over any commutative ring, det(1 − xC) = det(1 − x^f A).
- `lemma_8_1_det` (proof of Lemma 8.1): for the cyclic operator C on f ≥ 1 copies of a d-dimensional space with return map A, over any commutative ring, det(−C) = (−1)^(df + d(f−1)) det A = det(−A), and det(−tC) = det(−t^f A).

## Not formalized

Theorems A, B, C and D as stated; Propositions 2.1, 3.1, 4.1 and 5.1 and Corollary 4.2 as stated; the Chebotarev arguments of §§2.2, 4.1 and 6.2; adequacy and the cited conditions of [ACC] and [BLGGT]; the Dwork family, Gauss sums and root extraction of §3.2; Moret-Bailly's theorem and the specialization of §3.3; modularity, symmetric powers and ordinary automorphy lifting in §4.1; cyclic ascent and solvable descent in §4.2; local Langlands, Tadić's classification and the functional equations of §§5.1–5.2; Brauer's induction theorem; cyclic base change in §5.3; the attached Galois representations and the local comparison of §§6.2 and 6.4; the field constructions and the automorphy conclusions of §7; and the L-functions, epsilon factors and pole orders of §8. [CLAIM_MAP.tsv](CLAIM_MAP.tsv) names, for each, what is outside the formalization.

## Where Lean takes another route

- The positivity of §6.3 is proved through a minimal linear span of the joint action of the positive and negative parts over open normal subgroups of finite index, instead of Zariski closures and components. The fixed field of the subgroup K plays the role of the component field K₀; the theorem does not identify K with that field. The Galois realization, the existence of the second field H and of the splitting over it, and continuity remain deductions of the paper.
- The invariant-subspace step of §2.1 is stated for any field in which 2 and n are nonzero, which covers the paper's characteristic p > n.
- The group-theoretic steps of §2.1 take the simplicity of S and the triviality of its centralizer as hypotheses; for S = PSL_n(k) these are the facts the paper uses.
- The equality of multisets in §5.2 is deduced from equal pole multiplicities; the step from the functional equation to equal pole multiplicities is not formalized.

## Comparing the statements

The folder [comparator](../comparator) holds `Challenge.lean`, which states the 29 theorems of `OrdinaryBaseChange/Paper/Statements.lean` with their proofs left open, and `comparator.json`, which lists them and permits only the axioms `propext`, `Classical.choice` and `Quot.sound`. `lake comparator` checks that each listed theorem is proved in the library with exactly the challenge's statement and only those axioms. [comparator/README.md](../comparator/README.md) gives the commands.

## How this release was checked

All checks below ran on the same Lean files, with Lean 4.35.0 and Mathlib for Lean 4.35.0.

- `bash scripts/check.sh` from an empty build: exit 0, with the three lines given in [README.md](README.md), and an empty `git status` afterwards.
- `#check` and `#print axioms` for each of the 29 theorems: only `propext`, `Classical.choice` and `Quot.sound`, as in [AUDIT.md](AUDIT.md); [PrintAxioms.lean](PrintAxioms.lean) repeats eight of them.
- The Lean kernel replayed the 13 modules containing declarations. The root module contains imports only.
- The export of the whole library (32,906 declaration records including dependencies) was checked by seven checker runs: `leanchecker`, `leanchecker-paranoid`, `lean4lean`, `con-leche` and `con-ron`, the NanoDa bundled with the comparator, and NanoDa 0.4.32. All seven passed. The two NanoDa runs use one implementation. `lean4lean` and NanoDa count quotient and inductive declarations differently, so their record counts differ.
- `lake comparator` on the 29 theorems: two runs, both ending with `Your solution is okay!`. The standard run used NanoDa 0.4.32, found as `nanoda_bin` on `PATH`, and Lean's kernel; the `--paranoid` run also used Lean's paranoid kernel, `lean4lean`, the NanoDa bundled with the comparator, `con-leche` and `con-ron`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
