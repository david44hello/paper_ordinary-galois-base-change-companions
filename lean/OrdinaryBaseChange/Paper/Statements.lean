-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OrdinaryBaseChange.Defs
public import OrdinaryBaseChange.Proofs.Simultaneous
public import OrdinaryBaseChange.Proofs.Step2
public import OrdinaryBaseChange.Proofs.Residues
public import OrdinaryBaseChange.Proofs.OrderSteps
public import OrdinaryBaseChange.Proofs.GroupSteps
public import OrdinaryBaseChange.Proofs.SlInvariant
public import OrdinaryBaseChange.Proofs.SmallSteps
public import OrdinaryBaseChange.Proofs.Strings
public import OrdinaryBaseChange.Proofs.Gamma
public import OrdinaryBaseChange.Proofs.Effectivity
public import OrdinaryBaseChange.Proofs.Cyclic
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Subgroup.Center
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.GroupTheory.Subgroup.Simple
public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Index
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
public import Mathlib.RingTheory.RootsOfUnity.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RepresentationTheory.Semisimple
public import Mathlib.Topology.Algebra.Group.Basic

/-!
# Statements

One theorem per formalized claim of the paper
*Galois base change after an odd-degree extension for ordinary forms with large residual image
and companions over CM fields*. Each docstring names the section of the paper.

Theorems A, B, C and D concern regular algebraic cuspidal automorphic representations, their
Galois representations, base change and Rankin–Selberg functions, which are beyond Lean's library.
What is formalized here are the group-theoretic, linear-algebraic, number-theoretic and
combinatorial steps of their proofs. `CLAIM_MAP.tsv` records what is outside the formalization.
-/

@[expose] public section

namespace OrdinaryBaseChange

/-! ## §2.1 Passage to the compositum of CM fields -/

/-- Proposition 2.1, proof (§2.1): let `S` be a normal subgroup of `Q` that is a simple group and
has trivial centralizer in `Q`. Then every nontrivial normal subgroup of `Q` contains `S`
("any nontrivial normal subgroup of the projective image must therefore contain `S`, by commuting
with `S`"). -/
theorem prop_2_1_normal_contains {Q : Type*} [Group Q] (S : Subgroup Q) [S.Normal]
    (hS : IsSimpleGroup S) (hcent : Subgroup.centralizer (S : Set Q) = ⊥)
    (N : Subgroup Q) [N.Normal] (hN : N ≠ ⊥) : S ≤ N :=
  prop_2_1_normal_contains_proof S hS hcent N hN

/-- Proposition 2.1, proof (§2.1): if `S ≤ N`, `S` is perfect and every commutator of `Q` lies in
`S` (the quotient by `S` is abelian), then the derived subgroup of `N` is `S` ("the derived
projective image on `G_𝒞` is `S` since the quotient by `S` is abelian"). -/
theorem prop_2_1_derived {Q : Type*} [Group Q] (S N : Subgroup Q) (hSN : S ≤ N)
    (hperf : ⁅S, S⁆ = S) (hab : ⁅(⊤ : Subgroup Q), ⊤⁆ ≤ S) : ⁅N, N⁆ = S :=
  prop_2_1_derived_proof S N hSN hperf hab

/-- Proposition 2.1, proof (§2.1): in a perfect group `P`, a subgroup `H` that generates `P`
together with the center has derived subgroup `P`, hence equals `P` ("multiplication by the
center gives the entire special linear group, so perfectness gives equality already"). -/
theorem prop_2_1_perfect_center {P : Type*} [Group P] (hperf : ⁅(⊤ : Subgroup P), ⊤⁆ = (⊤ : Subgroup P))
    (H : Subgroup P) (hHZ : H ⊔ Subgroup.center P = ⊤) : ⁅H, H⁆ = (⊤ : Subgroup P) :=
  prop_2_1_perfect_center_proof hperf H hHZ

/-- Proposition 2.1, proof, enormity (§2.1, last condition of [ACC, Definition 6.2.29]): over a
field in which `2` and `n` are nonzero (the paper's field has characteristic `p > n ≥ 2`), a
nonzero subspace of the trace-zero matrices that is stable under conjugation by `1 + E_{ij}` and
by its inverse `1 - E_{ij}` for all `i ≠ j` contains every trace-zero matrix ("any nonzero
invariant subspace of `𝔰𝔩_n` is … the whole space"). -/
theorem prop_2_1_sl_invariant {K : Type*} [Field K] {n : ℕ} (hn : 2 ≤ n)
    (h2 : (2 : K) ≠ 0) (hnK : (n : K) ≠ 0)
    (W : Submodule K (Matrix (Fin n) (Fin n) K)) (htr : ∀ x ∈ W, Matrix.trace x = 0)
    (hne : W ≠ ⊥)
    (hstab : ∀ i j : Fin n, i ≠ j → ∀ x ∈ W,
      (1 + elemMat i j) * x * (1 - elemMat i j) ∈ W ∧
        (1 - elemMat i j) * x * (1 + elemMat i j) ∈ W) :
    ∀ m : Matrix (Fin n) (Fin n) K, Matrix.trace m = 0 → m ∈ W :=
  prop_2_1_sl_invariant_proof hn h2 hnK W htr hne hstab

/-! ## §2.2 Simultaneous simple spectra -/

/-- §2.2: a surjective homomorphism from a finite product of groups onto a simple group that is
not commutative factors through exactly one coordinate ("a surjection from a product of simple
groups to `S` factors through exactly one coordinate, since the factor images are commuting
normal subgroups"). -/
theorem sec_2_2_factor_one {ι : Type*} [Fintype ι] [DecidableEq ι] {G : ι → Type*}
    [∀ i, Group (G i)] {S : Type*} [Group S] [IsSimpleGroup S]
    (hnab : ∃ a b : S, a * b ≠ b * a) (φ : (∀ i, G i) →* S) (hφ : Function.Surjective φ) :
    ∃! i : ι, ∀ j : ι, j ≠ i → ∀ g : G j, φ (Pi.mulSingle j g) = 1 :=
  sec_2_2_factor_one_proof hnab φ hφ

/-- §2.2: for finitely many surjections `ρ_i` from one group onto the same noncommutative simple group
`S` and any `s ∈ S`, a single element maps in every coordinate to an image of `s` under an
automorphism of `S` ("the derived group of the joint projective image is a subdirect product of
copies of `S`. It is a product of independent diagonals up to automorphisms"; "In each independent
copy use the class of …"; "Lift the selected tuple"). Repeated kernels are allowed. -/
theorem sec_2_2_simultaneous_orbit {Γ S ι : Type*} [Group Γ] [Group S] [IsSimpleGroup S]
    [Fintype ι] (hnab : ∃ a b : S, a * b ≠ b * a)
    (ρ : ι → Γ →* S) (hρ : ∀ i, Function.Surjective (ρ i)) (s : S) :
    ∃ x : Γ, ∀ i, ∃ e : S ≃* S, ρ i x = e s :=
  sec_2_2_simultaneous_orbit_proof hnab ρ hρ s

/-- §2.2 (and the symmetric spectrum in the proof of Proposition 4.1): if no power `(t²)^m` with
`0 < m < n` is trivial, then the `n` elements `t^{n-1}, t^{n-3}, …, t^{1-n}` are pairwise distinct
and their product is `1`. -/
theorem sec_2_2_distinct_powers {G : Type*} [CommGroup G] (t : G) (n : ℕ)
    (ht : ∀ m : ℕ, 0 < m → m < n → (t ^ 2) ^ m ≠ 1) :
    Function.Injective (fun i : Fin n => t ^ ((n : ℤ) - 1 - 2 * (i : ℤ))) ∧
      ∏ i : Fin n, t ^ ((n : ℤ) - 1 - 2 * (i : ℤ)) = 1 :=
  sec_2_2_distinct_powers_proof t n ht

/-- §2.2: for a generator `u` of the multiplicative group of a finite field of characteristic
`p > 2(n+1)`, the determinant-one diagonal entries `u^{n-1}, u^{n-3}, …, u^{1-n}` are distinct
("These are distinct") and have product one. -/
theorem sec_2_2_primitive_diagonal {k : Type*} [Field k] [Fintype k] {p n : ℕ} [Fact p.Prime]
    [CharP k p] (hp : 2 * (n + 1) < p) (u : kˣ) (hu : ∀ x : kˣ, x ∈ Subgroup.zpowers u) :
    Function.Injective (fun i : Fin n => u ^ ((n : ℤ) - 1 - 2 * (i : ℤ))) ∧
      ∏ i : Fin n, u ^ ((n : ℤ) - 1 - 2 * (i : ℤ)) = 1 :=
  sec_2_2_primitive_diagonal_proof hp u hu

/-! ## §2.3 A scalar and irreducibility on open subgroups -/

/-- §2.3: the `n`th power of a generator of `(ℤ/p)ˣ` is nontrivial when `1 ≤ n < p - 1` ("The value
remains nontrivial since `p - 1 > n`"). -/
theorem sec_2_3_scalar_value {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 0 < n) (hp : n < p - 1)
    (c : (ZMod p)ˣ) (hc : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers c) : c ^ n ≠ 1 :=
  sec_2_3_scalar_value_proof hn hp c hc

/-- §2.3, proof of irreducibility on open subgroups: for a prime `p > n` there is an exponent
divisible by `n!` and congruent to `1` modulo `p` ("take a power divisible by `n!` and congruent
to one modulo `p`"). -/
theorem sec_2_3_exponent {p n : ℕ} (hp : p.Prime) (hn : n < p) :
    ∃ e : ℕ, n.factorial ∣ e ∧ e % p = 1 :=
  sec_2_3_exponent_proof hp hn

/-! ## §3.1 The two levels -/

/-- §3.1: for a prime `q ≡ 1 (mod 4Nn)`, `-1` is a square modulo `q` ("`-1` is square") and
`ℤ/q` contains exactly `n` `n`th roots of unity ("`k_q = 𝔽_q` and `μ_n ⊂ k_q`"). -/
theorem sec_3_1_q_choice {q N n : ℕ} [Fact q.Prime] (hn : 0 < n) (hN : 0 < N)
    (hq : q % (4 * N * n) = 1) :
    IsSquare (-1 : ZMod q) ∧ Nat.card (rootsOfUnity n (ZMod q)) = n :=
  sec_3_1_q_choice_proof hn hN hq

/-- §3.1: the curve `y² = x(x-1)(x-b)` (Weierstrass coefficients `a₂ = -(1+b)`, `a₄ = b`, the
others zero) has discriminant `16 b² (b-1)²` and `c₄ = 16 (b² - b + 1)`; at an odd prime `ℓ`
with `v_ℓ(b) = 1` the discriminant has valuation two and `c₄` is a unit ("the discriminant has
valuation two and `c₄` is a unit"). -/
theorem sec_3_1_legendre_invariants (b : ℤ) :
    (⟨0, -(1 + b), 0, b, 0⟩ : WeierstrassCurve ℤ).Δ = 16 * b ^ 2 * (b - 1) ^ 2 ∧
      (⟨0, -(1 + b), 0, b, 0⟩ : WeierstrassCurve ℤ).c₄ = 16 * (b ^ 2 - b + 1) ∧
      ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 → (ℓ : ℤ) ∣ b → ¬ (ℓ : ℤ) ^ 2 ∣ b →
        padicValInt ℓ (⟨0, -(1 + b), 0, b, 0⟩ : WeierstrassCurve ℤ).Δ = 2 ∧
          ¬ (ℓ : ℤ) ∣ (⟨0, -(1 + b), 0, b, 0⟩ : WeierstrassCurve ℤ).c₄ :=
  sec_3_1_legendre_invariants_proof b

/-- §3.1: at a prime `z ≡ 3 (mod 4)` with `b ≡ -1`, the curve `y² = x(x-1)(x-b) = x(x-1)(x+1)`
has trace zero: the sum over `x` of the quadratic character of `x(x-1)(x+1)` vanishes ("At `z`
the trace is zero by pairing `x` and `-x`"). -/
theorem sec_3_1_trace_zero {z : ℕ} [Fact z.Prime] (hz : z % 4 = 3) :
    ∑ x : ZMod z, quadraticChar (ZMod z) (x * (x - 1) * (x + 1)) = 0 :=
  sec_3_1_trace_zero_proof hz

/-! ## §3.2 The two determinant corrections -/

/-- §3.2: for odd `N > 100n + 100` and `n ≥ 2`, the set `𝓑` consists of `n` residues with sum `0`
modulo `N`, and the exponents `a₁, …, a_N` (all residues outside `-𝓑`, once each, together with
`n` zeros) are `N` in number with sum `0` modulo `N` ("Their sum vanishes modulo `N`"). -/
theorem sec_3_2_residue_set {N n : ℕ} [NeZero N] (hN : Odd N) (hn : 2 ≤ n)
    (hNn : 100 * n + 100 < N) :
    (residueSet N n).card = n ∧ ∑ b ∈ residueSet N n, b = 0 ∧
      (Finset.univ \ (residueSet N n).image Neg.neg).card + n = N ∧
      ∑ a ∈ Finset.univ \ (residueSet N n).image Neg.neg, a = 0 :=
  sec_3_2_residue_set_proof hN hn hNn

/-- §3.2: with `m = n(n-1)/2`, the quotient of determinants `x^n a^{-2m}` is the `n`th power
`(x a^{1-n})^n` ("the quotient is the reduction of `x^n a^{-2m} = (x a^{1-n})^n`"). -/
theorem sec_3_2_quotient_power {G : Type*} [CommGroup G] (x a : G) (n : ℕ) :
    x ^ n * a ^ (-(2 * ((n * (n - 1) / 2 : ℕ) : ℤ))) = (x * a ^ (1 - (n : ℤ))) ^ n :=
  sec_3_2_quotient_power_proof x a n

/-! ## §3.3 Local preparation and specialization -/

/-- §3.3, end of the proof of Proposition 3.1: for a finite Galois extension `J/K` and a Sylow
`2`-subgroup `P` of its Galois group, the fixed field `B = J^P` has odd degree over `K` ("the
degree of `B/ℚ` is odd"). -/
theorem sec_3_3_odd_degree {K J : Type*} [Field K] [Field J] [Algebra K J]
    [FiniteDimensional K J] [IsGalois K J] (P : Sylow 2 (J ≃ₐ[K] J)) :
    Odd (Module.finrank K (IntermediateField.fixedField (P : Subgroup (J ≃ₐ[K] J)))) :=
  sec_3_3_odd_degree_proof P

/-! ## §4.1 The ordinary comparison -/

/-- Proposition 4.1, proof: commuting the elementary matrix `u(x)` with the complex conjugation
`c = diag(1, -1)` gives `u(2x)`: `u(x) c u(x)⁻¹ c⁻¹ = u(2x)`, where `u(x)⁻¹ = u(-x)` and
`c⁻¹ = c` ("Commuting a lift of either elementary matrix `u(x)` with this conjugation gives
`u(2x)`"). -/
theorem prop_4_1_commutator {R : Type*} [CommRing R] (x : R) :
    !![1, x; 0, 1] * !![1, 0; 0, -1] * !![1, -x; 0, 1] * !![1, 0; 0, -1] =
      (!![1, 2 * x; 0, 1] : Matrix (Fin 2) (Fin 2) R) :=
  prop_4_1_commutator_proof x

/-- Proposition 4.1, proof: for a prime `q > 2n`, the eigenvalues `n - 1 - 2i` (`0 ≤ i < n`) of the
bracket of the raising and lowering operators on binary monomials of degree `n - 1` are distinct
modulo `q`, and the steps `i + 1` and `n - 1 - i` (`i + 1 < n`) are nonzero modulo `q` ("Their
bracket has distinct eigenvalues `n-1-2i` modulo `q`"; "by the nonzero steps"). -/
theorem prop_4_1_sym_spectrum {q n : ℕ} [Fact q.Prime] (hq : 2 * n < q) :
    Function.Injective (fun i : Fin n => (((n : ℤ) - 1 - 2 * (i : ℤ) : ℤ) : ZMod q)) ∧
      ∀ i : ℕ, i + 1 < n → ((i + 1 : ℕ) : ZMod q) ≠ 0 ∧ ((n - 1 - i : ℕ) : ZMod q) ≠ 0 :=
  prop_4_1_sym_spectrum_proof hq

/-! ## §4.2 Cyclic ascent and solvable descent -/

/-- §4.2: for a finite Galois extension `Z/K` and `σ ∈ Gal(Z/K)`, the fixed field `T` of `⟨σ⟩` has
`Z/T` Galois with cyclic Galois group ("`T = Z^{⟨σ|_Z⟩}` … `Z/T` cyclic"). -/
theorem sec_4_2_cyclic_fixed {K Z : Type*} [Field K] [Field Z] [Algebra K Z]
    [FiniteDimensional K Z] [IsGalois K Z] (σ : Z ≃ₐ[K] Z) :
    IsGalois (IntermediateField.fixedField (Subgroup.zpowers σ)) Z ∧
      IsCyclic (Z ≃ₐ[IntermediateField.fixedField (Subgroup.zpowers σ)] Z) :=
  sec_4_2_cyclic_fixed_proof σ

/-! ## §5.1 Restricting the finite parameters -/

/-- §5.1: two strings with centers in `(-1/2, 1/2)` whose exponents differ by integers are nested
("Thus the intervals are nested"). -/
theorem sec_5_1_nested (c c' : ℝ) (k k' : ℕ) (hc : |c| < 1 / 2) (hc' : |c'| < 1 / 2)
    (hz : ∃ z : ℤ, c - (k : ℝ) / 2 - (c' - (k' : ℝ) / 2) = z) :
    segPoints c k ≤ segPoints c' k' ∨ segPoints c' k' ≤ segPoints c k :=
  sec_5_1_nested_proof c c' k k' hc hc' hz

/-- §5.1: a multiset of strings with all centers in `(-1/2, 1/2)` is determined by its support,
including multiplicities ("the underlying semisimple Weil representation … uniquely determines
the monodromy strings"; "This recovers every string including multiplicities"). -/
theorem sec_5_1_strings_determined (S T : Multiset (ℝ × ℕ))
    (hS : ∀ s ∈ S, |s.1| < 1 / 2) (hT : ∀ t ∈ T, |t.1| < 1 / 2)
    (h : stringSupport S = stringSupport T) : S = T :=
  sec_5_1_strings_determined_proof S T hS hT h

/-! ## §5.2 Separating the embeddings by angular twists -/

open scoped Classical in
/-- §5.2: if `∏_{a ∈ A} Γ_ℂ(s + a)` and `∏_{b ∈ B} Γ_ℂ(s + b)` have the same pole multiplicity at
every real `x` — the multiplicity counts `a ∈ A` with `x = -a - k` for some `k ∈ ℕ` — then
`A = B` ("the least unmatched gamma shift would give an uncancelled pole or zero at its negative
after cancellation of common factors"). -/
theorem sec_5_2_gamma_shifts (A B : Multiset ℝ)
    (h : ∀ x : ℝ, (A.filter fun a => ∃ k : ℕ, x = -a - k).card =
      (B.filter fun b => ∃ k : ℕ, x = -b - k).card) : A = B :=
  sec_5_2_gamma_shifts_proof A B h

/-- §5.2: with an angular twist `m` at one place `v₀` and none elsewhere, where `m` exceeds twice
every absolute angular integer, the pooled multisets of the shifts `|k + m_v|` determine the
signed multiset of angular integers at `v₀` ("the shifted entries at `v` are positive and
separated from every other place. Subtraction of `m_v` recovers equality of the signed
multisets there"). -/
theorem sec_5_2_angular_recovery {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K K' : ι → Multiset ℤ) (v₀ : ι) (m : ℤ) (hm : ∀ v, ∀ k ∈ K v + K' v, 2 * |k| < m)
    (h : ∑ v, (K v).map (fun k => |k + if v = v₀ then m else 0|) =
      ∑ v, (K' v).map (fun k => |k + if v = v₀ then m else 0|)) :
    K v₀ = K' v₀ :=
  sec_5_2_angular_recovery_proof K K' v₀ m hm h

/-- §5.2 (integral Brauer induction): every subgroup of the product of a cyclic group and a finite
`p`-group is solvable ("Each elementary group is a product of a cyclic group and a group of
prime-power order, hence nilpotent. Its subgroups are nilpotent and therefore solvable"). -/
theorem sec_5_2_elementary_solvable {C P : Type*} [Group C] [IsCyclic C] [Group P] [Finite P]
    {p : ℕ} [Fact p.Prime] (hP : IsPGroup p P) (H : Subgroup (C × P)) : Group.IsSolvable H :=
  sec_5_2_elementary_solvable_proof hP H

/-! ## §6.3 Positivity -/

/-- §6.3, positivity: let the virtual class be `[P] - [B]` with `P` semisimple. There is an open
normal subgroup `K` of finite index (the paper's component field `K₀`) such that for every open
normal subgroup `H` of finite index with `HK = Γ` (the second field `H'`, linearly disjoint from
`K₀`): if the restriction to `H` of `P` splits as `B ⊕ U` for an actual representation `U` of `H`,
then the splitting is `Γ`-equivariant for a semisimple representation `D` of `Γ` restricting to
`U`. So the virtual class is the actual semisimple class `[D]` ("A negative coefficient … would
remain negative on `H'`, impossible"). The Lean proof uses a minimal linear span of the joint
action instead of Zariski closures. -/
theorem sec_6_3_positivity {Γ k M N V : Type*} [Group Γ] [Field k]
    [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N] [AddCommGroup V] [Module k V]
    [TopologicalSpace Γ] [FiniteDimensional k M] [FiniteDimensional k N]
    (P : Representation k Γ M) (B : Representation k Γ N)
    (hp : Representation.IsSemisimpleRepresentation P) :
    ∃ K : Subgroup Γ, K.Normal ∧ K.FiniteIndex ∧ IsOpen (K : Set Γ) ∧
      ∀ H : Subgroup Γ, H.Normal → H.FiniteIndex → IsOpen (H : Set Γ) → H ⊔ K = ⊤ →
      ∀ (U : Representation k H V) (e : M ≃ₗ[k] N × V),
        (∀ (h : H) x, e (P h x) = (B h (e x).1, U h (e x).2)) →
        ∃ D : Representation k Γ V, Representation.IsSemisimpleRepresentation D ∧
          D.comp H.subtype = U ∧ ∀ g x, e (P g x) = (B g (e x).1, D g (e x).2) :=
  sec_6_3_positivity_proof P B hp

/-! ## §7.1 One tower: construction -/

/-- §7.1: degrees that are odd and divisible by `3` have odd prefix products of size at least
`3^j` ("Joint disjointness gives product degree for every prefix, odd and unbounded"). -/
theorem sec_7_1_odd_unbounded (d : ℕ → ℕ) (hodd : ∀ j, Odd (d j)) (h3 : ∀ j, 3 ∣ d j)
    (j : ℕ) : Odd (∏ i ∈ Finset.range j, d i) ∧ 3 ^ j ≤ ∏ i ∈ Finset.range j, d i :=
  sec_7_1_odd_unbounded_proof d hodd h3 j

/-! ## §7.2 Nonnormal intermediate fields -/

/-- §7.2: let `U` and `V` be intermediate fields of `L/K` with `V/K` finite Galois. Every
intermediate field `Z` with `U ≤ Z ≤ UV` is `U V₀` for an intermediate field `V₀ ≤ V` ("`U ⊆ Z ⊆ UV`
gives `Z = UV₀` for an actual subfield `V₀ ⊆ V`"). The paper also assumes `V` disjoint from `U`;
this statement does not need that hypothesis. -/
theorem sec_7_2_subfield {K L : Type*} [Field K] [Field L] [Algebra K L]
    (U V : IntermediateField K L) [FiniteDimensional K V] [IsGalois K V]
    (Z : IntermediateField K L) (hUZ : U ≤ Z) (hZ : Z ≤ U ⊔ V) :
    ∃ V₀ : IntermediateField K L, V₀ ≤ V ∧ Z = U ⊔ V₀ :=
  sec_7_2_subfield_proof U V Z hUZ hZ

/-! ## §8.2 Lemma 8.1 and the Euler factor of a cycle -/

/-- §§5.2, 6.2, 8.2: for the cyclic operator `C` on `f ≥ 1` copies of a `d`-dimensional space with
return map `A`, over any commutative ring, `det(1 - x C) = det(1 - x^f A)` ("For a cycle of
length `f` use the corresponding upstairs determinant with `X^f`"; "the cyclic determinant gives
the upstairs Euler polynomial at `q_v^{-fs}`"). -/
theorem sec_8_2_euler_factor {R : Type*} [CommRing R] {d : ℕ} (f : ℕ) (hf : 0 < f)
    (A : Matrix (Fin d) (Fin d) R) (x : R) :
    (1 - x • blockCyclic f A).det = (1 - x ^ f • A).det :=
  sec_8_2_euler_factor_proof f hf A x

/-- Lemma 8.1, proof: for the cyclic operator `C` on `f ≥ 1` copies of a `d`-dimensional space
with return map `A`, `det(-C) = (-1)^{df + d(f-1)} det A = det(-A)`; the same holds after the
`s`-twist, which scales `C` by `t` and its return map by `t^f`. -/
theorem lemma_8_1_det {R : Type*} [CommRing R] {d : ℕ} (f : ℕ) (hf : 0 < f)
    (A : Matrix (Fin d) (Fin d) R) :
    (-blockCyclic f A).det = (-1) ^ (d * f + d * (f - 1)) * A.det ∧
      (-blockCyclic f A).det = (-A).det ∧
      ∀ t : R, (-(t • blockCyclic f A)).det = (-(t ^ f • A)).det :=
  lemma_8_1_det_proof f hf A

end OrdinaryBaseChange
