-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Multiset.Bind
public import Mathlib.Basic.Real.Basic

/-!
# Definitions

Shared definitions for the Lean statements of the paper
*Galois base change after an odd-degree extension for ordinary forms with large residual image
and companions over CM fields*.

* `elemMat i j` is the matrix unit `E_{ij}` of §2.1 (entry `1` at `(i, j)`, `0` elsewhere).
* `segPoints c k` is the support of one centered string of §5.1: the `k + 1` real exponents
  `c - k/2, c - k/2 + 1, …, c + k/2`, with center `c`.
* `stringSupport S` is the multiset union of the supports of a multiset `S` of strings, each
  string given by its center and its length `k` (so `k + 1` points).
* `intervalSet N h` is the set `I_h` of §3.2: the `h` consecutive residues from `(N - h + 1)/2`
  to `(N + h - 1)/2` modulo `N`.
* `residueSet N n` is the set `𝓑` of §3.2.
* `blockCyclic f A` is the cyclic operator of Lemma 8.1 on `f` copies of a `d`-dimensional
  space: it sends copy `i` identically to copy `i + 1` for `i < f - 1`, and copy `f - 1` to
  copy `0` by the return map `A`.
-/

@[expose] public section

namespace OrdinaryBaseChange

/-- The matrix unit `E_{ij}` of §2.1. -/
def elemMat {n : ℕ} {K : Type*} [Zero K] [One K] (i j : Fin n) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun a b => if a = i ∧ b = j then 1 else 0

/-- The real exponents of one centered string of §5.1, with center `c` and `k + 1` points
`c - k/2, c - k/2 + 1, …, c + k/2`. -/
noncomputable def segPoints (c : ℝ) (k : ℕ) : Multiset ℝ :=
  (Multiset.range (k + 1)).map fun (i : ℕ) => c - (k : ℝ) / 2 + (i : ℝ)

/-- The support of a multiset of strings (center, length): the multiset union of their points. -/
noncomputable def stringSupport (S : Multiset (ℝ × ℕ)) : Multiset ℝ :=
  S.bind fun s => segPoints s.1 s.2

/-- The set `I_h` of §3.2: the `h` consecutive residues from `(N - h + 1)/2` to
`(N + h - 1)/2` modulo `N` (natural-number division; `N` odd and `h` even in the paper). -/
def intervalSet (N h : ℕ) : Finset (ZMod N) :=
  (Finset.range h).image fun i => (((N - h + 1) / 2 + i : ℕ) : ZMod N)

/-- The set `𝓑` of residues modulo `N` of §3.2:
`I_2` for `n = 2`; `{1, 2, N - 3} ∪ I_{n-3}` for odd `n > 2`;
`{1, 2, 3, N - 6} ∪ I_{n-4}` for even `n > 2`. -/
def residueSet (N n : ℕ) : Finset (ZMod N) :=
  if n = 2 then intervalSet N 2
  else if n % 2 = 1 then {1, 2, ((N - 3 : ℕ) : ZMod N)} ∪ intervalSet N (n - 3)
  else {1, 2, 3, ((N - 6 : ℕ) : ZMod N)} ∪ intervalSet N (n - 4)

/-- The cyclic operator of Lemma 8.1 on `f` copies of a `d`-dimensional space, indexed by
`Fin f × Fin d`: copy `i` maps identically to copy `i + 1` for `i + 1 < f`, and the last copy
maps to copy `0` by the return map `A`. (In matrix terms the column of `(i, b)` has its entries
in the rows of copy `i + 1`, or in the rows of copy `0` for the last copy.) -/
def blockCyclic {R : Type*} [Zero R] [One R] {d : ℕ} (f : ℕ) (A : Matrix (Fin d) (Fin d) R) :
    Matrix (Fin f × Fin d) (Fin f × Fin d) R :=
  Matrix.of fun x y =>
    if x.1.val = y.1.val + 1 then (if x.2 = y.2 then 1 else 0)
    else if x.1.val = 0 ∧ y.1.val + 1 = f then A x.2 y.2
    else 0

end OrdinaryBaseChange
