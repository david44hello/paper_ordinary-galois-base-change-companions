-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OrdinaryBaseChange.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Matrix.Basis
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.NoncommRing

/-!
# The trace-zero invariant subspace

From the two conjugations we extract the linear and quadratic coefficients.
The quadratic one isolates a matrix unit. Brackets then propagate it to
all off-diagonal units and all diagonal differences.
-/

public section

namespace OrdinaryBaseChange

open Matrix

variable {K : Type*} [Field K] {n : ℕ}
  (W : Submodule K (Matrix (Fin n) (Fin n) K))

private theorem elem_single (i j : Fin n) : elemMat (K := K) i j = single i j 1 := by
  ext a b
  simp only [elemMat, single, of_apply, eq_comm]

private theorem coefficients (h2 : (2 : K) ≠ 0)
    (E X : Matrix (Fin n) (Fin n) K) (hx : X ∈ W)
    (hp : (1 + E) * X * (1 - E) ∈ W) (hm : (1 - E) * X * (1 + E) ∈ W) :
    E * X - X * E ∈ W ∧ E * X * E ∈ W := by
  constructor
  · apply (W.smul_mem_iff h2).mp
    rw [two_smul, show E * X - X * E + (E * X - X * E) =
        (1 + E) * X * (1 - E) - (1 - E) * X * (1 + E) by noncomm_ring]
    exact W.sub_mem hp hm
  · apply (W.smul_mem_iff h2).mp
    rw [two_smul, show E * X * E + E * X * E =
        X + X - ((1 + E) * X * (1 - E) + (1 - E) * X * (1 + E)) by noncomm_ring]
    exact W.sub_mem (W.add_mem hx hx) (W.add_mem hp hm)

private theorem first_unit (hn : 2 ≤ n) (hnK : (n : K) ≠ 0)
    (htr : ∀ x ∈ W, Matrix.trace x = 0) (hne : W ≠ ⊥)
    (br : ∀ i j : Fin n, i ≠ j → ∀ x ∈ W, single i j 1 * x - x * single i j 1 ∈ W)
    (pick : ∀ i j : Fin n, i ≠ j → ∀ x ∈ W, x j i ≠ 0 → single i j 1 ∈ W) :
    ∃ i j : Fin n, i ≠ j ∧ single i j 1 ∈ W := by
  by_contra h
  have off (i j : Fin n) (hij : i ≠ j) (x) (hx : x ∈ W) : x i j = 0 := by
    by_contra hnz
    exact h ⟨j,i,hij.symm,pick j i hij.symm x hx hnz⟩
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  let r : Fin n := ⟨0, by omega⟩
  have diag_eq (i : Fin n) : x i i = x r r := by
    by_cases hi : r = i
    · rw [hi]
    · have he := off r i hi _ (br r i hi x hx)
      simpa [sub_eq_zero] using he
  have hz : (n : K) * x r r = 0 := by
    simpa [Matrix.trace, Matrix.diag, diag_eq] using htr x hx
  have hzero := (mul_eq_zero.mp hz).resolve_left hnK
  apply hx0
  ext i j
  by_cases hij : i = j
  · subst j; exact (diag_eq i).trans hzero
  · exact off i j hij x hx

private theorem all_units (i j : Fin n) (hij' : single i j 1 ∈ W)
    (br : ∀ a b : Fin n, a ≠ b → ∀ x ∈ W, single a b 1 * x - x * single a b 1 ∈ W)
    (pick : ∀ a b : Fin n, a ≠ b → ∀ x ∈ W, x b a ≠ 0 → single a b 1 ∈ W) :
    ∀ a b : Fin n, a ≠ b → single a b 1 ∈ W := by
  have row (b : Fin n) (hb : i ≠ b) : single i b 1 ∈ W := by
    by_cases hj : j = b
    · rwa [← hj]
    have he := W.neg_mem (br j b hj _ hij')
    simpa [single_mul_single_of_ne _ _ _ _ (Ne.symm hb)] using he
  intro a b hab
  by_cases ha : a = i
  · subst a; exact row b hab
  have col : single a i 1 ∈ W := pick a i ha _ (row a (Ne.symm ha)) (by simp)
  by_cases hb : b = i
  · rwa [hb]
  have he := br a i ha _ (row b (Ne.symm hb))
  simpa [single_mul_single_of_ne _ _ _ _ hab.symm] using he

private theorem trace_zero_span (r : Fin n)
    (units : ∀ i j : Fin n, i ≠ j → single i j 1 ∈ W)
    (br : ∀ i j : Fin n, i ≠ j → ∀ x ∈ W, single i j 1 * x - x * single i j 1 ∈ W)
    (m : Matrix (Fin n) (Fin n) K) (ht : m.trace = 0) : m ∈ W := by
  have diagdiff (i : Fin n) : single i i 1 - single r r 1 ∈ W := by
    by_cases hi : i = r
    · rw [hi, sub_self]; exact W.zero_mem
    simpa using br i r hi _ (units r i (Ne.symm hi))
  have row (i : Fin n) :
      (∑ j, single i j (m i j)) - m i i • single r r 1 ∈ W := by
    have h : ∑ j, (single i j (m i j) -
        if j = i then m i i • single r r 1 else (0 : Matrix (Fin n) (Fin n) K)) ∈ W := by
      apply W.sum_mem
      intro j _
      by_cases hji : j = i
      · subst j
        simpa [smul_sub] using W.smul_mem (m i i) (diagdiff i)
      · simpa [hji] using W.smul_mem (m i j) (units i j (Ne.symm hji))
    simpa [Finset.sum_sub_distrib] using h
  have h := W.sum_mem (t := Finset.univ) (fun i _ => row i)
  change ∑ i, m i i = 0 at ht
  rw [Finset.sum_sub_distrib, ← Finset.sum_smul, ht, zero_smul, sub_zero,
    ← Matrix.matrix_eq_sum_single m] at h
  exact h

/-- The trace-zero matrices have no proper nonzero subspace stable under
both elementary conjugations under the stated characteristic conditions. -/
theorem prop_2_1_sl_invariant_proof {K : Type*} [Field K] {n : ℕ} (hn : 2 ≤ n)
    (h2 : (2 : K) ≠ 0) (hnK : (n : K) ≠ 0)
    (W : Submodule K (Matrix (Fin n) (Fin n) K)) (htr : ∀ x ∈ W, Matrix.trace x = 0)
    (hne : W ≠ ⊥)
    (hstab : ∀ i j : Fin n, i ≠ j → ∀ x ∈ W,
      (1 + elemMat i j) * x * (1 - elemMat i j) ∈ W ∧
        (1 - elemMat i j) * x * (1 + elemMat i j) ∈ W) :
    ∀ m : Matrix (Fin n) (Fin n) K, Matrix.trace m = 0 → m ∈ W := by
  simp only [elem_single] at hstab
  have br (i j : Fin n) (hij : i ≠ j) (x) (hx : x ∈ W) :
      single i j 1 * x - x * single i j 1 ∈ W :=
    (coefficients W h2 _ x hx (hstab i j hij x hx).1 (hstab i j hij x hx).2).1
  have pick (i j : Fin n) (hij : i ≠ j) (x) (hx : x ∈ W) (hne' : x j i ≠ 0) :
      single i j 1 ∈ W := by
    apply (W.smul_mem_iff hne').mp
    simpa using (coefficients W h2 _ x hx (hstab i j hij x hx).1 (hstab i j hij x hx).2).2
  obtain ⟨i,j,_,hm⟩ := first_unit W hn hnK htr hne br pick
  exact trace_zero_span W i (all_units W i j hm br pick) br

end OrdinaryBaseChange
