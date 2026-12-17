-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OrdinaryBaseChange.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.GroupTheory.Perm.Fin

/-!
# The cyclic determinant for the monodromy correction
-/

public section

namespace OrdinaryBaseChange

open Matrix Equiv

variable {R : Type*} [CommRing R] {d : ℕ}

private theorem det_cyclic_succ (m : ℕ) (A : Matrix (Fin d) (Fin d) R) :
    (blockCyclic (m+1) A).det = ((-1 : R) ^ m) ^ d * A.det := by
  let blocks (i : Fin (m+1)) : Matrix (Fin d) (Fin d) R := if i = 0 then A else 1
  let rot : Perm (Fin d × Fin (m+1)) := prodCongrRight fun _ => finRotate (m+1)
  let swap := prodComm (Fin d) (Fin (m+1))
  have hmat : (blockCyclic (m+1) A).submatrix swap swap =
      (blockDiagonal blocks).submatrix id rot := by
    ext ⟨a,i⟩ ⟨b,j⟩
    change blockCyclic (m+1) A (i,a) (j,b) =
      blockDiagonal blocks (a,i) (b,finRotate (m+1) j)
    rw [blockDiagonal_apply']
    simp only [blockCyclic, of_apply, blocks, Fin.ext_iff, Fin.val_zero, coe_finRotate,
      Fin.val_last]
    split_ifs <;> first | rfl | omega | (simp only [Matrix.one_apply, Fin.ext_iff]; split <;> first | rfl | omega)
  have hdet : (blockDiagonal blocks).det = A.det := by
    rw [det_blockDiagonal, Finset.prod_eq_single_of_mem 0 (Finset.mem_univ _)]
    · simp [blocks]
    · intro i _ hi
      simp [blocks, hi]
  rw [← det_submatrix_equiv_self swap, hmat, det_permute', hdet]
  simp [rot, Perm.sign_prodCongrRight]

/-- In every copy dimension (including zero), the sign from cycling the
copies cancels all but one of the dimension signs from negation. -/
private theorem det_neg_blockCyclic (f : ℕ) (hf : 0 < f) (A : Matrix (Fin d) (Fin d) R) :
    (-blockCyclic f A).det = (-A).det := by
  cases f with
  | zero => omega
  | succ m =>
    rw [det_neg, det_neg, det_cyclic_succ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, pow_mul, pow_succ, ← mul_assoc, ← mul_pow, mul_right_comm,
      ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

/-- Lemma 8.1, including a scalar twist on every step of the cycle. -/
theorem lemma_8_1_det_proof (f : ℕ) (hf : 0 < f) (A : Matrix (Fin d) (Fin d) R) :
    (-blockCyclic f A).det = (-1) ^ (d * f + d * (f - 1)) * A.det ∧
      (-blockCyclic f A).det = (-A).det ∧
      ∀ t : R, (-(t • blockCyclic f A)).det = (-(t ^ f • A)).det := by
  have hc := det_neg_blockCyclic f hf A
  refine ⟨?_, hc, ?_⟩
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hf.ne'
    rw [det_neg, det_cyclic_succ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      Nat.succ_sub_one, pow_add, mul_comm d (m+1), mul_comm d m, pow_mul _ m, mul_assoc]
  · intro t
    rw [← smul_neg, ← smul_neg, det_smul, det_smul, hc, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, pow_mul]

end OrdinaryBaseChange
