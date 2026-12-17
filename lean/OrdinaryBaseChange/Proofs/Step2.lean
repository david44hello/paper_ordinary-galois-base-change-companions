-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OrdinaryBaseChange.Defs
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Intermediate fields in a compositum and the Euler polynomial of a cycle
-/

public section

namespace OrdinaryBaseChange

section Fields

open IntermediateField

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

private theorem relative_fixed (Y : IntermediateField K L) [IsGalois Y L] :
    fixedField Y.fixingSubgroup = Y := by
  refine le_antisymm ?_ ((IntermediateField.le_iff_le _ _).mpr le_rfl)
  intro x hx
  have hfix := (mem_fixedField_iff _ _).mp hx
  obtain ⟨y, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := Y) x).mpr
    (fun σ => hfix _ (Y.fixingSubgroupEquiv.symm σ).property)
  exact y.property

/-- The restrictions of automorphisms fixing an intermediate field are
determined by its intersection with the normal factor. -/
private theorem restrict_image (V Y : IntermediateField K L)
    [FiniteDimensional K V] [IsGalois K V] (h : Y ⊔ V = ⊤) :
    lift (fixedField (Y.fixingSubgroup.map (AlgEquiv.restrictNormalHom V))) = Y ⊓ V := by
  have : IsGalois Y L := IsGalois.sup_right V Y (sup_comm V Y |>.trans h)
  rw [← InfiniteGalois.restrict_fixedField, relative_fixed]

private theorem compositum_top (U V Z : IntermediateField K L)
    [FiniteDimensional K V] [IsGalois K V] (ht : U ⊔ V = ⊤) (hu : U ≤ Z) :
    Z = U ⊔ (Z ⊓ V) := by
  let Y := U ⊔ (Z ⊓ V)
  have hYZ : Y ≤ Z := sup_le hu inf_le_left
  have hY : Y ⊔ V = ⊤ := top_unique (ht ▸
    show U ⊔ V ≤ Y ⊔ V from sup_le_sup_right le_sup_left _)
  have hZ : Z ⊔ V = ⊤ := top_unique (ht ▸ sup_le_sup_right hu V)
  have hI : Y ⊓ V = Z ⊓ V := le_antisymm (inf_le_inf_right _ hYZ)
    (le_inf le_sup_right inf_le_right)
  let res := AlgEquiv.restrictNormalHom (K₁ := L) (F := K) V
  have hmap : Y.fixingSubgroup.map res = Z.fixingSubgroup.map res := by
    apply_fun fixedField using fun _ _ he => by
      simpa only [fixingSubgroup_fixedField] using congrArg fixingSubgroup he
    apply lift_injective V
    exact (restrict_image V Y hY).trans (hI.trans (restrict_image V Z hZ).symm)
  have hfix : Y.fixingSubgroup ≤ Z.fixingSubgroup := by
    intro σ hσ
    have hσ' := Subgroup.mem_map_of_mem res hσ
    rw [hmap] at hσ'
    obtain ⟨τ, hτ, hres⟩ := hσ'
    have ht' := fixingSubgroup_le hu hτ
    have hs' := fixingSubgroup_le (show U ≤ Y from le_sup_left) hσ
    have he : U.fixingSubgroupEquiv ⟨τ,ht'⟩ = U.fixingSubgroupEquiv ⟨σ,hs'⟩ := by
      apply restrictRestrictAlgEquivMapHom_injective V U ((sup_comm V U).trans ht)
      exact hres
    have e : τ = σ := congrArg Subtype.val (U.fixingSubgroupEquiv.injective he)
    exact e ▸ hτ
  have : IsGalois Y L := IsGalois.sup_right V Y ((sup_comm V Y).trans hY)
  change Z = Y
  refine le_antisymm ?_ hYZ
  rw [← relative_fixed Y]
  exact (IntermediateField.le_iff_le _ _).mpr hfix

/-- The desired subfield can be taken to be the intersection with the
Galois factor. The argument in fact does not need the disjointness. -/
theorem sec_7_2_subfield_proof {K L : Type*} [Field K] [Field L] [Algebra K L]
    (U V : IntermediateField K L) [FiniteDimensional K V] [IsGalois K V]
    (Z : IntermediateField K L) (hUZ : U ≤ Z) (hZ : Z ≤ U ⊔ V) :
    ∃ V₀ : IntermediateField K L, V₀ ≤ V ∧ Z = U ⊔ V₀ := by
  let E := U ⊔ V
  let u : IntermediateField K E := U.restrict le_sup_left
  let v : IntermediateField K E := V.restrict le_sup_right
  let z : IntermediateField K E := Z.restrict hZ
  have ht : u ⊔ v = ⊤ := by
    apply lift_injective E
    simp [u, v, lift_sup, lift_top, E]
  have hu : u ≤ z := fun x hx => (mem_restrict hZ x).mpr
    (hUZ ((mem_restrict le_sup_left x).mp hx))
  have : IsGalois K v := IsGalois.of_algEquiv (restrictAlgEquiv le_sup_right)
  have : FiniteDimensional K v := (restrictAlgEquiv (show V ≤ E from le_sup_right)).toLinearEquiv.finiteDimensional
  refine ⟨Z ⊓ V, inf_le_right, ?_⟩
  have he := congrArg (IntermediateField.lift (F := E)) (compositum_top u v z ht hu)
  simpa only [lift_sup, lift_inf, u, v, z, lift_restrict] using he

end Fields

section Cycles

open Matrix

variable {R : Type*} [CommRing R] {d : ℕ} {m : ℕ}

/-- The shift along the chain, omitting its return edge. -/
private def chain (m d : ℕ) (x : R) : Matrix (Fin (m+1) × Fin d) (Fin (m+1) × Fin d) R :=
  Matrix.of fun i j => if i.1.val = j.1.val + 1 ∧ i.2 = j.2 then x else 0

/-- Propagation from the first copy to all the others. -/
private def propagate (m d : ℕ) (x : R) : Matrix (Fin (m+1) × Fin d) (Fin d) R :=
  Matrix.of fun i b => if i.2 = b then x ^ i.1.val else 0

private def firstCopy (m d : ℕ) (R : Type*) [CommRing R] :
    Matrix (Fin (m+1) × Fin d) (Fin d) R :=
  Matrix.of fun i b => if i.1.val = 0 ∧ i.2 = b then 1 else 0

private def returnEdge (m : ℕ) (A : Matrix (Fin d) (Fin d) R) (x : R) :
    Matrix (Fin d) (Fin (m+1) × Fin d) R :=
  Matrix.of fun a j => if j.1.val = m then x * A a j.2 else 0

private theorem det_chain (m d : ℕ) (x : R) : (1 - chain m d x).det = 1 := by
  let b : Fin (m+1) × Fin d → ℕᵒᵈ := fun i => OrderDual.toDual i.1.val
  have tri : (1 - chain m d x).BlockTriangular b := by
    apply Matrix.blockTriangular_one.sub
    intro i j h
    change i.1.val < j.1.val at h
    exact ite_eq_right (by omega)
  rw [tri.det]
  refine Finset.prod_eq_one fun k _ => ?_
  have hb : (1 - chain m d x).toSquareBlock b k = 1 := by
    ext i j
    have he : i.val.1.val = j.val.1.val := congrArg OrderDual.ofDual
      (i.property.trans j.property.symm)
    change (1 - chain m d x) i.val j.val = (1 : Matrix _ _ R) i j
    simp [Matrix.sub_apply, Matrix.one_apply, Subtype.val_inj, chain, he]
  rw [hb, det_one]

private theorem propagate_chain (m d : ℕ) (x : R) :
    (1 - chain m d x) * propagate m d x = firstCopy m d R := by
  rw [Matrix.sub_mul, Matrix.one_mul]
  ext ⟨i,a⟩ b
  rw [Matrix.sub_apply, Matrix.mul_apply]
  cases i using Fin.cases with
  | zero =>
    simp [chain, propagate, firstCopy]
  | succ i =>
    rw [Finset.sum_eq_single_of_mem (i.castSucc, a) (Finset.mem_univ _)]
    · by_cases ha : a = b <;> simp [chain, propagate, firstCopy, ha, pow_succ', Fin.val_succ]
    · rintro ⟨j,c⟩ _ hne
      have hn : ¬(i.succ.val = j.val + 1 ∧ a = c) := by
        rintro ⟨he,rfl⟩
        exact hne (Prod.ext (Fin.ext (by simp only [Fin.val_succ] at he; simpa using (Nat.succ.inj he).symm)) rfl)
      simp only [chain, of_apply, ite_eq_right hn, zero_mul]

private theorem close_chain (m : ℕ) (A : Matrix (Fin d) (Fin d) R) (x : R) :
    x • blockCyclic (m+1) A = chain m d x + firstCopy m d R * returnEdge m A x := by
  ext ⟨i,a⟩ ⟨j,b⟩
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.mul_apply,
    Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  · simp only [chain, blockCyclic, firstCopy, returnEdge, of_apply, and_true]
    split_ifs <;> simp <;> omega
  · intro c _ hc
    simp [firstCopy, Ne.symm hc]

private theorem propagated_return (m : ℕ) (A : Matrix (Fin d) (Fin d) R) (x : R) :
    returnEdge m A x * propagate m d x = x ^ (m+1) • A := by
  ext a b
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem (Fin.last m, b) (Finset.mem_univ _)]
  · simp [propagate, returnEdge, pow_succ', mul_assoc, mul_left_comm, mul_comm]
  · rintro ⟨i,c⟩ _ h
    by_cases hi : i = Fin.last m
    · subst i
      have hc : c ≠ b := fun he => h (Prod.ext rfl he)
      simp [propagate, hc]
    · have hi' : i.val ≠ m := fun he => hi (Fin.ext he)
      simp [returnEdge, hi']

/-- The open chain has determinant one. Closing it is a rank-at-most-`d`
update, whose determinant reduces to the return map on one copy. -/
theorem sec_8_2_euler_factor_proof {R : Type*} [CommRing R] {d : ℕ} (f : ℕ) (hf : 0 < f)
    (A : Matrix (Fin d) (Fin d) R) (x : R) :
    (1 - x • blockCyclic f A).det = (1 - x ^ f • A).det := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hf.ne'
  have hfact : 1 - x • blockCyclic (m+1) A =
      (1 - chain m d x) * (1 - propagate m d x * returnEdge m A x) := by
    rw [Matrix.mul_sub, mul_one, ← Matrix.mul_assoc, propagate_chain, close_chain, sub_add_eq_sub_sub]
  rw [hfact, det_mul, det_chain, one_mul, det_one_sub_mul_comm, propagated_return]

end Cycles

end OrdinaryBaseChange
