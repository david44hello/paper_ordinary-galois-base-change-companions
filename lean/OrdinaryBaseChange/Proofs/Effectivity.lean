-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OrdinaryBaseChange.Defs
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.Order.Minimal
public import Mathlib.Topology.Basic
public import Mathlib.RepresentationTheory.Intertwining
public import Mathlib.RepresentationTheory.Semisimple

/-!
# Effectivity of a virtual representation after a second restriction

Write the virtual class as a difference of actual semisimple representations.
A splitting on a suitable open subgroup exhibits the negative part as a
summand of the positive part. Equivariance of this splitting is linear in the
joint action, so it extends to the original group by the minimal-span argument.
-/

public section

namespace OrdinaryBaseChange

/-- An open normal subgroup giving one finite quotient to avoid. -/
private theorem exists_avoidance {Γ A : Type*} [Group Γ] [TopologicalSpace Γ]
    (k : Type*) [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A] (ρ : Γ →* A) :
    ∃ K : Subgroup Γ, K.Normal ∧ K.FiniteIndex ∧ IsOpen (K : Set Γ) ∧
      ∀ H : Subgroup Γ, H.Normal → H.FiniteIndex → IsOpen (H : Set Γ) → H ⊔ K = ⊤ →
        ∀ g : Γ, ρ g ∈ Submodule.span k (ρ '' (H : Set Γ)) := by
  let good (H : Subgroup Γ) := H.Normal ∧ H.FiniteIndex ∧ IsOpen (H : Set Γ)
  let W (H : Subgroup Γ) := Submodule.span k (ρ '' (H : Set Γ))
  obtain ⟨K, ⟨hn, hf, ho⟩, hmin⟩ :=
    exists_minimalFor_of_wellFoundedLT good (fun J => Module.finrank k (W J))
      ⟨⊤, inferInstance, inferInstance, isOpen_univ⟩
  refine ⟨K, hn, hf, ho, ?_⟩
  intro H hN hF hO hjoin g
  have hgood : good (K ⊓ H) := ⟨inferInstance, inferInstance, ho.inter hO⟩
  have hle : W (K ⊓ H) ≤ W K :=
    Submodule.span_mono (Set.image_mono (show (↑(K ⊓ H) : Set Γ) ⊆ K from fun _ hx => hx.1))
  have he : W (K ⊓ H) = W K :=
    Submodule.eq_of_le_of_finrank_le hle (hmin hgood (Submodule.finrank_mono hle))
  obtain ⟨h, hh, z, hz, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp
    (show g ∈ H ⊔ K by rw [hjoin]; exact Subgroup.mem_top _)
  have hz' : ρ z ∈ W (K ⊓ H) := he.symm ▸ (show ρ z ∈ W K from
    Submodule.subset_span ⟨z, hz, rfl⟩)
  rw [map_mul]
  change ρ h * ρ z ∈ W H
  generalize ρ z = x at hz' ⊢
  induction hz' using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    exact Submodule.subset_span ⟨h * a, H.mul_mem hh ha.2, map_mul ρ h a⟩
  | zero => rw [mul_zero]; exact (W H).zero_mem
  | add x y _ _ hx hy => rw [mul_add]; exact (W H).add_mem hx hy
  | smul a x _ hx => rw [mul_smul_comm]; exact (W H).smul_mem a hx

variable {Γ k M N V : Type*} [Group Γ] [Field k]
  [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N] [AddCommGroup V] [Module k V]

private theorem extend_blocks (P : Representation k Γ M) (B : Representation k Γ N)
    (H : Subgroup Γ) (hs : ∀ g : Γ, (MonoidHom.prod P B) g ∈
      Submodule.span k (MonoidHom.prod P B '' (H : Set Γ)))
    (U : Representation k H V) (e : M ≃ₗ[k] N × V)
    (hu : ∀ (h : H) x, e (P h x) = (B h (e x).1, U h (e x).2)) :
    ∀ g x, e (P g x) = (B g (e x).1, (e (P g (e.symm (0,(e x).2)))).2) := by
  intro g x
  have aux (a : Module.End k M × Module.End k N)
      (ha : a ∈ Submodule.span k (MonoidHom.prod P B '' (H : Set Γ))) :
      e (a.1 x) = (a.2 (e x).1, (e (a.1 (e.symm (0,(e x).2)))).2) := by
    induction ha using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨h, hh, rfl⟩ := hx
      change e (P h x) = (B h (e x).1, (e (P h (e.symm (0,(e x).2)))).2)
      rw [hu ⟨h,hh⟩ x, hu ⟨h,hh⟩ _, e.apply_symm_apply]
    | zero => simp; rfl
    | add a b _ _ ha hb => simp [ha, hb]
    | smul c a _ ha => simp [ha]
  exact aux _ (hs g)

private theorem realize_blocks (P : Representation k Γ M) (B : Representation k Γ N)
    (e : M ≃ₗ[k] N × V) (hp : Representation.IsSemisimpleRepresentation P)
    (he : ∀ g x, e (P g x) = (B g (e x).1, (e (P g (e.symm (0,(e x).2)))).2)) :
    ∃ D : Representation k Γ V, Representation.IsSemisimpleRepresentation D ∧
      ∀ g x, e (P g x) = (B g (e x).1, D g (e x).2) := by
  let pr : M →ₗ[k] V := LinearMap.snd k N V ∘ₗ e.toLinearMap
  let inc : V →ₗ[k] M := e.symm.toLinearMap ∘ₗ LinearMap.inr k N V
  let block (g : Γ) := pr ∘ₗ P g ∘ₗ inc
  have proj (g : Γ) (x : M) : pr (P g x) = block g (pr x) :=
    by have hx := congrArg Prod.snd (he g x); exact hx
  have split (v : V) : pr (inc v) = v := congrArg Prod.snd (e.apply_symm_apply (0, v))
  let D : Representation k Γ V :=
    { toFun := block
      map_one' := by
        apply LinearMap.ext
        intro v
        change pr (P 1 (inc v)) = v
        rw [map_one, Module.End.one_apply, split]
      map_mul' := by
        intro g g'
        apply LinearMap.ext
        intro v
        change pr (P (g * g') (inc v)) = block g (block g' v)
        rw [map_mul, Module.End.mul_apply, proj]
        rfl }
  refine ⟨D, ?_, he⟩
  let f : Representation.IntertwiningMap P D :=
    { toLinearMap := pr, isIntertwining' := fun g => LinearMap.ext (proj g) }
  rw [Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule] at hp ⊢
  apply IsSemisimpleModule.of_surjective
    (Representation.IntertwiningMap.equivLinearMapAsModule P D f)
  exact fun v => ⟨inc v, split v⟩

/-- One finite quotient, chosen before the second field, suffices for effectivity.
Every splitting of the restricted positive part as the negative part plus
a genuine representation lifts to a splitting with a semisimple complement.
No irreducibility of the given representation of the subgroup is needed. -/
theorem sec_6_3_positivity_proof [TopologicalSpace Γ] [FiniteDimensional k M] [FiniteDimensional k N]
    (P : Representation k Γ M) (B : Representation k Γ N)
    (hp : Representation.IsSemisimpleRepresentation P) :
    ∃ K : Subgroup Γ, K.Normal ∧ K.FiniteIndex ∧ IsOpen (K : Set Γ) ∧
      ∀ H : Subgroup Γ, H.Normal → H.FiniteIndex → IsOpen (H : Set Γ) → H ⊔ K = ⊤ →
      ∀ (U : Representation k H V) (e : M ≃ₗ[k] N × V),
        (∀ (h : H) x, e (P h x) = (B h (e x).1, U h (e x).2)) →
        ∃ D : Representation k Γ V, Representation.IsSemisimpleRepresentation D ∧
          D.comp H.subtype = U ∧ ∀ g x, e (P g x) = (B g (e x).1, D g (e x).2) := by
  obtain ⟨K, hn, hf, ho, hs⟩ := exists_avoidance k (MonoidHom.prod P B)
  refine ⟨K, hn, hf, ho, ?_⟩
  intro H hN hF hO hjoin U e hu
  have he := extend_blocks P B H (hs H hN hF hO hjoin) U e hu
  obtain ⟨D, hd, hD⟩ := realize_blocks P B e hp he
  refine ⟨D, hd, ?_, hD⟩
  refine MonoidHom.ext fun h => LinearMap.ext fun v => ?_
  have eq := congrArg Prod.snd ((hD h (e.symm (0,v))).symm.trans (hu h (e.symm (0,v))))
  simpa using eq

end OrdinaryBaseChange
