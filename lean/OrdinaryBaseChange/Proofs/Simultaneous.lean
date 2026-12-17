-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OrdinaryBaseChange.Defs
public import Mathlib.GroupTheory.Subgroup.Simple
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Data.Fintype.Basic

/-!
# Simultaneous choices in a subdirect product of nonabelian simple groups

A finite family of epimorphisms to the same nonabelian simple group
simultaneously realizes a specified element up to automorphism in each
coordinate. Distinct kernels allow independent changes, while a repeated
kernel means the corresponding coordinates differ by an automorphism.
-/

public section

namespace OrdinaryBaseChange

variable {Γ S ι : Type*} [Group Γ] [Group S] [IsSimpleGroup S]

private theorem automorphic_factor (f g : Γ →* S) (hf : Function.Surjective f)
    (hg : Function.Surjective g) (hle : f.ker ≤ g.ker) :
    ∃ e : S ≃* S, ∀ x, e (f x) = g x := by
  let q := QuotientGroup.liftEquiv f.ker hf rfl
  let u := (QuotientGroup.lift f.ker g hle).comp q.symm.toMonoidHom
  have hu (x : Γ) : u (f x) = g x := by
    change QuotientGroup.lift f.ker g hle (q.symm (q (QuotientGroup.mk x))) = g x
    rw [q.symm_apply_apply]; rfl
  have onto : Function.Surjective u := by
    intro y
    obtain ⟨x,rfl⟩ := hg y
    exact ⟨f x, hu x⟩
  have hinj : Function.Injective u := by
    apply (MonoidHom.ker_eq_bot_iff u).mp
    refine (Subgroup.Normal.eq_bot_or_eq_top u.ker).resolve_right ?_
    intro h
    obtain ⟨s,hs⟩ := exists_ne (1 : S)
    obtain ⟨t,rfl⟩ := onto s
    exact hs (MonoidHom.mem_ker.mp (show t ∈ u.ker by rw [h]; exact Subgroup.mem_top t))
  exact ⟨MulEquiv.ofBijective u ⟨hinj,onto⟩, hu⟩

private theorem independent_change (hnab : ∃ a b : S, a * b ≠ b * a)
    (p : Γ →* S) (hp : Function.Surjective p) (ρ : ι → Γ →* S) (J : Finset ι)
    (hind : ∀ j ∈ J, ¬ (ρ j).ker ≤ p.ker) :
    ∃ H : Subgroup Γ, H.Normal ∧ H.map p = ⊤ ∧ ∀ j ∈ J, H ≤ (ρ j).ker := by
  classical
  have perfect : ⁅(⊤ : Subgroup S), ⊤⁆ = (⊤ : Subgroup S) := by
    refine (Subgroup.Normal.eq_bot_or_eq_top (commutator S)).resolve_left ?_
    intro h
    obtain ⟨a,b,hab⟩ := hnab
    have := (commutator_eq_bot_iff S).mp h
    exact hab (mul_comm' a b)
  induction J using Finset.induction_on with
  | empty => exact ⟨⊤, inferInstance, Subgroup.map_top_of_surjective p hp, by simp⟩
  | @insert i J _ ih =>
    obtain ⟨N,hn,hnp,hle⟩ := ih fun j hj => hind j (Finset.mem_insert_of_mem hj)
    let M := (ρ i).ker
    have : (M.map p).Normal := Subgroup.Normal.map (inferInstance : M.Normal) p hp
    have hmp : M.map p = ⊤ :=
      (Subgroup.Normal.eq_bot_or_eq_top _).resolve_left
        (fun h => hind i (Finset.mem_insert_self _ _) ((Subgroup.map_eq_bot_iff M).mp h))
    refine ⟨M ⊓ N, inferInstance, ?_, ?_⟩
    · apply top_unique
      have h := Subgroup.map_mono (f := p) (Subgroup.commutator_le_inf M N)
      rw [Subgroup.map_commutator, hmp, hnp, perfect] at h
      exact h
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact inf_le_left
      · exact inf_le_right.trans (hle j hj)

/-- One tuple with every coordinate in the automorphism orbit of the chosen
element. No classification of the automorphisms is required. -/
theorem sec_2_2_simultaneous_orbit_proof [Fintype ι] (hnab : ∃ a b : S, a * b ≠ b * a)
    (ρ : ι → Γ →* S) (hρ : ∀ i, Function.Surjective (ρ i)) (s : S) :
    ∃ x : Γ, ∀ i, ∃ e : S ≃* S, ρ i x = e s := by
  classical
  suffices ∀ J : Finset ι, ∃ x : Γ, ∀ i ∈ J, ∃ e : S ≃* S, ρ i x = e s by
    simpa using this Finset.univ
  intro J
  induction J using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | @insert i J _ ih =>
    obtain ⟨x,hx⟩ := ih
    by_cases h : ∃ j ∈ J, (ρ j).ker ≤ (ρ i).ker
    · obtain ⟨j,hj,hji⟩ := h
      obtain ⟨e,he⟩ := automorphic_factor _ _ (hρ j) (hρ i) hji
      obtain ⟨d,hd⟩ := hx j hj
      refine ⟨x, ?_⟩
      intro l hl
      rcases Finset.mem_insert.mp hl with rfl | hl
      · exact ⟨d.trans e, (he x).symm.trans (congrArg e hd)⟩
      · exact hx l hl
    · obtain ⟨H,_,hh,hle⟩ := independent_change hnab (ρ i) (hρ i) ρ J
        (fun j hj hji => h ⟨j,hj,hji⟩)
      obtain ⟨y,hy,hey⟩ := show (ρ i x)⁻¹ * s ∈ H.map (ρ i) by
        rw [hh]; exact Subgroup.mem_top _
      refine ⟨x * y, ?_⟩
      intro j hj
      rw [map_mul]
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact ⟨MulEquiv.refl _, by rw [hey, mul_inv_cancel_left]; rfl⟩
      · rw [MonoidHom.mem_ker.mp (hle j hj hy), mul_one]
        exact hx j hj

end OrdinaryBaseChange
