-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OrdinaryBaseChange.Defs
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Subgroup.Center
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.GroupTheory.Subgroup.Simple
public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.Data.Finset.NoncommProd
public import Mathlib.Algebra.Group.Pi.Lemmas

/-! # Group-theoretic and Galois-theoretic steps (§2.1, §2.2, §3.3, §4.2, §5.2) -/

@[expose] public section

namespace OrdinaryBaseChange

open scoped commutatorElement

/-! ## §2.1 -/

theorem prop_2_1_normal_contains_proof {Q : Type*} [Group Q] (S : Subgroup Q) [S.Normal]
    (hS : IsSimpleGroup S) (hcent : Subgroup.centralizer (S : Set Q) = ⊥)
    (N : Subgroup Q) [N.Normal] (hN : N ≠ ⊥) : S ≤ N := by
  have := hS
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (N.subgroupOf S) with h | h
  · exfalso
    apply hN
    rw [Subgroup.subgroupOf_eq_bot] at h
    have hc : ⁅N, S⁆ = ⊥ := by
      rw [eq_bot_iff]
      exact (Subgroup.commutator_le_inf N S).trans h.eq_bot.le
    rw [Subgroup.commutator_eq_bot_iff_le_centralizer, hcent] at hc
    exact le_bot_iff.mp hc
  · exact Subgroup.subgroupOf_eq_top.mp h

theorem prop_2_1_derived_proof {Q : Type*} [Group Q] (S N : Subgroup Q) (hSN : S ≤ N)
    (hperf : ⁅S, S⁆ = S) (hab : ⁅(⊤ : Subgroup Q), ⊤⁆ ≤ S) : ⁅N, N⁆ = S := by
  apply le_antisymm ((Subgroup.commutator_mono le_top le_top).trans hab)
  calc S = ⁅S, S⁆ := hperf.symm
    _ ≤ ⁅N, N⁆ := Subgroup.commutator_mono hSN hSN

/-- A central factor on the left does not change a commutator. -/
private lemma groupSteps_commutator_mul_central_left {P : Type*} [Group P] (h g z : P)
    (hz : z ∈ Subgroup.center P) : ⁅h * z, g⁆ = ⁅h, g⁆ := by
  have hzg : z * g = g * z := (Subgroup.mem_center_iff.mp hz g).symm
  rw [commutatorElement_def, commutatorElement_def, mul_inv_rev]
  calc h * z * g * (z⁻¹ * h⁻¹) * g⁻¹ = h * (z * g) * z⁻¹ * h⁻¹ * g⁻¹ := by group
    _ = h * (g * z) * z⁻¹ * h⁻¹ * g⁻¹ := by rw [hzg]
    _ = h * g * h⁻¹ * g⁻¹ := by group

/-- A central factor on the right does not change a commutator. -/
private lemma groupSteps_commutator_mul_central_right {P : Type*} [Group P] (g h z : P)
    (hz : z ∈ Subgroup.center P) : ⁅g, h * z⁆ = ⁅g, h⁆ := by
  have hzg : z * g⁻¹ = g⁻¹ * z := (Subgroup.mem_center_iff.mp hz g⁻¹).symm
  rw [commutatorElement_def, commutatorElement_def, mul_inv_rev]
  calc g * (h * z) * g⁻¹ * (z⁻¹ * h⁻¹) = g * h * (z * g⁻¹) * z⁻¹ * h⁻¹ := by group
    _ = g * h * (g⁻¹ * z) * z⁻¹ * h⁻¹ := by rw [hzg]
    _ = g * h * g⁻¹ * h⁻¹ := by group

theorem prop_2_1_perfect_center_proof {P : Type*} [Group P]
    (hperf : ⁅(⊤ : Subgroup P), ⊤⁆ = (⊤ : Subgroup P))
    (H : Subgroup P) (hHZ : H ⊔ Subgroup.center P = ⊤) : ⁅H, H⁆ = (⊤ : Subgroup P) := by
  apply le_antisymm le_top
  rw [← hperf, Subgroup.commutator_le]
  intro g₁ _ g₂ _
  have h1 : g₁ ∈ H ⊔ Subgroup.center P := by rw [hHZ]; exact Subgroup.mem_top g₁
  have h2 : g₂ ∈ H ⊔ Subgroup.center P := by rw [hHZ]; exact Subgroup.mem_top g₂
  obtain ⟨h₁, hh₁, z₁, hz₁, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp h1
  obtain ⟨h₂, hh₂, z₂, hz₂, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp h2
  rw [groupSteps_commutator_mul_central_left _ _ _ hz₁,
    groupSteps_commutator_mul_central_right _ _ _ hz₂]
  exact Subgroup.commutator_mem_commutator hh₁ hh₂

/-! ## §2.2 -/

/-- Conjugating a single-coordinate element stays in that coordinate. -/
private lemma groupSteps_conj_mulSingle {ι : Type*} [DecidableEq ι] {G : ι → Type*}
    [∀ i, Group (G i)] (x : ∀ i, G i) (i : ι) (g : G i) :
    x * Pi.mulSingle i g * x⁻¹ = Pi.mulSingle i (x i * g * (x i)⁻¹) := by
  funext j
  by_cases h : j = i
  · subst h
    simp
  · simp [Pi.mulSingle_eq_of_ne h]

theorem sec_2_2_factor_one_proof {ι : Type*} [Fintype ι] [DecidableEq ι] {G : ι → Type*}
    [∀ i, Group (G i)] {S : Type*} [Group S] [IsSimpleGroup S]
    (hnab : ∃ a b : S, a * b ≠ b * a) (φ : (∀ i, G i) →* S) (hφ : Function.Surjective φ) :
    ∃! i : ι, ∀ j : ι, j ≠ i → ∀ g : G j, φ (Pi.mulSingle j g) = 1 := by
  -- some coordinate has nontrivial image, since `φ` is onto a noncommutative group
  have hall : ∃ i : ι, ∃ g : G i, φ (Pi.mulSingle i g) ≠ 1 := by
    by_contra hcon
    push Not at hcon
    have hφ1 : φ = 1 := MonoidHom.pi_ext fun i x => by rw [hcon i x, MonoidHom.one_apply]
    obtain ⟨a, b, hab⟩ := hnab
    obtain ⟨x, rfl⟩ := hφ a
    obtain ⟨y, rfl⟩ := hφ b
    apply hab
    simp [hφ1]
  -- the image of each coordinate is a normal subgroup of `S`
  have hnorm : ∀ i, (φ.comp (MonoidHom.mulSingle G i)).range.Normal := fun i => ⟨by
    intro n hn s
    obtain ⟨g, rfl⟩ := MonoidHom.mem_range.mp hn
    obtain ⟨x, rfl⟩ := hφ s
    refine MonoidHom.mem_range.mpr ⟨x i * g * (x i)⁻¹, ?_⟩
    simp only [MonoidHom.comp_apply, MonoidHom.mulSingle_apply]
    rw [← groupSteps_conj_mulSingle, map_mul, map_mul, map_inv]⟩
  -- a coordinate with nontrivial image maps onto `S`
  have htop : ∀ i, (∃ g : G i, φ (Pi.mulSingle i g) ≠ 1) →
      ∀ s : S, ∃ g : G i, φ (Pi.mulSingle i g) = s := by
    rintro i ⟨g, hg⟩ s
    have := hnorm i
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (φ.comp (MonoidHom.mulSingle G i)).range
      with h | h
    · exfalso
      apply hg
      have hmem : φ (Pi.mulSingle i g) ∈ (φ.comp (MonoidHom.mulSingle G i)).range :=
        MonoidHom.mem_range.mpr ⟨g, rfl⟩
      rw [h] at hmem
      exact Subgroup.mem_bot.mp hmem
    · have hmem : s ∈ (φ.comp (MonoidHom.mulSingle G i)).range := by
        rw [h]
        exact Subgroup.mem_top s
      obtain ⟨g', hg'⟩ := MonoidHom.mem_range.mp hmem
      exact ⟨g', by simpa using hg'⟩
  -- two distinct coordinates with nontrivial image would make `S` commutative
  have hone : ∀ i j : ι, i ≠ j → (∃ g : G i, φ (Pi.mulSingle i g) ≠ 1) →
      (∃ g : G j, φ (Pi.mulSingle j g) ≠ 1) → False := by
    intro i j hij hi hj
    obtain ⟨a, b, hab⟩ := hnab
    obtain ⟨g, rfl⟩ := htop i hi a
    obtain ⟨g', rfl⟩ := htop j hj b
    apply hab
    rw [← map_mul, ← map_mul, (Pi.mulSingle_commute hij g g').eq]
  obtain ⟨i, g, hg⟩ := hall
  refine ⟨i, fun j hji g' => ?_, fun i' hi' => ?_⟩
  · by_contra hne
    exact hone i j (Ne.symm hji) ⟨g, hg⟩ ⟨g', hne⟩
  · by_contra hne
    exact hg (hi' i (Ne.symm hne) g)

/-! ## §3.3 -/

theorem sec_3_3_odd_degree_proof {K J : Type*} [Field K] [Field J] [Algebra K J]
    [FiniteDimensional K J] [IsGalois K J] (P : Sylow 2 (J ≃ₐ[K] J)) :
    Odd (Module.finrank K (IntermediateField.fixedField (P : Subgroup (J ≃ₐ[K] J)))) := by
  rw [IntermediateField.finrank_eq_fixingSubgroup_index,
    IntermediateField.fixingSubgroup_fixedField]
  exact Nat.not_even_iff_odd.mp fun he => P.not_dvd_index (even_iff_two_dvd.mp he)

/-! ## §4.2 -/

theorem sec_4_2_cyclic_fixed_proof {K Z : Type*} [Field K] [Field Z] [Algebra K Z]
    [FiniteDimensional K Z] [IsGalois K Z] (σ : Z ≃ₐ[K] Z) :
    IsGalois (IntermediateField.fixedField (Subgroup.zpowers σ)) Z ∧
      IsCyclic (Z ≃ₐ[IntermediateField.fixedField (Subgroup.zpowers σ)] Z) := by
  refine ⟨inferInstance, ?_⟩
  have e : Subgroup.zpowers σ ≃*
      (Z ≃ₐ[IntermediateField.fixedField (Subgroup.zpowers σ)] Z) :=
    (MulEquiv.subgroupCongr
        (IntermediateField.fixingSubgroup_fixedField (Subgroup.zpowers σ)).symm).trans
      (IntermediateField.fixingSubgroupEquiv (IntermediateField.fixedField (Subgroup.zpowers σ)))
  exact isCyclic_of_surjective e e.surjective

/-! ## §5.2 -/

theorem sec_5_2_elementary_solvable_proof {C P : Type*} [Group C] [IsCyclic C] [Group P] [Finite P]
    {p : ℕ} [Fact p.Prime] (hP : IsPGroup p P) (H : Subgroup (C × P)) : Group.IsSolvable H := by
  have := hP.isNilpotent
  infer_instance

end OrdinaryBaseChange
