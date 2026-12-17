-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OrdinaryBaseChange.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Recovering the angular data

The difference of two pole counts a unit apart extracts the multiplicity
of a single shift. A large twist then isolates the chosen place by size.
-/

public section

namespace OrdinaryBaseChange

open scoped Classical

private theorem pole_count (S : Multiset ℝ) (t : ℝ) :
    S.count t + (S.filter fun a => ∃ k : ℕ, 1 - t = -a - k).card =
      (S.filter fun a => ∃ k : ℕ, -t = -a - k).card := by
  rw [Multiset.count_eq_card_filter_eq, ← Multiset.card_add, Multiset.filter_add_filter]
  have hempty : S.filter (fun a => t = a ∧ ∃ k : ℕ, 1 - t = -a - k) = 0 := by
    apply Multiset.filter_eq_nil.mpr
    rintro a _ ⟨ha, k, hk⟩
    linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [hempty, add_zero]
  apply congrArg Multiset.card
  apply Multiset.filter_congr
  intro a _
  constructor
  · rintro (rfl | ⟨k, hk⟩)
    · exact ⟨0, by simp⟩
    · exact ⟨k+1, by rw [Nat.cast_add, Nat.cast_one]; linarith⟩
  · rintro ⟨_ | k, hk⟩
    · rw [Nat.cast_zero] at hk
      exact .inl (by linarith)
    · rw [Nat.cast_succ] at hk
      exact .inr ⟨k, by linarith⟩

/-- The complete pole multiplicities determine the shifts with multiplicity. -/
theorem sec_5_2_gamma_shifts_proof (A B : Multiset ℝ)
    (h : ∀ x : ℝ, (A.filter fun a => ∃ k : ℕ, x = -a - k).card =
      (B.filter fun b => ∃ k : ℕ, x = -b - k).card) : A = B := by
  refine Multiset.ext.mpr fun t => ?_
  have ha := pole_count A t
  rw [h (1-t), h (-t)] at ha
  exact add_right_cancel (ha.trans (pole_count B t).symm)

private theorem isolate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : ι → Multiset ℤ) (v₀ : ι) (m : ℤ)
    (hm : ∀ v, ∀ k ∈ K v, 2 * |k| < m) :
    (∑ v, (K v).map (fun k => |k + if v = v₀ then m else 0|)).filter
      (fun x => m < 2 * x) = (K v₀).map (fun k => k + m) := by
  let large : Multiset ℤ →+ Multiset ℤ :=
    { toFun := Multiset.filter fun x => m < 2 * x
      map_zero' := rfl
      map_add' := Multiset.filter_add _ }
  have large_apply (S : Multiset ℤ) : large S = S.filter (fun x => m < 2 * x) := rfl
  change large _ = _
  rw [map_sum, Finset.sum_eq_single_of_mem v₀ (Finset.mem_univ _)]
  · simp only [large_apply, ite_true, Multiset.filter_map]
    apply Multiset.map_congr
    · refine Multiset.filter_eq_self.mpr fun k hk => ?_
      change m < 2 * |k + m|
      linarith [hm v₀ k hk, neg_le_abs k, le_abs_self (k + m)]
    · intro k hk
      exact abs_of_nonneg (by linarith [hm v₀ k hk, neg_le_abs k, abs_nonneg k])
  · intro v _ hv
    simp only [large_apply, ite_eq_right hv, add_zero]
    apply Multiset.filter_eq_nil.mpr
    intro x hx
    obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.mp hx
    exact (hm v k hk).not_gt

/-- A twist at a single place determines its original signed angular data. -/
theorem sec_5_2_angular_recovery_proof {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K K' : ι → Multiset ℤ) (v₀ : ι) (m : ℤ) (hm : ∀ v, ∀ k ∈ K v + K' v, 2 * |k| < m)
    (h : ∑ v, (K v).map (fun k => |k + if v = v₀ then m else 0|) =
      ∑ v, (K' v).map (fun k => |k + if v = v₀ then m else 0|)) :
    K v₀ = K' v₀ := by
  have ha := isolate K v₀ m (fun v k hk => hm v k (Multiset.mem_add.mpr (.inl hk)))
  have hb := isolate K' v₀ m (fun v k hk => hm v k (Multiset.mem_add.mpr (.inr hk)))
  rw [h] at ha
  exact Multiset.map_injective (fun _ _ he => add_right_cancel he) (ha.symm.trans hb)

end OrdinaryBaseChange
