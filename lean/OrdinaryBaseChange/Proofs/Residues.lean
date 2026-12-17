-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OrdinaryBaseChange.Defs
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

/-!
# The residue set of the character

Reflection pairs the elements of the middle interval to sum to the
modulus. Its endpoints are far from the exceptional residues. Negation
and complementation then give the sum and size of the exponent list.
-/

public section

namespace OrdinaryBaseChange

open Finset

variable {N : ℕ}

private theorem cancel_two (hN : Odd N) (x : ZMod N) (hx : x + x = 0) : x = 0 := by
  have hz : N • x = 0 := by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  obtain ⟨r,hr⟩ := hN
  have he : (2 * r + 1) • x = 0 := (congrArg (fun m : ℕ => m • x) hr.symm).trans hz
  rw [add_smul, mul_comm 2 r, mul_smul, two_smul, hx, smul_zero,
    zero_add, one_smul] at he
  exact he

private theorem interval_data (hN : Odd N) {h : ℕ} (hh : h % 2 = 0) (hl : h + 20 < N) :
    (intervalSet N h).card = h ∧ (∑ x ∈ intervalSet N h, x) = 0 ∧
    ∀ x ∈ intervalSet N h, 3 < x.val ∧ x.val < N - 6 := by
  let a := (N - h + 1) / 2
  let f (i : ℕ) := ((a + i : ℕ) : ZMod N)
  have ha (i : ℕ) (hi : i ∈ range h) : (f i).val = a + i := by
    rw [mem_range] at hi
    exact ZMod.val_natCast_of_lt (by unfold a; omega)
  have hinj : Set.InjOn f (range h) := by
    intro i hi j hj he
    have he' := congrArg ZMod.val he
    rw [ha i hi, ha j hj] at he'
    exact Nat.add_left_cancel he'
  change ((range h).image f).card = h ∧ (∑ x ∈ (range h).image f, x) = 0 ∧ _
  refine ⟨(card_image_of_injOn hinj).trans (card_range h), ?_, ?_⟩
  · rw [sum_image hinj]
    apply cancel_two hN
    calc
      (∑ i ∈ range h, f i) + (∑ i ∈ range h, f i) =
          ∑ i ∈ range h, (f i + f (h - 1 - i)) := by
            rw [sum_add_distrib, sum_range_reflect f]
      _ = 0 := by
        apply sum_eq_zero
        intro i hi
        rw [mem_range] at hi
        have hodd := Nat.odd_iff.mp hN
        have he : a + i + (a + (h - 1 - i)) = N := by unfold a; omega
        unfold f
        rw [← Nat.cast_add, he, ZMod.natCast_self]
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (show x ∈ (range h).image f from hx)
    rw [ha i hi]
    rw [mem_range] at hi
    unfold a
    omega

private theorem extra_odd (h : 20 < N) :
    let S : Finset (ZMod N) := {1, 2, ((N - 3 : ℕ) : ZMod N)}
    S.card = 3 ∧ (∑ x ∈ S, x) = 0 ∧ ∀ x ∈ S, x.val ≤ 3 ∨ N - 6 ≤ x.val := by
  have h1 := ZMod.val_one'' (by omega : N ≠ 1)
  have h2 : (2 : ZMod N).val = 2 := ZMod.val_ofNat_of_lt (by omega : 2 < N)
  have h3 := ZMod.val_natCast_of_lt (by omega : N - 3 < N)
  have h23 : (2 : ZMod N) ≠ ↑(N-3) := fun e => by have := congrArg ZMod.val e; omega
  have h12 : (1 : ZMod N) ≠ 2 := fun e => by have := congrArg ZMod.val e; omega
  have h13 : (1 : ZMod N) ≠ ↑(N-3) := fun e => by have := congrArg ZMod.val e; omega
  dsimp only
  refine ⟨by simp [h12,h13,h23], ?_, ?_⟩
  · simp [h12,h13,h23]
    rw [Nat.cast_sub (by omega : 3 ≤ N), ZMod.natCast_self]
    push_cast
    ring
  · intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> omega

private theorem extra_even (h : 20 < N) :
    let S : Finset (ZMod N) := {1, 2, 3, ((N - 6 : ℕ) : ZMod N)}
    S.card = 4 ∧ (∑ x ∈ S, x) = 0 ∧ ∀ x ∈ S, x.val ≤ 3 ∨ N - 6 ≤ x.val := by
  have h1 := ZMod.val_one'' (by omega : N ≠ 1)
  have h2 : (2 : ZMod N).val = 2 := ZMod.val_ofNat_of_lt (by omega : 2 < N)
  have h3 : (3 : ZMod N).val = 3 := ZMod.val_ofNat_of_lt (by omega : 3 < N)
  have h6 := ZMod.val_natCast_of_lt (by omega : N - 6 < N)
  have h12 : (1 : ZMod N) ≠ 2 := fun e => by have := congrArg ZMod.val e; omega
  have h13 : (1 : ZMod N) ≠ 3 := fun e => by have := congrArg ZMod.val e; omega
  have h16 : (1 : ZMod N) ≠ ↑(N-6) := fun e => by have := congrArg ZMod.val e; omega
  have h23 : (2 : ZMod N) ≠ 3 := fun e => by have := congrArg ZMod.val e; omega
  have h26 : (2 : ZMod N) ≠ ↑(N-6) := fun e => by have := congrArg ZMod.val e; omega
  have h36 : (3 : ZMod N) ≠ ↑(N-6) := fun e => by have := congrArg ZMod.val e; omega
  dsimp only
  refine ⟨by simp [h12,h13,h16,h23,h26,h36], ?_, ?_⟩
  · simp [h12,h13,h16,h23,h26,h36]
    rw [Nat.cast_sub (by omega : 6 ≤ N), ZMod.natCast_self]
    push_cast
    ring
  · intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> omega

private theorem residue_data (hN : Odd N) {n : ℕ} (hn : 2 ≤ n) (hNn : 100 * n + 100 < N) :
    (residueSet N n).card = n ∧ ∑ b ∈ residueSet N n, b = 0 := by
  unfold residueSet
  split
  · subst n
    exact ⟨(interval_data hN (h := 2) rfl (by omega)).1,
      (interval_data hN (h := 2) rfl (by omega)).2.1⟩
  · split
    · obtain ⟨hc,hs,hb⟩ := interval_data hN (h := n - 3) (by omega) (by omega)
      obtain ⟨hc',hs',hb'⟩ := extra_odd (by omega : 20 < N)
      have hd := Finset.disjoint_left.mpr (fun {x} hx hy =>
        show False from by have := hb' x hx; have := hb x hy; omega)
      rw [card_union_of_disjoint hd, sum_union hd, hc, hs, hc', hs', add_zero]
      exact ⟨by omega, rfl⟩
    · obtain ⟨hc,hs,hb⟩ := interval_data hN (h := n - 4) (by omega) (by omega)
      obtain ⟨hc',hs',hb'⟩ := extra_even (by omega : 20 < N)
      have hd := Finset.disjoint_left.mpr (fun {x} hx hy =>
        show False from by have := hb' x hx; have := hb x hy; omega)
      rw [card_union_of_disjoint hd, sum_union hd, hc, hs, hc', hs', add_zero]
      exact ⟨by omega, rfl⟩

/-- The chosen residues and the complementary exponents have the required
counts and both sums vanish modulo the odd modulus. -/
theorem sec_3_2_residue_set_proof {N n : ℕ} [NeZero N] (hN : Odd N) (hn : 2 ≤ n)
    (hNn : 100 * n + 100 < N) :
    (residueSet N n).card = n ∧ ∑ b ∈ residueSet N n, b = 0 ∧
      (Finset.univ \ (residueSet N n).image Neg.neg).card + n = N ∧
      ∑ a ∈ Finset.univ \ (residueSet N n).image Neg.neg, a = 0 := by
  obtain ⟨hc,hs⟩ := residue_data hN hn hNn
  refine ⟨hc,hs,?_,?_⟩
  · have h := card_sdiff_add_card_eq_card (subset_univ ((residueSet N n).image Neg.neg))
    rwa [card_image_of_injective _ neg_injective, hc, card_univ, ZMod.card] at h
  · have hu : (∑ x : ZMod N, x) = 0 := by
      apply cancel_two hN
      have he : (∑ x : ZMod N, -x) = ∑ x : ZMod N, x :=
        Equiv.sum_comp (Equiv.neg _) (fun x => x)
      rw [sum_neg_distrib] at he
      exact neg_eq_iff_add_eq_zero.mp he
    rw [sum_sdiff_eq_sub (subset_univ _), hu, sum_image neg_injective.injOn,
      sum_neg_distrib, hs, neg_zero, sub_zero]

end OrdinaryBaseChange
