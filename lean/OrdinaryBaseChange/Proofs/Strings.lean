-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OrdinaryBaseChange.Defs
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Recovering the monodromy strings from the support

Choose a longest string in either decomposition. Its endpoint furthest
from zero cannot occur in a shorter string, and among equally long strings
it determines the center. Cancel one copy and repeat.
-/

public section

namespace OrdinaryBaseChange

private theorem endpoint_detects_string {c d : ℝ} {k m : ℕ}
    (hc : -(1/2 : ℝ) < c ∧ c < 1/2) (hd : -(1/2 : ℝ) < d ∧ d < 1/2)
    (hm : m ≤ k)
    (hp : c - (k : ℝ) / 2 + ((if 0 ≤ c then k else 0 : ℕ) : ℝ) ∈ segPoints d m) :
    c = d ∧ k = m := by
  obtain ⟨i, hi, he⟩ := Multiset.mem_map.mp hp
  have hi' : i ≤ m := Nat.le_of_lt_succ (Multiset.mem_range.mp hi)
  by_cases hc' : 0 ≤ c
  · rw [ite_eq_left hc'] at he
    have hik : i = k := by
      by_contra hne
      have hlt : (i : ℝ) + 1 ≤ k := by exact_mod_cast (show i + 1 ≤ k by omega)
      have hmi : (i : ℝ) ≤ m := by exact_mod_cast hi'
      linarith
    have hmk : m = k := by omega
    rw [hik, hmk] at he
    exact ⟨by linarith, hmk.symm⟩
  · rw [ite_eq_right hc', Nat.cast_zero] at he
    have hmk : m = k := by
      by_contra hne
      have hlt : (m : ℝ) + 1 ≤ k := by exact_mod_cast (show m + 1 ≤ k by omega)
      linarith [Nat.cast_nonneg (α := ℝ) i]
    rw [hmk] at he
    have hi0 : i = 0 := by
      by_contra hn
      have h1 : (1 : ℝ) ≤ i := by exact_mod_cast (show 1 ≤ i by omega)
      linarith
    rw [hi0, Nat.cast_zero] at he
    exact ⟨by linarith, hmk.symm⟩

private theorem longest_shared {S T : Multiset (ℝ × ℕ)}
    (hS : ∀ s ∈ S, -(1/2 : ℝ) < s.1 ∧ s.1 < 1/2)
    (hT : ∀ s ∈ T, -(1/2 : ℝ) < s.1 ∧ s.1 < 1/2)
    (he : stringSupport S = stringSupport T)
    (s : ℝ × ℕ) (hs : s ∈ S) (hm : ∀ t ∈ T, t.2 ≤ s.2) : s ∈ T := by
  let j := if 0 ≤ s.1 then s.2 else 0
  have hj : j ∈ Multiset.range (s.2 + 1) := by
    rw [Multiset.mem_range]; unfold j; split <;> omega
  have hp : s.1 - (s.2 : ℝ) / 2 + (j : ℝ) ∈ stringSupport T := by
    rw [← he]
    exact Multiset.mem_bind.mpr ⟨s, hs, Multiset.mem_map.mpr ⟨j, hj, rfl⟩⟩
  obtain ⟨t, ht, hp'⟩ := Multiset.mem_bind.mp hp
  obtain ⟨h1, h2⟩ := endpoint_detects_string (hS s hs) (hT t ht) (hm t ht) hp'
  exact (Prod.ext h1 h2 : s = t).symm ▸ ht

/-- For centers strictly between the two half-bounds, equality of supports
forces equality of the full multisets of strings, including multiplicities. -/
private theorem string_unique (S T : Multiset (ℝ × ℕ))
    (hS : ∀ s ∈ S, -(1/2 : ℝ) < s.1 ∧ s.1 < 1/2)
    (hT : ∀ s ∈ T, -(1/2 : ℝ) < s.1 ∧ s.1 < 1/2)
    (he : stringSupport S = stringSupport T) : S = T := by
  classical
  induction S using Multiset.strongInductionOn generalizing T with
  | _ S ih =>
    by_cases hn : (S + T).toFinset.Nonempty
    · obtain ⟨s, hs, hm⟩ := Finset.exists_max_image _ Prod.snd hn
      simp only [Multiset.mem_toFinset, Multiset.mem_add] at hs hm
      have hb : s ∈ S ∧ s ∈ T := by
        rcases hs with hs | ht
        · exact ⟨hs, longest_shared hS hT he s hs fun t ht => hm t (.inr ht)⟩
        · exact ⟨longest_shared hT hS he.symm s ht (fun t ht => hm t (.inl ht)), ht⟩
      obtain ⟨S', rfl⟩ := Multiset.exists_cons_of_mem hb.1
      obtain ⟨T', rfl⟩ := Multiset.exists_cons_of_mem hb.2
      simp only [stringSupport, Multiset.cons_bind, add_right_inj] at he
      have h := ih S' (Multiset.lt_cons_self S' s) T'
        (fun a ha => hS a (Multiset.mem_cons_of_mem ha))
        (fun a ha => hT a (Multiset.mem_cons_of_mem ha)) he
      rw [h]
    · have h0 : S + T = 0 := by
        by_contra hx
        obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hx
        exact hn ⟨a, Multiset.mem_toFinset.mpr ha⟩
      have hz := congrArg Multiset.card h0
      rw [Multiset.card_add, Multiset.card_zero] at hz
      exact (Multiset.card_eq_zero.mp (by omega : S.card = 0)).trans
        (Multiset.card_eq_zero.mp (by omega : T.card = 0)).symm

private theorem shorter_inside {c d : ℝ} {k m : ℕ} (hk : k ≤ m)
    (hc : |c| < 1 / 2) (hd : |d| < 1 / 2)
    (hz : ∃ z : ℤ, c - (k : ℝ) / 2 - (d - (m : ℝ) / 2) = z) :
    segPoints c k ≤ segPoints d m := by
  obtain ⟨z, hz⟩ := hz
  rw [abs_lt] at hc hd
  have hkm : (k : ℝ) ≤ m := by exact_mod_cast hk
  have h0 : (-1 : ℤ) < z := by
    exact_mod_cast (show (-1 : ℝ) < z by linarith)
  have h1 : z + (k : ℤ) < (m : ℤ) + 1 := by
    exact_mod_cast (show (z : ℝ) + k < (m : ℝ) + 1 by linarith)
  have hinj : Function.Injective (fun i : ℕ => c - (k : ℝ) / 2 + (i : ℝ)) := by
    intro i j he
    exact_mod_cast add_left_cancel he
  apply (Multiset.le_iff_subset ((Multiset.nodup_range (k+1)).map hinj)).mpr
  intro x hx
  obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hx
  rw [Multiset.mem_range] at hi
  refine Multiset.mem_map.mpr ⟨z.toNat + i, Multiset.mem_range.mpr (by omega), ?_⟩
  have hcast : (z.toNat : ℝ) = (z : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ z)
  rw [Nat.cast_add, hcast]
  linarith

/-- The two segments in a common integral translate class are nested. -/
theorem sec_5_1_nested_proof (c c' : ℝ) (k k' : ℕ) (hc : |c| < 1 / 2) (hc' : |c'| < 1 / 2)
    (hz : ∃ z : ℤ, c - (k : ℝ) / 2 - (c' - (k' : ℝ) / 2) = z) :
    segPoints c k ≤ segPoints c' k' ∨ segPoints c' k' ≤ segPoints c k := by
  rcases le_total k k' with h | h
  · exact .inl (shorter_inside h hc hc' hz)
  · obtain ⟨z,hz⟩ := hz
    exact .inr (shorter_inside h hc' hc ⟨-z, by rw [Int.cast_neg]; linarith⟩)

/-- Reconstruction with the strict bounds on the absolute values of the centers. -/
theorem sec_5_1_strings_determined_proof (S T : Multiset (ℝ × ℕ))
    (hS : ∀ s ∈ S, |s.1| < 1 / 2) (hT : ∀ t ∈ T, |t.1| < 1 / 2)
    (h : stringSupport S = stringSupport T) : S = T :=
  string_unique S T (fun s hs => abs_lt.mp (hS s hs)) (fun t ht => abs_lt.mp (hT t ht)) h

end OrdinaryBaseChange
