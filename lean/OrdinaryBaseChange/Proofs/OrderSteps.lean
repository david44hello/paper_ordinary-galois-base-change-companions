-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OrdinaryBaseChange.Defs
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.RingTheory.IntegralDomain
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.Algebra.Order.Group.Unbundled.Int
public import Mathlib.Algebra.GroupWithZero.Units.Fintype

/-! # Order, root-of-unity and residue steps (§2.2, §2.3, §3.1, §4.1) -/

@[expose] public section

namespace OrdinaryBaseChange

/-- A product of integer powers of one element is the power by the sum of the exponents. -/
private lemma obcOS_prod_zpow {G : Type*} [CommGroup G] (t : G) {ι : Type*} (s : Finset ι)
    (f : ι → ℤ) : ∏ i ∈ s, t ^ f i = t ^ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add]

/-- The symmetric exponents `n - 1 - 2i` (`0 ≤ i < n`) sum to zero: `i ↦ n - 1 - i` negates them. -/
private lemma obcOS_sum_sym (n : ℕ) : ∑ i : Fin n, ((n : ℤ) - 1 - 2 * (i : ℤ)) = 0 := by
  have h := Equiv.sum_comp (Fin.revPerm (n := n)) (fun i : Fin n => ((n : ℤ) - 1 - 2 * (i : ℤ)))
  have h2 : ∀ i : Fin n, ((n : ℤ) - 1 - 2 * ((Fin.revPerm i : Fin n) : ℤ)) =
      -((n : ℤ) - 1 - 2 * (i : ℤ)) := by
    intro i
    have h3 : ((Fin.revPerm i : Fin n) : ℕ) = n - (i + 1) := by
      rw [Fin.revPerm_apply, Fin.val_rev]
    have := i.isLt
    omega
  simp only [h2, Finset.sum_neg_distrib] at h
  linarith

theorem sec_2_2_distinct_powers_proof {G : Type*} [CommGroup G] (t : G) (n : ℕ)
    (ht : ∀ m : ℕ, 0 < m → m < n → (t ^ 2) ^ m ≠ 1) :
    Function.Injective (fun i : Fin n => t ^ ((n : ℤ) - 1 - 2 * (i : ℤ))) ∧
      ∏ i : Fin n, t ^ ((n : ℤ) - 1 - 2 * (i : ℤ)) = 1 := by
  refine ⟨?_, ?_⟩
  · have key : ∀ a b : Fin n, (a : ℕ) < b →
        t ^ ((n : ℤ) - 1 - 2 * (a : ℤ)) ≠ t ^ ((n : ℤ) - 1 - 2 * (b : ℤ)) := by
      intro a b hab heq
      apply ht ((b : ℕ) - a) (by omega) (by have := b.isLt; omega)
      have e1 : ((n : ℤ) - 1 - 2 * (a : ℤ)) =
          ((n : ℤ) - 1 - 2 * (b : ℤ)) + ((2 * ((b : ℕ) - a) : ℕ) : ℤ) := by
        omega
      rw [e1, zpow_add, zpow_natCast, pow_mul] at heq
      exact mul_left_cancel (heq.trans (mul_one _).symm)
    intro i j hij
    have hij' : t ^ ((n : ℤ) - 1 - 2 * (i : ℤ)) = t ^ ((n : ℤ) - 1 - 2 * (j : ℤ)) := hij
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · exact key i j h hij'
    · exact key j i h hij'.symm
  · rw [obcOS_prod_zpow, obcOS_sum_sym, zpow_zero]

theorem sec_2_2_primitive_diagonal_proof {k : Type*} [Field k] [Fintype k] {p n : ℕ}
    [Fact p.Prime] [CharP k p] (hp : 2 * (n + 1) < p) (u : kˣ)
    (hu : ∀ x : kˣ, x ∈ Subgroup.zpowers u) :
    Function.Injective (fun i : Fin n => u ^ ((n : ℤ) - 1 - 2 * (i : ℤ))) ∧
      ∏ i : Fin n, u ^ ((n : ℤ) - 1 - 2 * (i : ℤ)) = 1 := by
  apply sec_2_2_distinct_powers_proof
  intro m hm hmn h
  have hord : orderOf u = Fintype.card k - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hu, Nat.card_units, Nat.card_eq_fintype_card]
  have hcard : p ≤ Fintype.card k := by
    obtain ⟨f, -, hf⟩ := FiniteField.card k p
    rw [hf]
    exact Nat.le_self_pow f.ne_zero p
  rw [← pow_mul] at h
  have hd := orderOf_dvd_of_pow_eq_one h
  rw [hord] at hd
  have := Nat.le_of_dvd (by omega) hd
  omega

theorem sec_2_3_scalar_value_proof {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 0 < n) (hp : n < p - 1)
    (c : (ZMod p)ˣ) (hc : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers c) : c ^ n ≠ 1 := by
  intro h
  have hord : orderOf c = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hc, Nat.card_eq_fintype_card, ZMod.card_units]
  have hd := orderOf_dvd_of_pow_eq_one h
  rw [hord] at hd
  have := Nat.le_of_dvd hn hd
  omega

theorem sec_2_3_exponent_proof {p n : ℕ} (hp : p.Prime) (hn : n < p) :
    ∃ e : ℕ, n.factorial ∣ e ∧ e % p = 1 := by
  have := Fact.mk hp
  refine ⟨n.factorial ^ (p - 1), dvd_pow_self _ (by have := hp.two_le; omega), ?_⟩
  have hne : ((n.factorial : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff (ZMod p) p, hp.dvd_factorial]
    omega
  have h1 := ZMod.pow_card_sub_one_eq_one hne
  have h2 : ((n.factorial ^ (p - 1) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
    push_cast
    exact h1
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hp.one_lt] at h2
  exact h2

theorem sec_3_1_q_choice_proof {q N n : ℕ} [Fact q.Prime] (hn : 0 < n) (_hN : 0 < N)
    (hq : q % (4 * N * n) = 1) :
    IsSquare (-1 : ZMod q) ∧ Nat.card (rootsOfUnity n (ZMod q)) = n := by
  have hq2 := (Fact.out : q.Prime).two_le
  refine ⟨?_, ?_⟩
  · have h4 : (4 : ℕ) ∣ 4 * N * n := dvd_mul_of_dvd_left (dvd_mul_right 4 N) n
    have hmod : q % 4 = 1 := by
      rw [← Nat.mod_mod_of_dvd q h4, hq]
    rw [ZMod.exists_sq_eq_neg_one_iff]
    omega
  · have : NeZero n := ⟨hn.ne'⟩
    have hdvd : n ∣ q - 1 := by
      have h1 : 4 * N * n ∣ q - q % (4 * N * n) := Nat.dvd_sub_mod q
      rw [hq] at h1
      exact dvd_trans (dvd_mul_left n (4 * N)) h1
    obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod q)ˣ)
    rw [Nat.card_eq_fintype_card, ZMod.card_units] at hg
    have hord : orderOf (g ^ (orderOf g / n)) = n :=
      orderOf_pow_orderOf_div (by rw [hg]; omega) (by rw [hg]; exact hdvd)
    exact (IsPrimitiveRoot.iff_orderOf.2 hord).card_rootsOfUnity'

theorem prop_4_1_sym_spectrum_proof {q n : ℕ} [Fact q.Prime] (hq : 2 * n < q) :
    Function.Injective (fun i : Fin n => (((n : ℤ) - 1 - 2 * (i : ℤ) : ℤ) : ZMod q)) ∧
      ∀ i : ℕ, i + 1 < n → ((i + 1 : ℕ) : ZMod q) ≠ 0 ∧ ((n - 1 - i : ℕ) : ZMod q) ≠ 0 := by
  refine ⟨?_, ?_⟩
  · intro i j hij
    have hij' : (((n : ℤ) - 1 - 2 * (i : ℤ) : ℤ) : ZMod q) =
        (((n : ℤ) - 1 - 2 * (j : ℤ) : ℤ) : ZMod q) := hij
    have h0 := sub_eq_zero.2 hij'
    rw [← Int.cast_sub, CharP.intCast_eq_zero_iff (ZMod q) q] at h0
    have hi := i.isLt
    have hj := j.isLt
    have h1 := Int.eq_zero_of_abs_lt_dvd h0 (by rw [abs_lt]; constructor <;> omega)
    exact Fin.ext (by omega)
  · intro i hi
    have hne : ∀ m : ℕ, 0 < m → m < q → ((m : ℕ) : ZMod q) ≠ 0 := by
      intro m hm hmq h
      rw [CharP.cast_eq_zero_iff (ZMod q) q] at h
      have := Nat.le_of_dvd hm h
      omega
    exact ⟨hne _ (by omega) (by omega), hne _ (by omega) (by omega)⟩

end OrdinaryBaseChange
