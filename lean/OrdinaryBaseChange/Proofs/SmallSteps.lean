-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OrdinaryBaseChange.Defs
public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

/-! # Small computational steps: §3.1, §3.2, Proposition 4.1 and §7.1 -/

@[expose] public section

namespace OrdinaryBaseChange

/-- An odd prime does not divide `16`. -/
private lemma obcSmall_not_dvd_sixteen {ℓ : ℕ} (hℓ : ℓ.Prime) (h2 : ℓ ≠ 2) :
    ¬ (ℓ : ℤ) ∣ 16 := by
  intro h
  have hP : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp hℓ
  have h' : (ℓ : ℤ) ∣ (2 : ℤ) ^ 4 := by norm_num; exact h
  have h2' : (ℓ : ℤ) ∣ ((2 : ℕ) : ℤ) := by exact_mod_cast hP.dvd_of_dvd_pow h'
  exact h2 ((Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp (Int.natCast_dvd_natCast.mp h2'))

theorem sec_3_1_legendre_invariants_proof (b : ℤ) :
    (⟨0, -(1 + b), 0, b, 0⟩ : WeierstrassCurve ℤ).Δ = 16 * b ^ 2 * (b - 1) ^ 2 ∧
      (⟨0, -(1 + b), 0, b, 0⟩ : WeierstrassCurve ℤ).c₄ = 16 * (b ^ 2 - b + 1) ∧
      ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 → (ℓ : ℤ) ∣ b → ¬ (ℓ : ℤ) ^ 2 ∣ b →
        padicValInt ℓ (⟨0, -(1 + b), 0, b, 0⟩ : WeierstrassCurve ℤ).Δ = 2 ∧
          ¬ (ℓ : ℤ) ∣ (⟨0, -(1 + b), 0, b, 0⟩ : WeierstrassCurve ℤ).c₄ := by
  have hΔ : (⟨0, -(1 + b), 0, b, 0⟩ : WeierstrassCurve ℤ).Δ = 16 * b ^ 2 * (b - 1) ^ 2 := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  have hc : (⟨0, -(1 + b), 0, b, 0⟩ : WeierstrassCurve ℤ).c₄ = 16 * (b ^ 2 - b + 1) := by
    simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    ring
  refine ⟨hΔ, hc, ?_⟩
  intro ℓ hℓ h2 hdvd hndvd
  have hP : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp hℓ
  have h16 := obcSmall_not_dvd_sixteen hℓ h2
  have hb1 : ¬ (ℓ : ℤ) ∣ b - 1 := by
    intro h
    have : (ℓ : ℤ) ∣ 1 := by
      have := dvd_sub hdvd h
      simpa using this
    exact hP.not_dvd_one this
  rw [hΔ, hc]
  refine ⟨?_, ?_⟩
  · have hb0 : b ≠ 0 := by
      rintro rfl
      exact hndvd (dvd_zero _)
    have hbm1 : b - 1 ≠ 0 := by
      intro h
      exact hb1 (h ▸ dvd_zero _)
    have hne : (16 * b ^ 2 * (b - 1) ^ 2 : ℤ) ≠ 0 := by positivity
    have hℓ1 : ℓ ≠ 1 := hℓ.ne_one
    have hge : 2 ≤ padicValInt ℓ (16 * b ^ 2 * (b - 1) ^ 2) := by
      have hd : (ℓ : ℤ) ^ 2 ∣ 16 * b ^ 2 * (b - 1) ^ 2 :=
        Dvd.dvd.mul_right (Dvd.dvd.mul_left (pow_dvd_pow_of_dvd hdvd 2) _) _
      rcases (padicValInt_dvd_iff_of_ne_one hℓ1 2 _).mp hd with h | h
      · exact absurd h hne
      · exact h
    have hlt : ¬ 3 ≤ padicValInt ℓ (16 * b ^ 2 * (b - 1) ^ 2) := by
      intro h3
      have hd3 : (ℓ : ℤ) ^ 3 ∣ 16 * b ^ 2 * (b - 1) ^ 2 :=
        (padicValInt_dvd_iff_of_ne_one hℓ1 3 _).mpr (Or.inr h3)
      obtain ⟨c, rfl⟩ := hdvd
      have hℓ0 : ((ℓ : ℤ) ^ 2) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hℓ.ne_zero)
      have hd' : (ℓ : ℤ) ^ 2 * (ℓ : ℤ) ∣ (ℓ : ℤ) ^ 2 * (16 * c ^ 2 * ((ℓ : ℤ) * c - 1) ^ 2) := by
        have e1 : (ℓ : ℤ) ^ 2 * (ℓ : ℤ) = (ℓ : ℤ) ^ 3 := by ring
        have e2 : (ℓ : ℤ) ^ 2 * (16 * c ^ 2 * ((ℓ : ℤ) * c - 1) ^ 2) =
            16 * ((ℓ : ℤ) * c) ^ 2 * ((ℓ : ℤ) * c - 1) ^ 2 := by ring
        rw [e1, e2]
        exact hd3
      have hX := (mul_dvd_mul_iff_left hℓ0).mp hd'
      rcases hP.dvd_or_dvd hX with h | h
      · rcases hP.dvd_or_dvd h with h' | h'
        · exact h16 h'
        · have hc' := hP.dvd_of_dvd_pow h'
          apply hndvd
          rw [pow_two]
          exact mul_dvd_mul_left _ hc'
      · exact hb1 (hP.dvd_of_dvd_pow h)
    omega
  · intro h
    rcases hP.dvd_or_dvd h with h' | h'
    · exact h16 h'
    · have hbb : (ℓ : ℤ) ∣ b ^ 2 - b := by
        have : b ^ 2 - b = b * (b - 1) := by ring
        rw [this]
        exact Dvd.dvd.mul_right hdvd _
      have : (ℓ : ℤ) ∣ 1 := by
        have := dvd_sub h' hbb
        have e : b ^ 2 - b + 1 - (b ^ 2 - b) = 1 := by ring
        rwa [e] at this
      exact hP.not_dvd_one this

theorem sec_3_1_trace_zero_proof {z : ℕ} [Fact z.Prime] (hz : z % 4 = 3) :
    ∑ x : ZMod z, quadraticChar (ZMod z) (x * (x - 1) * (x + 1)) = 0 := by
  have hneg : quadraticChar (ZMod z) (-1) = -1 := by
    rw [quadraticChar_neg_one_iff_not_isSquare, FiniteField.isSquare_neg_one_iff, ZMod.card]
    omega
  have hpt : ∀ x : ZMod z, quadraticChar (ZMod z) ((-x) * (-x - 1) * (-x + 1)) =
      -quadraticChar (ZMod z) (x * (x - 1) * (x + 1)) := by
    intro x
    have e : (-x) * (-x - 1) * (-x + 1) = (-1) * (x * (x - 1) * (x + 1)) := by ring
    rw [e, map_mul, hneg, neg_one_mul]
  have hsum : ∑ x : ZMod z, quadraticChar (ZMod z) (x * (x - 1) * (x + 1)) =
      ∑ x : ZMod z, quadraticChar (ZMod z) ((-x) * (-x - 1) * (-x + 1)) :=
    (Equiv.sum_comp (Equiv.neg (ZMod z))
      (fun x => quadraticChar (ZMod z) (x * (x - 1) * (x + 1)))).symm
  simp only [hpt, Finset.sum_neg_distrib] at hsum
  linarith

theorem sec_3_2_quotient_power_proof {G : Type*} [CommGroup G] (x a : G) (n : ℕ) :
    x ^ n * a ^ (-(2 * ((n * (n - 1) / 2 : ℕ) : ℤ))) = (x * a ^ (1 - (n : ℤ))) ^ n := by
  have h2 : 2 * (n * (n - 1) / 2) = n * (n - 1) :=
    Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self n)
  have hz : -(2 * ((n * (n - 1) / 2 : ℕ) : ℤ)) = (1 - (n : ℤ)) * n := by
    have hc : (2 * ((n * (n - 1) / 2 : ℕ) : ℤ)) = ((n * (n - 1) : ℕ) : ℤ) := by
      exact_mod_cast h2
    rw [hc]
    rcases n with _ | m
    · simp
    · simp only [Nat.add_sub_cancel]
      push_cast
      ring
  rw [hz, mul_pow, zpow_mul, zpow_natCast]

theorem prop_4_1_commutator_proof {R : Type*} [CommRing R] (x : R) :
    !![1, x; 0, 1] * !![1, 0; 0, -1] * !![1, -x; 0, 1] * !![1, 0; 0, -1] =
      (!![1, 2 * x; 0, 1] : Matrix (Fin 2) (Fin 2) R) := by
  simp only [Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [two_mul]

theorem sec_7_1_odd_unbounded_proof (d : ℕ → ℕ) (hodd : ∀ j, Odd (d j)) (h3 : ∀ j, 3 ∣ d j)
    (j : ℕ) : Odd (∏ i ∈ Finset.range j, d i) ∧ 3 ^ j ≤ ∏ i ∈ Finset.range j, d i := by
  have hge : ∀ i, 3 ≤ d i := by
    intro i
    have hne : d i ≠ 0 := by
      intro h0
      have := hodd i
      rw [h0] at this
      exact (Nat.not_odd_zero) this
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero hne) (h3 i)
  induction j with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, pow_succ]
    exact ⟨ih.1.mul (hodd k), Nat.mul_le_mul ih.2 (hge k)⟩

end OrdinaryBaseChange
