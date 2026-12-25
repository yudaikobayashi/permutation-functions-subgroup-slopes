/-
`k`-th powers in a finite field `F` with `k ∣ |F| - 1`: the criterion `c ^ ((q-1)/k) = 1`,
and the splitting of `X ^ k - c`.
-/
import Mathlib

open Polynomial

namespace IndexK
namespace Curve

variable {F : Type*} [Field F] [Fintype F]

theorem natCast_ne_zero_of_dvd_card_sub_one {k : ℕ} (hkq : k ∣ Fintype.card F - 1) :
    (k : F) ≠ 0 := by
  intro h
  obtain ⟨m, hm⟩ := hkq
  have h1 : ((Fintype.card F - 1 : ℕ) : F) = 0 := by
    rw [hm, Nat.cast_mul, h, zero_mul]
  have h2 : ((Fintype.card F - 1 : ℕ) : F) = -1 := by
    rw [Nat.cast_sub Fintype.card_pos, Nat.cast_card_eq_zero, Nat.cast_one, zero_sub]
  rw [h2] at h1
  exact one_ne_zero (neg_eq_zero.mp h1)

theorem card_sub_one_pos : 0 < Fintype.card F - 1 := by
  have := Fintype.one_lt_card (α := F)
  omega

/-- A generator of `Fˣ`: every unit is a power of it, and it has order `q - 1`. -/
theorem exists_generator :
    ∃ g : Fˣ, (∀ y : Fˣ, ∃ m : ℕ, g ^ m = y) ∧ orderOf g = Fintype.card F - 1 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_monoid_generator (α := Fˣ)
  have hpow : ∀ y : Fˣ, ∃ m : ℕ, g ^ m = y := fun y => (Submonoid.mem_powers_iff y g).mp (hg y)
  refine ⟨g, hpow, ?_⟩
  have hz : ∀ y : Fˣ, y ∈ Subgroup.zpowers g := fun y => by
    obtain ⟨m, hm⟩ := hpow y
    exact Subgroup.mem_zpowers_iff.mpr ⟨m, by rw [zpow_natCast, hm]⟩
  rw [orderOf_eq_card_of_forall_mem_zpowers hz, Nat.card_units, Nat.card_eq_fintype_card]

theorem pow_eq_one_iff_exists_pow_eq {k : ℕ} (hk : 0 < k) (hkq : k ∣ Fintype.card F - 1)
    {c : F} (hc : c ≠ 0) :
    c ^ ((Fintype.card F - 1) / k) = 1 ↔ ∃ b : F, b ^ k = c := by
  have hmul : k * ((Fintype.card F - 1) / k) = Fintype.card F - 1 := Nat.mul_div_cancel' hkq
  constructor
  · intro h
    obtain ⟨g, hg, hord⟩ := exists_generator (F := F)
    obtain ⟨m, hm⟩ := hg (Units.mk0 c hc)
    have hn0 : 0 < (Fintype.card F - 1) / k := by
      rcases Nat.eq_zero_or_pos ((Fintype.card F - 1) / k) with h0 | h0
      · rw [h0, mul_zero] at hmul
        have := card_sub_one_pos (F := F)
        omega
      · exact h0
    have h1 : g ^ (m * ((Fintype.card F - 1) / k)) = 1 := by
      rw [pow_mul, hm]
      exact Units.ext (by simpa using h)
    have h2' : orderOf g ∣ m * ((Fintype.card F - 1) / k) := orderOf_dvd_of_pow_eq_one h1
    rw [hord] at h2'
    have h2 : k * ((Fintype.card F - 1) / k) ∣ m * ((Fintype.card F - 1) / k) := by
      rw [hmul]
      exact h2'
    obtain ⟨j, hj⟩ := Nat.dvd_of_mul_dvd_mul_right hn0 h2
    refine ⟨((g ^ j : Fˣ) : F), ?_⟩
    have h3 : (g ^ j) ^ k = Units.mk0 c hc := by rw [← pow_mul, mul_comm, ← hj, hm]
    have h4 := congrArg (fun x : Fˣ => (x : F)) h3
    simpa using h4
  · rintro ⟨b, rfl⟩
    have hb : b ≠ 0 := fun h => hc (by rw [h, zero_pow hk.ne'])
    rw [← pow_mul, hmul]
    exact FiniteField.pow_card_sub_one_eq_one b hb

theorem exists_primitiveRoot {k : ℕ} (_hk : 0 < k) (hkq : k ∣ Fintype.card F - 1) :
    ∃ ζ : F, IsPrimitiveRoot ζ k := by
  obtain ⟨g, -, hord⟩ := exists_generator (F := F)
  have hmul : k * ((Fintype.card F - 1) / k) = Fintype.card F - 1 := Nat.mul_div_cancel' hkq
  have hn0 : (Fintype.card F - 1) / k ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hmul
    have := card_sub_one_pos (F := F)
    omega
  have h1 : orderOf (g ^ ((Fintype.card F - 1) / k)) = k := by
    rw [orderOf_pow_of_dvd hn0 (by rw [hord]; exact Dvd.intro_left _ hmul), hord]
    exact Nat.div_eq_of_eq_mul_left (Nat.pos_of_ne_zero hn0) hmul.symm
  refine ⟨((g ^ ((Fintype.card F - 1) / k) : Fˣ) : F), ?_⟩
  rw [IsPrimitiveRoot.coe_units_iff]
  have h2 := IsPrimitiveRoot.orderOf (g ^ ((Fintype.card F - 1) / k))
  rwa [h1] at h2

/-- `X ^ k - c` is separable and splits over `F` when `c ≠ 0` is a `k`-th power. -/
theorem X_pow_sub_C_separable_splits {k : ℕ} (hk : 0 < k) (hkq : k ∣ Fintype.card F - 1)
    {c : F} (hc : c ≠ 0) (hb : ∃ b : F, b ^ k = c) :
    (X ^ k - C c : F[X]).Separable ∧ (X ^ k - C c : F[X]).Splits := by
  refine ⟨separable_X_pow_sub_C c (natCast_ne_zero_of_dvd_card_sub_one hkq) hc, ?_⟩
  obtain ⟨ζ, hζ⟩ := exists_primitiveRoot hk hkq
  rw [splits_iff_card_roots]
  have h := hζ.card_nthRoots c
  rw [ite_eq_left hb] at h
  rw [natDegree_X_pow_sub_C]
  exact h

end Curve
end IndexK

#print axioms IndexK.Curve.X_pow_sub_C_separable_splits
#print axioms IndexK.Curve.pow_eq_one_iff_exists_pow_eq
