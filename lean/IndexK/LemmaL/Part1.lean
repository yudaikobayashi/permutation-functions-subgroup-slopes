import IndexK.Defs

open Polynomial Polynomial.Bivariate
open scoped Classical

namespace IndexK
namespace LemmaLProof

variable {p : ℕ} [Fact p.Prime]

/-- In `F_p` with `p - 1 = a b`, every `c` with `c^b = 1` has at least `a` `a`-th roots. -/
theorem fiber_card (a b : ℕ) (hab : p = a * b + 1) (c : ZMod p) (hc : c ^ b = 1) :
    a ≤ (Finset.univ.filter (fun t : ZMod p => t ^ a = c)).card := by
  have hb : 0 < b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · exfalso
      rw [h, Nat.mul_zero] at hab
      exact (Fact.out : p.Prime).one_lt.ne' hab
    · exact h
  have hc0 : c ≠ 0 := by
    intro h
    rw [h, zero_pow hb.ne'] at hc
    exact zero_ne_one hc
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = a * b := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units, hab]
    simp
  obtain ⟨n, hn⟩ : ∃ n : ℕ, g ^ n = Units.mk0 c hc0 := by
    have := (mem_powers_iff_mem_zpowers).mpr (hg (Units.mk0 c hc0))
    exact (Submonoid.mem_powers_iff _ _).mp this
  have hcu : (Units.mk0 c hc0) ^ b = 1 := by
    apply Units.ext
    simpa using hc
  have hdvd : a ∣ n := by
    have h1 : g ^ (n * b) = 1 := by rw [pow_mul, hn, hcu]
    have h2 : a * b ∣ n * b := by
      rw [← hord]
      exact orderOf_dvd_of_pow_eq_one h1
    exact Nat.dvd_of_mul_dvd_mul_right hb h2
  obtain ⟨n', rfl⟩ := hdvd
  have hgab : g ^ (a * b) = 1 := by rw [← hord]; exact pow_orderOf_eq_one g
  have key : (Finset.range a).card ≤
      (Finset.univ.filter (fun t : ZMod p => t ^ a = c)).card := ?_
  · rwa [Finset.card_range] at key
  refine Finset.card_le_card_of_injOn (fun i => ((g ^ (n' + b * i) : (ZMod p)ˣ) : ZMod p)) ?_ ?_
  · intro i _
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    show ((g ^ (n' + b * i) : (ZMod p)ˣ) : ZMod p) ^ a = c
    rw [← Units.val_pow_eq_pow_val]
    have : (g ^ (n' + b * i)) ^ a = Units.mk0 c hc0 := by
      rw [← hn, ← pow_mul]
      have : (n' + b * i) * a = a * n' + (a * b) * i := by ring
      rw [this, pow_add, pow_mul (g) (a * b) i, hgab, one_pow, mul_one]
    rw [this]
    rfl
  · intro i hi j hj hij
    have hi' : i < a := Finset.mem_range.mp hi
    have hj' : j < a := Finset.mem_range.mp hj
    have h1 : g ^ (n' + b * i) = g ^ (n' + b * j) := Units.ext hij
    rw [pow_add, pow_add] at h1
    have h2 : g ^ (b * i) = g ^ (b * j) := mul_left_cancel h1
    have h3 : b * i = b * j := by
      apply pow_injOn_Iio_orderOf (x := g)
      · simp only [Set.mem_Iio]; rw [hord, mul_comm a b]; exact Nat.mul_lt_mul_of_pos_left hi' hb
      · simp only [Set.mem_Iio]; rw [hord, mul_comm a b]; exact Nat.mul_lt_mul_of_pos_left hj' hb
      · exact h2
    exact Nat.eq_of_mul_eq_mul_left hb h3

/-- The number of `e`-th roots of unity is `e`. -/
theorem card_C (k e : ℕ) (hp : p = k * e + 1) :
    (Finset.univ.filter (fun c : ZMod p => c ^ e = 1)).card = e := by
  apply le_antisymm
  · rcases Nat.eq_zero_or_pos e with h | h
    · exfalso
      rw [h, Nat.mul_zero] at hp
      exact (Fact.out : p.Prime).one_lt.ne' hp
    · calc (Finset.univ.filter (fun c : ZMod p => c ^ e = 1)).card
          ≤ (Polynomial.nthRoots e (1 : ZMod p)).toFinset.card := by
            apply Finset.card_le_card
            intro c hc
            rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots h]
            exact (Finset.mem_filter.mp hc).2
        _ ≤ Multiset.card (Polynomial.nthRoots e (1 : ZMod p)) := Multiset.toFinset_card_le _
        _ ≤ e := Polynomial.card_nthRoots e 1
  · exact fiber_card e k (by rw [hp, mul_comm]) 1 (one_pow k)

/-- A character with `ω^k = 1` is trivial on the `e`-th roots of unity. -/
theorem omega_one (k e : ℕ) (hk : 1 ≤ k) (hp : p = k * e + 1) (ω : MulChar (ZMod p) ℂ)
    (hω : ω ^ k = 1) (u : ZMod p) (hu : u ^ e = 1) : ω u = 1 := by
  have h1 := fiber_card k e hp u hu
  have hpos : 0 < (Finset.univ.filter (fun t : ZMod p => t ^ k = u)).card := by omega
  obtain ⟨t, ht⟩ := Finset.card_pos.mp hpos
  have htk : t ^ k = u := (Finset.mem_filter.mp ht).2
  have he : 0 < e := by
    rcases Nat.eq_zero_or_pos e with h | h
    · exfalso
      rw [h, Nat.mul_zero] at hp
      exact (Fact.out : p.Prime).one_lt.ne' hp
    · exact h
  have ht0 : t ≠ 0 := by
    intro h
    rw [h, zero_pow (by omega)] at htk
    rw [← htk, zero_pow he.ne'] at hu
    exact zero_ne_one hu
  rw [← htk, map_pow]
  have h2 := MulChar.pow_apply_coe ω k (Units.mk0 t ht0)
  rw [hω, MulChar.one_apply_coe] at h2
  simpa using h2.symm

/-- Geometric sum of a `k`-th root of unity. -/
theorem geom_root (k : ℕ) (ζ : ℂ) (hζ : ζ ^ k = 1) :
    ∑ i ∈ Finset.range k, ζ ^ i = if ζ = 1 then (k : ℂ) else 0 := by
  split_ifs with h
  · simp [h]
  · rw [geom_sum_eq h, hζ]; simp

end LemmaLProof
end IndexK
