/-
Lemma 12 (hyperbolas), part 3: the sets `W_P` and the bounds (eq:w), (eq:I1) for `|W_P|` and
`|W_P ∩ W_{P'}|`.
-/
import IndexK.LemmaH.Char
import IndexK.LemmaH.Comb

open Polynomial Polynomial.Bivariate
open scoped Classical

namespace IndexK
namespace LemH

variable {p : ℕ} [Fact p.Prime]

lemma mem_filter_univ' {α : Type*} [Fintype α] (q : α → Prop) {dq : DecidablePred q} (t : α) :
    t ∈ @Finset.filter α q dq Finset.univ ↔ q t := by
  simp

/-- `R_P(u) = u (u - a) / (D - b u)`, the slope of the line through `P = (b, a)` and
`Q_u = (D/u, u)`. -/
def Rf (D a b u : ZMod p) : ZMod p := u * (u - a) / (D - b * u)

/-- `W_P = {u ≠ 0 : R_P(u) ∈ C}`. -/
def Wset (e : ℕ) (D a b : ZMod p) : Finset (ZMod p) :=
  Finset.univ.filter (fun u => u ≠ 0 ∧ Rf D a b u ^ e = 1)

lemma den_ne {D b u : ZMod p} (hD : D ≠ 0) (hub : u ≠ D / b) : D - b * u ≠ 0 := by
  intro h
  have h' : D = b * u := sub_eq_zero.mp h
  by_cases hb : b = 0
  · rw [hb, zero_mul] at h'
    exact hD h'
  · apply hub
    rw [h', mul_div_cancel_left₀ u hb]

lemma Rf_ne_zero {D a b u : ZMod p} (hD : D ≠ 0) (hu0 : u ≠ 0) (hua : u ≠ a)
    (hub : u ≠ D / b) : Rf D a b u ≠ 0 :=
  div_ne_zero (mul_ne_zero hu0 (sub_ne_zero.mpr hua)) (den_ne hD hub)

lemma good_of_Rf_ne_zero {D a b u : ZMod p} (h : Rf D a b u ≠ 0) :
    u ≠ 0 ∧ u ≠ a ∧ u ≠ D / b := by
  unfold Rf at h
  refine ⟨?_, ?_, ?_⟩
  · intro hu
    apply h
    rw [hu, zero_mul, zero_div]
  · intro hu
    apply h
    rw [hu, sub_self, mul_zero, zero_div]
  · intro hu
    apply h
    by_cases hb : b = 0
    · rw [hb, div_zero] at hu
      rw [hu, zero_mul, zero_div]
    · have h1 : D - b * u = 0 := by
        rw [hu, ← mul_div_assoc, mul_div_cancel_left₀ D hb, sub_self]
      rw [h1, div_zero]

lemma mem_Wset_iff {e : ℕ} (he : 0 < e) {D a b u : ZMod p} :
    u ∈ Wset e D a b ↔ (u ≠ 0 ∧ u ≠ a ∧ u ≠ D / b) ∧ Rf D a b u ^ e = 1 := by
  simp only [Wset, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨-, h⟩
    refine ⟨good_of_Rf_ne_zero ?_, h⟩
    intro h0
    rw [h0, zero_pow he.ne'] at h
    exact zero_ne_one h
  · rintro ⟨h1, h2⟩
    exact ⟨h1.1, h2⟩

lemma omega_div {k : ℕ} (hk : 0 < k) (ω : MulChar (ZMod p) ℂ) (hω : orderOf ω = k)
    (x : ZMod p) {y : ZMod p} (hy : y ≠ 0) : ω (x / y) = ω x * ω y ^ (k - 1) := by
  have h1 : ω (x / y) * ω y = ω x := by rw [← map_mul, div_mul_cancel₀ x hy]
  have h2 : ω y ^ (k - 1) * ω y = 1 := by
    rw [← pow_succ, Nat.sub_add_cancel hk, omega_pow_k hk ω hω hy]
  calc ω (x / y) = ω (x / y) * (ω y ^ (k - 1) * ω y) := by rw [h2, mul_one]
    _ = (ω (x / y) * ω y) * ω y ^ (k - 1) := by ring
    _ = _ := by rw [h1]

lemma R_char {k : ℕ} (hk : 0 < k) (ω : MulChar (ZMod p) ℂ) (hω : orderOf ω = k)
    {D : ZMod p} (hD : D ≠ 0) (a b : ZMod p) (i : ℕ) :
    ∃ κ : ℂ, ‖κ‖ = 1 ∧ ∀ u : ZMod p, u ≠ 0 → u ≠ a → u ≠ D / b →
      ω (Rf D a b u) ^ i = κ * (ω u ^ i * ω (u - a) ^ i *
        ω (u - D / b) ^ (if b = 0 then 0 else (k - 1) * i)) := by
  by_cases hb : b = 0
  · refine ⟨(ω D ^ (k - 1)) ^ i, ?_, ?_⟩
    · rw [norm_pow, norm_pow, omega_norm hk ω hω hD, one_pow, one_pow]
    · intro u _ _ _
      rw [if_pos hb, pow_zero, mul_one, Rf, hb, zero_mul, sub_zero, omega_div hk ω hω _ hD,
        map_mul]
      ring
  · have hnb : -b ≠ 0 := neg_ne_zero.mpr hb
    refine ⟨(ω (-b) ^ (k - 1)) ^ i, ?_, ?_⟩
    · rw [norm_pow, norm_pow, omega_norm hk ω hω hnb, one_pow, one_pow]
    · intro u _ _ hub
      have hden := den_ne hD hub
      have h1 : b * (D / b) = D := by rw [← mul_div_assoc, mul_div_cancel_left₀ D hb]
      have hfac : D - b * u = (-b) * (u - D / b) := by linear_combination -h1
      rw [if_neg hb, Rf, omega_div hk ω hω _ hden, map_mul, hfac, map_mul]
      ring

lemma card_le_pred (G : Finset (ZMod p)) (h : (0 : ZMod p) ∉ G) : (G.card : ℝ) ≤ (p : ℝ) - 1 := by
  have h1 : G ⊆ Finset.univ.erase 0 := fun u hu =>
    Finset.mem_erase.mpr ⟨fun h' => h (h' ▸ hu), Finset.mem_univ _⟩
  have h2 := Finset.card_le_card h1
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card] at h2
  have h3 := (Fact.out : p.Prime).two_le
  have h4 : G.card + 1 ≤ p := by omega
  have h5 : ((G.card + 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast h4
  push_cast at h5
  linarith

/-- (eq:w): `p - 3 - (k-1) 2√p ≤ k |W_P| ≤ p - 1 + (k-1) 2√p`. -/
theorem W_card_bounds (hW : LemmaW p) {k e : ℕ} (hk2 : 2 ≤ k) (hp : p = k * e + 1)
    (ω : MulChar (ZMod p) ℂ) (hω : orderOf ω = k) {D a b : ZMod p} (hD : D ≠ 0)
    (hab : a * b ≠ D) (h0 : ¬ (a = 0 ∧ b = 0)) :
    ((p : ℝ) - 3) - ((k : ℝ) - 1) * (2 * Real.sqrt p) ≤ (k : ℝ) * ((Wset e D a b).card : ℝ) ∧
    (k : ℝ) * ((Wset e D a b).card : ℝ) ≤ ((p : ℝ) - 1) + ((k : ℝ) - 1) * (2 * Real.sqrt p) := by
  have hk : 0 < k := by omega
  have he := e_pos hp
  have hω1 : ω ≠ 1 := by
    intro h
    rw [h, orderOf_one] at hω
    omega
  obtain ⟨G, hGdef⟩ : ∃ G : Finset (ZMod p), G = Finset.univ.filter
      (fun u : ZMod p => ∀ j : Fin 3, u ≠ (![0, a, D / b] : Fin 3 → ZMod p) j) := ⟨_, rfl⟩
  have hG : ∀ u, u ∈ G ↔ (u ≠ 0 ∧ u ≠ a ∧ u ≠ D / b) := by
    intro u
    rw [hGdef, Finset.mem_filter]
    constructor
    · rintro ⟨-, h⟩
      exact ⟨h 0, h 1, h 2⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨Finset.mem_univ _, fun j => ?_⟩
      fin_cases j
      exacts [h1, h2, h3]
  have hsum : ∑ i ∈ Finset.range k, ∑ u ∈ G, ω (Rf D a b u) ^ i =
      (k : ℂ) * ((Wset e D a b).card : ℂ) := by
    rw [Finset.sum_comm]
    have h1 : ∀ u ∈ G, ∑ i ∈ Finset.range k, ω (Rf D a b u) ^ i =
        if Rf D a b u ^ e = 1 then (k : ℂ) else 0 := by
      intro u hu
      obtain ⟨h1, h2, h3⟩ := (hG u).mp hu
      exact ind_sum hp ω hω (Rf_ne_zero hD h1 h2 h3)
    rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    refine congrArg (fun n : ℕ => (k : ℂ) * (n : ℂ)) (congrArg Finset.card ?_)
    ext u
    rw [Finset.mem_filter, hG, mem_Wset_iff he]
  have hDba : ¬ D / b = a := by
    intro h
    by_cases hb0 : b = 0
    · rw [hb0, div_zero] at h
      exact h0 ⟨h.symm, hb0⟩
    · exact hab (mul_eq_of_div hb0 h)
  have hT : ∀ i, 0 < i → i < k → ‖∑ u ∈ G, ω (Rf D a b u) ^ i‖ ≤ 2 * Real.sqrt p := by
    intro i hi0 hik
    obtain ⟨κ, hκ, hκu⟩ := R_char hk ω hω hD a b i
    have h1 : ∑ u ∈ G, ω (Rf D a b u) ^ i = κ * ∑ t ∈ G, ∏ j : Fin 3,
        ω (t - (![0, a, D / b] : Fin 3 → ZMod p) j) ^
          ((![i, i, if b = 0 then 0 else (k - 1) * i] : Fin 3 → ℕ) j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu => ?_
      obtain ⟨h1, h2, h3⟩ := (hG u).mp hu
      rw [hκu u h1 h2 h3, Fin.prod_univ_three]
      show κ * (ω u ^ i * ω (u - a) ^ i * ω (u - D / b) ^ (if b = 0 then 0 else (k - 1) * i)) =
        κ * (ω (u - 0) ^ i * ω (u - a) ^ i * ω (u - D / b) ^ (if b = 0 then 0 else (k - 1) * i))
      rw [sub_zero]
    have hs : ∀ z : ZMod p, (∑ j : Fin 3, if (![0, a, D / b] : Fin 3 → ZMod p) j = z then
        ((![i, i, if b = 0 then 0 else (k - 1) * i] : Fin 3 → ℕ) j) else 0) =
        (if (0 : ZMod p) = z then i else 0) + (if a = z then i else 0) +
          (if D / b = z then (if b = 0 then 0 else (k - 1) * i) else 0) := by
      intro z
      rw [Fin.sum_univ_three]
      rfl
    have hnd : ∃ z : ZMod p, ¬ orderOf ω ∣ ∑ j : Fin 3,
        if (![0, a, D / b] : Fin 3 → ZMod p) j = z then
          ((![i, i, if b = 0 then 0 else (k - 1) * i] : Fin 3 → ℕ) j) else 0 := by
      rw [hω]
      by_cases ha0 : a = 0
      · have hb0 : b ≠ 0 := fun h => h0 ⟨ha0, h⟩
        have hDb0 : D / b ≠ 0 := div_ne_zero hD hb0
        refine ⟨D / b, ?_⟩
        rw [hs, if_neg (show ¬ (0 : ZMod p) = D / b from fun h => hDb0 h.symm),
          if_neg (show ¬ a = D / b from fun h => hDb0 (h.symm.trans ha0)),
          if_pos (rfl : D / b = D / b), if_neg hb0, zero_add, zero_add]
        exact not_dvd_km1 hk hi0 hik
      · refine ⟨a, ?_⟩
        rw [hs, if_neg (show ¬ (0 : ZMod p) = a from fun h => ha0 h.symm),
          if_pos (rfl : a = a), if_neg hDba, zero_add, add_zero]
        exact Nat.not_dvd_of_pos_of_lt hi0 hik
    obtain ⟨z, hz⟩ := hnd
    have hbd := charsum_bound hW ω hω1 (![0, a, D / b] : Fin 3 → ZMod p)
      (![i, i, if b = 0 then 0 else (k - 1) * i] : Fin 3 → ℕ) z hz
    rw [h1, norm_mul, hκ, one_mul]
    refine le_trans (le_of_eq ?_) (hbd.trans ?_)
    · congr 1
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext t
      rw [hGdef]
      constructor
      · intro h
        have h' := (mem_filter_univ' _ t).mp h
        exact (mem_filter_univ' _ t).mpr h'
      · intro h
        have h' := (mem_filter_univ' _ t).mp h
        exact (mem_filter_univ' _ t).mpr h'
    · have hc : ((Finset.univ.image (![0, a, D / b] : Fin 3 → ZMod p)).card : ℝ) ≤ 3 := by
        have h3 : (Finset.univ.image (![0, a, D / b] : Fin 3 → ZMod p)).card ≤ 3 :=
          Finset.card_image_le.trans (by simp)
        exact_mod_cast h3
      have hsq := Real.sqrt_nonneg (p : ℝ)
      nlinarith
  have hsplit := Finset.add_sum_erase (Finset.range k)
    (fun i => ∑ u ∈ G, ω (Rf D a b u) ^ i) (Finset.mem_range.mpr hk)
  simp only [pow_zero, Finset.sum_const, nsmul_eq_mul, mul_one] at hsplit
  rw [hsum] at hsplit
  have hnorm : ‖∑ x ∈ (Finset.range k).erase 0, ∑ u ∈ G, ω (Rf D a b u) ^ x‖ ≤
      ((k : ℝ) - 1) * (2 * Real.sqrt p) := by
    refine (norm_sum_le_of_le _ (fun i hi => hT i ?_ ?_)).trans ?_
    · exact Nat.pos_of_ne_zero (Finset.mem_erase.mp hi).1
    · exact Finset.mem_range.mp (Finset.mem_erase.mp hi).2
    · rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_range.mpr hk),
        Finset.card_range, Nat.cast_sub hk]
      simp
  have hS : ∑ x ∈ (Finset.range k).erase 0, ∑ u ∈ G, ω (Rf D a b u) ^ x =
      (((k : ℝ) * ((Wset e D a b).card : ℝ) - (G.card : ℝ) : ℝ) : ℂ) := by
    push_cast
    rw [← hsplit]
    ring
  rw [hS, Complex.norm_real, Real.norm_eq_abs] at hnorm
  have habs := abs_le.mp hnorm
  have hGle : (G.card : ℝ) ≤ (p : ℝ) - 1 :=
    card_le_pred G (fun h => ((hG 0).mp h).1 rfl)
  have hGge : (p : ℝ) - 3 ≤ (G.card : ℝ) := by
    have h1 : (Finset.univ : Finset (ZMod p)) ⊆ G ∪ {0, a, D / b} := by
      intro u _
      by_cases h : u ∈ ({0, a, D / b} : Finset (ZMod p))
      · exact Finset.mem_union_right _ h
      · apply Finset.mem_union_left
        rw [hG]
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
        exact h
    have h2 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
    rw [Finset.card_univ, ZMod.card] at h2
    have h3 : ({0, a, D / b} : Finset (ZMod p)).card ≤ 3 := Finset.card_le_three
    have h4 : p ≤ G.card + 3 := by omega
    have h5 : ((p : ℕ) : ℝ) ≤ ((G.card + 3 : ℕ) : ℝ) := by exact_mod_cast h4
    push_cast at h5
    linarith
  constructor
  · linarith [habs.1]
  · linarith [habs.2]

/-- (eq:I1): `k² |W_P ∩ W_{P'}| ≤ p - 1 + (k² - 1) 4√p` unless `P' = (D/a, D/b)`. -/
theorem WW_card_bound (hW : LemmaW p) {k e : ℕ} (hk2 : 2 ≤ k) (hp : p = k * e + 1)
    (ω : MulChar (ZMod p) ℂ) (hω : orderOf ω = k) {D a b a' b' : ZMod p} (hD : D ≠ 0)
    (hab : a * b ≠ D) (hab' : a' * b' ≠ D) (ha : a ≠ a') (hb : b ≠ b')
    (h0 : ¬ (a = 0 ∧ b = 0)) (h0' : ¬ (a' = 0 ∧ b' = 0))
    (hbad : ¬ (a' = D / b ∧ b' = D / a)) :
    (k : ℝ) ^ 2 * ((Wset e D a b ∩ Wset e D a' b').card : ℝ) ≤
      ((p : ℝ) - 1) + ((k : ℝ) ^ 2 - 1) * (4 * Real.sqrt p) := by
  have hk : 0 < k := by omega
  have he := e_pos hp
  have hω1 : ω ≠ 1 := by
    intro h
    rw [h, orderOf_one] at hω
    omega
  obtain ⟨G, hGdef⟩ : ∃ G : Finset (ZMod p), G = Finset.univ.filter
      (fun u : ZMod p => ∀ j : Fin 5, u ≠ (![0, a, a', D / b, D / b'] : Fin 5 → ZMod p) j) :=
    ⟨_, rfl⟩
  have hG : ∀ u, u ∈ G ↔ (u ≠ 0 ∧ u ≠ a ∧ u ≠ a' ∧ u ≠ D / b ∧ u ≠ D / b') := by
    intro u
    rw [hGdef, Finset.mem_filter]
    constructor
    · rintro ⟨-, h⟩
      exact ⟨h 0, h 1, h 2, h 3, h 4⟩
    · rintro ⟨h1, h2, h3, h4, h5⟩
      refine ⟨Finset.mem_univ _, fun j => ?_⟩
      fin_cases j
      exacts [h1, h2, h3, h4, h5]
  have hsum : ∑ x ∈ Finset.range k ×ˢ Finset.range k,
      ∑ u ∈ G, ω (Rf D a b u) ^ x.1 * ω (Rf D a' b' u) ^ x.2 =
      (k : ℂ) ^ 2 * (((Wset e D a b ∩ Wset e D a' b').card : ℕ) : ℂ) := by
    rw [Finset.sum_comm]
    have h1 : ∀ u ∈ G, ∑ x ∈ Finset.range k ×ˢ Finset.range k,
        ω (Rf D a b u) ^ x.1 * ω (Rf D a' b' u) ^ x.2 =
        if (Rf D a b u ^ e = 1 ∧ Rf D a' b' u ^ e = 1) then (k : ℂ) ^ 2 else 0 := by
      intro u hu
      obtain ⟨h1, h2, h3, h4, h5⟩ := (hG u).mp hu
      have e1 : ∑ x ∈ Finset.range k ×ˢ Finset.range k,
          ω (Rf D a b u) ^ x.1 * ω (Rf D a' b' u) ^ x.2 =
          (∑ i ∈ Finset.range k, ω (Rf D a b u) ^ i) *
            (∑ i' ∈ Finset.range k, ω (Rf D a' b' u) ^ i') := by
        simp only [Finset.sum_mul_sum, Finset.sum_product]
      rw [e1, ind_sum hp ω hω (Rf_ne_zero hD h1 h2 h4), ind_sum hp ω hω (Rf_ne_zero hD h1 h3 h5)]
      by_cases c1 : Rf D a b u ^ e = 1 <;> by_cases c2 : Rf D a' b' u ^ e = 1 <;>
        simp [c1, c2, sq]
    rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    refine congrArg (fun n : ℕ => (k : ℂ) ^ 2 * (n : ℂ)) (congrArg Finset.card ?_)
    ext u
    rw [Finset.mem_filter, hG, Finset.mem_inter, mem_Wset_iff he, mem_Wset_iff he]
    tauto
  have hT : ∀ x ∈ (Finset.range k ×ˢ Finset.range k).erase ((0 : ℕ), (0 : ℕ)),
      ‖∑ u ∈ G, ω (Rf D a b u) ^ x.1 * ω (Rf D a' b' u) ^ x.2‖ ≤ 4 * Real.sqrt p := by
    rintro ⟨i, i'⟩ hx
    have hne := (Finset.mem_erase.mp hx).1
    have hm := Finset.mem_product.mp (Finset.mem_erase.mp hx).2
    have hi : i < k := Finset.mem_range.mp hm.1
    have hi' : i' < k := Finset.mem_range.mp hm.2
    have hii : ¬ (i = 0 ∧ i' = 0) := fun h => hne (by rw [h.1, h.2])
    show ‖∑ u ∈ G, ω (Rf D a b u) ^ i * ω (Rf D a' b' u) ^ i'‖ ≤ 4 * Real.sqrt p
    obtain ⟨κ, hκ, hκu⟩ := R_char hk ω hω hD a b i
    obtain ⟨κ', hκ', hκu'⟩ := R_char hk ω hω hD a' b' i'
    have h1 : ∑ u ∈ G, ω (Rf D a b u) ^ i * ω (Rf D a' b' u) ^ i' =
        (κ * κ') * ∑ t ∈ G, ∏ j : Fin 5,
          ω (t - (![0, a, a', D / b, D / b'] : Fin 5 → ZMod p) j) ^
            ((![i + i', i, i', if b = 0 then 0 else (k - 1) * i,
              if b' = 0 then 0 else (k - 1) * i'] : Fin 5 → ℕ) j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu => ?_
      obtain ⟨h1, h2, h3, h4, h5⟩ := (hG u).mp hu
      rw [hκu u h1 h2 h4, hκu' u h1 h3 h5, Fin.prod_univ_five]
      show κ * (ω u ^ i * ω (u - a) ^ i * ω (u - D / b) ^ (if b = 0 then 0 else (k - 1) * i)) *
          (κ' * (ω u ^ i' * ω (u - a') ^ i' *
            ω (u - D / b') ^ (if b' = 0 then 0 else (k - 1) * i'))) =
        κ * κ' * (ω (u - 0) ^ (i + i') * ω (u - a) ^ i * ω (u - a') ^ i' *
          ω (u - D / b) ^ (if b = 0 then 0 else (k - 1) * i) *
          ω (u - D / b') ^ (if b' = 0 then 0 else (k - 1) * i'))
      rw [sub_zero, pow_add]
      ring
    obtain ⟨z, hz⟩ := pair_nondiv hk2 D a b a' b' i i' hi hi' hii hD hab hab' ha hb h0 h0' hbad
    have hnd : ¬ orderOf ω ∣ ∑ j : Fin 5,
        if (![0, a, a', D / b, D / b'] : Fin 5 → ZMod p) j = z then
          ((![i + i', i, i', if b = 0 then 0 else (k - 1) * i,
              if b' = 0 then 0 else (k - 1) * i'] : Fin 5 → ℕ) j) else 0 := by
      rw [hω, Fin.sum_univ_five]
      exact hz
    have hbd := charsum_bound hW ω hω1 (![0, a, a', D / b, D / b'] : Fin 5 → ZMod p)
      (![i + i', i, i', if b = 0 then 0 else (k - 1) * i,
              if b' = 0 then 0 else (k - 1) * i'] : Fin 5 → ℕ) z hnd
    rw [h1, norm_mul, norm_mul, hκ, hκ', one_mul, one_mul]
    refine le_trans (le_of_eq ?_) (hbd.trans ?_)
    · congr 1
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext t
      rw [hGdef]
      constructor
      · intro h
        have h' := (mem_filter_univ' _ t).mp h
        exact (mem_filter_univ' _ t).mpr h'
      · intro h
        have h' := (mem_filter_univ' _ t).mp h
        exact (mem_filter_univ' _ t).mpr h'
    · have hc : ((Finset.univ.image (![0, a, a', D / b, D / b'] : Fin 5 → ZMod p)).card : ℝ) ≤ 5 := by
        have h3 : (Finset.univ.image (![0, a, a', D / b, D / b'] : Fin 5 → ZMod p)).card ≤ 5 :=
          Finset.card_image_le.trans (by simp)
        exact_mod_cast h3
      have hsq := Real.sqrt_nonneg (p : ℝ)
      nlinarith
  have h00 : ((0 : ℕ), (0 : ℕ)) ∈ Finset.range k ×ˢ Finset.range k :=
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr hk, Finset.mem_range.mpr hk⟩
  have hsplit := Finset.add_sum_erase (Finset.range k ×ˢ Finset.range k)
    (fun x : ℕ × ℕ => ∑ u ∈ G, ω (Rf D a b u) ^ x.1 * ω (Rf D a' b' u) ^ x.2) h00
  simp only [pow_zero, mul_one, Finset.sum_const, nsmul_eq_mul] at hsplit
  rw [hsum] at hsplit
  have hnorm : ‖∑ x ∈ (Finset.range k ×ˢ Finset.range k).erase ((0 : ℕ), (0 : ℕ)),
      ∑ u ∈ G, ω (Rf D a b u) ^ x.1 * ω (Rf D a' b' u) ^ x.2‖ ≤
      ((k : ℝ) ^ 2 - 1) * (4 * Real.sqrt p) := by
    refine (norm_sum_le_of_le _ hT).trans ?_
    have hkk : 1 ≤ k * k := Nat.mul_pos hk hk
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem h00, Finset.card_product,
      Finset.card_range, Nat.cast_sub hkk]
    push_cast
    apply le_of_eq
    ring
  have hS : ∑ x ∈ (Finset.range k ×ˢ Finset.range k).erase ((0 : ℕ), (0 : ℕ)),
      ∑ u ∈ G, ω (Rf D a b u) ^ x.1 * ω (Rf D a' b' u) ^ x.2 =
      (((k : ℝ) ^ 2 * ((Wset e D a b ∩ Wset e D a' b').card : ℝ) - (G.card : ℝ) : ℝ) : ℂ) := by
    push_cast
    rw [← hsplit]
    ring
  rw [hS, Complex.norm_real, Real.norm_eq_abs] at hnorm
  have habs := abs_le.mp hnorm
  have hGle : (G.card : ℝ) ≤ (p : ℝ) - 1 :=
    card_le_pred G (fun h => ((hG 0).mp h).1 rfl)
  linarith [habs.2]

end LemH
end IndexK
