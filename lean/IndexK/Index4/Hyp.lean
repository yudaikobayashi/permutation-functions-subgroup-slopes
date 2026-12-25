/-
Statement (∗) of §7.1 and Lemma 21 (3) of the paper (points of Γ on a hyperbola).
-/
import IndexK.Index4.Defs

open Polynomial Polynomial.Bivariate

open scoped Classical

namespace IndexK

namespace Hyp

variable {p : ℕ} [Fact p.Prime]

/-- Two different classes whose product is `δ` do not both meet `V`. -/
theorem pair_empty {e : ℕ} (V : Finset (ZMod p)) {δ : ZMod p}
    (hV : ∀ u ∈ V, ∀ u' ∈ V, u ≠ u' → (u * u') ^ e ≠ δ) {s s' : ZMod p} (hne : s ≠ s')
    (hs : s * s' = δ) : (∀ u ∈ V, u ^ e ≠ s) ∨ (∀ u ∈ V, u ^ e ≠ s') := by
  by_contra h
  push Not at h
  obtain ⟨⟨u, hu, hus⟩, ⟨u', hu', hus'⟩⟩ := h
  refine hV u hu u' hu' ?_ ?_
  · rintro rfl
    exact hne (hus.symm.trans hus')
  · rw [mul_pow, hus, hus', hs]

/-- A class whose square is `δ` contains at most one element of `V`. -/
theorem fixed_card {e : ℕ} (V : Finset (ZMod p)) {δ : ZMod p}
    (hV : ∀ u ∈ V, ∀ u' ∈ V, u ≠ u' → (u * u') ^ e ≠ δ) {s : ZMod p}
    (hs : s * s = δ) : (V.filter (fun u => u ^ e = s)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  rw [Finset.mem_filter] at ha hb
  by_contra hab
  exact hV a ha.1 b hb.1 hab (by rw [mul_pow, ha.2, hb.2, hs])

/-- A representative of the class `t`, if it meets `V`. -/
theorem rep {e : ℕ} (V : Finset (ZMod p)) (t : ZMod p) :
    ∃ w : ZMod p, ∀ u ∈ V, u ^ e = t → u ^ e = w ^ e := by
  by_cases hex : ∃ w ∈ V, w ^ e = t
  · obtain ⟨w, _, hwe⟩ := hex
    exact ⟨w, fun u _ h => h.trans hwe.symm⟩
  · exact ⟨0, fun u hu h => absurd ⟨u, hu, h⟩ hex⟩

theorem even_case {e : ℕ} (V : Finset (ZMod p)) (t1 t2 t3 t4 : ZMod p)
    (hall : ∀ u ∈ V, u ^ e = t1 ∨ u ^ e = t2 ∨ u ^ e = t3 ∨ u ^ e = t4)
    (h1 : (V.filter (fun u => u ^ e = t1)).card ≤ 1)
    (h2 : (V.filter (fun u => u ^ e = t2)).card ≤ 1)
    (h4 : ∀ u ∈ V, u ^ e ≠ t4) :
    ∃ w : ZMod p, (V.filter (fun u => u ^ e ≠ w ^ e)).card ≤ 2 := by
  obtain ⟨w, hw⟩ := rep (e := e) V t3
  refine ⟨w, ?_⟩
  calc (V.filter (fun u => u ^ e ≠ w ^ e)).card
      ≤ (V.filter (fun u => u ^ e = t1) ∪ V.filter (fun u => u ^ e = t2)).card := by
        apply Finset.card_le_card
        intro u hu
        rw [Finset.mem_filter] at hu
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        rcases hall u hu.1 with h | h | h | h
        · exact Or.inl ⟨hu.1, h⟩
        · exact Or.inr ⟨hu.1, h⟩
        · exact absurd (hw u hu.1 h) hu.2
        · exact absurd h (h4 u hu.1)
    _ ≤ (V.filter (fun u => u ^ e = t1)).card + (V.filter (fun u => u ^ e = t2)).card :=
        Finset.card_union_le _ _
    _ ≤ 2 := by omega

theorem odd_case {e : ℕ} (V : Finset (ZMod p)) (t1 t2 t3 t4 : ZMod p)
    (hall : ∀ u ∈ V, u ^ e = t1 ∨ u ^ e = t2 ∨ u ^ e = t3 ∨ u ^ e = t4)
    (h2 : ∀ u ∈ V, u ^ e ≠ t2) (h4 : ∀ u ∈ V, u ^ e ≠ t4) :
    ∃ w w' : ZMod p, ∀ u ∈ V, u ^ e = w ^ e ∨ u ^ e = w' ^ e := by
  obtain ⟨w, hw⟩ := rep (e := e) V t1
  obtain ⟨w', hw'⟩ := rep (e := e) V t3
  refine ⟨w, w', fun u hu => ?_⟩
  rcases hall u hu with h | h | h | h
  · exact Or.inl (hw u hu h)
  · exact absurd h (h2 u hu)
  · exact Or.inr (hw' u hu h)
  · exact absurd h (h4 u hu)

/-- Statement (∗) of §7.1. -/
theorem star (p e : ℕ) [Fact p.Prime] : Star p e := by
  intro hp V h0 d hd hV
  have hpr := (Fact.out : p.Prime)
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by norm_num) h'
    have := hpr.two_le
    omega
  obtain ⟨ι, hι⟩ : ∃ ι : ZMod p, ι * ι = -1 := by
    have hsq : IsSquare (-1 : ZMod p) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
    obtain ⟨r, hr⟩ := hsq
    exact ⟨r, hr.symm⟩
  have four : ∀ t : ZMod p, t ^ 4 = 1 → t = 1 ∨ t = -1 ∨ t = ι ∨ t = -ι := by
    intro t ht
    have h : (t - 1) * ((t + 1) * ((t - ι) * (t + ι))) = 0 := by
      linear_combination ht - (t ^ 2 - 1) * hι
    rcases mul_eq_zero.1 h with h | h
    · left; linear_combination h
    rcases mul_eq_zero.1 h with h | h
    · right; left; linear_combination h
    rcases mul_eq_zero.1 h with h | h
    · right; right; left; linear_combination h
    · right; right; right; linear_combination h
  have pow4 : ∀ u : ZMod p, u ≠ 0 → (u ^ e) ^ 4 = 1 := by
    intro u hu
    rw [← pow_mul]
    have h := ZMod.pow_card_sub_one_eq_one hu
    rwa [show p - 1 = e * 4 by omega] at h
  have hall : ∀ u ∈ V, u ^ e = 1 ∨ u ^ e = -1 ∨ u ^ e = ι ∨ u ^ e = -ι :=
    fun u hu => four _ (pow4 u (by rintro rfl; exact h0 hu))
  have n1 : (1 : ZMod p) ≠ -1 := fun h => h2 (by linear_combination h)
  have n2 : ι ≠ -ι := fun h => h2 (by linear_combination (-ι) * h + 2 * hι)
  have n3 : (1 : ZMod p) ≠ ι := fun h => h2 (by linear_combination hι + (ι + 1) * h)
  have n4 : (-1 : ZMod p) ≠ -ι := fun h => h2 (by linear_combination hι - (ι + 1) * h)
  have n5 : (1 : ZMod p) ≠ -ι := fun h => h2 (by linear_combination hι + (1 - ι) * h)
  have n6 : (-1 : ZMod p) ≠ ι := fun h => h2 (by linear_combination hι - (1 - ι) * h)
  rcases four _ (pow4 d hd) with hδ | hδ | hδ | hδ <;> rw [hδ] at hV
  · -- δ = 1
    left
    have f1 := fixed_card V hV (s := 1) (by ring)
    have f2 := fixed_card V hV (s := -1) (by ring)
    rcases pair_empty V hV (s := ι) (s' := -ι) n2 (by linear_combination -hι) with h | h
    · exact even_case V 1 (-1) (-ι) ι (fun u hu => by have := hall u hu; tauto) f1 f2 h
    · exact even_case V 1 (-1) ι (-ι) hall f1 f2 h
  · -- δ = -1
    left
    have f1 := fixed_card V hV (s := ι) hι
    have f2 := fixed_card V hV (s := -ι) (by linear_combination hι)
    rcases pair_empty V hV (s := 1) (s' := -1) n1 (by ring) with h | h
    · exact even_case V ι (-ι) (-1) 1 (fun u hu => by have := hall u hu; tauto) f1 f2 h
    · exact even_case V ι (-ι) 1 (-1) (fun u hu => by have := hall u hu; tauto) f1 f2 h
  · -- δ = ι
    right
    rcases pair_empty V hV (s := 1) (s' := ι) n3 (by ring) with h | h <;>
      rcases pair_empty V hV (s := -1) (s' := -ι) n4 (by ring) with h' | h'
    · exact odd_case V ι 1 (-ι) (-1) (fun u hu => by have := hall u hu; tauto) h h'
    · exact odd_case V ι 1 (-1) (-ι) (fun u hu => by have := hall u hu; tauto) h h'
    · exact odd_case V 1 ι (-ι) (-1) (fun u hu => by have := hall u hu; tauto) h h'
    · exact odd_case V 1 ι (-1) (-ι) (fun u hu => by have := hall u hu; tauto) h h'
  · -- δ = -ι
    right
    rcases pair_empty V hV (s := 1) (s' := -ι) n5 (by ring) with h | h <;>
      rcases pair_empty V hV (s := -1) (s' := ι) n6 (by ring) with h' | h'
    · exact odd_case V (-ι) 1 ι (-1) (fun u hu => by have := hall u hu; tauto) h h'
    · exact odd_case V (-ι) 1 (-1) ι (fun u hu => by have := hall u hu; tauto) h h'
    · exact odd_case V 1 (-ι) ι (-1) (fun u hu => by have := hall u hu; tauto) h h'
    · exact odd_case V 1 (-ι) (-1) ι (fun u hu => by have := hall u hu; tauto) h h'

/-- Lemma 21 (3). -/
theorem lemmaA3 (p e : ℕ) [Fact p.Prime] : LemmaA3 p e := by
  intro hp he Γ hΓ x₀ y₀ D hD
  obtain ⟨G, hG⟩ : ∃ G, G = Γ.filter (fun P => OnHyp x₀ y₀ D P) := ⟨_, rfl⟩
  rw [← hG]
  have hGmem : ∀ P ∈ G, P ∈ Γ ∧ (P.1 - x₀) * (P.2 - y₀) = D := by
    intro P hP
    rw [hG, Finset.mem_filter] at hP
    exact hP
  have hinj : Set.InjOn (fun P : ZMod p × ZMod p => P.2 - y₀) G := by
    intro P hP Q hQ h
    exact hΓ.y_inj P (hGmem P hP).1 Q (hGmem Q hQ).1 (sub_left_inj.1 h)
  obtain ⟨V, hVdef⟩ : ∃ V, V = G.image (fun P : ZMod p × ZMod p => P.2 - y₀) := ⟨_, rfl⟩
  have hcard : V.card = G.card := by
    rw [hVdef]
    exact Finset.card_image_of_injOn hinj
  have hVmem : ∀ u ∈ V, ∃ P ∈ Γ, P.2 - y₀ = u ∧ (P.1 - x₀) * u = D := by
    intro u hu
    rw [hVdef] at hu
    obtain ⟨P, hP, hPu⟩ := Finset.mem_image.1 hu
    have hPu' : P.2 - y₀ = u := hPu
    refine ⟨P, (hGmem P hP).1, hPu', ?_⟩
    rw [← hPu']
    exact (hGmem P hP).2
  have hD' : -D ≠ 0 := neg_ne_zero.2 hD
  have h0 : (0 : ZMod p) ∉ V := by
    intro h
    obtain ⟨P, _, _, hP2⟩ := hVmem 0 h
    apply hD
    rw [← hP2, mul_zero]
  have hVV : ∀ u ∈ V, ∀ u' ∈ V, u ≠ u' → (u * u') ^ e ≠ (-D) ^ e := by
    intro u hu u' hu' hne hpow
    obtain ⟨P, hP, hPu, hP2⟩ := hVmem u hu
    obtain ⟨Q, hQ, hQu, hQ2⟩ := hVmem u' hu'
    have hPQ : P ≠ Q := by
      rintro rfl
      exact hne (hPu.symm.trans hQu)
    refine hΓ.slope P hP Q hQ hPQ (u * u' / (-D)) ?_ ?_
    · rw [div_pow, hpow, div_self]
      exact pow_ne_zero _ hD'
    · rw [div_mul_eq_mul_div, eq_div_iff hD']
      linear_combination (-D) * (hQu - hPu) - u * hQ2 + u' * hP2
  have hroots : ∀ c : ZMod p, (V.filter (fun u => u ^ e = c)).card ≤ e := by
    intro c
    calc (V.filter (fun u => u ^ e = c)).card ≤ (nthRoots e c).toFinset.card := by
          apply Finset.card_le_card
          intro u hu
          rw [Multiset.mem_toFinset, mem_nthRoots (by omega)]
          exact (Finset.mem_filter.1 hu).2
      _ ≤ Multiset.card (nthRoots e c) := Multiset.toFinset_card_le _
      _ ≤ e := card_nthRoots e c
  rw [← hcard]
  rcases star p e hp V h0 (-D) hD' hVV with ⟨w, hw⟩ | ⟨w, w', hw⟩
  · have h1 : V.card ≤ (V.filter (fun u => u ^ e = w ^ e) ∪
        V.filter (fun u => u ^ e ≠ w ^ e)).card := by
      apply Finset.card_le_card
      intro u hu
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases h : u ^ e = w ^ e
      · exact Or.inl ⟨hu, h⟩
      · exact Or.inr ⟨hu, h⟩
    have h2 := Finset.card_union_le (V.filter (fun u => u ^ e = w ^ e))
      (V.filter (fun u => u ^ e ≠ w ^ e))
    have h3 := hroots (w ^ e)
    omega
  · have h1 : V.card ≤ (V.filter (fun u => u ^ e = w ^ e) ∪
        V.filter (fun u => u ^ e = w' ^ e)).card := by
      apply Finset.card_le_card
      intro u hu
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      rcases hw u hu with h | h
      · exact Or.inl ⟨hu, h⟩
      · exact Or.inr ⟨hu, h⟩
    have h2 := Finset.card_union_le (V.filter (fun u => u ^ e = w ^ e))
      (V.filter (fun u => u ^ e = w' ^ e))
    have h3 := hroots (w ^ e)
    have h4 := hroots (w' ^ e)
    omega

end Hyp

end IndexK

#print axioms IndexK.Hyp.star
#print axioms IndexK.Hyp.lemmaA3
