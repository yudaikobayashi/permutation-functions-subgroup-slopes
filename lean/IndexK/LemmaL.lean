/-
Lemma 10 (lines) of the paper: a line contains all of `Γ` or fewer than `2k²√p + 4k²`
points of `Γ`.  Proof from `LemmaW` (Lemma 8), following the paper; the projectivities of the
paper are replaced by the explicit maps `proj` of `LemmaL/Part3.lean`.
-/
import IndexK.LemmaL.Part3

open Polynomial Polynomial.Bivariate
open scoped Classical

namespace IndexK

namespace LemmaLProof

theorem small_bound (k p n : ℕ) (hk : 2 ≤ k) (hn : n ≤ 1) :
    (n : ℝ) < 2 * (k : ℝ) ^ 2 * Real.sqrt p + 4 * (k : ℝ) ^ 2 := by
  have hnR : (n : ℝ) ≤ 1 := by exact_mod_cast hn
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : 0 ≤ 2 * (k : ℝ) ^ 2 * Real.sqrt p := by positivity
  nlinarith

variable {p : ℕ} [Fact p.Prime]

/-- The main case: the line `y = lam x + nu` with `lam ∉ D`. -/
theorem mainCase (hW : LemmaW p) (k e : ℕ) (hk : 2 ≤ k) (hp : p = k * e + 1)
    (Γ : Finset (ZMod p × ZMod p)) (hP : PropP p e Γ) (lam nu : ZMod p) (hl0 : lam ≠ 0)
    (hle : lam ^ e ≠ 1) :
    (∀ P ∈ Γ, wv lam nu P = 0) ∨
      (((Γ.filter (fun P => wv lam nu P = 0)).card : ℝ) <
        2 * (k : ℝ) ^ 2 * Real.sqrt p + 4 * (k : ℝ) ^ 2) := by
  by_cases hall : ∀ P ∈ Γ, wv lam nu P = 0
  · exact Or.inl hall
  right
  push_neg at hall
  obtain ⟨P, hPΓ, hPw⟩ := hall
  have hPJ : P ∈ Jset lam nu Γ := Finset.mem_filter.mpr ⟨hPΓ, hPw⟩
  have hsplit := card_split (lam := lam) (nu := nu) hP
  have hsum := sum_Mcount hP hl0 hle k hp hPJ
  have hself := Mcount_self (nu := nu) hl0 hle k hp hPw
  have herase : ∑ P' ∈ (Jset lam nu Γ).erase P, Mcount lam nu e P P' + Mcount lam nu e P P =
      ∑ P' ∈ Jset lam nu Γ, Mcount lam nu e P P' := Finset.sum_erase_add _ _ hPJ
  rw [hsum, hself] at herase
  obtain ⟨E, hE⟩ : ∃ E : Finset (ZMod p × ZMod p), E = (Jset lam nu Γ).erase P := ⟨_, rfl⟩
  rw [← hE] at herase
  have hEcard : E.card + 1 = (Jset lam nu Γ).card := by
    rw [hE]; exact Finset.card_erase_add_one hPJ
  have hEmem : ∀ P' ∈ E, P' ∈ Γ ∧ wv lam nu P' ≠ 0 ∧ P' ≠ P := by
    intro P' h
    rw [hE] at h
    obtain ⟨hne, hJ⟩ := Finset.mem_erase.mp h
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hJ
    exact ⟨h1, h2, hne⟩
  obtain ⟨Sp, hSp⟩ : ∃ Sp : Finset (ZMod p × ZMod p),
      Sp = E.filter (fun P' => P'.1 = P.1 + wv lam nu P / lam) := ⟨_, rfl⟩
  obtain ⟨Ge, hGe⟩ : ∃ Ge : Finset (ZMod p × ZMod p),
      Ge = E.filter (fun P' => ¬ P'.1 = P.1 + wv lam nu P / lam) := ⟨_, rfl⟩
  have hsumsplit : ∑ P' ∈ Sp, Mcount lam nu e P P' + ∑ P' ∈ Ge, Mcount lam nu e P P' =
      ∑ P' ∈ E, Mcount lam nu e P P' := by
    rw [hSp, hGe]; exact Finset.sum_filter_add_sum_filter_not E _ _
  have hcards : Sp.card + Ge.card = E.card := by
    rw [hSp, hGe]; exact Finset.card_filter_add_card_filter_not _
  have hSp1 : Sp.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    rw [hSp] at ha hb
    obtain ⟨ha1, ha2⟩ := Finset.mem_filter.mp ha
    obtain ⟨hb1, hb2⟩ := Finset.mem_filter.mp hb
    exact hP.x_inj a (hEmem a ha1).1 b (hEmem b hb1).1 (ha2.trans hb2.symm)
  have hGeE : ∀ P' ∈ Ge, P' ∈ E := by
    intro P' h; rw [hGe] at h; exact (Finset.mem_filter.mp h).1
  -- real numbers
  obtain ⟨s0, hs0⟩ : ∃ s0 : ℝ, s0 = Real.sqrt p := ⟨_, rfl⟩
  rw [← hs0]
  have hs0nn : 0 ≤ s0 := by rw [hs0]; exact Real.sqrt_nonneg _
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := by linarith
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = 2 * k * s0 + 4 * k := ⟨_, rfl⟩
  have hupos : 0 < u := by
    have := mul_nonneg hk0 hs0nn
    rw [hu]; linarith
  have heR : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have hle2 : ∀ P' ∈ E, (Mcount lam nu e P P' : ℝ) ≤ e + 2 := by
    intro P' h
    have := Mcount_le (nu := nu) (P := P) hl0 hle k hp (hEmem P' h).2.1
    exact_mod_cast this
  have hleI : ∀ P' ∈ Ge, (k : ℝ) * (Mcount lam nu e P P' : ℝ) ≤ e + u := by
    intro P' h
    rw [hGe] at h
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp h
    obtain ⟨hΓ', hw', hne⟩ := hEmem P' h1
    have hx : P.1 - P'.1 ≠ 0 := by
      intro h0
      exact hne (hP.x_inj P' hΓ' P hPΓ (sub_eq_zero.mp h0).symm)
    have hN := Nset_bound hW hl0 hle k (by omega) hp hPw hw' hx h2
    rw [← hs0] at hN
    have hM := Mcount_le_four (nu := nu) hl0 hle hPw hw'
    have hM' : (Mcount lam nu e P P' : ℝ) ≤ 4 + ((Nset lam nu e P P').card : ℝ) := by
      exact_mod_cast hM
    have hM'' := mul_le_mul_of_nonneg_left hM' hk0
    rw [hu]
    linarith
  have hk_sum : ∀ G : Finset (ZMod p × ZMod p), G ⊆ Ge →
      (k : ℝ) * ∑ P' ∈ G, (Mcount lam nu e P P' : ℝ) ≤ (G.card : ℝ) * (e + u) := by
    intro G hG
    rw [Finset.mul_sum]
    have := Finset.sum_le_card_nsmul G (fun P' => (k : ℝ) * (Mcount lam nu e P P' : ℝ))
      (e + u) (fun P' h => hleI P' (hG h))
    rwa [nsmul_eq_mul] at this
  have hR : (∑ P' ∈ Sp, (Mcount lam nu e P P' : ℝ)) + ∑ P' ∈ Ge, (Mcount lam nu e P P' : ℝ) +
      ((e : ℝ) + 2) = ((e : ℝ) + 2) * (e + 2) := by
    have h := herase
    rw [← hsumsplit] at h
    exact_mod_cast h
  have hkey : ∃ g' : ℕ, (Jset lam nu Γ).card = g' + 2 ∧
      (k : ℝ) * ((e : ℝ) * (e + 2)) ≤ (g' : ℝ) * (e + u) := by
    rcases Nat.eq_zero_or_pos Sp.card with hs | hs
    · have hSp0 : ∑ P' ∈ Sp, (Mcount lam nu e P P' : ℝ) = 0 := by
        rw [Finset.card_eq_zero.mp hs, Finset.sum_empty]
      have hσ : ∑ P' ∈ Ge, (Mcount lam nu e P P' : ℝ) = ((e : ℝ) + 2) * (e + 1) := by
        linarith
      have hne : Ge.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        rw [h, Finset.sum_empty] at hσ
        nlinarith
      obtain ⟨Q, hQ⟩ := hne
      have h1 : ∑ P' ∈ Ge.erase Q, (Mcount lam nu e P P' : ℝ) + (Mcount lam nu e P Q : ℝ) =
          ∑ P' ∈ Ge, (Mcount lam nu e P P' : ℝ) := Finset.sum_erase_add _ _ hQ
      have h2 := hk_sum (Ge.erase Q) (Finset.erase_subset _ _)
      have h3 : (Mcount lam nu e P Q : ℝ) ≤ e + 2 := hle2 Q (hGeE Q hQ)
      have hc : (Ge.erase Q).card + 1 = Ge.card := Finset.card_erase_add_one hQ
      refine ⟨(Ge.erase Q).card, by omega, ?_⟩
      have h4 : (e : ℝ) * (e + 2) ≤ ∑ P' ∈ Ge.erase Q, (Mcount lam nu e P P' : ℝ) := by
        linarith
      exact le_trans (mul_le_mul_of_nonneg_left h4 hk0) h2
    · have hs1 : Sp.card = 1 := by omega
      have h2 := hk_sum Ge (Finset.Subset.refl _)
      have hSps : ∑ P' ∈ Sp, (Mcount lam nu e P P' : ℝ) ≤ e + 2 := by
        have := Finset.sum_le_card_nsmul Sp (fun P' => (Mcount lam nu e P P' : ℝ))
          ((e : ℝ) + 2) (fun P' h => hle2 P' (by
            rw [hSp] at h; exact (Finset.mem_filter.mp h).1))
        rw [hs1, one_nsmul] at this
        exact this
      refine ⟨Ge.card, by omega, ?_⟩
      have h4 : (e : ℝ) * (e + 2) ≤ ∑ P' ∈ Ge, (Mcount lam nu e P P' : ℝ) := by
        linarith
      exact le_trans (mul_le_mul_of_nonneg_left h4 hk0) h2
  obtain ⟨g', hj, hmain⟩ := hkey
  by_contra hcon
  rw [not_lt] at hcon
  have hnat : (Γ.filter (fun P => wv lam nu P = 0)).card + (g' + 2) = k * e + 1 := by omega
  have hnatR : ((Γ.filter (fun P => wv lam nu P = 0)).card : ℝ) + ((g' : ℝ) + 2) =
      (k : ℝ) * e + 1 := by exact_mod_cast hnat
  have hn : (k : ℝ) * u ≤ ((Γ.filter (fun P => wv lam nu P = 0)).card : ℝ) := by
    rw [hu]; nlinarith
  have h1 : (g' : ℝ) ≤ k * e - 1 - k * u := by linarith
  have h3 := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ e + u)
  nlinarith [hmain, h3, mul_nonneg hk0 heR, mul_nonneg hk0 (sq_nonneg u), hupos]

end LemmaLProof

open LemmaLProof

/-- **Lemma 10** (lines). -/
theorem lemmaL (p k e : ℕ) [Fact p.Prime] (hW : LemmaW p) : LemmaL p k e := by
  intro hk hp Γ hP a b c hab
  by_cases hb : b = 0
  · -- vertical line
    have ha : a ≠ 0 := by
      rcases hab with h | h
      · exact h
      · exact absurd hb h
    right
    apply small_bound k p _ hk
    rw [Finset.card_le_one]
    intro P hP' Q hQ'
    obtain ⟨hPΓ, hPe⟩ := Finset.mem_filter.mp hP'
    obtain ⟨hQΓ, hQe⟩ := Finset.mem_filter.mp hQ'
    apply hP.x_inj P hPΓ Q hQΓ
    rw [hb] at hPe hQe
    apply mul_left_cancel₀ ha
    linear_combination hPe - hQe
  · have hiff : ∀ P : ZMod p × ZMod p,
        a * P.1 + b * P.2 + c = 0 ↔ wv (-a / b) (-c / b) P = 0 := by
      intro P
      have h1 : wv (-a / b) (-c / b) P = (a * P.1 + b * P.2 + c) / b := by
        unfold wv
        field_simp
        ring
      rw [h1, div_eq_zero_iff]
      constructor
      · intro h; exact Or.inl h
      · rintro (h | h)
        · exact h
        · exact absurd h hb
    have hfilter : Γ.filter (fun P => a * P.1 + b * P.2 + c = 0) =
        Γ.filter (fun P => wv (-a / b) (-c / b) P = 0) :=
      Finset.filter_congr (fun P _ => hiff P)
    rw [hfilter]
    by_cases hl0 : -a / b = 0
    · -- horizontal line
      right
      apply small_bound k p _ hk
      rw [Finset.card_le_one]
      intro P hP' Q hQ'
      obtain ⟨hPΓ, hPe⟩ := Finset.mem_filter.mp hP'
      obtain ⟨hQΓ, hQe⟩ := Finset.mem_filter.mp hQ'
      apply hP.y_inj P hPΓ Q hQΓ
      unfold wv at hPe hQe
      rw [hl0] at hPe hQe
      linear_combination hPe - hQe
    · by_cases hle : (-a / b) ^ e = 1
      · -- slope in C
        right
        apply small_bound k p _ hk
        rw [Finset.card_le_one]
        intro P hP' Q hQ'
        obtain ⟨hPΓ, hPe⟩ := Finset.mem_filter.mp hP'
        obtain ⟨hQΓ, hQe⟩ := Finset.mem_filter.mp hQ'
        by_contra hne
        apply hP.slope P hPΓ Q hQΓ hne (-a / b) hle
        unfold wv at hPe hQe
        linear_combination hQe - hPe
      · rcases mainCase hW k e hk hp Γ hP (-a / b) (-c / b) hl0 hle with h | h
        · left
          intro P hPΓ
          exact (hiff P).mpr (h P hPΓ)
        · right
          exact h

end IndexK

#print axioms IndexK.lemmaL
