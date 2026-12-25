/-
Lemma 25 (two lines), part 2: the geometric core, for two lines `y = c₁ x`, `y = c₂ x`
through the origin.
-/
import IndexK.Index4.T1.Part1

open Polynomial Polynomial.Bivariate

open scoped Classical

namespace IndexK
namespace T1

variable {p : ℕ} [Fact p.Prime]

/-- Every element of `F_p` is the `x`-coordinate of a point of `Γ`. -/
theorem exists_x {e : ℕ} {Γ : Finset (ZMod p × ZMod p)} (hΓ : PropP p e Γ) (x : ZMod p) :
    ∃ P ∈ Γ, P.1 = x := by
  have himg : Γ.image Prod.fst = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injOn (fun P hP Q hQ h => hΓ.x_inj P hP Q hQ h), hΓ.card,
      ZMod.card]
  have h := Finset.mem_univ x
  rw [← himg, Finset.mem_image] at h
  exact h

/-- A line `y = c x` through two points of `Γ` has slope `c ∉ C ∪ {0}`. -/
theorem two_pts {e : ℕ} {Γ : Finset (ZMod p × ZMod p)} (hΓ : PropP p e Γ) (c : ZMod p)
    {P Q : ZMod p × ZMod p} (hP : P ∈ Γ) (hQ : Q ∈ Γ) (hne : P ≠ Q)
    (h1 : P.2 = c * P.1) (h2 : Q.2 = c * Q.1) : c ≠ 0 ∧ c ^ e ≠ 1 := by
  constructor
  · rintro rfl
    exact hne (hΓ.y_inj P hP Q hQ (by rw [h1, h2, zero_mul, zero_mul]))
  · intro hc
    exact hΓ.slope P hP Q hQ hne c hc (by rw [h1, h2]; ring)

/-- The core of Lemma 25: `Γ` is not contained in the union of two different lines through the
origin, each of which misses at least `2e` points of `Γ`. -/
theorem core {e : ℕ} (hp : p = 4 * e + 1) (he : 4 ≤ e) (Γ : Finset (ZMod p × ZMod p))
    (hΓ : PropP p e Γ) (c1 c2 : ZMod p) (hne : c1 ≠ c2)
    (hcov : ∀ P ∈ Γ, P.2 = c1 * P.1 ∨ P.2 = c2 * P.1)
    (hoff1 : 2 * e ≤ (Γ.filter (fun P => P.2 ≠ c1 * P.1)).card)
    (hoff2 : 2 * e ≤ (Γ.filter (fun P => P.2 ≠ c2 * P.1)).card)
    (hsum : ∀ s t, s < e → t < e →
      ∑ P ∈ Γ, (P.2 - c1 * P.1) * (P.1 ^ s * P.2 ^ t) = 0) : False := by
  -- the origin is a point of `Γ`
  obtain ⟨O, hO, hO1⟩ := exists_x hΓ 0
  have hO2 : O.2 = 0 := by
    rcases hcov O hO with h | h <;> rw [h, hO1, mul_zero]
  obtain ⟨Bp, hBp⟩ : ∃ Bp, Bp = Γ.filter (fun P => P.2 ≠ c1 * P.1) := ⟨_, rfl⟩
  obtain ⟨Ap, hAp⟩ : ∃ Ap, Ap = Γ.filter (fun P => P.2 ≠ c2 * P.1) := ⟨_, rfl⟩
  rw [← hBp] at hoff1
  rw [← hAp] at hoff2
  have hB : ∀ P, P ∈ Bp ↔ P ∈ Γ ∧ P.2 ≠ c1 * P.1 := fun P => by rw [hBp, Finset.mem_filter]
  have hA : ∀ P, P ∈ Ap ↔ P ∈ Γ ∧ P.2 ≠ c2 * P.1 := fun P => by rw [hAp, Finset.mem_filter]
  have hBon : ∀ P ∈ Bp, P.2 = c2 * P.1 := fun P hP =>
    (hcov P ((hB P).1 hP).1).resolve_left ((hB P).1 hP).2
  have hAon : ∀ P ∈ Ap, P.2 = c1 * P.1 := fun P hP =>
    (hcov P ((hA P).1 hP).1).resolve_right ((hA P).1 hP).2
  have hdisj : Disjoint Ap Bp :=
    Finset.disjoint_left.2 fun P hPA hPB => ((hB P).1 hPB).2 (hAon P hPA)
  have hsub : Ap ∪ Bp ⊆ Γ.erase O := by
    intro P hP
    rw [Finset.mem_erase]
    rcases Finset.mem_union.1 hP with h | h
    · exact ⟨fun hPO => ((hA P).1 h).2 (by rw [hPO, hO2, hO1, mul_zero]), ((hA P).1 h).1⟩
    · exact ⟨fun hPO => ((hB P).1 h).2 (by rw [hPO, hO2, hO1, mul_zero]), ((hB P).1 h).1⟩
  have hcard : Ap.card + Bp.card ≤ 4 * e := by
    have h := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem hO, hΓ.card] at h
    omega
  have hBcard : Bp.card = 2 * e := by omega
  -- the slopes are not in `C ∪ {0}`
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := Finset.one_lt_card.1 (show 1 < Bp.card by omega)
  obtain ⟨hc2, -⟩ := two_pts hΓ c2 ((hB P).1 hP).1 ((hB Q).1 hQ).1 hPQ (hBon P hP) (hBon Q hQ)
  obtain ⟨P', hP', Q', hQ', hPQ'⟩ := Finset.one_lt_card.1 (show 1 < Ap.card by omega)
  obtain ⟨hc1, hc1e⟩ :=
    two_pts hΓ c1 ((hA P').1 hP').1 ((hA Q').1 hQ').1 hPQ' (hAon P' hP') (hAon Q' hQ')
  -- power sums of the `x`-coordinates of the points off the first line
  have hps : ∀ n, 1 ≤ n → n < 2 * e → ∑ P ∈ Bp, P.1 ^ n = 0 := by
    intro n hn1 hn2
    obtain ⟨s, t, hs, ht, hst⟩ : ∃ s t, s < e ∧ t < e ∧ s + t + 1 = n := by
      by_cases h : n ≤ e
      · exact ⟨n - 1, 0, by omega, by omega, by omega⟩
      · exact ⟨e - 1, n - e, by omega, by omega, by omega⟩
    have h1 := hsum s t hs ht
    have h2 : ∑ P ∈ Bp, (P.2 - c1 * P.1) * (P.1 ^ s * P.2 ^ t) = 0 := by
      have hside : ∀ P ∈ Γ, (P.2 - c1 * P.1) * (P.1 ^ s * P.2 ^ t) ≠ 0 → P.2 ≠ c1 * P.1 := by
        intro P _ hne0 heq
        exact hne0 (by rw [heq, sub_self, zero_mul])
      rw [hBp]
      exact (Finset.sum_filter_of_ne hside).trans h1
    have h3 : (c2 - c1) * c2 ^ t * ∑ P ∈ Bp, P.1 ^ n = 0 := by
      rw [← h2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun P hP => ?_
      rw [hBon P hP, ← hst]; ring
    exact (mul_eq_zero.1 h3).resolve_left
      (mul_ne_zero (sub_ne_zero.2 (Ne.symm hne)) (pow_ne_zero t hc2))
  -- Newton's identities
  obtain ⟨ω, hω⟩ : ∃ ω : ZMod p, ∀ P ∈ Bp, P.1 ^ (2 * e) = ω := by
    obtain ⟨M, hM⟩ : ∃ M, 2 * e = M + 1 := ⟨2 * e - 1, by omega⟩
    obtain ⟨ω, hω⟩ := newton (fun i : Bp => i.1.1) M
      (by rw [Fintype.card_coe, hBcard, hM])
      (fun k hk0 hk => nz k hk0 (by omega))
      (fun n hn1 hn2 => by
        have h := hps n hn1 (by omega)
        rw [← Finset.sum_coe_sort Bp (fun P => P.1 ^ n)] at h
        exact h)
    exact ⟨ω, fun P hP => by rw [hM]; exact hω ⟨P, hP⟩⟩
  -- the polynomial identity
  have hid : ∀ z : ZMod p, (z = 0 ∨ z ^ e = 1) → (z - c1) ^ (2 * e) = (z - c2) ^ (2 * e) := by
    intro z hz
    by_contra hcon
    obtain ⟨P2, hP2⟩ : Bp.Nonempty := Finset.card_pos.1 (by omega)
    have hP2Γ := ((hB P2).1 hP2).1
    have hx2 : P2.1 ≠ 0 := fun h =>
      ((hB P2).1 hP2).2 (by rw [hBon P2 hP2, h, mul_zero, mul_zero])
    have hzc1 : z - c1 ≠ 0 := by
      intro h
      have hz' : z = c1 := sub_eq_zero.1 h
      rcases hz with h0 | h1
      · exact hc1 (hz'.symm.trans h0)
      · exact hc1e (by rw [← hz']; exact h1)
    obtain ⟨P1, hP1, hx1⟩ := exists_x hΓ ((z - c2) / (z - c1) * P2.1)
    have hrel : P1.1 * (z - c1) = P2.1 * (z - c2) := by
      rw [hx1, div_mul_eq_mul_div, div_mul_cancel₀ _ hzc1, mul_comm]
    by_cases hon : P1.2 = c1 * P1.1
    · have hP12 : P1 ≠ P2 := fun h => ((hB P2).1 hP2).2 (by rw [← h]; exact hon)
      have hslope : P2.2 - P1.2 = z * (P2.1 - P1.1) := by
        rw [hBon P2 hP2, hon]; linear_combination hrel
      rcases hz with h0 | h1
      · rw [h0, zero_mul] at hslope
        exact hP12 (hΓ.y_inj P1 hP1 P2 hP2Γ (sub_eq_zero.1 hslope).symm)
      · exact hΓ.slope P1 hP1 P2 hP2Γ hP12 z h1 hslope
    · have hP1B : P1 ∈ Bp := (hB P1).2 ⟨hP1, hon⟩
      have h1 : (P1.1 * (z - c1)) ^ (2 * e) = (P2.1 * (z - c2)) ^ (2 * e) := by rw [hrel]
      rw [mul_pow, mul_pow, hω P1 hP1B, hω P2 hP2] at h1
      have hω0 : ω ≠ 0 := by rw [← hω P2 hP2]; exact pow_ne_zero _ hx2
      exact hcon (mul_left_cancel₀ hω0 h1)
  -- conclusion
  have h0 : c1 ^ (2 * e) = c2 ^ (2 * e) := by
    have h := hid 0 (Or.inl rfl)
    rw [zero_sub, zero_sub, Even.neg_pow (even_two_mul e), Even.neg_pow (even_two_mul e)] at h
    exact h
  have hπ : ∀ r, r < e → piC p e c1 c2 r + piC p e c1 c2 (e + r) = 0 := by
    apply coeff_vanish hp (fun r => piC p e c1 c2 r + piC p e c1 c2 (e + r))
    intro z hz
    show ∑ r ∈ Finset.range e, (piC p e c1 c2 r + piC p e c1 c2 (e + r)) * z ^ r = 0
    rw [← fold c1 c2 z hz, hid z (Or.inr hz), sub_self]
  exact final hp he c1 c2 hc1 hne h0 hπ

end T1
end IndexK
