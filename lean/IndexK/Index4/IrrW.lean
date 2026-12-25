/-
Proposition 23 (numbered 24 in the present text of the paper), case II-a, `w = 2`: the paragraph
"If w = 2, then Ψ ∈ Pol_{2,2} and by (7.2) at most b - 2 points of Γ lie outside Z(Ψ) ...".

This is the proof of the present text of the paper, which uses no character sum estimate:
* by the lemma on points off a curve (`LemmaE`, part (2)), `Γ ⊆ Z(Ψ)`;
* so the discriminant `Δ` of `Ψ` (as a polynomial in `y`) is a square at every point of `F_p`;
* by `quartic` (Lemma `lem:quartic`, proved in `IrrW/Quartic.lean`), `Δ = c G₀²`;
* `c` is not a square because `Ψ` is irreducible (`disc_ne_sq`), so `Δ` is a square at no more
  than two points (`nonsq_case`), a contradiction.

The only hypothesis is `LemmaE p 4 e`, a statement of `IndexK/Index4/Defs.lean`.
(The earlier proof, from Lemma 8 = `LemmaW`, is kept in `IrrW/Weil.lean`.)
-/
import IndexK.Index4.IrrW.Part2
import IndexK.Index4.IrrW.Quartic
import IndexK.Struct.Part2
import IndexK.PropS

open Polynomial Polynomial.Bivariate

open scoped Classical

namespace IndexK

namespace IrrW

/-- **Proposition 23, case II-a, `w = 2`.** -/
theorem propTwoIrrW (p e : ℕ) [Fact p.Prime] (hE : LemmaE p 4 e) : PropTwoIrrW p e := by
  intro hp he Γ hP _ Ψ hirr hdX hdeg hcount
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by norm_num) h'
    omega
  -- all points of `Γ` lie on the curve
  have hmem : Ψ ∈ PolLT (ZMod p) (2 + 1) (2 + 1) :=
    (St.mem_PolLT' hirr.ne_zero).mpr ⟨by omega, by omega⟩
  have hE2 := ((hE (by norm_num) hp Γ hP).1 2 (by omega) 2 (by omega) Ψ hmem).2
  have hsum := PS.card_zerosOn_add_nonzerosOn Γ Ψ
  rw [hP.card] at hsum
  have hempty : ¬ (nonzerosOn Γ Ψ).Nonempty := by
    intro hne
    have := hE2 hne
    omega
  have hnz : (nonzerosOn Γ Ψ).card = 0 := by
    rw [Finset.card_eq_zero]
    exact Finset.not_nonempty_iff_eq_empty.mp hempty
  -- the discriminant is a square everywhere
  have hN := card_zeros_le hP.x_inj hdeg
  have hall : Finset.univ.filter (fun t : ZMod p => IsSquare ((disc Ψ).eval t)) =
      Finset.univ := by
    apply Finset.eq_univ_of_card
    have := Finset.card_le_univ
      (Finset.univ.filter (fun t : ZMod p => IsSquare ((disc Ψ).eval t)))
    rw [ZMod.card] at this ⊢
    omega
  have hsq : ∀ t : ZMod p, IsSquare ((disc Ψ).eval t) := by
    intro t
    have ht : t ∈ Finset.univ.filter (fun t : ZMod p => IsSquare ((disc Ψ).eval t)) := by
      rw [hall]
      exact Finset.mem_univ t
    exact (Finset.mem_filter.mp ht).2
  have hΔdeg := natDegree_disc_le hdX
  obtain ⟨c, G₀, hc⟩ := quartic (by omega) (disc Ψ) hΔdeg hsq
  by_cases hcs : IsSquare c
  · obtain ⟨d, rfl⟩ := hcs
    exact disc_ne_sq h2 hirr hdeg (C d * G₀) (by rw [hc, C_mul]; ring)
  · have hΔ0 : disc Ψ ≠ 0 := fun h0 => disc_ne_sq h2 hirr hdeg 0 (by rw [h0]; ring)
    have := nonsq_case c hcs G₀ (disc Ψ) hΔ0 (by rw [hc]; ring) hΔdeg
    rw [hall, Finset.card_univ, ZMod.card] at this
    omega

end IrrW

end IndexK

#print axioms IndexK.IrrW.propTwoIrrW
#print axioms IndexK.IrrW.quartic
