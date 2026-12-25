/-
Lemma 21 (1), (2) of the paper (`lem:A`, §7.1).
-/
import IndexK.Index4.Defs
import IndexK.Index4.A12.Part1

open Polynomial Polynomial.Bivariate

open scoped Classical

namespace IndexK

namespace A12

theorem zerosOn_subset' {F : Type*} [Field F] (S : Finset (F × F)) (Q : F[X][Y]) :
    zerosOn S Q ⊆ S := by
  unfold zerosOn
  exact Finset.filter_subset _ _

theorem eval_of_mem_zerosOn {F : Type*} [Field F] {S : Finset (F × F)} {Q : F[X][Y]}
    {P : F × F} (h : P ∈ zerosOn S Q) : Q.evalEval P.1 P.2 = 0 := by
  unfold zerosOn at h
  exact (Finset.mem_filter.1 h).2

/-- The contradiction of Lemma 21 (1) for a given choice of `(a', b')`. -/
theorem part1_aux (p e : ℕ) [Fact p.Prime] (hDual : LemmaDual p 4 e) (hC1 : LemmaC1 (ZMod p))
    (hp : p = 4 * e + 1) (Γ : Finset (ZMod p × ZMod p)) (hΓ : PropP p e Γ)
    (A B : (ZMod p)[X]) (v : ℕ) (hPr : Prim A B v) (hv : 1 ≤ v) (a' b' : ℕ)
    (ha : a' ≤ e) (hb : b' ≤ e) (hvb : v ≤ b' + 1) (hvb' : v ≤ e - b' + 1)
    (h1 : 2 * e + 1 ≤ a' * v + b' + 1) (h2 : 2 * e + 1 ≤ (e - a') * v + (e - b') + 1) :
    (zerosOn Γ (phi A B)).card ≤ 2 * e := by
  by_contra hn
  have hsub : zerosOn Γ (phi A B) ⊆ Γ := zerosOn_subset' _ _
  have hY : YInj (zerosOn Γ (phi A B)) :=
    fun P hP Q hQ h => hΓ.y_inj P (hsub hP) Q (hsub hQ) h
  have hz : ∀ P ∈ zerosOn Γ (phi A B), (phi A B).evalEval P.1 P.2 = 0 :=
    fun P hP => eval_of_mem_zerosOn hP
  have e1 := (hC1 A B v hPr hv _ hY hz a' b' hvb).1
  have e2 := (hC1 A B v hPr hv _ hY hz (e - a') (e - b') hvb').1
  have m1 := hLT_subset hsub (a' + 1) (b' + 1)
  have m2 := hLT_subset hsub (e - a' + 1) (e - b' + 1)
  have hd := hDual (by norm_num) hp Γ hΓ a' ha b' hb
  rw [e1] at m1
  rw [e2] at m2
  have k1 : 2 * e + 1 ≤ min (zerosOn Γ (phi A B)).card (a' * v + b' + 1) :=
    le_min (by omega) h1
  have k2 : 2 * e + 1 ≤ min (zerosOn Γ (phi A B)).card ((e - a') * v + (e - b') + 1) :=
    le_min (by omega) h2
  omega

/-- Lemma 21 (1), (2). -/
theorem lemmaA12 (p e : ℕ) [Fact p.Prime] (hDual : LemmaDual p 4 e) (hC1 : LemmaC1 (ZMod p)) :
    LemmaA12 p e := by
  intro hp he Γ hΓ A B v hPr
  refine ⟨fun hv3 hve => ?_, fun hv2 => ?_⟩
  · -- (1)
    rcases Nat.lt_or_ge v 4 with hv4 | hv4
    · -- v = 3
      have hv : v = 3 := by omega
      subst hv
      rcases Nat.even_or_odd' e with ⟨m, hm | hm⟩
      · subst hm
        exact part1_aux p (2 * m) hDual hC1 hp Γ hΓ A B 3 hPr (by norm_num) m m
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      · subst hm
        have hm3 : 3 ≤ m := by
          by_contra hlt
          have hm2 : m = 2 := by omega
          subst hm2
          have hpr : p.Prime := Fact.out
          rw [hp] at hpr
          norm_num at hpr
        exact part1_aux p (2 * m + 1) hDual hC1 hp Γ hΓ A B 3 hPr (by norm_num) m (m + 2)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · have q1 : e / 2 * 4 ≤ e / 2 * v := Nat.mul_le_mul_left _ hv4
      have q2 : (e - e / 2) * 4 ≤ (e - e / 2) * v := Nat.mul_le_mul_left _ hv4
      exact part1_aux p e hDual hC1 hp Γ hΓ A B v hPr (by omega) (e / 2) (e - e / 2)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · -- (2)
    subst hv2
    have h2 : (2 : ZMod p) ≠ 0 := by
      intro h
      have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
      rw [ZMod.natCast_eq_zero_iff] at h'
      have := Nat.le_of_dvd (by norm_num) h'
      omega
    have hsub : zerosOn Γ (phi A B) ⊆ Γ := zerosOn_subset' _ _
    have hX : XInj (zerosOn Γ (phi A B)) :=
      fun P hP Q hQ h => hΓ.x_inj P (hsub hP) Q (hsub hQ) h
    have hc := conic_count h2 A B hPr (zerosOn Γ (phi A B)) hX
      (fun P hP => by
        have := eval_of_mem_zerosOn hP
        rwa [evalEval_phi] at this)
    rw [ZMod.card] at hc
    omega

end A12

end IndexK

#print axioms IndexK.A12.lemmaA12
