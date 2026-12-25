/-
Proposition 17 (`PropS`): more than half of the graph lies on a curve of low bidegree.
Proved from Lemma 5 (`LemmaDual`), Lemma 6 (`LemmaInc`) and Lemma 15 (`LemmaStruct`).
-/
import IndexK.PropS.Part1

open Polynomial Polynomial.Bivariate

open scoped Classical

namespace IndexK
namespace PS

noncomputable section

/-- Property (P) is invariant under the exchange of the coordinates. -/
theorem propP_swapSet {p e : ℕ} [Fact p.Prime] {Γ : Finset (ZMod p × ZMod p)}
    (h : PropP p e Γ) : PropP p e (swapSet Γ) where
  card := by rw [card_swapSet]; exact h.card
  x_inj := XInj_swapSet h.y_inj
  y_inj := YInj_swapSet h.x_inj
  slope := by
    intro P hP Q hQ hPQ c hc heq
    have hP' := mem_swapSet.1 hP
    have hQ' := mem_swapSet.1 hQ
    have hne : ((P.2, P.1) : ZMod p × ZMod p) ≠ (Q.2, Q.1) := fun h0 =>
      hPQ (Prod.ext (congrArg Prod.snd h0) (congrArg Prod.fst h0))
    by_cases hc0 : c = 0
    · rw [hc0, zero_mul, sub_eq_zero] at heq
      exact hne (h.x_inj _ hP' _ hQ' heq.symm)
    · refine h.slope _ hP' _ hQ' hne c⁻¹ (by rw [inv_pow, hc, inv_one]) ?_
      show Q.1 - P.1 = c⁻¹ * (Q.2 - P.2)
      rw [heq, inv_mul_cancel_left₀ hc0]

variable {F : Type*} [Field F]

theorem card_zerosOn_add_nonzerosOn (S : Finset (F × F)) (Q : F[X][Y]) :
    (zerosOn S Q).card + (nonzerosOn S Q).card = S.card := by
  unfold zerosOn nonzerosOn
  exact Finset.card_filter_add_card_filter_not _

/-- A primitive polynomial of `y`-degree `0` is a non-zero constant. -/
theorem nonzerosOn_of_natDegree_zero {Ψ : F[X][Y]} (hprim : Ψ.IsPrimitive)
    (h0 : Ψ.natDegree = 0) (S : Finset (F × F)) : nonzerosOn S Ψ = S := by
  have hC := eq_C_of_natDegree_eq_zero h0
  have hu : IsUnit (Ψ.coeff 0) :=
    isPrimitive_iff_isUnit_of_C_dvd.1 hprim _ (dvd_of_eq hC.symm)
  obtain ⟨r, hr, hrC⟩ := Polynomial.isUnit_iff.1 hu
  have hΨ : Ψ = C (C r) := by rw [hrC]; exact hC
  unfold nonzerosOn
  refine Finset.filter_true_of_mem fun P _ => ?_
  rw [hΨ]
  show (CC r).evalEval P.1 P.2 ≠ 0
  rw [evalEval_CC]
  exact hr.ne_zero

/-- A non-zero polynomial of `x`-degree `0` vanishes on at most `deg_y` points of a set with
distinct `y`-coordinates. -/
theorem card_zerosOn_of_degX_zero {Ψ : F[X][Y]} (hne : Ψ ≠ 0) (h0 : degX Ψ = 0)
    (S : Finset (F × F)) (hS : YInj S) : (zerosOn S Ψ).card ≤ Ψ.natDegree := by
  obtain ⟨g, hC⟩ : ∃ g : F[X], swap Ψ = C g := ⟨_, eq_C_of_natDegree_eq_zero h0⟩
  have hΨ : Ψ = g.map C := by
    rw [← Bivariate.swap_C, ← hC, Bivariate.swap_swap_apply]
  subst hΨ
  have hg0 : g ≠ 0 := fun h => hne (by rw [h, Polynomial.map_zero])
  rw [natDegree_map_eq_of_injective C_injective g]
  have h1 : (zerosOn S (g.map C)).card ≤ g.roots.toFinset.card := by
    refine Finset.card_le_card_of_injOn (fun P => P.2) ?_ ?_
    · intro P hP
      have h2 := (Finset.mem_filter.1 (Finset.mem_coe.1 hP)).2
      rw [evalEval_map_C] at h2
      exact Finset.mem_coe.2 (Multiset.mem_toFinset.2 ((mem_roots hg0).2 h2))
    · intro P hP Q hQ h
      exact hS P (Finset.mem_filter.1 (Finset.mem_coe.1 hP)).1 Q
        (Finset.mem_filter.1 (Finset.mem_coe.1 hQ)).1 h
  exact h1.trans ((Multiset.toFinset_card_le _).trans (card_roots' g))

theorem final_arith (k e s α E : ℤ) (hk1 : 0 ≤ k - 1) (hs1 : 0 ≤ s - 1) (hE : 0 ≤ E)
    (h1 : (k + 1 - s) * (e + 4 - 4 * k) ≤ α * (e + 4 - 4 * k))
    (hm : 2 * E + α * (e + 4 - 4 * k) + s * e + s ≤ k * e)
    (he : 4 * (k * (k - 1)) ≤ e) : False := by
  have h2 := mul_nonneg hk1 hs1
  have h3 : (k + 1 - s) * (e + 4 - 4 * k) =
      k * e + e - s * e - 4 * (k * (k - 1)) + 4 * ((k - 1) * (s - 1)) := by ring
  rw [h3] at h1
  linarith

/-- **Proposition 17.** -/
theorem propS (p k e : ℕ) [Fact p.Prime] (hDual : LemmaDual p k e) (hInc : LemmaInc (ZMod p))
    (hStruct : LemmaStruct (ZMod p)) : PropS p k e := by
  intro hk hp he Γ hΓ
  have hprime : p.Prime := Fact.out
  have hk1 : 2 ≤ k - 1 := by omega
  have he8' : 4 * k * 2 ≤ 4 * k * (k - 1) := Nat.mul_le_mul_left _ hk1
  have he8 : 8 * k ≤ e := by omega
  have hke : 3 * 24 ≤ k * e := Nat.mul_le_mul hk (by omega)
  obtain ⟨a, ha⟩ : ∃ a, a = e / 2 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = e - a := ⟨_, rfl⟩
  have hd := hDual hk hp Γ hΓ a (by omega) b (by omega)
  have hea : e - a = b := by omega
  have heb : e - b = a := by omega
  rw [hea, heb] at hd
  have hp2 : p % 2 = 1 := by
    rcases hprime.eq_two_or_odd with h | h
    · omega
    · exact h
  -- the choice of the coordinates
  obtain ⟨Γ', hΓ', hX, hY, hcard, hH⟩ : ∃ Γ' : Finset (ZMod p × ZMod p),
      (Γ' = Γ ∨ Γ' = swapSet Γ) ∧ XInj Γ' ∧ YInj Γ' ∧ Γ'.card = p ∧
        2 * hLT Γ' (a + 1) (b + 1) ≤ k * e := by
    by_cases hle : hLT Γ (a + 1) (b + 1) ≤ hLT Γ (b + 1) (a + 1)
    · exact ⟨Γ, Or.inl rfl, hΓ.x_inj, hΓ.y_inj, hΓ.card, by omega⟩
    · refine ⟨swapSet Γ, Or.inr rfl, XInj_swapSet hΓ.y_inj, YInj_swapSet hΓ.x_inj,
        by rw [card_swapSet]; exact hΓ.card, ?_⟩
      rw [hLT_swapSet]
      omega
  have h6 : k * e < 2 * ((a + 1) * k) := by
    have h : k * (e + 1) ≤ k * (2 * (a + 1)) := Nat.mul_le_mul_left k (by omega)
    nlinarith
  -- σ(b') < k
  have hsig : ∀ b' ≤ b, sig Γ' (a + 1) b' < k := by
    intro b' hb'
    have h1 : (a + 1) * (hLT Γ' (a + 1) (b' + 1) - hLT Γ' a (b' + 1)) ≤
        hLT Γ' (a + 1) (b' + 1) :=
      concave_bound (fun i => hLT Γ' i (b' + 1)) (hLT_zero_left Γ' (b' + 1))
        (fun i => (hInc Γ' hX (b' + 1) i).2.1) a
    have h2 : hLT Γ' (a + 1) (b' + 1) ≤ hLT Γ' (a + 1) (b + 1) :=
      hLT_mono Γ' le_rfl (by omega)
    have h3 : sig Γ' (a + 1) b' = hLT Γ' (a + 1) (b' + 1) - hLT Γ' a (b' + 1) := by
      unfold sig
      rw [Nat.add_sub_cancel]
    by_contra hcon
    have h4 : k ≤ sig Γ' (a + 1) b' := not_lt.1 hcon
    have h5 : (a + 1) * k ≤ (a + 1) * sig Γ' (a + 1) b' := Nat.mul_le_mul_left _ h4
    rw [h3] at h5
    omega
  -- I_{a,b'} ≠ 0
  have hI : ∀ b', k - 1 ≤ b' → b' ≤ b → ILT Γ' (a + 1) (b' + 1) ≠ ⊥ := by
    intro b' hb1 hb2
    apply ILT_ne_bot_of_hLT_lt
    have h2 : hLT Γ' (a + 1) (b' + 1) ≤ hLT Γ' (a + 1) (b + 1) :=
      hLT_mono Γ' le_rfl (by omega)
    have h7 : (a + 1) * k ≤ (a + 1) * (b' + 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  -- pigeonhole
  obtain ⟨j, hj, hjeq⟩ := exists_eq_step (fun b' => sig Γ' (a + 1) b') (b - k) k
    (hsig (b - k) (by omega))
    (fun j hj => (hStruct Γ' hX a (b - k + j) (hI (b - k + j) (by omega) (by omega))).1)
  have hs : sig Γ' (a + 1) (b - k + j + 1) = sig Γ' (a + 1) (b - k + j) := hjeq
  generalize hb' : b - k + j = b' at hs
  obtain ⟨Ψ, hprim, hdeg, hα, hsb, hh⟩ :=
    (hStruct Γ' hX a b' (hI b' (by omega) (by omega))).2 hs
  have hslt : sig Γ' (a + 1) b' < k := hsig b' (by omega)
  rw [← hdeg] at hh hslt
  have hH' : 2 * hLT Γ' (a + 1) (b' + 1) ≤ k * e :=
    le_trans (Nat.mul_le_mul_left 2 (hLT_mono Γ' le_rfl (by omega))) hH
  have hZE : (zerosOn Γ' Ψ).card + (nonzerosOn Γ' Ψ).card = p := by
    rw [card_zerosOn_add_nonzerosOn, hcard]
  -- s ≥ 1
  have hs1 : 1 ≤ Ψ.natDegree := by
    by_contra h0
    have h0' : Ψ.natDegree = 0 := by omega
    have h1 := nonzerosOn_of_natDegree_zero hprim h0' Γ'
    rw [h1, hcard] at hh
    omega
  -- α ≥ 1
  have hα1 : 1 ≤ degX Ψ := by
    by_contra h0
    have h0' : degX Ψ = 0 := by omega
    have hz := card_zerosOn_of_degX_zero hprim.ne_zero h0' Γ' hY
    rw [h0', Nat.zero_mul] at hh
    have h1 : Ψ.natDegree * 1 ≤ Ψ.natDegree * (a + 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  -- the main inequality
  have hD : e + 4 - 4 * k ≤ 2 * (b' + 1 - Ψ.natDegree) := by omega
  have hA : e + 1 ≤ 2 * (a + 1) := by omega
  have hαD : degX Ψ * (e + 4 - 4 * k) ≤ 2 * (degX Ψ * (b' + 1 - Ψ.natDegree)) :=
    le_trans (Nat.mul_le_mul_left _ hD) (le_of_eq (Nat.mul_left_comm _ _ _))
  have hsA : Ψ.natDegree * e + Ψ.natDegree ≤ 2 * (Ψ.natDegree * (a + 1)) :=
    le_trans (le_of_eq (Nat.mul_succ _ _).symm)
      (le_trans (Nat.mul_le_mul_left _ hA) (le_of_eq (Nat.mul_left_comm _ _ _)))
  have hmain : 2 * (nonzerosOn Γ' Ψ).card + degX Ψ * (e + 4 - 4 * k) + Ψ.natDegree * e +
      Ψ.natDegree ≤ k * e := by omega
  -- α + s ≤ k
  have hsum : degX Ψ + Ψ.natDegree ≤ k := by
    by_contra hcon
    have hα2 : k + 1 - Ψ.natDegree ≤ degX Ψ := by omega
    have h1 : (k + 1 - Ψ.natDegree) * (e + 4 - 4 * k) ≤ degX Ψ * (e + 4 - 4 * k) :=
      Nat.mul_le_mul_right _ hα2
    obtain ⟨D, hDe⟩ : ∃ D, D = e + 4 - 4 * k := ⟨_, rfl⟩
    obtain ⟨t, ht⟩ : ∃ t, t = k + 1 - Ψ.natDegree := ⟨_, rfl⟩
    obtain ⟨m, hm⟩ : ∃ m, m = k - 1 := ⟨_, rfl⟩
    rw [← hDe] at h1 hmain
    rw [← ht] at h1
    rw [← hm, Nat.mul_assoc] at he
    have e1 : (D : ℤ) = e + 4 - 4 * k := by omega
    have e2 : (t : ℤ) = k + 1 - Ψ.natDegree := by omega
    have e3 : (m : ℤ) = k - 1 := by omega
    have h1z : (t : ℤ) * D ≤ (degX Ψ : ℤ) * D := by exact_mod_cast h1
    have hmz : 2 * ((nonzerosOn Γ' Ψ).card : ℤ) + (degX Ψ : ℤ) * D + (Ψ.natDegree : ℤ) * e +
        Ψ.natDegree ≤ (k : ℤ) * e := by exact_mod_cast hmain
    have hez : 4 * ((k : ℤ) * m) ≤ e := by exact_mod_cast he
    rw [e1, e2] at h1z
    rw [e1] at hmz
    rw [e3] at hez
    have hk1z : (0 : ℤ) ≤ (k : ℤ) - 1 := by omega
    have hs1z : (0 : ℤ) ≤ (Ψ.natDegree : ℤ) - 1 := by omega
    have hE : (0 : ℤ) ≤ ((nonzerosOn Γ' Ψ).card : ℤ) := Int.natCast_nonneg _
    exact final_arith _ _ _ _ _ hk1z hs1z hE h1z hmz hez
  refine ⟨Γ', hΓ', Ψ, hprim, hα1, hs1, hsum, ?_⟩
  omega

end

end PS
end IndexK

#print axioms IndexK.PS.propS
