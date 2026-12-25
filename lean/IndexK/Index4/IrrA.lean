/-
Proposition 23 (prop:two), case II-a, for `w = 1` and `w ≥ 3`.
-/
import IndexK.Index4.Defs
import IndexK.Inc.Part1
import IndexK.PropS
import IndexK.Struct.Part2
import IndexK.Res

open Polynomial Polynomial.Bivariate

open scoped Classical

namespace IndexK
namespace IrrA

noncomputable section

variable {F : Type*} [Field F]

lemma mem_zerosOn {S : Finset (F × F)} {Q : F[X][Y]} {P : F × F} :
    P ∈ zerosOn S Q ↔ P ∈ S ∧ Q.evalEval P.1 P.2 = 0 := by
  unfold zerosOn
  exact Finset.mem_filter

/-! ## `w ≥ 3` -/

/-- If every element of `I` is divisible by `Ψ`, then `I ⊆ Ψ · Pol`. -/
lemma ILT_le_map {S : Finset (F × F)} {Ψ : F[X][Y]} (hΨ : Ψ ≠ 0) {m B : ℕ}
    (hdvd : ∀ Q ∈ ILT S (m + degX Ψ) (B + 1), Ψ ∣ Q) :
    ILT S (m + degX Ψ) (B + 1) ≤
      (PolLT F m (B - Ψ.natDegree + 1)).map (LinearMap.mulLeft F Ψ) := by
  intro Q hQ
  obtain ⟨R, rfl⟩ := hdvd Q hQ
  rw [Submodule.mem_map]
  by_cases hR : R = 0
  · exact ⟨0, Submodule.zero_mem _, by rw [hR, map_zero, mul_zero]⟩
  · refine ⟨R, ?_, rfl⟩
    have h1 := (St.mem_PolLT' (mul_ne_zero hΨ hR)).1 (IncP.mem_ILT.1 hQ).1
    rw [St.degX_mul hΨ hR, natDegree_mul hΨ hR] at h1
    rw [St.mem_PolLT' hR]
    omega

lemma finrank_ILT_le {S : Finset (F × F)} {Ψ : F[X][Y]} (hΨ : Ψ ≠ 0) {m B : ℕ}
    (hdvd : ∀ Q ∈ ILT S (m + degX Ψ) (B + 1), Ψ ∣ Q) :
    Module.finrank F (ILT S (m + degX Ψ) (B + 1)) ≤ m * (B - Ψ.natDegree + 1) := by
  have h1 := Submodule.finrank_mono (ILT_le_map hΨ hdvd)
  have h2 := Submodule.finrank_map_le (LinearMap.mulLeft F Ψ) (PolLT F m (B - Ψ.natDegree + 1))
  rw [IncP.finrank_PolLT] at h2
  exact h1.trans h2

theorem caseGe3 (p e : ℕ) [Fact p.Prime] (hRes : LemmaRes (ZMod p)) (hp : p = 4 * e + 1)
    (he : 4 ≤ e) (Γ : Finset (ZMod p × ZMod p)) (hΓ : PropP p e Γ) (hBox : Box e Γ)
    (Ψ : (ZMod p)[X][Y]) (hirr : Irreducible Ψ) (hdx : degX Ψ = 2) (hw3 : 3 ≤ Ψ.natDegree)
    (hwb : Ψ.natDegree ≤ e - e / 2)
    (hZ : p + Ψ.natDegree ≤ (zerosOn Γ Ψ).card + (e - e / 2)) : False := by
  obtain ⟨w, hw⟩ : ∃ w, Ψ.natDegree = w := ⟨_, rfl⟩
  rw [hw] at hw3 hwb hZ
  obtain ⟨m, hm⟩ : ∃ m, m = min (e / 2 - 1) ((4 * e - 3 * (e - e / 2)) / w) := ⟨_, rfl⟩
  have hm1 : m ≤ e / 2 - 1 := hm ▸ min_le_left _ _
  have hm2 : m * w ≤ 4 * e - 3 * (e - e / 2) := by
    have h : m ≤ (4 * e - 3 * (e - e / 2)) / w := hm ▸ min_le_right _ _
    exact (Nat.mul_le_mul_right w h).trans (Nat.div_mul_le_self _ _)
  have hm3 : 2 * (e / 2) ≤ m * w + 1 := by
    rcases min_choice (e / 2 - 1) ((4 * e - 3 * (e - e / 2)) / w) with h | h
    · rw [h] at hm
      have h3 : m * 3 ≤ m * w := Nat.mul_le_mul_left _ hw3
      omega
    · rw [h] at hm
      have h4 := Nat.div_add_mod (4 * e - 3 * (e - e / 2)) w
      have h5 := Nat.mod_lt (4 * e - 3 * (e - e / 2)) (show 0 < w by omega)
      rw [← hm, mul_comm] at h4
      omega
  -- every element of `I_{a',b}` is divisible by `Ψ`
  have hdvd : ∀ Q ∈ ILT Γ (m + 2) (e - e / 2 + 1), Ψ ∣ Q := by
    intro Q hQ
    by_contra hnd
    have hrel : IsRelPrime Ψ Q := hirr.isRelPrime_iff_not_dvd.2 hnd
    have hQ0 : Q ≠ 0 := fun h => hnd (h ▸ dvd_zero _)
    have hX : XInj (zerosOn Γ Ψ) := fun P hP R hR h =>
      hΓ.x_inj P (mem_zerosOn.1 hP).1 R (mem_zerosOn.1 hR).1 h
    have hres := hRes Ψ Q hrel (zerosOn Γ Ψ) hX
      (fun P hP => ⟨(mem_zerosOn.1 hP).2, (IncP.mem_ILT.1 hQ).2 P (mem_zerosOn.1 hP).1⟩)
    have hQd := (St.mem_PolLT' hQ0).1 (IncP.mem_ILT.1 hQ).1
    rw [hdx, hw] at hres
    have h6 : degX Q * w ≤ (m + 1) * w := Nat.mul_le_mul_right w (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h6
    omega
  have hfin : Module.finrank (ZMod p) (ILT Γ (m + 2) (e - e / 2 + 1)) ≤
      m * (e - e / 2 - w + 1) := by
    have h8 := finrank_ILT_le (S := Γ) (m := m) (B := e - e / 2) hirr.ne_zero
      (by rw [hdx]; exact hdvd)
    rwa [hdx, hw] at h8
  have hsum := IncP.hLT_add_dimI Γ (m + 2) (e - e / 2 + 1)
  have hmono : hLT Γ (m + 2) (e - e / 2 + 1) ≤ 2 * e := by
    have h7 : hLT Γ (m + 2) (e - e / 2 + 1) ≤ hLT Γ (e / 2 + 1) (e - e / 2 + 1) :=
      PS.hLT_mono Γ (by omega) le_rfl
    exact h7.trans hBox
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le hwb
  obtain ⟨h, hh⟩ : ∃ h, hLT Γ (m + 2) (e - e / 2 + 1) = h := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, Module.finrank (ZMod p) (ILT Γ (m + 2) (e - e / 2 + 1)) = d := ⟨_, rfl⟩
  rw [hh] at hmono
  rw [hd] at hfin
  rw [hh, hd, hc] at hsum
  rw [hc, Nat.add_sub_cancel_left] at hfin
  have e1 : (m + 2) * (w + c + 1) = m * w + m * (c + 1) + 2 * (w + c + 1) := by ring
  rw [e1] at hsum
  omega

/-! ## `w = 1` -/

lemma evalEval_deg1 {Ψ : F[X][Y]} (h1 : Ψ.natDegree = 1) (x y : F) :
    Ψ.evalEval x y = (Ψ.coeff 0).eval x + y * (Ψ.coeff 1).eval x := by
  have e := eq_X_add_C_of_natDegree_le_one h1.le
  have e2 : Ψ.evalEval x y = (C (Ψ.coeff 1) * X + C (Ψ.coeff 0) : F[X][Y]).evalEval x y :=
    congrArg (fun Q : F[X][Y] => Q.evalEval x y) e
  rw [e2, evalEval_add, evalEval_mul, evalEval_C, evalEval_C, evalEval_X]
  ring

lemma coprime_coeffs {Ψ : F[X][Y]} (hirr : Irreducible Ψ) (h1 : Ψ.natDegree = 1) :
    IsCoprime (Ψ.coeff 0) (Ψ.coeff 1) := by
  rw [← isRelPrime_iff_isCoprime]
  intro d hd0 hd1
  obtain ⟨u, hu⟩ := hd0
  obtain ⟨v, hv⟩ := hd1
  have e := eq_X_add_C_of_natDegree_le_one h1.le
  rw [hu, hv] at e
  have hΨ : Ψ = C d * (C v * X + C u) := e.trans (by rw [C_mul, C_mul]; ring)
  rcases hirr.isUnit_or_isUnit hΨ with h | h
  · exact isUnit_C.1 h
  · exfalso
    have hn := natDegree_eq_zero_of_isUnit h
    have h2 := natDegree_mul_le (p := (C d : F[X][Y])) (q := C v * X + C u)
    rw [← hΨ, natDegree_C, hn] at h2
    omega

lemma coeff_one_ne_zero {Ψ : F[X][Y]} (h0 : Ψ ≠ 0) (h1 : Ψ.natDegree = 1) : Ψ.coeff 1 ≠ 0 := by
  have h : Ψ.coeff Ψ.natDegree ≠ 0 := by
    rw [coeff_natDegree]; exact leadingCoeff_ne_zero.2 h0
  rwa [h1] at h

lemma max_natDegree {Ψ : F[X][Y]} (h1 : Ψ.natDegree = 1) (hdx : degX Ψ = 2) :
    max (Ψ.coeff 0).natDegree (Ψ.coeff 1).natDegree = 2 := by
  apply le_antisymm
  · exact max_le ((ResP.natDegree_coeff_le_degX Ψ 0).trans hdx.le)
      ((ResP.natDegree_coeff_le_degX Ψ 1).trans hdx.le)
  · have hd : (swap Ψ).natDegree = 2 := hdx
    have hne : (swap Ψ).coeff (swap Ψ).natDegree ≠ 0 := by
      rw [coeff_natDegree]
      refine leadingCoeff_ne_zero.2 (fun h0 => ?_)
      rw [h0, natDegree_zero] at hd
      exact absurd hd (by norm_num)
    rw [hd] at hne
    by_contra hlt
    rw [not_le, max_lt_iff] at hlt
    apply hne
    ext j
    rw [St.coeff_coeff_swap, coeff_zero]
    rcases Nat.lt_or_ge j 2 with hj | hj
    · interval_cases j
      · exact coeff_eq_zero_of_natDegree_lt hlt.1
      · exact coeff_eq_zero_of_natDegree_lt hlt.2
    · rw [coeff_eq_zero_of_natDegree_lt (show Ψ.natDegree < j by omega), coeff_zero]

theorem caseOne (p e : ℕ) [Fact p.Prime] (hA : LemmaA12 p e) (hp : p = 4 * e + 1)
    (he : 4 ≤ e) (Γ : Finset (ZMod p × ZMod p)) (hΓ : PropP p e Γ)
    (Ψ : (ZMod p)[X][Y]) (hirr : Irreducible Ψ) (hdx : degX Ψ = 2) (h1 : Ψ.natDegree = 1)
    (hZ : p + 1 ≤ (zerosOn Γ Ψ).card + (e - e / 2)) : False := by
  have hprim : Prim (Ψ.coeff 0) (Ψ.coeff 1) 2 :=
    ⟨coeff_one_ne_zero hirr.ne_zero h1, coprime_coeffs hirr h1, max_natDegree h1 hdx⟩
  have hb := (hA hp he (swapSet Γ) (PS.propP_swapSet hΓ) _ _ 2 hprim).2 rfl
  have hle : (zerosOn Γ Ψ).card ≤
      (zerosOn (swapSet Γ) (phi (Ψ.coeff 0) (Ψ.coeff 1))).card := by
    apply Finset.card_le_card_of_injOn (fun P => (P.2, P.1))
    · intro P hP
      have hP' : P ∈ zerosOn Γ Ψ := hP
      have hP2 := mem_zerosOn.1 hP'
      show (P.2, P.1) ∈ zerosOn (swapSet Γ) (phi (Ψ.coeff 0) (Ψ.coeff 1))
      rw [mem_zerosOn]
      refine ⟨PS.mem_swapSet.2 hP2.1, ?_⟩
      rw [evalEval_phi, ← evalEval_deg1 h1]
      exact hP2.2
    · intro P _ Q _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  omega

/-! ## Main theorem -/

theorem propTwoIrrA (p e : ℕ) [Fact p.Prime] (hRes : LemmaRes (ZMod p))
    (hA12 : ∀ e', LemmaA12 p e') : PropTwoIrrA p e := by
  intro hp he Γ hΓ hBox Ψ hirr hdx hw hwb hZ
  rcases hw with h1 | h3
  · rw [h1] at hZ
    exact caseOne p e (hA12 e) hp he Γ hΓ Ψ hirr hdx h1 hZ
  · exact caseGe3 p e hRes hp he Γ hΓ hBox Ψ hirr hdx h3 hwb hZ

end

end IrrA
end IndexK

#print axioms IndexK.IrrA.propTwoIrrA
