/-
Lemma 22 of the paper (`lem:B`, §7.1): if a line `L` contains at least `e + 1` points of `Γ`
and not all of `Γ`, then `J = Γ \ L` has at least `e + 1` points and lies in a line or a hyperbola.
-/
import IndexK.Index4.Defs
import IndexK.Inc.Part1
import IndexK.PropS.Part1
import IndexK.Struct.Part2

open Polynomial Polynomial.Bivariate
open scoped Classical

namespace IndexK
namespace LB

noncomputable section

variable {F : Type*} [Field F]

/-! ## Auxiliary facts -/

theorem phi_mem {A B : F[X]} {v : ℕ} (hA : A.natDegree ≤ v) (hB : B.natDegree ≤ v) :
    phi A B ∈ PolLT F 2 (v + 1) := by
  rw [IncP.mem_PolLT]
  constructor
  · intro j hj
    simp only [phi, coeff_add, coeff_map, coeff_C_mul]
    rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]
    simp
  · intro j k hk
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 + 1 := ⟨k - 2, by omega⟩
    simp only [phi, coeff_add, coeff_map, coeff_C_mul]
    rw [coeff_C_succ, coeff_X_mul, coeff_C_succ, add_zero]

theorem mul_mem {P Q : F[X][Y]} {a b : ℕ} (hP : P ∈ PolLT F 2 2) (hQ : Q ∈ PolLT F a b) :
    P * Q ∈ PolLT F (a + 1) (b + 1) := by
  by_cases hP0 : P = 0
  · rw [hP0, zero_mul]; exact Submodule.zero_mem _
  by_cases hQ0 : Q = 0
  · rw [hQ0, mul_zero]; exact Submodule.zero_mem _
  rw [St.mem_PolLT' hP0] at hP
  rw [St.mem_PolLT' hQ0] at hQ
  rw [St.mem_PolLT' (mul_ne_zero hP0 hQ0), St.degX_mul hP0 hQ0]
  have := natDegree_mul_le (p := P) (q := Q)
  omega

theorem evalEval_mapC (G : F[X]) (x y : F) : (G.map (C : F →+* F[X])).evalEval x y = G.eval y := by
  have h := evalEval_phi G 0 x y
  simpa [phi] using h

theorem card_le_natDegree {T : Finset (F × F)} (hY : YInj T) {G : F[X]} (hG : G ≠ 0)
    (h : ∀ P ∈ T, G.eval P.2 = 0) : T.card ≤ G.natDegree :=
  calc T.card = (T.image Prod.snd).card :=
        (Finset.card_image_of_injOn (fun P hP Q hQ h => hY P hP Q hQ h)).symm
    _ ≤ G.roots.toFinset.card := Finset.card_le_card (fun y hy => by
        obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hy
        exact Multiset.mem_toFinset.2 ((mem_roots hG).2 (h P hP)))
    _ ≤ Multiset.card G.roots := Multiset.toFinset_card_le _
    _ ≤ G.natDegree := card_roots' G

theorem degX_zero_mem {Q : F[X][Y]} {b : ℕ} (hQ : Q ∈ PolLT F 2 b) (h0 : degX Q = 0) :
    Q ∈ PolLT F 1 b := by
  rw [IncP.mem_PolLT] at hQ ⊢
  refine ⟨hQ.1, fun j k hk => ?_⟩
  rw [← St.coeff_coeff_swap, coeff_eq_zero_of_natDegree_lt (p := swap Q) (by unfold degX at h0; omega),
    coeff_zero]

theorem fd_ILT (S : Finset (F × F)) {A B : ℕ} (h : 0 < A * B) :
    FiniteDimensional F (ILT S A B) := by
  have : FiniteDimensional F (PolLT F A B) :=
    FiniteDimensional.of_finrank_pos (by rw [IncP.finrank_PolLT]; exact h)
  exact Submodule.finiteDimensional_of_le (inf_le_left : ILT S A B ≤ PolLT F A B)

theorem ILT_anti {S T : Finset (F × F)} (h : T ⊆ S) (A B : ℕ) : ILT S A B ≤ ILT T A B := by
  intro Q hQ
  rw [IncP.mem_ILT] at hQ ⊢
  exact ⟨hQ.1, fun P hP => hQ.2 P (h hP)⟩

/-! ## Step 1: Lemma 19 and Lemma 20(a) -/

theorem step1 (hF : LemmaF F) (hC1 : LemmaC1 F) (S T : Finset (F × F)) (hd : Disjoint S T)
    (A B : F[X]) (hPrim : Prim A B 1) (hYS : YInj S)
    (hS : ∀ P ∈ S, (phi A B).evalEval P.1 P.2 = 0)
    (hT : ∀ P ∈ T, (phi A B).evalEval P.1 P.2 ≠ 0) (a b : ℕ) :
    min S.card (a + b + 1) + hLT T a b ≤ hLT (S ∪ T) (a + 1) (b + 1) := by
  have hc := (hC1 A B 1 hPrim le_rfl S hYS hS a b (by omega)).1
  rw [mul_one] at hc
  have hmax := hPrim.2.2
  have hphi : phi A B ∈ PolLT F 2 2 :=
    phi_mem (by have := le_max_left A.natDegree B.natDegree; omega)
      (by have := le_max_right A.natDegree B.natDegree; omega)
  obtain ⟨h1, h2⟩ := hF S T hd (PolLT F (a + 1) (b + 1))
  have h3 := h2 (phi A B) hS hT (PolLT F a b) (fun Q hQ => mul_mem hphi hQ)
  have e1 : Module.finrank F ((PolLT F (a + 1) (b + 1)).map (evalMap S)) = min S.card (a + b + 1) :=
    hc
  have e2 : Module.finrank F ((PolLT F a b).map (evalMap T)) = hLT T a b := rfl
  have e3 : Module.finrank F ((PolLT F (a + 1) (b + 1)).map (evalMap (S ∪ T)))
      = hLT (S ∪ T) (a + 1) (b + 1) := rfl
  omega

/-! ## Step 2: Lemma 6 -/

theorem step2 (hInc : LemmaInc F) (J : Finset (F × F)) (hX : XInj J) (hY : YInj J) (a b : ℕ)
    (ha : 2 ≤ a) (hb : 1 ≤ b) (h : hLT J a b + 1 ≤ a + b) (hJ : a + b ≤ J.card) :
    hLT J 1 b = b ∧ hLT J 2 b = b + 1 := by
  have h1 : hLT J 1 b = b := by
    rw [(hInc J hX b 0).2.2.2 hY]
    exact min_eq_right (by omega)
  have hstrict : ∀ i, i + 1 ≤ a → hLT J i b + 1 ≤ hLT J (i + 1) b := by
    intro i hi
    have hm : hLT J i b ≤ hLT J (i + 1) b := PS.hLT_mono J (by omega) le_rfl
    have hm2 : hLT J i b ≤ hLT J a b := PS.hLT_mono J (by omega) le_rfl
    by_contra hcon
    have := (hInc J hX b i).2.2.1 (by omega) (by omega)
    omega
  have hind : ∀ i, i + 2 ≤ a → hLT J 2 b + i ≤ hLT J (i + 2) b := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have := ih (by omega)
      have := hstrict (i + 2) (by omega)
      have e : i + 1 + 2 = i + 2 + 1 := by omega
      rw [e]
      omega
  have h2 := hstrict 1 (by omega)
  have h3 := hind (a - 2) (by omega)
  have e : a - 2 + 2 = a := by omega
  rw [e] at h3
  refine ⟨h1, ?_⟩
  have h2' : hLT J 1 b + 1 ≤ hLT J 2 b := h2
  omega

/-! ## Step 3: the curve through `J` -/

theorem step3 (hC1 : LemmaC1 F) (hFac : LemmaFac1 F) (J : Finset (F × F)) (hX : XInj J)
    (hY : YInj J) (b' : ℕ) (hb : 1 ≤ b') (hcard : 2 * (b' + 1) ≤ J.card)
    (h1 : hLT J 1 (b' + 1) = b' + 1) (h2 : hLT J 2 (b' + 1) = b' + 2) :
    ∃ A B : F[X], Prim A B 1 ∧ ∀ P ∈ J, (phi A B).evalEval P.1 P.2 = 0 := by
  have d2 : Module.finrank F (ILT J 2 (b' + 1)) = b' := by
    have := IncP.hLT_add_dimI J 2 (b' + 1); omega
  have d1 : Module.finrank F (ILT J 1 (b' + 1)) = 0 := by
    have := IncP.hLT_add_dimI J 1 (b' + 1); omega
  have fd1 : FiniteDimensional F (ILT J 1 (b' + 1)) := fd_ILT J (by omega)
  have hbot : ILT J 1 (b' + 1) = ⊥ :=
    (Submodule.eq_of_le_of_finrank_eq bot_le (by rw [finrank_bot, d1])).symm
  have hne : ILT J 2 (b' + 1) ≠ ⊥ := by
    intro h; rw [h, finrank_bot] at d2; omega
  obtain ⟨Q1, hQ1, hQ10⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hQ1' := IncP.mem_ILT.1 hQ1
  have hdeg : degX Q1 ≠ 0 := by
    intro h0
    apply hQ10
    have hm : Q1 ∈ ILT J 1 (b' + 1) := IncP.mem_ILT.2 ⟨degX_zero_mem hQ1'.1 h0, hQ1'.2⟩
    rw [hbot] at hm
    exact (Submodule.mem_bot F).1 hm
  obtain ⟨G, A, B, v, hG, hPrim, hQ, hdv⟩ := hFac b' Q1 hQ1'.1 hdeg
  have hsub : zerosOn J (phi A B) ⊆ J := Finset.filter_subset _ _
  have hsub0 : nonzerosOn J (phi A B) ⊆ J := Finset.filter_subset _ _
  have hsum : (zerosOn J (phi A B)).card + (nonzerosOn J (phi A B)).card = J.card := by
    unfold zerosOn nonzerosOn
    exact Finset.card_filter_add_card_filter_not _
  have hJ0 : (nonzerosOn J (phi A B)).card ≤ G.natDegree := by
    refine card_le_natDegree (fun P hP Q hQ h => hY P (hsub0 hP) Q (hsub0 hQ) h) hG ?_
    intro P hP
    have hP' := Finset.mem_filter.1 hP
    have hz := hQ1'.2 P hP'.1
    rw [hQ, evalEval_mul, evalEval_mapC] at hz
    exact (mul_eq_zero.1 hz).resolve_right hP'.2
  have hon : ∀ P ∈ zerosOn J (phi A B), (phi A B).evalEval P.1 P.2 = 0 :=
    fun P hP => (Finset.mem_filter.1 hP).2
  have hmax := hPrim.2.2
  rcases Nat.eq_zero_or_pos v with hv | hv
  · exfalso
    have hA : A.natDegree = 0 := by have := le_max_left A.natDegree B.natDegree; omega
    have hB : B.natDegree = 0 := by have := le_max_right A.natDegree B.natDegree; omega
    have eA : ∀ y : F, A.eval y = A.coeff 0 := by
      intro y
      conv_lhs => rw [eq_C_of_natDegree_eq_zero hA]
      exact eval_C
    have eB : ∀ y : F, B.eval y = B.coeff 0 := by
      intro y
      conv_lhs => rw [eq_C_of_natDegree_eq_zero hB]
      exact eval_C
    have hβ : B.coeff 0 ≠ 0 := by
      intro h0
      apply hPrim.1
      rw [eq_C_of_natDegree_eq_zero hB, h0, C_0]
    have hle1 : (zerosOn J (phi A B)).card ≤ 1 := by
      refine Finset.card_le_one.2 (fun P hP P' hP' => hX P (hsub hP) P' (hsub hP') ?_)
      have k1 := hon P hP
      have k2 := hon P' hP'
      rw [evalEval_phi, eA, eB] at k1 k2
      exact mul_right_cancel₀ hβ (by linear_combination k1 - k2)
    omega
  · have hc := (hC1 A B v hPrim hv (zerosOn J (phi A B))
      (fun P hP Q hQ h => hY P (hsub hP) Q (hsub hQ) h) hon 1 b' (by omega)).1
    rw [min_eq_right (by omega)] at hc
    have hc' : hLT (zerosOn J (phi A B)) 2 (b' + 1) = 1 * v + b' + 1 := hc
    have d3 := IncP.hLT_add_dimI (zerosOn J (phi A B)) 2 (b' + 1)
    have hle : ILT J 2 (b' + 1) ≤ ILT (zerosOn J (phi A B)) 2 (b' + 1) := ILT_anti hsub _ _
    have fd2 : FiniteDimensional F (ILT (zerosOn J (phi A B)) 2 (b' + 1)) := fd_ILT _ (by omega)
    have hmono := Submodule.finrank_mono hle
    have hv1 : v = 1 := by omega
    subst hv1
    have heq := Submodule.eq_of_le_of_finrank_eq hle (by omega)
    have hphi : phi A B ∈ ILT (zerosOn J (phi A B)) 2 (b' + 1) :=
      IncP.mem_ILT.2 ⟨PS.PolLT_mono le_rfl (by omega)
        (phi_mem (v := 1) (by have := le_max_left A.natDegree B.natDegree; omega)
          (by have := le_max_right A.natDegree B.natDegree; omega)), hon⟩
    rw [← heq] at hphi
    exact ⟨A, B, hPrim, (IncP.mem_ILT.1 hphi).2⟩

/-! ## Lemma 22 -/

theorem lemmaB (p e : ℕ) [Fact p.Prime] (hInc : LemmaInc (ZMod p)) (hF : LemmaF (ZMod p))
    (hC1 : LemmaC1 (ZMod p)) (hFac : LemmaFac1 (ZMod p)) (hBr : LemmaBridge (ZMod p))
    (hE : LemmaE p 4 e) : LemmaB p e := by
  intro hp he Γ hΓ hBox la lb lc hab hn hnot
  have hj : 2 * e ≤ (Γ.filter (fun P => ¬ OnLine la lb lc P)).card :=
    (hE (by norm_num) hp Γ hΓ).2 la lb lc hab hnot
  refine ⟨by omega, ?_⟩
  -- the line is neither horizontal nor vertical
  have htwo : ∀ (f : ZMod p × ZMod p → ZMod p) (c : ZMod p),
      (∀ P ∈ Γ, ∀ Q ∈ Γ, f P = f Q → P = Q) →
      (∀ P ∈ Γ.filter (fun P => OnLine la lb lc P), f P = c) → False := by
    intro f c hinj hc
    have : (Γ.filter (fun P => OnLine la lb lc P)).card ≤ 1 :=
      Finset.card_le_one.2 (fun P hP Q hQ =>
        hinj P (Finset.mem_filter.1 hP).1 Q (Finset.mem_filter.1 hQ).1
          ((hc P hP).trans (hc Q hQ).symm))
    omega
  have hla : la ≠ 0 := by
    intro h0
    have hlb : lb ≠ 0 := by rcases hab with h | h; exact absurd h0 h; exact h
    refine htwo Prod.snd (-lc / lb) hΓ.y_inj (fun P hP => ?_)
    have h := (Finset.mem_filter.1 hP).2
    unfold OnLine at h
    rw [h0, zero_mul, zero_add] at h
    field_simp
    linear_combination h
  have hlb : lb ≠ 0 := by
    intro h0
    refine htwo Prod.fst (-lc / la) hΓ.x_inj (fun P hP => ?_)
    have h := (Finset.mem_filter.1 hP).2
    unfold OnLine at h
    rw [h0, zero_mul, add_zero] at h
    field_simp
    linear_combination h
  obtain ⟨A, B, hPrim, hev⟩ := hBr.2 la lb lc hla hlb
  have hsubJ : Γ.filter (fun P => ¬ OnLine la lb lc P) ⊆ Γ := Finset.filter_subset _ _
  have hsubS : Γ.filter (fun P => OnLine la lb lc P) ⊆ Γ := Finset.filter_subset _ _
  have hXJ : XInj (Γ.filter (fun P => ¬ OnLine la lb lc P)) :=
    fun P hP Q hQ h => hΓ.x_inj P (hsubJ hP) Q (hsubJ hQ) h
  have hYJ : YInj (Γ.filter (fun P => ¬ OnLine la lb lc P)) :=
    fun P hP Q hQ h => hΓ.y_inj P (hsubJ hP) Q (hsubJ hQ) h
  have hYS : YInj (Γ.filter (fun P => OnLine la lb lc P)) :=
    fun P hP Q hQ h => hΓ.y_inj P (hsubS hP) Q (hsubS hQ) h
  have s1 := step1 hF hC1 (Γ.filter (fun P => OnLine la lb lc P))
    (Γ.filter (fun P => ¬ OnLine la lb lc P)) (Finset.disjoint_filter_filter_not _ _ _) A B hPrim hYS
    (fun P hP => by rw [hev]; exact (Finset.mem_filter.1 hP).2)
    (fun P hP => by rw [hev]; exact (Finset.mem_filter.1 hP).2) (e / 2) (e - e / 2)
  rw [Finset.filter_union_filter_not_eq] at s1
  have hBox' : hLT Γ (e / 2 + 1) (e - e / 2 + 1) ≤ 2 * e := hBox
  have hmin : min (Γ.filter (fun P => OnLine la lb lc P)).card (e / 2 + (e - e / 2) + 1) = e + 1 := by
    rw [min_eq_right (by omega)]; omega
  rw [hmin] at s1
  obtain ⟨t1, t2⟩ := step2 hInc _ hXJ hYJ (e / 2) (e - e / 2) (by omega) (by omega) (by omega)
    (by omega)
  obtain ⟨b', hb'⟩ : ∃ b', e - e / 2 = b' + 1 := ⟨e - e / 2 - 1, by omega⟩
  rw [hb'] at t1 t2
  obtain ⟨A', B', hPrim', hJ⟩ := step3 hC1 hFac _ hXJ hYJ b' (by omega) (by omega) t1 t2
  rcases hBr.1 A' B' hPrim' with ⟨a, b, c, ha, -, h⟩ | ⟨x₀, y₀, D, m, hD, hm, h⟩
  · left
    refine ⟨a, b, c, Or.inl ha, fun P hP => ?_⟩
    unfold OnLine
    rw [← h]
    exact hJ P hP
  · right
    refine ⟨x₀, y₀, D, hD, fun P hP => ?_⟩
    unfold OnHyp
    have h0 := hJ P hP
    rw [h] at h0
    exact sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left hm)

end

end LB
end IndexK

#print axioms IndexK.LB.lemmaB
