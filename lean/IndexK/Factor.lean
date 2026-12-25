/-
Reduction to absolutely irreducible factors (`LemmaFactor` of `Defs.lean`), from Lemma 7
(`LemmaRes`) over the algebraic closure.

Proof.  Factor `Ψ` over `K = AlgebraicClosure (ZMod p)` into irreducibles `θ`.  A factor of
degree `0` in `y` (resp. `x`) contains at most `deg_x θ` (resp. `deg_y θ`) points of `S`.
Otherwise normalize `θ` so that the leading coefficient of its leading coefficient is `1`.
If `θ` is fixed by the Frobenius map, it is defined over `F_p` and goes to the list `T`.
If not, `θ` and its Frobenius conjugate are coprime and both vanish at the points of `S`
on `θ = 0`, so there are at most `2 deg_x θ deg_y θ` such points by Lemma 7.
-/
import IndexK.Defs

open Polynomial Polynomial.Bivariate

open scoped Classical

namespace IndexK
namespace Fac

noncomputable section

/-! ## Generic facts on bivariate polynomials -/

section Generic

variable {K : Type*} [Field K]

lemma degX_mul {A B : K[X][Y]} (hA : A ≠ 0) (hB : B ≠ 0) :
    degX (A * B) = degX A + degX B := by
  unfold degX
  rw [map_mul]
  exact Polynomial.natDegree_mul
    ((map_ne_zero_iff _ (Bivariate.swap (R := K)).injective).mpr hA)
    ((map_ne_zero_iff _ (Bivariate.swap (R := K)).injective).mpr hB)

lemma degX_C (g : K[X]) : degX (C g : K[X][Y]) = g.natDegree := by
  unfold degX
  rw [Bivariate.swap_C, natDegree_map_eq_of_injective C_injective]

lemma degX_CC_mul (r : K) (Q : K[X][Y]) : degX (C (C r) * Q) ≤ degX Q := by
  unfold degX
  rw [map_mul, Bivariate.swap_C_C]
  exact natDegree_C_mul_le _ _

lemma mapRingHom_injective {L : Type*} [Field L] (f : K →+* L) :
    Function.Injective (mapRingHom f) :=
  Polynomial.map_injective f f.injective

lemma swap_map {L : Type*} [Field L] (f : K →+* L) (Q : K[X][Y]) :
    Bivariate.swap (Q.map (mapRingHom f)) = (Bivariate.swap Q).map (mapRingHom f) := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.map_add, hp, hq]
  | monomial n a =>
    induction a using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, Polynomial.map_add, hp, hq]
    | monomial m r =>
      simp only [Polynomial.map_monomial, coe_mapRingHom, Bivariate.swap_monomial_monomial]

lemma degX_map {L : Type*} [Field L] (f : K →+* L) (Q : K[X][Y]) :
    degX (Q.map (mapRingHom f)) = degX Q := by
  unfold degX
  rw [swap_map, natDegree_map_eq_of_injective (mapRingHom_injective f)]

lemma natDegree_map2 {L : Type*} [Field L] (f : K →+* L) (Q : K[X][Y]) :
    (Q.map (mapRingHom f)).natDegree = Q.natDegree :=
  natDegree_map_eq_of_injective (mapRingHom_injective f) Q

/-- The leading coefficient (in `x`) of the leading coefficient (in `y`). -/
def llc (Q : K[X][Y]) : K := Q.leadingCoeff.leadingCoeff

lemma llc_mul (A B : K[X][Y]) : llc (A * B) = llc A * llc B := by
  unfold llc
  rw [leadingCoeff_mul, leadingCoeff_mul]

lemma llc_CC (r : K) : llc (C (C r) : K[X][Y]) = r := by
  unfold llc
  rw [leadingCoeff_C, leadingCoeff_C]

lemma llc_map {L : Type*} [Field L] (f : K →+* L) (Q : K[X][Y]) :
    llc (Q.map (mapRingHom f)) = f (llc Q) := by
  unfold llc
  rw [leadingCoeff_map_of_injective (mapRingHom_injective f), coe_mapRingHom,
    leadingCoeff_map_of_injective f.injective]

lemma llc_ne_zero {Q : K[X][Y]} (h : Q ≠ 0) : llc Q ≠ 0 :=
  leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr h)

lemma card_le_natDegree_of_roots {σ : Type*} (g : K[X]) (hg : g ≠ 0) (s : Finset σ)
    (f : σ → K) (hf : Set.InjOn f (s : Set σ)) (hz : ∀ P ∈ s, g.eval (f P) = 0) :
    s.card ≤ g.natDegree := by
  calc s.card = (s.image f).card := (Finset.card_image_of_injOn hf).symm
    _ ≤ g.roots.toFinset.card := Finset.card_le_card (by
        intro c hc
        obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hc
        exact Multiset.mem_toFinset.mpr ((mem_roots hg).mpr (hz P hP)))
    _ ≤ Multiset.card g.roots := Multiset.toFinset_card_le _
    _ ≤ g.natDegree := card_roots' g

end Generic

/-! ## Fixed points of the Frobenius map -/

section Fixed

variable (p : ℕ) [Fact p.Prime] {K : Type*} [Field K] [Algebra (ZMod p) K]

lemma exists_of_pow_eq (c : K) (hc : c ^ p = c) :
    ∃ t : ZMod p, algebraMap (ZMod p) K t = c := by
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hR0 : (X ^ p - X : K[X]) ≠ 0 := X_pow_sub_X_ne_zero hp1
  have hdeg : (X ^ p - X : K[X]).natDegree = p := natDegree_X_pow_sub_X hp1
  have hsub : (Finset.univ.image (algebraMap (ZMod p) K)) ⊆ (X ^ p - X : K[X]).roots.toFinset := by
    intro x hx
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hx
    refine Multiset.mem_toFinset.mpr ((mem_roots hR0).mpr ?_)
    show (X ^ p - X : K[X]).eval (algebraMap (ZMod p) K t) = 0
    rw [eval_sub, eval_pow, eval_X, ← map_pow, ZMod.pow_card, sub_self]
  have hcard : (X ^ p - X : K[X]).roots.toFinset.card ≤
      (Finset.univ.image (algebraMap (ZMod p) K)).card := by
    rw [Finset.card_image_of_injective _ (algebraMap (ZMod p) K).injective, Finset.card_univ,
      ZMod.card]
    exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans hdeg.le)
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  have hcm : c ∈ (X ^ p - X : K[X]).roots.toFinset := by
    refine Multiset.mem_toFinset.mpr ((mem_roots hR0).mpr ?_)
    show (X ^ p - X : K[X]).eval c = 0
    rw [eval_sub, eval_pow, eval_X, hc, sub_self]
  rw [← heq] at hcm
  obtain ⟨t, -, ht⟩ := Finset.mem_image.mp hcm
  exact ⟨t, ht⟩

lemma exists_lift (θ : K[X][Y])
    (h : ∀ j i, ((θ.coeff j).coeff i) ^ p = (θ.coeff j).coeff i) :
    ∃ Θ : (ZMod p)[X][Y], Θ.map (mapRingHom (algebraMap (ZMod p) K)) = θ := by
  refine (mem_lifts _).mp ((lifts_iff_coeff_lifts _).mpr fun j => ?_)
  have hj : θ.coeff j ∈ lifts (algebraMap (ZMod p) K) :=
    (lifts_iff_coeff_lifts _).mpr fun i => exists_of_pow_eq p _ (h j i)
  obtain ⟨q, hq⟩ := (mem_lifts _).mp hj
  exact ⟨q, hq⟩

end Fixed

/-! ## Counting points of `S` on curves over `K` -/

section Count

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra (ZMod p) K]

/-- The points of `S` on the curve `θ = 0`, for `θ` over an extension `K` of `F_p`. -/
def zK (S : Finset (ZMod p × ZMod p)) (θ : K[X][Y]) : Finset (ZMod p × ZMod p) :=
  S.filter (fun P => θ.evalEval (algebraMap (ZMod p) K P.1) (algebraMap (ZMod p) K P.2) = 0)

lemma zK_map (S : Finset (ZMod p × ZMod p)) (Θ : (ZMod p)[X][Y]) :
    zK S (Θ.map (mapRingHom (algebraMap (ZMod p) K))) = zerosOn S Θ := by
  unfold zK zerosOn
  ext P
  simp only [Finset.mem_filter, map_mapRingHom_evalEval, map_eq_zero]

lemma zK_mul_card (S : Finset (ZMod p × ZMod p)) (A B : K[X][Y]) :
    (zK S (A * B)).card ≤ (zK S A).card + (zK S B).card := by
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro P hP
  unfold zK at hP ⊢
  rw [Finset.mem_filter, evalEval_mul, mul_eq_zero] at hP
  rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
  rcases hP.2 with h | h
  · exact Or.inl ⟨hP.1, h⟩
  · exact Or.inr ⟨hP.1, h⟩

lemma zK_one (S : Finset (ZMod p × ZMod p)) : zK S (1 : K[X][Y]) = ∅ := by
  unfold zK
  refine Finset.filter_eq_empty_iff.mpr fun P _ => ?_
  rw [evalEval_one]
  exact one_ne_zero

lemma zK_card_le_of_x (S : Finset (ZMod p × ZMod p)) (hX : XInj S) (g : K[X]) (hg : g ≠ 0)
    (θ : K[X][Y]) (h : ∀ x y, θ.evalEval x y = g.eval x) : (zK S θ).card ≤ g.natDegree := by
  refine card_le_natDegree_of_roots g hg (zK S θ) (fun P => algebraMap (ZMod p) K P.1) ?_ ?_
  · intro P hP Q hQ hPQ
    have hP' : P ∈ S := (Finset.mem_filter.mp hP).1
    have hQ' : Q ∈ S := (Finset.mem_filter.mp hQ).1
    have h1 : algebraMap (ZMod p) K P.1 = algebraMap (ZMod p) K Q.1 := hPQ
    exact hX P hP' Q hQ' ((algebraMap (ZMod p) K).injective h1)
  · intro P hP
    have h1 := (Finset.mem_filter.mp hP).2
    rw [h] at h1
    exact h1

lemma zK_card_le_of_y (S : Finset (ZMod p × ZMod p)) (hY : YInj S) (g : K[X]) (hg : g ≠ 0)
    (θ : K[X][Y]) (h : ∀ x y, θ.evalEval x y = g.eval y) : (zK S θ).card ≤ g.natDegree := by
  refine card_le_natDegree_of_roots g hg (zK S θ) (fun P => algebraMap (ZMod p) K P.2) ?_ ?_
  · intro P hP Q hQ hPQ
    have hP' : P ∈ S := (Finset.mem_filter.mp hP).1
    have hQ' : Q ∈ S := (Finset.mem_filter.mp hQ).1
    have h1 : algebraMap (ZMod p) K P.2 = algebraMap (ZMod p) K Q.2 := hPQ
    exact hY P hP' Q hQ' ((algebraMap (ZMod p) K).injective h1)
  · intro P hP
    have h1 := (Finset.mem_filter.mp hP).2
    rw [h] at h1
    exact h1

variable (K) in
/-- The conclusion of `LemmaFactor`, with the three numbers as parameters. -/
def GoodT (S : Finset (ZMod p × ZMod p)) (a b n : ℕ) (T : List (ZMod p)[X][Y]) : Prop :=
  (∀ Θ ∈ T, Irreducible (Θ.map (mapRingHom (algebraMap (ZMod p) K))) ∧
      1 ≤ degX Θ ∧ 1 ≤ Θ.natDegree) ∧
    (T.map degX).sum ≤ a ∧ (T.map Polynomial.natDegree).sum ≤ b ∧
    n ≤ a + b + 2 * a * b + (T.map (fun Θ => (zerosOn S Θ).card)).sum

lemma GoodT.mono {S : Finset (ZMod p × ZMod p)} {a b n a' b' n' : ℕ}
    {T : List (ZMod p)[X][Y]} (h : GoodT K S a b n T) (ha : a ≤ a') (hb : b ≤ b')
    (hn : n' ≤ n) : GoodT K S a' b' n' T := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2.trans ha, h3.trans hb, ?_⟩
  have hab : a * b ≤ a' * b' := Nat.mul_le_mul ha hb
  have e1 : 2 * a * b = 2 * (a * b) := Nat.mul_assoc 2 a b
  have e2 : 2 * a' * b' = 2 * (a' * b') := Nat.mul_assoc 2 a' b'
  omega

lemma GoodT.nil {S : Finset (ZMod p × ZMod p)} {a b n : ℕ} (hn : n ≤ a + b + 2 * a * b) :
    GoodT K S a b n [] := by
  refine ⟨fun Θ hΘ => absurd hΘ List.not_mem_nil, ?_, ?_, ?_⟩
  · simp
  · simp
  · simpa using hn

lemma GoodT.add {S : Finset (ZMod p × ZMod p)} {a b n a' b' n' : ℕ}
    {T T' : List (ZMod p)[X][Y]} (h : GoodT K S a b n T) (h' : GoodT K S a' b' n' T') :
    GoodT K S (a + a') (b + b') (n + n') (T ++ T') := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨h1', h2', h3', h4'⟩ := h'
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Θ hΘ
    rcases List.mem_append.mp hΘ with hm | hm
    · exact h1 Θ hm
    · exact h1' Θ hm
  · rw [List.map_append, List.sum_append]
    exact Nat.add_le_add h2 h2'
  · rw [List.map_append, List.sum_append]
    exact Nat.add_le_add h3 h3'
  · rw [List.map_append, List.sum_append]
    have e : 2 * (a + a') * (b + b') = 2 * a * b + 2 * a' * b' + 2 * (a * b') + 2 * (a' * b) := by
      ring
    omega

/-! ## One irreducible factor -/

variable (fr : K →+* K) (hfr : ∀ c : K, fr c = c ^ p) (hRes : LemmaRes K)
  (S : Finset (ZMod p × ZMod p)) (hX : XInj S) (hY : YInj S)

include hfr hRes hX hY in
/-- A normalized irreducible factor. -/
lemma factorNorm (θ : K[X][Y]) (hirr : Irreducible θ) (hllc : llc θ = 1) :
    ∃ T, GoodT K S (degX θ) θ.natDegree (zK S θ).card T := by
  by_cases hb : θ.natDegree = 0
  · -- `θ ∈ K[x]`
    obtain ⟨g, rfl⟩ : ∃ g : K[X], θ = C g := ⟨_, eq_C_of_natDegree_eq_zero hb⟩
    have hg : g ≠ 0 := by
      intro h0
      apply hirr.ne_zero
      rw [h0, C_0]
    refine ⟨[], GoodT.nil ?_⟩
    have h1 : (zK S (C g : K[X][Y])).card ≤ g.natDegree :=
      zK_card_le_of_x S hX g hg _ (fun x y => evalEval_C x y g)
    rw [degX_C]
    omega
  by_cases ha : degX θ = 0
  · -- `θ ∈ K[y]`
    have ha' : (Bivariate.swap θ).natDegree = 0 := ha
    obtain ⟨g, hsw⟩ : ∃ g : K[X], Bivariate.swap θ = C g :=
      ⟨_, eq_C_of_natDegree_eq_zero ha'⟩
    have hθ : θ = g.map C := by
      rw [← Bivariate.swap_C, ← hsw, Bivariate.swap_swap_apply]
    have hg : g ≠ 0 := by
      intro h0
      apply hirr.ne_zero
      rw [hθ, h0, Polynomial.map_zero]
    have hdeg : θ.natDegree = g.natDegree := by
      rw [hθ, natDegree_map_eq_of_injective C_injective]
    refine ⟨[], GoodT.nil ?_⟩
    have h1 : (zK S θ).card ≤ g.natDegree :=
      zK_card_le_of_y S hY g hg _ (fun x y => by rw [hθ, evalEval_map_C])
    omega
  by_cases hfix : θ.map (mapRingHom fr) = θ
  · -- `θ` is defined over `F_p`
    have hco : ∀ j i, ((θ.coeff j).coeff i) ^ p = (θ.coeff j).coeff i := by
      intro j i
      have h1 : ((θ.map (mapRingHom fr)).coeff j).coeff i = (θ.coeff j).coeff i := by rw [hfix]
      rw [coeff_map, coe_mapRingHom, coeff_map, hfr] at h1
      exact h1
    obtain ⟨Θ, hΘ⟩ := exists_lift p θ hco
    subst hΘ
    rw [degX_map, natDegree_map2, zK_map]
    rw [degX_map] at ha
    rw [natDegree_map2] at hb
    refine ⟨[Θ], ?_, ?_, ?_, ?_⟩
    · intro Θ' hΘ'
      rw [List.mem_singleton] at hΘ'
      subst hΘ'
      exact ⟨hirr, Nat.one_le_iff_ne_zero.mpr ha, Nat.one_le_iff_ne_zero.mpr hb⟩
    · simp
    · simp
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      omega
  · -- `θ` and its Frobenius conjugate are coprime
    have hθ0 : θ ≠ 0 := hirr.ne_zero
    have hHy : (θ.map (mapRingHom fr)).natDegree = θ.natDegree := natDegree_map2 fr θ
    have hHx : degX (θ.map (mapRingHom fr)) = degX θ := degX_map fr θ
    have hHl : llc (θ.map (mapRingHom fr)) = 1 := by rw [llc_map, hllc, map_one]
    have hH0 : θ.map (mapRingHom fr) ≠ 0 :=
      (Polynomial.map_ne_zero_iff (mapRingHom_injective fr)).mpr hθ0
    have hrel : IsRelPrime θ (θ.map (mapRingHom fr)) := by
      refine hirr.isRelPrime_iff_not_dvd.mpr ?_
      rintro ⟨R, hR⟩
      have hR0 : R ≠ 0 := by
        intro h0
        apply hH0
        rw [hR, h0, mul_zero]
      have e1 : θ.natDegree = θ.natDegree + R.natDegree := by
        rw [← Polynomial.natDegree_mul hθ0 hR0, ← hR, hHy]
      have e2 : degX θ = degX θ + degX R := by
        rw [← degX_mul hθ0 hR0, ← hR, hHx]
      have hRy : R.natDegree = 0 := by omega
      obtain ⟨r, rfl⟩ : ∃ r : K[X], R = C r := ⟨_, eq_C_of_natDegree_eq_zero hRy⟩
      rw [degX_C] at e2
      have hrx : r.natDegree = 0 := by omega
      obtain ⟨d, rfl⟩ : ∃ d : K, r = C d := ⟨_, eq_C_of_natDegree_eq_zero hrx⟩
      have e3 : (1 : K) = 1 * d := by
        have := congrArg llc hR
        rw [llc_mul, hHl, hllc, llc_CC] at this
        exact this
      rw [one_mul] at e3
      apply hfix
      rw [hR, ← e3, C_1, C_1, mul_one]
    -- the image of the zero set in `K × K`
    have hfi : ∀ t : ZMod p, fr (algebraMap (ZMod p) K t) = algebraMap (ZMod p) K t := by
      intro t
      rw [hfr, ← map_pow, ZMod.pow_card]
    have hinj : Function.Injective
        (fun P : ZMod p × ZMod p => (algebraMap (ZMod p) K P.1, algebraMap (ZMod p) K P.2)) := by
      intro P Q hPQ
      have h1 : algebraMap (ZMod p) K P.1 = algebraMap (ZMod p) K Q.1 := congrArg Prod.fst hPQ
      have h2 : algebraMap (ZMod p) K P.2 = algebraMap (ZMod p) K Q.2 := congrArg Prod.snd hPQ
      exact Prod.ext ((algebraMap (ZMod p) K).injective h1) ((algebraMap (ZMod p) K).injective h2)
    have hcard := hRes θ (θ.map (mapRingHom fr)) hrel
      ((zK S θ).image
        (fun P : ZMod p × ZMod p => (algebraMap (ZMod p) K P.1, algebraMap (ZMod p) K P.2)))
      (by
        intro P' hP' Q' hQ' hPQ
        obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hP'
        obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hQ'
        have h1 : algebraMap (ZMod p) K P.1 = algebraMap (ZMod p) K Q.1 := hPQ
        have h2 : P = Q := hX P (Finset.mem_filter.mp hP).1 Q (Finset.mem_filter.mp hQ).1
          ((algebraMap (ZMod p) K).injective h1)
        rw [h2])
      (by
        intro P' hP'
        obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hP'
        have hz : θ.evalEval (algebraMap (ZMod p) K P.1) (algebraMap (ZMod p) K P.2) = 0 :=
          (Finset.mem_filter.mp hP).2
        refine ⟨hz, ?_⟩
        have h1 := map_mapRingHom_evalEval fr θ (algebraMap (ZMod p) K P.1)
          (algebraMap (ZMod p) K P.2)
        rw [hfi, hfi, hz, map_zero] at h1
        exact h1)
    rw [Finset.card_image_of_injective _ hinj, hHy, hHx] at hcard
    refine ⟨[], GoodT.nil ?_⟩
    have e : 2 * degX θ * θ.natDegree = degX θ * θ.natDegree + degX θ * θ.natDegree := by ring
    omega

include hfr hRes hX hY in
/-- An irreducible factor. -/
lemma factorAny (θ : K[X][Y]) (hirr : Irreducible θ) :
    ∃ T, GoodT K S (degX θ) θ.natDegree (zK S θ).card T := by
  have hc : llc θ ≠ 0 := llc_ne_zero hirr.ne_zero
  have hc' : (llc θ)⁻¹ ≠ 0 := inv_ne_zero hc
  have hu : IsUnit (C (C (llc θ)⁻¹) : K[X][Y]) :=
    isUnit_C.mpr (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc'))
  have hirr' : Irreducible (C (C (llc θ)⁻¹) * θ) := (irreducible_isUnit_mul hu).mpr hirr
  have hl : llc (C (C (llc θ)⁻¹) * θ) = 1 := by
    rw [llc_mul, llc_CC, inv_mul_cancel₀ hc]
  obtain ⟨T, hT⟩ := factorNorm fr hfr hRes S hX hY _ hirr' hl
  refine ⟨T, hT.mono (degX_CC_mul _ _) (natDegree_C_mul_le _ _) (Finset.card_le_card ?_)⟩
  intro P hP
  unfold zK at hP ⊢
  rw [Finset.mem_filter] at hP ⊢
  refine ⟨hP.1, ?_⟩
  rw [evalEval_mul, hP.2, mul_zero]

include hfr hRes hX hY in
/-- A product of irreducible factors. -/
lemma factorsBound (s : Multiset K[X][Y]) (hs : ∀ θ ∈ s, Irreducible θ) :
    ∃ T, GoodT K S (degX s.prod) s.prod.natDegree (zK S s.prod).card T := by
  induction s using Multiset.induction_on with
  | empty =>
    refine ⟨[], GoodT.nil ?_⟩
    rw [Multiset.prod_zero, zK_one, Finset.card_empty]
    exact Nat.zero_le _
  | cons θ s ih =>
    have hθ : Irreducible θ := hs θ (Multiset.mem_cons_self θ s)
    have hs' : ∀ x ∈ s, Irreducible x := fun x hx => hs x (Multiset.mem_cons_of_mem hx)
    have hprod : s.prod ≠ 0 := Multiset.prod_ne_zero (fun h0 => (hs' 0 h0).ne_zero rfl)
    obtain ⟨T1, h1⟩ := factorAny fr hfr hRes S hX hY θ hθ
    obtain ⟨T2, h2⟩ := ih hs'
    rw [Multiset.prod_cons]
    exact ⟨T1 ++ T2, (h1.add h2).mono (degX_mul hθ.ne_zero hprod).ge
      (Polynomial.natDegree_mul hθ.ne_zero hprod).ge (zK_mul_card S θ s.prod)⟩

include hfr hRes hX hY in
/-- The factor lemma over an extension `K` of `F_p` in which Lemma 7 holds. -/
lemma factorGeneric (Ψ : (ZMod p)[X][Y]) (hΨ : Ψ ≠ 0) :
    ∃ T, GoodT K S (degX Ψ) Ψ.natDegree (zerosOn S Ψ).card T := by
  have hne : Ψ.map (mapRingHom (algebraMap (ZMod p) K)) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (mapRingHom_injective _)).mpr hΨ
  obtain ⟨s, hs, hassoc⟩ := UniqueFactorizationMonoid.exists_prime_factors _ hne
  have hs' : ∀ θ ∈ s, Irreducible θ := fun θ h => (hs θ h).irreducible
  have hprod : s.prod ≠ 0 := Multiset.prod_ne_zero (fun h0 => (hs' 0 h0).ne_zero rfl)
  obtain ⟨T, hT⟩ := factorsBound fr hfr hRes S hX hY s hs'
  obtain ⟨v, hv⟩ := hassoc.symm
  obtain ⟨u, hu⟩ := hassoc
  have hu0 : (u : K[X][Y]) ≠ 0 := u.ne_zero
  refine ⟨T, hT.mono ?_ ?_ (Finset.card_le_card ?_)⟩
  · rw [← degX_map (algebraMap (ZMod p) K) Ψ, ← hu, degX_mul hprod hu0]
    exact Nat.le_add_right _ _
  · rw [← natDegree_map2 (algebraMap (ZMod p) K) Ψ, ← hu, Polynomial.natDegree_mul hprod hu0]
    exact Nat.le_add_right _ _
  · rw [← zK_map (K := K)]
    intro P hP
    unfold zK at hP ⊢
    rw [Finset.mem_filter] at hP ⊢
    refine ⟨hP.1, ?_⟩
    rw [← hv, evalEval_mul, hP.2, zero_mul]

end Count

/-- `LemmaFactor` from Lemma 7 over the algebraic closure. -/
theorem lemmaFactor (p : ℕ) [Fact p.Prime] (hRes : LemmaRes (AlgebraicClosure (ZMod p))) :
    LemmaFactor p := by
  intro Ψ hΨ S hX hY
  have : CharP (AlgebraicClosure (ZMod p)) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective p
  obtain ⟨T, h1, h2, h3, h4⟩ := factorGeneric (K := AlgebraicClosure (ZMod p))
    (frobenius (AlgebraicClosure (ZMod p)) p) (fun _ => rfl) hRes S hX hY Ψ hΨ
  exact ⟨T, h1, h2, h3, h4⟩

end

end Fac
end IndexK

#print axioms IndexK.Fac.lemmaFactor
