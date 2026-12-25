import IndexK.Inc.Part1

open Polynomial Polynomial.Bivariate
open scoped Classical

namespace IndexK
namespace IncP

noncomputable section

variable {F : Type*} [Field F]

/-! ## The `K`-span of `ILT`, `K = F(x)` -/

/-- The `K`-span whose dimension is `rK`. -/
def WK (S : Finset (F × F)) (A B : ℕ) : Submodule (RatFunc F) (RatFunc F)[X] :=
  Submodule.span (RatFunc F)
    ((fun Q : F[X][Y] => Q.map (algebraMap F[X] (RatFunc F))) '' (ILT S A B : Set F[X][Y]))

theorem rK_eq (S : Finset (F × F)) (A B : ℕ) :
    rK S A B = Module.finrank (RatFunc F) (WK S A B) := rfl

theorem map_mem_WK {S : Finset (F × F)} {A B : ℕ} {Q : F[X][Y]} (h : Q ∈ ILT S A B) :
    Q.map (algebraMap F[X] (RatFunc F)) ∈ WK S A B :=
  Submodule.subset_span ⟨Q, h, rfl⟩

theorem WK_le (S : Finset (F × F)) (A B : ℕ) : WK S A B ≤ degreeLT (RatFunc F) B := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨Q, hQ, rfl⟩
  have h := (mem_PolLT.1 (mem_ILT.1 hQ).1).1
  rw [SetLike.mem_coe, mem_degreeLT, degree_lt_iff_coeff_zero]
  intro m hm
  rw [coeff_map, h m hm, map_zero]

instance instFinWK (S : Finset (F × F)) (A B : ℕ) : FiniteDimensional (RatFunc F) (WK S A B) :=
  Submodule.finiteDimensional_of_le (WK_le S A B)

/-- `K_{i-1}` pushed to degree `i`: leading coefficients of `x·Q`, `Q ∈ ILT S i B`. -/
def Kp (S : Finset (F × F)) (i B : ℕ) : Submodule F (Fin B → F) :=
  (ILT S i B).map ((lc B i).comp (LinearMap.mulLeft F (C X : F[X][Y])))

/-- `K_i` of the paper. -/
def Kq (S : Finset (F × F)) (i B : ℕ) : Submodule F (Fin B → F) :=
  (ILT S (i + 1) B).map (lc B i)

theorem lc_mulX (B i : ℕ) (Q : F[X][Y]) : lc B (i + 1) (C X * Q) = lc B i Q := by
  funext j
  rw [lc_apply, lc_apply, coeff_C_mul, coeff_X_mul]

theorem Kp_succ (S : Finset (F × F)) (i B : ℕ) : Kp S (i + 1) B = Kq S i B := by
  have e : (lc B (i + 1)).comp (LinearMap.mulLeft F (C X : F[X][Y])) = lc B i :=
    LinearMap.ext fun Q => lc_mulX B i Q
  unfold Kp Kq
  rw [e]

theorem Kp_le_Kq (S : Finset (F × F)) (i B : ℕ) : Kp S i B ≤ Kq S i B := by
  rintro _ ⟨R, hR, rfl⟩
  exact ⟨C X * R, mulX_ILT hR, rfl⟩

theorem exists_fam {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (A Bs : Submodule F V) (h : A ≤ Bs) :
    ∃ (m : ℕ) (g : Fin m → V), m + Module.finrank F A = Module.finrank F Bs ∧
      (∀ j, g j ∈ Bs) ∧ Bs ≤ A ⊔ Submodule.span F (Set.range g) := by
  obtain ⟨C0, hC⟩ := Submodule.exists_isCompl A
  have hsup : A ⊔ (C0 ⊓ Bs) = Bs := by
    rw [← sup_inf_assoc_of_le C0 h, hC.sup_eq_top, top_inf_eq]
  have hinf : A ⊓ (C0 ⊓ Bs) = ⊥ := by
    rw [← inf_assoc, hC.inf_eq_bot, bot_inf_eq]
  have hd := Submodule.finrank_sup_add_finrank_inf_eq A (C0 ⊓ Bs)
  rw [hsup, hinf, finrank_bot, add_zero] at hd
  have hspan : Submodule.span F (Set.range fun j => ((Module.finBasis F ↥(C0 ⊓ Bs)) j : V)) =
      C0 ⊓ Bs := by
    have e : (Set.range fun j => ((Module.finBasis F ↥(C0 ⊓ Bs)) j : V)) =
        (C0 ⊓ Bs).subtype '' Set.range (Module.finBasis F ↥(C0 ⊓ Bs)) := by
      rw [← Set.range_comp]; rfl
    rw [e, ← Submodule.map_span, (Module.finBasis F ↥(C0 ⊓ Bs)).span_eq,
      Submodule.map_subtype_top]
  refine ⟨_, fun j => ((Module.finBasis F ↥(C0 ⊓ Bs)) j : V), by omega,
    fun j => (Submodule.mem_inf.1 ((Module.finBasis F ↥(C0 ⊓ Bs)) j).2).2, ?_⟩
  rw [hspan, hsup]

/-- The key step: `r_i - r_{i-1} ≤ dim K_i - dim K_{i-1}`. -/
theorem step (S : Finset (F × F)) (i B : ℕ) :
    rK S (i + 1) B + Module.finrank F (Kp S i B) ≤ rK S i B + Module.finrank F (Kq S i B) := by
  obtain ⟨m, g, hm, hg, hle⟩ := exists_fam (Kp S i B) (Kq S i B) (Kp_le_Kq S i B)
  have hg' : ∀ j, ∃ Q ∈ ILT S (i + 1) B, lc B i Q = g j := fun j => Submodule.mem_map.1 (hg j)
  choose Q hQ hQl using hg'
  let φ : F[X][Y] →+* (RatFunc F)[X] := mapRingHom (algebraMap F[X] (RatFunc F))
  have hφ : ∀ R : F[X][Y], φ R = R.map (algebraMap F[X] (RatFunc F)) := fun R => rfl
  have hφC : ∀ u : F[X], φ (C u) = C (algebraMap F[X] (RatFunc F) u) := fun u => by
    rw [hφ, map_C]
  let T : Submodule (RatFunc F) (RatFunc F)[X] :=
    Submodule.span (RatFunc F) (Set.range fun j => φ (Q j))
  have hT : T ≤ degreeLT (RatFunc F) B := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨j, rfl⟩
    exact WK_le S (i + 1) B (map_mem_WK (hQ j))
  have key : WK S (i + 1) B ≤ WK S i B ⊔ T := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨R, hR, rfl⟩
    have hl : lc B i R ∈ Kp S i B ⊔ Submodule.span F (Set.range g) :=
      hle (Submodule.mem_map_of_mem hR)
    obtain ⟨_, ⟨R1, hR1, rfl⟩, s, hs, hsum⟩ := Submodule.mem_sup.1 hl
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 hs
    have hR2 : R - C X * R1 - ∑ j, C (C (c j)) * Q j ∈ ILT S i B := by
      rw [← ILT_inf_ker_lc, Submodule.mem_inf, LinearMap.mem_ker]
      refine ⟨sub_mem (sub_mem hR (mulX_ILT hR1)) (Submodule.sum_mem _ fun j _ => ?_), ?_⟩
      · rw [CC_smul]; exact Submodule.smul_mem _ _ (hQ j)
      · have e1 : ∀ j, lc B i (C (C (c j)) * Q j) = c j • g j := fun j => by
          rw [CC_smul, map_smul, hQl]
        have e2 : ((lc B i).comp (LinearMap.mulLeft F (C X : F[X][Y]))) R1 =
            lc B i (C X * R1) := rfl
        rw [map_sub, map_sub, map_sum, ← hsum, e2]
        simp only [e1]
        abel
    have hd : φ R = φ (R - C X * R1 - ∑ j, C (C (c j)) * Q j) +
        C (algebraMap F[X] (RatFunc F) X) * φ R1 +
        ∑ j, C (algebraMap F[X] (RatFunc F) (C (c j))) * φ (Q j) := by
      simp only [map_sub, map_sum, map_mul, hφC]
      abel
    show φ R ∈ _
    rw [hd]
    refine add_mem (add_mem (Submodule.mem_sup_left (map_mem_WK hR2)) (Submodule.mem_sup_left ?_))
      (Submodule.mem_sup_right (Submodule.sum_mem _ fun j _ => ?_))
    · rw [← smul_eq_C_mul]; exact Submodule.smul_mem _ _ (map_mem_WK hR1)
    · rw [← smul_eq_C_mul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have : FiniteDimensional (RatFunc F) T := Submodule.finiteDimensional_of_le hT
  have h1 : Module.finrank (RatFunc F) (WK S (i + 1) B) ≤
      Module.finrank (RatFunc F) (WK S i B ⊔ T : Submodule (RatFunc F) (RatFunc F)[X]) :=
    Submodule.finrank_mono key
  have h2 := Submodule.finrank_add_le_finrank_add_finrank (WK S i B) T
  have h3 : Module.finrank (RatFunc F) T ≤ m :=
    (finrank_range_le_card (R := RatFunc F) fun j => φ (Q j)).trans_eq (Fintype.card_fin m)
  rw [rK_eq, rK_eq]
  omega

/-! ## The numbers `k_i = dim K_{i-1}` -/

/-- `kk S (i+1) B = dim_F K_i`. -/
def kk (S : Finset (F × F)) (i B : ℕ) : ℕ := Module.finrank F (Kp S i B)

theorem kk_mono (S : Finset (F × F)) (i B : ℕ) : kk S i B ≤ kk S (i + 1) B := by
  unfold kk
  rw [Kp_succ]
  exact Submodule.finrank_mono (Kp_le_Kq S i B)

theorem kk_le (S : Finset (F × F)) (i B : ℕ) : kk S i B ≤ B :=
  (Submodule.finrank_le _).trans_eq (by simp)

theorem step' (S : Finset (F × F)) (i B : ℕ) :
    rK S (i + 1) B + kk S i B ≤ rK S i B + kk S (i + 1) B := by
  have h := step S i B
  unfold kk
  rw [Kp_succ]
  exact h

theorem rK_zero (S : Finset (F × F)) (B : ℕ) : rK S 0 B = 0 := by
  unfold rK
  rw [ILT_zero]
  have e : (fun Q : F[X][Y] => Q.map (algebraMap F[X] (RatFunc F))) ''
      ((⊥ : Submodule F F[X][Y]) : Set F[X][Y]) = {0} := by
    ext p
    constructor
    · rintro ⟨Q, hQ, rfl⟩
      have hQ0 : Q = 0 := (Submodule.mem_bot F).1 hQ
      rw [Set.mem_singleton_iff, hQ0]
      exact Polynomial.map_zero _
    · intro hp
      rw [Set.mem_singleton_iff] at hp
      exact ⟨0, Submodule.zero_mem _, by rw [hp]; exact Polynomial.map_zero _⟩
  rw [e, Submodule.span_zero_singleton, finrank_bot]

theorem kk_zero (S : Finset (F × F)) (B : ℕ) : kk S 0 B = 0 := by
  unfold kk Kp
  rw [ILT_zero, Submodule.map_bot, finrank_bot]

theorem rK_le_kk (S : Finset (F × F)) (B : ℕ) : ∀ i, rK S i B ≤ kk S i B := by
  intro i
  induction i with
  | zero => rw [rK_zero]; exact Nat.zero_le _
  | succ i ih => have := step' S i B; omega

theorem kk_le_rK_aux (S : Finset (F × F)) (B : ℕ) :
    ∀ n i, kk S (i + n) B ≤ rK S (i + n) B → kk S i B ≤ rK S i B := by
  intro n
  induction n with
  | zero => intro i h; exact h
  | succ n ih =>
    intro i h
    have h' : kk S (i + 1 + n) B ≤ rK S (i + 1 + n) B := by
      have e : i + 1 + n = i + (n + 1) := by omega
      rw [e]; exact h
    have h1 := ih (i + 1) h'
    have h2 := step' S i B
    omega

/-- For `N > |S|` the `K`-span is everything. -/
theorem rK_large (S : Finset (F × F)) (N B : ℕ) (h : S.card < N) : B ≤ rK S N B := by
  obtain ⟨V, hV⟩ : ∃ V : F[X], V = ∏ P ∈ S, (X - C P.1) := ⟨_, rfl⟩
  have hVm : V.Monic := by
    rw [hV]; exact monic_prod_of_monic _ _ fun P _ => monic_X_sub_C P.1
  have hVd : V.natDegree ≤ S.card := by
    rw [hV]
    exact (natDegree_prod_le S _).trans (by simp)
  have hVe : ∀ P ∈ S, V.eval P.1 = 0 := by
    intro P hP
    rw [hV, eval_prod]
    exact Finset.prod_eq_zero hP (by simp)
  have hVI : ∀ j, j < B → monomial j V ∈ ILT S N B := by
    intro j hj
    rw [mem_ILT, mem_PolLT]
    refine ⟨⟨fun j' hj' => by rw [coeff_monomial_apply, if_neg (by omega)],
      fun j' k hk => ?_⟩, fun P hP => ?_⟩
    · rw [coeff_monomial_apply]
      split_ifs
      · exact coeff_eq_zero_of_natDegree_lt (by omega)
      · simp
    · rw [← C_mul_X_pow_eq_monomial, evalEval_mul, evalEval_C, hVe P hP, zero_mul]
  have ha : algebraMap F[X] (RatFunc F) V ≠ 0 := fun h0 =>
    hVm.ne_zero ((map_eq_zero_iff _ (IsFractionRing.injective F[X] (RatFunc F))).1 h0)
  have hle : degreeLT (RatFunc F) B ≤ WK S N B := by
    rw [degreeLT_eq_span_X_pow]
    refine Submodule.span_le.2 ?_
    intro p hp
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hp)
    have h1 := map_mem_WK (hVI j (Finset.mem_range.1 hj))
    rw [map_monomial, ← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul] at h1
    have h2 := Submodule.smul_mem _ (algebraMap F[X] (RatFunc F) V)⁻¹ h1
    rwa [smul_smul, inv_mul_cancel₀ ha, one_smul] at h2
  have h3 := Submodule.finrank_mono hle
  rw [(degreeLTEquiv (RatFunc F) B).finrank_eq, Module.finrank_fin_fun] at h3
  exact h3

theorem rK_eq_kk (S : Finset (F × F)) (i B : ℕ) : rK S i B = kk S i B := by
  refine le_antisymm (rK_le_kk S B i) (kk_le_rK_aux S B (S.card + 1) i ?_)
  exact (kk_le S _ B).trans (rK_large S _ B (by omega))

theorem dimI_succ (S : Finset (F × F)) (i B : ℕ) :
    Module.finrank F (ILT S (i + 1) B) = kk S (i + 1) B + Module.finrank F (ILT S i B) := by
  have : FiniteDimensional F (ILT S (i + 1) B) :=
    Submodule.finiteDimensional_of_le (inf_le_left : ILT S (i + 1) B ≤ PolLT F (i + 1) B)
  have h := genRank (lc B i) (ILT S (i + 1) B)
  rw [ILT_inf_ker_lc] at h
  unfold kk
  rw [Kp_succ]
  exact h.symm

/-! ## The four parts -/

theorem partA (S : Finset (F × F)) (B i : ℕ) :
    hLT S (i + 1) B + rK S (i + 1) B = hLT S i B + B := by
  have h1 := hLT_add_dimI S (i + 1) B
  have h2 := hLT_add_dimI S i B
  have h3 := dimI_succ S i B
  have h4 := rK_eq_kk S (i + 1) B
  have h5 : (i + 1) * B = i * B + B := Nat.succ_mul i B
  omega

theorem rK_mono (S : Finset (F × F)) (B i : ℕ) : rK S i B ≤ rK S (i + 1) B := by
  rw [rK_eq_kk, rK_eq_kk]; exact kk_mono S i B

theorem rK_le (S : Finset (F × F)) (B i : ℕ) : rK S i B ≤ B := by
  rw [rK_eq_kk]; exact kk_le S i B

theorem partB (S : Finset (F × F)) (B i : ℕ) :
    hLT S (i + 2) B + hLT S i B ≤ 2 * hLT S (i + 1) B := by
  have h1 := partA S B i
  have h2 : hLT S (i + 2) B + rK S (i + 2) B = hLT S (i + 1) B + B := partA S B (i + 1)
  have h3 : rK S (i + 1) B ≤ rK S (i + 2) B := rK_mono S B (i + 1)
  omega

/-- Polynomials in `x` alone induce all functions (Lagrange interpolation). -/
theorem hLT_large {S : Finset (F × F)} (hx : XInj S) {B N : ℕ} (hB : B ≠ 0)
    (hN : S.card ≤ N) : hLT S N B = S.card := by
  apply hLT_top_of
  rw [eq_top_iff]
  intro f _
  have hinj : Set.InjOn (Prod.fst : F × F → F) S := fun P hP Q hQ h => hx P hP Q hQ h
  obtain ⟨r, hr⟩ : ∃ r : F × F → F, r = fun P => if h : P ∈ S then f ⟨P, h⟩ else 0 := ⟨_, rfl⟩
  have hdeg : (Lagrange.interpolate S Prod.fst r).degree < S.card :=
    Lagrange.degree_interpolate_lt r hinj
  refine ⟨C (Lagrange.interpolate S Prod.fst r), ?_, ?_⟩
  · rw [SetLike.mem_coe, mem_PolLT]
    constructor
    · intro j hj
      rw [coeff_C, if_neg (by omega)]
    · intro j k hk
      rw [coeff_C]
      split_ifs
      · exact coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hdeg (by exact_mod_cast hN.trans hk))
      · simp
  · funext P
    show (C (Lagrange.interpolate S Prod.fst r)).evalEval P.1.1 P.1.2 = f P
    rw [evalEval_C, Lagrange.eval_interpolate_at_node r hinj P.2, hr]
    exact dif_pos P.2

theorem partC {S : Finset (F × F)} (hx : XInj S) {B : ℕ} (hB : B ≠ 0) (i : ℕ)
    (h : hLT S (i + 1) B = hLT S i B) : hLT S i B = S.card := by
  have key : ∀ n, hLT S (i + n) B = hLT S i B ∧ rK S (i + n + 1) B = B := by
    intro n
    induction n with
    | zero =>
      have h1 := partA S B i
      exact ⟨rfl, by simp only [Nat.add_zero]; omega⟩
    | succ n ih =>
      have h1 := partA S B (i + n)
      have h2 := rK_mono S B (i + n + 1)
      have h3 := rK_le S B (i + n + 1 + 1)
      have e : i + (n + 1) = i + n + 1 := by omega
      rw [e]
      omega
  rw [← (key S.card).1]
  exact hLT_large hx hB (by omega)

theorem partD {S : Finset (F × F)} (hy : YInj S) (B : ℕ) : hLT S 1 B = min S.card B := by
  have hinj : Set.InjOn (Prod.snd : F × F → F) S := fun P hP Q hQ h => hy P hP Q hQ h
  rcases le_total B S.card with hB | hB
  · rw [min_eq_right hB]
    have h := genRank (evalMap S) (PolLT F 1 B)
    have hb : PolLT F 1 B ⊓ LinearMap.ker (evalMap S) = ⊥ := by
      rw [eq_bot_iff]
      rintro Q ⟨h1, h2⟩
      rw [SetLike.mem_coe, mem_PolLT] at h1
      rw [SetLike.mem_coe, mem_ker_evalMap] at h2
      obtain ⟨p, hp⟩ : ∃ p : F[X], p = Q.map (constantCoeff : F[X] →+* F) := ⟨_, rfl⟩
      have hQ : Q = p.map C := by
        ext j k
        rw [hp, coeff_map, coeff_map, coeff_C]
        split_ifs with hk
        · rw [hk]; rfl
        · exact h1.2 j k (by omega)
      have hp0 : p = 0 := by
        by_contra hne
        have hd : p.natDegree < B := by
          by_contra hd
          have h0 : p.coeff p.natDegree = 0 := by
            rw [hp, coeff_map, h1.1 _ (by rw [← hp]; exact not_lt.1 hd), map_zero]
          exact hne (leadingCoeff_eq_zero.1 h0)
        apply hne
        apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' p (S.image Prod.snd)
        · intro y hy'
          obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hy'
          have h3 := h2 P hP
          rw [hQ, evalEval_map_C] at h3
          exact h3
        · rw [Finset.card_image_of_injOn hinj]; omega
      refine (Submodule.mem_bot F).2 ?_
      rw [hQ, hp0, Polynomial.map_zero]
    rw [hb, finrank_bot, add_zero, finrank_PolLT, one_mul] at h
    exact h
  · rw [min_eq_left hB]
    apply hLT_top_of
    rw [eq_top_iff]
    intro f _
    obtain ⟨r, hr⟩ : ∃ r : F × F → F, r = fun P => if h : P ∈ S then f ⟨P, h⟩ else 0 := ⟨_, rfl⟩
    have hdeg : (Lagrange.interpolate S Prod.snd r).degree < S.card :=
      Lagrange.degree_interpolate_lt r hinj
    refine ⟨(Lagrange.interpolate S Prod.snd r).map C, ?_, ?_⟩
    · rw [SetLike.mem_coe, mem_PolLT]
      constructor
      · intro j hj
        rw [coeff_map, coeff_eq_zero_of_degree_lt
          (lt_of_lt_of_le hdeg (by exact_mod_cast hB.trans hj)), map_zero]
      · intro j k hk
        rw [coeff_map, coeff_C, if_neg (by omega)]
    · funext P
      show ((Lagrange.interpolate S Prod.snd r).map C).evalEval P.1.1 P.1.2 = f P
      rw [evalEval_map_C, Lagrange.eval_interpolate_at_node r hinj P.2, hr]
      exact dif_pos P.2

/-! ## Main statements -/

/-- Lemma 6 of the paper, for all `B` and `i`; part (c) needs `B ≠ 0`
(`B = β + 1` in the paper). -/
theorem lemmaInc_corrected (F : Type*) [Field F] :
    ∀ S : Finset (F × F), XInj S → ∀ B i : ℕ,
      (hLT S (i + 1) B + rK S (i + 1) B = hLT S i B + B) ∧
      (hLT S (i + 2) B + hLT S i B ≤ 2 * hLT S (i + 1) B) ∧
      (B ≠ 0 → hLT S (i + 1) B = hLT S i B → hLT S i B = S.card) ∧
      (YInj S → hLT S 1 B = min S.card B) :=
  fun S hx B i => ⟨partA S B i, partB S B i, fun hB h => partC hx hB i h, fun hy => partD hy B⟩

/-- Lemma 6 exactly as in the paper (`B = β + 1`). -/
theorem lemmaInc_succ (F : Type*) [Field F] :
    ∀ S : Finset (F × F), XInj S → ∀ β i : ℕ,
      (hLT S (i + 1) (β + 1) + rK S (i + 1) (β + 1) = hLT S i (β + 1) + (β + 1)) ∧
      (hLT S (i + 2) (β + 1) + hLT S i (β + 1) ≤ 2 * hLT S (i + 1) (β + 1)) ∧
      (hLT S (i + 1) (β + 1) = hLT S i (β + 1) → hLT S i (β + 1) = S.card) ∧
      (YInj S → hLT S 1 (β + 1) = min S.card (β + 1)) :=
  fun S hx β i =>
    ⟨partA S _ i, partB S _ i, fun h => partC hx (Nat.succ_ne_zero β) i h, fun hy => partD hy _⟩

/-- Lemma 6 in the form of `Defs.lean`. -/
theorem lemmaInc (F : Type*) [Field F] : LemmaInc F := lemmaInc_corrected F

end

end IncP
end IndexK

#print axioms IndexK.IncP.lemmaInc_corrected
#print axioms IndexK.IncP.lemmaInc_succ
#print axioms IndexK.IncP.lemmaInc
