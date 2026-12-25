/-
Lemma 8 (lem:W) of the paper: Weil's bound for a rational function `R = A / B`,
deduced from the external result `WeilPoly` (Lidl–Niederreiter, Theorem 5.41).
-/
import IndexK.Defs

open Polynomial Polynomial.Bivariate

open scoped Classical

namespace IndexK
namespace LW

/-- Root multiplicity of a power. -/
theorem rootMultiplicity_pow_aux {R : Type*} [CommRing R] [IsDomain R] (q : R[X]) (hq : q ≠ 0)
    (x : R) (n : ℕ) : rootMultiplicity x (q ^ n) = n * rootMultiplicity x q := by
  induction n with
  | zero =>
    have h1 : rootMultiplicity x (1 : R[X]) = 0 :=
      rootMultiplicity_eq_zero (by rw [IsRoot.def, eval_one]; exact one_ne_zero)
    rw [pow_zero, zero_mul, h1]
  | succ n ih =>
    rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero n hq) hq), ih]
    ring

theorem dvd_aux (m a b g : ℕ) (hm : 1 < m) (key : a + (m - 1) * b = m * g)
    (h : a = 0 ∨ b = 0) : m ∣ a ∧ m ∣ b := by
  rcases h with rfl | rfl
  · refine ⟨dvd_zero _, ?_⟩
    have hk := congrArg (Nat.cast : ℕ → ℤ) key
    push_cast [Nat.cast_sub hm.le] at hk
    have hd : (m : ℤ) ∣ (b : ℤ) := ⟨(b : ℤ) - g, by linear_combination (-1 : ℤ) * hk⟩
    exact Int.natCast_dvd_natCast.1 hd
  · refine ⟨⟨g, ?_⟩, dvd_zero _⟩
    rw [← key, mul_zero, add_zero]

/-- If `P`, `Q` are coprime and `P * Q^(m-1) = c * G^m`, then all root multiplicities of
`P` and of `Q` are divisible by `m`. -/
theorem not_pow_aux {K : Type*} [Field K] (P Q G : K[X]) (hPQ : IsCoprime P Q) (hP : P ≠ 0)
    (hQ : Q ≠ 0) (m : ℕ) (hm : 1 < m) (c : K) (hc : c ≠ 0)
    (h : P * Q ^ (m - 1) = C c * G ^ m) (z : K) :
    m ∣ rootMultiplicity z P ∧ m ∣ rootMultiplicity z Q := by
  have hG : G ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega), mul_zero] at h
    exact mul_ne_zero hP (pow_ne_zero _ hQ) h
  have key : rootMultiplicity z P + (m - 1) * rootMultiplicity z Q = m * rootMultiplicity z G := by
    have h' := congrArg (rootMultiplicity z) h
    rwa [rootMultiplicity_mul (mul_ne_zero hP (pow_ne_zero _ hQ)), rootMultiplicity_pow_aux Q hQ,
      rootMultiplicity_C_mul hc, rootMultiplicity_pow_aux G hG] at h'
  have hnot : rootMultiplicity z P = 0 ∨ rootMultiplicity z Q = 0 := by
    by_contra hcon
    rw [not_or] at hcon
    obtain ⟨u, v, huv⟩ := hPQ
    have h1 : P.IsRoot z := (rootMultiplicity_pos hP).1 (Nat.pos_of_ne_zero hcon.1)
    have h2 : Q.IsRoot z := (rootMultiplicity_pos hQ).1 (Nat.pos_of_ne_zero hcon.2)
    have h3 := congrArg (eval z) huv
    rw [eval_add, eval_mul, eval_mul, h1.eq_zero, h2.eq_zero, mul_zero, mul_zero, add_zero,
      eval_one] at h3
    exact zero_ne_one h3
  exact dvd_aux m _ _ _ hm key hnot

variable (p : ℕ) [Fact p.Prime]

local notation "𝕂" => AlgebraicClosure (ZMod p)
local notation "ιK" => algebraMap (ZMod p) (AlgebraicClosure (ZMod p))

/-- Lemma 8 of the paper. -/
theorem lemmaW (W : WeilPoly p) : LemmaW p := by
  intro χ hχ A B hAB hz Z hZ
  have hm1 : 1 < orderOf χ := by
    have h0 := χ.orderOf_pos
    have h1 : orderOf χ ≠ 1 := fun h => hχ (orderOf_eq_one_iff.1 h)
    omega
  have hABne : A * B ≠ 0 := by
    intro h0
    obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset Z
    refine hx (hZ x ?_)
    rw [h0, Polynomial.map_zero, IsRoot.def, eval_zero]
  have hA : A ≠ 0 := left_ne_zero_of_mul hABne
  have hB : B ≠ 0 := right_ne_zero_of_mul hABne
  obtain ⟨F, hF⟩ : ∃ F : (ZMod p)[X], F = A * B ^ (orderOf χ - 1) := ⟨_, rfl⟩
  have hFne : F ≠ 0 := by rw [hF]; exact mul_ne_zero hA (pow_ne_zero _ hB)
  have hlc : F.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hFne
  have hιlc : ιK F.leadingCoeff ≠ 0 := (_root_.map_ne_zero ιK).2 hlc
  obtain ⟨f, hf⟩ : ∃ f : (ZMod p)[X], f = C F.leadingCoeff⁻¹ * F := ⟨_, rfl⟩
  have hfm : f.Monic := by
    rw [hf]; exact monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ hlc)
  have hFf : F = C F.leadingCoeff * f := by
    rw [hf, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hlc, C_1, one_mul]
  -- `f` is not an `m`-th power
  have hnp : ¬ ∃ g : (ZMod p)[X], f = g ^ orderOf χ := by
    rintro ⟨g, hg⟩
    obtain ⟨z, hz'⟩ := hz
    have hmap : A.map ιK * (B.map ιK) ^ (orderOf χ - 1) =
        C (ιK F.leadingCoeff) * (g.map ιK) ^ orderOf χ := by
      have h1 := congrArg (Polynomial.map ιK) hFf
      rw [hg, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C] at h1
      rw [← h1, hF, Polynomial.map_mul, Polynomial.map_pow]
    have hc : IsCoprime (A.map ιK) (B.map ιK) := hAB.map (Polynomial.mapRingHom ιK)
    have h2 := not_pow_aux (A.map ιK) (B.map ιK) (g.map ιK) hc (Polynomial.map_ne_zero hA)
      (Polynomial.map_ne_zero hB) (orderOf χ) hm1 _ hιlc hmap z
    exact hz'.elim (fun h => h h2.1) (fun h => h h2.2)
  have hdeg : 0 < f.natDegree := by
    by_contra h0
    have h1 : f = 1 := eq_one_of_monic_natDegree_zero hfm (by omega)
    exact hnp ⟨1, by rw [h1, one_pow]⟩
  have hW := W χ f hm1 hfm hdeg hnp F.leadingCoeff
  have hsum : ∀ c : ZMod p, F.leadingCoeff * f.eval c = F.eval c := by
    intro c
    conv_rhs => rw [hFf]
    rw [eval_mul, eval_C]
  simp only [hsum] at hW
  -- roots of `F` lie in `Z`
  have hrootZ : ∀ z : 𝕂, (F.map ιK).IsRoot z → z ∈ Z := by
    intro z hzr
    apply hZ
    rw [IsRoot.def, hF, Polynomial.map_mul, Polynomial.map_pow, eval_mul, eval_pow] at hzr
    rw [IsRoot.def, Polynomial.map_mul, eval_mul]
    rcases mul_eq_zero.1 hzr with h | h
    · rw [h, zero_mul]
    · rw [(pow_eq_zero_iff (by omega)).1 h, mul_zero]
  obtain ⟨R', hR'⟩ : ∃ R' : Finset 𝕂, R' = Z.filter (fun z => (F.map ιK).IsRoot z) := ⟨_, rfl⟩
  have hrs : f.rootSet 𝕂 = (R' : Set 𝕂) := by
    ext z
    have e : aeval z f = 0 ↔ (F.map ιK).IsRoot z := by
      rw [IsRoot.def, aeval_def, eval₂_eq_eval_map]
      conv_rhs => rw [hFf]
      rw [Polynomial.map_mul, Polynomial.map_C, eval_mul, eval_C, mul_eq_zero]
      exact ⟨Or.inr, fun h => h.resolve_left hιlc⟩
    rw [mem_rootSet', Finset.mem_coe, hR', Finset.mem_filter, e]
    exact ⟨fun h => ⟨hrootZ z h.2, h.2⟩, fun h => ⟨Polynomial.map_ne_zero hfm.ne_zero, h.2⟩⟩
  have hd : ((f.rootSet 𝕂).ncard : ℝ) = R'.card := by rw [hrs, Set.ncard_coe_finset]
  rw [hd] at hW
  -- the terms of the sum
  have hterm : ∀ t ∈ Finset.univ.filter (fun t : ZMod p => ιK t ∉ Z),
      χ (A.eval t / B.eval t) = χ (F.eval t) := by
    intro t ht
    rw [Finset.mem_filter] at ht
    have hAB0 : A.eval t * B.eval t ≠ 0 := by
      intro h0
      apply ht.2
      apply hZ
      rw [IsRoot.def, eval_map_apply, eval_mul, h0, map_zero]
    have hBu : B.eval t ≠ 0 := right_ne_zero_of_mul hAB0
    have h1 : χ (B.eval t) ^ orderOf χ = 1 := by
      rw [← MulChar.pow_apply' χ (by omega), pow_orderOf_eq_one, MulChar.one_apply hBu.isUnit]
    have h3 : χ ((B.eval t)⁻¹) * χ (B.eval t) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hBu, map_one]
    have h4 : χ (B.eval t) ^ (orderOf χ - 1) * χ (B.eval t) = 1 := by
      rw [← pow_succ, Nat.sub_add_cancel hm1.le, h1]
    have h5 : χ (B.eval t) ≠ 0 := by
      intro h
      rw [h, mul_zero] at h3
      exact zero_ne_one h3
    have h2 : χ ((B.eval t)⁻¹) = χ (B.eval t) ^ (orderOf χ - 1) :=
      mul_right_cancel₀ h5 (h3.trans h4.symm)
    rw [hF, eval_mul, eval_pow, map_mul, map_pow, div_eq_mul_inv, map_mul, h2]
  have hS : ∑ t ∈ Finset.univ.filter (fun t : ZMod p => ιK t ∉ Z), χ (A.eval t / B.eval t) =
      ∑ t ∈ Finset.univ.filter (fun t : ZMod p => ιK t ∉ Z), χ (F.eval t) :=
    Finset.sum_congr rfl hterm
  have hsplit : ∑ c : ZMod p, χ (F.eval c) =
      ∑ t ∈ Finset.univ.filter (fun t : ZMod p => ιK t ∉ Z), χ (F.eval t) +
      ∑ t ∈ Finset.univ.filter (fun t : ZMod p => ¬ (ιK t ∉ Z)), χ (F.eval t) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ _ _).symm
  -- the correction terms
  have hU : ‖∑ t ∈ Finset.univ.filter (fun t : ZMod p => ¬ (ιK t ∉ Z)), χ (F.eval t)‖ ≤
      ((Z.filter (fun z => ¬ (F.map ιK).IsRoot z)).card : ℝ) := by
    have hc : ((Finset.univ.filter (fun t : ZMod p => ¬ (ιK t ∉ Z))).filter
        (fun t => F.eval t ≠ 0)).card ≤ (Z.filter (fun z => ¬ (F.map ιK).IsRoot z)).card := by
      refine Finset.card_le_card_of_injOn (fun t => ιK t) ?_ ((ιK).injective.injOn)
      intro t ht
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
        true_and, not_not] at ht ⊢
      refine ⟨ht.1, fun hr => ht.2 ?_⟩
      rw [IsRoot.def, eval_map_apply] at hr
      exact (_root_.map_eq_zero ιK).1 hr
    calc ‖∑ t ∈ Finset.univ.filter (fun t : ZMod p => ¬ (ιK t ∉ Z)), χ (F.eval t)‖
        ≤ ∑ t ∈ Finset.univ.filter (fun t : ZMod p => ¬ (ιK t ∉ Z)), ‖χ (F.eval t)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ t ∈ Finset.univ.filter (fun t : ZMod p => ¬ (ιK t ∉ Z)),
            (if F.eval t ≠ 0 then (1 : ℝ) else 0) := by
          apply Finset.sum_le_sum
          intro t _
          split_ifs with h
          · exact DirichletCharacter.norm_le_one χ _
          · rw [not_not] at h
            rw [h, MulChar.map_zero, norm_zero]
      _ = (((Finset.univ.filter (fun t : ZMod p => ¬ (ιK t ∉ Z))).filter
            (fun t => F.eval t ≠ 0)).card : ℝ) := by
          rw [Finset.sum_boole]
      _ ≤ _ := by exact_mod_cast hc
  have hcard : R'.card + (Z.filter (fun z => ¬ (F.map ιK).IsRoot z)).card = Z.card := by
    rw [hR']
    exact Finset.card_filter_add_card_filter_not _
  have hsq : (1 : ℝ) ≤ Real.sqrt p :=
    Real.one_le_sqrt.2 (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  have hTeq : ∑ t ∈ Finset.univ.filter (fun t : ZMod p => ιK t ∉ Z), χ (A.eval t / B.eval t) =
      ∑ c : ZMod p, χ (F.eval c) -
      ∑ t ∈ Finset.univ.filter (fun t : ZMod p => ¬ (ιK t ∉ Z)), χ (F.eval t) := by
    rw [hS, hsplit, add_sub_cancel_right]
  rw [hTeq]
  have hN : (0 : ℝ) ≤ ((Z.filter (fun z => ¬ (F.map ιK).IsRoot z)).card : ℝ) := Nat.cast_nonneg _
  have hcardR : (Z.card : ℝ) =
      (R'.card : ℝ) + ((Z.filter (fun z => ¬ (F.map ιK).IsRoot z)).card : ℝ) := by
    exact_mod_cast hcard.symm
  calc ‖∑ c : ZMod p, χ (F.eval c) -
        ∑ t ∈ Finset.univ.filter (fun t : ZMod p => ¬ (ιK t ∉ Z)), χ (F.eval t)‖
      ≤ ‖∑ c : ZMod p, χ (F.eval c)‖ +
        ‖∑ t ∈ Finset.univ.filter (fun t : ZMod p => ¬ (ιK t ∉ Z)), χ (F.eval t)‖ :=
        norm_sub_le _ _
    _ ≤ ((R'.card : ℝ) - 1) * Real.sqrt p +
        ((Z.filter (fun z => ¬ (F.map ιK).IsRoot z)).card : ℝ) := add_le_add hW hU
    _ ≤ ((Z.card : ℝ) - 1) * Real.sqrt p := by
        rw [hcardR]
        nlinarith [mul_nonneg hN (sub_nonneg.2 hsq)]

#print axioms lemmaW

end LW
end IndexK
