/-
Proposition 23, case II-a, `w = 2`: the EARLIER proof of the paper, with Lemma 8 (Weil's bound,
`LemmaW`) as hypothesis.  It is superseded by `IndexK.IrrW.propTwoIrrW` (file `IrrW.lean`), which
follows the present text of the paper and uses no character sum estimate; this file is kept only
as an independent second proof and is not imported by `IrrW.lean`.
-/
import IndexK.Index4.IrrW.Part2

open Polynomial Polynomial.Bivariate

open scoped Classical

namespace IndexK

namespace IrrW

noncomputable section

variable {p : ℕ} [Fact p.Prime]

local notation "Kp" => AlgebraicClosure (ZMod p)
local notation "φp" => algebraMap (ZMod p) (AlgebraicClosure (ZMod p))

/-- A square times a squarefree non-unit has a root of odd multiplicity in the closure. -/
theorem exists_odd_root (G S : (ZMod p)[X]) (hS : Squarefree S) (hSu : ¬ IsUnit S)
    (h0 : G ^ 2 * S ≠ 0) :
    ∃ z : Kp, ¬ 2 ∣ ((G ^ 2 * S).map φp).rootMultiplicity z := by
  have hsep : (S.map φp).Separable := (PerfectField.separable_iff_squarefree.mpr hS).map
  have hdeg : (S.map φp).degree ≠ 0 := by
    rw [degree_map]
    exact fun h => hSu (isUnit_iff_degree_eq_zero.mpr h)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (S.map φp) hdeg
  have hm0 : (G ^ 2 * S).map φp ≠ 0 := Polynomial.map_ne_zero h0
  rw [Polynomial.map_mul, Polynomial.map_pow, pow_two] at hm0
  have hS0 : S.map φp ≠ 0 := right_ne_zero_of_mul hm0
  have h1 : (S.map φp).rootMultiplicity z = 1 :=
    le_antisymm (rootMultiplicity_le_one_of_separable hsep z) ((rootMultiplicity_pos hS0).mpr hz)
  refine ⟨z, ?_⟩
  rw [Polynomial.map_mul, Polynomial.map_pow, pow_two, rootMultiplicity_mul hm0,
    rootMultiplicity_mul (left_ne_zero_of_mul hm0), h1]
  omega

/-- (iv): the count from Lemma 8 for the quadratic character. -/
theorem weil_count (hW : LemmaW p) (hp2 : p ≠ 2) (D : (ZMod p)[X]) (hD0 : D ≠ 0)
    (hdeg : D.natDegree ≤ 4) (hodd : ∃ z : Kp, ¬ 2 ∣ (D.map φp).rootMultiplicity z) :
    2 * ((Finset.univ.filter (fun t : ZMod p => IsSquare (D.eval t))).card : ℝ) ≤
      p + 4 + 3 * Real.sqrt p := by
  have hinj : Function.Injective φp := (φp).injective
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact hp2
  obtain ⟨χ, hχ⟩ : ∃ χ : MulChar (ZMod p) ℂ,
      χ = (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ) := ⟨_, rfl⟩
  have hχ1 : χ ≠ 1 := by
    rw [hχ]
    exact (MulChar.ringHomComp_ne_one_iff (RingHom.injective_int _)).mpr
      (quadraticChar_ne_one hchar)
  have hord : orderOf χ = 2 := by
    rw [hχ]
    rw [hχ] at hχ1
    exact orderOf_eq_prime ((quadraticChar_isQuadratic (ZMod p)).comp _).sq_eq_one hχ1
  obtain ⟨z, hz⟩ := hodd
  have hm0 : D.map φp ≠ 0 := Polynomial.map_ne_zero hD0
  obtain ⟨Z, hZdef⟩ : ∃ Z : Finset Kp, Z = (D.map φp).roots.toFinset := ⟨_, rfl⟩
  have hZ : ∀ w, ((D * 1).map φp).IsRoot w → w ∈ Z := by
    intro w hw
    rw [mul_one] at hw
    rw [hZdef]
    exact Multiset.mem_toFinset.mpr ((mem_roots hm0).mpr hw)
  have hZc : Z.card ≤ 4 := by
    rw [hZdef]
    exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (natDegree_map_le.trans hdeg))
  have hmem : ∀ t : ZMod p, φp t ∈ Z ↔ D.eval t = 0 := by
    intro t
    rw [hZdef, Multiset.mem_toFinset, mem_roots hm0, IsRoot.def, eval_map, eval₂_at_apply,
      map_eq_zero]
  have h := hW χ hχ1 D 1 isCoprime_one_right ⟨z, Or.inl (by rw [hord]; exact hz)⟩ Z hZ
  obtain ⟨T, hT⟩ : ∃ T : Finset (ZMod p), T = Finset.univ.filter (fun t : ZMod p => φp t ∉ Z) :=
    ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℤ, s = ∑ t ∈ T, quadraticChar (ZMod p) (D.eval t) := ⟨_, rfl⟩
  have hsum : ∑ t ∈ T, χ (D.eval t / (1 : (ZMod p)[X]).eval t) = ((s : ℤ) : ℂ) := by
    rw [hs, Int.cast_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [eval_one, div_one, hχ, MulChar.ringHomComp_apply]
    rfl
  have h' : |(s : ℝ)| ≤ ((Z.card : ℝ) - 1) * Real.sqrt p := by
    rw [← Complex.norm_intCast, ← hsum, hT]
    exact h
  have hs2 : s = 2 * ((T.filter (fun t => IsSquare (D.eval t))).card : ℤ) - T.card := by
    calc s = ∑ t ∈ T, (2 * (if IsSquare (D.eval t) then (1 : ℤ) else 0) - 1) := by
          rw [hs]
          refine Finset.sum_congr rfl fun t ht => ?_
          rw [hT] at ht
          have ht0 : D.eval t ≠ 0 := fun h0 => (Finset.mem_filter.mp ht).2 ((hmem t).mpr h0)
          by_cases hsq : IsSquare (D.eval t)
          · rw [if_pos hsq, (quadraticChar_one_iff_isSquare ht0).mpr hsq]
            norm_num
          · rw [if_neg hsq, quadraticChar_neg_one_iff_not_isSquare.mpr hsq]
            norm_num
      _ = _ := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
          simp
  have hn0 : (Finset.univ.filter (fun t : ZMod p => φp t ∈ Z)).card ≤ Z.card :=
    Finset.card_le_card_of_injOn φp (fun t ht => (Finset.mem_filter.mp (Finset.mem_coe.mp ht)).2)
      (fun a _ b _ hab => hinj hab)
  have hsplit : (Finset.univ.filter (fun t : ZMod p => φp t ∈ Z)).card + T.card =
      Fintype.card (ZMod p) := by
    rw [← Finset.card_univ, hT]
    exact Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod p)))
      (fun t : ZMod p => φp t ∈ Z)
  rw [ZMod.card] at hsplit
  have hSqle : (Finset.univ.filter (fun t : ZMod p => IsSquare (D.eval t))).card ≤
      (T.filter (fun t => IsSquare (D.eval t))).card +
        (Finset.univ.filter (fun t : ZMod p => φp t ∈ Z)).card := by
    refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
    intro t ht
    have ht' := (Finset.mem_filter.mp ht).2
    rw [Finset.mem_union]
    by_cases hz : φp t ∈ Z
    · right
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩
    · left
      rw [hT]
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩, ht'⟩
  have hr : (0 : ℝ) ≤ Real.sqrt p := Real.sqrt_nonneg _
  have hZr : ((Z.card : ℝ) - 1) * Real.sqrt p ≤ 3 * Real.sqrt p := by
    have : (Z.card : ℝ) ≤ 4 := by exact_mod_cast hZc
    nlinarith
  have hsle : (s : ℝ) ≤ 3 * Real.sqrt p := (le_abs_self _).trans (h'.trans hZr)
  have hint : 2 * ((Finset.univ.filter (fun t : ZMod p => IsSquare (D.eval t))).card : ℤ) ≤
      s + p + 4 := by
    rw [hs2]
    omega
  have hreal : 2 * ((Finset.univ.filter (fun t : ZMod p => IsSquare (D.eval t))).card : ℝ) ≤
      s + p + 4 := by exact_mod_cast hint
  linarith

omit [Fact p.Prime] in
/-- The final inequality: `p ≤ 2b + 3√p` is false for `p = 4e + 1`, `e ≥ 4`. -/
theorem final_arith {e : ℕ} (hp : p = 4 * e + 1) (he : 4 ≤ e) (N : ℕ)
    (h : 2 * (N : ℝ) ≤ p + 4 + 3 * Real.sqrt p) (hN : p + 2 ≤ N + (e - e / 2)) : False := by
  obtain ⟨b, hb⟩ : ∃ b, b = e - e / 2 := ⟨_, rfl⟩
  rw [← hb] at hN
  have hb2 : 2 * b = e ∨ (2 * b = e + 1 ∧ 5 ≤ e) := by omega
  have hr : (0 : ℝ) ≤ Real.sqrt p := Real.sqrt_nonneg _
  have hr2 : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt (Nat.cast_nonneg p)
  have hpr : (p : ℝ) = 4 * e + 1 := by exact_mod_cast hp
  have hNr : (p : ℝ) + 2 ≤ N + b := by exact_mod_cast hN
  have he' : (4 : ℝ) ≤ e := by exact_mod_cast he
  rcases hb2 with hb2 | ⟨hb2, he5⟩
  · have hbr : 2 * (b : ℝ) = e := by exact_mod_cast hb2
    have h3 : 3 * (e : ℝ) + 1 ≤ 3 * Real.sqrt p := by linarith
    have h4 := mul_le_mul h3 h3 (by positivity) (by positivity)
    nlinarith [mul_nonneg (sub_nonneg.mpr he') (sub_nonneg.mpr he')]
  · have hbr : 2 * (b : ℝ) = e + 1 := by exact_mod_cast hb2
    have he5' : (5 : ℝ) ≤ e := by exact_mod_cast he5
    have h3 : 3 * (e : ℝ) ≤ 3 * Real.sqrt p := by linarith
    have h4 := mul_le_mul h3 h3 (by positivity) (by positivity)
    nlinarith [mul_nonneg (sub_nonneg.mpr he5') (sub_nonneg.mpr he5')]

end

/-- **Proposition 23, case II-a, `w = 2`**, from Lemma 8. -/
theorem propTwoIrrW_of_lemmaW (p e : ℕ) [Fact p.Prime] (hW : LemmaW p) : PropTwoIrrW p e := by
  intro hp he Γ hP _ Ψ hirr hdX hdeg hcount
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by norm_num) h'
    omega
  have hN := card_zeros_le hP.x_inj hdeg
  have hΔdeg := natDegree_disc_le hdX
  by_cases hΔ0 : disc Ψ = 0
  · exact disc_ne_sq h2 hirr hdeg 0 (by rw [hΔ0]; ring)
  obtain ⟨G, S, hGS, hS⟩ := exists_sq_mul_squarefree _ (disc Ψ) hΔ0 le_rfl
  by_cases hSu : IsUnit S
  · obtain ⟨c, hc, rfl⟩ := Polynomial.isUnit_iff.mp hSu
    by_cases hcs : IsSquare c
    · obtain ⟨d, rfl⟩ := hcs
      exact disc_ne_sq h2 hirr hdeg (G * C d) (by rw [hGS, C_mul]; ring)
    · have := nonsq_case c hcs G (disc Ψ) hΔ0 hGS hΔdeg
      omega
  · have hodd := exists_odd_root G S hS hSu (by rw [← hGS]; exact hΔ0)
    rw [← hGS] at hodd
    have hw := weil_count hW (by omega) (disc Ψ) hΔ0 hΔdeg hodd
    exact final_arith hp he _ hw (by omega)

end IrrW

end IndexK

#print axioms IndexK.IrrW.propTwoIrrW_of_lemmaW
