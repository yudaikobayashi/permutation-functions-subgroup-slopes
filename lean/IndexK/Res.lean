/-
Lemma 7 (resultant bound) of the paper: `lemmaRes : LemmaRes F`.
-/
import IndexK.Defs

open Polynomial Polynomial.Bivariate

open scoped Classical

namespace IndexK
namespace ResP

variable {F : Type*} [Field F]

/-- Coefficients of the swapped polynomial. -/
lemma coeff_coeff_swap' (Q : F[X][Y]) (i j : ℕ) :
    ((Bivariate.swap Q).coeff i).coeff j = (Q.coeff j).coeff i := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, coeff_add, hp, hq]
  | monomial n a =>
    induction a using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, coeff_add, hp, hq]
    | monomial m r =>
      rw [Bivariate.swap_monomial_monomial]
      by_cases h1 : m = i <;> by_cases h2 : n = j <;> simp [coeff_monomial, h1, h2]

/-- Every `y`-coefficient has `x`-degree at most `degX`. -/
lemma natDegree_coeff_le_degX (Q : F[X][Y]) (j : ℕ) : (Q.coeff j).natDegree ≤ degX Q := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [← coeff_coeff_swap',
    coeff_eq_zero_of_natDegree_lt (show (Bivariate.swap Q).natDegree < N from hN), coeff_zero]

lemma natDegree_sylvester_entry (G H : F[X][Y]) (m n : ℕ) (i j : Fin (m + n)) :
    (sylvester G H m n i j).natDegree ≤
      Fin.addCases (fun _ : Fin m => degX H) (fun _ : Fin n => degX G) j := by
  induction j using Fin.addCases with
  | left j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
    split_ifs
    · exact natDegree_coeff_le_degX _ _
    · simp
  | right j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
    split_ifs
    · exact natDegree_coeff_le_degX _ _
    · simp

/-- Degree bound for the resultant with respect to `y`. -/
lemma natDegree_resultant_le (G H : F[X][Y]) (m n : ℕ) :
    (resultant G H m n).natDegree ≤ degX G * n + degX H * m := by
  rw [resultant, Matrix.det_apply]
  refine natDegree_sum_le_of_forall_le _ _ (fun σ _ => ?_)
  have h1 : (∏ i, sylvester G H m n (σ i) i).natDegree ≤ degX G * n + degX H * m := by
    refine (natDegree_prod_le _ _).trans ?_
    refine (Finset.sum_le_sum (fun i _ => natDegree_sylvester_entry G H m n (σ i) i)).trans ?_
    rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    exact le_of_eq (by ring)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h]
  · simpa using h1
  · simpa using h1

/-- Gauss's lemma in the form needed: coprime in `F[x][y]` implies coprime in `F(x)[y]`. -/
lemma isCoprime_map_of_isRelPrime {G H : F[X][Y]} (h : IsRelPrime G H) :
    IsCoprime (G.map (algebraMap F[X] (RatFunc F))) (H.map (algebraMap F[X] (RatFunc F))) := by
  have hφ : Function.Injective (algebraMap F[X] (RatFunc F)) := RatFunc.algebraMap_injective F
  rw [← isRelPrime_iff_isCoprime]
  intro D hDG hDH
  have hD0 : D ≠ 0 := by
    rintro rfl
    rw [zero_dvd_iff] at hDG hDH
    have hG : G = 0 := (Polynomial.map_eq_zero_iff hφ).1 hDG
    have hH : H = 0 := (Polynomial.map_eq_zero_iff hφ).1 hDH
    subst hG hH
    exact not_isUnit_zero (h (dvd_refl 0) (dvd_refl 0))
  obtain ⟨b, hb, hspec⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors F[X]) D
  have hb0 : algebraMap F[X] (RatFunc F) b ≠ 0 :=
    (map_ne_zero_iff _ hφ).2 (nonZeroDivisors.ne_zero hb)
  rw [← algebraMap_smul (RatFunc F) b D, smul_eq_C_mul] at hspec
  generalize IsLocalization.integerNormalization (nonZeroDivisors F[X]) D = D0 at hspec
  have hD00 : D0 ≠ 0 := by
    rintro rfl
    rw [Polynomial.map_zero] at hspec
    exact mul_ne_zero (C_ne_zero.2 hb0) hD0 hspec.symm
  have hc0 : algebraMap F[X] (RatFunc F) D0.content ≠ 0 :=
    (map_ne_zero_iff _ hφ).2 (content_eq_zero_iff.not.2 hD00)
  have hub : IsUnit (C (algebraMap F[X] (RatFunc F) b)) := isUnit_C.2 (isUnit_iff_ne_zero.2 hb0)
  have huc : IsUnit (C (algebraMap F[X] (RatFunc F) D0.content)) :=
    isUnit_C.2 (isUnit_iff_ne_zero.2 hc0)
  have hkey : C (algebraMap F[X] (RatFunc F) D0.content) *
      D0.primPart.map (algebraMap F[X] (RatFunc F)) =
      C (algebraMap F[X] (RatFunc F) b) * D := by
    rw [← hspec, ← Polynomial.map_C, ← Polynomial.map_mul, ← eq_C_content_mul_primPart]
  have hdvd : ∀ Q : F[X][Y], D ∣ Q.map (algebraMap F[X] (RatFunc F)) → D0.primPart ∣ Q := by
    intro Q hQ
    refine (isPrimitive_primPart D0).dvd_of_fraction_map_dvd_fraction_map
      (K := RatFunc F) ?_
    have h1 : D0.primPart.map (algebraMap F[X] (RatFunc F)) ∣
        C (algebraMap F[X] (RatFunc F) b) * Q.map (algebraMap F[X] (RatFunc F)) :=
      (Dvd.intro_left _ hkey).trans (mul_dvd_mul_left _ hQ)
    exact hub.dvd_mul_left.1 h1
  have hu1 : IsUnit D0.primPart := h (hdvd G hDG) (hdvd H hDH)
  have hu2 : IsUnit (D0.primPart.map (algebraMap F[X] (RatFunc F))) :=
    hu1.map (mapRingHom (algebraMap F[X] (RatFunc F)))
  have hu3 : IsUnit (C (algebraMap F[X] (RatFunc F) b) * D) := hkey ▸ huc.mul hu2
  exact isUnit_of_mul_isUnit_right hu3

/-- Lemma 7 (resultant bound). -/
theorem lemmaRes (F : Type*) [Field F] : LemmaRes F := by
  intro G H hGH S hS hz
  have hφ : Function.Injective (algebraMap F[X] (RatFunc F)) := RatFunc.algebraMap_injective F
  have hr0 : resultant G H ≠ 0 := by
    intro h0
    have h1 : resultant (G.map (algebraMap F[X] (RatFunc F)))
        (H.map (algebraMap F[X] (RatFunc F))) = 0 := by
      rw [natDegree_map_eq_of_injective hφ, natDegree_map_eq_of_injective hφ, resultant_map_map,
        h0, map_zero]
    exact (resultant_eq_zero_iff.1 h1).2 (isCoprime_map_of_isRelPrime hGH)
  by_cases hmn : G.natDegree = 0 ∧ H.natDegree = 0
  · obtain ⟨hm, hn⟩ := hmn
    rcases S.eq_empty_or_nonempty with rfl | ⟨P, hP⟩
    · simp
    exfalso
    obtain ⟨h3, h4⟩ := hz P hP
    rw [eq_C_of_natDegree_eq_zero hm, evalEval_C] at h3
    rw [eq_C_of_natDegree_eq_zero hn, evalEval_C] at h4
    rw [eq_C_of_natDegree_eq_zero hm, eq_C_of_natDegree_eq_zero hn] at hGH
    have h2 : IsRelPrime (G.coeff 0) (H.coeff 0) :=
      IsRelPrime.of_map (C : F[X] →+* F[X][Y]) hGH
    obtain ⟨u, v, huv⟩ := h2.isCoprime
    have h5 := congrArg (eval P.1) huv
    simp [eval_add, eval_mul, h3, h4] at h5
  · have hmn' : G.natDegree ≠ 0 ∨ H.natDegree ≠ 0 := by tauto
    obtain ⟨p, q, -, -, hpq⟩ := exists_mul_add_mul_eq_C_resultant (f := G) (g := H)
      (m := G.natDegree) (n := H.natDegree) le_rfl le_rfl hmn'
    have hroot : ∀ P ∈ S, (resultant G H).IsRoot P.1 := by
      intro P hP
      obtain ⟨h3, h4⟩ := hz P hP
      have h5 := congrArg (evalEval P.1 P.2) hpq
      rw [evalEval_add, evalEval_mul, evalEval_mul, h3, h4, evalEval_C] at h5
      simpa using h5.symm
    calc S.card = (S.image Prod.fst).card :=
          (Finset.card_image_of_injOn (fun P hP Q hQ hPQ => hS P hP Q hQ hPQ)).symm
      _ ≤ (resultant G H).roots.toFinset.card := Finset.card_le_card (by
          intro x hx
          obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hx
          rw [Multiset.mem_toFinset, mem_roots hr0]
          exact hroot P hP)
      _ ≤ Multiset.card (resultant G H).roots := Multiset.toFinset_card_le _
      _ ≤ (resultant G H).natDegree := card_roots' _
      _ ≤ _ := natDegree_resultant_le G H _ _

end ResP
end IndexK

#print axioms IndexK.ResP.lemmaRes
