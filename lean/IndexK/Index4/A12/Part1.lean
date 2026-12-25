/-
Lemma 21 (1), (2): auxiliary lemmas.
* `hLT_subset`: `h_S ≤ h_T` for `S ⊆ T`.
* `conic_count`: the counting argument of Lemma 21 (2).
-/
import IndexK.Index4.Defs

open Polynomial Polynomial.Bivariate

open scoped Classical

namespace IndexK

namespace A12

noncomputable section

variable {F : Type*} [Field F]

/-- Restriction of functions from `T` to a subset `S`. -/
def restr {S T : Finset (F × F)} (h : S ⊆ T) : (T → F) →ₗ[F] (S → F) where
  toFun f P := f ⟨P.1, h P.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem restr_comp {S T : Finset (F × F)} (h : S ⊆ T) :
    (restr h).comp (evalMap T) = evalMap S := rfl

theorem hLT_subset {S T : Finset (F × F)} (h : S ⊆ T) (A B : ℕ) : hLT S A B ≤ hLT T A B := by
  unfold hLT
  rw [← restr_comp h, Submodule.map_comp]
  exact Submodule.finrank_map_le _ _

/-- A quadratic with non-zero discriminant and one root has a second root. -/
theorem second_root {c2 c1 c0 y0 : F} (h2 : c2 ≠ 0) (h0 : c2 * y0 ^ 2 + c1 * y0 + c0 = 0)
    (hD : c1 ^ 2 - 4 * c2 * c0 ≠ 0) :
    c2 * (-c1 / c2 - y0) ^ 2 + c1 * (-c1 / c2 - y0) + c0 = 0 ∧ -c1 / c2 - y0 ≠ y0 := by
  have h : c2 * (-c1 / c2 - y0) = -c1 - c2 * y0 := by field_simp
  refine ⟨by linear_combination ((-c1 / c2 - y0) - y0) * h + h0, fun he => hD ?_⟩
  rw [he] at h
  linear_combination (2 * c2 * y0 + c1) * h - 4 * c2 * h0

theorem eval_deg2 {A : F[X]} (h : A.natDegree ≤ 2) (y : F) :
    A.eval y = A.coeff 2 * y ^ 2 + A.coeff 1 * y + A.coeff 0 := by
  rw [Polynomial.eval_eq_sum_range' (n := 3) (by omega)]
  simp [Finset.sum_range_succ]
  ring

/-- The discriminant in `y` of `A + xB` does not vanish identically. -/
theorem disc_ne {a0 a1 a2 b0 b1 b2 : F} (h2 : (2 : F) ≠ 0) (hab : a2 ≠ 0 ∨ b2 ≠ 0)
    (hcop : ∀ y : F, ¬ (a2 * y ^ 2 + a1 * y + a0 = 0 ∧ b2 * y ^ 2 + b1 * y + b0 = 0))
    (hα : b1 ^ 2 - 4 * b2 * b0 = 0) (hβ : 2 * a1 * b1 - 4 * (a2 * b0 + a0 * b2) = 0)
    (hγ : a1 ^ 2 - 4 * a2 * a0 = 0) : False := by
  have h4 : (4 : F) ≠ 0 := by
    have : (4 : F) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  by_cases hb : b2 = 0
  · have ha : a2 ≠ 0 := hab.resolve_right (not_not.2 hb)
    subst hb
    have hb1 : b1 = 0 := by
      have : b1 ^ 2 = 0 := by linear_combination hα
      exact pow_eq_zero_iff (two_ne_zero) |>.1 this
    subst hb1
    have hb0 : b0 = 0 := by
      have : 4 * a2 * b0 = 0 := by linear_combination -hβ
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h (mul_ne_zero h4 ha)
      · exact h
    subst hb0
    have hy : 2 * a2 * (-a1 / (2 * a2)) = -a1 := by field_simp
    refine hcop (-a1 / (2 * a2)) ⟨?_, by ring⟩
    have : 4 * a2 * (a2 * (-a1 / (2 * a2)) ^ 2 + a1 * (-a1 / (2 * a2)) + a0) = 0 := by
      linear_combination (2 * a2 * (-a1 / (2 * a2)) + a1) * hy - hγ
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (mul_ne_zero h4 ha)
    · exact h
  · have hy : 2 * b2 * (-b1 / (2 * b2)) = -b1 := by field_simp
    refine hcop (-b1 / (2 * b2)) ⟨?_, ?_⟩
    · have : 4 * b2 ^ 2 * (a2 * (-b1 / (2 * b2)) ^ 2 + a1 * (-b1 / (2 * b2)) + a0) = 0 := by
        linear_combination (a2 * (2 * b2 * (-b1 / (2 * b2)) - b1) + 2 * b2 * a1) * hy
          + a2 * hα - b2 * hβ
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h (mul_ne_zero h4 (pow_ne_zero 2 hb))
      · exact h
    · have : 4 * b2 * (b2 * (-b1 / (2 * b2)) ^ 2 + b1 * (-b1 / (2 * b2)) + b0) = 0 := by
        linear_combination (2 * b2 * (-b1 / (2 * b2)) + b1) * hy - hα
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h (mul_ne_zero h4 hb)
      · exact h

/-- A non-zero quadratic function has at most two zeros. -/
theorem quad_zeros {α β γ : F} (h2 : (2 : F) ≠ 0) (h : ¬ (α = 0 ∧ β = 0 ∧ γ = 0)) :
    ∃ Z : Finset F, Z.card ≤ 2 ∧ ∀ x : F, α * x ^ 2 + β * x + γ = 0 → x ∈ Z := by
  set D : F[X] := C α * X ^ 2 + C β * X + C γ with hD
  have hev : ∀ x : F, D.eval x = α * x ^ 2 + β * x + γ := by intro x; simp [hD]
  have hD0 : D ≠ 0 := by
    intro h0
    apply h
    have e0 := hev 0
    have e1 := hev 1
    have e2 := hev (-1)
    rw [h0, eval_zero] at e0 e1 e2
    have hγ : γ = 0 := by linear_combination -e0
    have hβ : β = 0 := by
      have : 2 * β = 0 := by linear_combination e2 - e1
      exact (mul_eq_zero.1 this).resolve_left h2
    exact ⟨by linear_combination -e1 - hβ - hγ, hβ, hγ⟩
  refine ⟨D.roots.toFinset, ?_, ?_⟩
  · exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' D).trans
      natDegree_quadratic_le)
  · intro x hx
    rw [Multiset.mem_toFinset, mem_roots hD0, IsRoot.def, hev, hx]

/-- The counting argument of Lemma 21 (2). -/
theorem conic_count [Fintype F] (h2 : (2 : F) ≠ 0) (A B : F[X]) (hP : Prim A B 2)
    (S : Finset (F × F)) (hx : XInj S)
    (hS : ∀ P ∈ S, A.eval P.2 + P.1 * B.eval P.2 = 0) :
    2 * S.card ≤ Fintype.card F + 3 := by
  obtain ⟨hB0, hcop, hmax⟩ := hP
  have hdA : A.natDegree ≤ 2 := hmax ▸ le_max_left _ _
  have hdB : B.natDegree ≤ 2 := hmax ▸ le_max_right _ _
  have hA := eval_deg2 hdA
  have hB := eval_deg2 hdB
  set a0 := A.coeff 0
  set a1 := A.coeff 1
  set a2 := A.coeff 2
  set b0 := B.coeff 0
  set b1 := B.coeff 1
  set b2 := B.coeff 2
  have hab : a2 ≠ 0 ∨ b2 ≠ 0 := by
    rcases max_choice A.natDegree B.natDegree with h | h
    · left
      have hd : A.natDegree = 2 := by rw [← h, hmax]
      have hne : A ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (n := 1) (by omega)
      have := Polynomial.leadingCoeff_ne_zero.2 hne
      rwa [Polynomial.leadingCoeff, hd] at this
    · right
      have hd : B.natDegree = 2 := by rw [← h, hmax]
      have := Polynomial.leadingCoeff_ne_zero.2 hB0
      rwa [Polynomial.leadingCoeff, hd] at this
  have hcop' : ∀ y : F, ¬ (A.eval y = 0 ∧ B.eval y = 0) := by
    rintro y ⟨hy1, hy2⟩
    obtain ⟨u, w, huw⟩ := hcop
    have := congrArg (Polynomial.eval y) huw
    simp [hy1, hy2] at this
  -- the `x`-coordinate of a point of the curve is determined by `y`
  have hkey : ∀ x x' y : F, A.eval y + x * B.eval y = 0 → A.eval y + x' * B.eval y = 0 →
      x = x' := by
    intro x x' y h1 h3
    have hBy : B.eval y ≠ 0 := by
      intro hBy
      rw [hBy, mul_zero, add_zero] at h1
      exact hcop' y ⟨h1, hBy⟩
    have : (x - x') * B.eval y = 0 := by linear_combination h1 - h3
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hBy)
  have hsnd : Set.InjOn Prod.snd (S : Set (F × F)) := by
    intro P hPS Q hQS hPQ
    have h1 := hS P hPS
    have h3 := hS Q hQS
    rw [← hPQ] at h3
    exact hx P hPS Q hQS (hkey _ _ _ h1 h3)
  have hfst : Set.InjOn Prod.fst (S : Set (F × F)) := fun P hPS Q hQS hPQ => hx P hPS Q hQS hPQ
  -- the discriminant
  obtain ⟨Z, hZc, hZ⟩ := quad_zeros (α := b1 ^ 2 - 4 * b2 * b0)
    (β := 2 * a1 * b1 - 4 * (a2 * b0 + a0 * b2)) (γ := a1 ^ 2 - 4 * a2 * a0) h2
    (fun ⟨h1, h3, h4⟩ => disc_ne h2 hab (fun y hy => hcop' y (by rw [hA, hB]; exact hy)) h1 h3 h4)
  let good : F × F → Prop := fun P =>
    a2 + P.1 * b2 ≠ 0 ∧ (a1 + P.1 * b1) ^ 2 - 4 * (a2 + P.1 * b2) * (a0 + P.1 * b0) ≠ 0
  let g : F × F → F := fun P => -(a1 + P.1 * b1) / (a2 + P.1 * b2) - P.2
  have hbad : (S.filter (fun P => ¬ good P)).card ≤ 3 := by
    rw [← Finset.card_image_of_injOn (f := Prod.fst)
      (hfst.mono (by intro P hP; exact (Finset.mem_filter.1 hP).1))]
    refine (Finset.card_le_card (t := insert (-a2 / b2) Z) ?_).trans
      ((Finset.card_insert_le _ _).trans (by omega))
    intro x hxm
    obtain ⟨P, hPm, rfl⟩ := Finset.mem_image.1 hxm
    have hng := (Finset.mem_filter.1 hPm).2
    rw [Finset.mem_insert]
    by_cases hc : a2 + P.1 * b2 = 0
    · left
      have hb2 : b2 ≠ 0 := by
        intro hb
        rw [hb, mul_zero, add_zero] at hc
        exact hab.elim (fun h => h hc) (fun h => h hb)
      field_simp
      linear_combination hc
    · right
      apply hZ
      have : ¬ ((a1 + P.1 * b1) ^ 2 - 4 * (a2 + P.1 * b2) * (a0 + P.1 * b0) ≠ 0) :=
        fun h => hng ⟨hc, h⟩
      have h0 := not_not.1 this
      linear_combination h0
  -- the second root at a good point
  have hsec : ∀ P ∈ S, good P →
      A.eval (g P) + P.1 * B.eval (g P) = 0 ∧ g P ≠ P.2 := by
    intro P hPS hg
    have h0 : (a2 + P.1 * b2) * P.2 ^ 2 + (a1 + P.1 * b1) * P.2 + (a0 + P.1 * b0) = 0 := by
      have := hS P hPS
      rw [hA, hB] at this
      linear_combination this
    obtain ⟨h1, h3⟩ := second_root hg.1 h0 (by
      have := hg.2
      intro h; apply this; linear_combination h)
    refine ⟨?_, h3⟩
    rw [hA, hB]
    linear_combination h1
  have hginj : Set.InjOn g (S.filter good : Set (F × F)) := by
    intro P hP Q hQ hPQ
    have hP' := Finset.mem_filter.1 hP
    have hQ' := Finset.mem_filter.1 hQ
    have h1 := (hsec P hP'.1 hP'.2).1
    have h3 := (hsec Q hQ'.1 hQ'.2).1
    rw [← hPQ] at h3
    exact hx P hP'.1 Q hQ'.1 (hkey _ _ _ h1 h3)
  have hdisj : Disjoint ((S.filter good).image g) (S.image Prod.snd) := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hy1
    obtain ⟨Q, hQ, hQy⟩ := Finset.mem_image.1 hy2
    have hP' := Finset.mem_filter.1 hP
    obtain ⟨h1, h3⟩ := hsec P hP'.1 hP'.2
    have h4 := hS Q hQ
    rw [hQy] at h4
    have hPQ : P = Q := hx P hP'.1 Q hQ (hkey _ _ _ h1 h4)
    rw [← hPQ] at hQy
    exact h3 hQy.symm
  have hcard : ((S.filter good).image g ∪ S.image Prod.snd).card ≤ Fintype.card F :=
    Finset.card_le_univ _
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hginj,
    Finset.card_image_of_injOn hsnd] at hcard
  have hsum := Finset.card_filter_add_card_filter_not (s := S) good
  omega

end

end A12

end IndexK
