/-
Theorem 3 of the paper, Stage 2, part 3: a projective plane of order `p` whose affine part
(with respect to a line `ℓ`) has coordinates in `F_p²` in which every line is given by a linear
equation is isomorphic to `PG(2, p)` (last sentence of §9).

`PG(2, p)` is Mathlib's `Configuration.ofField` model: points and lines are both
`ℙ (ZMod p) (Fin 3 → ZMod p)`, and a point is on a line iff the dot product is zero.
-/
import IndexK.Index4.Plane.Geom

open Polynomial Polynomial.Bivariate

open scoped Classical

namespace IndexK

namespace Plane

open Configuration

open scoped LinearAlgebra.Projectivization

/-- An injective map on lines together with a map on points preserving incidence, between two
finite projective planes of the same order, is an isomorphism. -/
theorem iso_of_injective {P L P' L' : Type*} [Membership P L] [ProjectivePlane P L] [Finite P]
    [Finite L] [Membership P' L'] [ProjectivePlane P' L'] [Finite P'] [Finite L']
    (ho : ProjectivePlane.order P L = ProjectivePlane.order P' L') (π : P → P') (Λ : L → L')
    (hΛ : Function.Injective Λ) (hinc : ∀ S m, S ∈ m → π S ∈ Λ m) :
    ∃ (π' : P ≃ P') (Λ' : L ≃ L'), ∀ S m, π' S ∈ Λ' m ↔ S ∈ m := by
  have rev : ∀ S m, π S ∈ Λ m → S ∈ m := by
    intro S m h
    let f : {l : L // S ∈ l} → {l' : L' // π S ∈ l'} := fun l => ⟨Λ l.1, hinc S l.1 l.2⟩
    have fi : Function.Injective f := fun a b hab =>
      Subtype.ext (hΛ (congrArg Subtype.val hab))
    have hcard : Nat.card {l' : L' // π S ∈ l'} ≤ Nat.card {l : L // S ∈ l} := by
      have h1 := ProjectivePlane.lineCount_eq L S
      have h2 := ProjectivePlane.lineCount_eq L' (π S)
      unfold lineCount at h1 h2
      rw [h1, h2]
      omega
    obtain ⟨⟨l, hl⟩, hfl⟩ := (fi.bijective_of_nat_card_le hcard).2 ⟨Λ m, h⟩
    have e : Λ l = Λ m := congrArg Subtype.val hfl
    rw [← hΛ e]
    exact hl
  have πi : Function.Injective π := by
    intro S S' h
    obtain ⟨l0, -⟩ := Nondegenerate.exists_line (L := L) S
    obtain ⟨l1, h1, -, -⟩ := exists_line_ne S l0 l0
    obtain ⟨l2, h2, h21, -⟩ := exists_line_ne S l1 l1
    have h1' : S' ∈ l1 := rev S' l1 (by rw [← h]; exact hinc S l1 h1)
    have h2' : S' ∈ l2 := rev S' l2 (by rw [← h]; exact hinc S l2 h2)
    exact pt_unique h21 h2 h1 h2' h1'
  have cP : Nat.card P' ≤ Nat.card P := by
    cases nonempty_fintype P
    cases nonempty_fintype P'
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ProjectivePlane.card_points P L,
      ProjectivePlane.card_points P' L', ho]
  have cL : Nat.card L' ≤ Nat.card L := by
    cases nonempty_fintype L
    cases nonempty_fintype L'
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ProjectivePlane.card_lines P L,
      ProjectivePlane.card_lines P' L', ho]
  exact ⟨Equiv.ofBijective π (πi.bijective_of_nat_card_le cP),
    Equiv.ofBijective Λ (hΛ.bijective_of_nat_card_le cL), fun S m => ⟨rev S m, hinc S m⟩⟩

/-- The order of `PG(2, p)` is `p`. -/
theorem order_pg (p : ℕ) [Fact p.Prime] :
    ProjectivePlane.order (ℙ (ZMod p) (Fin 3 → ZMod p)) (ℙ (ZMod p) (Fin 3 → ZMod p)) = p := by
  have h1 : Nat.card (ℙ (ZMod p) (Fin 3 → ZMod p)) =
      ∑ i ∈ Finset.range 3, Nat.card (ZMod p) ^ i :=
    Projectivization.card_of_finrank (k := ZMod p) (V := Fin 3 → ZMod p)
      (Module.finrank_fin_fun (ZMod p))
  rw [Nat.card_zmod] at h1
  cases nonempty_fintype (ℙ (ZMod p) (Fin 3 → ZMod p))
  have h2 := ProjectivePlane.card_points (ℙ (ZMod p) (Fin 3 → ZMod p))
    (ℙ (ZMod p) (Fin 3 → ZMod p))
  rw [Nat.card_eq_fintype_card, h2, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_zero] at h1
  simp only [pow_zero, pow_one, zero_add] at h1
  have key : ∀ a b : ℕ, a < b → a ^ 2 + a + 1 < b ^ 2 + b + 1 := fun a b h => by
    have h' := Nat.pow_lt_pow_left h (two_ne_zero)
    omega
  generalize ProjectivePlane.order (ℙ (ZMod p) (Fin 3 → ZMod p))
    (ℙ (ZMod p) (Fin 3 → ZMod p)) = o at h1
  rcases Nat.lt_trichotomy o p with h | h | h
  · have := key o p h; omega
  · exact h
  · have := key p o h; omega

theorem vec3_ne_zero {K : Type*} [Field K] {a b c : K} (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    ![a, b, c] ≠ 0 := by
  intro h0
  have h1 : a = 0 := congrFun h0 0
  have h2 : b = 0 := congrFun h0 1
  have h3 : c = 0 := congrFun h0 2
  tauto

theorem smul3 {K : Type*} [Field K] {r a b c a' b' c' : K}
    (h : r • ![a', b', c'] = ![a, b, c]) : r * a' = a ∧ r * b' = b ∧ r * c' = c :=
  ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩

theorem cramer {K : Type*} [Field K] (a b d a' b' d' : K) (h : a * b' - a' * b ≠ 0) :
    ∃ x y : K, a * x + b * y + d = 0 ∧ a' * x + b' * y + d' = 0 := by
  have hΔ : (a * b' - a' * b) * (a * b' - a' * b)⁻¹ = 1 := mul_inv_cancel₀ h
  refine ⟨(b * d' - b' * d) * (a * b' - a' * b)⁻¹, (a' * d - a * d') * (a * b' - a' * b)⁻¹,
    ?_, ?_⟩
  · linear_combination (-d) * hΔ
  · linear_combination (-d') * hΔ

/-- A projective plane of order `p` with coordinates `c : F_p² → P` on the points off a line
`ℓ`, in which every line other than `ℓ` is given by a linear equation, is isomorphic to
`PG(2, p)`. -/
theorem iso_of_coord {P L : Type*} [Membership P L] [ProjectivePlane P L] [Finite P] [Finite L]
    (p : ℕ) [Fact p.Prime] (hp : ProjectivePlane.order P L = p) (ℓ : L)
    (c : ZMod p × ZMod p → P) (haff : ∀ z, c z ∉ ℓ) (hsurj : ∀ Q, Q ∉ ℓ → ∃ z, c z = Q)
    (hline : ∀ m, m ≠ ℓ → ∃ a b d : ZMod p, (a ≠ 0 ∨ b ≠ 0) ∧
      ∀ x y, c (x, y) ∈ m ↔ a * x + b * y + d = 0) :
    ∃ (π : P ≃ ℙ (ZMod p) (Fin 3 → ZMod p)) (Λ : L ≃ ℙ (ZMod p) (Fin 3 → ZMod p)),
      ∀ S m, π S ∈ Λ m ↔ S ∈ m := by
  have hE : ∀ m : L, ∃ t : ZMod p × ZMod p × ZMod p, (m = ℓ → t = (0, 0, 1)) ∧
      (m ≠ ℓ → (t.1 ≠ 0 ∨ t.2.1 ≠ 0) ∧
        ∀ x y, c (x, y) ∈ m ↔ t.1 * x + t.2.1 * y + t.2.2 = 0) := by
    intro m
    by_cases hm : m = ℓ
    · exact ⟨(0, 0, 1), fun _ => rfl, fun h => absurd hm h⟩
    · obtain ⟨a, b, d, hab, h⟩ := hline m hm
      exact ⟨(a, b, d), fun h' => absurd h' hm, fun _ => ⟨hab, h⟩⟩
  choose E hEℓ hE using hE
  have hE0 : ∀ m, (E m).1 ≠ 0 ∨ (E m).2.1 ≠ 0 ∨ (E m).2.2 ≠ 0 := by
    intro m
    by_cases hm : m = ℓ
    · right; right
      rw [hEℓ m hm]
      exact one_ne_zero
    · rcases (hE m hm).1 with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
  have hU : ∀ S : P, ∃ t : ZMod p × ZMod p × ZMod p, (t.1 ≠ 0 ∨ t.2.1 ≠ 0 ∨ t.2.2 ≠ 0) ∧
      ∀ m, S ∈ m → t.1 * (E m).1 + t.2.1 * (E m).2.1 + t.2.2 * (E m).2.2 = 0 := by
    intro S
    by_cases hS : S ∈ ℓ
    · obtain ⟨m0, hSm0, hm0, -⟩ := exists_line_ne S ℓ ℓ
      refine ⟨((E m0).2.1, -(E m0).1, 0), ?_, ?_⟩
      · rcases (hE m0 hm0).1 with h | h
        · exact Or.inr (Or.inl (neg_ne_zero.2 h))
        · exact Or.inl h
      · intro m hSm
        show (E m0).2.1 * (E m).1 + -(E m0).1 * (E m).2.1 + 0 * (E m).2.2 = 0
        by_cases hm : m = ℓ
        · have e1 : (E m).1 = 0 := by rw [hEℓ m hm]
          have e2 : (E m).2.1 = 0 := by rw [hEℓ m hm]
          rw [e1, e2]; ring
        by_cases hmm : m = m0
        · rw [hmm]; ring
        by_contra hne
        have hΔ : (E m).1 * (E m0).2.1 - (E m0).1 * (E m).2.1 ≠ 0 := fun h =>
          hne (by linear_combination h)
        obtain ⟨x0, y0, e1, e2⟩ := cramer (E m).1 (E m).2.1 (E m).2.2 (E m0).1 (E m0).2.1
          (E m0).2.2 hΔ
        have h1 : c (x0, y0) ∈ m := ((hE m hm).2 x0 y0).2 e1
        have h2 : c (x0, y0) ∈ m0 := ((hE m0 hm0).2 x0 y0).2 e2
        have h3 : c (x0, y0) = S := pt_unique hmm h1 h2 hSm hSm0
        exact haff (x0, y0) (by rw [h3]; exact hS)
    · obtain ⟨⟨x, y⟩, hz⟩ := hsurj S hS
      refine ⟨(x, y, 1), Or.inr (Or.inr one_ne_zero), ?_⟩
      intro m hSm
      have hm : m ≠ ℓ := fun h => hS (by rw [← h]; exact hSm)
      have h1 := ((hE m hm).2 x y).1 (by rw [hz]; exact hSm)
      show x * (E m).1 + y * (E m).2.1 + 1 * (E m).2.2 = 0
      linear_combination h1
  choose U hU0 hUinc using hU
  let π0 : P → ℙ (ZMod p) (Fin 3 → ZMod p) := fun S =>
    Projectivization.mk (ZMod p) ![(U S).1, (U S).2.1, (U S).2.2] (vec3_ne_zero (hU0 S))
  let Λ0 : L → ℙ (ZMod p) (Fin 3 → ZMod p) := fun m =>
    Projectivization.mk (ZMod p) ![(E m).1, (E m).2.1, (E m).2.2] (vec3_ne_zero (hE0 m))
  have hinc : ∀ S m, S ∈ m → π0 S ∈ Λ0 m := by
    intro S m h
    show Projectivization.orthogonal
      (Projectivization.mk (ZMod p) ![(U S).1, (U S).2.1, (U S).2.2] (vec3_ne_zero (hU0 S)))
      (Projectivization.mk (ZMod p) ![(E m).1, (E m).2.1, (E m).2.2] (vec3_ne_zero (hE0 m)))
    rw [Projectivization.orthogonal_mk, Matrix.vec3_dotProduct']
    exact hUinc S m h
  have hΛ : Function.Injective Λ0 := by
    intro m m' h
    have h' := (Projectivization.mk_eq_mk_iff' (K := ZMod p) _ _ (vec3_ne_zero (hE0 m))
      (vec3_ne_zero (hE0 m'))).1 h
    obtain ⟨r, hr⟩ := h'
    obtain ⟨h1, h2, h3⟩ := smul3 hr
    by_cases hm : m = ℓ
    · by_cases hm' : m' = ℓ
      · rw [hm, hm']
      · exfalso
        have e1 : (E m).1 = 0 := by rw [hEℓ m hm]
        have e2 : (E m).2.1 = 0 := by rw [hEℓ m hm]
        have e3 : (E m).2.2 = 1 := by rw [hEℓ m hm]
        rw [e1] at h1
        rw [e2] at h2
        rw [e3] at h3
        have hr0 : r ≠ 0 := left_ne_zero_of_mul_eq_one h3
        rcases (hE m' hm').1 with h | h
        · exact h ((mul_eq_zero.1 h1).resolve_left hr0)
        · exact h ((mul_eq_zero.1 h2).resolve_left hr0)
    · by_cases hm' : m' = ℓ
      · exfalso
        have e1 : (E m').1 = 0 := by rw [hEℓ m' hm']
        have e2 : (E m').2.1 = 0 := by rw [hEℓ m' hm']
        rw [e1, mul_zero] at h1
        rw [e2, mul_zero] at h2
        rcases (hE m hm).1 with h | h
        · exact h h1.symm
        · exact h h2.symm
      · have hr0 : r ≠ 0 := by
          intro hr0
          rw [hr0, zero_mul] at h1 h2
          rcases (hE m hm).1 with h | h
          · exact h h1.symm
          · exact h h2.symm
        have key : ∀ Q, Q ∉ ℓ → Q ∈ m → Q ∈ m' := by
          intro Q hQ hQm
          obtain ⟨⟨x, y⟩, hz⟩ := hsurj Q hQ
          have hx := ((hE m hm).2 x y).1 (by rw [hz]; exact hQm)
          have hx' : r * ((E m').1 * x + (E m').2.1 * y + (E m').2.2) = 0 := by
            linear_combination hx + x * h1 + y * h2 + h3
          have hx'' := (mul_eq_zero.1 hx').resolve_left hr0
          rw [← hz]
          exact ((hE m' hm').2 x y).2 hx''
        obtain ⟨T, hTm, hTℓ⟩ := exists_point (P := P) hm
        obtain ⟨Q1, hQ1m, hQ1T, -⟩ := exists_point_ne m T T
        have hQ1 : Q1 ∉ ℓ := fun h => hQ1T (pt_unique hm hQ1m h hTm hTℓ)
        obtain ⟨Q2, hQ2m, hQ2T, hQ21⟩ := exists_point_ne m T Q1
        have hQ2 : Q2 ∉ ℓ := fun h => hQ2T (pt_unique hm hQ2m h hTm hTℓ)
        exact ln_unique hQ21 hQ2m hQ1m (key Q2 hQ2 hQ2m) (key Q1 hQ1 hQ1m)
  exact iso_of_injective (hp.trans (order_pg p).symm) π0 Λ0 hΛ hinc

end Plane

end IndexK
