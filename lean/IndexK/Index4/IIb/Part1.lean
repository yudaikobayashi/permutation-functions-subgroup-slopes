/-
Case II-b of Proposition 23: algebraic part.  A reducible polynomial `Ψ` of `x`-degree 2 without
non-constant factors in `F[x]` or `F[y]` is a product of two primitive polynomials of bidegree
`(1, v_i)`, `v_i ≥ 1`.
-/
import IndexK.Index4.Defs
import IndexK.Struct.Part2

open Polynomial Polynomial.Bivariate

open scoped Classical

namespace IndexK
namespace IIb

noncomputable section

variable {F : Type*} [Field F]

theorem coeff_phi (A B : F[X]) (j : ℕ) :
    (phi A B).coeff j = C (A.coeff j) + X * C (B.coeff j) := by
  rw [phi, coeff_add, coeff_map, coeff_C_mul, coeff_map]

theorem lin_eq_zero {a b : F} (h : (C a + X * C b : F[X]) = 0) : a = 0 ∧ b = 0 := by
  have h0 := congrArg (fun q : F[X] => q.coeff 0) h
  have h1 := congrArg (fun q : F[X] => q.coeff 1) h
  simp only [coeff_add, coeff_C_zero, coeff_X_mul_zero, add_zero, coeff_zero] at h0
  have h1' : (C a + X * C b : F[X]).coeff (0 + 1) = 0 := by simpa using h1
  rw [coeff_add, coeff_X_mul, coeff_C_zero, coeff_C_succ, zero_add] at h1'
  exact ⟨h0, h1'⟩

theorem natDegree_phi_le (A B : F[X]) :
    (phi A B).natDegree ≤ max A.natDegree B.natDegree := by
  rw [phi]
  refine (natDegree_add_le _ _).trans (max_le_max natDegree_map_le ?_)
  exact (natDegree_C_mul_le _ _).trans natDegree_map_le

theorem natDegree_phi (A B : F[X]) :
    (phi A B).natDegree = max A.natDegree B.natDegree := by
  refine le_antisymm (natDegree_phi_le A B) (max_le ?_ ?_)
  · by_cases hA : A = 0
    · rw [hA, natDegree_zero]; exact Nat.zero_le _
    · refine le_natDegree_of_ne_zero ?_
      rw [coeff_phi]
      intro h
      exact hA (leadingCoeff_eq_zero.1 (lin_eq_zero h).1)
  · by_cases hB : B = 0
    · rw [hB, natDegree_zero]; exact Nat.zero_le _
    · refine le_natDegree_of_ne_zero ?_
      rw [coeff_phi]
      intro h
      exact hB (leadingCoeff_eq_zero.1 (lin_eq_zero h).2)

theorem swap_phi (A B : F[X]) : swap (phi A B) = C A + X * C B := by
  rw [phi, map_add, map_mul, swap_map_C, swap_map_C, swap_X]

theorem degX_phi_le (A B : F[X]) : degX (phi A B) ≤ 1 := by
  rw [degX, swap_phi]
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  · rw [natDegree_C]; exact Nat.zero_le _
  · refine natDegree_mul_le.trans ?_
    rw [natDegree_C, natDegree_X]

/-- `Φ · Pol_{A₀-1,B₀-1} ⊆ Pol_{A₀, B₀+v-1}` for `Φ = A + x B` with `deg A, deg B ≤ v`. -/
theorem phi_mul_mem {A B : F[X]} {v A₀ B₀ A₁ B₁ : ℕ} (hv : max A.natDegree B.natDegree ≤ v)
    (hA : A₀ + 1 ≤ A₁) (hB : B₀ + v ≤ B₁) {Q : F[X][Y]} (hQ : Q ∈ PolLT F A₀ B₀) :
    phi A B * Q ∈ PolLT F A₁ B₁ := by
  by_cases h1 : phi A B = 0
  · rw [h1, zero_mul]; exact Submodule.zero_mem _
  by_cases h2 : Q = 0
  · rw [h2, mul_zero]; exact Submodule.zero_mem _
  have hQ' := (St.mem_PolLT' h2).1 hQ
  rw [St.mem_PolLT' (mul_ne_zero h1 h2), natDegree_mul h1 h2, St.degX_mul h1 h2]
  have h3 := natDegree_phi_le A B
  have h4 := degX_phi_le A B
  omega

theorem exists_phi_of_degX_one (Φ : F[X][Y]) (h : degX Φ = 1) :
    ∃ A B : F[X], B ≠ 0 ∧ Φ = phi A B := by
  have h1 : (swap Φ).natDegree = 1 := h
  refine ⟨(swap Φ).coeff 0, (swap Φ).coeff 1, ?_, ?_⟩
  · intro h0
    have : (swap Φ).leadingCoeff = 0 := by rw [leadingCoeff, h1, h0]
    rw [leadingCoeff_eq_zero] at this
    rw [this, natDegree_zero] at h1
    exact zero_ne_one h1
  · have h2 := eq_X_add_C_of_natDegree_le_one (le_of_eq h1)
    have h3 := congrArg swap h2
    rw [swap_swap_apply, map_add, map_mul, swap_C, swap_C, swap_Y] at h3
    refine h3.trans ?_
    rw [phi]
    ring

theorem swap_dvd {P Q : F[X][Y]} (h : P ∣ Q) : swap P ∣ swap Q := by
  obtain ⟨R, hR⟩ := h
  exact ⟨swap R, by rw [hR, map_mul]⟩

theorem map_C_dvd_phi (g A' B' : F[X]) : g.map C ∣ phi (g * A') (g * B') :=
  ⟨phi A' B', by rw [phi, phi, Polynomial.map_mul, Polynomial.map_mul]; ring⟩

/-- A factor of `Ψ` which is not a unit has positive degree in `y` and in `x`. -/
theorem factor_deg {Ψ Φ : F[X][Y]} (hp : Ψ.IsPrimitive) (hsp : (swap Ψ).IsPrimitive)
    (hd : Φ ∣ Ψ) (hu : ¬ IsUnit Φ) : Φ.natDegree ≠ 0 ∧ degX Φ ≠ 0 := by
  constructor
  · intro h0
    have h1 := eq_C_of_natDegree_eq_zero h0
    rw [h1] at hd hu
    exact hu ((hp _ hd).map C)
  · intro h0
    have h1 : swap Φ = C ((swap Φ).coeff 0) := eq_C_of_natDegree_eq_zero h0
    have h2 : swap Φ ∣ swap Ψ := swap_dvd hd
    rw [h1] at h2
    have h3 : IsUnit (swap Φ) := by rw [h1]; exact (hsp _ h2).map C
    have h4 := h3.map swap
    rw [swap_swap_apply] at h4
    exact hu h4

theorem prim_of_dvd {Ψ : F[X][Y]} (hsp : (swap Ψ).IsPrimitive) {A B : F[X]} (hB : B ≠ 0)
    (hd : phi A B ∣ Ψ) : Prim A B (phi A B).natDegree := by
  refine ⟨hB, ?_, (natDegree_phi A B).symm⟩
  rw [← EuclideanDomain.gcd_isUnit_iff]
  obtain ⟨A', hA'⟩ := EuclideanDomain.gcd_dvd_left A B
  obtain ⟨B', hB'⟩ := EuclideanDomain.gcd_dvd_right A B
  have h1 : (EuclideanDomain.gcd A B).map C ∣ phi A B := by
    have := map_C_dvd_phi (EuclideanDomain.gcd A B) A' B'
    rwa [← hA', ← hB'] at this
  have h2 := swap_dvd (h1.trans hd)
  rw [swap_map_C] at h2
  exact hsp _ h2

/-- The factorization used in case II-b. -/
theorem factor {Ψ : F[X][Y]} (hirr : ¬ Irreducible Ψ) (hdx : degX Ψ = 2)
    (hw : 1 ≤ Ψ.natDegree) (hp : Ψ.IsPrimitive) (hsp : (swap Ψ).IsPrimitive) :
    ∃ (A₁ B₁ A₂ B₂ : F[X]) (v₁ v₂ : ℕ), Prim A₁ B₁ v₁ ∧ Prim A₂ B₂ v₂ ∧ 1 ≤ v₁ ∧ 1 ≤ v₂ ∧
      v₁ + v₂ = Ψ.natDegree ∧ Ψ = phi A₁ B₁ * phi A₂ B₂ := by
  have hu : ¬ IsUnit Ψ := fun h => by
    have := natDegree_eq_zero_of_isUnit h
    omega
  rcases irreducible_or_factor hu with h | ⟨Φ₁, Φ₂, hu1, hu2, hΨ⟩
  · exact absurd h hirr
  have hΨ0 : Ψ ≠ 0 := fun h => by rw [h, natDegree_zero] at hw; omega
  have h10 : Φ₁ ≠ 0 := fun h => hΨ0 (by rw [hΨ, h, zero_mul])
  have h20 : Φ₂ ≠ 0 := fun h => hΨ0 (by rw [hΨ, h, mul_zero])
  have hd1 : Φ₁ ∣ Ψ := ⟨Φ₂, hΨ⟩
  have hd2 : Φ₂ ∣ Ψ := ⟨Φ₁, by rw [hΨ, mul_comm]⟩
  have f1 := factor_deg hp hsp hd1 hu1
  have f2 := factor_deg hp hsp hd2 hu2
  have hx : degX Φ₁ + degX Φ₂ = 2 := by rw [← St.degX_mul h10 h20, ← hΨ, hdx]
  have hy : Φ₁.natDegree + Φ₂.natDegree = Ψ.natDegree := by rw [hΨ, natDegree_mul h10 h20]
  obtain ⟨A₁, B₁, hB1, e1⟩ := exists_phi_of_degX_one Φ₁ (by omega)
  obtain ⟨A₂, B₂, hB2, e2⟩ := exists_phi_of_degX_one Φ₂ (by omega)
  rw [e1] at hd1 f1 hy
  rw [e2] at hd2 f2 hy
  refine ⟨A₁, B₁, A₂, B₂, _, _, prim_of_dvd hsp hB1 hd1, prim_of_dvd hsp hB2 hd2, ?_, ?_, hy, ?_⟩
  · omega
  · omega
  · rw [hΨ, e1, e2]

end

end IIb
end IndexK
