import IndexK.Weil.Defs

/-!
Newton's identities in the form needed for the L-function: if a sequence `A` with `A 0 = 1`,
vanishing from `d` on, satisfies `n A_n = ∑_{i+j=n} T_i A_j`, then `T_n = -∑ ω_i^n` for at most
`d - 1` complex numbers `ω_i` (the inverse roots of `∑ A_t X^t`).
-/

namespace IndexK
namespace Weil

namespace NewtonAux

open PowerSeries

/-- The Euler operator `X d/dX` on power series. -/
noncomputable def E (f : PowerSeries ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => (n : ℂ) * PowerSeries.coeff n f

/-- `∑_{n ≥ 1} u^n X^n`. -/
noncomputable def G (u : ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => if n = 0 then 0 else u ^ n

/-- `∑_{n ≥ 1} (∑_{w ∈ ω} w^n) X^n`. -/
noncomputable def PS (ω : Multiset ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => if n = 0 then 0 else (ω.map (fun w => w ^ n)).sum

theorem E_mul (f g : PowerSeries ℂ) : E (f * g) = E f * g + f * E g := by
  ext n
  simp only [E, coeff_mk, map_add, coeff_mul]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ij h
  have h' := Finset.HasAntidiagonal.mem_antidiagonal.mp h
  rw [← h']
  push_cast
  ring

theorem E_C_mul (c : ℂ) (f : PowerSeries ℂ) : E (C c * f) = C c * E f := by
  ext n
  simp only [E, coeff_mk, coeff_C_mul]
  ring

theorem E_one : E 1 = 0 := by
  ext n
  simp only [E, coeff_mk, coeff_one, map_zero]
  by_cases h : n = 0
  · subst h; simp
  · simp [h]

theorem E_X_sub_C (r : ℂ) : E (X - C r) = X := by
  ext n
  simp only [E, coeff_mk, map_sub, coeff_X, coeff_C]
  by_cases h0 : n = 0
  · subst h0; simp
  · by_cases h1 : n = 1
    · subst h1; simp
    · simp [h0, h1]

theorem PS_zero : PS 0 = 0 := by
  ext n
  simp [PS]

theorem PS_cons (u : ℂ) (ω : Multiset ℂ) : PS (u ::ₘ ω) = G u + PS ω := by
  ext n
  simp only [PS, G, coeff_mk, map_add]
  by_cases h : n = 0
  · simp [h]
  · simp [h]

theorem G_mul (r : ℂ) (hr : r ≠ 0) : G r⁻¹ * (C r - X) = X := by
  ext n
  rw [mul_sub, map_sub]
  cases n with
  | zero => simp [G]
  | succ n =>
    rw [coeff_succ_mul_X, coeff_mul_C]
    simp only [G, coeff_mk, coeff_X]
    have h2 : r⁻¹ ^ (n + 1) * r = r⁻¹ ^ n := by
      rw [pow_succ, mul_assoc, inv_mul_cancel₀ hr, mul_one]
    rw [show (if n + 1 = 0 then (0 : ℂ) else r⁻¹ ^ (n + 1)) = r⁻¹ ^ (n + 1) from by simp, h2]
    by_cases h : n = 0
    · subst h; simp
    · simp [h]

theorem E_prod (s : Multiset ℂ) (hs : ∀ r ∈ s, r ≠ 0) :
    E (s.map fun r => (X - C r : PowerSeries ℂ)).prod =
      -(PS (s.map fun r => r⁻¹)) * (s.map fun r => (X - C r : PowerSeries ℂ)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp [E_one, PS_zero]
  | cons r s ih =>
    have ih' := ih (fun x hx => hs x (Multiset.mem_cons_of_mem hx))
    have key := G_mul r (hs r (Multiset.mem_cons_self r s))
    simp only [Multiset.map_cons, Multiset.prod_cons]
    generalize (s.map fun r => (X - C r : PowerSeries ℂ)).prod = P at ih' ⊢
    rw [E_mul, E_X_sub_C, ih', PS_cons]
    linear_combination (-P) * key

end NewtonAux

open NewtonAux Polynomial in
theorem newton_roots (A T : ℕ → ℂ) (d : ℕ) (hA0 : A 0 = 1) (hAv : ∀ t, d ≤ t → A t = 0)
    (hT0 : T 0 = 0)
    (hrec : ∀ n : ℕ, (n : ℂ) * A n = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, T ij.1 * A ij.2) :
    ∃ ω : Multiset ℂ, ω.card + 1 ≤ d ∧
      ∀ n : ℕ, 1 ≤ n → T n = -(ω.map (fun w => w ^ n)).sum := by
  have hd : 1 ≤ d := by
    by_contra hcon
    have h0 := hAv 0 (by omega)
    rw [hA0] at h0
    exact one_ne_zero h0
  set L : ℂ[X] := ∑ t ∈ Finset.range d, Polynomial.C (A t) * Polynomial.X ^ t with hL
  have hcoeff : ∀ n, L.coeff n = A n := by
    intro n
    rw [hL, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · exact (hAv n (by simpa using h)).symm
  have hdeg : L.natDegree ≤ d - 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [hcoeff]
    exact hAv N (by omega)
  have hroot0 : ∀ r ∈ L.roots, r ≠ 0 := by
    intro r hr h0
    have h1 := (Polynomial.mem_roots'.mp hr).2
    rw [h0, Polynomial.IsRoot.def, ← Polynomial.coeff_zero_eq_eval_zero, hcoeff, hA0] at h1
    exact one_ne_zero h1
  have hcard : Multiset.card L.roots = L.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hfac := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
  have hfacP : (L : PowerSeries ℂ) = PowerSeries.C L.leadingCoeff *
      (L.roots.map fun r => (PowerSeries.X - PowerSeries.C r : PowerSeries ℂ)).prod := by
    have h2 := congrArg (Polynomial.coeToPowerSeries.ringHom (R := ℂ)) hfac
    simp only [map_mul, map_multiset_prod, Multiset.map_map,
      Polynomial.coeToPowerSeries.ringHom_apply, Function.comp_def,
      Polynomial.coe_C, Polynomial.coe_sub, Polynomial.coe_X] at h2
    exact h2.symm
  have hLp0 : (L : PowerSeries ℂ) ≠ 0 := by
    intro h
    have h1 := congrArg (PowerSeries.coeff 0) h
    rw [Polynomial.coeff_coe, hcoeff, hA0] at h1
    simp at h1
  have hE1 : E (L : PowerSeries ℂ) = PowerSeries.mk T * (L : PowerSeries ℂ) := by
    ext n
    simp only [E, PowerSeries.coeff_mk, PowerSeries.coeff_mul, Polynomial.coeff_coe, hcoeff]
    exact hrec n
  have hE2 : E (L : PowerSeries ℂ) = -(PS (L.roots.map fun r => r⁻¹)) * (L : PowerSeries ℂ) := by
    rw [hfacP, E_C_mul, E_prod _ hroot0]
    ring
  have hTS : PowerSeries.mk T = -(PS (L.roots.map fun r => r⁻¹)) :=
    mul_right_cancel₀ hLp0 (hE1.symm.trans hE2)
  refine ⟨L.roots.map fun r => r⁻¹, ?_, ?_⟩
  · rw [Multiset.card_map, hcard]
    omega
  · intro n hn
    have h1 := congrArg (PowerSeries.coeff n) hTS
    have hn0 : n ≠ 0 := by omega
    simpa [PS, hn0] using h1

end Weil
end IndexK
#print axioms IndexK.Weil.newton_roots
