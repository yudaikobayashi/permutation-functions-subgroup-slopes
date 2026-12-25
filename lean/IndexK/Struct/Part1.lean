/-
Lemma 14 of the paper (binary forms), in dehomogenised form.
-/
import IndexK.Defs

open Polynomial Polynomial.Bivariate

open scoped Classical

namespace IndexK
namespace St

noncomputable section

section Binary

variable {K : Type*} [Field K]

/-- Multiplication by a fixed polynomial, as a `K`-linear map. -/
def mulL (Θ : K[X]) : K[X] →ₗ[K] K[X] := LinearMap.mulLeft K Θ

@[simp] lemma mulL_apply (Θ P : K[X]) : mulL Θ P = Θ * P := rfl

lemma mulL_injective {Θ : K[X]} (h : Θ ≠ 0) : Function.Injective (mulL Θ) :=
  fun _ _ hab => mul_left_cancel₀ h hab

lemma finrank_map_mulL {Θ : K[X]} (h : Θ ≠ 0) (V : Submodule K K[X]) :
    Module.finrank K (V.map (mulL Θ)) = Module.finrank K V :=
  (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective (mulL Θ) (mulL_injective h) V)).symm

instance degreeLT_finite (n : ℕ) : FiniteDimensional K (degreeLT K n) :=
  Module.Finite.equiv (degreeLTEquiv K n).symm

lemma finrank_degreeLT (n : ℕ) : Module.finrank K (degreeLT K n) = n := by
  rw [(degreeLTEquiv K n).finrank_eq, Module.finrank_fin_fun]

lemma degreeLT_zero_eq : degreeLT K 0 = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  have h := (degree_lt_iff_coeff_zero x 0).mp (mem_degreeLT.mp hx)
  rw [Submodule.mem_bot]
  ext m
  simpa using h m (Nat.zero_le m)

lemma finrank_pos_of_ne_bot {M : Type*} [AddCommGroup M] [Module K M] {V : Submodule K M}
    [FiniteDimensional K V] (h : V ≠ ⊥) : 0 < Module.finrank K V := by
  rcases Nat.eq_zero_or_pos (Module.finrank K V) with h0 | h0
  · exact absurd (Submodule.finrank_eq_zero.mp h0) h
  · exact h0

lemma map_degreeLT_le {Θ : K[X]} {V : Submodule K K[X]} (n : ℕ)
    (h : ∀ i < n, Θ * X ^ i ∈ V) : (degreeLT K n).map (mulL Θ) ≤ V := by
  rw [degreeLT_eq_span_X_pow, Submodule.map_span_le]
  intro P hP
  simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hP
  obtain ⟨i, hi, rfl⟩ := hP
  exact h i hi

/-- Lemma 14 (dehomogenised). -/
theorem binary (d : ℕ) : ∀ V : Submodule K K[X], V ≤ degreeLT K d → V ≠ ⊥ →
    Module.finrank K V + 1 ≤ Module.finrank K ↥(V ⊔ V.map (mulL X)) ∧
    (Module.finrank K ↥(V ⊔ V.map (mulL X)) = Module.finrank K V + 1 →
      ∃ Θ : K[X], Θ ≠ 0 ∧ V = (degreeLT K (Module.finrank K V)).map (mulL Θ)) := by
  induction d with
  | zero =>
    intro V hV hne
    rw [degreeLT_zero_eq] at hV
    exact absurd (le_bot_iff.mp hV) hne
  | succ d ih =>
    intro V hV hne
    haveI : FiniteDimensional K V := Submodule.finiteDimensional_of_le hV
    obtain ⟨V', hV'def⟩ : ∃ V' : Submodule K K[X], V' = V ⊓ V.comap (mulL X) := ⟨_, rfl⟩
    have hmem : ∀ x, x ∈ V' ↔ x ∈ V ∧ X * x ∈ V := by
      intro x
      rw [hV'def]
      exact Submodule.mem_inf
    have hV'V : V' ≤ V := fun x hx => ((hmem x).mp hx).1
    have hXV' : V'.map (mulL X) ≤ V := by
      rintro _ ⟨x, hx, rfl⟩
      exact ((hmem x).mp hx).2
    have hV'd : V' ≤ degreeLT K d := by
      intro x hx
      have h1 : (X * x).degree < ((d + 1 : ℕ) : WithBot ℕ) :=
        mem_degreeLT.mp (hV ((hmem x).mp hx).2)
      rw [mem_degreeLT, degree_lt_iff_coeff_zero]
      intro m hm
      have h2 := (degree_lt_iff_coeff_zero _ _).mp h1 (m + 1) (by omega)
      rwa [coeff_X_mul] at h2
    have hinf : V ⊓ V.map (mulL X) = V'.map (mulL X) := by
      ext y
      constructor
      · rintro ⟨hy, x, hx, rfl⟩
        exact ⟨x, (hmem x).mpr ⟨hx, hy⟩, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨((hmem x).mp hx).2, x, ((hmem x).mp hx).1, rfl⟩
    haveI : FiniteDimensional K V' := Submodule.finiteDimensional_of_le hV'V
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq V (V.map (mulL X))
    rw [hinf, finrank_map_mulL X_ne_zero, finrank_map_mulL X_ne_zero] at hsum
    have hvpos : 0 < Module.finrank K V := finrank_pos_of_ne_bot hne
    by_cases h0 : V' = ⊥
    · have hz : Module.finrank K V' = 0 := by rw [h0]; simp
      refine ⟨by omega, fun heq => ?_⟩
      have hv1 : Module.finrank K V = 1 := by omega
      obtain ⟨Θ, hΘV, hΘ0⟩ := (Submodule.ne_bot_iff V).mp hne
      refine ⟨Θ, hΘ0, ?_⟩
      have hle : (degreeLT K (Module.finrank K V)).map (mulL Θ) ≤ V := by
        apply map_degreeLT_le
        intro i hi
        have hi0 : i = 0 := by omega
        subst hi0
        simpa using hΘV
      exact (Submodule.eq_of_le_of_finrank_eq hle
        (by rw [finrank_map_mulL hΘ0, finrank_degreeLT])).symm
    · obtain ⟨ih1, ih2⟩ := ih V' hV'd h0
      have hle' : V' ⊔ V'.map (mulL X) ≤ V := sup_le hV'V hXV'
      have hmono := Submodule.finrank_mono hle'
      refine ⟨by omega, fun heq => ?_⟩
      have heq' : Module.finrank K ↥(V' ⊔ V'.map (mulL X)) = Module.finrank K V' + 1 := by
        omega
      obtain ⟨Θ, hΘ0, hΘ⟩ := ih2 heq'
      have hv'pos : 0 < Module.finrank K V' := finrank_pos_of_ne_bot h0
      refine ⟨Θ, hΘ0, ?_⟩
      have hin : ∀ i < Module.finrank K V', Θ * X ^ i ∈ V' := fun i hi =>
        hΘ.ge ⟨X ^ i, mem_degreeLT.mpr (by rw [degree_X_pow]; exact_mod_cast hi), rfl⟩
      have hle : (degreeLT K (Module.finrank K V)).map (mulL Θ) ≤ V := by
        apply map_degreeLT_le
        intro i hi
        rcases Nat.eq_zero_or_pos i with rfl | hi0
        · exact hV'V (hin 0 hv'pos)
        · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
          have e : Θ * X ^ (j + 1) = mulL X (Θ * X ^ j) := by
            rw [mulL_apply]; ring
          rw [e]
          exact hXV' (Submodule.mem_map_of_mem (hin j (by omega)))
      exact (Submodule.eq_of_le_of_finrank_eq hle
        (by rw [finrank_map_mulL hΘ0, finrank_degreeLT])).symm

end Binary

end

end St
end IndexK
