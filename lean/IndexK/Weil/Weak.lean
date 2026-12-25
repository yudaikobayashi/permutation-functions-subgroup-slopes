/-
`PlaneKummer → WeakBound p`: the point count of the curves `y^M = b g(x)` gives the bound
`‖S_K‖ ≤ planeBound m (deg f) |K|` for the character sums over all finite extensions of `F_p`.
-/
import IndexK.Weil.Twist
import IndexK.Weil.KummerIrred

open Polynomial Finset

namespace IndexK
namespace Weil

noncomputable section

/-- Monotonicity of the error term in `D = max(m, d)`. -/
lemma planeBound_mono {m d m' d' : ℕ} (h1 : 1 ≤ max m d) (h : max m d ≤ max m' d') {q : ℝ} :
    planeBound m d q ≤ planeBound m' d' q := by
  unfold planeBound
  generalize max m d = D at h1 h
  generalize max m' d' = D' at h
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast h1
  have hDD : (D : ℝ) ≤ (D' : ℝ) := by exact_mod_cast h
  have hprod : ((D : ℝ) - 1) * ((D : ℝ) - 2) ≤ ((D' : ℝ) - 1) * ((D' : ℝ) - 2) := by
    rcases Nat.lt_or_ge D 2 with hlt | hge
    · have hDeq : D = 1 := by omega
      subst hDeq
      rcases Nat.lt_or_ge D' 2 with hlt' | hge'
      · have hDeq' : D' = 1 := by omega
        subst hDeq'
        norm_num
      · have h2 : (2 : ℝ) ≤ (D' : ℝ) := by exact_mod_cast hge'
        have : 0 ≤ ((D' : ℝ) - 1) * ((D' : ℝ) - 2) :=
          mul_nonneg (by linarith) (by linarith)
        simpa using this
    · have h2 : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hge
      exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have hcube : (D : ℝ) ^ 3 ≤ (D' : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith) hDD 3
  have := mul_le_mul_of_nonneg_right hprod (Real.sqrt_nonneg q)
  linarith

section normChar

variable (p : ℕ) [Fact p.Prime]

/-- The character `χ ∘ N_{K/F_p}` of a finite extension `K` of `F_p`. -/
def normChar (χ : MulChar (ZMod p) ℂ) (K : Type*) [Field K] [Fintype K] [Algebra (ZMod p) K] :
    MulChar K ℂ :=
  { χ.toMonoidHom.comp (Algebra.norm (ZMod p)) with
    map_nonunit' := by
      intro a ha
      have ha0 : a = 0 := by
        by_contra h0; exact ha (isUnit_iff_ne_zero.mpr h0)
      subst ha0
      change χ (Algebra.norm (ZMod p) (0 : K)) = 0
      rw [Algebra.norm_zero, MulChar.map_zero] }

lemma normChar_apply (χ : MulChar (ZMod p) ℂ) (K : Type*) [Field K] [Fintype K]
    [Algebra (ZMod p) K] (x : K) : normChar p χ K x = χ (Algebra.norm (ZMod p) x) := rfl

/-- `χ ∘ N` has the same order as `χ` (the norm is surjective). -/
lemma orderOf_normChar (χ : MulChar (ZMod p) ℂ) (K : Type*) [Field K] [Fintype K]
    [Algebra (ZMod p) K] : orderOf (normChar p χ K) = orderOf χ := by
  rw [orderOf_eq_orderOf_iff]
  intro k
  rw [MulChar.eq_one_iff, MulChar.eq_one_iff]
  constructor
  · intro h a
    obtain ⟨x, rfl⟩ := FiniteField.unitsMap_norm_surjective (ZMod p) K a
    have := h x
    rw [MulChar.pow_apply_coe, normChar_apply] at this
    rw [MulChar.pow_apply_coe, Units.coe_map]
    exact this
  · intro h x
    have := h (Units.map (Algebra.norm (ZMod p) (S := K)) x)
    rw [MulChar.pow_apply_coe, Units.coe_map] at this
    rw [MulChar.pow_apply_coe, normChar_apply]
    exact this

end normChar

/-- **The weak bound from the point count of `y^M = b g(x)`.** -/
theorem weakBound (p : ℕ) [Fact p.Prime] (H : PlaneKummer) : WeakBound p := by
  intro χ f hχ hf hdeg hnp a K _ _ _
  classical
  have hm0 : orderOf χ ≠ 0 := by omega
  -- the largest `e ∣ m` such that `f` is an `e`-th power
  let S : Finset ℕ := (Nat.divisors (orderOf χ)).filter (fun e => ∃ g : (ZMod p)[X], f = g ^ e)
  have hS : S.Nonempty :=
    ⟨1, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd _, hm0⟩, f, (pow_one f).symm⟩⟩
  obtain ⟨e, heS, hemax⟩ := S.exists_max_image id hS
  obtain ⟨hediv, g₁, hfg₁⟩ := Finset.mem_filter.mp heS
  have hem : e ∣ orderOf χ := (Nat.mem_divisors.mp hediv).1
  have he0 : e ≠ 0 := by
    rintro rfl; exact hm0 (zero_dvd_iff.mp hem)
  obtain ⟨g₀, hg₀m, hfg₀⟩ := exists_monic_pow_eq he0 hf hfg₁
  obtain ⟨M, hM⟩ := hem
  have hM1 : 1 < M := by
    have hMne1 : M ≠ 1 := by
      rintro rfl
      rw [mul_one] at hM
      exact hnp ⟨g₀, by rw [hM]; exact hfg₀⟩
    have hMne0 : M ≠ 0 := by
      rintro rfl; rw [mul_zero] at hM; exact hm0 hM
    omega
  have hnl : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ M → ∀ h₂ : (ZMod p)[X], h₂ ^ ℓ ≠ g₀ := by
    intro ℓ hℓ hℓM h₂ hh₂
    have hmem : ℓ * e ∈ S := by
      refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, hm0⟩, h₂, ?_⟩
      · rw [hM, mul_comm]; exact mul_dvd_mul_left e hℓM
      · rw [pow_mul, hh₂]; exact hfg₀
    have hle : ℓ * e ≤ e := hemax _ hmem
    have h2 : 2 ≤ ℓ := hℓ.two_le
    have he1 : 1 ≤ e := Nat.one_le_iff_ne_zero.mpr he0
    have h3 : 2 * e ≤ ℓ * e := Nat.mul_le_mul_right e h2
    linarith
  -- the characters
  set ψ : MulChar K ℂ := normChar p χ K with hψdef
  have hψ : orderOf ψ = orderOf χ := orderOf_normChar p χ K
  have hθ : orderOf (ψ ^ e) = M := by
    rw [orderOf_pow' ψ he0, hψ, hM, Nat.gcd_mul_right_left, Nat.mul_div_cancel_left _
      (Nat.pos_of_ne_zero he0)]
  set G : K[X] := g₀.map (algebraMap (ZMod p) K) with hGdef
  have hq : (0 : ℝ) ≤ (Fintype.card K : ℝ) := Nat.cast_nonneg _
  -- the character sum
  have hsum : extSum p χ f a K
      = χ a ^ Module.finrank (ZMod p) K * ∑ x : K, (ψ ^ e) (G.eval x) := by
    have hev : ∀ x : K, aeval x f = (G.eval x) ^ e := by
      intro x
      rw [← eval_map_algebraMap, hfg₀, Polynomial.map_pow, eval_pow]
    unfold extSum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_mul, map_pow, MulChar.pow_apply' ψ he0, ← map_pow ψ, ← hev x]
    rfl
  have hχa : ‖χ a ^ Module.finrank (ZMod p) K‖ ≤ 1 := by
    rw [norm_pow]
    apply pow_le_one₀ (norm_nonneg _)
    by_cases ha : a = 0
    · rw [ha, MulChar.map_zero, norm_zero]; exact zero_le_one
    · have hpow : χ a ^ orderOf χ = 1 := by
        rw [← MulChar.pow_apply' χ hm0, pow_orderOf_eq_one,
          MulChar.one_apply (isUnit_iff_ne_zero.mpr ha)]
      exact (Complex.norm_eq_one_of_pow_eq_one hpow hm0).le
  -- twist averaging
  have htw : ‖∑ x : K, (ψ ^ e) (G.eval x)‖ ≤ planeBound M g₀.natDegree (Fintype.card K) := by
    apply twist_bound (ψ ^ e) (by rw [hθ]; exact hM1) G
    intro b hb
    rw [hθ]
    have hdegb : (C b * G).natDegree = g₀.natDegree := by
      rw [natDegree_C_mul hb, hGdef, natDegree_map]
    rw [← hdegb]
    apply H K M (C b * G) hM1.le
    rw [kummerPoly_map]
    apply kummerPoly_irreducible (by omega)
    intro ℓ hℓ hℓM h hh
    have hmap : (C b * G).map (algebraMap K (AlgebraicClosure K))
        = C (algebraMap K (AlgebraicClosure K) b)
          * g₀.map (algebraMap (ZMod p) (AlgebraicClosure K)) := by
      rw [Polynomial.map_mul, map_C, hGdef, Polynomial.map_map,
        ← IsScalarTower.algebraMap_eq (ZMod p) K (AlgebraicClosure K)]
    rw [hmap] at hh
    have hb' : algebraMap K (AlgebraicClosure K) b ≠ 0 := by
      rwa [Ne, map_eq_zero]
    obtain ⟨h₂, hh₂⟩ := exists_pow_eq_of_map_eq_pow p g₀ hg₀m hℓ.ne_zero hb' h hh
    exact hnl ℓ hℓ hℓM h₂ hh₂
  -- comparison of the error terms
  have hmono : planeBound M g₀.natDegree (Fintype.card K)
      ≤ planeBound (orderOf χ) f.natDegree (Fintype.card K) := by
    apply planeBound_mono
    · exact le_max_of_le_left hM1.le
    · apply max_le_max
      · rw [hM]; exact Nat.le_mul_of_pos_left M (Nat.pos_of_ne_zero he0)
      · rw [hfg₀, natDegree_pow]; exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero he0)
  rw [hsum, norm_mul]
  calc ‖χ a ^ Module.finrank (ZMod p) K‖ * ‖∑ x : K, (ψ ^ e) (G.eval x)‖
      ≤ 1 * ‖∑ x : K, (ψ ^ e) (G.eval x)‖ := mul_le_mul_of_nonneg_right hχa (norm_nonneg _)
    _ = ‖∑ x : K, (ψ ^ e) (G.eval x)‖ := one_mul _
    _ ≤ _ := htw.trans hmono

end

end Weil
end IndexK

#print axioms IndexK.Weil.weakBound
