/-
Lemma 15 (structure lemma) of the paper, from Lemma 6 (`LemmaInc`).
-/
import IndexK.Struct.Part2

open Polynomial Polynomial.Bivariate

open scoped Classical

namespace IndexK
namespace St

noncomputable section

variable {F : Type*} [Field F]

/-- The `K`-span of `ILT S A B` in `K[y]`, `K = F(x)` (the paper's `W_b`). -/
def WK (S : Finset (F × F)) (A B : ℕ) : Submodule (RatFunc F) (RatFunc F)[X] :=
  Submodule.span (RatFunc F)
    ((fun Q : F[X][Y] => Q.map (algebraMap F[X] (RatFunc F))) '' (ILT S A B : Set F[X][Y]))

lemma rK_eq (S : Finset (F × F)) (A B : ℕ) :
    rK S A B = Module.finrank (RatFunc F) (WK S A B) := rfl

lemma toK_injective :
    Function.Injective (fun Q : F[X][Y] => Q.map (algebraMap F[X] (RatFunc F))) :=
  map_injective _ (IsFractionRing.injective F[X] (RatFunc F))

lemma toK_ne_zero {Q : F[X][Y]} (h : Q ≠ 0) : Q.map (algebraMap F[X] (RatFunc F)) ≠ 0 :=
  fun h0 => h (toK_injective (by
    show Q.map _ = (0 : F[X][Y]).map _
    rw [h0, Polynomial.map_zero]))

lemma mem_WK_of_mem {S : Finset (F × F)} {A B : ℕ} {Q : F[X][Y]} (h : Q ∈ ILT S A B) :
    Q.map (algebraMap F[X] (RatFunc F)) ∈ WK S A B :=
  Submodule.subset_span ⟨Q, h, rfl⟩

lemma WK_le_degreeLT (S : Finset (F × F)) (A B : ℕ) :
    WK S A B ≤ degreeLT (RatFunc F) B := by
  unfold WK
  rw [Submodule.span_le]
  rintro _ ⟨Q, hQ, rfl⟩
  have h := (mem_PolLT.mp (mem_ILT.mp hQ).1).1
  exact mem_degreeLT.mpr (lt_of_le_of_lt
    (degree_map_eq_of_injective (IsFractionRing.injective F[X] (RatFunc F)) Q).le h)

instance WK_finite (S : Finset (F × F)) (A B : ℕ) : FiniteDimensional (RatFunc F) (WK S A B) :=
  Submodule.finiteDimensional_of_le (WK_le_degreeLT S A B)

lemma rK_le (S : Finset (F × F)) (A B : ℕ) : rK S A B ≤ B :=
  (Submodule.finrank_mono (WK_le_degreeLT S A B)).trans (finrank_degreeLT B).le

lemma WK_ne_bot {S : Finset (F × F)} {A B : ℕ} (h : ILT S A B ≠ ⊥) : WK S A B ≠ ⊥ := by
  obtain ⟨Q, hQ, hQ0⟩ := (Submodule.ne_bot_iff _).mp h
  exact (Submodule.ne_bot_iff _).mpr ⟨_, mem_WK_of_mem hQ, toK_ne_zero hQ0⟩

lemma WK_step_le (S : Finset (F × F)) (A B : ℕ) :
    WK S A B ⊔ (WK S A B).map (mulL X) ≤ WK S A (B + 1) := by
  have h1 : WK S A B ≤ WK S A (B + 1) :=
    Submodule.span_mono (Set.image_mono fun Q hQ => ILT_succ hQ)
  have h2 : (WK S A B).map (mulL X) ≤ WK S A (B + 1) := by
    rw [WK, Submodule.map_span_le]
    rintro _ ⟨Q, hQ, rfl⟩
    have e : mulL X (Q.map (algebraMap F[X] (RatFunc F))) =
        ((X : F[X][Y]) * Q).map (algebraMap F[X] (RatFunc F)) := by
      rw [mulL_apply, Polynomial.map_mul, map_X]
    show mulL X (Q.map (algebraMap F[X] (RatFunc F))) ∈ _
    rw [e]
    exact mem_WK_of_mem (ILT_Y_mul hQ)
  exact sup_le h1 h2

/-- Part (1) in terms of `r`: `r(b+1) ≥ r(b) + 1`. -/
lemma rK_step {S : Finset (F × F)} {A b : ℕ} (h : ILT S A (b + 1) ≠ ⊥) :
    rK S A (b + 1) + 1 ≤ rK S A (b + 1 + 1) := by
  have h1 := (binary (b + 1) (WK S A (b + 1)) (WK_le_degreeLT S A (b + 1)) (WK_ne_bot h)).1
  have h2 := Submodule.finrank_mono (WK_step_le S A (b + 1))
  rw [rK_eq, rK_eq]
  exact h1.trans h2

/-- Not all elements of `W_b` have degree `< b`. -/
lemma WK_not_le {S : Finset (F × F)} {A b : ℕ} (h : ILT S A (b + 1) ≠ ⊥) :
    ¬ WK S A (b + 1) ≤ degreeLT (RatFunc F) b := by
  intro hle
  cases b with
  | zero =>
    rw [degreeLT_zero_eq] at hle
    exact WK_ne_bot h (le_bot_iff.mp hle)
  | succ b' =>
    have heq : ILT S A (b' + 1 + 1) = ILT S A (b' + 1) := by
      apply le_antisymm
      · intro Q hQ
        have hd := mem_degreeLT.mp (hle (mem_WK_of_mem hQ))
        rw [degree_map_eq_of_injective (IsFractionRing.injective F[X] (RatFunc F))] at hd
        rw [mem_ILT, mem_PolLT] at hQ ⊢
        exact ⟨⟨hd, hQ.1.2⟩, hQ.2⟩
      · intro Q hQ
        exact ILT_succ hQ
    have h' : ILT S A (b' + 1) ≠ ⊥ := fun e => h (heq.trans e)
    have hs := rK_step h'
    have hr : rK S A (b' + 1 + 1) = rK S A (b' + 1) := by
      unfold rK
      rw [heq]
    omega

lemma sig_add_rK (hInc : LemmaInc F) {S : Finset (F × F)} (hS : XInj S) (a b : ℕ) :
    sig S (a + 1) b + rK S (a + 1) (b + 1) = b + 1 := by
  have h1 := (hInc S hS (b + 1) a).1
  have h2 := rK_le S (a + 1) (b + 1)
  unfold sig
  rw [Nat.add_sub_cancel]
  omega

/-- A primitive `K^×`-multiple in `F[x][y]` of a non-zero polynomial of `K[y]`. -/
lemma exists_primitive (Θ : (RatFunc F)[X]) (hΘ : Θ ≠ 0) :
    ∃ Ψ : F[X][Y], Ψ.IsPrimitive ∧ ∃ u : RatFunc F, u ≠ 0 ∧
      Ψ.map (algebraMap F[X] (RatFunc F)) = C u * Θ := by
  obtain ⟨b, hb, hN⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors F[X]) Θ
  obtain ⟨N, hNdef⟩ : ∃ N : F[X][Y],
      N = IsLocalization.integerNormalization (nonZeroDivisors F[X]) Θ := ⟨_, rfl⟩
  rw [← hNdef] at hN
  have hinj := IsFractionRing.injective F[X] (RatFunc F)
  have hb0 : algebraMap F[X] (RatFunc F) b ≠ 0 := fun h =>
    nonZeroDivisors.ne_zero hb (hinj (by rw [h, map_zero]))
  have hN' : N.map (algebraMap F[X] (RatFunc F)) = C (algebraMap F[X] (RatFunc F) b) * Θ := by
    rw [hN]
    ext n
    rw [Polynomial.coeff_smul, coeff_C_mul, Algebra.smul_def]
  have hN0 : N ≠ 0 := by
    intro h
    rw [h, Polynomial.map_zero] at hN'
    exact mul_ne_zero (C_ne_zero.mpr hb0) hΘ hN'.symm
  have hc0 : algebraMap F[X] (RatFunc F) N.content ≠ 0 := fun h =>
    hN0 (content_eq_zero_iff.mp (hinj (by rw [h, map_zero])))
  have hfac := congrArg (Polynomial.map (algebraMap F[X] (RatFunc F))) N.eq_C_content_mul_primPart
  rw [Polynomial.map_mul, Polynomial.map_C, hN'] at hfac
  refine ⟨N.primPart, N.isPrimitive_primPart,
    (algebraMap F[X] (RatFunc F) N.content)⁻¹ * algebraMap F[X] (RatFunc F) b,
    mul_ne_zero (inv_ne_zero hc0) hb0, ?_⟩
  calc N.primPart.map (algebraMap F[X] (RatFunc F))
      = C (algebraMap F[X] (RatFunc F) N.content)⁻¹ *
          (C (algebraMap F[X] (RatFunc F) N.content) *
            N.primPart.map (algebraMap F[X] (RatFunc F))) := by
        rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hc0, C_1, one_mul]
    _ = C (algebraMap F[X] (RatFunc F) N.content)⁻¹ *
          (C (algebraMap F[X] (RatFunc F) b) * Θ) := by rw [hfac]
    _ = C ((algebraMap F[X] (RatFunc F) N.content)⁻¹ * algebraMap F[X] (RatFunc F) b) * Θ := by
        rw [C_mul, mul_assoc]

/-- `I_{a,b}(S) = Ψ · I_{a-α,b-s}(E)` when `Ψ` divides every element of `I_{a,b}(S)`. -/
lemma struct_core {S : Finset (F × F)} {a b : ℕ} {Ψ : F[X][Y]} (hΨ0 : Ψ ≠ 0)
    (hne : ILT S (a + 1) (b + 1) ≠ ⊥) (hdvd : ∀ Q ∈ ILT S (a + 1) (b + 1), Ψ ∣ Q) :
    degX Ψ ≤ a ∧ Ψ.natDegree ≤ b ∧
    ILT S (a + 1) (b + 1) =
      (ILT (nonzerosOn S Ψ) (a - degX Ψ + 1) (b - Ψ.natDegree + 1)).map
        (LinearMap.mulLeft F Ψ) := by
  obtain ⟨Q₀, hQ₀, hQ₀0⟩ := (Submodule.ne_bot_iff _).mp hne
  obtain ⟨T₀, rfl⟩ := hdvd Q₀ hQ₀
  have hT₀ : T₀ ≠ 0 := right_ne_zero_of_mul hQ₀0
  have hd := (mem_PolLT' hQ₀0).mp (mem_ILT.mp hQ₀).1
  rw [natDegree_mul hΨ0 hT₀, degX_mul hΨ0 hT₀] at hd
  have hα : degX Ψ ≤ a := by omega
  have hs : Ψ.natDegree ≤ b := by omega
  refine ⟨hα, hs, ?_⟩
  ext Q
  rw [Submodule.mem_map]
  constructor
  · intro hQ
    obtain ⟨T, rfl⟩ := hdvd Q hQ
    refine ⟨T, ?_, rfl⟩
    rw [mem_ILT] at hQ ⊢
    by_cases hT : T = 0
    · subst hT
      exact ⟨zero_mem _, fun P _ => evalEval_zero _ _⟩
    · have hQ0 : Ψ * T ≠ 0 := mul_ne_zero hΨ0 hT
      have hd' := (mem_PolLT' hQ0).mp hQ.1
      rw [natDegree_mul hΨ0 hT, degX_mul hΨ0 hT] at hd'
      refine ⟨(mem_PolLT' hT).mpr ⟨by omega, by omega⟩, fun P hP => ?_⟩
      have hP' := Finset.mem_filter.mp hP
      have h0 := hQ.2 P hP'.1
      rw [evalEval_mul] at h0
      exact (mul_eq_zero.mp h0).resolve_left hP'.2
  · rintro ⟨T, hT, rfl⟩
    show Ψ * T ∈ _
    rw [mem_ILT] at hT ⊢
    by_cases hT0 : T = 0
    · subst hT0
      rw [mul_zero]
      exact ⟨zero_mem _, fun P _ => evalEval_zero _ _⟩
    · have hd' := (mem_PolLT' hT0).mp hT.1
      refine ⟨(mem_PolLT' (mul_ne_zero hΨ0 hT0)).mpr ?_, fun P hP => ?_⟩
      · rw [natDegree_mul hΨ0 hT0, degX_mul hΨ0 hT0]
        omega
      · rw [evalEval_mul]
        by_cases hz : Ψ.evalEval P.1 P.2 = 0
        · rw [hz, zero_mul]
        · rw [hT.2 P (Finset.mem_filter.mpr ⟨hP, hz⟩), mul_zero]

lemma rK_of_factor {S E : Finset (F × F)} {A B A' B' : ℕ} {Ψ : F[X][Y]} (hΨ0 : Ψ ≠ 0)
    (h : ILT S A B = (ILT E A' B').map (LinearMap.mulLeft F Ψ)) :
    rK S A B = rK E A' B' ∧
      Module.finrank F (ILT S A B) = Module.finrank F (ILT E A' B') := by
  constructor
  · have hW : WK S A B =
        (WK E A' B').map (mulL (Ψ.map (algebraMap F[X] (RatFunc F)))) := by
      unfold WK
      rw [Submodule.map_span, h, Submodule.map_coe, Set.image_image, Set.image_image]
      congr 1
      refine Set.image_congr fun T _ => ?_
      simp [Polynomial.map_mul]
    rw [rK_eq, rK_eq, hW, finrank_map_mulL (toK_ne_zero hΨ0)]
  · rw [h]
    exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _
      (fun _ _ hab => mul_left_cancel₀ hΨ0 hab) _)).symm

lemma struct_arith (h e d α s a b : ℕ) (hα : α ≤ a) (hs : s ≤ b)
    (h1 : h + d = (a + 1) * (b + 1)) (h2 : e + d = (a - α + 1) * (b - s + 1)) :
    h = e + α * (b + 1 - s) + s * (a + 1) := by
  obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le hα
  obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le hs
  rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left] at h2
  have e1 : s + b' + 1 - s = b' + 1 := by omega
  rw [e1]
  have e2 : (α + a' + 1) * (s + b' + 1) =
      (a' + 1) * (b' + 1) + α * (b' + 1) + s * (α + a' + 1) := by ring
  rw [e2] at h1
  omega

/-- **Lemma 15** (structure lemma), from Lemma 6. -/
theorem lemmaStruct (F : Type*) [Field F] (hInc : LemmaInc F) : LemmaStruct F := by
  intro S hS a b hne
  have e0 := sig_add_rK hInc hS a b
  have e1 := sig_add_rK hInc hS a (b + 1)
  have hstep := rK_step hne
  refine ⟨by omega, fun hsig => ?_⟩
  have hWle := WK_le_degreeLT S (a + 1) (b + 1)
  have hWne := WK_ne_bot hne
  have hbin := binary (b + 1) (WK S (a + 1) (b + 1)) hWle hWne
  have hb1 := hbin.1
  have hmono := Submodule.finrank_mono (WK_step_le S (a + 1) (b + 1))
  have hv : Module.finrank (RatFunc F) (WK S (a + 1) (b + 1)) = rK S (a + 1) (b + 1) := rfl
  have hv2 : Module.finrank (RatFunc F) (WK S (a + 1) (b + 1 + 1)) =
      rK S (a + 1) (b + 1 + 1) := rfl
  obtain ⟨Θ, hΘ0, hΘ⟩ := hbin.2 (by omega)
  have hvpos : 0 < rK S (a + 1) (b + 1) := by
    rw [← hv]
    exact finrank_pos_of_ne_bot hWne
  rw [hv] at hΘ
  have hinj := IsFractionRing.injective F[X] (RatFunc F)
  -- the degree of `Θ` is exactly `σ(b)`
  have hup : Θ.natDegree + (rK S (a + 1) (b + 1) - 1) < b + 1 := by
    have hmem : Θ * X ^ (rK S (a + 1) (b + 1) - 1) ∈ WK S (a + 1) (b + 1) :=
      hΘ.ge ⟨X ^ (rK S (a + 1) (b + 1) - 1),
        mem_degreeLT.mpr (by rw [degree_X_pow]; exact_mod_cast (by omega :
          rK S (a + 1) (b + 1) - 1 < rK S (a + 1) (b + 1))), rfl⟩
    have hne0 : Θ * X ^ (rK S (a + 1) (b + 1) - 1) ≠ 0 :=
      mul_ne_zero hΘ0 (pow_ne_zero _ X_ne_zero)
    have hlt := (natDegree_lt_iff_degree_lt hne0).mpr (mem_degreeLT.mp (hWle hmem))
    rwa [natDegree_mul hΘ0 (pow_ne_zero _ X_ne_zero), natDegree_X_pow] at hlt
  have hlow : ¬ Θ.natDegree < sig S (a + 1) b := by
    intro hlt
    apply WK_not_le hne
    intro y hy
    obtain ⟨P, hP, rfl⟩ := hΘ.le hy
    show Θ * P ∈ _
    by_cases hP0 : P = 0
    · rw [hP0, mul_zero]
      exact zero_mem _
    · have hPd := (natDegree_lt_iff_degree_lt hP0).mpr (mem_degreeLT.mp hP)
      rw [mem_degreeLT, ← natDegree_lt_iff_degree_lt (mul_ne_zero hΘ0 hP0),
        natDegree_mul hΘ0 hP0]
      omega
  obtain ⟨Ψ, hprim, u, hu, hΨ⟩ := exists_primitive Θ hΘ0
  have hdeg : Ψ.natDegree = sig S (a + 1) b := by
    have : Ψ.natDegree = Θ.natDegree := by
      rw [← natDegree_map_eq_of_injective hinj Ψ, hΨ, natDegree_C_mul hu]
    omega
  have hdvd : ∀ Q ∈ ILT S (a + 1) (b + 1), Ψ ∣ Q := by
    intro Q hQ
    apply hprim.dvd_of_fraction_map_dvd_fraction_map (K := RatFunc F)
    obtain ⟨P, _, hP⟩ := hΘ.le (mem_WK_of_mem hQ)
    rw [hΨ]
    refine ⟨C u⁻¹ * P, ?_⟩
    rw [← hP, mulL_apply, mul_mul_mul_comm, ← C_mul, mul_inv_cancel₀ hu, C_1, one_mul]
  obtain ⟨hα, hs', hI⟩ := struct_core hprim.ne_zero hne hdvd
  obtain ⟨hr, hf⟩ := rK_of_factor hprim.ne_zero hI
  have hE : XInj (nonzerosOn S Ψ) := fun P hP Q hQ h =>
    hS P (Finset.mem_filter.mp hP).1 Q (Finset.mem_filter.mp hQ).1 h
  have hIncE := hInc (nonzerosOn S Ψ) hE (b - Ψ.natDegree + 1) (a - degX Ψ)
  have c1 := hIncE.1
  have c3 := hIncE.2.2.1 (Nat.succ_ne_zero _) (by omega)
  have rn1 := hLT_add_finrank_ILT S (a + 1) (b + 1)
  have rn2 := hLT_add_finrank_ILT (nonzerosOn S Ψ) (a - degX Ψ + 1) (b - Ψ.natDegree + 1)
  have hEc : hLT (nonzerosOn S Ψ) (a - degX Ψ + 1) (b - Ψ.natDegree + 1) =
      (nonzerosOn S Ψ).card := by omega
  refine ⟨Ψ, hprim, hdeg, hα, hs', ?_⟩
  rw [← hdeg]
  refine struct_arith _ _ _ _ _ _ _ hα hs' rn1 ?_
  rw [hf, ← hEc]
  exact rn2

end

end St
end IndexK

#print axioms IndexK.St.lemmaStruct
