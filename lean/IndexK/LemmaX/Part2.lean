/-
Lemma 13 (other curves), part 2: all but `2αβ` points of `Γ ∩ Z(Ψ)` are good points.
-/
import IndexK.LemmaX.Part1

open Polynomial Polynomial.Bivariate

open scoped Classical

namespace IndexK

noncomputable section

namespace LX

theorem mem_zerosOn {F : Type*} [Field F] {S : Finset (F × F)} {Q : F[X][Y]} {P : F × F} :
    P ∈ zerosOn S Q ↔ P ∈ S ∧ Q.evalEval P.1 P.2 = 0 := by
  unfold zerosOn
  exact Finset.mem_filter

variable {p : ℕ} [Fact p.Prime]

local notation "K" => AlgebraicClosure (ZMod p)

local notation "ι" => algebraMap (ZMod p) (AlgebraicClosure (ZMod p))

theorem exists_common_root_of_not_separable {g : (ZMod p)[X]} (h : ¬ g.Separable) :
    ∃ x₀ : K, (g.map ι).eval x₀ = 0 ∧ (derivative (g.map ι)).eval x₀ = 0 := by
  rw [separable_def] at h
  have h' := mt (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed (ZMod p) K g (derivative g)).mpr h
  push_neg at h'
  obtain ⟨a, h1, h2⟩ := h'
  refine ⟨a, ?_, ?_⟩
  · rw [eval_map_algebraMap]; exact h1
  · rw [derivative_map, eval_map_algebraMap]; exact h2

theorem isRelPrime_derivative {G : K[X][Y]} (hG : Irreducible G) (h1 : 1 ≤ G.natDegree)
    (hp : G.natDegree < p) : IsRelPrime G (derivative G) := by
  rw [hG.isRelPrime_iff_not_dvd]
  intro hd
  have e : G.natDegree - 1 + 1 = G.natDegree := Nat.sub_add_cancel h1
  have hne : derivative G ≠ 0 := by
    intro h0
    have hc : (derivative G).coeff (G.natDegree - 1) = 0 := by rw [h0, coeff_zero]
    rw [coeff_derivative, e] at hc
    have hlc : G.coeff G.natDegree ≠ 0 := by
      rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hG.ne_zero
    have hcast : ((G.natDegree - 1 : ℕ) : K[X]) + 1 ≠ 0 := by
      have h2 : ((G.natDegree - 1 : ℕ) : K[X]) + 1 = C ((G.natDegree : ℕ) : K) := by
        rw [← Nat.cast_add_one, e, C_eq_natCast]
      rw [h2, Ne, C_eq_zero, CharP.cast_eq_zero_iff K p]
      exact Nat.not_dvd_of_pos_of_lt h1 hp
    exact (mul_ne_zero hlc hcast) hc
  have h3 := natDegree_le_of_dvd hd hne
  have h4 := natDegree_derivative_lt (p := G) (by omega)
  omega

/-- The number of `y₀` for which `Ψ(x, y₀)` has degree `< α` or a multiple root. -/
theorem card_bad_le (hRes : LemmaRes K) (Ψ : (ZMod p)[X][Y]) (hΨ : AbsIrred Ψ)
    (hα : 1 ≤ degX Ψ) (hαp : degX Ψ < p) :
    (Finset.univ.filter (fun y₀ : ZMod p =>
        ¬ ((Ψ.eval (C y₀)).natDegree = degX Ψ ∧ (Ψ.eval (C y₀)).Separable))).card ≤
      2 * degX Ψ * Ψ.natDegree := by
  set Φ : (ZMod p)[X][Y] := Bivariate.swap Ψ with hΦ
  have hΦdeg : Φ.natDegree = degX Ψ := rfl
  set ΦK : K[X][Y] := Φ.map (mapRingHom ι) with hΦK
  have hinj : Function.Injective (mapRingHom ι) :=
    Polynomial.map_injective _ (algebraMap (ZMod p) K).injective
  have hg : ∀ y₀ : ZMod p, Ψ.eval (C y₀) = Φ.map (evalRingHom y₀) :=
    fun y₀ => eval_C_eq_map_swap Ψ y₀
  have hgK : ∀ y₀ : ZMod p, (Ψ.eval (C y₀)).map ι = ΦK.map (evalRingHom (ι y₀)) := by
    intro y₀; rw [hg, map_eval_comm]
  have hΦKdeg : ΦK.natDegree = degX Ψ := by
    rw [hΦK, natDegree_map_eq_of_injective hinj, hΦdeg]
  have hΦKirr : Irreducible ΦK := by
    have h := absIrred_swap hΨ
    exact h
  have hΦKdegX : degX ΦK = Ψ.natDegree := by
    unfold degX
    rw [hΦK, swap_map_mapRingHom, hΦ, Bivariate.swap_swap_apply,
      natDegree_map_eq_of_injective hinj]
  have hΦne : Φ ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hΦdeg
    omega
  have hlc : Φ.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hΦne
  -- the two bad sets
  set bad1 : Finset (ZMod p) := Finset.univ.filter (fun y₀ => Φ.leadingCoeff.eval y₀ = 0)
    with hbad1
  set bad2 : Finset (ZMod p) := Finset.univ.filter (fun y₀ : ZMod p =>
    ¬ (Ψ.eval (C y₀)).Separable) with hbad2
  have hsub : (Finset.univ.filter (fun y₀ : ZMod p =>
        ¬ ((Ψ.eval (C y₀)).natDegree = degX Ψ ∧ (Ψ.eval (C y₀)).Separable))) ⊆ bad1 ∪ bad2 := by
    intro y₀ hy
    rw [Finset.mem_filter] at hy
    rw [Finset.mem_union, hbad1, hbad2, Finset.mem_filter, Finset.mem_filter]
    by_cases hl : Φ.leadingCoeff.eval y₀ = 0
    · exact Or.inl ⟨Finset.mem_univ _, hl⟩
    · right
      refine ⟨Finset.mem_univ _, fun hs => hy.2 ⟨?_, hs⟩⟩
      rw [hg, natDegree_map_of_leadingCoeff_ne_zero _ (by rwa [coe_evalRingHom]), hΦdeg]
  have h1 : bad1.card ≤ Ψ.natDegree := by
    have hsub1 : bad1.val ⊆ Φ.leadingCoeff.roots := by
      intro y hy
      have hy' : y ∈ bad1 := hy
      rw [hbad1, Finset.mem_filter] at hy'
      exact (mem_roots hlc).mpr hy'.2
    refine le_trans (card_le_degree_of_subset_roots hsub1) ?_
    have h := natDegree_coeff_le_degX Φ Φ.natDegree
    rw [hΦ, degX_swap] at h
    exact h
  have h2 : bad2.card ≤ Ψ.natDegree * (degX Ψ - 1) + Ψ.natDegree * degX Ψ := by
    have hex : ∀ y₀ ∈ bad2, ∃ x₀ : K, ΦK.evalEval (ι y₀) x₀ = 0 ∧
        (derivative ΦK).evalEval (ι y₀) x₀ = 0 := by
      intro y₀ hy
      rw [hbad2, Finset.mem_filter] at hy
      obtain ⟨x₀, hx1, hx2⟩ := exists_common_root_of_not_separable hy.2
      rw [hgK] at hx1 hx2
      rw [derivative_map] at hx2
      rw [map_evalRingHom_eval] at hx1 hx2
      exact ⟨x₀, hx1, hx2⟩
    choose! f hf using hex
    set S : Finset (K × K) := bad2.image (fun y₀ => (ι y₀, f y₀)) with hS
    have hScard : S.card = bad2.card :=
      Finset.card_image_of_injective _
        (fun a b h => (algebraMap (ZMod p) K).injective (congrArg Prod.fst h))
    have hSX : XInj S := by
      intro P hP Q hQ hPQ
      rw [hS, Finset.mem_image] at hP hQ
      obtain ⟨a, _, rfl⟩ := hP
      obtain ⟨b, _, rfl⟩ := hQ
      have hab : a = b := (algebraMap (ZMod p) K).injective hPQ
      rw [hab]
    have hSz : ∀ P ∈ S, ΦK.evalEval P.1 P.2 = 0 ∧ (derivative ΦK).evalEval P.1 P.2 = 0 := by
      intro P hP
      rw [hS, Finset.mem_image] at hP
      obtain ⟨a, ha, rfl⟩ := hP
      exact hf a ha
    have hrel : IsRelPrime ΦK (derivative ΦK) :=
      isRelPrime_derivative hΦKirr (by omega) (by omega)
    have hres := hRes ΦK (derivative ΦK) hrel S hSX hSz
    rw [hScard, hΦKdegX, hΦKdeg] at hres
    have hd1 : (derivative ΦK).natDegree ≤ degX Ψ - 1 := by
      have := natDegree_derivative_lt (p := ΦK) (by omega)
      omega
    have hd2 : degX (derivative ΦK) ≤ Ψ.natDegree := by
      apply degX_le_of_coeff
      intro i
      rw [coeff_derivative, ← Nat.cast_add_one, ← C_eq_natCast, mul_comm]
      refine le_trans (natDegree_C_mul_le _ _) ?_
      rw [← hΦKdegX]
      exact natDegree_coeff_le_degX ΦK (i + 1)
    calc bad2.card ≤ Ψ.natDegree * (derivative ΦK).natDegree
          + degX (derivative ΦK) * degX Ψ := hres
      _ ≤ Ψ.natDegree * (degX Ψ - 1) + Ψ.natDegree * degX Ψ :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hd1) (Nat.mul_le_mul_right _ hd2)
  have e : degX Ψ - 1 + 1 = degX Ψ := Nat.sub_add_cancel hα
  have h3 : Ψ.natDegree * (degX Ψ - 1) + Ψ.natDegree = Ψ.natDegree * degX Ψ := by
    calc Ψ.natDegree * (degX Ψ - 1) + Ψ.natDegree
        = Ψ.natDegree * (degX Ψ - 1 + 1) := by ring
      _ = Ψ.natDegree * degX Ψ := by rw [e]
  calc _ ≤ (bad1 ∪ bad2).card := Finset.card_le_card hsub
    _ ≤ bad1.card + bad2.card := Finset.card_union_le _ _
    _ ≤ Ψ.natDegree + (Ψ.natDegree * (degX Ψ - 1) + Ψ.natDegree * degX Ψ) :=
      Nat.add_le_add h1 h2
    _ = 2 * degX Ψ * Ψ.natDegree := by
      rw [← add_assoc, add_comm Ψ.natDegree, h3]; ring

/-- `|A \ A'| ≤ 2αβ`. -/
theorem card_notGood_le (hRes : LemmaRes K) (Ψ : (ZMod p)[X][Y]) (hΨ : AbsIrred Ψ)
    (hα : 1 ≤ degX Ψ) (hαp : degX Ψ < p) (Γ : Finset (ZMod p × ZMod p)) (hY : YInj Γ) :
    ((zerosOn Γ Ψ).filter (fun P => ¬ GoodPt Ψ P)).card ≤ 2 * degX Ψ * Ψ.natDegree := by
  refine le_trans (Finset.card_le_card_of_injOn (fun P => P.2) ?_ ?_)
    (card_bad_le hRes Ψ hΨ hα hαp)
  · intro P hP
    have hP' := Finset.mem_filter.mp (Finset.mem_coe.mp hP)
    have hPz := mem_zerosOn.mp hP'.1
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hh => hP'.2 ?_⟩)
    exact ⟨hPz.2, hh.1, hh.2⟩
  · intro P hP Q hQ hPQ
    have hP' := Finset.mem_filter.mp (Finset.mem_coe.mp hP)
    have hQ' := Finset.mem_filter.mp (Finset.mem_coe.mp hQ)
    exact hY P (mem_zerosOn.mp hP'.1).1 Q (mem_zerosOn.mp hQ'.1).1 hPQ

end LX

end

end IndexK
