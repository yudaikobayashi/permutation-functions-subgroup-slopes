/-
Lemma 4 (`lemmaSquare`) and Lemma 5 (`lemmaDual`) of the paper.
-/
import IndexK.Defs

open Polynomial Polynomial.Bivariate

open scoped Classical

namespace IndexK
namespace Sq

/-! ## Lemma 4 -/

section Square

variable {p : ℕ} [Fact p.Prime]

/-- If `g` is injective on a set `Γ` of `p` points, then `∑_{P ∈ Γ} g(P)^n = ∑_{z ∈ F_p} z^n = 0`
for `n < p - 1`. -/
theorem sum_pow_of_injOn (Γ : Finset (ZMod p × ZMod p)) (hc : Γ.card = p)
    (g : ZMod p × ZMod p → ZMod p) (hg : Set.InjOn g Γ) (n : ℕ) (hn : n < p - 1) :
    ∑ P ∈ Γ, g P ^ n = 0 := by
  have himg : Γ.image g = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injOn hg, hc, ZMod.card]
  have h := FiniteField.sum_pow_lt_card_sub_one (ZMod p) n (by rw [ZMod.card]; exact hn)
  rw [← himg, Finset.sum_image hg] at h
  exact h

/-- An element of multiplicative order exactly `e` in `F_p`, `p = k e + 1`. -/
theorem exists_root (k e : ℕ) (hk : 0 < k) (hp : p = k * e + 1) :
    ∃ ω : ZMod p, ω ^ e = 1 ∧ ∀ j : ℕ, ω ^ j = 1 → e ∣ j := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  have hcard : orderOf g = k * e := by
    rw [hg, Nat.card_units, Nat.card_eq_fintype_card, ZMod.card]
    omega
  refine ⟨((g ^ k : (ZMod p)ˣ) : ZMod p), ?_, ?_⟩
  · rw [← Units.val_pow_eq_pow_val, ← pow_mul, ← hcard, pow_orderOf_eq_one, Units.val_one]
  · intro j hj
    rw [← Units.val_pow_eq_pow_val, Units.val_eq_one, ← pow_mul] at hj
    have h := orderOf_dvd_of_pow_eq_one hj
    rw [hcard] at h
    exact Nat.dvd_of_mul_dvd_mul_left hk h

/-- The coefficient `b_s = (-1)^s binom(n,s) M_{s,n-s}` of the paper. -/
noncomputable def bco (Γ : Finset (ZMod p × ZMod p)) (n s : ℕ) : ZMod p :=
  (-1) ^ s * (n.choose s : ZMod p) * ∑ P ∈ Γ, P.1 ^ s * P.2 ^ (n - s)

/-- **Lemma 4** of the paper. -/
theorem lemmaSquare (p k e : ℕ) [Fact p.Prime] : LemmaSquare p k e := by
  intro hk hp Γ hΓ t ht i hi
  have hpp : p.Prime := Fact.out
  have he : 0 < e := by
    rcases Nat.eq_zero_or_pos e with h | h
    · subst h
      have := hpp.one_lt
      omega
    · exact h
  have h3 : 3 * e ≤ k * e := Nat.mul_le_mul_right e hk
  have hX : ∀ n, n < p - 1 → ∑ P ∈ Γ, P.1 ^ n = 0 := fun n hn =>
    sum_pow_of_injOn Γ hΓ.card Prod.fst (fun P hP Q hQ h => hΓ.x_inj P hP Q hQ h) n hn
  have hY : ∀ n, n < p - 1 → ∑ P ∈ Γ, P.2 ^ n = 0 := fun n hn =>
    sum_pow_of_injOn Γ hΓ.card Prod.snd (fun P hP Q hQ h => hΓ.y_inj P hP Q hQ h) n hn
  have hS : ∀ c : ZMod p, c ^ e = 1 → ∀ n, n < p - 1 →
      ∑ P ∈ Γ, (P.2 - c * P.1) ^ n = 0 := by
    intro c hc n hn
    refine sum_pow_of_injOn Γ hΓ.card (fun P => P.2 - c * P.1) ?_ n hn
    intro P hP Q hQ h
    by_contra hne
    have h' : P.2 - c * P.1 = Q.2 - c * Q.1 := h
    exact hΓ.slope P hP Q hQ hne c hc (by linear_combination -h')
  rcases Nat.eq_zero_or_pos t with rfl | ht0
  · simpa using hY i (by omega)
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · simpa using hX t (by omega)
  have hn : t + i < p - 1 := by omega
  obtain ⟨ω, hω, hωd⟩ := exists_root (p := p) k e (by omega) hp
  have key : ∀ c : ZMod p, c ^ e = 1 →
      ∑ s ∈ Finset.range (t + i + 1), c ^ s * bco Γ (t + i) s = 0 := by
    intro c hc
    have h0 := hS c hc (t + i) hn
    have hexp : ∀ P : ZMod p × ZMod p, (P.2 - c * P.1) ^ (t + i) =
        ∑ s ∈ Finset.range (t + i + 1),
          c ^ s * ((-1) ^ s * ((t + i).choose s : ZMod p) * (P.1 ^ s * P.2 ^ (t + i - s))) := by
      intro P
      rw [sub_eq_neg_add, add_pow]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [neg_pow, mul_pow]
      ring
    rw [Finset.sum_congr rfl (fun P _ => hexp P), Finset.sum_comm] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [bco, Finset.mul_sum, Finset.mul_sum]
  have h1 : ∑ m ∈ Finset.range e, ∑ s ∈ Finset.range (t + i + 1),
      (ω ^ (s + e - t)) ^ m * bco Γ (t + i) s = 0 := by
    apply Finset.sum_eq_zero
    intro m _
    have hm : (ω ^ m) ^ e = 1 := by rw [← pow_mul, mul_comm, pow_mul, hω, one_pow]
    have h2 := key (ω ^ m) hm
    calc ∑ s ∈ Finset.range (t + i + 1), (ω ^ (s + e - t)) ^ m * bco Γ (t + i) s
        = (ω ^ m) ^ (e - t) *
            ∑ s ∈ Finset.range (t + i + 1), (ω ^ m) ^ s * bco Γ (t + i) s := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [show s + e - t = (e - t) + s by omega]
          ring
      _ = 0 := by rw [h2, mul_zero]
  rw [Finset.sum_comm] at h1
  rw [Finset.sum_eq_single t ?_ ?_] at h1
  · rw [Nat.add_sub_cancel_left, hω] at h1
    simp only [one_pow, one_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    have he0 : (e : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hd
      have := Nat.le_of_dvd he hd
      omega
    have hch : ((t + i).choose t : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hd
      have h5 : p ∣ (t + i).factorial := by
        rw [← Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right t i)]
        exact Dvd.dvd.mul_right (Dvd.dvd.mul_right hd _) _
      have := (Nat.Prime.dvd_factorial hpp).1 h5
      omega
    rw [bco, Nat.add_sub_cancel_left] at h1
    have h6 := (mul_eq_zero.1 h1).resolve_left he0
    exact (mul_eq_zero.1 h6).resolve_left (mul_ne_zero (pow_ne_zero _ (by simp)) hch)
  · intro s hs hst
    rw [Finset.mem_range] at hs
    rw [← Finset.sum_mul]
    rcases Nat.eq_zero_or_pos s with rfl | hs0
    · have hb : bco Γ (t + i) 0 = 0 := by
        simp [bco, hY (t + i) hn]
      rw [hb, mul_zero]
    rcases eq_or_ne s (t + i) with rfl | hsn
    · have hb : bco Γ (t + i) (t + i) = 0 := by
        simp [bco, hX (t + i) hn]
      rw [hb, mul_zero]
    have hne : ω ^ (s + e - t) ≠ 1 := by
      intro h
      obtain ⟨q, hq⟩ := hωd _ h
      rcases q with _ | _ | q
      · omega
      · omega
      · have h2 : e * 2 ≤ e * (q + 1 + 1) := Nat.mul_le_mul_left e (by omega)
        omega
    have hx : (ω ^ (s + e - t)) ^ e = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hω, one_pow]
    have hg := geom_sum_mul (ω ^ (s + e - t)) e
    rw [hx, sub_self] at hg
    rw [(mul_eq_zero.1 hg).resolve_right (sub_ne_zero.2 hne), zero_mul]
  · intro h
    exact absurd (Finset.mem_range.2 (by omega)) h

end Square

/-! ## Lemma 5 -/

section Dual

theorem eval_of_degree_lt {R : Type*} [CommSemiring R] (q : R[X]) (n : ℕ)
    (h : q.degree < n) (x : R) : q.eval x = ∑ i ∈ Finset.range n, q.coeff i * x ^ i := by
  by_cases hq : q = 0
  · simp [hq]
  · exact Polynomial.eval_eq_sum_range' ((Polynomial.natDegree_lt_iff_degree_lt hq).2 h) x

theorem evalEval_of_mem_PolLT {F : Type*} [Field F] {A B : ℕ} {Q : F[X][Y]}
    (hQ : Q ∈ PolLT F A B) (x y : F) :
    Q.evalEval x y =
      ∑ j ∈ Finset.range B, ∑ t ∈ Finset.range A, (Q.coeff j).coeff t * x ^ t * y ^ j := by
  have hQ' : Q ∈ (Polynomial.degreeLT F[X] B).restrictScalars F ⊓
      ⨅ j : ℕ, (Polynomial.degreeLT F A).comap
        ((Polynomial.lcoeff F[X] j).restrictScalars F) := hQ
  rw [Submodule.mem_inf, Submodule.restrictScalars_mem, Submodule.mem_iInf] at hQ'
  obtain ⟨h1, h2⟩ := hQ'
  have h1' : Q.degree < B := Polynomial.mem_degreeLT.1 h1
  have h2' : ∀ j, (Q.coeff j).degree < A := fun j => Polynomial.mem_degreeLT.1 (h2 j)
  show (Q.eval (C y)).eval x = _
  rw [eval_of_degree_lt Q B h1' (C y), Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    eval_of_degree_lt _ A (h2' j) x, Finset.sum_mul]

theorem orth_monomial {F : Type*} [Field F] {e : ℕ} {Γ : Finset (F × F)}
    (hsq : ∀ t ≤ e, ∀ i ≤ e, ∑ P ∈ Γ, P.1 ^ t * P.2 ^ i = 0)
    {A' B' : ℕ} {Q' : F[X][Y]} (hQ' : Q' ∈ PolLT F A' B') (t j : ℕ)
    (ht : t + A' ≤ e + 1) (hj : j + B' ≤ e + 1) :
    ∑ P : Γ, P.1.1 ^ t * P.1.2 ^ j * Q'.evalEval P.1.1 P.1.2 = 0 := by
  simp only [evalEval_of_mem_PolLT hQ', Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j' hj' => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun t' ht' => ?_
  rw [Finset.mem_range] at hj' ht'
  have h0 : ∑ P : Γ, P.1.1 ^ (t + t') * P.1.2 ^ (j + j') = 0 :=
    (Finset.sum_coe_sort Γ (fun P : F × F => P.1 ^ (t + t') * P.2 ^ (j + j'))).trans
      (hsq (t + t') (by omega) (j + j') (by omega))
  calc ∑ P : Γ, P.1.1 ^ t * P.1.2 ^ j * ((Q'.coeff j').coeff t' * P.1.1 ^ t' * P.1.2 ^ j')
      = (Q'.coeff j').coeff t' * ∑ P : Γ, P.1.1 ^ (t + t') * P.1.2 ^ (j + j') := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun P _ => by ring
    _ = 0 := by rw [h0, mul_zero]

theorem orth_sum {F : Type*} [Field F] {e : ℕ} {Γ : Finset (F × F)}
    (hsq : ∀ t ≤ e, ∀ i ≤ e, ∑ P ∈ Γ, P.1 ^ t * P.2 ^ i = 0)
    {A B A' B' : ℕ} {Q Q' : F[X][Y]} (hQ : Q ∈ PolLT F A B) (hQ' : Q' ∈ PolLT F A' B')
    (hA : A + A' ≤ e + 2) (hB : B + B' ≤ e + 2) :
    ∑ P : Γ, Q.evalEval P.1.1 P.1.2 * Q'.evalEval P.1.1 P.1.2 = 0 := by
  have h : ∀ P : Γ, Q.evalEval P.1.1 P.1.2 * Q'.evalEval P.1.1 P.1.2 =
      ∑ j ∈ Finset.range B, ∑ t ∈ Finset.range A,
        (Q.coeff j).coeff t * (P.1.1 ^ t * P.1.2 ^ j * Q'.evalEval P.1.1 P.1.2) := by
    intro P
    rw [evalEval_of_mem_PolLT hQ, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun t _ => by ring
  rw [Finset.sum_congr rfl (fun P _ => h P), Finset.sum_comm]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun t ht => ?_
  rw [Finset.mem_range] at hj ht
  rw [← Finset.mul_sum, orth_monomial hsq hQ' t j (by omega) (by omega), mul_zero]

/-- Two subspaces of `F^ι` which are orthogonal for the dot product have dimensions adding up
to at most `|ι|`. -/
theorem finrank_add_le_of_orthogonal {F : Type*} [Field F] {ι : Type*} [Fintype ι]
    (W₁ W₂ : Submodule F (ι → F)) (h : ∀ g ∈ W₁, ∀ g' ∈ W₂, ∑ i, g i * g' i = 0) :
    Module.finrank F W₁ + Module.finrank F W₂ ≤ Fintype.card ι := by
  let φ : (ι → F) →ₗ[F] Module.Dual F (ι → F) := dotProductBilin F F
  have hφ : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    apply dotProduct_eq_zero
    intro w
    exact LinearMap.congr_fun hv w
  have hle : W₂.map φ ≤ W₁.dualAnnihilator := by
    rintro _ ⟨g', hg', rfl⟩
    rw [Submodule.mem_dualAnnihilator]
    intro g hg
    have h0 := h g hg g' hg'
    show ∑ i, g' i * g i = 0
    rw [← h0]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have h2 : Module.finrank F (W₂.map φ) = Module.finrank F W₂ :=
    (Submodule.equivMapOfInjective φ hφ W₂).finrank_eq.symm
  have h3 := Subspace.finrank_add_finrank_dualAnnihilator_eq W₁
  have h4 := Submodule.finrank_mono hle
  rw [Module.finrank_fintype_fun_eq_card] at h3
  omega

/-- **Lemma 5** of the paper. -/
theorem lemmaDual (p k e : ℕ) [Fact p.Prime] : LemmaDual p k e := by
  intro hk hp Γ hΓ a ha b hb
  have hsq := lemmaSquare p k e hk hp Γ hΓ
  have key : ∀ g ∈ (PolLT (ZMod p) (a + 1) (b + 1)).map (evalMap Γ),
      ∀ g' ∈ (PolLT (ZMod p) (e - a + 1) (e - b + 1)).map (evalMap Γ),
        ∑ i, g i * g' i = 0 := by
    rintro _ ⟨Q, hQ, rfl⟩ _ ⟨Q', hQ', rfl⟩
    exact orth_sum hsq hQ hQ' (by omega) (by omega)
  have h := finrank_add_le_of_orthogonal _ _ key
  rw [Fintype.card_coe, hΓ.card] at h
  exact h

end Dual

#print axioms lemmaSquare
#print axioms lemmaDual

end Sq
end IndexK
