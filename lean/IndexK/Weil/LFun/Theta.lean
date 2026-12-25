/-
The completely multiplicative function `lam` on monic polynomials attached to `χ`, `f`, `a`,
and the vanishing of its sums over the monic polynomials of a large degree.
-/
import IndexK.Weil.LFun.Recip

open Polynomial IntermediateField UniqueFactorizationMonoid
open scoped Classical

namespace IndexK
namespace Weil

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

variable {F : Type*} [Field F] [Fintype F]

lemma nf_monic_irred {f : F[X]} : ∀ Q ∈ normalizedFactors f, Q.Monic ∧ Irreducible Q := by
  intro Q hQ
  have hi := irreducible_of_normalized_factor Q hQ
  refine ⟨?_, hi⟩
  rw [← normalize_normalized_factor Q hQ]; exact monic_normalize hi.ne_zero

lemma nf_prod {f : F[X]} (hf : f.Monic) : (normalizedFactors f).prod = f :=
  eq_of_monic_of_associated (by
    have := monic_multiset_prod_of_monic (normalizedFactors f) id
      (fun Q hQ => (nf_monic_irred Q hQ).1)
    rwa [Multiset.map_id] at this) hf (prod_normalizedFactors hf.ne_zero)

lemma coprime_of_ne {P Q : F[X]} (hP : P.Monic) (hPi : Irreducible P) (hQ : Q.Monic)
    (hQi : Irreducible Q) (hne : P ≠ Q) : IsCoprime P Q := by
  rw [hPi.coprime_iff_not_dvd]
  intro h
  exact hne (eq_of_monic_of_associated hP hQ (hPi.associated_of_dvd hQi h))

/-- The radical of `f`: the product of its distinct monic irreducible factors. -/
def rad (f : F[X]) : F[X] := ∏ Q ∈ (normalizedFactors f).toFinset, Q

lemma rad_monic (f : F[X]) : (rad f).Monic :=
  monic_prod_of_monic _ _ (fun Q hQ => (nf_monic_irred Q (Multiset.mem_toFinset.1 hQ)).1)

lemma dvd_rad {f Q : F[X]} (hQ : Q ∈ normalizedFactors f) : Q ∣ rad f :=
  Finset.dvd_prod_of_mem _ (Multiset.mem_toFinset.2 hQ)

lemma natDegree_rad_le (f : F[X]) (hf : f ≠ 0) :
    (rad f).natDegree ≤ (f.rootSet (AlgebraicClosure F)).ncard := by
  have hsep : (rad f).Separable := by
    unfold rad
    apply separable_prod'
    · intro P hP Q hQ hne
      rw [Multiset.mem_toFinset] at hP hQ
      exact coprime_of_ne (nf_monic_irred P hP).1 (nf_monic_irred P hP).2
        (nf_monic_irred Q hQ).1 (nf_monic_irred Q hQ).2 hne
    · intro P hP
      exact PerfectField.separable_of_irreducible (nf_monic_irred P (Multiset.mem_toFinset.1 hP)).2
  have hcard := card_rootSet_eq_natDegree (K := AlgebraicClosure F) hsep (IsAlgClosed.splits _)
  have hsub : (rad f).rootSet (AlgebraicClosure F) ⊆ f.rootSet (AlgebraicClosure F) := by
    intro x hx
    rw [mem_rootSet] at hx ⊢
    refine ⟨hf, ?_⟩
    have h2 := hx.2
    unfold rad at h2
    rw [map_prod, Finset.prod_eq_zero_iff] at h2
    obtain ⟨Q, hQ, hQ0⟩ := h2
    obtain ⟨c, hc⟩ := dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.1 hQ)
    rw [hc, map_mul, hQ0, zero_mul]
  calc (rad f).natDegree = Fintype.card ((rad f).rootSet (AlgebraicClosure F)) := hcard.symm
    _ = ((rad f).rootSet (AlgebraicClosure F)).ncard := by
        rw [← Nat.card_eq_fintype_card]; exact Nat.card_coe_set_eq _
    _ ≤ _ := Set.ncard_le_ncard hsub (rootSet_finite f _)

/-- `Θ(g) = χ(∏_Q N_{F[X]/(Q)}(g))`, `Q` running over the irreducible factors of `f` with
multiplicity. -/
def theta (χ : MulChar F ℂ) (f g : F[X]) : ℂ :=
  χ (((normalizedFactors f).map (fun Q => nrm Q g)).prod)

variable (χ : MulChar F ℂ) (f : F[X])

lemma theta_mul (g h : F[X]) : theta χ f (g * h) = theta χ f g * theta χ f h := by
  unfold theta
  rw [← map_mul, ← Multiset.prod_map_mul]
  simp_rw [nrm_mul]

lemma theta_one : theta χ f 1 = 1 := by
  unfold theta
  simp [nrm_one]

lemma theta_congr {g g' : F[X]} (h : rad f ∣ g - g') : theta χ f g = theta χ f g' := by
  unfold theta
  congr 2
  exact Multiset.map_congr rfl (fun Q hQ => nrm_congr ((dvd_rad hQ).trans h))

lemma theta_mod (g : F[X]) : theta χ f (g %ₘ rad f) = theta χ f g := by
  apply theta_congr
  have := modByMonic_add_div g (rad f)
  exact ⟨-(g /ₘ rad f), by linear_combination this⟩

lemma nrm_multiset_prod (P : F[X]) (hP : P.Monic) (hPi : Irreducible P) (s : Multiset F[X])
    (hs : ∀ Q ∈ s, Q.Monic ∧ Irreducible Q) :
    nrm P s.prod = (-1) ^ (P.natDegree * (s.map natDegree).sum) *
      (s.map (fun Q => nrm Q P)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp [nrm_one]
  | cons Q s ih =>
    have hQ := hs Q (Multiset.mem_cons_self Q s)
    rw [Multiset.prod_cons, nrm_mul, ih (fun R hR => hs R (Multiset.mem_cons_of_mem hR)),
      nrm_recip P Q hP hPi hQ.1 hQ.2, Multiset.map_cons, Multiset.sum_cons, Multiset.map_cons,
      Multiset.prod_cons, mul_add, pow_add]
    ring

lemma nrm_eq_prod_nf {f : F[X]} (hf : f.Monic) (P : F[X]) (hP : P.Monic) (hPi : Irreducible P) :
    nrm P f = (-1) ^ (P.natDegree * f.natDegree) *
      ((normalizedFactors f).map (fun Q => nrm Q P)).prod := by
  have h := nrm_multiset_prod P hP hPi (normalizedFactors f) nf_monic_irred
  rw [← natDegree_multiset_prod_of_monic _ (fun Q hQ => (nf_monic_irred Q hQ).1), nf_prod hf] at h
  exact h

lemma exists_theta_ne_one {χ : MulChar F ℂ} {f : F[X]} (hf : f.Monic)
    (hpow : ¬ ∃ g : F[X], f = g ^ orderOf χ) :
    ∃ u : F[X], IsCoprime u (rad f) ∧ theta χ f u ≠ 1 := by
  have hfac := nf_monic_irred (f := f)
  obtain ⟨Q0, hQ0, hnd⟩ : ∃ Q0 ∈ normalizedFactors f,
      ¬ orderOf χ ∣ (normalizedFactors f).count Q0 := by
    by_contra hcon
    push Not at hcon
    apply hpow
    refine ⟨∏ Q ∈ (normalizedFactors f).toFinset,
      Q ^ ((normalizedFactors f).count Q / orderOf χ), ?_⟩
    rw [← Finset.prod_pow]
    conv_lhs => rw [← nf_prod hf, Finset.prod_multiset_count]
    refine Finset.prod_congr rfl (fun Q hQ => ?_)
    rw [← pow_mul, Nat.div_mul_cancel (hcon Q (Multiset.mem_toFinset.1 hQ))]
  have hQ0m := (hfac Q0 hQ0).1
  have hQ0i := (hfac Q0 hQ0).2
  have hχe : χ ^ (normalizedFactors f).count Q0 ≠ 1 := fun h => hnd (orderOf_dvd_of_pow_eq_one h)
  obtain ⟨c, hc⟩ := MulChar.ne_one_iff.1 hχe
  rw [MulChar.pow_apply_coe] at hc
  haveI : Fact (Irreducible Q0) := ⟨hQ0i⟩
  haveI : FiniteDimensional F (AdjoinRoot Q0) := (AdjoinRoot.powerBasis hQ0i.ne_zero).finite
  haveI : Finite (AdjoinRoot Q0) := Module.finite_of_finite F
  obtain ⟨y, hy⟩ := FiniteField.norm_surjective F (AdjoinRoot Q0) (c : F)
  obtain ⟨v, rfl⟩ := AdjoinRoot.mk_surjective y
  have hv : nrm Q0 v = c := hy
  have hcop : IsCoprime Q0 (∏ Q ∈ (normalizedFactors f).toFinset.erase Q0, Q) := by
    apply IsCoprime.prod_right
    intro Q hQ
    rw [Finset.mem_erase, Multiset.mem_toFinset] at hQ
    exact coprime_of_ne hQ0m hQ0i (hfac Q hQ.2).1 (hfac Q hQ.2).2 (Ne.symm hQ.1)
  obtain ⟨a, b, hab⟩ := hcop
  obtain ⟨R0, hR0⟩ : ∃ R0, R0 = ∏ Q ∈ (normalizedFactors f).toFinset.erase Q0, Q := ⟨_, rfl⟩
  rw [← hR0] at hab
  obtain ⟨u, hu⟩ : ∃ u, u = 1 + b * R0 * (v - 1) := ⟨_, rfl⟩
  have hu0 : Q0 ∣ u - v := ⟨-a * (v - 1), by rw [hu]; linear_combination (v - 1) * hab⟩
  have hu1 : ∀ Q ∈ normalizedFactors f, Q ≠ Q0 → Q ∣ u - 1 := by
    intro Q hQ hne
    have : Q ∣ R0 := by
      rw [hR0]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_erase.2 ⟨hne, Multiset.mem_toFinset.2 hQ⟩)
    obtain ⟨w, hw⟩ := this
    exact ⟨b * w * (v - 1), by rw [hu, hw]; ring⟩
  refine ⟨u, ?_, ?_⟩
  · unfold rad
    apply IsCoprime.prod_right
    intro Q hQ
    rw [Multiset.mem_toFinset] at hQ
    by_cases hne : Q = Q0
    · rw [hne]
      obtain ⟨w, hw⟩ := hu0
      have huv : u = v + Q0 * w := by linear_combination hw
      rw [huv]
      apply IsCoprime.add_mul_left_left
      apply IsCoprime.symm
      rw [hQ0i.coprime_iff_not_dvd]
      intro hdv
      have h0 : nrm Q0 v = 0 := by
        unfold nrm; rw [AdjoinRoot.mk_eq_zero.2 hdv]; exact Algebra.norm_zero
      rw [hv] at h0
      exact c.ne_zero h0
    · obtain ⟨w, hw⟩ := hu1 Q hQ hne
      have huv : u = 1 + Q * w := by linear_combination hw
      rw [huv]
      exact IsCoprime.add_mul_left_left isCoprime_one_left w
  · unfold theta
    rw [Finset.prod_multiset_map_count, Finset.prod_eq_single Q0]
    · rw [nrm_congr hu0, hv, map_pow]; exact hc
    · intro Q hQ hne
      rw [nrm_congr (hu1 Q (Multiset.mem_toFinset.1 hQ) hne), nrm_one, one_pow]
    · intro h; exact absurd (Multiset.mem_toFinset.2 hQ0) h

lemma sum_theta_polysLT {χ : MulChar F ℂ} {f : F[X]} (hf : f.Monic)
    (hpow : ¬ ∃ g : F[X], f = g ^ orderOf χ) :
    ∑ s ∈ polysLT F (rad f).natDegree, theta χ f s = 0 := by
  obtain ⟨u, hcop, hu⟩ := exists_theta_ne_one hf hpow
  obtain ⟨a, b, hab⟩ := hcop
  have hrm : (rad f).Monic := rad_monic f
  have hrd : (rad f).degree = (rad f).natDegree := degree_eq_natDegree hrm.ne_zero
  have key : ∀ x s : F[X], rad f ∣ x - s → s.degree < (rad f).degree → x %ₘ rad f = s := by
    intro x s h hs
    rw [modByMonic_eq_of_dvd_sub hrm h, (modByMonic_eq_self_iff hrm).2 hs]
  have hmem : ∀ x : F[X], x %ₘ rad f ∈ polysLT F (rad f).natDegree := fun x => by
    rw [mem_polysLT, ← hrd]; exact degree_modByMonic_lt _ hrm
  have hbij : ∑ s ∈ polysLT F (rad f).natDegree, theta χ f ((u * s) %ₘ rad f) =
      ∑ s ∈ polysLT F (rad f).natDegree, theta χ f s := by
    refine Finset.sum_bij' (fun s _ => (u * s) %ₘ rad f) (fun s _ => (a * s) %ₘ rad f)
      (fun s _ => hmem _) (fun s _ => hmem _) ?_ ?_ (fun s _ => rfl)
    · intro s hs
      rw [mem_polysLT, ← hrd] at hs
      apply key _ _ _ hs
      have h1 := modByMonic_add_div (u * s) (rad f)
      exact ⟨-(a * ((u * s) /ₘ rad f)) - b * s, by linear_combination a * h1 + s * hab⟩
    · intro s hs
      rw [mem_polysLT, ← hrd] at hs
      apply key _ _ _ hs
      have h1 := modByMonic_add_div (a * s) (rad f)
      exact ⟨-(u * ((a * s) /ₘ rad f)) - b * s, by linear_combination u * h1 + s * hab⟩
  have hmul : ∀ s, theta χ f ((u * s) %ₘ rad f) = theta χ f u * theta χ f s := fun s => by
    rw [theta_mod, theta_mul]
  simp_rw [hmul, ← Finset.mul_sum] at hbij
  have h0 : (theta χ f u - 1) * ∑ s ∈ polysLT F (rad f).natDegree, theta χ f s = 0 := by
    linear_combination hbij
  rcases mul_eq_zero.1 h0 with h | h
  · exact absurd (sub_eq_zero.1 h) hu
  · exact h

lemma sum_theta_monics {χ : MulChar F ℂ} {f : F[X]} (hf : f.Monic)
    (hpow : ¬ ∃ g : F[X], f = g ^ orderOf χ) {t : ℕ} (ht : (rad f).natDegree ≤ t) :
    ∑ g ∈ monics F t, theta χ f g = 0 := by
  have h := sum_monics_mod (rad f) (rad_monic f) ht (theta χ f)
  simp_rw [theta_mod] at h
  rw [h, sum_theta_polysLT hf hpow, smul_zero]

/-- `λ(g) = χ((-1)^{deg f} a)^{deg g} Θ(g)`. -/
def lam (χ : MulChar F ℂ) (f : F[X]) (a : F) (g : F[X]) : ℂ :=
  χ (a * (-1) ^ f.natDegree) ^ g.natDegree * theta χ f g

lemma lam_mul (a : F) {g h : F[X]} (hg : g.Monic) (hh : h.Monic) :
    lam χ f a (g * h) = lam χ f a g * lam χ f a h := by
  unfold lam
  rw [hg.natDegree_mul hh, pow_add, theta_mul]
  ring

lemma lam_pow_mul (a : F) {P h : F[X]} (hP : P.Monic) (hh : h.Monic) (j : ℕ) :
    lam χ f a (P ^ j * h) = lam χ f a P ^ j * lam χ f a h := by
  rw [lam_mul χ f a (hP.pow j) hh]
  congr 1
  induction j with
  | zero => simp [lam, theta_one]
  | succ j ih => rw [pow_succ, lam_mul χ f a (hP.pow j) hP, ih, pow_succ]

/-- The coefficients of the L-function. -/
def Aco (χ : MulChar F ℂ) (f : F[X]) (a : F) (t : ℕ) : ℂ := ∑ g ∈ monics F t, lam χ f a g

lemma Aco_zero (a : F) : Aco χ f a 0 = 1 := by
  have h : monics F 0 = {1} := by
    ext g
    rw [mem_monics, Finset.mem_singleton]
    constructor
    · rintro ⟨hm, hd⟩
      exact hm.degree_le_zero_iff_eq_one.1 (natDegree_eq_zero_iff_degree_le_zero.1 hd)
    · rintro rfl; exact ⟨monic_one, natDegree_one⟩
  rw [Aco, h, Finset.sum_singleton]
  simp [lam, theta_one]

lemma Aco_vanish {χ : MulChar F ℂ} {f : F[X]} (hf : f.Monic)
    (hpow : ¬ ∃ g : F[X], f = g ^ orderOf χ) (a : F) {t : ℕ} (ht : (rad f).natDegree ≤ t) :
    Aco χ f a t = 0 := by
  unfold Aco
  have : ∑ g ∈ monics F t, lam χ f a g =
      χ (a * (-1) ^ f.natDegree) ^ t * ∑ g ∈ monics F t, theta χ f g := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun g hg => ?_)
    rw [lam, (mem_monics.1 hg).2]
  rw [this, sum_theta_monics hf hpow ht, mul_zero]

/-- The value of the character at an element `x` of an extension `K` in terms of the minimal
polynomial of `x`. -/
lemma chi_norm_eq {f : F[X]} (hf : f.Monic) (a : F) (K : Type*) [Field K] [Fintype K]
    [Algebra F K] (x : K) :
    χ (a ^ Module.finrank F K * Algebra.norm F (aeval x f)) =
      lam χ f a (minpoly F x) ^ (Module.finrank F K / (minpoly F x).natDegree) := by
  have hx : IsIntegral F x := Algebra.IsIntegral.isIntegral x
  have hPm := minpoly.monic hx
  have hPi := minpoly.irreducible hx
  obtain ⟨e, he⟩ := minpoly.degree_dvd hx
  have hk : 0 < (minpoly F x).natDegree := minpoly.natDegree_pos hx
  have hdiv : Module.finrank F K / (minpoly F x).natDegree = e := by
    rw [he, Nat.mul_div_cancel_left _ hk]
  rw [norm_aeval_eq K x f, hdiv, he, pow_mul, ← mul_pow, map_pow]
  congr 1
  unfold lam theta
  rw [nrm_eq_prod_nf hf _ hPm hPi, ← map_pow, ← map_mul]
  congr 1
  rw [mul_pow, ← pow_mul, mul_comm f.natDegree]
  ring

end

end Weil
end IndexK
