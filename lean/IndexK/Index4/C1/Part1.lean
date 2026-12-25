/-
Lemma 20 (`lem:C1`), part 1: the map `ε` and its properties.

For `Q = Σ_i x^i q_i(y)` we work with `T = swap Q` (a polynomial in `x` with coefficients
`q_i ∈ F[y]`) and `eps A B a T = Σ_{i ≤ a} (-A)^i B^(a-i) q_i`.
-/
import IndexK.Index4.Defs
import IndexK.Inc
import IndexK.PropS.Part1

open Polynomial Polynomial.Bivariate
open scoped Classical

namespace IndexK
namespace C1

noncomputable section

variable {F : Type*} [Field F]

/-- The paper's `ε(Q) = B^a Q(-A/B, y)`, as a function of `T = swap Q`. -/
def eps (A B : F[X]) (a : ℕ) (T : F[X][Y]) : F[X] :=
  ∑ i ∈ Finset.range (a + 1), (-A) ^ i * B ^ (a - i) * T.coeff i

theorem eps_add (A B : F[X]) (a : ℕ) (T T' : F[X][Y]) :
    eps A B a (T + T') = eps A B a T + eps A B a T' := by
  unfold eps
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_add, mul_add]

theorem eps_succ (A B : F[X]) (a : ℕ) (T : F[X][Y]) (h : T.coeff (a + 1) = 0) :
    eps A B (a + 1) T = B * eps A B a T := by
  unfold eps
  rw [Finset.sum_range_succ, h, mul_zero, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ a := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have e : a + 1 - i = (a - i) + 1 := by omega
  rw [e, pow_succ]
  ring

theorem eps_X_mul (A B : F[X]) (a : ℕ) (T : F[X][Y]) :
    eps A B (a + 1) (X * T) = -A * eps A B a T := by
  unfold eps
  rw [Finset.sum_range_succ', coeff_X_mul_zero, mul_zero, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_X_mul, Nat.add_sub_add_right, pow_succ]
  ring

theorem eps_C (A B g : F[X]) : eps A B 0 (C g) = g := by
  simp [eps]

theorem natDegree_eps_le {A B : F[X]} {v a b : ℕ} (hA : A.natDegree ≤ v) (hB : B.natDegree ≤ v)
    {T : F[X][Y]} (hT : ∀ i, (T.coeff i).natDegree ≤ b) :
    (eps A B a T).natDegree ≤ a * v + b := by
  unfold eps
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  have hi' : i ≤ a := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have h1 : ((-A) ^ i).natDegree ≤ i * v :=
    natDegree_pow_le_of_le i (by rw [natDegree_neg]; exact hA)
  have h2 : (B ^ (a - i)).natDegree ≤ (a - i) * v := natDegree_pow_le_of_le _ hB
  have h3 := natDegree_mul_le_of_le (natDegree_mul_le_of_le h1 h2) (hT i)
  have e : i * v + (a - i) * v = a * v := by rw [← add_mul, Nat.add_sub_cancel' hi']
  rw [e] at h3
  exact h3

theorem eval_eps (A B : F[X]) (a : ℕ) (T : F[X][Y]) (x y : F)
    (h : A.eval y + x * B.eval y = 0) :
    (eps A B a T).eval y =
      B.eval y ^ a * ∑ i ∈ Finset.range (a + 1), (T.coeff i).eval y * x ^ i := by
  unfold eps
  rw [eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ a := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have hA : -(A.eval y) = x * B.eval y := by linear_combination -h
  have hB : B.eval y ^ a = B.eval y ^ i * B.eval y ^ (a - i) := by
    rw [← pow_add, Nat.add_sub_cancel' hi']
  rw [eval_mul, eval_mul, eval_pow, eval_pow, eval_neg, hA, hB, mul_pow]
  ring

theorem evalEval_eq_sum {Q : F[X][Y]} {a : ℕ} (h : (swap Q).natDegree ≤ a) (x y : F) :
    Q.evalEval x y = ∑ i ∈ Finset.range (a + 1), ((swap Q).coeff i).eval y * x ^ i := by
  rw [← PS.evalEval_swap Q y x]
  show eval y (eval (C x) (swap Q)) = _
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le h), eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_mul, eval_pow, eval_C]

theorem evalEval_swap_C (g : F[X]) (x y : F) : (swap (C g)).evalEval x y = g.eval y := by
  rw [PS.evalEval_swap, evalEval_C]

/-- `B^a T ≡ ε(T)` modulo `A + x B`. -/
theorem phiS_dvd_sub (A B : F[X]) {a : ℕ} {T : F[X][Y]} (h : T.natDegree ≤ a) :
    (C A + X * C B : F[X][Y]) ∣ C (B ^ a) * T - C (eps A B a T) := by
  have e : (C A + X * C B : F[X][Y]) = C B * X - C (-A) := by rw [C_neg]; ring
  have h1 : C (B ^ a) * T = ∑ i ∈ Finset.range (a + 1), C (B ^ a) * monomial i (T.coeff i) := by
    rw [← Finset.mul_sum, ← as_sum_range' T (a + 1) (Nat.lt_succ_of_le h)]
  rw [h1, eps, map_sum, ← Finset.sum_sub_distrib, e]
  refine Finset.dvd_sum fun i hi => ?_
  have hi' : i ≤ a := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have hB : B ^ a = B ^ i * B ^ (a - i) := by rw [← pow_add, Nat.add_sub_cancel' hi']
  have h2 : C (B ^ a) * monomial i (T.coeff i) - C ((-A) ^ i * B ^ (a - i) * T.coeff i)
      = C (T.coeff i * B ^ (a - i)) * ((C B * X) ^ i - (C (-A)) ^ i) := by
    rw [← C_mul_X_pow_eq_monomial, hB]
    simp only [C_mul, C_pow, C_neg]
    ring
  rw [h2]
  exact Dvd.dvd.mul_left (sub_dvd_pow_sub_pow _ _ i) _

theorem isCoprime_phiS {A B : F[X]} (h : IsCoprime A B) :
    IsCoprime (C A + X * C B : F[X][Y]) (C B) := by
  obtain ⟨u, w, huw⟩ := h
  refine ⟨C u, C w - X * C u, ?_⟩
  have := congrArg (fun z : F[X] => (C z : F[X][Y])) huw
  simp only [C_add, C_mul, C_1] at this
  linear_combination this

theorem phiS_dvd {A B : F[X]} (h : IsCoprime A B) {a : ℕ} {T : F[X][Y]} (hT : T.natDegree ≤ a)
    (h0 : eps A B a T = 0) : (C A + X * C B : F[X][Y]) ∣ T := by
  have h1 := phiS_dvd_sub A B hT
  rw [h0, C_0, sub_zero, C_pow] at h1
  exact ((isCoprime_phiS h).pow_right).dvd_of_dvd_mul_left h1

theorem swap_phi (A B : F[X]) : swap (phi A B) = C A + X * C B := by
  rw [phi, map_add, map_mul, Bivariate.swap_map_C, Bivariate.swap_map_C, Bivariate.swap_X]

/-- `ε(Q) = 0` implies `Φ ∣ Q`. -/
theorem phi_dvd_of_eps {A B : F[X]} (h : IsCoprime A B) {a : ℕ} {Q : F[X][Y]}
    (hT : (swap Q).natDegree ≤ a) (h0 : eps A B a (swap Q) = 0) : phi A B ∣ Q := by
  have h1 := phiS_dvd h hT h0
  rw [← swap_phi] at h1
  have h2 := map_dvd (swap (R := F)) h1
  rwa [Bivariate.swap_swap_apply, Bivariate.swap_swap_apply] at h2

theorem swap_of_mem {a b : ℕ} {Q : F[X][Y]} (hQ : Q ∈ PolLT F (a + 1) (b + 1)) :
    (swap Q).natDegree ≤ a ∧ ∀ i, ((swap Q).coeff i).natDegree ≤ b := by
  rw [IncP.mem_PolLT] at hQ
  constructor
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    ext j
    rw [PS.coeff_coeff_swap, coeff_zero]
    exact hQ.2 j N hN
  · intro i
    rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [PS.coeff_coeff_swap, hQ.1 N hN, coeff_zero]

theorem mem_of_swap {a b : ℕ} {Q : F[X][Y]} (h1 : (swap Q).natDegree ≤ a)
    (h2 : ∀ i, ((swap Q).coeff i).natDegree ≤ b) : Q ∈ PolLT F (a + 1) (b + 1) := by
  rw [IncP.mem_PolLT]
  constructor
  · intro j hj
    ext k
    rw [← PS.coeff_coeff_swap Q k j, coeff_zero]
    exact natDegree_le_iff_coeff_eq_zero.1 (h2 k) j hj
  · intro j k hk
    rw [← PS.coeff_coeff_swap Q k j, natDegree_le_iff_coeff_eq_zero.1 h1 k hk, coeff_zero]

/-! ### Surjectivity of `ε` -/

theorem split_core {P R g u w : F[X]} {v m : ℕ} (hP : P.natDegree = v) (hR : R.natDegree ≤ v)
    (hv : 1 ≤ v) (hm : v ≤ m + 1) (hg : g = R * u + P * w) (hd : g.natDegree ≤ m + v) :
    ∃ u' w' : F[X], g = R * u' + P * w' ∧ u'.natDegree ≤ m ∧ w'.natDegree ≤ m := by
  have hP0 : P.natDegree ≠ 0 := by omega
  have hPne : P ≠ 0 := fun h => hP0 (by rw [h, natDegree_zero])
  obtain ⟨q, r, hdm, hr⟩ : ∃ q r : F[X], P * q + r = u ∧ r.natDegree < v :=
    ⟨u / P, u % P, EuclideanDomain.div_add_mod u P, by
      have := natDegree_mod_lt u hP0
      omega⟩
  have hg' : g = R * r + P * (w + R * q) := by rw [hg]; linear_combination (-R) * hdm
  refine ⟨r, w + R * q, hg', by omega, ?_⟩
  by_contra hc
  replace hc := not_le.1 hc
  have hw0 : w + R * q ≠ 0 := fun h => by
    rw [h, natDegree_zero] at hc
    exact absurd hc (Nat.not_lt_zero _)
  have h1 : (P * (w + R * q)).natDegree = v + (w + R * q).natDegree := by
    rw [natDegree_mul hPne hw0, hP]
  have h2 : P * (w + R * q) = g - R * r := by rw [hg']; ring
  have h3 : (g - R * r).natDegree ≤ m + v := by
    refine (natDegree_sub_le _ _).trans (max_le hd ?_)
    have := natDegree_mul_le (p := R) (q := r)
    omega
  rw [h2] at h1
  omega

theorem split {A B g : F[X]} {v m : ℕ} (hc : IsCoprime A B)
    (hmax : max A.natDegree B.natDegree = v) (hv : 1 ≤ v) (hm : v ≤ m + 1)
    (hd : g.natDegree ≤ m + v) :
    ∃ h h' : F[X], g = B * h + A * h' ∧ h.natDegree ≤ m ∧ h'.natDegree ≤ m := by
  obtain ⟨u, w, huw⟩ := hc
  rcases le_total B.natDegree A.natDegree with hle | hle
  · have hA : A.natDegree = v := by rw [max_eq_left hle] at hmax; exact hmax
    have hB : B.natDegree ≤ v := by omega
    have hg : g = B * (g * w) + A * (g * u) := by linear_combination (-g) * huw
    exact split_core hA hB hv hm hg hd
  · have hB : B.natDegree = v := by rw [max_eq_right hle] at hmax; exact hmax
    have hA : A.natDegree ≤ v := by omega
    have hg : g = A * (g * u) + B * (g * w) := by linear_combination (-g) * huw
    obtain ⟨u', w', e, h1, h2⟩ := split_core hB hA hv hm hg hd
    exact ⟨w', u', e.trans (add_comm _ _), h2, h1⟩

theorem eps_surj {A B : F[X]} {v : ℕ} (hc : IsCoprime A B)
    (hmax : max A.natDegree B.natDegree = v) (hv : 1 ≤ v) {b : ℕ} (hb : v ≤ b + 1) :
    ∀ (a : ℕ) (g : F[X]), g.natDegree ≤ a * v + b →
      ∃ T : F[X][Y], T.natDegree ≤ a ∧ (∀ i, (T.coeff i).natDegree ≤ b) ∧ eps A B a T = g := by
  intro a
  induction a with
  | zero =>
    intro g hg
    refine ⟨C g, (natDegree_C g).le, fun i => ?_, eps_C A B g⟩
    rw [coeff_C]
    split_ifs
    · simpa using hg
    · simp
  | succ a ih =>
    intro g hg
    have e0 : (a + 1) * v = a * v + v := by ring
    have hg' : g.natDegree ≤ (a * v + b) + v := by omega
    obtain ⟨h, h', e, d1, d2⟩ := split hc hmax hv (by omega : v ≤ a * v + b + 1) hg'
    obtain ⟨T1, t1, c1, e1⟩ := ih h d1
    obtain ⟨T2, t2, c2, e2⟩ := ih (-h') (by rw [natDegree_neg]; exact d2)
    refine ⟨T1 + X * T2, ?_, ?_, ?_⟩
    · refine natDegree_add_le_of_degree_le (t1.trans (Nat.le_succ a)) ?_
      refine (natDegree_mul_le).trans ?_
      have := natDegree_X_le (R := F[X])
      omega
    · intro i
      rw [coeff_add]
      refine natDegree_add_le_of_degree_le (c1 i) ?_
      cases i with
      | zero => rw [coeff_X_mul_zero, natDegree_zero]; exact Nat.zero_le _
      | succ i => rw [coeff_X_mul]; exact c2 i
    · rw [eps_add, eps_succ _ _ _ _ (natDegree_le_iff_coeff_eq_zero.1 t1 _ (Nat.lt_succ_self a)),
        eps_X_mul, e1, e2, e]
      ring

end

end C1
end IndexK
