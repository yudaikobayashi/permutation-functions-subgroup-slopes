/-
`WeakBound p` and `LRoots p` imply `WeilPoly p`.
-/
import IndexK.Defs
import IndexK.Weil.Defs
import IndexK.Weil.PowerSum

open Polynomial

namespace IndexK
namespace Weil

theorem norm_multiset_sum_le_card (ω : Multiset ℂ) (r : ℝ) (h : ∀ w ∈ ω, ‖w‖ ≤ r) :
    ‖ω.sum‖ ≤ (ω.card : ℝ) * r := by
  induction ω using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.sum_cons, Multiset.card_cons]
    have h1 := h a (Multiset.mem_cons_self a s)
    have h2 := ih (fun w hw => h w (Multiset.mem_cons_of_mem hw))
    have h3 := norm_add_le a s.sum
    push_cast
    linarith

theorem sqrt_pow_eq (x : ℝ) (hx : 0 ≤ x) (n : ℕ) : Real.sqrt (x ^ n) = Real.sqrt x ^ n := by
  rw [← Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg x) n)]
  congr 1
  rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hx]

theorem planeBound_le (m d : ℕ) (hD : 1 ≤ max m d) (s : ℝ) (hs : 1 ≤ s) :
    planeBound m d (s ^ 2) ≤
      (((max m d : ℕ) - 1 : ℝ) * ((max m d : ℕ) - 2 : ℝ) + ((max m d : ℕ) : ℝ) ^ 3) * s := by
  unfold planeBound
  rw [Real.sqrt_sq (by linarith)]
  have h3 : (0 : ℝ) ≤ ((max m d : ℕ) : ℝ) ^ 3 := by positivity
  nlinarith [mul_nonneg h3 (sub_nonneg.2 hs)]

theorem extSum_self (p : ℕ) [Fact p.Prime] (χ : MulChar (ZMod p) ℂ) (f : (ZMod p)[X])
    (a : ZMod p) : extSum p χ f a (ZMod p) = ∑ c : ZMod p, χ (a * f.eval c) := by
  unfold extSum
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Module.finrank_self, pow_one, Algebra.norm_self, coe_aeval_eq_eval]
  rfl

theorem weilPoly_of (p : ℕ) [Fact p.Prime] (hW : WeakBound p) (hL : LRoots p) : WeilPoly p := by
  intro χ f hχ hf hd hnp a
  obtain ⟨ω, hcard, hω⟩ := hL χ f hχ hf hd hnp a
  have hp : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := by linarith
  have hsp : (1 : ℝ) ≤ Real.sqrt p := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hp
  have hD : 1 ≤ max (orderOf χ) f.natDegree := le_trans hχ.le (le_max_left _ _)
  have hroots : ∀ w ∈ ω, ‖w‖ ≤ Real.sqrt p := by
    refine powerSumBound ω
      (((max (orderOf χ) f.natDegree : ℕ) - 1 : ℝ) * ((max (orderOf χ) f.natDegree : ℕ) - 2 : ℝ)
        + ((max (orderOf χ) f.natDegree : ℕ) : ℝ) ^ 3) (Real.sqrt p) (by linarith) ?_
    intro n hn
    have hn0 : n ≠ 0 := by omega
    letI : Fintype (GaloisField p n) := Fintype.ofFinite _
    have hfr := GaloisField.finrank p hn0
    have hcardK : Fintype.card (GaloisField p n) = p ^ n := by
      rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p n hn0
    have e := hω (GaloisField p n)
    have b := hW χ f hχ hf hd hnp a (GaloisField p n)
    rw [e, hfr, norm_neg, hcardK] at b
    refine b.trans ?_
    have hq : ((p ^ n : ℕ) : ℝ) = (Real.sqrt p ^ n) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hp0]; push_cast; rfl
    rw [hq]
    exact planeBound_le _ _ hD _ (one_le_pow₀ hsp)
  have e1 := hω (ZMod p)
  rw [extSum_self, Module.finrank_self] at e1
  simp only [pow_one, Multiset.map_id'] at e1
  rw [e1, norm_neg]
  refine (norm_multiset_sum_le_card ω _ hroots).trans ?_
  have hc : (ω.card : ℝ) ≤ ((f.rootSet (AlgebraicClosure (ZMod p))).ncard : ℝ) - 1 := by
    have : ((ω.card + 1 : ℕ) : ℝ) ≤ ((f.rootSet (AlgebraicClosure (ZMod p))).ncard : ℝ) := by
      exact_mod_cast hcard
    push_cast at this
    linarith
  exact mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _)

end Weil
end IndexK

#print axioms IndexK.Weil.weilPoly_of
