/-
`LRoots p`: the L-function of a multiplicative character sum with polynomial argument is a
polynomial of degree at most `d - 1`, `d` the number of distinct roots of `f`.
-/
import IndexK.Weil.LFun.Ext
import IndexK.Weil.LFun.Newton

open Polynomial

namespace IndexK
namespace Weil

theorem lRoots (p : ℕ) [Fact p.Prime] : LRoots p := by
  intro χ f _ hf _ hpow a
  obtain ⟨ω, hω, hT⟩ := newton_roots (Aco χ f a) (Tco χ f a) (rad f).natDegree
    (Aco_zero χ f a) (fun t ht => Aco_vanish hf hpow a ht) (Tco_zero χ f a)
    (recursion χ f a)
  refine ⟨ω, le_trans hω (natDegree_rad_le f hf.ne_zero), ?_⟩
  intro K _ _ _
  rw [extSum, extSum_eq_Tco χ a hf K]
  exact hT _ Module.finrank_pos

end Weil
end IndexK

#print axioms IndexK.Weil.lRoots
