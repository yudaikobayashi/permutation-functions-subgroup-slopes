/-
The theorems of the paper with `WeilPoly p` discharged (`IndexK.Weil.weilPoly`, which uses the
plane curve point count of the external library PaperLib).  The only remaining hypothesis is
`CurveWeil p`.
-/
import IndexK.Main
import IndexK.Index4.Main
import IndexK.Weil.Plane

open Configuration Projectivization
open scoped LinearAlgebra.Projectivization

namespace IndexK

/-- **Theorem 1**, with Weil's bound for character sums with polynomial argument proved
(`Weil.weilPoly`).  The only hypothesis left is `CurveWeil p`. -/
theorem theorem1' (p k : ℕ) [Fact p.Prime] (CW : CurveWeil p) : Theorem1 p k :=
  theorem1 p k (Weil.weilPoly p) CW

/-- Theorem 3 as a statement on functions, all `k`; only `CurveWeil p` is assumed. -/
theorem theorem3Fun' (p k : ℕ) [Fact p.Prime] (CW : CurveWeil p) : Theorem3Fun p k :=
  theorem3Fun p k (Weil.weilPoly p) CW

/-- **Theorem 3** (`thm:plane`), all cases; for `k ≥ 5` it uses Theorem 1, hence `CurveWeil p`
(and nothing else). -/
theorem theorem3' {P L : Type*} [Membership P L] [ProjectivePlane P L] [Finite P]
    [Finite L] (p : ℕ) [Fact p.Prime] (CW : CurveWeil p)
    (hp : ProjectivePlane.order P L = p) (P₀ : P) (ℓ B : L)
    (hP : P₀ ∈ ℓ) (hT : Nat.card (Plane.centralCollineations P₀ ℓ) = p) (hB : P₀ ∉ B)
    (H : Subgroup (Equiv.Perm P × Equiv.Perm L)) (hH : H ≤ Plane.centralCollineations P₀ B)
    (hk : (p - 1) / Nat.card H ≤ 4 ∨ ((p - 1) / Nat.card H) ^ 10 < p) :
    ∃ (π : P ≃ ℙ (ZMod p) (Fin 3 → ZMod p)) (Λ : L ≃ ℙ (ZMod p) (Fin 3 → ZMod p)),
      ∀ S m, π S ∈ Λ m ↔ S ∈ m :=
  theorem3 p (Weil.weilPoly p) CW hp P₀ ℓ B hP hT hB H hH hk

#print axioms Weil.weilPoly
#print axioms theorem1'
#print axioms theorem2
#print axioms propK2
#print axioms propK3
#print axioms theorem3_small
#print axioms theorem3Fun'
#print axioms theorem3'

end IndexK
