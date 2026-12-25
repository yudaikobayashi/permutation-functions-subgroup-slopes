/-
Statements for the replacement of the hypothesis `CurveWeil p` of `IndexK/Defs.lean`.

`CurveWeil p` asks for a bound for a multiplicative character sum along a curve (Perel'muter).
Here it is replaced by a statement about *numbers of points* only (`CurveCount p k`), which
follows from the Hasse–Weil bound for the function fields of the two Kummer covers
`z^k = a_P` and `z^k = a_P, w^k = a_{P'}` of the curve, where
`a_P = (y - y_P) / (x - x_P)`.

This file contains only definitions and statements.  It imports Mathlib and
`IndexK/Defs.lean`.
-/
import IndexK.Defs

open Polynomial Polynomial.Bivariate

open scoped Classical

namespace IndexK

noncomputable section

/-- `InC p k P Q`: the line through `P` and `Q` has a slope in the subgroup
`C = {c : c ^ ((p-1)/k) = 1}` (in particular the two coordinates differ). -/
def InC (p k : ℕ) [Fact p.Prime] (P Q : ZMod p × ZMod p) : Prop :=
  Q.1 ≠ P.1 ∧ Q.2 ≠ P.2 ∧ ((Q.2 - P.2) / (Q.1 - P.1)) ^ ((p - 1) / k) = 1

/-- Error term for one cover: `(2kαβ - 2(α+β) + 2) √p + 2k(α+β)`. -/
def errOne (k α β : ℕ) (s : ℝ) : ℝ :=
  (2 * (k : ℝ) * α * β - 2 * ((α : ℝ) + β) + 2) * s + 2 * (k : ℝ) * ((α : ℝ) + β)

/-- Error term for the double cover:
`(2k²αβ + (2k² - 4k)(α+β) + 2) √p + 3k²(α+β)`. -/
def errTwo (k α β : ℕ) (s : ℝ) : ℝ :=
  (2 * (k : ℝ) ^ 2 * α * β + (2 * (k : ℝ) ^ 2 - 4 * k) * ((α : ℝ) + β) + 2) * s +
    3 * (k : ℝ) ^ 2 * ((α : ℝ) + β)

/-- **Point counts on the Kummer covers of a curve** (replacement of `CurveWeil`).
For an absolutely irreducible `Ψ` of bidegree `(α, β)`, `α ≥ 2`, `β ≥ 1`, and `k ∣ p - 1`:
there are a finite set `𝒬` (the rational places at which `x` and `y` have no pole) and a map
`pt : 𝒬 → F_p²` such that
* `|𝒬| ≤ p + 1 + 2(α-1)(β-1)√p`;
* over every good point there is exactly one element of `𝒬`;
* for a good point `P`, the number `n₁` of `Q ∈ 𝒬` such that the slope from `P` to `pt Q` is
  in `C` satisfies `|k n₁ - (p+1)| ≤ errOne`;
* for good points `P, P'` with different `x`- and different `y`-coordinates, such that
  `Ψ(x, y_{P'})` has a root other than `x_P` and `x_{P'}`, the number `n₂` of `Q ∈ 𝒬` such
  that both slopes are in `C` satisfies `|k² n₂ - (p+1)| ≤ errTwo`. -/
def CurveCount (p k : ℕ) [Fact p.Prime] : Prop :=
  2 ≤ k → k ∣ p - 1 →
  ∀ Ψ : (ZMod p)[X][Y], AbsIrred Ψ → 2 ≤ degX Ψ → 1 ≤ Ψ.natDegree →
    ∃ (𝒬 : Type) (_ : Fintype 𝒬) (pt : 𝒬 → ZMod p × ZMod p),
      ((Fintype.card 𝒬 : ℝ) ≤
        p + 1 + 2 * ((degX Ψ : ℝ) - 1) * ((Ψ.natDegree : ℝ) - 1) * Real.sqrt p) ∧
      (∀ P, GoodPt Ψ P → ∃! Q, pt Q = P) ∧
      (∀ P, GoodPt Ψ P →
        |(k : ℝ) * ((Finset.univ.filter (fun Q => InC p k P (pt Q))).card : ℝ) - (p + 1)| ≤
          errOne k (degX Ψ) Ψ.natDegree (Real.sqrt p)) ∧
      (∀ P P' : ZMod p × ZMod p, GoodPt Ψ P → GoodPt Ψ P' → P.1 ≠ P'.1 → P.2 ≠ P'.2 →
        ¬ (degX Ψ = 2 ∧ Ψ.evalEval P.1 P'.2 = 0) →
        |(k : ℝ) ^ 2 *
            ((Finset.univ.filter (fun Q => InC p k P (pt Q) ∧ InC p k P' (pt Q))).card : ℝ) -
            (p + 1)| ≤ errTwo k (degX Ψ) Ψ.natDegree (Real.sqrt p))

/-- The bound for the curves of bidegree other than `(1,1)` that is used in the proof of
Theorem 1 (`curve_bound` of `IndexK/Final/Part2.lean`, last case): under `p > k^10`,
an absolutely irreducible curve of bidegree `(α, β) ≠ (1,1)`, `α + β ≤ k`, contains at most
`(k^4 - 1) √p` points of a set with property (P). -/
def CurveBoundX (p k : ℕ) [Fact p.Prime] : Prop :=
  3 ≤ k → k ^ 10 < p → ∀ e : ℕ, p = k * e + 1 →
    ∀ Γ : Finset (ZMod p × ZMod p), PropP p e Γ →
    ∀ Θ : (ZMod p)[X][Y], AbsIrred Θ → 1 ≤ degX Θ → 1 ≤ Θ.natDegree →
      ¬ (degX Θ = 1 ∧ Θ.natDegree = 1) → degX Θ + Θ.natDegree ≤ k →
      ((zerosOn Γ Θ).card : ℝ) ≤ ((k : ℝ) ^ 4 - 1) * Real.sqrt p

end

end IndexK
