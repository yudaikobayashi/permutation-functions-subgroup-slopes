/-
Towards a proof of the hypothesis `WeilPoly p` of `IndexK/Defs.lean`
(Weil's bound for multiplicative character sums with polynomial argument).

This file contains only definitions and *statements* (as `Prop`-valued `def`s).
It imports Mathlib only.  Plan of the proof (see `IndexK/Weil/STATUS.md`):

* `PlaneKummer`  : point count of the curves `y^m = g(x)` over all finite fields
                   (from the Hasse–Weil bound for plane curves);
* `WeakBound p`  : `|S_K| ≤ C √|K|` over every finite extension `K` of `F_p`
                   (from `PlaneKummer`, by averaging over the twists `y^m = b g(x)`);
* `LRoots p`     : `S_K = -∑ ω_i^[K:F_p]` with at most `d - 1` complex numbers `ω_i`
                   (the L-function is a polynomial of degree `≤ d - 1`);
* `PowerSumBound`: bounded power sums force `|ω_i| ≤ √p`;
* these give `|S_{F_p}| ≤ (d - 1) √p`, which is `WeilPoly p`.
-/
import Mathlib

open Polynomial

namespace IndexK
namespace Weil

noncomputable section

/-- Number of affine points of `y^m = g(x)` over a finite field `K`. -/
def kummerCount (K : Type*) [Field K] [Fintype K] (m : ℕ) (g : K[X]) : ℕ :=
  Nat.card {P : K × K // P.2 ^ m = g.eval P.1}

/-- The polynomial `Y^m - g(X)` in `K[X][Y]` (outer variable `Y`). -/
def kummerPoly {K : Type*} [Field K] (m : ℕ) (g : K[X]) : K[X][X] := X ^ m - C g

/-- The error term `(D-1)(D-2)√q + D³`, `D = max(m, d)`, of the plane curve bound. -/
def planeBound (m d : ℕ) (q : ℝ) : ℝ :=
  ((max m d : ℕ) - 1 : ℝ) * ((max m d : ℕ) - 2 : ℝ) * Real.sqrt q + ((max m d : ℕ) : ℝ) ^ 3

/-- Point count for the curves `y^m = g(x)`: if `Y^m - g(X)` is irreducible over the algebraic
closure, then `|N - q| ≤ (D-1)(D-2)√q + D³` with `D = max(m, deg g)`. -/
def PlaneKummer : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (m : ℕ) (g : K[X]), 1 ≤ m →
    Irreducible ((kummerPoly m g).map (mapRingHom (algebraMap K (AlgebraicClosure K)))) →
    |(kummerCount K m g : ℝ) - (Fintype.card K : ℝ)| ≤ planeBound m g.natDegree (Fintype.card K)

/-- The character sum over a finite extension `K` of `F_p`:
`∑_{x ∈ K} χ(a^n N_{K/F_p}(f(x)))`, `n = [K : F_p]`.  For `K = F_p` it is `∑_c χ(a f(c))`. -/
def extSum (p : ℕ) [Fact p.Prime] (χ : MulChar (ZMod p) ℂ) (f : (ZMod p)[X]) (a : ZMod p)
    (K : Type) [Field K] [Fintype K] [Algebra (ZMod p) K] : ℂ :=
  ∑ x : K, χ (a ^ Module.finrank (ZMod p) K * Algebra.norm (ZMod p) (aeval x f))

/-- Weak bound over all finite extensions. -/
def WeakBound (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (χ : MulChar (ZMod p) ℂ) (f : (ZMod p)[X]), 1 < orderOf χ → f.Monic → 0 < f.natDegree →
    (¬ ∃ g : (ZMod p)[X], f = g ^ orderOf χ) → ∀ (a : ZMod p)
    (K : Type) [Field K] [Fintype K] [Algebra (ZMod p) K],
      ‖extSum p χ f a K‖ ≤ planeBound (orderOf χ) f.natDegree (Fintype.card K)

/-- The L-function is a polynomial of degree at most `d - 1`, `d` the number of distinct roots
of `f`: there are at most `d - 1` complex numbers `ω` with `S_K = -∑ ω^[K:F_p]` for all `K`. -/
def LRoots (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (χ : MulChar (ZMod p) ℂ) (f : (ZMod p)[X]), 1 < orderOf χ → f.Monic → 0 < f.natDegree →
    (¬ ∃ g : (ZMod p)[X], f = g ^ orderOf χ) → ∀ a : ZMod p,
    ∃ ω : Multiset ℂ, ω.card + 1 ≤ (f.rootSet (AlgebraicClosure (ZMod p))).ncard ∧
      ∀ (K : Type) [Field K] [Fintype K] [Algebra (ZMod p) K],
        extSum p χ f a K = -(ω.map (fun w => w ^ Module.finrank (ZMod p) K)).sum

/-- Bounded power sums: if `|∑ ω^n| ≤ C r^n` for all `n ≥ 1`, then `|ω| ≤ r` for every `ω`. -/
def PowerSumBound : Prop :=
  ∀ (ω : Multiset ℂ) (C r : ℝ), 0 < r →
    (∀ n : ℕ, 1 ≤ n → ‖(ω.map (fun w => w ^ n)).sum‖ ≤ C * r ^ n) → ∀ w ∈ ω, ‖w‖ ≤ r

end

end Weil
end IndexK
