/-
Definitions and statements for the formalization of

  "Functions over a prime field whose slopes avoid a multiplicative subgroup,
   and planes of prime order with a large homology group"  (Theorem 1).

This file contains only definitions and the *statements* (as `Prop`-valued `def`s) of the
lemmas of the paper.  The proofs are in the other files.  The two external results
(`WeilPoly`, `CurveWeil`) are stated here as `Prop`s and appear as explicit hypotheses
of the final theorem; they are never asserted as axioms.

Conventions.
* Bivariate polynomials are `F[X][Y] = Polynomial (Polynomial F)`; the *outer* variable is `y`,
  the *inner* variable is `x`.  `Q.evalEval x y` is the value at the point `(x, y)`.
* Points are pairs `(x, y) : F × F`.
* `PolLT A B` = polynomials of degree `< A` in `x` and `< B` in `y`.
  So the paper's `Pol_{a,b}` is `PolLT (a+1) (b+1)`, and `Pol_{-1,b} = PolLT 0 (b+1) = 0`.
-/
import Mathlib

open Polynomial Polynomial.Bivariate ComplexConjugate

open scoped Classical

namespace IndexK

noncomputable section

variable {F : Type*} [Field F]

/-! ## Bivariate polynomials and point sets -/

/-- Degree in `x` (the inner variable). -/
def degX (Q : F[X][Y]) : ℕ := (Bivariate.swap Q).natDegree

/-- Polynomials of degree `< A` in `x` and `< B` in `y`. -/
def PolLT (F : Type*) [Field F] (A B : ℕ) : Submodule F F[X][Y] :=
  (Polynomial.degreeLT F[X] B).restrictScalars F ⊓
    ⨅ j : ℕ, (Polynomial.degreeLT F A).comap ((Polynomial.lcoeff F[X] j).restrictScalars F)

/-- Restriction of polynomials to functions on a finite point set. -/
def evalMap (S : Finset (F × F)) : F[X][Y] →ₗ[F] (S → F) where
  toFun Q P := Q.evalEval P.1.1 P.1.2
  map_add' Q R := by funext P; simp [evalEval_add]
  map_smul' c Q := by funext P; simp [evalEval, Polynomial.smul_eq_C_mul, smul_eq_mul]

/-- `hLT S A B` is the dimension of the space of functions on `S` induced by `PolLT A B`.
The paper's `h_S(a,b)` is `hLT S (a+1) (b+1)`. -/
def hLT (S : Finset (F × F)) (A B : ℕ) : ℕ :=
  Module.finrank F ((PolLT F A B).map (evalMap S))

/-- `ILT S A B` = polynomials in `PolLT A B` vanishing on `S`.
The paper's `I_{a,b}(S)` is `ILT S (a+1) (b+1)`. -/
def ILT (S : Finset (F × F)) (A B : ℕ) : Submodule F F[X][Y] :=
  PolLT F A B ⊓ LinearMap.ker (evalMap S)

/-- Dimension over `K = F(x)` of the `K`-span of `ILT S A B` inside `K[y]`. -/
def rK (S : Finset (F × F)) (A B : ℕ) : ℕ :=
  Module.finrank (RatFunc F)
    (Submodule.span (RatFunc F)
      ((fun Q : F[X][Y] => Q.map (algebraMap F[X] (RatFunc F))) '' (ILT S A B : Set F[X][Y])))

/-- The points of `S` on the curve `Q = 0`. -/
def zerosOn (S : Finset (F × F)) (Q : F[X][Y]) : Finset (F × F) :=
  S.filter (fun P => Q.evalEval P.1 P.2 = 0)

/-- The points of `S` off the curve `Q = 0`. -/
def nonzerosOn (S : Finset (F × F)) (Q : F[X][Y]) : Finset (F × F) :=
  S.filter (fun P => Q.evalEval P.1 P.2 ≠ 0)

/-- The points of `S` have distinct `x`-coordinates. -/
def XInj (S : Finset (F × F)) : Prop := ∀ P ∈ S, ∀ Q ∈ S, P.1 = Q.1 → P = Q

/-- The points of `S` have distinct `y`-coordinates. -/
def YInj (S : Finset (F × F)) : Prop := ∀ P ∈ S, ∀ Q ∈ S, P.2 = Q.2 → P = Q

/-- Exchange of the two coordinates of a point set. -/
def swapSet (S : Finset (F × F)) : Finset (F × F) := S.map (Equiv.prodComm F F).toEmbedding

/-- Absolutely irreducible: irreducible over the algebraic closure. -/
def AbsIrred (Ψ : F[X][Y]) : Prop :=
  Irreducible (Ψ.map (Polynomial.mapRingHom (algebraMap F (AlgebraicClosure F))))

/-! ## The hypothesis (P) -/

/-- Property (P) of the paper for a set `Γ` of `p` points of `F_p²`, where `C = {c : c^e = 1}`:
no two points of `Γ` span a line whose slope is `0`, `∞` or in `C`. -/
structure PropP (p e : ℕ) (Γ : Finset (ZMod p × ZMod p)) : Prop where
  card : Γ.card = p
  x_inj : XInj Γ
  y_inj : YInj Γ
  slope : ∀ P ∈ Γ, ∀ Q ∈ Γ, P ≠ Q → ∀ c : ZMod p, c ^ e = 1 → Q.2 - P.2 ≠ c * (Q.1 - P.1)

/-! ## Statements of the lemmas of the paper -/

/-- Lemma 4 (vanishing of power sums on a square). -/
def LemmaSquare (p k e : ℕ) [Fact p.Prime] : Prop :=
  3 ≤ k → p = k * e + 1 → ∀ Γ : Finset (ZMod p × ZMod p), PropP p e Γ →
    ∀ t ≤ e, ∀ i ≤ e, ∑ P ∈ Γ, P.1 ^ t * P.2 ^ i = 0

/-- Lemma 5: `h(a,b) + h(e-a,e-b) ≤ p`. -/
def LemmaDual (p k e : ℕ) [Fact p.Prime] : Prop :=
  3 ≤ k → p = k * e + 1 → ∀ Γ : Finset (ZMod p × ZMod p), PropP p e Γ →
    ∀ a ≤ e, ∀ b ≤ e, hLT Γ (a + 1) (b + 1) + hLT Γ (e - a + 1) (e - b + 1) ≤ p

/-- Lemma 6, with `B = β + 1` and `c(i) = hLT S (i+1) B - hLT S i B`:
(a) `c(i) = B - r_i`; (b) `c(i+1) ≤ c(i)`; (c) `c(i) = 0 → h(i-1,β) = |S|`
(for `B ≠ 0`, i.e. `β ≥ 0` as in the paper; for `B = 0` all spaces are zero and (c) would be false);
(d) `c(0) = min(|S|, β+1)` if the `y`-coordinates are distinct too. -/
def LemmaInc (F : Type*) [Field F] : Prop :=
  ∀ S : Finset (F × F), XInj S → ∀ B i : ℕ,
    (hLT S (i + 1) B + rK S (i + 1) B = hLT S i B + B) ∧
    (hLT S (i + 2) B + hLT S i B ≤ 2 * hLT S (i + 1) B) ∧
    (B ≠ 0 → hLT S (i + 1) B = hLT S i B → hLT S i B = S.card) ∧
    (YInj S → hLT S 1 B = min S.card B)

/-- Lemma 7 (resultant bound). -/
def LemmaRes (F : Type*) [Field F] : Prop :=
  ∀ G H : F[X][Y], IsRelPrime G H → ∀ S : Finset (F × F), XInj S →
    (∀ P ∈ S, G.evalEval P.1 P.2 = 0 ∧ H.evalEval P.1 P.2 = 0) →
    S.card ≤ degX G * H.natDegree + degX H * G.natDegree

/-- `σ(b) = h_S(a,b) - h_S(a-1,b)` of §5.2, with `A = a + 1`. -/
def sig (S : Finset (F × F)) (A b : ℕ) : ℕ := hLT S A (b + 1) - hLT S (A - 1) (b + 1)

/-- Lemma 15 (structure lemma), parts (1) and (2). -/
def LemmaStruct (F : Type*) [Field F] : Prop :=
  ∀ S : Finset (F × F), XInj S → ∀ a b : ℕ, ILT S (a + 1) (b + 1) ≠ ⊥ →
    (sig S (a + 1) (b + 1) ≤ sig S (a + 1) b) ∧
    (sig S (a + 1) (b + 1) = sig S (a + 1) b →
      ∃ Ψ : F[X][Y], Ψ.IsPrimitive ∧ Ψ.natDegree = sig S (a + 1) b ∧ degX Ψ ≤ a ∧
        Ψ.natDegree ≤ b ∧
        hLT S (a + 1) (b + 1) =
          (nonzerosOn S Ψ).card + degX Ψ * (b + 1 - sig S (a + 1) b) + sig S (a + 1) b * (a + 1))

/-- Proposition 17: more than half of the graph lies on a curve of low bidegree
(the inequality of the paper multiplied by 2). -/
def PropS (p k e : ℕ) [Fact p.Prime] : Prop :=
  3 ≤ k → p = k * e + 1 → 4 * k * (k - 1) ≤ e →
    ∀ Γ : Finset (ZMod p × ZMod p), PropP p e Γ →
      ∃ Γ' : Finset (ZMod p × ZMod p), (Γ' = Γ ∨ Γ' = swapSet Γ) ∧
        ∃ Ψ : (ZMod p)[X][Y], Ψ.IsPrimitive ∧ 1 ≤ degX Ψ ∧ 1 ≤ Ψ.natDegree ∧
          degX Ψ + Ψ.natDegree ≤ k ∧
          p + 1 + degX Ψ * (e + 4 - 4 * k) + Ψ.natDegree * e ≤ 2 * (zerosOn Γ' Ψ).card

/-! ## The two external results (hypotheses) -/

/-- **External result 1** (Weil's bound for character sums with polynomial argument;
Lidl–Niederreiter, *Finite Fields*, Theorem 5.41, for the prime field `F_p`):
let `χ` be a multiplicative character of order `m > 1` and `f` a monic polynomial of positive
degree that is not an `m`-th power of a polynomial; let `d` be the number of distinct roots
of `f` in an algebraic closure.  Then for every `a`,
`|∑_c χ(a f(c))| ≤ (d - 1) √p`. -/
def WeilPoly (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (χ : MulChar (ZMod p) ℂ) (f : (ZMod p)[X]), 1 < orderOf χ → f.Monic → 0 < f.natDegree →
    (¬ ∃ g : (ZMod p)[X], f = g ^ orderOf χ) → ∀ a : ZMod p,
      ‖∑ c : ZMod p, χ (a * f.eval c)‖ ≤
        (((f.rootSet (AlgebraicClosure (ZMod p))).ncard : ℝ) - 1) * Real.sqrt p

/-- A point `P` of the curve `Ψ = 0` such that `Ψ(x, y_P)` has degree `deg_x Ψ` and
only simple roots (the points of `A'` in the proof of Lemma 13). -/
def GoodPt (Ψ : F[X][Y]) (P : F × F) : Prop :=
  Ψ.evalEval P.1 P.2 = 0 ∧ (Ψ.eval (C P.2)).natDegree = degX Ψ ∧ (Ψ.eval (C P.2)).Separable

/-- **External result 2** (Weil's bound for a multiplicative character sum along a curve,
in the form used in the proof of Lemma 13).  It packages Theorem 9 of the paper
(Perel'muter 1969, Theorem 1, together with the Hasse–Weil bound), Castelnuovo's genus
inequality `g ≤ (α-1)(β-1)` and the standard facts on places of the function field of a
plane curve, for an absolutely irreducible `Ψ` of bidegree `(α, β)`, `α ≥ 2`, `β ≥ 1`,
`α, β < p`:

there is a finite set `𝒬` (the rational places at which `x` and `y` have no pole) with a map
`pt : 𝒬 → F_p²` to the points of the curve such that
* `|𝒬| ≤ p + 1 + 2(α-1)(β-1)√p`;
* over every good point `P` there is exactly one element of `𝒬`;
* for a non-trivial character `χ` and good points `P, P'` with different `x`- and different
  `y`-coordinates, such that `Ψ(x, y_P)` has a root other than `x_P` and `x_{P'}`
  (i.e. not (`α = 2` and `Ψ(x_{P'}, y_P) = 0`)), the sum over `𝒬` of
  `χ((y - y_P)(x - x_{P'}) / ((x - x_P)(y - y_{P'})))` is at most `2αβ√p + α + β` in absolute
  value (terms where one of the four factors vanishes are zero). -/
def CurveWeil (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ Ψ : (ZMod p)[X][Y], AbsIrred Ψ → 2 ≤ degX Ψ → 1 ≤ Ψ.natDegree → degX Ψ < p →
    Ψ.natDegree < p →
    ∃ (𝒬 : Type) (_ : Fintype 𝒬) (pt : 𝒬 → ZMod p × ZMod p),
      (∀ Q, Ψ.evalEval (pt Q).1 (pt Q).2 = 0) ∧
      ((Fintype.card 𝒬 : ℝ) ≤
        p + 1 + 2 * ((degX Ψ : ℝ) - 1) * ((Ψ.natDegree : ℝ) - 1) * Real.sqrt p) ∧
      (∀ P, GoodPt Ψ P → ∃! Q, pt Q = P) ∧
      ∀ χ : MulChar (ZMod p) ℂ, χ ≠ 1 → ∀ P P' : ZMod p × ZMod p,
        GoodPt Ψ P → GoodPt Ψ P' → P.1 ≠ P'.1 → P.2 ≠ P'.2 →
        ¬ (degX Ψ = 2 ∧ Ψ.evalEval P'.1 P.2 = 0) →
        ‖∑ Q, χ ((pt Q).2 - P.2) * conj (χ ((pt Q).1 - P.1)) *
            conj (χ ((pt Q).2 - P'.2)) * χ ((pt Q).1 - P'.1)‖ ≤
          2 * (degX Ψ : ℝ) * Ψ.natDegree * Real.sqrt p + degX Ψ + Ψ.natDegree

/-! ## Statements depending on the external results -/

/-- Lemma 8 (Weil's bound for a rational function `R = A / B`). -/
def LemmaW (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ χ : MulChar (ZMod p) ℂ, χ ≠ 1 → ∀ A B : (ZMod p)[X], IsCoprime A B →
    (∃ z : AlgebraicClosure (ZMod p),
      ¬ (orderOf χ ∣ (A.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))).rootMultiplicity z)
      ∨ ¬ (orderOf χ ∣
          (B.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))).rootMultiplicity z)) →
    ∀ Z : Finset (AlgebraicClosure (ZMod p)),
      (∀ z, ((A * B).map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))).IsRoot z → z ∈ Z) →
      ‖∑ t ∈ Finset.univ.filter
            (fun t : ZMod p => algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) t ∉ Z),
          χ (A.eval t / B.eval t)‖ ≤ ((Z.card : ℝ) - 1) * Real.sqrt p

/-- Lemma 10 (lines): a line `a x + b y + c = 0` contains all of `Γ` or fewer than
`2k²√p + 4k²` points of `Γ`. -/
def LemmaL (p k e : ℕ) [Fact p.Prime] : Prop :=
  2 ≤ k → p = k * e + 1 → ∀ Γ : Finset (ZMod p × ZMod p), PropP p e Γ →
    ∀ a b c : ZMod p, (a ≠ 0 ∨ b ≠ 0) →
      (∀ P ∈ Γ, a * P.1 + b * P.2 + c = 0) ∨
      (((Γ.filter (fun P => a * P.1 + b * P.2 + c = 0)).card : ℝ) <
        2 * (k : ℝ) ^ 2 * Real.sqrt p + 4 * (k : ℝ) ^ 2)

/-- Lemma 12 (hyperbolas). -/
def LemmaH (p k e : ℕ) [Fact p.Prime] : Prop :=
  2 ≤ k → p = k * e + 1 → ∀ Γ : Finset (ZMod p × ZMod p), PropP p e Γ →
    ∀ x₀ y₀ D : ZMod p, D ≠ 0 →
      (((Γ.filter (fun P => (P.1 - x₀) * (P.2 - y₀) = D)).card : ℝ) <
        (4 * (k : ℝ) ^ 2 + 4 * k) * Real.sqrt p)

/-- Lemma 13 (other curves). -/
def LemmaX (p k e : ℕ) [Fact p.Prime] : Prop :=
  2 ≤ k → p = k * e + 1 → ∀ Γ : Finset (ZMod p × ZMod p), PropP p e Γ →
    ∀ Ψ : (ZMod p)[X][Y], AbsIrred Ψ → 1 ≤ degX Ψ → 1 ≤ Ψ.natDegree →
      ¬ (degX Ψ = 1 ∧ Ψ.natDegree = 1) → degX Ψ < p → Ψ.natDegree < p →
      (((zerosOn Γ Ψ).card : ℝ) ≤
        ((k : ℝ) - 1) ^ 2 *
            (2 * (degX Ψ : ℝ) * Ψ.natDegree * Real.sqrt p + degX Ψ + Ψ.natDegree) +
          ((k : ℝ) - 1) *
            Real.sqrt (2 * (p + 1 +
              2 * ((degX Ψ : ℝ) - 1) * ((Ψ.natDegree : ℝ) - 1) * Real.sqrt p)) +
          2 * (degX Ψ : ℝ) * Ψ.natDegree + 2)

/-- Reduction to absolutely irreducible factors (used in the proof of Theorem 1, §6):
the points of `S` on `Ψ = 0` lie, up to at most `α + β + 2αβ` exceptions, on the curves of a
list `T` of absolutely irreducible polynomials over `F_p` of positive degree in both variables,
whose bidegrees add up to at most the bidegree `(α, β)` of `Ψ`. -/
def LemmaFactor (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ Ψ : (ZMod p)[X][Y], Ψ ≠ 0 → ∀ S : Finset (ZMod p × ZMod p), XInj S → YInj S →
    ∃ T : List (ZMod p)[X][Y],
      (∀ Θ ∈ T, AbsIrred Θ ∧ 1 ≤ degX Θ ∧ 1 ≤ Θ.natDegree) ∧
      (T.map degX).sum ≤ degX Ψ ∧ (T.map Polynomial.natDegree).sum ≤ Ψ.natDegree ∧
      (zerosOn S Ψ).card ≤
        degX Ψ + Ψ.natDegree + 2 * degX Ψ * Ψ.natDegree +
          (T.map (fun Θ => (zerosOn S Θ).card)).sum

/-- Theorem 1 of the paper. -/
def Theorem1 (p k : ℕ) [Fact p.Prime] : Prop :=
  3 ≤ k → k ∣ p - 1 → k ^ 10 < p → ∀ f : ZMod p → ZMod p,
    (∀ c : ZMod p, (c = 0 ∨ c ^ ((p - 1) / k) = 1) →
      Function.Bijective (fun x => f x - c * x)) →
    ∃ a b : ZMod p, ∀ x, f x = a * x + b

end

end IndexK
