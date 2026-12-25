/-
Definitions and statements for the formalization of Theorem 2 (index four), Propositions 27
and 28 (indices two and three) and Theorem 3 (planes) of the paper.

As in `IndexK/Defs.lean`, this file contains only definitions and the *statements*
(`Prop`-valued `def`s) of the lemmas; the proofs are in the other files of `IndexK/Index4/`.

Conventions: see `IndexK/Defs.lean`.  In `F[X][Y]` the outer variable is `y`, the inner is `x`.
`e/2` is the paper's `a = ⌊e/2⌋` and `e - e/2` is the paper's `b = ⌈e/2⌉` (§7).
-/
import IndexK.Defs

open Polynomial Polynomial.Bivariate

open scoped Classical

namespace IndexK

noncomputable section

variable {F : Type*} [Field F]

/-! ## Lines, hyperbolas, polynomials of degree one in `x` -/

/-- The polynomial `A(y) + x B(y)` (§7.1). -/
def phi (A B : F[X]) : F[X][Y] := A.map C + C X * B.map C

theorem evalEval_phi (A B : F[X]) (x y : F) :
    (phi A B).evalEval x y = A.eval y + x * B.eval y := by
  have h : ∀ G : F[X], (G.map (C : F →+* F[X])).evalEval x y = G.eval y := by
    intro G
    induction G using Polynomial.induction_on' with
    | add p q hp hq => rw [Polynomial.map_add, evalEval_add, hp, hq, eval_add]
    | monomial n a =>
      rw [Polynomial.map_monomial, ← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial,
        evalEval_mul, evalEval_pow, evalEval_C, evalEval_X, eval_C, eval_mul, eval_pow, eval_C,
        eval_X]
  rw [phi, evalEval_add, evalEval_mul, evalEval_C, eval_X, h, h]

/-- `A(y) + x B(y)` is "primitive of bidegree `(1, v)`" (§7.1): `B ≠ 0`, `gcd(A, B) = 1`,
`v = max(deg A, deg B)`. -/
def Prim (A B : F[X]) (v : ℕ) : Prop :=
  B ≠ 0 ∧ IsCoprime A B ∧ max A.natDegree B.natDegree = v

/-- The point `P` lies on the line `a x + b y + c = 0`. -/
def OnLine (a b c : F) (P : F × F) : Prop := a * P.1 + b * P.2 + c = 0

/-- The point `P` lies on the hyperbola `(x - x₀)(y - y₀) = D`. -/
def OnHyp (x₀ y₀ D : F) (P : F × F) : Prop := (P.1 - x₀) * (P.2 - y₀) = D

/-- `S` is contained in a line. -/
def InLine (S : Finset (F × F)) : Prop :=
  ∃ a b c : F, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ P ∈ S, OnLine a b c P

/-- `S` is contained in a hyperbola `(x - x₀)(y - y₀) = D`, `D ≠ 0`. -/
def InHyp (S : Finset (F × F)) : Prop :=
  ∃ x₀ y₀ D : F, D ≠ 0 ∧ ∀ P ∈ S, OnHyp x₀ y₀ D P

/-! ## Statements valid for all `k` -/

/-- The statement "`f - c id` bijective for all `c ∈ C ∪ {0}` implies `f` affine", for the
subgroup `C = {c : c^((p-1)/k) = 1}` of index `k`. -/
def IndexStmt (p k : ℕ) [Fact p.Prime] : Prop :=
  k ∣ p - 1 → ∀ f : ZMod p → ZMod p,
    (∀ c : ZMod p, (c = 0 ∨ c ^ ((p - 1) / k) = 1) →
      Function.Bijective (fun x => f x - c * x)) →
    ∃ a b : ZMod p, ∀ x, f x = a * x + b

/-- Lemma 4 for `k ≥ 2`: `M_{t,i} = 0` for `t, i ≤ e`, `t + i ≤ p - 2`. -/
def LemmaSquare2 (p k e : ℕ) [Fact p.Prime] : Prop :=
  2 ≤ k → p = k * e + 1 → ∀ Γ : Finset (ZMod p × ZMod p), PropP p e Γ →
    ∀ t ≤ e, ∀ i ≤ e, t + i ≤ p - 2 → ∑ P ∈ Γ, P.1 ^ t * P.2 ^ i = 0

/-- Lemma 24 (points off a curve), with the statement on lines. -/
def LemmaE (p k e : ℕ) [Fact p.Prime] : Prop :=
  3 ≤ k → p = k * e + 1 → ∀ Γ : Finset (ZMod p × ZMod p), PropP p e Γ →
    (∀ α ≤ e, ∀ β ≤ e, ∀ Q ∈ PolLT (ZMod p) (α + 1) (β + 1),
      (∀ g ∈ PolLT (ZMod p) (e - α + 1) (e - β + 1),
        ∑ P ∈ Γ, Q.evalEval P.1 P.2 * g.evalEval P.1 P.2 = 0) ∧
      ((nonzerosOn Γ Q).Nonempty → 2 * e + 2 ≤ (nonzerosOn Γ Q).card + α + β)) ∧
    (∀ a b c : ZMod p, (a ≠ 0 ∨ b ≠ 0) → ¬ (∀ P ∈ Γ, OnLine a b c P) →
      2 * e ≤ (Γ.filter (fun P => ¬ OnLine a b c P)).card)

/-- Lemma 19. -/
def LemmaF (F : Type*) [Field F] : Prop :=
  ∀ S T : Finset (F × F), Disjoint S T → ∀ V : Submodule F F[X][Y],
    (Module.finrank F (V.map (evalMap S)) +
        Module.finrank F ((V ⊓ LinearMap.ker (evalMap S)).map (evalMap T)) ≤
      Module.finrank F (V.map (evalMap (S ∪ T)))) ∧
    (∀ Φ : F[X][Y], (∀ P ∈ S, Φ.evalEval P.1 P.2 = 0) → (∀ P ∈ T, Φ.evalEval P.1 P.2 ≠ 0) →
      ∀ W : Submodule F F[X][Y], (∀ Q ∈ W, Φ * Q ∈ V) →
        Module.finrank F (W.map (evalMap T)) ≤
          Module.finrank F ((V ⊓ LinearMap.ker (evalMap S)).map (evalMap T)))

/-- Lemma 20, for a set `S` of points of the curve `Φ = 0` with distinct `y`-coordinates. -/
def LemmaC1 (F : Type*) [Field F] : Prop :=
  ∀ (A B : F[X]) (v : ℕ), Prim A B v → 1 ≤ v → ∀ S : Finset (F × F), YInj S →
    (∀ P ∈ S, (phi A B).evalEval P.1 P.2 = 0) → ∀ a' b' : ℕ, v ≤ b' + 1 →
      hLT S (a' + 1) (b' + 1) = min S.card (a' * v + b' + 1) ∧
      ∀ Q ∈ PolLT F (a' + 1) (b' + 1), ¬ phi A B ∣ Q → (zerosOn S Q).card ≤ a' * v + b'

/-- A polynomial of degree one in `x` and at most `b` in `y` is `G(y) Φ` with `Φ` primitive of
bidegree `(1, v)`, `deg G + v ≤ b` (used in Lemma 22, Propositions 23 and 28). -/
def LemmaFac1 (F : Type*) [Field F] : Prop :=
  ∀ (b : ℕ) (Q : F[X][Y]), Q ∈ PolLT F 2 (b + 1) → degX Q ≠ 0 →
    ∃ (G A B : F[X]) (v : ℕ), G ≠ 0 ∧ Prim A B v ∧ Q = G.map C * phi A B ∧ G.natDegree + v ≤ b

/-- A primitive polynomial of bidegree `(1,1)` defines a line of slope `≠ 0, ∞` or a hyperbola,
and every such line is of this form. -/
def LemmaBridge (F : Type*) [Field F] : Prop :=
  (∀ A B : F[X], Prim A B 1 →
    (∃ a b c : F, a ≠ 0 ∧ b ≠ 0 ∧ ∀ x y, (phi A B).evalEval x y = a * x + b * y + c) ∨
    (∃ x₀ y₀ D m : F, D ≠ 0 ∧ m ≠ 0 ∧
      ∀ x y, (phi A B).evalEval x y = m * ((x - x₀) * (y - y₀) - D))) ∧
  (∀ a b c : F, a ≠ 0 → b ≠ 0 →
    ∃ A B : F[X], Prim A B 1 ∧ ∀ x y, (phi A B).evalEval x y = a * x + b * y + c)

/-! ## Index four, `p ≥ 17` (`p = 4e + 1`, `e ≥ 4`) -/

/-- Inequality (7.1) of the paper: `h(a, b) ≤ 2e`. -/
def Box (e : ℕ) (Γ : Finset (F × F)) : Prop := hLT Γ (e / 2 + 1) (e - e / 2 + 1) ≤ 2 * e

/-- Lemma 21 (1), (2). -/
def LemmaA12 (p e : ℕ) [Fact p.Prime] : Prop :=
  p = 4 * e + 1 → 4 ≤ e → ∀ Γ : Finset (ZMod p × ZMod p), PropP p e Γ →
    ∀ (A B : (ZMod p)[X]) (v : ℕ), Prim A B v →
      (3 ≤ v → v ≤ e / 2 + 1 → (zerosOn Γ (phi A B)).card ≤ 2 * e) ∧
      (v = 2 → (zerosOn Γ (phi A B)).card ≤ 2 * e + 2)

/-- Lemma 21 (3). -/
def LemmaA3 (p e : ℕ) [Fact p.Prime] : Prop :=
  p = 4 * e + 1 → 2 ≤ e → ∀ Γ : Finset (ZMod p × ZMod p), PropP p e Γ →
    ∀ x₀ y₀ D : ZMod p, D ≠ 0 → (Γ.filter (fun P => OnHyp x₀ y₀ D P)).card ≤ 2 * e

/-- Statement (∗) of §7.1.  The coset of `u ≠ 0` modulo `C` is determined by `u ^ e`. -/
def Star (p e : ℕ) [Fact p.Prime] : Prop :=
  p = 4 * e + 1 → ∀ V : Finset (ZMod p), (0 : ZMod p) ∉ V → ∀ d : ZMod p, d ≠ 0 →
    (∀ u ∈ V, ∀ u' ∈ V, u ≠ u' → (u * u') ^ e ≠ d ^ e) →
    (∃ w : ZMod p, (V.filter (fun u => u ^ e ≠ w ^ e)).card ≤ 2) ∨
    (∃ w w' : ZMod p, ∀ u ∈ V, u ^ e = w ^ e ∨ u ^ e = w' ^ e)

/-- The conclusion of Proposition 23. -/
def TwoConcl (e : ℕ) (Γ : Finset (F × F)) : Prop :=
  ∃ a b c : F, (a ≠ 0 ∨ b ≠ 0) ∧ e + 1 ≤ (Γ.filter (fun P => OnLine a b c P)).card ∧
    e + 1 ≤ (Γ.filter (fun P => ¬ OnLine a b c P)).card ∧
    (InLine (Γ.filter (fun P => ¬ OnLine a b c P)) ∨
      InHyp (Γ.filter (fun P => ¬ OnLine a b c P)))

/-- Lemma 22. -/
def LemmaB (p e : ℕ) [Fact p.Prime] : Prop :=
  p = 4 * e + 1 → 4 ≤ e → ∀ Γ : Finset (ZMod p × ZMod p), PropP p e Γ → Box e Γ →
    ∀ a b c : ZMod p, (a ≠ 0 ∨ b ≠ 0) →
      e + 1 ≤ (Γ.filter (fun P => OnLine a b c P)).card → ¬ (∀ P ∈ Γ, OnLine a b c P) →
      e + 1 ≤ (Γ.filter (fun P => ¬ OnLine a b c P)).card ∧
      (InLine (Γ.filter (fun P => ¬ OnLine a b c P)) ∨
        InHyp (Γ.filter (fun P => ¬ OnLine a b c P)))

/-- Proposition 23, first part of the proof (up to (7.2)): there is `Ψ` of bidegree `(2, w)`,
`1 ≤ w ≤ b`, without non-constant factors in `F_p[x]` or `F_p[y]`, vanishing at
`≥ p - (b - w)` points of `Γ`. -/
def PropTwoRed (p e : ℕ) [Fact p.Prime] : Prop :=
  p = 4 * e + 1 → 4 ≤ e → ∀ Γ : Finset (ZMod p × ZMod p), PropP p e Γ → Box e Γ →
    ¬ InLine Γ →
    ∃ Ψ : (ZMod p)[X][Y], degX Ψ = 2 ∧ 1 ≤ Ψ.natDegree ∧ Ψ.natDegree ≤ e - e / 2 ∧
      Ψ.IsPrimitive ∧ (Bivariate.swap Ψ).IsPrimitive ∧
      p + Ψ.natDegree ≤ (zerosOn Γ Ψ).card + (e - e / 2)

/-- Proposition 23, case II-a, `w = 1` and `w ≥ 3`. -/
def PropTwoIrrA (p e : ℕ) [Fact p.Prime] : Prop :=
  p = 4 * e + 1 → 4 ≤ e → ∀ Γ : Finset (ZMod p × ZMod p), PropP p e Γ → Box e Γ →
    ∀ Ψ : (ZMod p)[X][Y], Irreducible Ψ → degX Ψ = 2 →
      (Ψ.natDegree = 1 ∨ 3 ≤ Ψ.natDegree) → Ψ.natDegree ≤ e - e / 2 →
      p + Ψ.natDegree ≤ (zerosOn Γ Ψ).card + (e - e / 2) → False

/-- Proposition 23, case II-a, `w = 2`. -/
def PropTwoIrrW (p e : ℕ) [Fact p.Prime] : Prop :=
  p = 4 * e + 1 → 4 ≤ e → ∀ Γ : Finset (ZMod p × ZMod p), PropP p e Γ → Box e Γ →
    ∀ Ψ : (ZMod p)[X][Y], Irreducible Ψ → degX Ψ = 2 → Ψ.natDegree = 2 →
      p + 2 ≤ (zerosOn Γ Ψ).card + (e - e / 2) → False

/-- Proposition 23, case II-b. -/
def PropTwoIIb (p e : ℕ) [Fact p.Prime] : Prop :=
  p = 4 * e + 1 → 4 ≤ e → ∀ Γ : Finset (ZMod p × ZMod p), PropP p e Γ → Box e Γ →
    ¬ InLine Γ →
    ∀ Ψ : (ZMod p)[X][Y], ¬ Irreducible Ψ → degX Ψ = 2 → 1 ≤ Ψ.natDegree →
      Ψ.natDegree ≤ e - e / 2 → Ψ.IsPrimitive → (Bivariate.swap Ψ).IsPrimitive →
      p + Ψ.natDegree ≤ (zerosOn Γ Ψ).card + (e - e / 2) → TwoConcl e Γ

/-- Proposition 23. -/
def PropTwo (p e : ℕ) [Fact p.Prime] : Prop :=
  p = 4 * e + 1 → 4 ≤ e → ∀ Γ : Finset (ZMod p × ZMod p), PropP p e Γ → Box e Γ →
    ¬ InLine Γ → TwoConcl e Γ

/-- Lemma 25 (two lines). -/
def LemmaT1 (p e : ℕ) [Fact p.Prime] : Prop :=
  p = 4 * e + 1 → 4 ≤ e → ∀ Γ : Finset (ZMod p × ZMod p), PropP p e Γ →
    ∀ a₁ b₁ c₁ a₂ b₂ c₂ : ZMod p, (a₁ ≠ 0 ∨ b₁ ≠ 0) → (a₂ ≠ 0 ∨ b₂ ≠ 0) →
      (∀ P ∈ Γ, OnLine a₁ b₁ c₁ P ∨ OnLine a₂ b₂ c₂ P) →
      (∀ P ∈ Γ, OnLine a₁ b₁ c₁ P) ∨ (∀ P ∈ Γ, OnLine a₂ b₂ c₂ P)

/-- Lemma 26 (a line and a hyperbola). -/
def LemmaT2 (p e : ℕ) [Fact p.Prime] : Prop :=
  p = 4 * e + 1 → 4 ≤ e → ∀ Γ : Finset (ZMod p × ZMod p), PropP p e Γ →
    ∀ a b c : ZMod p, (a ≠ 0 ∨ b ≠ 0) → ∀ x₀ y₀ D : ZMod p, D ≠ 0 →
      (∀ P ∈ Γ, OnLine a b c P ∨ OnHyp x₀ y₀ D P) → ∀ P ∈ Γ, OnLine a b c P

/-- Theorem 2 for `p ≥ 17`, for point sets. -/
def Thm2Big (p e : ℕ) [Fact p.Prime] : Prop :=
  p = 4 * e + 1 → 4 ≤ e → ∀ Γ : Finset (ZMod p × ZMod p), PropP p e Γ → InLine Γ

/-! ## The primes 5 and 13 -/

/-- Theorem 2 for `p = 5` (`e = 1`, `C = {1}`). -/
def Thm2P5 : Prop :=
  ∀ f : ZMod 5 → ZMod 5,
    (∀ c : ZMod 5, (c = 0 ∨ c ^ 1 = 1) → Function.Bijective (fun x => f x - c * x)) →
    ∃ a b : ZMod 5, ∀ x, f x = a * x + b

/-- Theorem 2 for `p = 13` (`e = 3`, `C = {1, 3, 9}`); Appendix A. -/
def Thm2P13 : Prop :=
  ∀ f : ZMod 13 → ZMod 13,
    (∀ c : ZMod 13, (c = 0 ∨ c ^ 3 = 1) → Function.Bijective (fun x => f x - c * x)) →
    ∃ a b : ZMod 13, ∀ x, f x = a * x + b

/-! ## Theorem 3, as a statement on functions (§9) -/

/-- The statement on the family `𝓕` of functions to which the proof of Theorem 3 reduces:
`p` functions `F_p → F_p` vanishing at `0`, among them `0` and `id`, with bijective differences,
closed under multiplication by the subgroup `C` of index `k`; if `k ≤ 4` or `p > k^10`, they are
all of the form `x ↦ λ x`. -/
def Theorem3Fun (p k : ℕ) [Fact p.Prime] : Prop :=
  k ∣ p - 1 → (k ≤ 4 ∨ k ^ 10 < p) → ∀ 𝓕 : Finset (ZMod p → ZMod p), 𝓕.card = p →
    (fun _ => (0 : ZMod p)) ∈ 𝓕 → (fun x => x) ∈ 𝓕 → (∀ φ ∈ 𝓕, φ 0 = 0) →
    (∀ φ ∈ 𝓕, ∀ ψ ∈ 𝓕, φ ≠ ψ → Function.Bijective (fun x => φ x - ψ x)) →
    (∀ c : ZMod p, c ^ ((p - 1) / k) = 1 → ∀ φ ∈ 𝓕, (fun x => c * φ x) ∈ 𝓕) →
    ∀ φ ∈ 𝓕, ∃ l : ZMod p, ∀ x, φ x = l * x

end

end IndexK
