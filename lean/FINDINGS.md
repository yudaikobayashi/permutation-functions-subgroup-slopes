# Findings about the paper made during the formalization

main.tex was not edited. **No error was found in the proof of Theorem 1.** The items below are
places where the text is brief, hypotheses that turned out not to be needed, and places where
the Lean proof takes a different route.

## Places where the paper is brief (correct, but a step is left implicit)

1. **Lemma 8.** "F is not of the form cG^m" uses that A and B have no common root, and for a root
   of B that gcd(m, m-1) = 1. The case AB = 0 is excluded only because 𝒵 is finite.
2. **Lemma 13, good points.** "Ψ irreducible in F̄(y)[x] and α < p, so separable and Δ ≠ 0" is
   short. The Lean proof does not use the discriminant: if Ψ(x, y₀) is not separable, Ψ and ∂Ψ/∂x
   have a common zero over the closure; they are coprime (Ψ irreducible, ∂Ψ/∂x ≠ 0 of smaller
   x-degree because 0 < α < p), and Lemma 7 with x and y exchanged gives at most αβ + (α-1)β such
   y₀. With the ≤ β zeros of the leading coefficient this is the paper's 2αβ.
3. **Proposition 17.** T = (p-1)/2 uses that p is odd; in the proposition this follows from
   e ≥ 4k(k-1).
4. **Lemma 6** needs β ≥ 0 for part (c) (as the paper has it). The first Lean transcription
   quantified over B = β+1 including B = 0, where (c) is false; this was an error of the
   transcription, found by the proving agent and corrected in `Defs.lean` (`B ≠ 0 →`).

## Hypotheses or steps that are not needed

5. **Lemma 6.** Parts (a) and (b) do not need distinct x-coordinates; only (c) does.
6. **Lemma 7.** The reduction to "G and H of positive degree in y" is needed only when both
   y-degrees are 0.
7. **Lemma 10.** Case (i) never arises in explicit coordinates, and the sub-case "a₁a₂ ≠ 0" of
   (iii) is not needed: taking as the exceptional P' the point with x_{P'} = x_P + w_P/λ
   (w_P = y_P - λx_P - ν), every other P' gives a denominator t^k - b with b ≠ 0. Identity (eq:L1)
   is needed only for one fixed P. With 𝒵 = roots of AB (without 0), |𝒵| ≤ 2k.
8. **Lemma 12.** The three bad cases (A), (B), (C) are one condition: P' = (D/a, D/b) for
   P = (b, a), with the convention x/0 = 0. Lemma 8 is needed only for polynomials (B = 1), using
   ω(1/y) = ω(y)^{k-1}. The strict inequalities |W_P| < w₁ and |W_P ∩ W_{P'}| < I₁ are needed only
   as ≤. For j' ≥ 1, c = 1 suffices (points Q_u, Q_{-D/u}, u ∈ {1, 2} with u² ≠ -D).
9. **Lemma 13.** The symmetry of "good pair" (g_{P',P} = 1/g_{P,P'}) is not needed: an entry of
   MM* is bounded if the condition holds for (P,P') or for (P',P), and for each P at most one P'
   fails both. β < p is used only to quote Theorem 9. The spectral norm can be replaced by the
   Cauchy–Schwarz inequality, with the same constant.
10. **Lemma 15.** Of Lemma 6 only (a) for S and (a), (c) for E are used.
11. **§6.** The second bullet point (Frobenius orbit of Φ₁, "Φ is a constant times the product of
    the conjugates", r ≥ 2) and the remark "no factor in F_p[x]" are not needed if Ψ is factored
    directly over the algebraic closure: an irreducible factor θ there, normalized, is either
    fixed by Frobenius (then it has coefficients in F_p and is absolutely irreducible over F_p),
    or coprime to its Frobenius conjugate, and Lemma 7 gives ≤ 2ab points. This gives the constant
    2αs ≤ k²/2 instead of k²/8, and ≤ α + s ≤ k for factors in one variable; the final inequality
    holds for p > k^10 all the same. No single factor has to be chosen by pigeonhole.

## Different route in Lean, same statement

12. **Lemma 4.** Orthogonality (sum over the powers of an element of order e) in place of "a
    polynomial of degree < e vanishing on C".
13. **Lemma 6(a).** r_i = dim K_i by comparing increments (both sequences start at 0, the
    increments satisfy r_i - r_{i-1} ≤ dim K_i - dim K_{i-1}, and both equal β+1 for i ≥ |S|),
    in place of the minimal-degree-sum argument.
14. **Lemma 14** is proved for z = 1 (subspaces of K[y]_{<d}); the degree of Θ is recovered in
    Lemma 15.

## Status of Theorem 9 in the formalization

The formal hypothesis `CurveWeil` is not Theorem 9 but its consequence for the functions
g_{P,P'}; see STATUS.md. The derivation of `CurveWeil` from Theorem 9, Castelnuovo's inequality
and the facts on places is the one part of the proof of Theorem 1 that is checked on paper only.
