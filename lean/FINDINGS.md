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

---

# Second round (Theorem 2, index 2 and 3, Theorem 3)

Numbering of the sixth version of main.tex. **No error was found** in §7, §8, the section on
planes, or Appendix A; all 52 rows of the appendix are accepted by the Lean kernel. The items
below are steps that are brief, or not needed, or done differently in Lean.

## Steps used without proof (correct)

15. **Planes.** "T acts regularly on the p affine points of v" needs: an elation fixing an affine
    point is the identity, and |T| = p = number of affine points of v. "θ is an injective
    homomorphism" needs: a collineation fixing all affine points is the identity. "k is an
    integer" and "C = θ(H) is the subgroup of index k" need Lagrange in F_p^* and that x^n = 1 has
    at most n roots. All are proved in `Plane/Geom.lean`, `Plane/Coord.lean`.
16. **Proposition 24, II-b.** Lemma 21(1) needs v ≤ a+1; here it holds because v_i ≤ b-1 ≤ a.

## Not needed

17. **Lemma 19.** S and T need not be disjoint.
18. **Lemma 21 (4)** is not needed anywhere: the statement on lines of Lemma 25 (≥ 2e points off
    a line not containing Γ) is stronger and is used instead (in Lemma 22 and Proposition 24).
    In Lemma 21(1) only e ≠ 5 is used of "e = 4 or e ≥ 7". Lemma 21(2) uses only p odd, distinct
    x-coordinates and Prim; the discriminant is non-zero by a direct argument (if its three
    coefficients vanish, A and B have a common root), no irreducibility over F_p(x).
19. **Lemma 22.** Lemma 20(b) and Lemma 6(b) are not needed: Lemma 20(a) on J ∩ Z(Φ') gives
    dim I_{1,b-1}(J ∩ Z(Φ')) = b - v', which with dim I_{1,b-1}(J) = b-1 forces v' = 1 and
    Φ' ∈ I_{1,b-1}(J). Works for every e ≥ 4.
20. **Proposition 24, first part.** The distinction Case I / Case II is not needed: the Case II
    argument never uses I_{1,b} = 0 and covers Case I (deg_x Ψ = 1 gives the line). Lemma 6(b)
    is not needed for I_{2,b} ≠ 0.
21. **Proposition 24, II-a, w = 2.** `Box` and w ≤ b are not used. "Δ is not a square" without
    Gauss's lemma: if Δ = G₁², then 4b₂Ψ = (2b₂y + b₁ - G₁)(2b₂y + b₁ + G₁) and the prime Ψ
    divides a non-zero factor of y-degree ≤ 1.
22. **Proposition 24, II-b.** The sentence "If Z(Φ_i) is a line, then n_i ≤ e and ... neither is
    a line" is not needed (a line with ≤ e points satisfies every bound used afterwards; the Lean
    proof never shows that both curves are hyperbolas). "Lemma 19 twice" works with
    V = Pol_{a-1,b-1} and Φ = Φ₂ in the second application, without the space Φ₁·Pol_{a-1,b-1}.
23. **Lemma 26 (two lines).** (a) In "there is a point of Γ on L₁ ∩ L₂", case c₁ ≠ c₂, Newton's
    identities are not needed: after translating the common point to the origin, the point of Γ
    with x = 0 is on one of the lines, so it is the origin. (b) "B is the set of squares or
    non-squares", the set A and |A| = 2e are not needed: it suffices that x^{2e} is constant on B.
    (c) In the case c₂ = -c₁, the parity of e is not needed (3 ∈ R needs only e ≥ 4).
24. **Lemma 27.** No translation is needed; (∗) can be applied to the values x - x₀ on Γ ∩ H, so
    "D/U is again a union of two cosets" and the description of the x-coordinates on L are not
    needed (Σ over Γ∩L = Σ over Γ − Σ over Γ∩H). Only e ≥ 3 is used.
25. **Proposition 28.** "t ≥ 1" is not needed. **Proposition 29.** The separate exclusion of
    v = 0 is not needed: Lemma 25(2) gives Γ ⊆ Z(Φ) for every v ≥ 0, and v = 0 gives a vertical
    line, impossible for a graph.
26. **Planes.** "We may assume p odd" is not needed (the argument works for p = 2). The count
    "p functions" is never used (the hypothesis |𝓕| = p of `Theorem3Fun` is unused); for k = 1:
    with c = φ(1), φ - c·id vanishes at 0 and 1, so φ = c·id. That every slope occurs is not
    needed for the isomorphism (a counting argument gives surjectivity).

## Different route in Lean, same statement

27. **Lemma 20.** Surjectivity of ε by induction on a' (if deg g ≤ m+v, m ≥ v-1, then
    g = B·h + A·h' with deg h, h' ≤ m), not by the dimension of the kernel; "ε(Q) = 0 ⇒ Φ | Q"
    from B^{a'}Q ≡ ε(Q) mod Φ and the coprimality of Φ and B, without Gauss's lemma.
28. **Lemma 23 (quartic).** With the polynomial f = 2Δ^{(p+3)/2} - 2Δ² - uΔΔ' (u = x^p - x), which
    vanishes to order 2 on F_p, f = u²q, deg q ≤ 6; then 4q = 2ΔΔ'' - Δ'² and 2Δq' = 3Δ'q, so
    q² = cΔ³. This route works for p ≥ 13; the Lean statement has p ≥ 17 as in the paper.
29. **(∗) and Lemma 21(3).** Without a generator: ι with ι² = -1, and u^e ∈ {1, -1, ι, -ι}.
30. **Appendix A.** Checked as written; the checker verifies in addition that every listed point
    is allowed (the lists are exactly the allowed points).
