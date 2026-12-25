/-
Theorem 3 of the paper (planes; §9).

* `IndexK.Plane.theorem3Fun` (in `Plane/Fun.lean`): the statement on functions, `Theorem3Fun p k`.
* `IndexK.Plane.theorem3`: the geometric theorem.  A projective plane is Mathlib's
  `Configuration.ProjectivePlane P L`; a collineation is a pair of permutations of the points and
  of the lines preserving incidence; `centralCollineations c a` is the group of collineations
  fixing every point of the line `a` and every line through the point `c` (elations if `c ∈ a`,
  homologies if `c ∉ a`); `(P₀, ℓ)`-transitive means that this group has `order P L` elements;
  `PG(2, p)` is Mathlib's model `Configuration.ofField`: points and lines are both
  `ℙ (ZMod p) (Fin 3 → ZMod p)`, incidence is "dot product zero".

The parts are `Plane/Fun.lean` (last paragraph of §9), `Plane/Geom.lean` and `Plane/Coord.lean`
(paragraphs 1-3 of §9) and `Plane/Iso.lean` (the last sentence of §9).  No hypothesis `p` odd is
needed.
-/
import IndexK.Index4.Plane.Fun
import IndexK.Index4.Plane.Coord
import IndexK.Index4.Plane.Iso

open Polynomial Polynomial.Bivariate

open scoped Classical

namespace IndexK

namespace Plane

open Configuration

open scoped LinearAlgebra.Projectivization

/-- **Theorem 3.**  Let `Π = (P, L)` be a projective plane of prime order `p` which is
`(P₀, ℓ)`-transitive for a point `P₀` on a line `ℓ`, let `B` be a line with `P₀ ∉ B`, let `H` be a
group of homologies with centre `P₀` and axis `B`, and `k = (p - 1) / |H|`.  If `k ≤ 4` or
`p > k ^ 10`, then `Π` is isomorphic to `PG(2, p)`. -/
theorem theorem3 {P L : Type*} [Membership P L] [ProjectivePlane P L] [Finite P] [Finite L]
    (p : ℕ) [Fact p.Prime] (h2 : IndexStmt p 2) (h3 : IndexStmt p 3) (h4 : IndexStmt p 4)
    (hp : ProjectivePlane.order P L = p) (P₀ : P) (ℓ B : L) (hP : P₀ ∈ ℓ)
    (hT : Nat.card (centralCollineations P₀ ℓ) = p) (hB : P₀ ∉ B)
    (H : Subgroup (Equiv.Perm P × Equiv.Perm L)) (hH : H ≤ centralCollineations P₀ B)
    (h1 : Theorem1 p ((p - 1) / Nat.card H))
    (hk : (p - 1) / Nat.card H ≤ 4 ∨ ((p - 1) / Nat.card H) ^ 10 < p) :
    ∃ (π : P ≃ ℙ (ZMod p) (Fin 3 → ZMod p)) (Λ : L ≃ ℙ (ZMod p) (Fin 3 → ZMod p)),
      ∀ S m, π S ∈ Λ m ↔ S ∈ m := by
  obtain ⟨D, e, F⟩ := exists_frame p hp hP hT hB
  obtain ⟨β, hβ⟩ := F.exists_beta
  obtain ⟨hdvd, hroots⟩ := F.exists_hom hβ H hH
  have hp1 : p - 1 ≠ 0 := by
    have := (Fact.out : p.Prime).two_le
    omega
  have hlin : ∀ φ ∈ Fam P₀ e β, ∃ l : ZMod p, ∀ x, φ x = l * x := by
    refine funCore p ((p - 1) / Nat.card H) h2 h3 h4 h1 (Nat.div_dvd_of_dvd hdvd) hk
      (Fam P₀ e β) (F.fam_zero hβ) (F.fam_id hβ) (fun φ hφ => (mem_Fam.1 hφ).1)
      (fun φ hφ ψ hψ hne => F.fam_bij hβ hφ hψ hne) ?_
    intro c hc φ hφ
    rw [Nat.div_div_self hdvd hp1] at hc
    obtain ⟨g, hg, hgc⟩ := hroots c hc
    exact F.fam_smul hβ hg hgc hφ
  refine iso_of_coord p hp ℓ (pt e β) (F.pt_aff hβ) (fun Q hQ => ?_) ?_
  · obtain ⟨x, y, h⟩ := F.pt_surj hβ hQ
    exact ⟨(x, y), h⟩
  · intro m hm
    by_cases hPm : P₀ ∈ m
    · obtain ⟨a, ha⟩ := F.vertical hβ hPm hm
      refine ⟨1, 0, -a, Or.inl one_ne_zero, fun x y => ?_⟩
      rw [ha x y]
      constructor
      · intro h
        rw [h]; ring
      · intro h
        linear_combination h
    · obtain ⟨φ, hφ⟩ := F.graph hβ hPm
      have hgP : (e (-(φ 0))).1 P₀ = P₀ := (F.mem (-(φ 0))).2.1 P₀ F.hP
      have hPm' : P₀ ∉ (e (-(φ 0))).2 m := by
        intro h
        have h' := (F.mem (-(φ 0))).1 P₀ m
        rw [hgP] at h'
        exact hPm (h'.1 h)
      obtain ⟨ψ, hψ⟩ := F.graph hβ hPm'
      have hψφ : ∀ x, ψ x = -(φ 0) + φ x := by
        intro x
        have h1 : (e (-(φ 0))).1 (pt e β (x, φ x)) ∈ (e (-(φ 0))).2 m :=
          ((F.mem (-(φ 0))).1 _ m).2 ((hφ x (φ x)).2 rfl)
        rw [F.pt_shift] at h1
        exact ((hψ x _).1 h1).symm
      have hψF : ψ ∈ Fam P₀ e β :=
        mem_Fam.2 ⟨by rw [hψφ 0]; ring, _, hPm', hψ⟩
      obtain ⟨l, hl⟩ := hlin ψ hψF
      refine ⟨l, -1, φ 0, Or.inr (neg_ne_zero.2 one_ne_zero), fun x y => ?_⟩
      rw [hφ x y]
      have hx : φ x = l * x + φ 0 := by
        have h := hl x
        rw [hψφ x] at h
        linear_combination h
      rw [hx]
      constructor
      · intro h
        rw [h]; ring
      · intro h
        linear_combination (-1 : ZMod p) * h

end Plane

end IndexK

#print axioms IndexK.Plane.theorem3Fun
#print axioms IndexK.Plane.theorem3
