/-
Theorem 2 (index four, all primes `p ≡ 1 mod 4`), Propositions 27 and 28 (indices two and
three; Propositions 28 and 29 in the numbering of the sixth version of the paper) and
Theorem 3 (planes), assembled from the files of `IndexK/Index4/`.

Theorem 2, the two propositions and Theorem 3 for `k ≤ 4` have no hypotheses.
Theorem 3 for `k ≥ 5`, `p > k^10` uses Theorem 1, hence `WeilPoly p` and `CurveWeil p`.
-/
import IndexK.Main
import IndexK.Index4.Tools
import IndexK.Index4.C1
import IndexK.Index4.SqE
import IndexK.Index4.K2
import IndexK.Index4.K3
import IndexK.Index4.A12
import IndexK.Index4.Hyp
import IndexK.Index4.LB
import IndexK.Index4.Red
import IndexK.Index4.IrrA
import IndexK.Index4.IrrW
import IndexK.Index4.IIb
import IndexK.Index4.T1
import IndexK.Index4.T2
import IndexK.Index4.P13
import IndexK.Index4.Plane

open Polynomial Polynomial.Bivariate Configuration

open scoped LinearAlgebra.Projectivization

open scoped Classical

namespace IndexK

/-! ## Proposition 23 -/

theorem lemmaA12 (p e : ℕ) [Fact p.Prime] : LemmaA12 p e :=
  A12.lemmaA12 p e (Sq.lemmaDual p 4 e) (C1.lemmaC1 _)

theorem lemmaB (p e : ℕ) [Fact p.Prime] : LemmaB p e :=
  LB.lemmaB p e (IncP.lemmaInc _) (Tools.lemmaF _) (C1.lemmaC1 _) (Tools.lemmaFac1 _)
    (Tools.lemmaBridge _) (SqE.lemmaE p 4 e)

/-- **Proposition 23** (`prop:two`). -/
theorem propTwo (p e : ℕ) [Fact p.Prime] : PropTwo p e := by
  intro hp he Γ hP hbox hnl
  obtain ⟨Ψ, hdx, hw1, hwb, hprim, hsprim, hcount⟩ :=
    Red.propTwoRed p e (IncP.lemmaInc _) (lemmaA12 p e) (Hyp.lemmaA3 p e) (SqE.lemmaE p 4 e)
      (Tools.lemmaFac1 _) (Tools.lemmaBridge _) hp he Γ hP hbox hnl
  by_cases hirr : Irreducible Ψ
  · exfalso
    by_cases hw2 : Ψ.natDegree = 2
    · refine IrrW.propTwoIrrW p e (SqE.lemmaE p 4 e) hp he Γ hP hbox Ψ hirr hdx hw2 ?_
      rw [hw2] at hcount
      exact hcount
    · exact IrrA.propTwoIrrA p e (ResP.lemmaRes _) (fun e' => lemmaA12 p e') hp he Γ hP hbox Ψ
        hirr hdx (by omega) hwb hcount
  · exact IIb.propTwoIIb p e (Tools.lemmaF _) (C1.lemmaC1 _) (Tools.lemmaBridge _)
      (lemmaA12 p e) (Hyp.lemmaA3 p e) (lemmaB p e) (SqE.lemmaE p 4 e) hp he Γ hP hbox hnl Ψ
      hirr hdx hw1 hwb hprim hsprim hcount

/-! ## Theorem 2 for `p ≥ 17` -/

theorem thm2Big_aux (p e : ℕ) [Fact p.Prime] (hp : p = 4 * e + 1) (he : 4 ≤ e)
    (Γ : Finset (ZMod p × ZMod p)) (hP : PropP p e Γ) (hbox : Box e Γ) : InLine Γ := by
  by_contra hnl
  obtain ⟨a, b, c, hab, -, -, h⟩ := propTwo p e hp he Γ hP hbox hnl
  rcases h with ⟨a', b', c', hab', h'⟩ | ⟨x₀, y₀, D, hD, h'⟩
  · have h1 := T1.lemmaT1 p e (SqE.lemmaE p 4 e) hp he Γ hP a b c a' b' c' hab hab'
      (fun P hPΓ => by
        by_cases hl : OnLine a b c P
        · exact Or.inl hl
        · exact Or.inr (h' P (Finset.mem_filter.2 ⟨hPΓ, hl⟩)))
    rcases h1 with h1 | h1
    · exact hnl ⟨a, b, c, hab, h1⟩
    · exact hnl ⟨a', b', c', hab', h1⟩
  · have h1 := T2.lemmaT2 p e (Sq.lemmaSquare p 4 e) (SqE.lemmaE p 4 e) (Hyp.lemmaA3 p e)
      (Hyp.star p e) hp he Γ hP a b c hab x₀ y₀ D hD
      (fun P hPΓ => by
        by_cases hl : OnLine a b c P
        · exact Or.inl hl
        · exact Or.inr (h' P (Finset.mem_filter.2 ⟨hPΓ, hl⟩)))
    exact hnl ⟨a, b, c, hab, h1⟩

/-- **Theorem 2 for `p ≥ 17`**, for point sets with property (P). -/
theorem thm2Big (p e : ℕ) [Fact p.Prime] : Thm2Big p e := by
  intro hp he Γ hP
  have hd := Sq.lemmaDual p 4 e (by norm_num) hp Γ hP (e / 2) (by omega) (e - e / 2) (by omega)
  have h1 : e - (e - e / 2) = e / 2 := by omega
  rw [h1] at hd
  by_cases hbox : hLT Γ (e / 2 + 1) (e - e / 2 + 1) ≤ 2 * e
  · exact thm2Big_aux p e hp he Γ hP hbox
  · have hbox' : Box e (swapSet Γ) := by
      unfold Box
      rw [PS.hLT_swapSet]
      omega
    obtain ⟨a, b, c, hab, h⟩ := thm2Big_aux p e hp he _ (PS.propP_swapSet hP) hbox'
    refine ⟨b, a, c, hab.symm, fun P hPΓ => ?_⟩
    have h2 := h (P.2, P.1) (PS.mem_swapSet.2 hPΓ)
    unfold OnLine at h2 ⊢
    simp only at h2
    linear_combination h2

/-! ## Theorem 2 -/

/-- **Theorem 2** (`thm:4`): for every prime `p ≡ 1 (mod 4)`, if `f - c·id` is a permutation of
`F_p` for `c = 0` and all `c` in the subgroup of index 4, then `f` is affine.  No hypotheses. -/
theorem theorem2 (p : ℕ) [hpF : Fact p.Prime] : IndexStmt p 4 := by
  intro hdvd f hf
  have hpp : p.Prime := Fact.out
  have h2 := hpp.two_le
  obtain ⟨e, he⟩ := hdvd
  have hpe : p = 4 * e + 1 := by omega
  have hdiv : (p - 1) / 4 = e := by omega
  rw [hdiv] at hf
  rcases Nat.lt_or_ge e 4 with hlt | hge
  · have : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · omega
    · obtain rfl : p = 5 := by omega
      exact K2.thm2P5 f hf
    · exfalso
      obtain rfl : p = 9 := by omega
      exact absurd hpp (by norm_num)
    · obtain rfl : p = 13 := by omega
      exact P13.thm2P13 f hf
  · by_contra hna
    obtain ⟨a, b, c, hab, h⟩ := thm2Big p e hpe hge _ (Fin.graph_propP e f hf)
    exact Fin.graph_not_line hna a b c hab h

/-- **Proposition (index two)** (`prop:k2`).  No hypotheses. -/
theorem propK2 (p : ℕ) [Fact p.Prime] : IndexStmt p 2 :=
  K2.propK2 p (fun e => SqE.lemmaSquare2 p 2 e)

/-- **Proposition (index three)** (`prop:k3`).  No hypotheses. -/
theorem propK3 (p : ℕ) [Fact p.Prime] : IndexStmt p 3 :=
  K3.propK3 p (fun e => Sq.lemmaDual p 3 e) (fun e => SqE.lemmaE p 3 e) (IncP.lemmaInc _)
    (C1.lemmaC1 _) (Tools.lemmaFac1 _)

/-! ## Theorem 3 -/

/-- For `k ≤ 4` the statement `Theorem1 p k` (which has the hypothesis `p > k^10`) follows from
the results for index three and four, with no hypothesis. -/
theorem theorem1_small (p k : ℕ) [Fact p.Prime] (hk : k ≤ 4) : Theorem1 p k := by
  intro h3 hdvd _ f hf
  have : k = 3 ∨ k = 4 := by omega
  rcases this with rfl | rfl
  · exact propK3 p hdvd f hf
  · exact theorem2 p hdvd f hf

/-- Theorem 3 as a statement on functions, `k ≤ 4`.  No hypotheses. -/
theorem theorem3Fun_small (p k : ℕ) [Fact p.Prime] (hk : k ≤ 4) : Theorem3Fun p k :=
  Plane.theorem3Fun p k (propK2 p) (propK3 p) (theorem2 p) (theorem1_small p k hk)

/-- Theorem 3 as a statement on functions, all `k` (uses Theorem 1 for `k ≥ 5`). -/
theorem theorem3Fun (p k : ℕ) [Fact p.Prime] (W : WeilPoly p) (CW : CurveWeil p) :
    Theorem3Fun p k :=
  Plane.theorem3Fun p k (propK2 p) (propK3 p) (theorem2 p) (theorem1 p k W CW)

/-- **Theorem 3 for `k ≤ 4`** (`thm:plane`).  No hypotheses beyond those of the theorem:
a projective plane of prime order `p` with `p` central collineations with centre `P₀ ∈ ℓ` and
axis `ℓ` (i.e. `(P₀, ℓ)`-transitive), and a group `H` of homologies with centre `P₀` and axis
`B ∌ P₀` such that `k = (p-1)/|H| ≤ 4`, is isomorphic to `PG(2, p)`. -/
theorem theorem3_small {P L : Type*} [Membership P L] [ProjectivePlane P L] [Finite P]
    [Finite L] (p : ℕ) [Fact p.Prime] (hp : ProjectivePlane.order P L = p) (P₀ : P) (ℓ B : L)
    (hP : P₀ ∈ ℓ) (hT : Nat.card (Plane.centralCollineations P₀ ℓ) = p) (hB : P₀ ∉ B)
    (H : Subgroup (Equiv.Perm P × Equiv.Perm L)) (hH : H ≤ Plane.centralCollineations P₀ B)
    (hk : (p - 1) / Nat.card H ≤ 4) :
    ∃ (π : P ≃ ℙ (ZMod p) (Fin 3 → ZMod p)) (Λ : L ≃ ℙ (ZMod p) (Fin 3 → ZMod p)),
      ∀ S m, π S ∈ Λ m ↔ S ∈ m :=
  Plane.theorem3 p (propK2 p) (propK3 p) (theorem2 p) hp P₀ ℓ B hP hT hB H hH
    (theorem1_small p _ hk) (Or.inl hk)

/-- **Theorem 3** (`thm:plane`), all cases; for `k ≥ 5` it uses Theorem 1, hence the two
external hypotheses. -/
theorem theorem3 {P L : Type*} [Membership P L] [ProjectivePlane P L] [Finite P]
    [Finite L] (p : ℕ) [Fact p.Prime] (W : WeilPoly p) (CW : CurveWeil p)
    (hp : ProjectivePlane.order P L = p) (P₀ : P) (ℓ B : L)
    (hP : P₀ ∈ ℓ) (hT : Nat.card (Plane.centralCollineations P₀ ℓ) = p) (hB : P₀ ∉ B)
    (H : Subgroup (Equiv.Perm P × Equiv.Perm L)) (hH : H ≤ Plane.centralCollineations P₀ B)
    (hk : (p - 1) / Nat.card H ≤ 4 ∨ ((p - 1) / Nat.card H) ^ 10 < p) :
    ∃ (π : P ≃ ℙ (ZMod p) (Fin 3 → ZMod p)) (Λ : L ≃ ℙ (ZMod p) (Fin 3 → ZMod p)),
      ∀ S m, π S ∈ Λ m ↔ S ∈ m :=
  Plane.theorem3 p (propK2 p) (propK3 p) (theorem2 p) hp P₀ ℓ B hP hT hB H hH
    (theorem1 p _ W CW) hk

#print axioms propTwo
#print axioms thm2Big
#print axioms theorem2
#print axioms propK2
#print axioms propK3
#print axioms theorem3Fun_small
#print axioms theorem3Fun
#print axioms theorem3_small
#print axioms theorem3

end IndexK
