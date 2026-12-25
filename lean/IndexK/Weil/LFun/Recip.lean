/-
The norm of `g` in `F[X]/(Q)`; for monic irreducible `Q` it is the resultant, which gives the
reciprocity law.  The norm of `f(x)` from a finite extension.
-/
import IndexK.Weil.LFun.Monics

open Polynomial IntermediateField
open scoped Classical

namespace IndexK
namespace Weil

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

variable {F : Type*} [Field F] [Fintype F]

/-- The norm of (the class of) `g` in `F[X]/(Q)`. -/
def nrm (Q g : F[X]) : F := Algebra.norm F (AdjoinRoot.mk Q g)

lemma nrm_mul (Q g h : F[X]) : nrm Q (g * h) = nrm Q g * nrm Q h := by
  simp [nrm]

lemma nrm_one (Q : F[X]) : nrm Q 1 = 1 := by simp [nrm]

lemma nrm_congr {Q g g' : F[X]} (h : Q ∣ g - g') : nrm Q g = nrm Q g' := by
  unfold nrm; rw [AdjoinRoot.mk_eq_mk.2 h]

lemma nrm_eq_resultant (Q g : F[X]) (hQ : Q.Monic) (hi : Irreducible Q) :
    nrm Q g = resultant Q g := by
  haveI : Fact (Irreducible Q) := ⟨hi⟩
  haveI : FiniteDimensional F (AdjoinRoot Q) := (AdjoinRoot.powerBasis hi.ne_zero).finite
  let E := AlgebraicClosure F
  apply (algebraMap F E).injective
  rw [nrm, Algebra.norm_eq_prod_embeddings F E, ← resultant_map_map]
  have hsplit : (Q.map (algebraMap F E)).Splits := IsAlgClosed.splits _
  have hdeg : (Q.map (algebraMap F E)).natDegree = Q.natDegree := natDegree_map _
  have h0 := resultant_eq_prod_eval (Q.map (algebraMap F E)) (g.map (algebraMap F E)) g.natDegree
    natDegree_map_le hsplit
  rw [hdeg, (hQ.map _).leadingCoeff, one_pow, one_mul] at h0
  rw [h0]
  have hnd : (Q.aroots E).Nodup := nodup_roots (PerfectField.separable_of_irreducible hi).map
  let S : Finset E := ⟨Q.aroots E, hnd⟩
  have h1 : ((Q.map (algebraMap F E)).roots.map (g.map (algebraMap F E)).eval).prod =
      ∏ x ∈ S, aeval x g := by
    show _ = ((Q.aroots E).map (fun x => aeval x g)).prod
    simp only [aroots, eval_map_algebraMap]
  rw [h1]
  refine Eq.trans ?_ (Finset.prod_coe_sort S (fun x => aeval x g))
  let e : (AdjoinRoot Q →ₐ[F] E) ≃ ↥S :=
    (AdjoinRoot.equiv E F Q hi.ne_zero).trans (Equiv.subtypeEquivRight (fun x => Iff.rfl))
  refine Fintype.prod_equiv e _ _ (fun σ => ?_)
  have h2 : ((e σ : S) : E) = σ (AdjoinRoot.root Q) := rfl
  rw [h2, ← AdjoinRoot.aeval_eq, aeval_algHom_apply]

/-- Reciprocity for monic irreducible polynomials. -/
lemma nrm_recip (P Q : F[X]) (hP : P.Monic) (hPi : Irreducible P) (hQ : Q.Monic)
    (hQi : Irreducible Q) :
    nrm P Q = (-1) ^ (P.natDegree * Q.natDegree) * nrm Q P := by
  rw [nrm_eq_resultant P Q hP hPi, nrm_eq_resultant Q P hQ hQi]
  exact resultant_comm P Q P.natDegree Q.natDegree

/-- The norm of `f(x)` from a finite extension `K` of `F` in terms of the minimal polynomial. -/
lemma norm_aeval_eq (K : Type*) [Field K] [Fintype K] [Algebra F K] (x : K) (f : F[X]) :
    Algebra.norm F (aeval x f) =
      nrm (minpoly F x) f ^ (Module.finrank F K / (minpoly F x).natDegree) := by
  have hx : IsIntegral F x := Algebra.IsIntegral.isIntegral x
  have h1 : aeval x f = algebraMap F⟮x⟯ K (aeval (AdjoinSimple.gen F x) f) := by
    rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
  have h2 : Algebra.norm F (aeval (AdjoinSimple.gen F x) f) = nrm (minpoly F x) f := by
    unfold nrm
    have h : adjoinRootEquivAdjoin F hx (aeval (AdjoinRoot.root (minpoly F x)) f) =
        aeval (AdjoinSimple.gen F x) f := by
      rw [← adjoinRootEquivAdjoin_apply_root F hx]
      exact (aeval_algHom_apply (adjoinRootEquivAdjoin F hx).toAlgHom _ _).symm
    rw [← h, Algebra.norm_eq_of_algEquiv, AdjoinRoot.aeval_eq]
  have h3 : Module.finrank F⟮x⟯ K = Module.finrank F K / (minpoly F x).natDegree := by
    have := Module.finrank_mul_finrank F F⟮x⟯ K
    rw [adjoin.finrank hx] at this
    rw [← this, Nat.mul_div_cancel_left _ (minpoly.natDegree_pos hx)]
  rw [h1, ← Algebra.norm_norm (S := F⟮x⟯), Algebra.norm_algebraMap, map_pow, h2, h3]

end

end Weil
end IndexK
