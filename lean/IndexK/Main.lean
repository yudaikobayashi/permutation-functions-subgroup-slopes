/-
Theorem 1 of the paper, from the two external hypotheses `WeilPoly p` and `CurveWeil p`.
-/
import IndexK.Square
import IndexK.Inc
import IndexK.Struct
import IndexK.PropS
import IndexK.Res
import IndexK.LemmaW
import IndexK.LemmaL
import IndexK.LemmaH
import IndexK.LemmaX
import IndexK.Factor
import IndexK.Final

namespace IndexK

/-- **Theorem 1.** Let `k ≥ 3`, `p ≡ 1 (mod k)` prime, `p > k^10`.  If `f - c·id` is a permutation
of `F_p` for `c = 0` and every `c` with `c^((p-1)/k) = 1`, then `f` is affine.
The two hypotheses are the external results stated in `Defs.lean`. -/
theorem theorem1 (p k : ℕ) [Fact p.Prime] (W : WeilPoly p) (CW : CurveWeil p) : Theorem1 p k :=
  Fin.theorem1_of_lemmas p k
    (fun e => PS.propS p k e (Sq.lemmaDual p k e) (IncP.lemmaInc (ZMod p))
      (St.lemmaStruct (ZMod p) (IncP.lemmaInc (ZMod p))))
    (fun e => lemmaL p k e (LW.lemmaW p W))
    (fun e => lemmaH p k e (LW.lemmaW p W))
    (fun e => lemmaX p k e CW (ResP.lemmaRes _))
    (Fac.lemmaFactor p (ResP.lemmaRes _))

#print axioms theorem1

end IndexK
