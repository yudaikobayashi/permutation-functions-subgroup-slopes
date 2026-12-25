/-
The replacement of the hypothesis `CurveWeil p` in the proof of Theorem 1: the bound
`CurveBoundX p k` for the curves of bidegree other than `(1,1)`, without hypotheses.
-/
import IndexK.Curve.Count
import IndexK.Curve.LemmaX

namespace IndexK

/-- `CurveBoundX p k` (the last case of `curve_bound` in `IndexK/Final/Part2.lean`), proved
from the point counts on Kummer covers; no external hypothesis. -/
theorem curveBoundX (p k : ℕ) [Fact p.Prime] : CurveBoundX p k :=
  curveBoundX_of_count p k (curveCount p k)

end IndexK

#print axioms IndexK.curveCount
#print axioms IndexK.curveBoundX
