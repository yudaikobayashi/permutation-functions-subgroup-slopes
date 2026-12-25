/-
`CurveCount p k`: the point counts on the Kummer covers of an absolutely irreducible curve
over `F_p`, from the function field model (`IndexK/Curve/Model.lean`), the Kummer covers
(`IndexK/Curve/Kummer.lean`) and the Hasse–Weil bound for function fields (PaperLib).
-/
import IndexK.Curve.Count.Two
import IndexK.Curve.Model

open TauCeti Polynomial

open scoped Classical IntermediateField Polynomial.Bivariate

namespace IndexK
namespace Curve

theorem card_filter_subtype {α : Type*} {s : α → Prop} [Fintype {a // s a}] (d q : α → Prop)
    (hs : ∀ a, s a → d a) (hq : ∀ a, d a → q a → s a) (r : {a // s a} → Prop)
    [DecidablePred r] (hr : ∀ a, r a ↔ q a.1) :
    (Finset.univ.filter r).card = Nat.card {a // d a ∧ q a} := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (((Equiv.subtypeEquivRight hr).trans
    (Equiv.subtypeSubtypeEquivSubtypeInter s q)).trans
    (Equiv.subtypeEquivRight (fun a =>
      ⟨fun h => ⟨hs a h.1, h.2⟩, fun h => ⟨hq a h.1 h.2, h.2⟩⟩)))

/-- The rational places at which `x` and `y` have no pole. -/
def InQ {F K : Type*} [Field F] [Field K] [Algebra F K] (x y : K) (Q : Place F K) : Prop :=
  Q.degree = 1 ∧ Q.valuation x ≤ 1 ∧ Q.valuation y ≤ 1

theorem inC_iff {p k : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K] {x y : K}
    {Q : Place (ZMod p) K} (hQ : Q.degree = 1) (hx : Q.valuation x ≤ 1)
    (hy : Q.valuation y ≤ 1) {a b : ZMod p}
    (ha : Q.valuation (x - algebraMap (ZMod p) K a) < 1)
    (hb : Q.valuation (y - algebraMap (ZMod p) K b) < 1) (P : ZMod p × ZMod p) :
    InC p k P (a, b) ↔ ¬ IsZP x y P.1 P.2 Q ∧ Res k (uOf x y P.1 P.2) Q := by
  have hq : Fintype.card (ZMod p) = p := ZMod.card p
  change (a ≠ P.1 ∧ b ≠ P.2 ∧ ((b - P.2) / (a - P.1)) ^ ((p - 1) / k) = 1) ↔ _
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hz : ¬ IsZP x y P.1 P.2 Q := by
      intro hz
      rcases hz with h | h | h | h
      · exact h1 (Q.eq_of_valuation_sub_lt_one ha h)
      · exact h2 (Q.eq_of_valuation_sub_lt_one hb h)
      · exact not_lt.mpr hx h
      · exact not_lt.mpr hy h
    refine ⟨hz, ?_⟩
    obtain ⟨a', b', ha', hb', -, -, hu⟩ := exists_residue hQ hz
    have ea := Q.eq_of_valuation_sub_lt_one ha' ha
    have eb := Q.eq_of_valuation_sub_lt_one hb' hb
    rw [ea, eb] at hu
    unfold Res
    exact ⟨_, by rw [hq]; exact h3, hu⟩
  · intro h
    obtain ⟨hz, c, hc1, hc2⟩ := h
    obtain ⟨a', b', ha', hb', hax, hby, hu⟩ := exists_residue hQ hz
    have ea := Q.eq_of_valuation_sub_lt_one ha' ha
    have eb := Q.eq_of_valuation_sub_lt_one hb' hb
    rw [ea, eb] at hu
    rw [ea] at hax
    rw [eb] at hby
    have hc := Q.eq_of_valuation_sub_lt_one hc2 hu
    rw [hq, hc] at hc1
    exact ⟨hax, hby, hc1⟩

theorem count_final {p k : ℕ} [Fact p.Prime] (hk : 2 ≤ k) (hkp : k ∣ p - 1)
    (Ψ : (ZMod p)[X][Y]) (hα : 2 ≤ degX Ψ) (hβ : 1 ≤ Ψ.natDegree)
    {K : Type} [Field K] [Algebra (ZMod p) K] (x y : K)
    (hK : IsFunctionField (ZMod p) K) (hex : IsIntegrallyClosedIn (ZMod p) K)
    (htx : Transcendental (ZMod p) x) (hty : Transcendental (ZMod p) y)
    (hfx : Module.finrank (ZMod p)⟮x⟯ K = Ψ.natDegree)
    (hfy : Module.finrank (ZMod p)⟮y⟯ K = degX Ψ)
    (hg : genus (ZMod p) K ≤ (degX Ψ - 1) * (Ψ.natDegree - 1))
    (hgood : ∀ P, GoodPt Ψ P → ∃! Q : Place (ZMod p) K, Q.degree = 1 ∧
      Q.valuation (x - algebraMap (ZMod p) K P.1) < 1 ∧
      Q.valuation (y - algebraMap (ZMod p) K P.2) < 1)
    (hother : ∀ P, GoodPt Ψ P → 2 ≤ degX Ψ → ∀ c : ZMod p,
      (c = P.1 ∨ ¬ (degX Ψ = 2 ∧ Ψ.evalEval c P.2 = 0)) →
      ∃ R : Place (ZMod p) K, R.ord (y - algebraMap (ZMod p) K P.2) = 1 ∧
        R.valuation (x - algebraMap (ZMod p) K P.1) = 1 ∧
        R.valuation (x - algebraMap (ZMod p) K c) = 1) :
    ∃ (𝒬 : Type) (_ : Fintype 𝒬) (pt : 𝒬 → ZMod p × ZMod p),
      ((Fintype.card 𝒬 : ℝ) ≤
        p + 1 + 2 * ((degX Ψ : ℝ) - 1) * ((Ψ.natDegree : ℝ) - 1) * Real.sqrt p) ∧
      (∀ P, GoodPt Ψ P → ∃! Q, pt Q = P) ∧
      (∀ P, GoodPt Ψ P →
        |(k : ℝ) * ((Finset.univ.filter (fun Q => InC p k P (pt Q))).card : ℝ) - (p + 1)| ≤
          errOne k (degX Ψ) Ψ.natDegree (Real.sqrt p)) ∧
      (∀ P P' : ZMod p × ZMod p, GoodPt Ψ P → GoodPt Ψ P' → P.1 ≠ P'.1 → P.2 ≠ P'.2 →
        ¬ (degX Ψ = 2 ∧ Ψ.evalEval P.1 P'.2 = 0) →
        |(k : ℝ) ^ 2 *
            ((Finset.univ.filter (fun Q => InC p k P (pt Q) ∧ InC p k P' (pt Q))).card : ℝ) -
            (p + 1)| ≤ errTwo k (degX Ψ) Ψ.natDegree (Real.sqrt p)) := by
  have hq : Fintype.card (ZMod p) = p := ZMod.card p
  have hkq : k ∣ Fintype.card (ZMod p) - 1 := by
    rw [hq]
    exact hkp
  have hfin : {Q : Place (ZMod p) K | InQ x y Q}.Finite :=
    (Place.finite_setOf_degree_le hK 1).subset (fun Q hQ => le_of_eq hQ.1)
  haveI : Finite {Q : Place (ZMod p) K // InQ x y Q} := hfin.to_subtype
  letI : Fintype {Q : Place (ZMod p) K // InQ x y Q} := Fintype.ofFinite _
  have hx : ∀ Q : {Q : Place (ZMod p) K // InQ x y Q},
      ∃ a : ZMod p, Q.1.valuation (x - algebraMap (ZMod p) K a) < 1 := fun Q =>
    (Q.1.degree_eq_one_iff_forall_exists_valuation_sub_lt_one).mp Q.2.1 x
      (Q.1.mem_integers_iff.mpr Q.2.2.1)
  have hy : ∀ Q : {Q : Place (ZMod p) K // InQ x y Q},
      ∃ b : ZMod p, Q.1.valuation (y - algebraMap (ZMod p) K b) < 1 := fun Q =>
    (Q.1.degree_eq_one_iff_forall_exists_valuation_sub_lt_one).mp Q.2.1 y
      (Q.1.mem_integers_iff.mpr Q.2.2.2)
  choose fx hfx' using hx
  choose fy hfy' using hy
  refine ⟨{Q : Place (ZMod p) K // InQ x y Q}, inferInstance, fun Q => (fx Q, fy Q),
    ?_, ?_, ?_, ?_⟩
  · have h1 : Fintype.card {Q : Place (ZMod p) K // InQ x y Q} ≤
        Nat.card {P : Place (ZMod p) K | P.degree = 1} := by
      rw [← Nat.card_eq_fintype_card]
      exact Nat.card_mono (s := {Q : Place (ZMod p) K | InQ x y Q})
        ((Place.finite_setOf_degree_le hK 1).subset (fun Q hQ => le_of_eq hQ))
        (fun Q hQ => hQ.1)
    have h1R : (Fintype.card {Q : Place (ZMod p) K // InQ x y Q} : ℝ) ≤
        (Nat.card {P : Place (ZMod p) K | P.degree = 1} : ℝ) := by exact_mod_cast h1
    have hw := abs_natCard_rationalPlaces_sub_le_two_mul_genus_mul_sqrt hK hex
    rw [Nat.card_eq_fintype_card (α := ZMod p), hq] at hw
    have hw2 := (abs_le.mp hw).2
    have hgR : (genus (ZMod p) K : ℝ) ≤ ((degX Ψ : ℝ) - 1) * ((Ψ.natDegree : ℝ) - 1) := by
      have h : ((genus (ZMod p) K : ℕ) : ℝ) ≤ (((degX Ψ - 1) * (Ψ.natDegree - 1) : ℕ) : ℝ) := by
        exact_mod_cast hg
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ degX Ψ), Nat.cast_sub hβ, Nat.cast_one]
        at h
      exact h
    have m := mul_le_mul_of_nonneg_right hgR (Real.sqrt_nonneg (p : ℝ))
    linarith
  · intro P hP
    obtain ⟨Q₀, ⟨hd, h1, h2⟩, huniq⟩ := hgood P hP
    have hin : InQ x y Q₀ :=
      ⟨hd, valuation_le_one_of_sub Q₀ h1, valuation_le_one_of_sub Q₀ h2⟩
    refine ⟨⟨Q₀, hin⟩, ?_, ?_⟩
    · exact Prod.ext (Q₀.eq_of_valuation_sub_lt_one (hfx' ⟨Q₀, hin⟩) h1)
        (Q₀.eq_of_valuation_sub_lt_one (hfy' ⟨Q₀, hin⟩) h2)
    · intro Q hQ
      have e1 : fx Q = P.1 := congrArg Prod.fst hQ
      have e2 : fy Q = P.2 := congrArg Prod.snd hQ
      apply Subtype.ext
      exact huniq Q.1 ⟨Q.2.1, by rw [← e1]; exact hfx' Q, by rw [← e2]; exact hfy' Q⟩
  · intro P hP
    obtain ⟨R, hR1, hR2, -⟩ := hother P hP hα P.1 (Or.inl rfl)
    have h := count_one hK hex htx hty hfx hfy (by omega) hβ hg hk hkq P.1 P.2 R hR1 hR2
    rw [hq] at h
    have e := card_filter_subtype (s := InQ (F := ZMod p) x y) (fun Q => Q.degree = 1)
      (fun Q => ¬ IsZP x y P.1 P.2 Q ∧ Res k (uOf x y P.1 P.2) Q) (fun Q hQ => hQ.1)
      (fun Q hd hq' => ⟨hd, (val_of_not_isZP hq'.1).2.2⟩)
      (fun Q => InC p k P (fx Q, fy Q))
      (fun Q => inC_iff Q.2.1 Q.2.2.1 Q.2.2.2 (hfx' Q) (hfy' Q) P)
    rw [e]
    exact h
  · intro P P' hP hP' _ hy' hcond
    obtain ⟨R, hR1, hR2, -⟩ := hother P hP hα P.1 (Or.inl rfl)
    obtain ⟨R', h1, h2, h3⟩ := hother P' hP' hα P.1 (Or.inr hcond)
    have h := count_two hK hex htx hty hfx hfy (by omega) hβ hg hk hkq P.1 P.2 P'.1 P'.2 hy'
      R hR1 hR2 R' h1 h2 h3
    rw [hq] at h
    have e := card_filter_subtype (s := InQ (F := ZMod p) x y) (fun Q => Q.degree = 1)
      (fun Q => (¬ IsZP x y P.1 P.2 Q ∧ Res k (uOf x y P.1 P.2) Q) ∧
        (¬ IsZP x y P'.1 P'.2 Q ∧ Res k (uOf x y P'.1 P'.2) Q)) (fun Q hQ => hQ.1)
      (fun Q hd hq' => ⟨hd, (val_of_not_isZP hq'.1.1).2.2⟩)
      (fun Q => InC p k P (fx Q, fy Q) ∧ InC p k P' (fx Q, fy Q))
      (fun Q => and_congr (inC_iff Q.2.1 Q.2.2.1 Q.2.2.2 (hfx' Q) (hfy' Q) P)
        (inC_iff Q.2.1 Q.2.2.1 Q.2.2.2 (hfx' Q) (hfy' Q) P'))
    rw [e]
    exact h

end Curve

/-- **Point counts on the Kummer covers of a curve**: the statement `CurveCount p k` of
`IndexK/Curve/Defs.lean`, without hypotheses. -/
theorem curveCount (p k : ℕ) [Fact p.Prime] : CurveCount p k := by
  intro hk hkp Ψ hΨ hα hβ
  obtain ⟨K, iK, iA, x, y, hK, hex, htx, hty, hfx, hfy, hg, hgood, hother⟩ :=
    Curve.exists_model_zmod Ψ hΨ (by omega) hβ
  exact Curve.count_final hk hkp Ψ hα hβ x y hK hex htx hty hfx hfy hg hgood hother

end IndexK

#print axioms IndexK.curveCount
