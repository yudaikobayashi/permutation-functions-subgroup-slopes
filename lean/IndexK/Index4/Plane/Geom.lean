/-
Theorem 3 of the paper, Stage 2, part 1: collineations, central collineations (elations and
homologies), and the regular action of the group of `(P, ℓ)`-elations (§9, first paragraph).
-/
import IndexK.Index4.Defs

open Polynomial Polynomial.Bivariate

open scoped Classical

namespace IndexK

namespace Plane

open Configuration

/-- The group of collineations of an incidence structure: pairs of a permutation of the points
and a permutation of the lines which preserve incidence. -/
def collineations (P L : Type*) [Membership P L] : Subgroup (Equiv.Perm P × Equiv.Perm L) where
  carrier := {g | ∀ x l, g.1 x ∈ g.2 l ↔ x ∈ l}
  mul_mem' := by
    intro g h hg hh x l
    show g.1 (h.1 x) ∈ g.2 (h.2 l) ↔ x ∈ l
    rw [hg, hh]
  one_mem' := fun _ _ => Iff.rfl
  inv_mem' := by
    intro g hg x l
    have h := hg (g.1⁻¹ x) (g.2⁻¹ l)
    have e1 : g.1 (g.1⁻¹ x) = x := Equiv.apply_symm_apply g.1 x
    have e2 : g.2 (g.2⁻¹ l) = l := Equiv.apply_symm_apply g.2 l
    rw [e1, e2] at h
    show g.1⁻¹ x ∈ g.2⁻¹ l ↔ x ∈ l
    exact h.symm

/-- The group of collineations with centre `c` and axis `a`: the collineations fixing every
point of `a` and every line through `c`.  These are the `(c, a)`-elations if `c ∈ a` and the
`(c, a)`-homologies if `c ∉ a`. -/
def centralCollineations {P L : Type*} [Membership P L] (c : P) (a : L) :
    Subgroup (Equiv.Perm P × Equiv.Perm L) where
  carrier := {g | g ∈ collineations P L ∧ (∀ x, x ∈ a → g.1 x = x) ∧ (∀ l, c ∈ l → g.2 l = l)}
  mul_mem' := by
    intro g h hg hh
    refine ⟨mul_mem hg.1 hh.1, fun x hx => ?_, fun l hl => ?_⟩
    · show g.1 (h.1 x) = x
      rw [hh.2.1 x hx, hg.2.1 x hx]
    · show g.2 (h.2 l) = l
      rw [hh.2.2 l hl, hg.2.2 l hl]
  one_mem' := ⟨one_mem _, fun _ _ => rfl, fun _ _ => rfl⟩
  inv_mem' := by
    intro g hg
    refine ⟨inv_mem hg.1, fun x hx => ?_, fun l hl => ?_⟩
    · show g.1⁻¹ x = x
      rw [Equiv.Perm.inv_eq_iff_eq]; exact (hg.2.1 x hx).symm
    · show g.2⁻¹ l = l
      rw [Equiv.Perm.inv_eq_iff_eq]; exact (hg.2.2 l hl).symm

section

variable {P L : Type*} [Membership P L]

theorem mem_fixed_line {g : Equiv.Perm P × Equiv.Perm L} (hg : g ∈ collineations P L) {l : L}
    (gl : g.2 l = l) (x : P) : g.1 x ∈ l ↔ x ∈ l := by
  have h := hg x l
  rwa [gl] at h

variable [ProjectivePlane P L]

theorem exists_line {x y : P} (h : x ≠ y) : ∃ l : L, x ∈ l ∧ y ∈ l :=
  ⟨_, HasLines.mkLine_ax h⟩

theorem exists_point {l m : L} (h : l ≠ m) : ∃ x : P, x ∈ l ∧ x ∈ m :=
  ⟨_, HasPoints.mkPoint_ax h⟩

theorem pt_unique {x y : P} {l m : L} (hlm : l ≠ m) (hxl : x ∈ l) (hxm : x ∈ m) (hyl : y ∈ l)
    (hym : y ∈ m) : x = y :=
  (Nondegenerate.eq_or_eq hxl hyl hxm hym).resolve_right hlm

theorem ln_unique {x y : P} {l m : L} (hxy : x ≠ y) (hxl : x ∈ l) (hyl : y ∈ l) (hxm : x ∈ m)
    (hym : y ∈ m) : l = m :=
  (Nondegenerate.eq_or_eq hxl hyl hxm hym).resolve_left hxy

theorem line_fixed {g : Equiv.Perm P × Equiv.Perm L} (hg : g ∈ collineations P L) {x y : P}
    {l : L} (hxy : x ≠ y) (hx : x ∈ l) (hy : y ∈ l) (gx : g.1 x = x) (gy : g.1 y = y) :
    g.2 l = l := by
  have h1 : x ∈ g.2 l := by
    have h := (hg x l).2 hx
    rwa [gx] at h
  have h2 : y ∈ g.2 l := by
    have h := (hg y l).2 hy
    rwa [gy] at h
  exact ln_unique hxy h1 h2 hx hy

theorem point_fixed {g : Equiv.Perm P × Equiv.Perm L} (hg : g ∈ collineations P L) {x : P}
    {l m : L} (hlm : l ≠ m) (hl : x ∈ l) (hm : x ∈ m) (gl : g.2 l = l) (gm : g.2 m = m) :
    g.1 x = x :=
  pt_unique hlm ((mem_fixed_line hg gl x).2 hl) ((mem_fixed_line hg gm x).2 hm) hl hm

variable [Finite P] [Finite L]

/-- Every line has a point different from two given points. -/
theorem exists_point_ne (l : L) (a b : P) : ∃ x, x ∈ l ∧ x ≠ a ∧ x ≠ b := by
  by_contra h
  push Not at h
  have h2 := ProjectivePlane.two_lt_pointCount P l
  unfold pointCount at h2
  have h3 : Nat.card {x : P // x ∈ l} ≤ Nat.card Bool := by
    apply Nat.card_le_card_of_injective (fun x => decide (x.1 = a))
    intro x y hxy
    simp only [decide_eq_decide] at hxy
    apply Subtype.ext
    by_cases hx : x.1 = a
    · rw [hx]; exact (hxy.1 hx).symm
    · have hy : y.1 ≠ a := fun h' => hx (hxy.2 h')
      rw [h x.1 x.2 hx, h y.1 y.2 hy]
  rw [Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at h3
  omega

/-- Every point is on a line different from two given lines. -/
theorem exists_line_ne (x : P) (l m : L) : ∃ u : L, x ∈ u ∧ u ≠ l ∧ u ≠ m := by
  by_contra h
  push Not at h
  have h2 := ProjectivePlane.two_lt_lineCount L x
  unfold lineCount at h2
  have h3 : Nat.card {u : L // x ∈ u} ≤ Nat.card Bool := by
    apply Nat.card_le_card_of_injective (fun u => decide (u.1 = l))
    intro u v huv
    simp only [decide_eq_decide] at huv
    apply Subtype.ext
    by_cases hu : u.1 = l
    · rw [hu]; exact (huv.1 hu).symm
    · have hv : v.1 ≠ l := fun h' => hu (huv.2 h')
      rw [h u.1 u.2 hu, h v.1 v.2 hv]
  rw [Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at h3
  omega

/-- A collineation fixing every point is the identity. -/
theorem eq_one_of_points {g : Equiv.Perm P × Equiv.Perm L} (hg : g ∈ collineations P L)
    (h : ∀ x, g.1 x = x) : g = 1 := by
  refine Prod.ext (Equiv.ext h) (Equiv.ext fun l => ?_)
  obtain ⟨a, -⟩ := Nondegenerate.exists_point (P := P) l
  obtain ⟨x, hx, -, -⟩ := exists_point_ne l a a
  obtain ⟨y, hy, hyx, -⟩ := exists_point_ne l x x
  exact line_fixed hg (Ne.symm hyx) hx hy (h x) (h y)

/-- An elation fixing an affine point is the identity. -/
theorem elation_eq_one {c : P} {a : L} (hc : c ∈ a) {g : Equiv.Perm P × Equiv.Perm L}
    (hg : g ∈ centralCollineations c a) {Q : P} (hQ : Q ∉ a) (gQ : g.1 Q = Q) : g = 1 := by
  have stepA : ∀ Q, Q ∉ a → g.1 Q = Q → ∀ w : L, c ∈ w → Q ∈ w → ∀ R, R ∉ a → R ∉ w →
      g.1 R = R := by
    intro Q hQ gQ w hcw hQw R hR hRw
    have hcR : c ≠ R := fun h => hR (by rw [← h]; exact hc)
    have hQR : Q ≠ R := fun h => hRw (by rw [← h]; exact hQw)
    have hcQ : c ≠ Q := fun h => hQ (by rw [← h]; exact hc)
    obtain ⟨v, hcv, hRv⟩ := exists_line (L := L) hcR
    obtain ⟨m, hQm, hRm⟩ := exists_line (L := L) hQR
    have hma : m ≠ a := fun h => hQ (by rw [← h]; exact hQm)
    obtain ⟨S, hSm, hSa⟩ := exists_point (P := P) hma
    have hQS : Q ≠ S := fun h => hQ (by rw [h]; exact hSa)
    have gm : g.2 m = m := line_fixed hg.1 hQS hQm hSm gQ (hg.2.1 S hSa)
    have gv : g.2 v = v := hg.2.2 v hcv
    have hmv : m ≠ v := by
      intro h
      have hQv : Q ∈ v := by rw [← h]; exact hQm
      have hvw : v = w := ln_unique hcQ hcv hQv hcw hQw
      exact hRw (by rw [← hvw]; exact hRv)
    exact point_fixed hg.1 hmv hRm hRv gm gv
  have hcQ : c ≠ Q := fun h => hQ (by rw [← h]; exact hc)
  obtain ⟨w, hcw, hQw⟩ := exists_line (L := L) hcQ
  obtain ⟨u, hcu, hua, huw⟩ := exists_line_ne c a w
  obtain ⟨R, hRu, hRc, -⟩ := exists_point_ne u c c
  have hRa : R ∉ a := fun h => hua (ln_unique hRc hRu hcu h hc)
  have hRw : R ∉ w := fun h => huw (ln_unique hRc hRu hcu h hcw)
  have gR := stepA Q hQ gQ w hcw hQw R hRa hRw
  apply eq_one_of_points hg.1
  intro x
  by_cases hxa : x ∈ a
  · exact hg.2.1 x hxa
  by_cases hxw : x ∈ w
  · have hxu : x ∉ u := fun h => hxa (by
      have h' := pt_unique huw h hxw hcu hcw
      rw [h']; exact hc)
    exact stepA R hRa gR u hcu hRu x hxa hxu
  · exact stepA Q hQ gQ w hcw hQw x hxa hxw

/-- Two elations which agree at an affine point are equal. -/
theorem elation_unique {c : P} {a : L} (hc : c ∈ a) {g h : Equiv.Perm P × Equiv.Perm L}
    (hg : g ∈ centralCollineations c a) (hh : h ∈ centralCollineations c a) {Q : P}
    (hQ : Q ∉ a) (e : g.1 Q = h.1 Q) : g = h := by
  have h1 : g⁻¹ * h = 1 := by
    refine elation_eq_one hc (mul_mem (inv_mem hg) hh) hQ ?_
    show g.1⁻¹ (h.1 Q) = Q
    rw [← e]
    exact Equiv.symm_apply_apply g.1 Q
  exact inv_mul_eq_one.mp h1

omit [Finite P] [Finite L] in
/-- An elation with centre `c` and axis `a` maps a line onto a line through the same point of
`a`; so it cannot map a line onto a different line having an affine point in common with it. -/
theorem elation_line_ne {c : P} {a : L} {g : Equiv.Perm P × Equiv.Perm L}
    (hg : g ∈ centralCollineations c a) {M N : L} (hMN : M ≠ N) {O : P} (hOM : O ∈ M)
    (hON : O ∈ N) (hOa : O ∉ a) : g.2 M ≠ N := by
  intro h
  have hMa : M ≠ a := fun h' => hOa (by rw [← h']; exact hOM)
  obtain ⟨S, hSM, hSa⟩ := exists_point (P := P) hMa
  have hSN : S ∈ N := by
    rw [← h]
    have h' := (hg.1 S M).2 hSM
    rwa [hg.2.1 S hSa] at h'
  exact hOa (by rw [pt_unique hMN hOM hON hSM hSN]; exact hSa)

/-- If the group of `(c, a)`-elations has as many elements as the order of the plane, then it is
transitive on the affine points of each line through `c`. -/
theorem elation_exists {c : P} {a : L} (hc : c ∈ a)
    (hT : Nat.card (centralCollineations c a) = ProjectivePlane.order P L) {w : L} (hcw : c ∈ w)
    {Q Q' : P} (hQ : Q ∉ a) (hQw : Q ∈ w) (hQ' : Q' ∉ a) (hQ'w : Q' ∈ w) :
    ∃ g ∈ centralCollineations c a, g.1 Q = Q' := by
  set S : Set P := {x | x ∈ w ∧ x ∉ a} with hSdef
  let f : centralCollineations c a → P := fun g => g.1.1 Q
  have hinj : Function.Injective f := fun g h e => Subtype.ext (elation_unique hc g.2 h.2 hQ e)
  have hsub : Set.range f ⊆ S := by
    rintro _ ⟨g, rfl⟩
    exact ⟨(mem_fixed_line g.2.1 (g.2.2.2 w hcw) Q).2 hQw,
      fun h => hQ ((mem_fixed_line g.2.1 (g.2.2.2 a hc) Q).1 h)⟩
  have hw : ({x | x ∈ w} : Set P).ncard = ProjectivePlane.order P L + 1 := by
    rw [← Nat.card_coe_set_eq]
    exact ProjectivePlane.pointCount_eq P w
  have hwa : w ≠ a := fun h => hQ (by rw [← h]; exact hQw)
  have hS : S = ({x | x ∈ w} : Set P) \ {c} := by
    ext x
    simp only [hSdef, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun h => h2 (by rw [h]; exact hc)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun h => h2 (pt_unique hwa h1 h hcw hc)⟩
  have hScard : S.ncard = ProjectivePlane.order P L := by
    have h := Set.ncard_sdiff_singleton_add_one (s := ({x | x ∈ w} : Set P)) (a := c) hcw
    rw [← hS, hw] at h
    omega
  have hr : (Set.range f).ncard = ProjectivePlane.order P L := by
    rw [Set.ncard_range_of_injective hinj, hT]
  have hrS : Set.range f = S :=
    Set.eq_of_subset_of_ncard_le hsub (by rw [hScard, hr]) (Set.toFinite S)
  have hQ'S : Q' ∈ S := ⟨hQ'w, hQ'⟩
  rw [← hrS] at hQ'S
  obtain ⟨g, hg⟩ := hQ'S
  exact ⟨g.1, g.2, hg⟩

end

/-- A group of prime order `p` is parametrized by `ZMod p`. -/
theorem exists_param {G : Type*} [Group G] (p : ℕ) [Fact p.Prime] (T : Subgroup G)
    (hT : Nat.card T = p) :
    ∃ e : ZMod p → G, (∀ y, e y ∈ T) ∧ (∀ y y', e (y + y') = e y * e y') ∧
      Function.Injective e ∧ ∀ τ ∈ T, ∃ y, e y = τ := by
  subst hT
  have hcyc : IsCyclic T := isCyclic_of_prime_card rfl
  let ι := zmodCyclicMulEquiv hcyc
  refine ⟨fun y => (ι (Multiplicative.ofAdd y)).1, fun y => (ι _).2, fun y y' => ?_, ?_, ?_⟩
  · show ((ι (Multiplicative.ofAdd (y + y'))) : G) = _
    rw [ofAdd_add, map_mul, Subgroup.coe_mul]
  · intro y y' h
    exact Multiplicative.ofAdd.injective (ι.injective (Subtype.ext h))
  · intro τ hτ
    obtain ⟨m, hm⟩ := ι.surjective ⟨τ, hτ⟩
    refine ⟨Multiplicative.toAdd m, ?_⟩
    show ((ι (Multiplicative.ofAdd (Multiplicative.toAdd m))) : G) = τ
    rw [ofAdd_toAdd, hm]

end Plane

end IndexK
