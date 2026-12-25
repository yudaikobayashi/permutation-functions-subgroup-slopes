import IndexK.Index4.Defs

/-!
# Theorem 2 for `p = 13` (Appendix A of the paper)

`thm2P13 : Thm2P13`.  The proof is the appendix: the normalization (translation, scaling of `y`
by an element of `C = {1,3,9}`, and the map `(x,y) ↦ (2y,2x)` for the coset `{7,8,11}`), and the
two case distinctions with 26 rows each (`tree2`, `tree4`), which are checked by the kernel
(`decide +kernel` on a `Bool`-valued checker working with natural numbers), together with a
soundness theorem for the checker (`sound`).
-/

open Polynomial Polynomial.Bivariate
open scoped Classical

namespace IndexK
namespace P13

/-! ## Property (P) for a relation -/

/-- Property (P) for `p = 13`, `C = {1,3,9}`, for a set of points given as a relation: every line
with slope in `{0,1,3,9,∞}` contains exactly one point. -/
structure PP (G : ZMod 13 → ZMod 13 → Prop) : Prop where
  func : ∀ {x y1 y2}, G x y1 → G x y2 → y1 = y2
  tot : ∀ x, ∃ y, G x y
  inj : ∀ c : ZMod 13, (c = 0 ∨ c ^ 3 = 1) → ∀ {x1 y1 x2 y2}, G x1 y1 → G x2 y2 →
    y1 - c * x1 = y2 - c * x2 → x1 = x2
  surj : ∀ c : ZMod 13, (c = 0 ∨ c ^ 3 = 1) → ∀ t, ∃ x y, G x y ∧ y - c * x = t

theorem h14 : (14 : ZMod 13) = 1 := by decide

theorem PP.ofFun (f : ZMod 13 → ZMod 13)
    (H : ∀ c : ZMod 13, (c = 0 ∨ c ^ 3 = 1) → Function.Bijective (fun x => f x - c * x)) :
    PP (fun x y => f x = y) where
  func := fun h1 h2 => h1.symm.trans h2
  tot := fun x => ⟨f x, rfl⟩
  inj := by
    intro c hc x1 y1 x2 y2 h1 h2 h
    subst h1; subst h2
    exact (H c hc).injective h
  surj := by
    intro c hc t
    obtain ⟨x, hx⟩ := (H c hc).surjective t
    exact ⟨x, f x, rfl, hx⟩

/-- Translation in `y`. -/
theorem PP.trans {G : ZMod 13 → ZMod 13 → Prop} (h : PP G) (b : ZMod 13) :
    PP (fun x y => G x (y + b)) where
  func := fun h1 h2 => add_right_cancel (h.func h1 h2)
  tot := by
    intro x
    obtain ⟨y, hy⟩ := h.tot x
    exact ⟨y - b, by rwa [sub_add_cancel]⟩
  inj := by
    intro c hc x1 y1 x2 y2 h1 h2 e
    exact h.inj c hc h1 h2 (by linear_combination e)
  surj := by
    intro c hc t
    obtain ⟨x, y, hxy, e⟩ := h.surj c hc (t + b)
    exact ⟨x, y - b, by rwa [sub_add_cancel], by linear_combination e⟩

/-- The map `(x, y) ↦ (x, γ y)`, `γ ∈ C` (here `d = γ⁻¹`). -/
theorem PP.scale {G : ZMod 13 → ZMod 13 → Prop} (h : PP G) (d : ZMod 13) (hd : d ^ 3 = 1) :
    PP (fun x y => G x (d * y)) where
  func := by
    intro x y1 y2 h1 h2
    have := h.func h1 h2
    linear_combination d ^ 2 * this - (y1 - y2) * hd
  tot := by
    intro x
    obtain ⟨y, hy⟩ := h.tot x
    have e : d * (d ^ 2 * y) = y := by linear_combination y * hd
    exact ⟨d ^ 2 * y, by rwa [e]⟩
  inj := by
    intro c hc x1 y1 x2 y2 h1 h2 e
    have hc' : d * c = 0 ∨ (d * c) ^ 3 = 1 := by
      rcases hc with rfl | hc
      · left; simp
      · right; rw [mul_pow, hd, hc, one_mul]
    exact h.inj (d * c) hc' h1 h2 (by linear_combination d * e)
  surj := by
    intro c hc t
    have hc' : d * c = 0 ∨ (d * c) ^ 3 = 1 := by
      rcases hc with rfl | hc
      · left; simp
      · right; rw [mul_pow, hd, hc, one_mul]
    obtain ⟨x, y, hxy, e⟩ := h.surj (d * c) hc' (d * t)
    have e1 : d * (d ^ 2 * y) = y := by linear_combination y * hd
    exact ⟨x, d ^ 2 * y, by rwa [e1], by linear_combination d ^ 2 * e + (c * x + t) * hd⟩

/-- The map `(x, y) ↦ (2y, 2x)` (`7 = 2⁻¹`). -/
theorem PP.swap {G : ZMod 13 → ZMod 13 → Prop} (h : PP G) :
    PP (fun x y => G (7 * y) (7 * x)) where
  func := by
    intro x y1 y2 h1 h2
    have := h.inj 0 (Or.inl rfl) h1 h2 (by ring)
    linear_combination 2 * this - (y1 - y2) * h14
  tot := by
    intro x
    obtain ⟨u, w, huw, e⟩ := h.surj 0 (Or.inl rfl) (7 * x)
    have e1 : 7 * (2 * u) = u := by linear_combination u * h14
    have e2 : 7 * x = w := by linear_combination -e
    exact ⟨2 * u, by rw [e1, e2]; exact huw⟩
  inj := by
    intro c hc x1 y1 x2 y2 h1 h2 e
    have hy : y1 = y2 := by
      rcases hc with rfl | hc
      · linear_combination e
      · have hc2 : (c ^ 2) ^ 3 = 1 := by rw [← pow_mul, mul_comm, pow_mul, hc, one_pow]
        have := h.inj (c ^ 2) (Or.inr hc2) h1 h2
          (by linear_combination (-7 * c ^ 2) * e - 7 * (x1 - x2) * hc)
        linear_combination 2 * this - (y1 - y2) * h14
    subst hy
    have := h.func h1 h2
    linear_combination 2 * this - (x1 - x2) * h14
  surj := by
    intro c hc t
    rcases hc with rfl | hc
    · obtain ⟨w, hY⟩ := h.tot (7 * t)
      have e1 : 7 * (2 * w) = w := by linear_combination w * h14
      exact ⟨2 * w, t, by rwa [e1], by ring⟩
    · have hc2 : (c ^ 2) ^ 3 = 1 := by rw [← pow_mul, mul_comm, pow_mul, hc, one_pow]
      obtain ⟨u, w, huw, e⟩ := h.surj (c ^ 2) (Or.inr hc2) (-7 * c ^ 2 * t)
      have e1 : 7 * (2 * u) = u := by linear_combination u * h14
      have e2 : 7 * (2 * w) = w := by linear_combination w * h14
      exact ⟨2 * w, 2 * u, by rwa [e1, e2],
        by linear_combination (-2 * c) * e - 2 * u * hc + 14 * t * hc + t * h14⟩

/-! ## The checker (on natural numbers) -/

/-- A point, with coordinates read modulo 13. -/
abbrev Pt := ℕ × ℕ

/-- The case distinction. `node v c t kids`: a row naming the line `x = t` (if `v`) or
`y - c x = t`; `kids` is the list (`cons x y sub rest`, ended by `nil`) of the points of the row
with the sub-trees treating them. `fin`: "all 13 points chosen". -/
inductive T where
  | fin : T
  | nil : T
  | node (v : Bool) (c t : ℕ) (kids : T) : T
  | cons (x y : ℕ) (sub rest : T) : T

/-- The line through `P` and `Q` does not have slope `c`. -/
def sl (c : ℕ) (P Q : Pt) : Bool := (P.2 + c * Q.1) % 13 != (Q.2 + c * P.1) % 13

/-- `P ≠ Q` and the line joining them has slope outside `{0,1,3,9,∞}`. -/
def compat (P Q : Pt) : Bool :=
  (P.1 % 13 != Q.1 % 13) && sl 0 P Q && sl 1 P Q && sl 3 P Q && sl 9 P Q

/-- `P` is allowed with respect to `S`. -/
def allowed (P : Pt) (S : List Pt) : Bool := S.all (compat P)

def onLine (v : Bool) (c t : ℕ) (P : Pt) : Bool :=
  if v then P.1 % 13 == t % 13 else P.2 % 13 == (c * P.1 + t) % 13

/-- The line contains no point of `S`. -/
def avoid (v : Bool) (c t : ℕ) (S : List Pt) : Bool := S.all fun Q => !onLine v c t Q

/-- The `i`-th point of the line. -/
def pt (v : Bool) (c t i : ℕ) : Pt := if v then (t, i) else (i, (c * i + t) % 13)

/-- The slope is in `{0,1,3,9,∞}`. -/
def okc (v : Bool) (c : ℕ) : Bool := v || c == 0 || c == 1 || c == 3 || c == 9

/-- Every point listed in the row is a point of the line that is allowed with respect to `S`
(not needed for soundness; it makes the checker verify that the list of the row is exactly the
list of allowed points). -/
def listed (v : Bool) (c t : ℕ) (S : List Pt) : T → Bool
  | .nil => true
  | .cons x y _ rest => onLine v c t (x, y) && allowed (x, y) S && listed v c t S rest
  | _ => false

/-- The checker. `chk lam t none S`: the row `t` (and everything below it) is correct for the set
`S`. `chk lam kids (some P) S`: the point `P` is in the list `kids`, and its sub-tree is correct
for `P :: S`. -/
def chk (lam : ℕ) : T → Option Pt → List Pt → Bool
  | .fin, none, S => (List.range 13).all fun i => S.any fun Q => Q.1 == i && Q.2 == lam * i % 13
  | .node v c t kids, none, S =>
      okc v c && avoid v c t S && listed v c t S kids &&
      (List.range 13).all fun i =>
        !(allowed (pt v c t i) S) || chk lam kids (some (pt v c t i)) S
  | .cons x y sub rest, some P, S =>
      if (x == P.1 && y == P.2) = true then chk lam sub none (P :: S) else chk lam rest (some P) S
  | _, _, _ => false

/-- The 26 rows of the case `λ = 2` of Appendix A. -/
def tree2 : T :=
  (.node false 3 5
  (.cons 5 7 (.node false 0 4
    (.cons 8 4 (.node false 0 3
      (.cons 11 3 (.node false 9 11 .nil) .nil))
    (.cons 11 4 (.node false 1 5 .nil) .nil)))
  (.cons 6 10 (.node false 0 3
    (.cons 5 3 (.node false 0 11 .nil)
    (.cons 7 3 (.node true 0 10
      (.cons 10 8 (.node false 1 3 .nil) .nil)) .nil)))
  (.cons 8 3 (.node false 0 4
    (.cons 2 4 (.node false 3 1
      (.cons 12 11 (.node true 0 6
        (.cons 6 12 (.node true 0 3
          (.cons 3 6 (.node true 0 5
            (.cons 5 10 (.node true 0 4
              (.cons 4 8 (.node true 0 7
                (.cons 7 1 (.node true 0 9
                  (.cons 9 5 (.node true 0 10
                    (.cons 10 7 (.node true 0 11
                      (.cons 11 9 .fin .nil)) .nil)) .nil)) .nil)) .nil)) .nil)) .nil)) .nil)) .nil))
    (.cons 5 4 (.node false 0 10 .nil) .nil)))
  (.cons 9 6 (.node false 3 7
    (.cons 6 12 (.node true 0 8 .nil) .nil))
  (.cons 10 9 (.node true 0 11
    (.cons 11 3 (.node true 0 6 .nil)
    (.cons 11 4 (.node false 0 11 .nil) .nil))) .nil))))))

/-- The 26 rows of the case `λ = 4` of Appendix A. -/
def tree4 : T :=
  (.node false 9 10
  (.cons 3 11 (.node false 0 7
    (.cons 5 7 (.node true 0 6 .nil)
    (.cons 9 7 (.node false 3 5 .nil) .nil)))
  (.cons 6 12 (.node true 0 5
    (.cons 5 7 (.node false 0 11 .nil)
    (.cons 5 10 (.node false 1 2 .nil) .nil)))
  (.cons 10 9 (.node true 0 11
    (.cons 11 2 (.node false 9 12
      (.cons 6 1 (.node false 9 5 .nil) .nil))
    (.cons 11 6 (.node false 3 7 .nil) .nil)))
  (.cons 11 5 (.node false 9 2
    (.cons 10 1 (.node true 0 12
      (.cons 12 9 (.node false 1 1
        (.cons 9 10 (.node true 0 5
          (.cons 5 7 (.node true 0 2
            (.cons 2 8 (.node true 0 3
              (.cons 3 12 (.node true 0 4
                (.cons 4 3 (.node true 0 6
                  (.cons 6 11 (.node true 0 7
                    (.cons 7 2 (.node true 0 8
                      (.cons 8 6 .fin .nil)) .nil)) .nil)) .nil)) .nil)) .nil)) .nil)) .nil)) .nil)) .nil))
  (.cons 12 1 (.node false 0 5
    (.cons 7 5 (.node false 9 12
      (.cons 10 11 (.node false 9 5 .nil) .nil))
    (.cons 8 5 (.node false 1 8 .nil) .nil))) .nil))))))

/-- All 26 rows of the case `λ = 2` are correct. -/
theorem check2 : chk 2 tree2 none [(1, 2), (0, 0)] = true := by decide +kernel

/-- All 26 rows of the case `λ = 4` are correct. -/
theorem check4 : chk 4 tree4 none [(1, 4), (0, 0)] = true := by decide +kernel

/-! ## Soundness of the checker -/

section sound
variable {G : ZMod 13 → ZMod 13 → Prop}

/-- The point (read modulo 13) is in the set. -/
def InG (G : ZMod 13 → ZMod 13 → Prop) (P : Pt) : Prop := G (P.1 : ZMod 13) (P.2 : ZMod 13)

theorem sl_of (hG : PP G) (c : ℕ) (hc : (c : ZMod 13) = 0 ∨ (c : ZMod 13) ^ 3 = 1) {P Q : Pt}
    (hP : InG G P) (hQ : InG G Q) (hx : (P.1 : ZMod 13) ≠ Q.1) : sl c P Q = true := by
  simp only [sl, bne_iff_ne, ne_eq]
  intro h
  apply hx
  have h' : ((P.2 + c * Q.1 : ℕ) : ZMod 13) = ((Q.2 + c * P.1 : ℕ) : ZMod 13) :=
    (ZMod.natCast_eq_natCast_iff' _ _ 13).2 h
  push_cast at h'
  exact hG.inj c hc hP hQ (by linear_combination h')

theorem compat_of (hG : PP G) {P Q : Pt}
    (hP : InG G P) (hQ : InG G Q) (hx : (P.1 : ZMod 13) ≠ Q.1) : compat P Q = true := by
  have h0 := sl_of hG 0 (Or.inl (by simp)) hP hQ hx
  have h1 := sl_of hG 1 (Or.inr (by simp)) hP hQ hx
  have h3 := sl_of hG 3 (Or.inr (by decide)) hP hQ hx
  have h9 := sl_of hG 9 (Or.inr (by decide)) hP hQ hx
  have hne : (P.1 % 13 != Q.1 % 13) = true := by
    simp only [bne_iff_ne, ne_eq]
    intro h
    exact hx ((ZMod.natCast_eq_natCast_iff' _ _ 13).2 h)
  simp only [compat, hne, h0, h1, h3, h9, Bool.and_self]

theorem okc_cast {c : ℕ} (hc : okc false c = true) :
    (c : ZMod 13) = 0 ∨ (c : ZMod 13) ^ 3 = 1 := by
  simp only [okc, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at hc
  rcases hc with ((rfl | rfl) | rfl) | rfl
  · left; simp
  · right; simp
  · right; decide
  · right; decide

/-- Every line with slope in `{0,1,3,9,∞}` contains a point of the set. -/
theorem exists_pt (hG : PP G) (v : Bool) (c t : ℕ) (hc : okc v c = true) :
    ∃ i, i < 13 ∧ InG G (pt v c t i) := by
  cases v with
  | true =>
    obtain ⟨y, hy⟩ := hG.tot (t : ZMod 13)
    refine ⟨y.val, ZMod.val_lt y, ?_⟩
    simp only [pt, InG, ite_true, ZMod.natCast_zmod_val]
    exact hy
  | false =>
    obtain ⟨x, y, hxy, e⟩ := hG.surj (c : ZMod 13) (okc_cast hc) (t : ZMod 13)
    refine ⟨x.val, ZMod.val_lt x, ?_⟩
    have e1 : (((c * x.val + t) % 13 : ℕ) : ZMod 13) = y := by
      rw [ZMod.natCast_mod]; push_cast; rw [ZMod.natCast_zmod_val]; linear_combination -e
    simp only [pt, InG, Bool.false_eq_true, ite_false, ZMod.natCast_zmod_val, e1]
    exact hxy

/-- A point of the set on a line is allowed with respect to points of the set off the line. -/
theorem compat_line (hG : PP G) (v : Bool) (c t i : ℕ) {Q : Pt} (hP : InG G (pt v c t i))
    (hQ : InG G Q) (hl : onLine v c t Q = false) : compat (pt v c t i) Q = true := by
  apply compat_of hG hP hQ
  intro hx
  have hy : (((pt v c t i).2 : ℕ) : ZMod 13) = (Q.2 : ZMod 13) := by
    unfold InG at hP hQ
    rw [hx] at hP
    exact hG.func hP hQ
  have : onLine v c t Q = true := by
    cases v with
    | true =>
      simp only [pt, ite_true] at hx
      simp only [onLine, ite_true, beq_iff_eq]
      exact (ZMod.natCast_eq_natCast_iff' _ _ 13).1 hx.symm
    | false =>
      simp only [pt, Bool.false_eq_true, ite_false] at hx hy
      simp only [onLine, Bool.false_eq_true, ite_false, beq_iff_eq]
      apply (ZMod.natCast_eq_natCast_iff' _ _ 13).1
      rw [ZMod.natCast_mod] at hy
      push_cast at hy ⊢
      rw [← hy, hx]
  rw [this] at hl
  cases hl

theorem sound (hG : PP G) (lam : ℕ) : ∀ (t : T) (o : Option Pt) (S : List Pt),
    chk lam t o S = true → (∀ Q ∈ S, InG G Q) → (∀ P, o = some P → InG G P) →
    ∀ i, i < 13 → InG G (i, lam * i % 13) := by
  intro t
  induction t with
  | fin =>
    intro o S h hS _ i hi
    cases o with
    | some P => simp [chk] at h
    | none =>
      simp only [chk, List.all_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true,
        beq_iff_eq] at h
      obtain ⟨Q, hQ, h1, h2⟩ := h i hi
      have := hS Q hQ
      unfold InG at this ⊢
      rw [h1, h2] at this
      exact this
  | nil =>
    intro o S h
    cases o <;> simp [chk] at h
  | node v c t kids ih =>
    intro o S h hS _
    cases o with
    | some P => simp [chk] at h
    | none =>
      simp only [chk, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
        Bool.not_eq_true'] at h
      obtain ⟨⟨⟨hc, hav⟩, _⟩, hk⟩ := h
      obtain ⟨i, hi, hP⟩ := exists_pt hG v c t hc
      rcases hk i hi with h1 | h1
      · have hall : allowed (pt v c t i) S = true := by
          unfold allowed
          rw [List.all_eq_true]
          intro Q hQ
          refine compat_line hG v c t i hP (hS Q hQ) ?_
          unfold avoid at hav
          rw [List.all_eq_true] at hav
          simpa using hav Q hQ
        rw [hall] at h1
        cases h1
      · refine ih _ _ h1 hS ?_
        intro P hPe
        cases hPe
        exact hP
  | cons x y sub rest ih1 ih2 =>
    intro o S h hS ho
    cases o with
    | none => simp [chk] at h
    | some P =>
      simp only [chk] at h
      by_cases hxy : (x == P.1 && y == P.2) = true
      · simp only [hxy, ↓reduceIte] at h
        refine ih1 none (P :: S) h ?_ (by intro _ hh; cases hh)
        intro Q hQ
        rcases List.mem_cons.1 hQ with rfl | hQ
        · exact ho _ rfl
        · exact hS Q hQ
      · simp only [hxy] at h
        exact ih2 (some P) S h hS ho

theorem line_of (lam : ℕ) (H : ∀ i, i < 13 → InG G (i, lam * i % 13)) (x : ZMod 13) :
    G x ((lam : ZMod 13) * x) := by
  have := H x.val (ZMod.val_lt x)
  simpa only [InG, ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_zmod_val] using this

/-- The case `λ = 2` of Appendix A. -/
theorem line2 (hG : PP G) (h0 : G 0 0) (h1 : G 1 2) : ∀ x, G x (2 * x) := by
  have H := sound hG 2 tree2 none _ check2
    (by
      intro Q hQ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ
      rcases hQ with rfl | rfl
      · simpa [InG] using h1
      · simpa [InG] using h0)
    (by intro _ hh; cases hh)
  intro x
  simpa using line_of 2 H x

/-- The case `λ = 4` of Appendix A. -/
theorem line4 (hG : PP G) (h0 : G 0 0) (h1 : G 1 4) : ∀ x, G x (4 * x) := by
  have H := sound hG 4 tree4 none _ check4
    (by
      intro Q hQ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ
      rcases hQ with rfl | rfl
      · simpa [InG] using h1
      · simpa [InG] using h0)
    (by intro _ hh; cases hh)
  intro x
  simpa using line_of 4 H x

/-! ## Normalization -/

theorem cosets : ∀ l : ZMod 13, l ≠ 0 → l ≠ 1 → l ≠ 3 → l ≠ 9 →
    ∃ d m : ZMod 13, d ^ 3 = 1 ∧ l = d * m ∧ (m = 2 ∨ m = 4 ∨ m = 7) := by decide

/-- Appendix A: a set with property (P) through `(0,0)` is a line through `(0,0)`. -/
theorem line_of_PP (hG : PP G) (h0 : G 0 0) : ∃ a : ZMod 13, ∀ x, G x (a * x) := by
  obtain ⟨l, hl⟩ := hG.tot 1
  have ns : ∀ c : ZMod 13, (c = 0 ∨ c ^ 3 = 1) → l ≠ c := by
    intro c hc e
    have := hG.inj c hc hl h0 (by rw [e]; ring)
    exact absurd this (by decide)
  obtain ⟨d, m, hd, rfl, hm⟩ := cosets l (ns 0 (Or.inl rfl)) (ns 1 (Or.inr (by decide)))
    (ns 3 (Or.inr (by decide))) (ns 9 (Or.inr (by decide)))
  have h2 := hG.scale d hd
  have g0 : (fun x y => G x (d * y)) 0 0 := by simpa using h0
  have key : ∃ a : ZMod 13, ∀ x, G x (d * (a * x)) := by
    rcases hm with rfl | rfl | rfl
    · exact ⟨2, line2 h2 g0 hl⟩
    · exact ⟨4, line4 h2 g0 hl⟩
    · have h3 := h2.swap
      have e72 : (7 * 2 : ZMod 13) = 1 := by decide
      have H := line2 h3 (by simpa using h0) (by simpa only [e72, mul_one] using hl)
      refine ⟨7, fun x => ?_⟩
      have := H x
      have e1 : (7 : ZMod 13) * (2 * x) = x := by linear_combination x * h14
      simpa only [e1] using this
  obtain ⟨a, ha⟩ := key
  exact ⟨d * a, fun x => by simpa only [mul_assoc] using ha x⟩

end sound

/-- **Theorem 2 for `p = 13`** (Appendix A). -/
theorem thm2P13 : Thm2P13 := by
  intro f H
  have h1 := (PP.ofFun f H).trans (f 0)
  obtain ⟨a, ha⟩ := line_of_PP h1 (by simp)
  exact ⟨a, f 0, ha⟩

end P13
end IndexK

#print axioms IndexK.P13.thm2P13
