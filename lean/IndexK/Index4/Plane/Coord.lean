/-
Theorem 3 of the paper, Stage 2, part 2: coordinates on the affine points from the group of
`(P, ℓ)`-elations, lines as graphs of functions, the family `𝓕`, and the action of the
homologies with centre `P` and axis `B` (§9, paragraphs 1-3).
-/
import IndexK.Index4.Plane.Geom

open Polynomial Polynomial.Bivariate

open scoped Classical

namespace IndexK

namespace Plane

open Configuration

section

variable {P L : Type*} [Membership P L]

theorem mem_cc {c : P} {a : L} {g : Equiv.Perm P × Equiv.Perm L} :
    g ∈ centralCollineations c a ↔
      g ∈ collineations P L ∧ (∀ x, x ∈ a → g.1 x = x) ∧ (∀ l, c ∈ l → g.2 l = l) :=
  Iff.rfl

/-- The data used for the coordinates: `P₀ ∈ ℓ`, two lines `B ≠ D` not through `P₀` meeting in
an affine point, and a parametrization `e : F_p → T` of the group `T` of `(P₀, ℓ)`-elations,
which acts regularly on the affine points of each line through `P₀`. -/
structure Frame (p : ℕ) (P₀ : P) (ℓ B D : L) (e : ZMod p → Equiv.Perm P × Equiv.Perm L) :
    Prop where
  hP : P₀ ∈ ℓ
  hB : P₀ ∉ B
  hD : P₀ ∉ D
  hBD : B ≠ D
  hO : ∃ O, O ∈ B ∧ O ∈ D ∧ O ∉ ℓ
  mem : ∀ y, e y ∈ centralCollineations P₀ ℓ
  add : ∀ y y', e (y + y') = e y * e y'
  inj : Function.Injective e
  surj : ∀ τ ∈ centralCollineations P₀ ℓ, ∃ y, e y = τ
  reg : ∀ w : L, P₀ ∈ w → ∀ Q Q', Q ∉ ℓ → Q ∈ w → Q' ∉ ℓ → Q' ∈ w → ∃ y, (e y).1 Q = Q'
  free : ∀ y y' Q, Q ∉ ℓ → (e y).1 Q = (e y').1 Q → y = y'

/-- The affine point with coordinates `(x, y)`: the image under the elation `e y` of the point
`β x` of `B`. -/
def pt {p : ℕ} (e : ZMod p → Equiv.Perm P × Equiv.Perm L) (β : ZMod p → P)
    (z : ZMod p × ZMod p) : P := (e z.2).1 (β z.1)

/-- The family `𝓕`: the functions whose graphs are the lines through the origin `(0, 0)` not
through `P₀`. -/
def Fam {p : ℕ} (P₀ : P) (e : ZMod p → Equiv.Perm P × Equiv.Perm L) (β : ZMod p → P) :
    Set (ZMod p → ZMod p) :=
  {φ | φ 0 = 0 ∧ ∃ M : L, P₀ ∉ M ∧ ∀ x y, pt e β (x, y) ∈ M ↔ y = φ x}

theorem mem_Fam {p : ℕ} {P₀ : P} {e : ZMod p → Equiv.Perm P × Equiv.Perm L} {β : ZMod p → P}
    {φ : ZMod p → ZMod p} :
    φ ∈ Fam P₀ e β ↔ φ 0 = 0 ∧ ∃ M : L, P₀ ∉ M ∧ ∀ x y, pt e β (x, y) ∈ M ↔ y = φ x :=
  Iff.rfl

variable [ProjectivePlane P L]

theorem meet_unique {P₀ : P} {M w : L} (hM : P₀ ∉ M) (hw : P₀ ∈ w) {Q Q' : P} (h1 : Q ∈ M)
    (h2 : Q ∈ w) (h3 : Q' ∈ M) (h4 : Q' ∈ w) : Q = Q' :=
  pt_unique (fun h => hM (by rw [h]; exact hw)) h1 h2 h3 h4

variable [Finite P] [Finite L]

/-- First paragraph of §9: a `(P₀, ℓ)`-transitive plane of prime order `p` has a frame. -/
theorem exists_frame (p : ℕ) [Fact p.Prime] (hp : ProjectivePlane.order P L = p) {P₀ : P}
    {ℓ B : L} (hP : P₀ ∈ ℓ) (hT : Nat.card (centralCollineations P₀ ℓ) = p) (hB : P₀ ∉ B) :
    ∃ (D : L) (e : ZMod p → Equiv.Perm P × Equiv.Perm L), Frame p P₀ ℓ B D e := by
  have hBℓ : B ≠ ℓ := fun h => hB (by rw [h]; exact hP)
  obtain ⟨S, hSB, hSℓ⟩ := exists_point (P := P) hBℓ
  obtain ⟨O, hOB, hOS, -⟩ := exists_point_ne B S S
  have hOℓ : O ∉ ℓ := fun h => hOS (pt_unique hBℓ hOB h hSB hSℓ)
  have hPO : P₀ ≠ O := fun h => hOℓ (by rw [← h]; exact hP)
  obtain ⟨w, hPw, hOw⟩ := exists_line (L := L) hPO
  obtain ⟨D, hOD, hDB, hDw⟩ := exists_line_ne O B w
  have hD : P₀ ∉ D := fun h => hDw (ln_unique hPO h hOD hPw hOw)
  obtain ⟨e, emem, eadd, einj, esurj⟩ := exists_param p (centralCollineations P₀ ℓ) hT
  refine ⟨D, e, hP, hB, hD, Ne.symm hDB, ⟨O, hOB, hOD, hOℓ⟩, emem, eadd, einj, esurj, ?_, ?_⟩
  · intro w hw Q Q' hQ hQw hQ' hQ'w
    obtain ⟨g, hg, hgQ⟩ := elation_exists hP (hT.trans hp.symm) hw hQ hQw hQ' hQ'w
    obtain ⟨y, hy⟩ := esurj g hg
    exact ⟨y, by rw [hy]; exact hgQ⟩
  · intro y y' Q hQ h
    exact einj (elation_unique hP (emem y) (emem y') hQ h)

namespace Frame

variable {p : ℕ} [Fact p.Prime] {P₀ : P} {ℓ B D : L}
  {e : ZMod p → Equiv.Perm P × Equiv.Perm L} {β : ZMod p → P}

theorem zero (F : Frame p P₀ ℓ B D e) : e 0 = 1 := by
  have h := F.add 0 0
  rw [add_zero] at h
  exact mul_left_cancel (a := e 0) (by rw [mul_one]; exact h.symm)

theorem aff (F : Frame p P₀ ℓ B D e) (y : ZMod p) (Q : P) : (e y).1 Q ∈ ℓ ↔ Q ∈ ℓ :=
  mem_fixed_line (F.mem y).1 ((F.mem y).2.2 ℓ F.hP) Q

theorem vert (F : Frame p P₀ ℓ B D e) (y : ZMod p) {w : L} (hw : P₀ ∈ w) (Q : P) :
    (e y).1 Q ∈ w ↔ Q ∈ w :=
  mem_fixed_line (F.mem y).1 ((F.mem y).2.2 w hw) Q

/-- For every `x` there is an affine point `b` of `B` such that `e x` maps `b` into `D`. -/
theorem exists_beta (F : Frame p P₀ ℓ B D e) :
    ∃ β : ZMod p → P, ∀ x, β x ∈ B ∧ β x ∉ ℓ ∧ (e x).1 (β x) ∈ D := by
  obtain ⟨O, hOB, hOD, hOℓ⟩ := F.hO
  have h : ∀ x, ∃ b, b ∈ B ∧ b ∉ ℓ ∧ (e x).1 b ∈ D := by
    intro x
    have hmem : (e x)⁻¹ ∈ centralCollineations P₀ ℓ := inv_mem (F.mem x)
    have hne : ((e x)⁻¹).2 D ≠ B := elation_line_ne hmem (Ne.symm F.hBD) hOD hOB hOℓ
    obtain ⟨b, hbB, hbD'⟩ := exists_point (P := P) (Ne.symm hne)
    have hbD : (e x).1 b ∈ D := by
      have h := ((F.mem x).1 b (((e x)⁻¹).2 D)).2 hbD'
      have e2 : (e x).2 (((e x)⁻¹).2 D) = D := Equiv.apply_symm_apply (e x).2 D
      rwa [e2] at h
    refine ⟨b, hbB, fun hbℓ => ?_, hbD⟩
    have hfix : (e x).1 b = b := (F.mem x).2.1 b hbℓ
    rw [hfix] at hbD
    exact hOℓ (by rw [pt_unique F.hBD hOB hOD hbB hbD]; exact hbℓ)
  choose β hβ using h
  exact ⟨β, hβ⟩

theorem beta_inj' (F : Frame p P₀ ℓ B D e) {b : P} (hb : b ∉ ℓ) {x x' : ZMod p}
    (h : (e x).1 b ∈ D) (h' : (e x').1 b ∈ D) : x = x' := by
  have hPb : P₀ ≠ b := fun h => hb (by rw [← h]; exact F.hP)
  obtain ⟨w, hPw, hbw⟩ := exists_line (L := L) hPb
  exact F.free x x' b hb
    (meet_unique F.hD hPw h ((F.vert x hPw b).2 hbw) h' ((F.vert x' hPw b).2 hbw))

theorem beta_inj (F : Frame p P₀ ℓ B D e) (hβ : ∀ x, β x ∈ B ∧ β x ∉ ℓ ∧ (e x).1 (β x) ∈ D)
    {x x' : ZMod p} (h : β x = β x') : x = x' :=
  F.beta_inj' (hβ x).2.1 (hβ x).2.2 (by rw [h]; exact (hβ x').2.2)

theorem beta_unique (F : Frame p P₀ ℓ B D e)
    (hβ : ∀ x, β x ∈ B ∧ β x ∉ ℓ ∧ (e x).1 (β x) ∈ D) {b : P} (hbB : b ∈ B) {x : ZMod p}
    (hbD : (e x).1 b ∈ D) : b = β x := by
  by_contra hne
  obtain ⟨O, hOB, hOD, hOℓ⟩ := F.hO
  have hne' : (e x).1 b ≠ (e x).1 (β x) := fun h => hne ((e x).1.injective h)
  have h1 : (e x).1 b ∈ (e x).2 B := ((F.mem x).1 b B).2 hbB
  have h2 : (e x).1 (β x) ∈ (e x).2 B := ((F.mem x).1 (β x) B).2 (hβ x).1
  have h3 : (e x).2 B = D := ln_unique hne' h1 h2 hbD (hβ x).2.2
  exact elation_line_ne (F.mem x) F.hBD hOB hOD hOℓ h3

theorem pt_aff (F : Frame p P₀ ℓ B D e) (hβ : ∀ x, β x ∈ B ∧ β x ∉ ℓ ∧ (e x).1 (β x) ∈ D)
    (z : ZMod p × ZMod p) : pt e β z ∉ ℓ :=
  fun h => (hβ z.1).2.1 ((F.aff z.2 (β z.1)).1 h)

theorem pt_vert (F : Frame p P₀ ℓ B D e) {w : L} (hw : P₀ ∈ w) (x y : ZMod p) :
    pt e β (x, y) ∈ w ↔ β x ∈ w :=
  F.vert y hw (β x)

theorem pt_inj (F : Frame p P₀ ℓ B D e) (hβ : ∀ x, β x ∈ B ∧ β x ∉ ℓ ∧ (e x).1 (β x) ∈ D)
    {x y x' y' : ZMod p} (h : pt e β (x, y) = pt e β (x', y')) : x = x' ∧ y = y' := by
  have hPb : P₀ ≠ β x := fun h => (hβ x).2.1 (by rw [← h]; exact F.hP)
  obtain ⟨w, hPw, hbw⟩ := exists_line (L := L) hPb
  have h1 : pt e β (x, y) ∈ w := (F.pt_vert hPw x y).2 hbw
  rw [h] at h1
  have h2 : β x' ∈ w := (F.pt_vert hPw x' y').1 h1
  have hb : β x = β x' := meet_unique F.hB hPw (hβ x).1 hbw (hβ x').1 h2
  have hx : x = x' := F.beta_inj hβ hb
  refine ⟨hx, ?_⟩
  subst hx
  exact F.free y y' (β x) (hβ x).2.1 h

theorem pt_surj (F : Frame p P₀ ℓ B D e) (hβ : ∀ x, β x ∈ B ∧ β x ∉ ℓ ∧ (e x).1 (β x) ∈ D)
    {Q : P} (hQ : Q ∉ ℓ) : ∃ x y, pt e β (x, y) = Q := by
  have hPQ : P₀ ≠ Q := fun h => hQ (by rw [← h]; exact F.hP)
  obtain ⟨w, hPw, hQw⟩ := exists_line (L := L) hPQ
  have hwℓ : w ≠ ℓ := fun h => hQ (by rw [← h]; exact hQw)
  have hBw : B ≠ w := fun h => F.hB (by rw [h]; exact hPw)
  have hDw : D ≠ w := fun h => F.hD (by rw [h]; exact hPw)
  obtain ⟨b, hbB, hbw⟩ := exists_point (P := P) hBw
  obtain ⟨d, hdD, hdw⟩ := exists_point (P := P) hDw
  have hbℓ : b ∉ ℓ := fun h => F.hB (by rw [← pt_unique hwℓ hbw h hPw F.hP]; exact hbB)
  have hdℓ : d ∉ ℓ := fun h => F.hD (by rw [← pt_unique hwℓ hdw h hPw F.hP]; exact hdD)
  obtain ⟨x, hx⟩ := F.reg w hPw b d hbℓ hbw hdℓ hdw
  have hb : b = β x := F.beta_unique hβ hbB (by rw [hx]; exact hdD)
  obtain ⟨y, hy⟩ := F.reg w hPw b Q hbℓ hbw hQ hQw
  refine ⟨x, y, ?_⟩
  show (e y).1 (β x) = Q
  rw [← hb]
  exact hy

theorem pt_shift (F : Frame p P₀ ℓ B D e) (t x y : ZMod p) :
    (e t).1 (pt e β (x, y)) = pt e β (x, t + y) := by
  show (e t).1 ((e y).1 (β x)) = (e (t + y)).1 (β x)
  rw [F.add]
  rfl

theorem pt_line_unique (F : Frame p P₀ ℓ B D e)
    (hβ : ∀ x, β x ∈ B ∧ β x ∉ ℓ ∧ (e x).1 (β x) ∈ D) {M : L} (hM : P₀ ∉ M) {x y y' : ZMod p}
    (h : pt e β (x, y) ∈ M) (h' : pt e β (x, y') ∈ M) : y = y' := by
  have hPb : P₀ ≠ β x := fun h => (hβ x).2.1 (by rw [← h]; exact F.hP)
  obtain ⟨w, hPw, hbw⟩ := exists_line (L := L) hPb
  have h2 := meet_unique hM hPw h ((F.pt_vert hPw x y).2 hbw) h' ((F.pt_vert hPw x y').2 hbw)
  exact (F.pt_inj hβ h2).2

/-- The lines through `P₀` other than `ℓ` are the lines `x = a`. -/
theorem vertical (F : Frame p P₀ ℓ B D e) (hβ : ∀ x, β x ∈ B ∧ β x ∉ ℓ ∧ (e x).1 (β x) ∈ D)
    {w : L} (hPw : P₀ ∈ w) (hwℓ : w ≠ ℓ) : ∃ a : ZMod p, ∀ x y, pt e β (x, y) ∈ w ↔ x = a := by
  obtain ⟨Q, hQw, hQP, -⟩ := exists_point_ne w P₀ P₀
  have hQℓ : Q ∉ ℓ := fun h => hQP (pt_unique hwℓ hQw h hPw F.hP)
  obtain ⟨a, y0, h⟩ := F.pt_surj hβ hQℓ
  have ha : β a ∈ w := (F.pt_vert hPw a y0).1 (by rw [h]; exact hQw)
  refine ⟨a, fun x y => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · have hbx := (F.pt_vert hPw x y).1 hx
    exact F.beta_inj hβ (meet_unique F.hB hPw (hβ x).1 hbx (hβ a).1 ha)
  · rw [hx]
    exact (F.pt_vert hPw a y).2 ha

/-- A line not through `P₀` is the graph of a function. -/
theorem graph (F : Frame p P₀ ℓ B D e) (hβ : ∀ x, β x ∈ B ∧ β x ∉ ℓ ∧ (e x).1 (β x) ∈ D)
    {M : L} (hM : P₀ ∉ M) : ∃ φ : ZMod p → ZMod p, ∀ x y, pt e β (x, y) ∈ M ↔ y = φ x := by
  have h : ∀ x, ∃ y, pt e β (x, y) ∈ M := by
    intro x
    have hPb : P₀ ≠ β x := fun h => (hβ x).2.1 (by rw [← h]; exact F.hP)
    obtain ⟨w, hPw, hbw⟩ := exists_line (L := L) hPb
    have hMw : M ≠ w := fun h => hM (by rw [h]; exact hPw)
    obtain ⟨Q, hQM, hQw⟩ := exists_point (P := P) hMw
    have hwℓ : w ≠ ℓ := fun h => (hβ x).2.1 (by rw [← h]; exact hbw)
    have hQℓ : Q ∉ ℓ := fun h => hM (by rw [← pt_unique hwℓ hQw h hPw F.hP]; exact hQM)
    obtain ⟨y, hy⟩ := F.reg w hPw (β x) Q (hβ x).2.1 hbw hQℓ hQw
    refine ⟨y, ?_⟩
    show (e y).1 (β x) ∈ M
    rw [hy]
    exact hQM
  choose φ hφ using h
  exact ⟨φ, fun x y => ⟨fun h => F.pt_line_unique hβ hM h (hφ x),
    fun h => by rw [h]; exact hφ x⟩⟩

theorem fam_zero (F : Frame p P₀ ℓ B D e) (hβ : ∀ x, β x ∈ B ∧ β x ∉ ℓ ∧ (e x).1 (β x) ∈ D) :
    (fun _ => (0 : ZMod p)) ∈ Fam P₀ e β := by
  have h0 : ∀ x, pt e β (x, 0) ∈ B := by
    intro x
    show (e 0).1 (β x) ∈ B
    rw [F.zero]
    exact (hβ x).1
  refine mem_Fam.2 ⟨rfl, B, F.hB, fun x y => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact F.pt_line_unique hβ F.hB h (h0 x)
  · have h' : y = 0 := h
    rw [h']
    exact h0 x

theorem fam_id (F : Frame p P₀ ℓ B D e) (hβ : ∀ x, β x ∈ B ∧ β x ∉ ℓ ∧ (e x).1 (β x) ∈ D) :
    (fun x => x) ∈ Fam P₀ e β := by
  have h0 : ∀ x, pt e β (x, x) ∈ D := fun x => (hβ x).2.2
  refine mem_Fam.2 ⟨rfl, D, F.hD, fun x y => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact F.pt_line_unique hβ F.hD h (h0 x)
  · have h' : y = x := h
    rw [h']
    exact h0 x

/-- Two lines through different points of `ℓ \ {P₀}`: the difference of the two functions is a
bijection. -/
theorem fam_bij (F : Frame p P₀ ℓ B D e) (hβ : ∀ x, β x ∈ B ∧ β x ∉ ℓ ∧ (e x).1 (β x) ∈ D)
    {φ ψ : ZMod p → ZMod p} (hφ : φ ∈ Fam P₀ e β) (hψ : ψ ∈ Fam P₀ e β) (hne : φ ≠ ψ) :
    Function.Bijective (fun x => φ x - ψ x) := by
  obtain ⟨hφ0, M, hM, hMg⟩ := mem_Fam.1 hφ
  obtain ⟨hψ0, M', hM', hM'g⟩ := mem_Fam.1 hψ
  have hMM : M' ≠ M := by
    intro h
    apply hne
    funext x
    exact (hM'g x (φ x)).1 (by rw [h]; exact (hMg x (φ x)).2 rfl)
  have hO : pt e β (0, 0) ∈ M := (hMg 0 0).2 hφ0.symm
  have hO' : pt e β (0, 0) ∈ M' := (hM'g 0 0).2 hψ0.symm
  have hOℓ := F.pt_aff hβ (0, 0)
  apply Finite.injective_iff_bijective.1
  intro x x' hxx
  have hxx' : φ x - ψ x = φ x' - ψ x' := hxx
  by_contra hne'
  have h1 : pt e β (x, φ x) ∈ (e (φ x - ψ x)).2 M' := by
    have h := ((F.mem (φ x - ψ x)).1 (pt e β (x, ψ x)) M').2 ((hM'g x (ψ x)).2 rfl)
    rw [F.pt_shift, sub_add_cancel] at h
    exact h
  have h2 : pt e β (x', φ x') ∈ (e (φ x - ψ x)).2 M' := by
    have h := ((F.mem (φ x - ψ x)).1 (pt e β (x', ψ x')) M').2 ((hM'g x' (ψ x')).2 rfl)
    have e3 : φ x - ψ x + ψ x' = φ x' := by rw [hxx', sub_add_cancel]
    rw [F.pt_shift, e3] at h
    exact h
  have hne2 : pt e β (x, φ x) ≠ pt e β (x', φ x') := fun h => hne' (F.pt_inj hβ h).1
  have h3 : (e (φ x - ψ x)).2 M' = M :=
    ln_unique hne2 h1 h2 ((hMg x (φ x)).2 rfl) ((hMg x' (φ x')).2 rfl)
  exact elation_line_ne (F.mem _) hMM hO' hO hOℓ h3

/-- Third paragraph of §9: a homology `g` with centre `P₀` and axis `B` normalizes the group of
elations, `g σ^y g⁻¹ = σ^{c y}`. -/
theorem hom_const (F : Frame p P₀ ℓ B D e) {g : Equiv.Perm P × Equiv.Perm L}
    (hg : g ∈ centralCollineations P₀ B) : ∃ c : ZMod p, ∀ y, g * e y = e (c * y) * g := by
  have hgℓ : g.2 ℓ = ℓ := hg.2.2 ℓ F.hP
  have hconj : ∀ y, g * e y * g⁻¹ ∈ centralCollineations P₀ ℓ := by
    intro y
    have he := F.mem y
    refine mem_cc.2 ⟨mul_mem (mul_mem hg.1 he.1) (inv_mem hg.1), fun x hx => ?_, fun l hl => ?_⟩
    · show g.1 ((e y).1 (g.1⁻¹ x)) = x
      have e1 : g.1 (g.1⁻¹ x) = x := Equiv.apply_symm_apply g.1 x
      have h1 : g.1⁻¹ x ∈ ℓ := by
        have h := mem_fixed_line hg.1 hgℓ (g.1⁻¹ x)
        rw [e1] at h
        exact h.1 hx
      rw [he.2.1 _ h1]
      exact e1
    · show g.2 ((e y).2 (g.2⁻¹ l)) = l
      have h1 : g.2⁻¹ l = l := by
        rw [Equiv.Perm.inv_eq_iff_eq]
        exact (hg.2.2 l hl).symm
      rw [h1, he.2.2 l hl, hg.2.2 l hl]
  have h : ∀ y, ∃ z, e z = g * e y * g⁻¹ := fun y => F.surj _ (hconj y)
  choose θ hθ using h
  have hadd : ∀ y y', θ (y + y') = θ y + θ y' := by
    intro y y'
    apply F.inj
    rw [hθ (y + y'), F.add (θ y) (θ y'), hθ y, hθ y', F.add y y']
    group
  let f : ZMod p →+ ZMod p := AddMonoidHom.mk' θ hadd
  have hmul : ∀ y, θ y = θ 1 * y := by
    intro y
    have h1 : f y = f ((y.val : ℕ) • (1 : ZMod p)) := by
      rw [nsmul_one, ZMod.natCast_zmod_val]
    rw [map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val] at h1
    have h2 : θ y = y * θ 1 := h1
    rw [h2, mul_comm]
  refine ⟨θ 1, fun y => ?_⟩
  rw [← hmul y, hθ y]
  group

theorem hom_const_unique (F : Frame p P₀ ℓ B D e) {g : Equiv.Perm P × Equiv.Perm L}
    {c c' : ZMod p} (hc : ∀ y, g * e y = e (c * y) * g) (hc' : ∀ y, g * e y = e (c' * y) * g) :
    c = c' := by
  have h := (hc 1).symm.trans (hc' 1)
  have h2 := F.inj (mul_right_cancel h)
  rw [mul_one, mul_one] at h2
  exact h2

/-- A homology acts on the coordinates by `(x, y) ↦ (x, c y)`. -/
theorem hom_pt (F : Frame p P₀ ℓ B D e) (hβ : ∀ x, β x ∈ B ∧ β x ∉ ℓ ∧ (e x).1 (β x) ∈ D)
    {g : Equiv.Perm P × Equiv.Perm L} (hg : g ∈ centralCollineations P₀ B) {c : ZMod p}
    (hc : ∀ y, g * e y = e (c * y) * g) (x y : ZMod p) :
    g.1 (pt e β (x, y)) = pt e β (x, c * y) := by
  have h := congrArg (fun h : Equiv.Perm P × Equiv.Perm L => h.1 (β x)) (hc y)
  have h' : g.1 ((e y).1 (β x)) = (e (c * y)).1 (g.1 (β x)) := h
  rw [hg.2.1 _ (hβ x).1] at h'
  exact h'

/-- `𝓕` is closed under multiplication by the constants of the homologies. -/
theorem fam_smul (F : Frame p P₀ ℓ B D e) (hβ : ∀ x, β x ∈ B ∧ β x ∉ ℓ ∧ (e x).1 (β x) ∈ D)
    {g : Equiv.Perm P × Equiv.Perm L} (hg : g ∈ centralCollineations P₀ B) {c : ZMod p}
    (hc : ∀ y, g * e y = e (c * y) * g) {φ : ZMod p → ZMod p} (hφ : φ ∈ Fam P₀ e β) :
    (fun x => c * φ x) ∈ Fam P₀ e β := by
  obtain ⟨hφ0, M, hM, hMg⟩ := mem_Fam.1 hφ
  obtain ⟨u, hPu, huℓ, -⟩ := exists_line_ne P₀ ℓ ℓ
  have gP : g.1 P₀ = P₀ := point_fixed hg.1 huℓ hPu F.hP (hg.2.2 u hPu) (hg.2.2 ℓ F.hP)
  have hM' : P₀ ∉ g.2 M := by
    intro h
    have h' := hg.1 P₀ M
    rw [gP] at h'
    exact hM (h'.1 h)
  obtain ⟨ψ, hψ⟩ := F.graph hβ hM'
  have hψφ : ∀ x, ψ x = c * φ x := by
    intro x
    have h1 : g.1 (pt e β (x, φ x)) ∈ g.2 M := (hg.1 _ M).2 ((hMg x (φ x)).2 rfl)
    rw [F.hom_pt hβ hg hc] at h1
    exact ((hψ x (c * φ x)).1 h1).symm
  have hψφ' : (fun x => c * φ x) = ψ := funext fun x => (hψφ x).symm
  rw [hψφ']
  refine mem_Fam.2 ⟨?_, g.2 M, hM', hψ⟩
  rw [hψφ 0, hφ0, mul_zero]

/-- A homology with constant `1` is the identity. -/
theorem hom_fix (F : Frame p P₀ ℓ B D e) (hβ : ∀ x, β x ∈ B ∧ β x ∉ ℓ ∧ (e x).1 (β x) ∈ D)
    {g : Equiv.Perm P × Equiv.Perm L} (hg : g ∈ centralCollineations P₀ B)
    (hc : ∀ y, g * e y = e (1 * y) * g) : g = 1 := by
  have haff : ∀ Q, Q ∉ ℓ → g.1 Q = Q := by
    intro Q hQ
    obtain ⟨x, y, h⟩ := F.pt_surj hβ hQ
    rw [← h, F.hom_pt hβ hg hc, one_mul]
  apply eq_one_of_points hg.1
  intro S
  by_cases hS : S ∈ ℓ
  · have hQℓ := (hβ 0).2.1
    have hQS : β 0 ≠ S := fun h => hQℓ (by rw [h]; exact hS)
    obtain ⟨m, hQm, hSm⟩ := exists_line (L := L) hQS
    have hmℓ : m ≠ ℓ := fun h => hQℓ (by rw [← h]; exact hQm)
    obtain ⟨Q', hQ'm, hQ'Q, hQ'S⟩ := exists_point_ne m (β 0) S
    have hQ'ℓ : Q' ∉ ℓ := fun h => hQ'S (pt_unique hmℓ hQ'm h hSm hS)
    have gm : g.2 m = m := line_fixed hg.1 hQ'Q hQ'm hQm (haff Q' hQ'ℓ) (haff _ hQℓ)
    exact point_fixed hg.1 hmℓ hSm hS gm (hg.2.2 ℓ F.hP)
  · exact haff S hS

/-- Third paragraph of §9: `θ : H → F_p^*` is an injective homomorphism; hence `|H|` divides
`p - 1` and `θ(H)` is the set of all `c` with `c ^ |H| = 1`. -/
theorem exists_hom (F : Frame p P₀ ℓ B D e) (hβ : ∀ x, β x ∈ B ∧ β x ∉ ℓ ∧ (e x).1 (β x) ∈ D)
    (H : Subgroup (Equiv.Perm P × Equiv.Perm L)) (hH : H ≤ centralCollineations P₀ B) :
    Nat.card H ∣ p - 1 ∧ ∀ c : ZMod p, c ^ Nat.card H = 1 →
      ∃ g ∈ centralCollineations P₀ B, ∀ y, g * e y = e (c * y) * g := by
  have h : ∀ g : H, ∃ c : ZMod p, ∀ y, g.1 * e y = e (c * y) * g.1 := fun g =>
    F.hom_const (hH g.2)
  choose θ hθ using h
  have θone : θ 1 = 1 := F.hom_const_unique (hθ 1) (fun y => by
    show (1 : Equiv.Perm P × Equiv.Perm L) * e y = e (1 * y) * 1
    rw [one_mul, one_mul, mul_one])
  have θmul : ∀ g h : H, θ (g * h) = θ g * θ h := fun g h =>
    F.hom_const_unique (hθ (g * h)) (fun y => by
      show g.1 * h.1 * e y = e (θ g * θ h * y) * (g.1 * h.1)
      calc g.1 * h.1 * e y = g.1 * (h.1 * e y) := mul_assoc _ _ _
        _ = g.1 * (e (θ h * y) * h.1) := by rw [hθ h y]
        _ = (g.1 * e (θ h * y)) * h.1 := (mul_assoc _ _ _).symm
        _ = (e (θ g * (θ h * y)) * g.1) * h.1 := by rw [hθ g (θ h * y)]
        _ = e (θ g * θ h * y) * (g.1 * h.1) := by simp only [mul_assoc])
  let θh : H →* ZMod p :=
    { toFun := θ
      map_one' := θone
      map_mul' := θmul }
  have θpow : ∀ g : H, θ g ^ Nat.card H = 1 := by
    intro g
    have h1 : θh (g ^ Nat.card H) = θh g ^ Nat.card H := map_pow θh g _
    rw [pow_card_eq_one', map_one] at h1
    exact h1.symm
  have θinj : Function.Injective θh.toHomUnits := by
    rw [injective_iff_map_eq_one]
    intro g hg1
    have h1 : θ g = 1 := congrArg Units.val hg1
    have h2 : g.1 = 1 := F.hom_fix hβ (hH g.2) (fun y => by
      have h3 := hθ g y
      rw [h1] at h3
      exact h3)
    exact Subtype.ext h2
  have hdvd : Nat.card H ∣ p - 1 := by
    have h := Subgroup.card_dvd_of_injective θh.toHomUnits θinj
    rwa [Nat.card_eq_fintype_card (α := (ZMod p)ˣ), ZMod.card_units p] at h
  refine ⟨hdvd, fun c hc => ?_⟩
  have hn : 0 < Nat.card H := Nat.card_pos
  have hθi : Function.Injective θ := by
    intro g h hgh
    apply θinj
    apply Units.ext
    exact hgh
  have hle : (Polynomial.nthRootsFinset (Nat.card H) (1 : ZMod p)).card ≤ Nat.card H := by
    rw [Polynomial.nthRootsFinset_def]
    exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
  have hsub : Set.range θ ⊆
      (↑(Polynomial.nthRootsFinset (Nat.card H) (1 : ZMod p)) : Set (ZMod p)) := by
    rintro _ ⟨g, rfl⟩
    exact Finset.mem_coe.2 ((Polynomial.mem_nthRootsFinset hn 1).2 (θpow g))
  have hcard : (↑(Polynomial.nthRootsFinset (Nat.card H) (1 : ZMod p)) : Set (ZMod p)).ncard ≤
      (Set.range θ).ncard := by
    rw [Set.ncard_range_of_injective hθi, Set.ncard_coe_finset]
    exact hle
  have heq := Set.eq_of_subset_of_ncard_le hsub hcard (Finset.finite_toSet _)
  have hc' : c ∈ Set.range θ := by
    rw [heq]
    exact Finset.mem_coe.2 ((Polynomial.mem_nthRootsFinset hn 1).2 hc)
  obtain ⟨g, rfl⟩ := hc'
  exact ⟨g.1, hH g.2, hθ g⟩

end Frame

end

end Plane

end IndexK
