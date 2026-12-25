/-
Counting through fibres: one map `B → A` and two maps `C → B → A` whose fibres have `k` or `0`
elements outside a set `Bad` of exceptions.  Pure `Finset` combinatorics (Mathlib only).
-/
import Mathlib

open scoped Classical

namespace IndexK
namespace Curve
namespace Abs

variable {A B C : Type*}

theorem card_filter_comp (RA : Finset A) (RB : Finset B) (r : B → A)
    (hr : ∀ b ∈ RB, r b ∈ RA) (P : A → Prop) [DecidablePred P]
    [DecidablePred fun b => P (r b)] [DecidableEq A] :
    (RB.filter (fun b => P (r b))).card =
      ∑ a ∈ RA.filter P, (RB.filter (fun b => r b = a)).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := r) (s := RB.filter (fun b => P (r b)))
    (t := RA.filter P) (by
      intro b hb
      simp only [Finset.mem_coe, Finset.mem_filter] at hb ⊢
      exact ⟨hr b hb.1, hb.2⟩)]
  refine Finset.sum_congr rfl fun a ha => ?_
  congr 1
  ext b
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨⟨h1, _⟩, h3⟩
    exact ⟨h1, h3⟩
  · rintro ⟨h1, h3⟩
    exact ⟨⟨h1, h3 ▸ (Finset.mem_filter.mp ha).2⟩, h3⟩

theorem card_eq_sum_fibres (RA : Finset A) (RB : Finset B) (r : B → A)
    (hr : ∀ b ∈ RB, r b ∈ RA) :
    RB.card = ∑ a ∈ RA, (RB.filter (fun b => r b = a)).card := by
  have h := card_filter_comp RA RB r hr (fun _ => True)
  simpa using h

/-- One map: fibres have at most `k` elements, and `k` or `0` elements over the points
outside `Bad`. -/
theorem one_level (RA : Finset A) (RB : Finset B) (r : B → A) (k : ℕ) (Bad : Finset A)
    (good : A → Prop) (hr : ∀ b ∈ RB, r b ∈ RA)
    (hle : ∀ a, (RB.filter (fun b => r b = a)).card ≤ k)
    (heq : ∀ a ∈ RA, a ∉ Bad →
      (RB.filter (fun b => r b = a)).card = if good a then k else 0) :
    k * ((RA \ Bad).filter good).card ≤ RB.card ∧
      RB.card ≤ k * ((RA \ Bad).filter good).card + k * Bad.card := by
  have h0 := card_eq_sum_fibres RA RB r hr
  have h2 : (RB.filter (fun b => r b ∉ Bad)).card = k * ((RA \ Bad).filter good).card := by
    rw [card_filter_comp RA RB r hr (fun a => a ∉ Bad)]
    have h : ∀ a ∈ RA.filter (fun a => a ∉ Bad),
        (RB.filter (fun b => r b = a)).card = if good a then k else 0 :=
      fun a ha => heq a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2
    rw [Finset.sum_congr rfl h, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    have e : (RA.filter (fun a => a ∉ Bad)).filter good = (RA \ Bad).filter good := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_sdiff]
    rw [e, mul_comm]
  have h3 : (RB.filter (fun b => r b ∈ Bad)).card ≤ k * Bad.card := by
    rw [card_filter_comp RA RB r hr (fun a => a ∈ Bad)]
    calc ∑ a ∈ RA.filter (fun a => a ∈ Bad), (RB.filter (fun b => r b = a)).card
        ≤ ∑ _a ∈ RA.filter (fun a => a ∈ Bad), k := Finset.sum_le_sum fun a _ => hle a
      _ = (RA.filter (fun a => a ∈ Bad)).card * k := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ Bad.card * k := Nat.mul_le_mul_right _
          (Finset.card_le_card fun a ha => (Finset.mem_filter.mp ha).2)
      _ = k * Bad.card := mul_comm _ _
  have h4 : RB.card =
      (RB.filter (fun b => r b ∉ Bad)).card + (RB.filter (fun b => r b ∈ Bad)).card := by
    have e : RB.filter (fun b => r b ∉ Bad) = RB \ RB.filter (fun b => r b ∈ Bad) := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_sdiff]
      tauto
    rw [e, Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)]
  omega

/-- Two maps `C → B → A`. -/
theorem two_level (RA : Finset A) (RB : Finset B) (RC : Finset C) (r₁ : B → A) (r₂ : C → B)
    (k : ℕ) (Bad : Finset A) (g₁ g₂ : A → Prop)
    (hr₁ : ∀ b ∈ RB, r₁ b ∈ RA) (hr₂ : ∀ c ∈ RC, r₂ c ∈ RB)
    (hle₁ : ∀ a, (RB.filter (fun b => r₁ b = a)).card ≤ k)
    (hle₂ : ∀ b, (RC.filter (fun c => r₂ c = b)).card ≤ k)
    (heq₁ : ∀ a ∈ RA, a ∉ Bad →
      (RB.filter (fun b => r₁ b = a)).card = if g₁ a then k else 0)
    (heq₂ : ∀ b ∈ RB, r₁ b ∉ Bad →
      (RC.filter (fun c => r₂ c = b)).card = if g₂ (r₁ b) then k else 0) :
    k ^ 2 * ((RA \ Bad).filter (fun a => g₁ a ∧ g₂ a)).card ≤ RC.card ∧
      RC.card ≤ k ^ 2 * ((RA \ Bad).filter (fun a => g₁ a ∧ g₂ a)).card + k ^ 2 * Bad.card := by
  have hB : (RB.filter (fun b => r₁ b ∈ Bad)).card ≤ k * Bad.card := by
    rw [card_filter_comp RA RB r₁ hr₁ (fun a => a ∈ Bad)]
    calc ∑ a ∈ RA.filter (fun a => a ∈ Bad), (RB.filter (fun b => r₁ b = a)).card
        ≤ ∑ _a ∈ RA.filter (fun a => a ∈ Bad), k := Finset.sum_le_sum fun a _ => hle₁ a
      _ = (RA.filter (fun a => a ∈ Bad)).card * k := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ Bad.card * k := Nat.mul_le_mul_right _
          (Finset.card_le_card fun a ha => (Finset.mem_filter.mp ha).2)
      _ = k * Bad.card := mul_comm _ _
  have h1 := one_level RB RC r₂ k (RB.filter (fun b => r₁ b ∈ Bad)) (fun b => g₂ (r₁ b)) hr₂ hle₂
    (fun b hb hbad => heq₂ b hb (fun h => hbad (Finset.mem_filter.mpr ⟨hb, h⟩)))
  have h2 : ((RB \ RB.filter (fun b => r₁ b ∈ Bad)).filter (fun b => g₂ (r₁ b))).card =
      k * ((RA \ Bad).filter (fun a => g₁ a ∧ g₂ a)).card := by
    have e : (RB \ RB.filter (fun b => r₁ b ∈ Bad)).filter (fun b => g₂ (r₁ b)) =
        RB.filter (fun b => r₁ b ∉ Bad ∧ g₂ (r₁ b)) := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_sdiff]
      tauto
    rw [e, card_filter_comp RA RB r₁ hr₁ (fun a => a ∉ Bad ∧ g₂ a)]
    have h : ∀ a ∈ RA.filter (fun a => a ∉ Bad ∧ g₂ a),
        (RB.filter (fun b => r₁ b = a)).card = if g₁ a then k else 0 :=
      fun a ha => heq₁ a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2.1
    rw [Finset.sum_congr rfl h, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    have e2 : (RA.filter (fun a => a ∉ Bad ∧ g₂ a)).filter g₁ =
        (RA \ Bad).filter (fun a => g₁ a ∧ g₂ a) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_sdiff]
      tauto
    rw [e2, mul_comm]
  rw [h2] at h1
  have hB' := Nat.mul_le_mul_left k hB
  constructor
  · nlinarith [h1.1]
  · nlinarith [h1.2]

/-- `Nat.card` of a subtype described by a finset. -/
theorem natCard_subtype {α : Type*} {p : α → Prop} (s : Finset α) (h : ∀ x, x ∈ s ↔ p x) :
    Nat.card {x // p x} = s.card := by
  have e : {x // p x} ≃ s := Equiv.subtypeEquivRight (fun x => (h x).symm)
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

end Abs
end Curve
end IndexK
