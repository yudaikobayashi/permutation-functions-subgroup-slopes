/-
Theorem 3 of the paper, Stage 1: the statement on functions (last paragraph of §9).
-/
import IndexK.Index4.Defs

open Polynomial Polynomial.Bivariate

open scoped Classical

namespace IndexK

namespace Plane

/-- Last paragraph of §9, for a set `𝓕` of functions (the number of elements of `𝓕` is not
used). -/
theorem funCore (p k : ℕ) [Fact p.Prime] (h2 : IndexStmt p 2) (h3 : IndexStmt p 3)
    (h4 : IndexStmt p 4) (h1 : Theorem1 p k) (hk : k ∣ p - 1) (hbig : k ≤ 4 ∨ k ^ 10 < p)
    (𝓕 : Set (ZMod p → ZMod p)) (h0 : (fun _ => (0 : ZMod p)) ∈ 𝓕)
    (hid : (fun x => x) ∈ 𝓕) (hzero : ∀ φ ∈ 𝓕, φ 0 = 0)
    (hbij : ∀ φ ∈ 𝓕, ∀ ψ ∈ 𝓕, φ ≠ ψ → Function.Bijective (fun x => φ x - ψ x))
    (hC : ∀ c : ZMod p, c ^ ((p - 1) / k) = 1 → ∀ φ ∈ 𝓕, (fun x => c * φ x) ∈ 𝓕) :
    ∀ φ ∈ 𝓕, ∃ l : ZMod p, ∀ x, φ x = l * x := by
  intro φ hφ
  have hp : p.Prime := Fact.out
  by_cases a : φ = fun _ => (0 : ZMod p)
  · exact ⟨0, fun x => by rw [a]; simp⟩
  by_cases b : ∃ c : ZMod p, c ^ ((p - 1) / k) = 1 ∧ φ = fun x => c * x
  · obtain ⟨c, _, hc⟩ := b
    exact ⟨c, fun x => by rw [hc]⟩
  have hb : ∀ c : ZMod p, (c = 0 ∨ c ^ ((p - 1) / k) = 1) →
      Function.Bijective (fun x => φ x - c * x) := by
    intro c hc
    rcases hc with rfl | hc
    · have h := hbij φ hφ _ h0 a
      have e : (fun x => φ x - (0 : ZMod p) * x) = fun x => φ x - (fun _ => (0 : ZMod p)) x := by
        funext x; simp
      rw [e]; exact h
    · have hm := hC c hc _ hid
      exact hbij φ hφ _ hm (fun h => b ⟨c, hc, h⟩)
  have haff : ∃ a b : ZMod p, ∀ x, φ x = a * x + b := by
    by_cases hk5 : k ≤ 4
    · interval_cases k
      · exfalso
        have : p - 1 = 0 := Nat.eq_zero_of_zero_dvd hk
        have := hp.two_le
        omega
      · exfalso
        have hc : φ 1 = 0 ∨ (φ 1) ^ ((p - 1) / 1) = 1 := by
          by_cases h : φ 1 = 0
          · exact Or.inl h
          · right
            rw [Nat.div_one]
            exact ZMod.pow_card_sub_one_eq_one h
        have hinj := (hb (φ 1) hc).1
        have h01 : (0 : ZMod p) = 1 := by
          apply hinj
          simp [hzero φ hφ]
        exact zero_ne_one h01
      · exact h2 hk φ hb
      · exact h3 hk φ hb
      · exact h4 hk φ hb
    · have hlt : k ^ 10 < p := by
        rcases hbig with h | h
        · exact absurd h hk5
        · exact h
      exact h1 (by omega) hk hlt φ hb
  obtain ⟨l, m, hl⟩ := haff
  have hm : m = 0 := by
    have := hl 0
    rw [hzero φ hφ] at this
    simpa using this.symm
  exact ⟨l, fun x => by rw [hl x, hm, add_zero]⟩

/-- Theorem 3 as a statement on functions (last paragraph of §9). -/
theorem theorem3Fun (p k : ℕ) [Fact p.Prime] (h2 : IndexStmt p 2) (h3 : IndexStmt p 3)
    (h4 : IndexStmt p 4) (h1 : Theorem1 p k) : Theorem3Fun p k := by
  intro hk hbig 𝓕 _hcard h0 hid hzero hbij hC φ hφ
  exact funCore p k h2 h3 h4 h1 hk hbig (↑𝓕 : Set (ZMod p → ZMod p)) (by exact_mod_cast h0)
    (by exact_mod_cast hid) (fun φ hφ => hzero φ (by exact_mod_cast hφ))
    (fun φ hφ ψ hψ => hbij φ (by exact_mod_cast hφ) ψ (by exact_mod_cast hψ))
    (fun c hc φ hφ => by exact_mod_cast hC c hc φ (by exact_mod_cast hφ)) φ (by exact_mod_cast hφ)

end Plane

end IndexK
