/-
Zeros and poles of the coordinate functions `x`, `y` of a function field `K` over `F`, the
function `u = (y - y₀) / (x - x₀)`, and its residues at the rational places.
-/
import IndexK.Curve.Kummer.Basic
import IndexK.Curve.Count.Abs

open TauCeti

open scoped IntermediateField Classical

namespace IndexK
namespace Curve

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

/-- `Bd p a`: the degrees of finitely many places satisfying `p` add up to at most `a`. -/
def Bd (p : Place F K → Prop) (a : ℕ) : Prop :=
  ∀ T : Finset (Place F K), (∀ Q ∈ T, p Q) → ∑ Q ∈ T, Q.degree ≤ a

theorem Bd.or {p q : Place F K → Prop} {a b : ℕ} (hp : Bd p a) (hq : Bd q b) :
    Bd (fun Q => p Q ∨ q Q) (a + b) := by
  intro T hT
  have h1 := hp (T.filter p) (fun Q hQ => (Finset.mem_filter.mp hQ).2)
  have h2 := hq (T.filter q) (fun Q hQ => (Finset.mem_filter.mp hQ).2)
  have h3 : ∑ Q ∈ T, Q.degree ≤
      ∑ Q ∈ T.filter p, Q.degree + ∑ Q ∈ T.filter q, Q.degree := by
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun Q hQ => ?_
    have := hT Q hQ
    split_ifs <;> first | omega | tauto
  omega

theorem Bd.mono {p q : Place F K → Prop} {a : ℕ} (hp : Bd p a) (h : ∀ Q, q Q → p Q) :
    Bd q a :=
  fun T hT => hp T (fun Q hQ => h Q (hT Q hQ))

theorem Bd.card {p : Place F K → Prop} {a : ℕ} (hp : Bd p a) (T : Finset (Place F K))
    (hT : ∀ Q ∈ T, p Q ∧ Q.degree = 1) : T.card ≤ a := by
  have h := hp T (fun Q hQ => (hT Q hQ).1)
  rwa [Finset.sum_congr rfl (fun Q hQ => (hT Q hQ).2), Finset.sum_const, smul_eq_mul,
    mul_one] at h

theorem adjoin_sub_const (t : K) (c : F) : F⟮t - algebraMap F K c⟯ = F⟮t⟯ := by
  refine le_antisymm ?_ ?_
  · exact IntermediateField.adjoin_simple_le_iff.mpr
      (sub_mem (IntermediateField.mem_adjoin_simple_self F t)
        (IntermediateField.algebraMap_mem _ c))
  · have h := add_mem (IntermediateField.mem_adjoin_simple_self F (t - algebraMap F K c))
      (IntermediateField.algebraMap_mem F⟮t - algebraMap F K c⟯ c)
    rw [sub_add_cancel] at h
    exact IntermediateField.adjoin_simple_le_iff.mpr h

theorem transcendental_sub_const {t : K} (ht : Transcendental F t) (c : F) :
    Transcendental F (t - algebraMap F K c) := fun h =>
  ht (by simpa using h.add (isAlgebraic_algebraMap (R := F) (A := K) c))

theorem sub_const_ne_zero {t : K} (ht : Transcendental F t) (c : F) :
    t - algebraMap F K c ≠ 0 := fun h =>
  transcendental_sub_const ht c (by rw [h]; exact isAlgebraic_zero)

theorem bd_zeros (hK : IsFunctionField F K) {t : K} (ht : Transcendental F t) {n : ℕ}
    (hn : Module.finrank F⟮t⟯ K = n) (c : F) :
    Bd (fun Q : Place F K => Q.valuation (t - algebraMap F K c) < 1) n := by
  intro T hT
  have h := sum_degree_zeros_le hK (transcendental_sub_const ht c) T hT
  rwa [adjoin_sub_const, hn] at h

theorem bd_poles (hK : IsFunctionField F K) {t : K} (ht : Transcendental F t) {n : ℕ}
    (hn : Module.finrank F⟮t⟯ K = n) :
    Bd (fun Q : Place F K => 1 < Q.valuation t) n := by
  intro T hT
  have h := sum_degree_poles_le hK ht T hT
  rwa [hn] at h

/-- `Q` is a zero of `x - x₀` or of `y - y₀`, or a pole of `x` or of `y`. -/
def IsZP (x y : K) (x₀ y₀ : F) (Q : Place F K) : Prop :=
  Q.valuation (x - algebraMap F K x₀) < 1 ∨ Q.valuation (y - algebraMap F K y₀) < 1 ∨
    1 < Q.valuation x ∨ 1 < Q.valuation y

/-- The function `(y - y₀) / (x - x₀)`. -/
noncomputable def uOf (x y : K) (x₀ y₀ : F) : K :=
  (y - algebraMap F K y₀) / (x - algebraMap F K x₀)

section

variable {x y : K} {α β : ℕ}

theorem bd_zp (hK : IsFunctionField F K) (htx : Transcendental F x) (hty : Transcendental F y)
    (hβ : Module.finrank F⟮x⟯ K = β) (hα : Module.finrank F⟮y⟯ K = α) (x₀ y₀ : F) :
    Bd (IsZP x y x₀ y₀) (2 * α + 2 * β) := by
  have h := (bd_zeros hK htx hβ x₀).or ((bd_zeros hK hty hα y₀).or
    ((bd_poles hK htx hβ).or (bd_poles hK hty hα)))
  intro T hT
  have h' := h T hT
  omega

theorem bd_zp2 (hK : IsFunctionField F K) (htx : Transcendental F x)
    (hty : Transcendental F y)
    (hβ : Module.finrank F⟮x⟯ K = β) (hα : Module.finrank F⟮y⟯ K = α) (x₀ y₀ x₁ y₁ : F) :
    Bd (fun Q => IsZP x y x₀ y₀ Q ∨ IsZP x y x₁ y₁ Q) (3 * α + 3 * β) := by
  have h := (bd_zeros hK htx hβ x₀).or ((bd_zeros hK hty hα y₀).or
    ((bd_zeros hK htx hβ x₁).or ((bd_zeros hK hty hα y₁).or
      ((bd_poles hK htx hβ).or (bd_poles hK hty hα)))))
  have h2 := h.mono (q := fun Q => IsZP x y x₀ y₀ Q ∨ IsZP x y x₁ y₁ Q) (by
    intro Q hQ
    simp only [IsZP] at hQ ⊢
    tauto)
  intro T hT
  have h' := h2 T hT
  omega

theorem finite_isZP (hK : IsFunctionField F K) (htx : Transcendental F x)
    (hty : Transcendental F y) (x₀ y₀ : F) : {Q : Place F K | IsZP x y x₀ y₀ Q}.Finite := by
  have h1 := finite_zeros hK (sub_const_ne_zero htx x₀)
  have h2 := finite_zeros hK (sub_const_ne_zero hty y₀)
  have h3 := finite_poles hK x
  have h4 := finite_poles hK y
  refine (h1.union (h2.union (h3.union h4))).subset ?_
  intro Q hQ
  rcases hQ with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

theorem val_of_not_isZP {Q : Place F K} {x₀ y₀ : F} (h : ¬ IsZP x y x₀ y₀ Q) :
    Q.valuation (x - algebraMap F K x₀) = 1 ∧ Q.valuation (y - algebraMap F K y₀) = 1 ∧
      Q.valuation x ≤ 1 ∧ Q.valuation y ≤ 1 := by
  unfold IsZP at h
  push_neg at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hc : ∀ c : F, Q.valuation (algebraMap F K c) ≤ 1 := fun c =>
    Q.mem_integers_iff.mp (Q.algebraMap_mem_integers c)
  exact ⟨le_antisymm (Q.valuation.map_sub_le h3 (hc x₀)) h1,
    le_antisymm (Q.valuation.map_sub_le h4 (hc y₀)) h2, h3, h4⟩

theorem val_uOf_of_eq_one {Q : Place F K} {x₀ y₀ : F}
    (h1 : Q.valuation (x - algebraMap F K x₀) = 1)
    (h2 : Q.valuation (y - algebraMap F K y₀) = 1) : Q.valuation (uOf x y x₀ y₀) = 1 := by
  unfold uOf
  rw [map_div₀, h1, h2, div_one]

theorem val_uOf_of_not_isZP {Q : Place F K} {x₀ y₀ : F} (h : ¬ IsZP x y x₀ y₀ Q) :
    Q.valuation (uOf x y x₀ y₀) = 1 :=
  val_uOf_of_eq_one (val_of_not_isZP h).1 (val_of_not_isZP h).2.1

end

theorem ord_eq_zero_of_val_eq_one {Q : Place F K} {f : K} (h : Q.valuation f = 1) :
    Q.ord f = 0 := by
  have hf : f ≠ 0 := fun h0 => by
    rw [h0, map_zero] at h
    exact zero_ne_one h
  have h1 : ¬ 0 < Q.ord f := fun hp => by
    have := (Q.valuation_lt_one_iff_ord_pos hf).mpr hp
    rw [h] at this
    exact lt_irrefl _ this
  have h2 : ¬ Q.ord f < 0 := fun hn => by
    have := (one_lt_valuation_iff_ord_neg Q f).mpr hn
    rw [h] at this
    exact lt_irrefl _ this
  omega

theorem val_lt_one_of_ord_eq_one {Q : Place F K} {f : K} (h : Q.ord f = 1) :
    Q.valuation f < 1 := by
  have hf : f ≠ 0 := fun h0 => by
    rw [h0, Place.ord_zero] at h
    omega
  exact (Q.valuation_lt_one_iff_ord_pos hf).mpr (by omega)

/-- The order of `u` at a place where `y - y₀` has a simple zero and `x - x₀` is a unit. -/
theorem ord_uOf_eq_one {x y : K} {Q : Place F K} {x₀ y₀ : F}
    (h1 : Q.ord (y - algebraMap F K y₀) = 1) (h2 : Q.valuation (x - algebraMap F K x₀) = 1) :
    Q.ord (uOf x y x₀ y₀) = 1 := by
  have hy : y - algebraMap F K y₀ ≠ 0 := fun h0 => by
    rw [h0, Place.ord_zero] at h1
    omega
  have hx : x - algebraMap F K x₀ ≠ 0 := fun h0 => by
    rw [h0, map_zero] at h2
    exact zero_ne_one h2
  unfold uOf
  rw [Q.ord_div hy hx, h1, ord_eq_zero_of_val_eq_one h2]
  norm_num

/-- The residue of `u` at a rational place that is neither a zero nor a pole. -/
theorem exists_residue {x y : K} {Q : Place F K} (hQ : Q.degree = 1) {x₀ y₀ : F}
    (h : ¬ IsZP x y x₀ y₀ Q) :
    ∃ a b : F, Q.valuation (x - algebraMap F K a) < 1 ∧
      Q.valuation (y - algebraMap F K b) < 1 ∧ a ≠ x₀ ∧ b ≠ y₀ ∧
      Q.valuation (uOf x y x₀ y₀ - algebraMap F K ((b - y₀) / (a - x₀))) < 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := val_of_not_isZP h
  obtain ⟨a, ha⟩ := (Q.degree_eq_one_iff_forall_exists_valuation_sub_lt_one).mp hQ x
    (Q.mem_integers_iff.mpr h3)
  obtain ⟨b, hb⟩ := (Q.degree_eq_one_iff_forall_exists_valuation_sub_lt_one).mp hQ y
    (Q.mem_integers_iff.mpr h4)
  have hax : a ≠ x₀ := fun e => by
    rw [e, h1] at ha
    exact lt_irrefl _ ha
  have hby : b ≠ y₀ := fun e => by
    rw [e, h2] at hb
    exact lt_irrefl _ hb
  refine ⟨a, b, ha, hb, hax, hby, ?_⟩
  have hd : x - algebraMap F K x₀ ≠ 0 := fun e => by
    rw [e, map_zero] at h1
    exact zero_ne_one h1
  have he : algebraMap F K a - algebraMap F K x₀ ≠ 0 := by
    rw [← map_sub]
    exact (map_ne_zero _).mpr (sub_ne_zero.mpr hax)
  have hc0 : (b - y₀) / (a - x₀) ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr hby) (sub_ne_zero.mpr hax)
  have hC : Q.valuation (algebraMap F K ((b - y₀) / (a - x₀))) = 1 :=
    Q.isTrivialOn.eq_one _ hc0
  have key : uOf x y x₀ y₀ - algebraMap F K ((b - y₀) / (a - x₀)) =
      ((y - algebraMap F K b) - algebraMap F K ((b - y₀) / (a - x₀)) * (x - algebraMap F K a)) *
        (x - algebraMap F K x₀)⁻¹ := by
    unfold uOf
    simp only [map_div₀, map_sub]
    first
      | (field_simp; ring)
      | field_simp
  rw [key, map_mul, map_inv₀, h1, inv_one, mul_one]
  refine Valuation.map_sub_lt _ hb ?_
  rw [map_mul, hC, one_mul]
  exact ha

end Curve
end IndexK
