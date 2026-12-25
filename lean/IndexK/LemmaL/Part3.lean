import IndexK.LemmaL.Part2

open Polynomial Polynomial.Bivariate
open scoped Classical

namespace IndexK
namespace LemmaLProof

noncomputable section

/-! ### Field identities -/

theorem alg_bilinear {F : Type*} [Field F] (x x' w w' lam c c' : F) (hc : lam - c ≠ 0)
    (hc' : lam - c' ≠ 0) (hδ : x - x' ≠ 0)
    (h : x + w / (lam - c) = x' + w' / (lam - c')) :
    c' * (c - (lam + w / (x - x'))) =
      (lam - w' / (x - x')) * c + (lam * (w' - w) / (x - x') - lam ^ 2) := by
  have h1 : w / (lam - c) = w' / (lam - c') - (x - x') := by linear_combination h
  rw [div_eq_iff hc] at h1
  have h3 : (w' / (lam - c') - (x - x')) * (lam - c') = w' - (x - x') * (lam - c') := by
    rw [sub_mul, div_mul_cancel₀ _ hc']
  have h2 : w * (lam - c') = (w' - (x - x') * (lam - c')) * (lam - c) := by
    linear_combination (lam - c') * h1 + (lam - c) * h3
  have hw : (x - x') * (w / (x - x')) = w := by field_simp
  have hw' : (x - x') * (w' / (x - x')) = w' := by field_simp
  have hww : (x - x') * (lam * (w' - w) / (x - x')) = lam * (w' - w) := by field_simp
  apply mul_left_cancel₀ hδ
  linear_combination h2 - c' * hw + c * hw' - hww

theorem alg_det {F : Type*} [Field F] (w w' lam d : F) (hd : d ≠ 0) :
    (lam - w' / d) * (lam + w / d) + (lam * (w' - w) / d - lam ^ 2) = -(w * w') / d ^ 2 := by
  field_simp
  ring

theorem alg_special {F : Type*} [Field F] (w lam d x : F) (hl : lam ≠ 0) (hd : d ≠ 0)
    (h : lam + w / d = 0) : x - d = x + w / lam := by
  have h0 : w / d = -lam := by linear_combination h
  have h1 : w = -lam * d := by rwa [div_eq_iff hd] at h0
  have h2 : (-lam * d) / lam = -d := by field_simp
  rw [h1, h2]
  ring

variable {p : ℕ} [Fact p.Prime]

/-! ### Directions and projections onto the line `y = lam x + nu` -/

/-- `wv P = 0` iff `P` is on the line `y = lam x + nu`. -/
def wv (lam nu : ZMod p) (P : ZMod p × ZMod p) : ZMod p := P.2 - lam * P.1 - nu

/-- The `x`-coordinate of the point where the line through `P` with direction `d`
(`none` = vertical) meets the line `y = lam x + nu`. -/
def proj (lam nu : ZMod p) : Option (ZMod p) → ZMod p × ZMod p → ZMod p
  | none, P => P.1
  | some c, P => P.1 + wv lam nu P / (lam - c)

/-- The set `D = C ∪ {0, ∞}` of directions. -/
def dirs (p e : ℕ) [Fact p.Prime] : Finset (Option (ZMod p)) :=
  insert none (insert (some 0)
    ((Finset.univ.filter (fun c : ZMod p => c ^ e = 1)).map Function.Embedding.some))

theorem mem_dirs {e : ℕ} {d : Option (ZMod p)} :
    d ∈ dirs p e ↔ d = none ∨ d = some 0 ∨ ∃ c : ZMod p, c ^ e = 1 ∧ d = some c := by
  unfold dirs
  rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_map]
  constructor
  · rintro (h | h | ⟨c, hc, rfl⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨c, (Finset.mem_filter.mp hc).2, rfl⟩)
  · rintro (h | h | ⟨c, hc, rfl⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩, rfl⟩)

theorem e_pos {k e : ℕ} (hp : p = k * e + 1) : 0 < e := by
  rcases Nat.eq_zero_or_pos e with h | h
  · exfalso
    rw [h, Nat.mul_zero] at hp
    exact (Fact.out : p.Prime).one_lt.ne' hp
  · exact h

theorem card_dirs (k e : ℕ) (hp : p = k * e + 1) : (dirs p e).card = e + 2 := by
  have he := e_pos hp
  unfold dirs
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_map,
    card_C k e hp]
  · intro h
    obtain ⟨c, hc, hc0⟩ := Finset.mem_map.mp h
    have hc1 : c = 0 := Option.some.inj hc0
    have hc2 : c ^ e = 1 := (Finset.mem_filter.mp hc).2
    rw [hc1, zero_pow he.ne'] at hc2
    exact zero_ne_one hc2
  · intro h
    rcases Finset.mem_insert.mp h with h | h
    · exact Option.some_ne_none _ h.symm
    · obtain ⟨c, _, hc⟩ := Finset.mem_map.mp h
      exact Option.some_ne_none c hc

theorem dir_sub_ne {e : ℕ} {lam : ZMod p} (hl0 : lam ≠ 0) (hle : lam ^ e ≠ 1) {c : ZMod p}
    (h : some c ∈ dirs p e) : lam - c ≠ 0 := by
  rcases mem_dirs.mp h with h | h | ⟨c', hc', h⟩
  · exact absurd h (Option.some_ne_none c)
  · have hc : c = 0 := Option.some.inj h
    rw [hc, sub_zero]
    exact hl0
  · have hc : c = c' := Option.some.inj h
    intro hsub
    apply hle
    rw [sub_eq_zero.mp hsub, hc]
    exact hc'

theorem pow_sub_ne {e : ℕ} {lam : ZMod p} (hle : lam ^ e ≠ 1) {c : ZMod p} (hc : c ^ e = 1) :
    lam - c ≠ 0 := by
  intro hsub
  apply hle
  rw [sub_eq_zero.mp hsub]
  exact hc

theorem proj_some_mul (lam nu c : ZMod p) (hc : lam - c ≠ 0) (P : ZMod p × ZMod p) :
    proj lam nu (some c) P * (lam - c) = P.2 - c * P.1 - nu := by
  show (P.1 + wv lam nu P / (lam - c)) * (lam - c) = _
  rw [add_mul, div_mul_cancel₀ _ hc]
  unfold wv
  ring

section geom

variable {e : ℕ} {Γ : Finset (ZMod p × ZMod p)} {lam nu : ZMod p}

theorem proj_inj (hP : PropP p e Γ) (hl0 : lam ≠ 0) (hle : lam ^ e ≠ 1)
    {d : Option (ZMod p)} (hd : d ∈ dirs p e) {P Q : ZMod p × ZMod p} (hPΓ : P ∈ Γ)
    (hQΓ : Q ∈ Γ) (h : proj lam nu d P = proj lam nu d Q) : P = Q := by
  cases d with
  | none => exact hP.x_inj P hPΓ Q hQΓ h
  | some c =>
    have hc := dir_sub_ne hl0 hle hd
    have h2 : Q.2 - P.2 = c * (Q.1 - P.1) := by
      have h3 := proj_some_mul lam nu c hc P
      have h4 := proj_some_mul lam nu c hc Q
      rw [h] at h3
      linear_combination h3 - h4
    rcases mem_dirs.mp hd with h0 | h0 | ⟨c', hc', h0⟩
    · exact absurd h0 (Option.some_ne_none c)
    · have hc0 : c = 0 := Option.some.inj h0
      rw [hc0, zero_mul] at h2
      exact hP.y_inj P hPΓ Q hQΓ (sub_eq_zero.mp h2).symm
    · have hcc : c = c' := Option.some.inj h0
      by_contra hne
      exact hP.slope P hPΓ Q hQΓ hne c (hcc ▸ hc') h2

theorem proj_on_line (d : Option (ZMod p)) {P : ZMod p × ZMod p} (h : wv lam nu P = 0) :
    proj lam nu d P = P.1 := by
  cases d with
  | none => rfl
  | some c =>
    show P.1 + wv lam nu P / (lam - c) = P.1
    rw [h, zero_div, add_zero]

theorem proj_dir_inj (hl0 : lam ≠ 0) (hle : lam ^ e ≠ 1) {P : ZMod p × ZMod p}
    (hw : wv lam nu P ≠ 0) {d d' : Option (ZMod p)} (hd : d ∈ dirs p e) (hd' : d' ∈ dirs p e)
    (h : proj lam nu d P = proj lam nu d' P) : d = d' := by
  cases d with
  | none =>
    cases d' with
    | none => rfl
    | some c' =>
      exfalso
      have hc' := dir_sub_ne hl0 hle hd'
      have h2 : P.1 = P.1 + wv lam nu P / (lam - c') := h
      have h1 : wv lam nu P / (lam - c') = 0 := by linear_combination -h2
      exact div_ne_zero hw hc' h1
  | some c =>
    cases d' with
    | none =>
      exfalso
      have hc := dir_sub_ne hl0 hle hd
      have h2 : P.1 + wv lam nu P / (lam - c) = P.1 := h
      have h1 : wv lam nu P / (lam - c) = 0 := by linear_combination h2
      exact div_ne_zero hw hc h1
    | some c' =>
      have hc := dir_sub_ne hl0 hle hd
      have hc' := dir_sub_ne hl0 hle hd'
      have h2 : P.1 + wv lam nu P / (lam - c) = P.1 + wv lam nu P / (lam - c') := h
      have h3 : wv lam nu P / (lam - c) = wv lam nu P / (lam - c') := add_left_cancel h2
      rw [div_eq_div_iff hc hc'] at h3
      have h4 := mul_left_cancel₀ hw h3
      have h5 : c = c' := by linear_combination h4
      rw [h5]

/-- The points of `Γ` off the line. -/
def Jset (lam nu : ZMod p) (Γ : Finset (ZMod p × ZMod p)) : Finset (ZMod p × ZMod p) :=
  Γ.filter (fun P => ¬ wv lam nu P = 0)

/-- The (`x`-coordinates of the) points of the line that are not in `Γ`. -/
def Lzero (lam nu : ZMod p) (Γ : Finset (ZMod p × ZMod p)) : Finset (ZMod p) :=
  ((Γ.filter (fun P => wv lam nu P = 0)).image Prod.fst)ᶜ

theorem card_split (hP : PropP p e Γ) :
    (Γ.filter (fun P => wv lam nu P = 0)).card + (Jset lam nu Γ).card = p := by
  unfold Jset
  rw [Finset.card_filter_add_card_filter_not, hP.card]

theorem card_Lzero (hP : PropP p e Γ) : (Lzero lam nu Γ).card = (Jset lam nu Γ).card := by
  have h1 := card_split (lam := lam) (nu := nu) hP
  unfold Lzero
  rw [Finset.card_compl, ZMod.card, Finset.card_image_of_injOn]
  · omega
  · intro P hP' Q hQ' h
    exact hP.x_inj P (Finset.mem_filter.mp (Finset.mem_coe.mp hP')).1 Q
      (Finset.mem_filter.mp (Finset.mem_coe.mp hQ')).1 h

theorem proj_mem_Lzero (hP : PropP p e Γ) (hl0 : lam ≠ 0) (hle : lam ^ e ≠ 1)
    {d : Option (ZMod p)} (hd : d ∈ dirs p e) {P : ZMod p × ZMod p}
    (hPJ : P ∈ Jset lam nu Γ) : proj lam nu d P ∈ Lzero lam nu Γ := by
  unfold Lzero
  rw [Finset.mem_compl, Finset.mem_image]
  rintro ⟨Q, hQ, hQ1⟩
  obtain ⟨hQΓ, hQw⟩ := Finset.mem_filter.mp hQ
  obtain ⟨hPΓ, hPw⟩ := Finset.mem_filter.mp hPJ
  have h1 : proj lam nu d Q = proj lam nu d P := by
    rw [proj_on_line d hQw]; exact hQ1
  have h2 : Q = P := proj_inj hP hl0 hle hd hQΓ hPΓ h1
  exact hPw (h2 ▸ hQw)

theorem image_proj (hP : PropP p e Γ) (hl0 : lam ≠ 0) (hle : lam ^ e ≠ 1)
    {d : Option (ZMod p)} (hd : d ∈ dirs p e) :
    (Jset lam nu Γ).image (proj lam nu d) = Lzero lam nu Γ := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨P, hPJ, rfl⟩ := Finset.mem_image.mp hx
    exact proj_mem_Lzero hP hl0 hle hd hPJ
  · rw [Finset.card_image_of_injOn, card_Lzero hP]
    intro P hP' Q hQ' h
    exact proj_inj hP hl0 hle hd (Finset.mem_filter.mp (Finset.mem_coe.mp hP')).1
      (Finset.mem_filter.mp (Finset.mem_coe.mp hQ')).1 h

theorem card_fiber (hP : PropP p e Γ) (hl0 : lam ≠ 0) (hle : lam ^ e ≠ 1)
    {d' : Option (ZMod p)} (hd' : d' ∈ dirs p e) {x : ZMod p} (hx : x ∈ Lzero lam nu Γ) :
    ((Jset lam nu Γ).filter (fun P' => x = proj lam nu d' P')).card = 1 := by
  rw [Finset.card_eq_one]
  have hx' : x ∈ (Jset lam nu Γ).image (proj lam nu d') := by
    rw [image_proj hP hl0 hle hd']; exact hx
  obtain ⟨Q, hQ, hQx⟩ := Finset.mem_image.mp hx'
  refine ⟨Q, ?_⟩
  ext R
  rw [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hR, hRe⟩
    exact proj_inj hP hl0 hle hd' (Finset.mem_filter.mp hR).1 (Finset.mem_filter.mp hQ).1
      (hRe.symm.trans hQx.symm)
  · intro hRQ
    rw [hRQ]
    exact ⟨hQ, hQx.symm⟩

/-- The number of pairs `(d, d')` of directions with `π_d(P) = π_{d'}(P')`
(this is `|V_P ∩ V_{P'}|` in the paper). -/
def Mcount (lam nu : ZMod p) (e : ℕ) (P P' : ZMod p × ZMod p) : ℕ :=
  ((dirs p e ×ˢ dirs p e).filter (fun x => proj lam nu x.1 P = proj lam nu x.2 P')).card

theorem sum_Mcount (hP : PropP p e Γ) (hl0 : lam ≠ 0) (hle : lam ^ e ≠ 1) (k : ℕ)
    (hp : p = k * e + 1) {P : ZMod p × ZMod p} (hPJ : P ∈ Jset lam nu Γ) :
    ∑ P' ∈ Jset lam nu Γ, Mcount lam nu e P P' = (e + 2) * (e + 2) := by
  unfold Mcount
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  have h1 : ∀ x ∈ dirs p e ×ˢ dirs p e,
      ∑ P' ∈ Jset lam nu Γ, (if proj lam nu x.1 P = proj lam nu x.2 P' then 1 else 0) = 1 := by
    intro x hx
    rw [← Finset.card_filter]
    exact card_fiber hP hl0 hle (Finset.mem_product.mp hx).2
      (proj_mem_Lzero hP hl0 hle (Finset.mem_product.mp hx).1 hPJ)
  rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_product, card_dirs k e hp,
    smul_eq_mul, mul_one]

theorem Mcount_self (hl0 : lam ≠ 0) (hle : lam ^ e ≠ 1) (k : ℕ)
    (hp : p = k * e + 1) {P : ZMod p × ZMod p} (hPw : wv lam nu P ≠ 0) :
    Mcount lam nu e P P = e + 2 := by
  unfold Mcount
  have h1 : (dirs p e ×ˢ dirs p e).filter (fun x => proj lam nu x.1 P = proj lam nu x.2 P) =
      (dirs p e).image (fun d => (d, d)) := by
    ext ⟨d, d'⟩
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_image]
    constructor
    · rintro ⟨⟨hd, hd'⟩, h⟩
      have hdd : d = d' := proj_dir_inj hl0 hle hPw hd hd' h
      exact ⟨d, hd, by rw [hdd]⟩
    · rintro ⟨a, ha, haa⟩
      obtain ⟨h1, h2⟩ := Prod.mk.inj haa
      rw [← h1, ← h2]
      exact ⟨⟨ha, ha⟩, rfl⟩
  rw [h1, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1), card_dirs k e hp]

theorem fst_injOn (hl0 : lam ≠ 0) (hle : lam ^ e ≠ 1) {P P' : ZMod p × ZMod p}
    (hP'w : wv lam nu P' ≠ 0) {x y : Option (ZMod p) × Option (ZMod p)}
    (hx : x ∈ (dirs p e ×ˢ dirs p e).filter (fun x => proj lam nu x.1 P = proj lam nu x.2 P'))
    (hy : y ∈ (dirs p e ×ˢ dirs p e).filter (fun x => proj lam nu x.1 P = proj lam nu x.2 P'))
    (hxy : x.1 = y.1) : x = y := by
  obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
  obtain ⟨hy1, hy2⟩ := Finset.mem_filter.mp hy
  apply Prod.ext hxy
  apply proj_dir_inj hl0 hle hP'w (Finset.mem_product.mp hx1).2 (Finset.mem_product.mp hy1).2
  rw [← hx2, ← hy2, hxy]

theorem snd_injOn (hl0 : lam ≠ 0) (hle : lam ^ e ≠ 1) {P P' : ZMod p × ZMod p}
    (hPw : wv lam nu P ≠ 0) {x y : Option (ZMod p) × Option (ZMod p)}
    (hx : x ∈ (dirs p e ×ˢ dirs p e).filter (fun x => proj lam nu x.1 P = proj lam nu x.2 P'))
    (hy : y ∈ (dirs p e ×ˢ dirs p e).filter (fun x => proj lam nu x.1 P = proj lam nu x.2 P'))
    (hxy : x.2 = y.2) : x = y := by
  obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
  obtain ⟨hy1, hy2⟩ := Finset.mem_filter.mp hy
  refine Prod.ext ?_ hxy
  apply proj_dir_inj hl0 hle hPw (Finset.mem_product.mp hx1).1 (Finset.mem_product.mp hy1).1
  rw [hx2, hy2, hxy]

theorem Mcount_le (hl0 : lam ≠ 0) (hle : lam ^ e ≠ 1) (k : ℕ)
    (hp : p = k * e + 1) {P P' : ZMod p × ZMod p} (hP'w : wv lam nu P' ≠ 0) :
    Mcount lam nu e P P' ≤ e + 2 := by
  rw [← card_dirs k e hp]
  unfold Mcount
  apply Finset.card_le_card_of_injOn Prod.fst
  · intro x hx
    exact Finset.mem_coe.mpr
      (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1).1
  · intro x hx y hy hxy
    exact fst_injOn hl0 hle hP'w (Finset.mem_coe.mp hx) (Finset.mem_coe.mp hy) hxy

/-- The pairs `(c, c')` in `C × C`, counted by their first component (`N_σ` in the paper). -/
def Nset (lam nu : ZMod p) (e : ℕ) (P P' : ZMod p × ZMod p) : Finset (ZMod p) :=
  Finset.univ.filter (fun c : ZMod p => c ^ e = 1 ∧
    ∃ c' : ZMod p, c' ^ e = 1 ∧ proj lam nu (some c) P = proj lam nu (some c') P')

theorem not_two {d : Option (ZMod p)} (hd : d ∈ dirs p e)
    (h : d ∉ ({none, some 0} : Finset (Option (ZMod p)))) :
    ∃ c : ZMod p, c ^ e = 1 ∧ d = some c := by
  rcases mem_dirs.mp hd with h0 | h0 | h0
  · exact absurd (by rw [h0]; exact Finset.mem_insert_self _ _) h
  · exact absurd (by
      rw [h0]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) h
  · exact h0

theorem Mcount_le_four (hl0 : lam ≠ 0) (hle : lam ^ e ≠ 1) {P P' : ZMod p × ZMod p}
    (hPw : wv lam nu P ≠ 0) (hP'w : wv lam nu P' ≠ 0) :
    Mcount lam nu e P P' ≤ 4 + (Nset lam nu e P P').card := by
  unfold Mcount
  obtain ⟨Ms, hMs⟩ : ∃ Ms : Finset (Option (ZMod p) × Option (ZMod p)),
      Ms = (dirs p e ×ˢ dirs p e).filter (fun x => proj lam nu x.1 P = proj lam nu x.2 P') :=
    ⟨_, rfl⟩
  rw [← hMs]
  obtain ⟨two, htwo⟩ : ∃ two : Finset (Option (ZMod p)), two = {none, some 0} := ⟨_, rfl⟩
  have htwoc : two.card ≤ 2 := by rw [htwo]; exact Finset.card_le_two
  have hsub : Ms ⊆ Ms.filter (fun x => x.1 ∈ two) ∪
      (Ms.filter (fun x => x.2 ∈ two) ∪ Ms.filter (fun x => x.1 ∉ two ∧ x.2 ∉ two)) := by
    intro x hx
    rw [Finset.mem_union, Finset.mem_union, Finset.mem_filter, Finset.mem_filter,
      Finset.mem_filter]
    by_cases h1 : x.1 ∈ two
    · exact Or.inl ⟨hx, h1⟩
    · by_cases h2 : x.2 ∈ two
      · exact Or.inr (Or.inl ⟨hx, h2⟩)
      · exact Or.inr (Or.inr ⟨hx, h1, h2⟩)
  have hA1 : (Ms.filter (fun x => x.1 ∈ two)).card ≤ 2 := by
    refine le_trans (Finset.card_le_card_of_injOn Prod.fst ?_ ?_) htwoc
    · intro x hx
      exact Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
    · intro x hx y hy hxy
      have hx' := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1
      have hy' := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).1
      rw [hMs] at hx' hy'
      exact fst_injOn hl0 hle hP'w hx' hy' hxy
  have hA2 : (Ms.filter (fun x => x.2 ∈ two)).card ≤ 2 := by
    refine le_trans (Finset.card_le_card_of_injOn Prod.snd ?_ ?_) htwoc
    · intro x hx
      exact Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
    · intro x hx y hy hxy
      have hx' := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1
      have hy' := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).1
      rw [hMs] at hx' hy'
      exact snd_injOn hl0 hle hPw hx' hy' hxy
  have hA3 : (Ms.filter (fun x => x.1 ∉ two ∧ x.2 ∉ two)).card ≤ (Nset lam nu e P P').card := by
    apply Finset.card_le_card_of_injOn (fun x => x.1.getD 0)
    · intro x hx
      obtain ⟨hxM, hx1, hx2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
      rw [hMs] at hxM
      obtain ⟨hxd, hxe⟩ := Finset.mem_filter.mp hxM
      obtain ⟨hd1, hd2⟩ := Finset.mem_product.mp hxd
      rw [htwo] at hx1 hx2
      obtain ⟨c, hc, hxc⟩ := not_two hd1 hx1
      obtain ⟨c', hc', hxc'⟩ := not_two hd2 hx2
      rw [hxc, hxc'] at hxe
      apply Finset.mem_coe.mpr
      show (x.1.getD 0) ∈ Nset lam nu e P P'
      rw [hxc]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc, c', hc', hxe⟩
    · intro x hx y hy hxy
      obtain ⟨hxM, hx1, _⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
      obtain ⟨hyM, hy1, _⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hy)
      rw [hMs] at hxM hyM
      rw [htwo] at hx1 hy1
      obtain ⟨c, _, hxc⟩ :=
        not_two (Finset.mem_product.mp (Finset.mem_filter.mp hxM).1).1 hx1
      obtain ⟨c₂, _, hyc⟩ :=
        not_two (Finset.mem_product.mp (Finset.mem_filter.mp hyM).1).1 hy1
      have hxy' : x.1.getD 0 = y.1.getD 0 := hxy
      rw [hxc, hyc] at hxy'
      have hcc : c = c₂ := hxy'
      exact fst_injOn hl0 hle hP'w hxM hyM (by rw [hxc, hyc, hcc])
  calc Ms.card ≤ _ := Finset.card_le_card hsub
    _ ≤ (Ms.filter (fun x => x.1 ∈ two)).card +
        ((Ms.filter (fun x => x.2 ∈ two)).card +
          (Ms.filter (fun x => x.1 ∉ two ∧ x.2 ∉ two)).card) :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)
    _ ≤ 4 + (Nset lam nu e P P').card := by omega

/-- Case (iii): the generic bound `N_σ ≤ e/k + 2√p`. -/
theorem Nset_bound (hW : LemmaW p) (hl0 : lam ≠ 0) (hle : lam ^ e ≠ 1) (k : ℕ) (hk : 1 ≤ k)
    (hp : p = k * e + 1) {P P' : ZMod p × ZMod p}
    (hPw : wv lam nu P ≠ 0) (hP'w : wv lam nu P' ≠ 0) (hx : P.1 - P'.1 ≠ 0)
    (hgen : ¬ P'.1 = P.1 + wv lam nu P / lam) :
    (k : ℝ) * ((Nset lam nu e P P').card : ℝ) ≤ e + 2 * k * Real.sqrt p := by
  have hb : lam + wv lam nu P / (P.1 - P'.1) ≠ 0 := by
    intro hb0
    apply hgen
    have h1 := alg_special (wv lam nu P) lam (P.1 - P'.1) P.1 hl0 hx hb0
    rw [← h1]
    ring
  have hdet : (lam - wv lam nu P' / (P.1 - P'.1)) * (lam + wv lam nu P / (P.1 - P'.1)) +
      (lam * (wv lam nu P' - wv lam nu P) / (P.1 - P'.1) - lam ^ 2) ≠ 0 := by
    rw [alg_det _ _ _ _ hx]
    exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hPw hP'w)) (pow_ne_zero 2 hx)
  have h1 := countBound hW k e hk hp (lam - wv lam nu P' / (P.1 - P'.1))
    (lam * (wv lam nu P' - wv lam nu P) / (P.1 - P'.1) - lam ^ 2)
    (lam + wv lam nu P / (P.1 - P'.1)) hb hdet
  refine le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_card ?_))
    (Nat.cast_nonneg k)) h1
  intro c hc
  obtain ⟨-, hc1, c', hc'1, heq⟩ := Finset.mem_filter.mp hc
  have hcs : lam - c ≠ 0 := pow_sub_ne hle hc1
  have hcs' : lam - c' ≠ 0 := pow_sub_ne hle hc'1
  have hbil := alg_bilinear P.1 P'.1 (wv lam nu P) (wv lam nu P') lam c c' hcs hcs' hx heq
  have hcb : c - (lam + wv lam nu P / (P.1 - P'.1)) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hbil
    have hcc : c = lam + wv lam nu P / (P.1 - P'.1) := sub_eq_zero.mp h0
    apply hdet
    rw [← hcc]
    exact hbil.symm
  have hq := (eq_div_iff hcb).mpr hbil
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc1, ?_⟩
  rw [← hq]
  exact hc'1

end geom

end

end LemmaLProof
end IndexK
