/-
Finite sets of polynomials over a finite field: polynomials of degree `< d`, monic polynomials
of degree `t`, monic irreducible polynomials of degree `≤ n`; division with remainder as a
bijection; the degree of a monic polynomial via its prime power divisors.
-/
import IndexK.Weil.Defs

open Polynomial
open scoped Classical

namespace IndexK
namespace Weil

noncomputable section

variable (F : Type*) [Field F] [Fintype F]

/-- The polynomials of degree `< d`. -/
def polysLT (d : ℕ) : Finset F[X] :=
  (Finset.univ : Finset (Fin d → F)).image (fun c => (((degreeLTEquiv F d).symm c : degreeLT F d) : F[X]))

/-- The monic polynomials of degree `t`. -/
def monics (t : ℕ) : Finset F[X] := (polysLT F t).image (fun s => X ^ t + s)

/-- The monic irreducible polynomials of degree `≤ n`. -/
def irrs (n : ℕ) : Finset F[X] :=
  ((Finset.range (n + 1)).biUnion (monics F)).filter Irreducible

variable {F}

lemma mem_polysLT {d : ℕ} {s : F[X]} : s ∈ polysLT F d ↔ s.degree < d := by
  unfold polysLT
  constructor
  · intro h
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 h
    exact mem_degreeLT.1 (Subtype.property _)
  · intro h
    exact Finset.mem_image.2 ⟨degreeLTEquiv F d ⟨s, mem_degreeLT.2 h⟩, Finset.mem_univ _, by simp⟩

lemma mem_monics {t : ℕ} {g : F[X]} : g ∈ monics F t ↔ g.Monic ∧ g.natDegree = t := by
  unfold monics
  constructor
  · intro h
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 h
    rw [mem_polysLT] at hs
    exact ⟨monic_X_pow_add hs, by
      rw [natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]⟩
  · rintro ⟨hm, hd⟩
    refine Finset.mem_image.2 ⟨g - X ^ t, mem_polysLT.2 ?_, by ring⟩
    have h1 : g.degree = (t : WithBot ℕ) := by rw [degree_eq_natDegree hm.ne_zero, hd]
    have h2 : (g - X ^ t).degree < g.degree :=
      degree_sub_lt_left (by rw [h1, degree_X_pow]) hm.ne_zero (by rw [hm.leadingCoeff, leadingCoeff_X_pow])
    rwa [h1] at h2

lemma mem_irrs {n : ℕ} {P : F[X]} :
    P ∈ irrs F n ↔ P.Monic ∧ P.natDegree ≤ n ∧ Irreducible P := by
  unfold irrs
  simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range, mem_monics]
  constructor
  · rintro ⟨⟨t, ht, hm, hd⟩, hi⟩
    exact ⟨hm, by omega, hi⟩
  · rintro ⟨hm, hd, hi⟩
    exact ⟨⟨P.natDegree, by omega, hm, rfl⟩, hi⟩

/-- Division with remainder by a monic `r` of degree `d ≤ t` maps the monic polynomials of
degree `t` uniformly onto the polynomials of degree `< d`. -/
lemma sum_monics_mod (r : F[X]) (hr : r.Monic) {t : ℕ} (ht : r.natDegree ≤ t) (φ : F[X] → ℂ) :
    ∑ g ∈ monics F t, φ (g %ₘ r) =
      (monics F (t - r.natDegree)).card • ∑ s ∈ polysLT F r.natDegree, φ s := by
  have hrd : r.degree = (r.natDegree : WithBot ℕ) := degree_eq_natDegree hr.ne_zero
  rw [← Finset.sum_const, ← Finset.sum_product']
  refine Finset.sum_bij' (fun g _ => (g /ₘ r, g %ₘ r)) (fun qs _ => r * qs.1 + qs.2)
    ?_ ?_ ?_ ?_ ?_
  · intro g hg
    rw [mem_monics] at hg
    rw [Finset.mem_product, mem_monics, mem_polysLT]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have : (g /ₘ r).leadingCoeff = g.leadingCoeff :=
        leadingCoeff_divByMonic_of_monic hr
          (by rw [hrd, degree_eq_natDegree hg.1.ne_zero, hg.2]; exact_mod_cast ht)
      rw [Monic, this, hg.1.leadingCoeff]
    · rw [natDegree_divByMonic _ hr, hg.2]
    · rw [← hrd]; exact degree_modByMonic_lt _ hr
  · rintro ⟨q, s⟩ hqs
    rw [Finset.mem_product, mem_monics, mem_polysLT] at hqs
    obtain ⟨⟨hq, hqd⟩, hs⟩ := hqs
    have hm : (r * q).Monic := hr.mul hq
    have hd : (r * q).natDegree = t := by rw [hr.natDegree_mul hq, hqd]; omega
    have hlt : s.degree < (r * q).degree := by
      rw [degree_eq_natDegree hm.ne_zero, hd]
      exact lt_of_lt_of_le hs (by exact_mod_cast ht)
    rw [mem_monics]
    exact ⟨hm.add_of_left hlt, by rw [natDegree_add_eq_left_of_degree_lt hlt, hd]⟩
  · intro g _
    show r * (g /ₘ r) + g %ₘ r = g
    rw [add_comm]; exact modByMonic_add_div g r
  · rintro ⟨q, s⟩ hqs
    rw [Finset.mem_product, mem_monics, mem_polysLT] at hqs
    have := div_modByMonic_unique (f := r * q + s) q s hr ⟨by ring, by rw [hrd]; exact hqs.2⟩
    show ((r * q + s) /ₘ r, (r * q + s) %ₘ r) = (q, s)
    rw [this.1, this.2]
  · intro g _; rfl

/-- The monic multiples of a monic `Q`. -/
lemma sum_monics_dvd (Q : F[X]) (hQ : Q.Monic) (n : ℕ) (φ : F[X] → ℂ) :
    ∑ g ∈ (monics F n).filter (fun g => Q ∣ g), φ g =
      if Q.natDegree ≤ n then ∑ h ∈ monics F (n - Q.natDegree), φ (Q * h) else 0 := by
  split_ifs with hn
  · refine Finset.sum_bij' (fun g _ => g /ₘ Q) (fun h _ => Q * h) ?_ ?_ ?_ ?_ ?_
    · intro g hg
      rw [Finset.mem_filter, mem_monics] at hg
      obtain ⟨⟨hm, hd⟩, c, rfl⟩ := hg
      rw [mul_divByMonic_cancel_left _ hQ, mem_monics]
      have hc : c.Monic := hQ.of_mul_monic_left hm
      refine ⟨hc, ?_⟩
      rw [hQ.natDegree_mul hc] at hd; omega
    · intro h hh
      rw [mem_monics] at hh
      rw [Finset.mem_filter, mem_monics]
      refine ⟨⟨hQ.mul hh.1, ?_⟩, dvd_mul_right _ _⟩
      rw [hQ.natDegree_mul hh.1, hh.2]; omega
    · intro g hg
      rw [Finset.mem_filter] at hg
      obtain ⟨-, c, rfl⟩ := hg
      show Q * (Q * c /ₘ Q) = Q * c
      rw [mul_divByMonic_cancel_left _ hQ]
    · intro h _
      show Q * h /ₘ Q = h
      rw [mul_divByMonic_cancel_left _ hQ]
    · intro g hg
      rw [Finset.mem_filter] at hg
      obtain ⟨-, c, rfl⟩ := hg
      show φ (Q * c) = φ (Q * (Q * c /ₘ Q))
      rw [mul_divByMonic_cancel_left _ hQ]
  · apply Finset.sum_eq_zero
    intro g hg
    rw [Finset.mem_filter, mem_monics] at hg
    exact absurd (hg.1.2 ▸ natDegree_le_of_dvd hg.2 hg.1.1.ne_zero) hn

/-- Degree of a monic polynomial through its prime power divisors (unique factorization). -/
lemma natDegree_eq_sum_irrs (g : F[X]) (hg : g.Monic) (n : ℕ) (hn : g.natDegree ≤ n) :
    g.natDegree = ∑ P ∈ irrs F n, ∑ j ∈ Finset.Icc 1 n,
      if P ^ j ∣ g then P.natDegree else 0 := by
  set s := UniqueFactorizationMonoid.normalizedFactors g with hs
  have hirr : ∀ P ∈ s, Irreducible P := fun P hP =>
    UniqueFactorizationMonoid.irreducible_of_normalized_factor P hP
  have hmon : ∀ P ∈ s, P.Monic := fun P hP => by
    have h1 := UniqueFactorizationMonoid.normalize_normalized_factor P hP
    rw [← h1]; exact monic_normalize (hirr P hP).ne_zero
  have hprod : s.prod = g :=
    eq_of_monic_of_associated (by
      have := monic_multiset_prod_of_monic s id hmon; rwa [Multiset.map_id] at this) hg
      (UniqueFactorizationMonoid.prod_normalizedFactors hg.ne_zero)
  have hcount : ∀ P : F[X], P.Monic → Irreducible P → ∀ j : ℕ, P ^ j ∣ g ↔ j ≤ s.count P := by
    intro P hPm hPi j
    rw [pow_dvd_iff_le_emultiplicity,
      UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors hPi hg.ne_zero,
      hPm.normalize_eq_self]
    exact Nat.cast_le
  have hdeg : g.natDegree = ∑ P ∈ s.toFinset, s.count P • P.natDegree := by
    rw [← Finset.sum_multiset_map_count, ← natDegree_multiset_prod_of_monic _ hmon, hprod]
  have hsub : s.toFinset ⊆ irrs F n := by
    intro P hP
    rw [Multiset.mem_toFinset] at hP
    rw [mem_irrs]
    exact ⟨hmon P hP, le_trans (natDegree_le_of_dvd
      (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP) hg.ne_zero) hn, hirr P hP⟩
  rw [hdeg, Finset.sum_subset hsub (fun P _ hP => by
    rw [Multiset.mem_toFinset] at hP; rw [Multiset.count_eq_zero_of_notMem hP, zero_smul])]
  refine Finset.sum_congr rfl (fun P hP => ?_)
  rw [mem_irrs] at hP
  obtain ⟨hPm, -, hPi⟩ := hP
  have hc : s.count P ≤ n := by
    have h1 : P ^ s.count P ∣ g := (hcount P hPm hPi _).2 le_rfl
    have h2 := natDegree_le_of_dvd h1 hg.ne_zero
    rw [natDegree_pow] at h2
    have h3 : 1 ≤ P.natDegree := hPi.natDegree_pos
    nlinarith
  simp_rw [hcount P hPm hPi]
  rw [← Finset.sum_filter, Finset.sum_const]
  have : (Finset.Icc 1 n).filter (fun j => j ≤ s.count P) = Finset.Icc 1 (s.count P) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  rw [this, Nat.card_Icc]; simp

end

end Weil
end IndexK
