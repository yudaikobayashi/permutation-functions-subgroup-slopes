/-
Record of the external theorems used in `IndexK/Curve/` (TauCeti, and one theorem of PaperLib):
their statements, the definitions occurring in them, and their axioms.  Nothing here is used by
other files.  The complete list of the external declarations referred to directly by `IndexK`
is produced by `tools/DeclModules.lean` (lines `DIRECT` of `audit/decl_modules.txt`).
-/
import IndexK.Curve.Count

/-! Definitions -/
#print TauCeti.IsFunctionField
#print TauCeti.Place
#print TauCeti.Place.integers
#print TauCeti.Place.ResidueField
#print TauCeti.Place.degree
#print TauCeti.Place.ord
#print Valuation.ord
#print TauCeti.Place.restrict
#print TauCeti.Place.ramificationIdx
#print TauCeti.Place.relativeDegree
#print TauCeti.Place.infty
#print TauCeti.Place.adicOfIrreducible
#print TauCeti.Divisor
#print TauCeti.Divisor.degree
#print TauCeti.riemannRochSpace
#print TauCeti.Divisor.dim
#print TauCeti.genus

/-! Statements -/
#check @TauCeti.abs_natCard_rationalPlaces_sub_le_two_mul_genus_mul_sqrt
#check @TauCeti.genus_le_finrank_sub_one_mul_finrank_sub_one
#check @TauCeti.two_mul_genus_sub_two_eq_of_pow_eq_of_gcd_ord_eq_one
#check @TauCeti.isIntegrallyClosedIn_of_pow_eq_of_gcd_ord_eq_one
#check @Valuation.X_pow_sub_C_irreducible_of_gcd_ord_eq_one
#check @Valuation.finrank_eq_of_pow_eq_of_gcd_ord_eq_one
#check @TauCeti.Place.ramificationIdx_eq_one_of_pow_eq_of_dvd_ord
#check @TauCeti.Place.exists_finset_card_eq_forall_exists_restrict_eq_valuation_sub_lt_one
#check @TauCeti.Place.exists_restrict_eq_of_irreducible_map_residue
#check @TauCeti.Place.sum_ramificationIdx_mul_relativeDegree_le_finrank
#check @TauCeti.Place.degree_eq_degree_restrict_mul_relativeDegree
#check @TauCeti.Place.sum_ord_mul_degree_le_finrank
#check @TauCeti.Place.restrict_surjective_of_finiteDimensional
#check @TauCeti.Place.eq_infty_or_exists_eq_adicOfIrreducible_X_sub_C
#check @TauCeti.Place.degree_eq_one_iff_forall_exists_valuation_sub_lt_one
#check @TauCeti.isFunctionField_of_aeval_eq_zero
#check @TauCeti.isIntegrallyClosedIn_of_irreducible_map

/-! Axioms -/
#print axioms TauCeti.abs_natCard_rationalPlaces_sub_le_two_mul_genus_mul_sqrt
#print axioms TauCeti.genus_le_finrank_sub_one_mul_finrank_sub_one
#print axioms TauCeti.two_mul_genus_sub_two_eq_of_pow_eq_of_gcd_ord_eq_one
#print axioms TauCeti.isIntegrallyClosedIn_of_pow_eq_of_gcd_ord_eq_one
#print axioms Valuation.X_pow_sub_C_irreducible_of_gcd_ord_eq_one
#print axioms Valuation.finrank_eq_of_pow_eq_of_gcd_ord_eq_one
#print axioms TauCeti.Place.ramificationIdx_eq_one_of_pow_eq_of_dvd_ord
#print axioms TauCeti.Place.exists_finset_card_eq_forall_exists_restrict_eq_valuation_sub_lt_one
#print axioms TauCeti.Place.exists_restrict_eq_of_irreducible_map_residue
#print axioms TauCeti.Place.sum_ramificationIdx_mul_relativeDegree_le_finrank
#print axioms TauCeti.Place.degree_eq_degree_restrict_mul_relativeDegree
#print axioms TauCeti.Place.sum_ord_mul_degree_le_finrank
#print axioms TauCeti.Place.restrict_surjective_of_finiteDimensional
#print axioms TauCeti.Place.eq_infty_or_exists_eq_adicOfIrreducible_X_sub_C
#print axioms TauCeti.Place.degree_eq_one_iff_forall_exists_valuation_sub_lt_one
#print axioms TauCeti.isFunctionField_of_aeval_eq_zero
#print axioms TauCeti.isIntegrallyClosedIn_of_irreducible_map
