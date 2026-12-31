/-
Script-level check (outside every Lake library; NOT a library theorem): Jaswal's `cover26` field, of the exact
type it has in the #1012 bridge, from the MathlibExtTest c26 build (#834 / PC tree at 81f8a4af7, gate PART 138
PASS 12-31). In the library, `cover26` stays an open field of `JaswalOpen` until the 692 modules are rebuilt in
MathlibExt (stage_c26_lib.sh, run_c26_vm.sh). Run from the repository root, with the c26 modules staged by
stage_c26.sh and built:   lake env lean scripts/rounding_search/cover26_field_check.lean
It must print exactly one axioms line, for `cover26_scriptLevel`, listing propext, Classical.choice, Quot.sound.
-/
import WantedExt.Geometry.SpherePackingDimensionFourJaswal
import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.Cover

/-- The bridge's field has exactly this type (so a change of the field breaks this file). -/
example (C : WantedExt.Geometry.SpherePackingDimensionFourJaswal.JaswalCheckProps)
    (h : WantedExt.Geometry.SpherePackingDimensionFourJaswal.JaswalOpen C) :
    MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.C26CoverCheck :=
  h.cover26

/-- The field's statement, from the MathlibExtTest build. -/
theorem cover26_scriptLevel : MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.C26CoverCheck :=
  MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.C26.cover

#print axioms cover26_scriptLevel
