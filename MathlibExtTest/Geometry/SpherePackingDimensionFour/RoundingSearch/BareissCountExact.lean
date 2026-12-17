/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.BareissCountExact
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.EnclosureCheck

/-!
# The integer Bareiss count equals `countAbove`: axiom guards and kernel runs

Every theorem of `RoundingSearch.BareissCountExact` depends on the standard axioms only. The
kernel runs use the equality in both directions: on a matrix with a zero pivot (`singular2`) the
integer elimination fails, so the rational count fails too; on the search block `probeT2` of the
`EnclosureCheck` test the integer count is evaluated and transferred.
-/

@[expose] public section

namespace MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.BareissCountExact

open MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch
open MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.EnclosureCheck

/-! ## Axiom guards -/

/--
info: 'MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.det_clearCol0'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms det_clearCol0

/--
info: 'MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.clearCol0_mul_zero'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms clearCol0_mul_zero

/--
info: 'MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.clearCol0_mul_succ'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms clearCol0_mul_succ

/--
info: 'MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.det_eq_mul_det_schurStep'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms det_eq_mul_det_schurStep

/--
info: 'MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.schurStep_submatrix'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms schurStep_submatrix

/--
info: 'MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.bareissD_isSome_of_ldlPivots'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bareissD_isSome_of_ldlPivots

/--
info: 'MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.bareiss_input_eq'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bareiss_input_eq

/--
info: 'MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.countAboveZ_eq_countAbove'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms countAboveZ_eq_countAbove

/-! ## Kernel runs -/

/-- `[[1, 1], [1, 1]]`: the second pivot of `T - 0 I` is `0`. -/
def singular2 : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 1, 1]

theorem singular2_countAboveZ : countAboveZ singular2 0 0 = none := by decide +kernel

/-- The rational count fails at the zero pivot: read off the integer count. -/
theorem singular2_countAbove : countAbove singular2 ((0 : ℤ) / 2 ^ 0 : ℚ) = none := by
  rw [← countAboveZ_eq_countAbove]
  exact singular2_countAboveZ

theorem probeT2_countAboveZ : countAboveZ probeT2 (-57) 6 = some 11 := by decide +kernel

theorem probeT2_countAbove : countAbove probeT2 (((-57 : ℤ) : ℚ) / 2 ^ 6) = some 11 := by
  rw [← countAboveZ_eq_countAbove]
  exact probeT2_countAboveZ

/-- Control: the planted value `some 1` for `singular2` is refuted by the kernel. -/
theorem singular2_countAboveZ_ne : countAboveZ singular2 0 0 ≠ some 1 := by decide +kernel

/--
info: 'MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.BareissCountExact.singular2_countAbove'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms singular2_countAbove

/--
info: 'MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.BareissCountExact.probeT2_countAbove'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms probeT2_countAbove

end MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.BareissCountExact
