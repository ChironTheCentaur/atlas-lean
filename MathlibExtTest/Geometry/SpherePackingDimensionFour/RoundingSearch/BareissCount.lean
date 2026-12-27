/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.BareissCount
public import MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.EnclosureCheck

/-!
# Fraction-free eigenvalue counts: axiom guards, kernel runs, and plants

Every theorem of `RoundingSearch.BareissCount` depends on the standard axioms only. The integer
count `countAboveL` agrees with the rational count `countAbove` on thresholds of the two
search blocks of the `EnclosureCheck` test, and the dyadic test `rawPhiCheckZ` certifies both
blocks (ends converted from `probeLo0`, `probeHi0`, `probeLo2`, `probeHi2` by script). A lower end
moved above its eigenvalue turns the test `false`.
-/

@[expose] public section

namespace MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.BareissCount

open MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch
open MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.EnclosureCheck

/-! ## Axiom guards -/

/--
info: 'MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.ldlPivots_of_bareissD'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ldlPivots_of_bareissD

/--
info: 'MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.countAboveZ_sound'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms countAboveZ_sound

/--
info: 'MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.zipWith_ofFn'
depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms zipWith_ofFn

/--
info: 'MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.stepL_rowsOf'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms stepL_rowsOf

/--
info: 'MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.bareissD_of_bareissL'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bareissD_of_bareissL

/--
info: 'MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.countAboveZ_of_countAboveL'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms countAboveZ_of_countAboveL

/--
info: 'MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.lowerEndOK_of_lowerEndOKZ'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lowerEndOK_of_lowerEndOKZ

/--
info: 'MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.upperEndOK_of_upperEndOKZ'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms upperEndOK_of_upperEndOKZ

/--
info: 'MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.enclCheck_of_enclCheckZ'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms enclCheck_of_enclCheckZ

/--
info: 'MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.rawPhiGt_of_rawPhiCheckZ'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rawPhiGt_of_rawPhiCheckZ

end MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.BareissCount

namespace MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.BareissCount.Runs

open MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch
open MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.EnclosureCheck

/-- The lower ends of block 0 as dyadic pairs (converted from `probeLo0` by script). -/
def probeLo0Z : Fin 8 → ℤ × ℕ := ![(-17, 1), (-17, 1), (-17, 1), (-17, 1), (11, 3), (3, 3),
    (-17, 1), (-17, 1)]

/-- The upper ends of block 0 as dyadic pairs. -/
def probeHi0Z : Fin 8 → ℤ × ℕ := ![(17, 1), (17, 1), (17, 1), (17, 1), (17, 1), (17, 1), (1, 3),
    (-3, 3)]

/-- The lower ends of block 2 as dyadic pairs. -/
def probeLo2Z : Fin 12 → ℤ × ℕ := ![(-25, 1), (-25, 1), (-25, 1), (-25, 1), (61, 6), (-1, 6),
    (-1, 6), (-25, 1), (-25, 1), (-25, 1), (-25, 1), (-25, 1)]

/-- The upper ends of block 2 as dyadic pairs. -/
def probeHi2Z : Fin 12 → ℤ × ℕ := ![(25, 1), (25, 1), (25, 1), (25, 1), (25, 1), (25, 1),
    (25, 1), (1, 6), (1, 6), (1, 6), (1, 6), (-57, 6)]

example : countAboveL probeT0 11 3
    = countAbove probeT0 (11/8 : ℚ) := by decide +kernel

example : countAboveL probeT2 (-57) 6
    = countAbove probeT2 ((-57/64) : ℚ) := by decide +kernel

example : rawPhiCheckZ probeT0 probeB0 probeLo0Z probeHi0Z = true := by decide +kernel

example : rawPhiCheckZ probeT2 probeB2 probeLo2Z probeHi2Z = true := by decide +kernel

/-- Plant: the lower end of index 4 of block 0 moved up by `1/4`, above its eigenvalue. -/
example : rawPhiCheckZ probeT0 probeB0 (Function.update probeLo0Z 4 (13, 3))
    probeHi0Z = false := by decide +kernel

/-- Plant: the bound raised to `rawLow` itself. -/
example : rawPhiCheckZ probeT2 (rawLow (fun l => dy (probeLo2Z l)) (fun l => dy (probeHi2Z l)))
    probeLo2Z probeHi2Z = false := by decide +kernel

end MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.BareissCount.Runs
