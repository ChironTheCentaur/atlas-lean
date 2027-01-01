/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import WantedExt.Geometry.SpherePackingDimensionFourJaswalChecks

-- Moved from MathlibExtTest (which may not import WantedExt); keep that library's options.
set_option linter.mathlibStandardSet false
set_option pp.mvars.anonymous false

/-!
# Jaswal 2026 dimension-four bridge, discharged checks: axiom guards

Every theorem of `WantedExt.Geometry.SpherePackingDimensionFourJaswalChecks` depends on the
standard axioms only.
-/

@[expose] public section

namespace MathlibExtTest.Geometry.SpherePackingDimensionFourJaswalChecks

open WantedExt.Geometry.SpherePackingDimensionFourJaswal
open WantedExt.Geometry.SpherePackingDimensionFourJaswalChecks

/-- The capstone with the open fields as hypothesis follows from the unconditional statements. -/
example (C : JaswalCheckProps) (h : Theorem11 ∧ Theorem12) : JaswalOpen C → Theorem11 ∧ Theorem12 :=
  ((jaswalCapstone_iff C).1 fun _ => h)

/--
info: 'WantedExt.Geometry.SpherePackingDimensionFourJaswalChecks.tri9'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tri9

/--
info: 'WantedExt.Geometry.SpherePackingDimensionFourJaswalChecks.tri10'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tri10

/--
info: 'WantedExt.Geometry.SpherePackingDimensionFourJaswalChecks.tri11'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tri11

/--
info: 'WantedExt.Geometry.SpherePackingDimensionFourJaswalChecks.lines'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lines

/--
info: 'WantedExt.Geometry.SpherePackingDimensionFourJaswalChecks.exclusions'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exclusions

/--
info: 'WantedExt.Geometry.SpherePackingDimensionFourJaswalChecks.tammes7'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tammes7

/--
info: 'WantedExt.Geometry.SpherePackingDimensionFourJaswalChecks.c2725'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms c2725

/--
info: 'WantedExt.Geometry.SpherePackingDimensionFourJaswalChecks.ordinary'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ordinary

/--
info: 'WantedExt.Geometry.SpherePackingDimensionFourJaswalChecks.captureA'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms captureA

/--
info: 'WantedExt.Geometry.SpherePackingDimensionFourJaswalChecks.c2724'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms c2724

/--
info: 'WantedExt.Geometry.SpherePackingDimensionFourJaswalChecks.c2824'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms c2824

/--
info: 'WantedExt.Geometry.SpherePackingDimensionFourJaswalChecks.c2720'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms c2720

/--
info: 'WantedExt.Geometry.SpherePackingDimensionFourJaswalChecks.c2820'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms c2820

/--
info: 'WantedExt.Geometry.SpherePackingDimensionFourJaswalChecks.c25i'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms c25i

/--
info: 'WantedExt.Geometry.SpherePackingDimensionFourJaswalChecks.scalar'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms scalar

/--
info: 'WantedExt.Geometry.SpherePackingDimensionFourJaswalChecks.cover26'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cover26

/--
info: 'WantedExt.Geometry.SpherePackingDimensionFourJaswalChecks.captureB'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms captureB

/--
info: 'WantedExt.Geometry.SpherePackingDimensionFourJaswalChecks.capB_contract'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms capB_contract

/--
info: 'WantedExt.Geometry.SpherePackingDimensionFourJaswalChecks.ladder21'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ladder21

/--
info: 'WantedExt.Geometry.SpherePackingDimensionFourJaswalChecks.ladder22'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ladder22

/--
info: 'WantedExt.Geometry.SpherePackingDimensionFourJaswalChecks.c22'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms c22

/--
info: 'WantedExt.Geometry.SpherePackingDimensionFourJaswalChecks.steps23'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms steps23

/--
info: 'WantedExt.Geometry.SpherePackingDimensionFourJaswalChecks.c2302'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms c2302

/--
info: 'WantedExt.Geometry.SpherePackingDimensionFourJaswalChecks.tammes8'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tammes8

/--
info: 'WantedExt.Geometry.SpherePackingDimensionFourJaswalChecks.boxes'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms boxes

/--
info: 'WantedExt.Geometry.SpherePackingDimensionFourJaswalChecks.cover18'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cover18

/--
info: 'WantedExt.Geometry.SpherePackingDimensionFourJaswalChecks.near'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms near

/--
info: 'WantedExt.Geometry.SpherePackingDimensionFourJaswalChecks.thirtyThree'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms thirtyThree

/--
info: 'WantedExt.Geometry.SpherePackingDimensionFourJaswalChecks.mixedA'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mixedA

/--
info: 'WantedExt.Geometry.SpherePackingDimensionFourJaswalChecks.mixedB'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mixedB

/--
info: 'WantedExt.Geometry.SpherePackingDimensionFourJaswalChecks.radial'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms radial

/--
info: 'WantedExt.Geometry.SpherePackingDimensionFourJaswalChecks.level'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms level

/--
info: 'WantedExt.Geometry.SpherePackingDimensionFourJaswalChecks.jaswalCapBContract_of_not'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms jaswalCapBContract_of_not

/--
info: 'WantedExt.Geometry.SpherePackingDimensionFourJaswalChecks.jaswalHypotheses_of_open'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms jaswalHypotheses_of_open

/--
info: 'WantedExt.Geometry.SpherePackingDimensionFourJaswalChecks.jaswalOpen_of_hypotheses'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms jaswalOpen_of_hypotheses

/--
info: 'WantedExt.Geometry.SpherePackingDimensionFourJaswalChecks.jaswalHypotheses_iff_open'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms jaswalHypotheses_iff_open

/--
info: 'WantedExt.Geometry.SpherePackingDimensionFourJaswalChecks.jaswalCapstone_iff'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms jaswalCapstone_iff

end MathlibExtTest.Geometry.SpherePackingDimensionFourJaswalChecks
