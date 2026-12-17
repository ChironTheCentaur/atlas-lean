/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.FastLevel

/-!
# Chunked level test: axiom guards

Every theorem of `RoundingSearch.FastLevel` depends on the standard axioms only. The kernel runs
of the `c18` search with these tests are the modules of `RoundingSearch.C18`.
-/

@[expose] public section

namespace MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.FastLevel

open MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch
open MathlibExt.LinearAlgebra.Matrix.SymmetricEliminationInertia

/-! ## Axiom guards -/

/--
info: 'MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.processCandsG_sound'
depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms processCandsG_sound

/--
info: 'MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.runStagesG_sound'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms runStagesG_sound

/--
info: 'MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.lookupU_mem'
depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lookupU_mem

/--
info: 'MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.parentGood_of_parentFast'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms parentGood_of_parentFast

/--
info: 'MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.parentGood_of_allPairs'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms parentGood_of_allPairs

/--
info: 'MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.rawPhiGt_of_discOK'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rawPhiGt_of_discOK

/--
info: 'MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.pieceGood_of_pieceFast'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pieceGood_of_pieceFast

/--
info: 'MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.parentGood_of_split'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms parentGood_of_split

/--
info: 'MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.forall_take_one'
depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms forall_take_one

/--
info: 'MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.lagGood_of_matFast'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lagGood_of_matFast

/--
info: 'MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.lagGood_nil'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lagGood_nil

/--
info: 'MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.lagGood_append'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lagGood_append

/--
info: 'MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.lagGood_cons'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lagGood_cons

/--
info: 'MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.lagGood_flatten'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lagGood_flatten

/--
info: 'MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.lagGood_piece'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lagGood_piece

/--
info: 'MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.lagGood_drop_length'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lagGood_drop_length

/--
info: 'MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.lagGood_of_drop_zero'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lagGood_of_drop_zero

/--
info: 'MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.forall_aliveB_append'
depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms forall_aliveB_append

/--
info: 'MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.forall_slice_split'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms forall_slice_split

/--
info: 'MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.forall_of_slice'
depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms forall_of_slice

/--
info: 'MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.coverCheck_of_good'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms coverCheck_of_good

end MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.FastLevel
