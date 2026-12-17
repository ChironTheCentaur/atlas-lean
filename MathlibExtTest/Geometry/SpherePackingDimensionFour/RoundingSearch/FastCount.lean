/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.FastCount

/-!
# Integer chain counts: axiom guards

Every theorem of `RoundingSearch.FastCount` depends on the standard axioms only.
-/

@[expose] public section

namespace MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.FastCount

open MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch
open MathlibExt.LinearAlgebra.Matrix.SymmetricEliminationInertia

/-! ## Axiom guards -/

/--
info: 'MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.mulL_eq'
depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms mulL_eq

/--
info: 'MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.vget_vadd'
depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms vget_vadd

/--
info: 'MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.vget_vscale'
depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms vget_vscale

/--
info: 'MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.vget_comb'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms vget_comb

/--
info: 'MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.dot_eq'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dot_eq

/--
info: 'MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.ipos_iff'
depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms ipos_iff

/--
info: 'MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.izero_iff'
depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms izero_iff

/--
info: 'MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.countPos_snoc'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms countPos_snoc

/--
info: 'MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.vget_eq_zero'
depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms vget_eq_zero

/--
info: 'MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.sum_range_vget'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sum_range_vget

/--
info: 'MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.dot_comb_eq'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dot_comb_eq

/--
info: 'MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.ldlPivots_of_borderCount'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ldlPivots_of_borderCount

/--
info: 'MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.vget_rowF'
depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms vget_rowF

/--
info: 'MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.length_rowF'
depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms length_rowF

/--
info: 'MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.bord_identity'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bord_identity

/--
info: 'MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.exRow_sound'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exRow_sound

/--
info: 'MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.exRows_sound'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exRows_sound

/--
info: 'MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.leadBlock_fmat'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms leadBlock_fmat

/--
info: 'MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.cinv_zero'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cinv_zero

/--
info: 'MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.length_vscale'
depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms length_vscale

/--
info: 'MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.vget_append_left'
depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms vget_append_left

/--
info: 'MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.vget_append_right_zero'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms vget_append_right_zero

/--
info: 'MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.vget_padZ'
depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms vget_padZ

/--
info: 'MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.length_padZ'
depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms length_padZ

/--
info: 'MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.bordStep_sound'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bordStep_sound

/--
info: 'MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.chainStep_sound'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms chainStep_sound

/--
info: 'MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.chainFrom_sound'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms chainFrom_sound

/--
info: 'MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.chain_sound'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms chain_sound

/--
info: 'MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.extZ_symm'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms extZ_symm

/--
info: 'MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.countAbove_of_borderCount'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms countAbove_of_borderCount

/--
info: 'MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.lookEnd_mem'
depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms lookEnd_mem

/--
info: 'MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.endsOK_mem'
depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms endsOK_mem

/--
info: 'MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.lookEnd_none'
depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lookEnd_none

/--
info: 'MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.rawTerm_loF_hiF'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rawTerm_loF_hiF

/--
info: 'MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.sum_termOf'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sum_termOf

/--
info: 'MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.rawLow_loF_hiF'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rawLow_loF_hiF

/--
info: 'MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.eigEncl_of_ends'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eigEncl_of_ends

/--
info: 'MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.rawPhiGt_of_ends'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rawPhiGt_of_ends

/--
info: 'MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.ent_symm'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ent_symm

/--
info: 'MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.blockZ_extZ_symm'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms blockZ_extZ_symm

/--
info: 'MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.endCert_of_endChk'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms endCert_of_endChk

/--
info: 'MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.rawPhiGt_of_discFast'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rawPhiGt_of_discFast

/--
info: 'MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.countAbove_of_cinv'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms countAbove_of_cinv

/--
info: 'MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.lagGt_of_lagFast'
depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lagGt_of_lagFast

end MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.FastCount
