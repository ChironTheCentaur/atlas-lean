/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawTwoSepRep
public import Mathlib

/-!
# Tests for `Scaling.LawTwoSepRep`

Axiom audit of every declaration (standard axioms only).
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawTwoSepRep

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.glue' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.glue

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.fstHalf_glue' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.fstHalf_glue

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.sndHalf_glue' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.sndHalf_glue

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.half_ext' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.half_ext

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.torusChar_neg_eq_offsetChar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.torusChar_neg_eq_offsetChar

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.torusChar_neg_append' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.torusChar_neg_append

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.blkL' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.blkL

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.blkR' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.blkR

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.outL' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.outL

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.outR' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.outR

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.quad' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.quad

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.quad_blkL' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.quad_blkL

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.quad_blkR' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.quad_blkR

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.quad_outL' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.quad_outL

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.quad_outR' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.quad_outR

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.slot_cases' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.slot_cases

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.slot_ext' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.slot_ext

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.prod_quad' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.prod_quad

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.fstHalf_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.fstHalf_add

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.sndHalf_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.sndHalf_add

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.fstHalf_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.fstHalf_smul

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.sndHalf_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.sndHalf_smul

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.pairPos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.pairPos

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.fstHalf_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.fstHalf_pos

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.sndHalf_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.sndHalf_pos

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.fstHalf_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.fstHalf_sub

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.sndHalf_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.sndHalf_sub

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.pairPos_D' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.pairPos_D

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.move_blkL' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.move_blkL

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.move_blkR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.move_blkR

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.move_outL' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.move_outL

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.move_outR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.move_outR

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.confFn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.confFn

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.sepConf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.sepConf

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.sepConf_diag' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.sepConf_diag

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.integral_four' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.integral_four

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.EdgeTests' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.EdgeTests

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.offL' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.offL

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.offR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.offR

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.pairAmp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.pairAmp

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.ClusterSep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.ClusterSep

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.pairKer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.pairKer

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.pairing_eq_integral_pairKer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.pairing_eq_integral_pairKer

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.pairKer_diag' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.pairKer_diag

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawTwoSepRep
