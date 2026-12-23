/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.OrbitRem

@[expose] public section

/-!
# Tests for `Capture.OrbitRem`

Axiom audit of `MathlibExt.Geometry.SpherePackingDimensionFour.Capture.OrbitRem`: each proved
declaration uses only (a subset of) `propext`, `Classical.choice` and `Quot.sound`.
-/

/--
info:
'D4Packing.Capture.Files.rem_of_identity'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.rem_of_identity

/--
info:
'D4Packing.Capture.Files.fsum_accG'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.fsum_accG

/--
info:
'D4Packing.Capture.Files.fsum_accT'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.fsum_accT

/--
info:
'D4Packing.Capture.Files.final_cancel'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.final_cancel

/--
info:
'D4Packing.Capture.Files.orbE_route'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.orbE_route

/--
info:
'D4Packing.Capture.Files.orbE_dead'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.orbE_dead

/--
info:
'D4Packing.Capture.Files.evPK_capP'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.evPK_capP

/--
info:
'D4Packing.Capture.Files.evPK_cbP'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.evPK_cbP

/--
info:
'D4Packing.Capture.Files.vP_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.vP_zero

/--
info:
'D4Packing.Capture.Files.sP_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.sP_zero

/--
info:
'D4Packing.Capture.Files.gsq_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.gsq_eq

/--
info:
'D4Packing.Capture.Files.evalRho_rhoOf'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.evalRho_rhoOf

/--
info:
'D4Packing.Capture.Files.rhoOf_l1'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.rhoOf_l1

/--
info:
'D4Packing.Capture.Files.rhoOf_deg'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.rhoOf_deg

/--
info:
'D4Packing.Capture.Files.mulP_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.mulP_zero

/--
info:
'D4Packing.Capture.Files.evPK_rawG'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.evPK_rawG

/--
info:
'D4Packing.Capture.Files.AT.get_upd'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.AT.get_upd

/--
info:
'D4Packing.Capture.Files.sum_evPK_famW'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.sum_evPK_famW

/--
info:
'D4Packing.Capture.Files.finW_spec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.finW_spec

/--
info:
'D4Packing.Capture.Files.phiOrb_orbW'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.phiOrb_orbW

/--
info:
'D4Packing.Capture.Files.identity_of_kernel'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.identity_of_kernel

/--
info:
'D4Packing.Capture.Files.rem_of_kernel'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.rem_of_kernel

/--
info:
'D4Packing.Capture.Files.RowD.PhiB_OD'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.RowD.PhiB_OD

/--
info:
'D4Packing.Capture.Files.RowD.checkB_row'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.RowD.checkB_row

/--
info:
'D4Packing.Capture.Files.RowD.grpV_nuG'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.RowD.grpV_nuG

/--
info:
'D4Packing.Capture.Files.evK_c96'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.evK_c96

/--
info:
'D4Packing.Capture.Files.evPK_padP'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.evPK_padP

/--
info:
'D4Packing.Capture.Files.accT_segs'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.accT_segs

/--
info:
'D4Packing.Capture.Files.identity_of_segs'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.identity_of_segs

/--
info:
'D4Packing.Capture.Files.evPK_flatG'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.evPK_flatG

/--
info:
'D4Packing.Capture.Files.AT.eqb_eq'
depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.AT.eqb_eq

/--
info:
'D4Packing.Capture.Files.accT_append'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.accT_append

/--
info:
'D4Packing.Capture.Files.acc2_G2OK'
depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.acc2_G2OK

/--
info:
'D4Packing.Capture.Files.acc2_append'
depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.acc2_append

/--
info:
'D4Packing.Capture.Files.padP_rawG_split'
depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.padP_rawG_split

/--
info:
'D4Packing.Capture.Files.sum_grpV_split'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.sum_grpV_split

/--
info:
'D4Packing.Capture.Files.flatG_append'
depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Capture.Files.flatG_append
