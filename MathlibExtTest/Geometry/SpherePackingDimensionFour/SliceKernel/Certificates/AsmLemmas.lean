/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.SliceKernel.Certificates.AsmLemmas

/-! Axiom audit of
`MathlibExt.Geometry.SpherePackingDimensionFour.SliceKernel.Certificates.AsmLemmas`:
every theorem uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. -/

/--
info:
'D4Packing.SlicePolynomials.tupOK_all'
does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.SlicePolynomials.tupOK_all

/--
info:
'D4Packing.SlicePolynomials.tupL_facts'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.SlicePolynomials.tupL_facts

/--
info:
'D4Packing.SlicePolynomials.sz_kap'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.SlicePolynomials.sz_kap

/--
info:
'D4Packing.SlicePolynomials.psi_ne_sz'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.SlicePolynomials.psi_ne_sz

/--
info:
'D4Packing.SlicePolynomials.hermRe_zero_left''
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.SlicePolynomials.hermRe_zero_left'

/--
info:
'D4Packing.SlicePolynomials.hermRe_zero_right'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.SlicePolynomials.hermRe_zero_right

/--
info:
'D4Packing.SlicePolynomials.Z_ne_sz_left'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.SlicePolynomials.Z_ne_sz_left

/--
info:
'D4Packing.SlicePolynomials.Z_ne_sz_right'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.SlicePolynomials.Z_ne_sz_right

/--
info:
'D4Packing.SlicePolynomials.psi_nonempty'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.SlicePolynomials.psi_nonempty

/--
info:
'D4Packing.SlicePolynomials.colA_kap'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.SlicePolynomials.colA_kap

/--
info:
'D4Packing.SlicePolynomials.colB_kap'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.SlicePolynomials.colB_kap

/--
info:
'D4Packing.SlicePolynomials.jp_kap'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.SlicePolynomials.jp_kap

/--
info:
'D4Packing.SlicePolynomials.kap_ne_empty'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.SlicePolynomials.kap_ne_empty

/--
info:
'D4Packing.SlicePolynomials.hermRe_smul_left'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.SlicePolynomials.hermRe_smul_left

/--
info:
'D4Packing.SlicePolynomials.hermRe_smul_right'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.SlicePolynomials.hermRe_smul_right

/--
info:
'D4Packing.SlicePolynomials.Z_nonempty'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.SlicePolynomials.Z_nonempty

/--
info:
'D4Packing.SlicePolynomials.al_smul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.SlicePolynomials.al_smul

/--
info:
'D4Packing.SlicePolynomials.be_smul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.SlicePolynomials.be_smul

/--
info:
'D4Packing.SlicePolynomials.T1_smul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.SlicePolynomials.T1_smul

/--
info:
'D4Packing.SlicePolynomials.T2_smul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.SlicePolynomials.T2_smul

/--
info:
'D4Packing.SlicePolynomials.gen_smul_left'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.SlicePolynomials.gen_smul_left

/--
info:
'D4Packing.SlicePolynomials.kapPt_smul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.SlicePolynomials.kapPt_smul

/--
info:
'D4Packing.SlicePolynomials.Zfr_smul1'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.SlicePolynomials.Zfr_smul1

/--
info:
'D4Packing.SlicePolynomials.Zfr_smul3'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.SlicePolynomials.Zfr_smul3

/--
info:
'D4Packing.SlicePolynomials.dot_add_left'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.SlicePolynomials.dot_add_left

/--
info:
'D4Packing.SlicePolynomials.dot_sub_left'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.SlicePolynomials.dot_sub_left

/--
info:
'D4Packing.SlicePolynomials.dot_add_right'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.SlicePolynomials.dot_add_right

/--
info:
'D4Packing.SlicePolynomials.dot_sub_right'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.SlicePolynomials.dot_sub_right

/--
info:
'D4Packing.SlicePolynomials.sigU_pts'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.SlicePolynomials.sigU_pts

/--
info:
'D4Packing.SlicePolynomials.piU_pts'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.SlicePolynomials.piU_pts

/--
info:
'D4Packing.SlicePolynomials.swapU_pts'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.SlicePolynomials.swapU_pts
