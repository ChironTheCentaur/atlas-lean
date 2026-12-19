/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.ThreePointEngine.Radial.Contraction

/-! Axiom audit of
`MathlibExt.Geometry.SpherePackingDimensionFour.ThreePointEngine.Radial.Contraction`:
every theorem uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. -/

/--
info:
'D4Packing.Radial.psi_nonneg'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Radial.psi_nonneg

/--
info:
'D4Packing.Radial.phi_mono'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Radial.phi_mono

/--
info:
'D4Packing.Radial.g_concave'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Radial.g_concave

/--
info:
'D4Packing.Radial.key_ineq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Radial.key_ineq

/--
info:
'D4Packing.Radial.ell_comm'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Radial.ell_comm

/--
info:
'D4Packing.Radial.inner_self_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Radial.inner_self_one

/--
info:
'D4Packing.Radial.inner_mem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Radial.inner_mem

/--
info:
'D4Packing.Radial.eq_of_inner_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Radial.eq_of_inner_one

/--
info:
'D4Packing.Radial.cos_bOf'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Radial.cos_bOf

/--
info:
'D4Packing.Radial.sin_bOf_sq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Radial.sin_bOf_sq

/--
info:
'D4Packing.Radial.bOf_mem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Radial.bOf_mem

/--
info:
'D4Packing.Radial.inner_c_mv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Radial.inner_c_mv

/--
info:
'D4Packing.Radial.inner_mv_mv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Radial.inner_mv_mv

/--
info:
'D4Packing.Radial.decomp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Radial.decomp

/--
info:
'D4Packing.Radial.norm_mv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Radial.norm_mv

/--
info:
'D4Packing.Radial.ell_c_mv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Radial.ell_c_mv

/--
info:
'D4Packing.Radial.ell_mv_self'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Radial.ell_mv_self

/--
info:
'D4Packing.Radial.ell_mv_mv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Radial.ell_mv_mv

/--
info:
'D4Packing.Radial.ell_eq_angle'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Radial.ell_eq_angle

/--
info:
'D4Packing.Radial.ell_triangle'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Radial.ell_triangle

/--
info:
'D4Packing.Radial.ell_self'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Radial.ell_self

/--
info:
'D4Packing.Radial.ell_pos'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Radial.ell_pos

/--
info:
'D4Packing.Radial.Ssum_succ'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Radial.Ssum_succ

/--
info:
'D4Packing.Radial.Ssum_nonneg'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Radial.Ssum_nonneg

/--
info:
'D4Packing.Radial.rho_pos'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Radial.rho_pos

/--
info:
'D4Packing.Radial.ze_nonneg'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Radial.ze_nonneg

/--
info:
'D4Packing.Radial.inv_all'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Radial.inv_all

/--
info:
'D4Packing.Radial.contraction'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Radial.contraction

/--
info:
'D4Packing.Radial.lem_contraction'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Radial.lem_contraction
