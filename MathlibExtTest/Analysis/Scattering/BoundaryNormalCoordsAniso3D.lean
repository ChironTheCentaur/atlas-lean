/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.BoundaryNormalCoordsAniso3D

open MathlibExt.Analysis.Scattering.BoundaryNormalCoordsAniso3D

/--
info: 'MathlibExt.Analysis.Scattering.BoundaryNormalCoordsAniso3D.sqrt_det_adjugate3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sqrt_det_adjugate3

/--
info: 'MathlibExt.Analysis.Scattering.BoundaryNormalCoordsAniso3D.sqrt_det_smul_inv_adjugate3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sqrt_det_smul_inv_adjugate3

/--
info: 'MathlibExt.Analysis.Scattering.BoundaryNormalCoordsAniso3D.adjugate_col_two_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms adjugate_col_two_iff

/--
info: 'MathlibExt.Analysis.Scattering.BoundaryNormalCoordsAniso3D.isOrderNBdryNormalGauge_zero_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isOrderNBdryNormalGauge_zero_iff

/--
info: 'MathlibExt.Analysis.Scattering.BoundaryNormalCoordsAniso3D.bdryNormal_cond_ne_one_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bdryNormal_cond_ne_one_witness

/--
info: 'MathlibExt.Analysis.Scattering.BoundaryNormalCoordsAniso3D.exists_bdryNormal_diffeo_cond_3D_H1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_bdryNormal_diffeo_cond_3D_H1

/--
info: 'MathlibExt.Analysis.Scattering.BoundaryNormalCoordsAniso3D.exists_unitNormalCond_diffeo_3D_H1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_unitNormalCond_diffeo_3D_H1
