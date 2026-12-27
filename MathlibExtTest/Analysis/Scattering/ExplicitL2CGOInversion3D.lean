/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ExplicitL2CGOInversion3D

/-!
# Axiom-Guard Tests for `ExplicitL2CGOInversion3D` (AH8)

Verifies that every headline theorem in `MathlibExt.Analysis.Scattering.ExplicitL2CGOInversion3D`
depends strictly on the standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitL2CGOInversion3D.tsum_latticeWeight_inv_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms
  MathlibExt.Analysis.Scattering.ExplicitL2CGOInversion3D.tsum_latticeWeight_inv_le

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitL2CGOInversion3D.tsum_latticeWeight_rpow_neg_two_thirds_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms
  MathlibExt.Analysis.Scattering.ExplicitL2CGOInversion3D.tsum_latticeWeight_rpow_neg_two_thirds_le

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitL2CGOInversion3D.tsum_sq_norm_inv_faddeevEigG_le_elem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms
  MathlibExt.Analysis.Scattering.ExplicitL2CGOInversion3D.tsum_sq_norm_inv_faddeevEigG_le_elem

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitL2CGOInversion3D.l2Norm_torusContrastL2_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms
  MathlibExt.Analysis.Scattering.ExplicitL2CGOInversion3D.l2Norm_torusContrastL2_le

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitL2CGOInversion3D.l2Norm_torusTail_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms
  MathlibExt.Analysis.Scattering.ExplicitL2CGOInversion3D.l2Norm_torusTail_le

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitL2CGOInversion3D.norm_cgoRemainderL2_le_elem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms
  MathlibExt.Analysis.Scattering.ExplicitL2CGOInversion3D.norm_cgoRemainderL2_le_elem

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitL2CGOInversion3D.norm_cgoScatteringTransformL2_sub_fourier_le_elem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms
  MathlibExt.Analysis.Scattering.ExplicitL2CGOInversion3D.norm_cgoScatteringTransformL2_sub_fourier_le_elem

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitL2CGOInversion3D.norm_cgoScatteringTransformL2_sub_fourier_le_elem_Lp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms
  MathlibExt.Analysis.Scattering.ExplicitL2CGOInversion3D.norm_cgoScatteringTransformL2_sub_fourier_le_elem_Lp

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitL2CGOInversion3D.norm_cgoScatteringTransformL2_sub_fourier_le_elem_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms
  MathlibExt.Analysis.Scattering.ExplicitL2CGOInversion3D.norm_cgoScatteringTransformL2_sub_fourier_le_elem_bounded

/--
info: 'MathlibExt.Analysis.Scattering.ExplicitL2CGOInversion3D.explicit_L2_cgo_inversion_3D_capstone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms
  MathlibExt.Analysis.Scattering.ExplicitL2CGOInversion3D.explicit_L2_cgo_inversion_3D_capstone
