/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.VectorMaxwellScattering3D

/-!
# Tests and axiom guards for `VectorMaxwellScattering3D` (AH14)
-/

@[expose] public section

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.VectorMaxwellScattering3D

/--
info: 'MathlibExt.Analysis.Scattering.VectorMaxwellScattering3D.cross3_bac_cab' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cross3_bac_cab

/--
info: 'MathlibExt.Analysis.Scattering.VectorMaxwellScattering3D.partDeriv3_comm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms partDeriv3_comm

/--
info: 'MathlibExt.Analysis.Scattering.VectorMaxwellScattering3D.div3_curl3_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms div3_curl3_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.VectorMaxwellScattering3D.curl3_grad3_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms curl3_grad3_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.VectorMaxwellScattering3D.curl3_curl3_eq_grad3_div3_sub_laplacian' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms curl3_curl3_eq_grad3_div3_sub_laplacian

/--
info: 'MathlibExt.Analysis.Scattering.VectorMaxwellScattering3D.maxwell_implies_vectorHelmholtz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms maxwell_implies_vectorHelmholtz

/--
info: 'MathlibExt.Analysis.Scattering.VectorMaxwellScattering3D.emFarField_silverMuller' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms emFarField_silverMuller

/--
info: 'MathlibExt.Analysis.Scattering.VectorMaxwellScattering3D.emFarField_lorentz_reciprocity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms emFarField_lorentz_reciprocity

/--
info: 'MathlibExt.Analysis.Scattering.VectorMaxwellScattering3D.exists_shared_unit_transverse_pol' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_shared_unit_transverse_pol

/--
info: 'MathlibExt.Analysis.Scattering.VectorMaxwellScattering3D.dualPolCombine_emFarFieldE' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dualPolCombine_emFarFieldE

/--
info: 'MathlibExt.Analysis.Scattering.VectorMaxwellScattering3D.norm_dualPolCombine_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_dualPolCombine_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.VectorMaxwellScattering3D.maxwell_farField_uniqueness_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms maxwell_farField_uniqueness_3D

/--
info: 'MathlibExt.Analysis.Scattering.VectorMaxwellScattering3D.maxwell_full_aperture_elem_log_stability_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms maxwell_full_aperture_elem_log_stability_3D

/--
info: 'MathlibExt.Analysis.Scattering.VectorMaxwellScattering3D.maxwell_schur_born_sobolev_stability_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms maxwell_schur_born_sobolev_stability_3D

/--
info: 'MathlibExt.Analysis.Scattering.VectorMaxwellScattering3D.maxwell_orthCaps_inscribed_ball_stability_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms maxwell_orthCaps_inscribed_ball_stability_3D

/--
info: 'MathlibExt.Analysis.Scattering.VectorMaxwellScattering3D.maxwell_microwave_3GHz_wavelength_benchmark' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms maxwell_microwave_3GHz_wavelength_benchmark

/--
info: 'MathlibExt.Analysis.Scattering.VectorMaxwellScattering3D.vector_maxwell_scattering_3D_capstone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms vector_maxwell_scattering_3D_capstone
