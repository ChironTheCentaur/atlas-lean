/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.BoundaryRigidity3D

/-!
# Tests and axiom guards for `BoundaryRigidity3D` (AH27)

Verifies that every headline theorem in `BoundaryRigidity3D` depends strictly on the standard
axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.BoundaryRigidity3D

#check @boundary_rigidity_3D_capstone

/--
info: 'MathlibExt.Analysis.Scattering.BoundaryRigidity3D.boundary_rigidity_isometry_gauge_invariance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms boundary_rigidity_isometry_gauge_invariance

/--
info: 'MathlibExt.Analysis.Scattering.BoundaryRigidity3D.boundary_rigidity_explicit_nonuniqueness_witness_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms boundary_rigidity_explicit_nonuniqueness_witness_3D

/--
info: 'MathlibExt.Analysis.Scattering.BoundaryRigidity3D.fourier_scalarRayTransform_eq_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_scalarRayTransform_eq_3D

/--
info: 'MathlibExt.Analysis.Scattering.BoundaryRigidity3D.fourier_rayTransform2_eq_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_rayTransform2_eq_3D

/--
info: 'MathlibExt.Analysis.Scattering.BoundaryRigidity3D.rayTransform2_symGrad_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rayTransform2_symGrad_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.BoundaryRigidity3D.solenoidal_tensor_frobenius_bound_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms solenoidal_tensor_frobenius_bound_3D

/--
info: 'MathlibExt.Analysis.Scattering.BoundaryRigidity3D.rayTransform2_solenoidal_injective_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rayTransform2_solenoidal_injective_3D

/--
info: 'MathlibExt.Analysis.Scattering.BoundaryRigidity3D.rayTransform2_solenoidal_L2_stability_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rayTransform2_solenoidal_L2_stability_3D

/--
info: 'MathlibExt.Analysis.Scattering.BoundaryRigidity3D.abel_beta_kernel_eq_pi' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abel_beta_kernel_eq_pi

/--
info: 'MathlibExt.Analysis.Scattering.BoundaryRigidity3D.herglotz_abel_inversion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms herglotz_abel_inversion

/--
info: 'MathlibExt.Analysis.Scattering.BoundaryRigidity3D.herglotz_radial_uniqueness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms herglotz_radial_uniqueness

/--
info: 'MathlibExt.Analysis.Scattering.BoundaryRigidity3D.herglotz_radial_log_profile_uniqueness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms herglotz_radial_log_profile_uniqueness

/--
info: 'MathlibExt.Analysis.Scattering.BoundaryRigidity3D.scalarRayTransform_L2_isometry_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms scalarRayTransform_L2_isometry_3D

/--
info: 'MathlibExt.Analysis.Scattering.BoundaryRigidity3D.scalarRayTransform_injective_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms scalarRayTransform_injective_3D

/--
info: 'MathlibExt.Analysis.Scattering.BoundaryRigidity3D.conformal_chord_length_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conformal_chord_length_eq

/--
info: 'MathlibExt.Analysis.Scattering.BoundaryRigidity3D.conformal_volume_defect_box_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conformal_volume_defect_box_3D

/--
info: 'MathlibExt.Analysis.Scattering.BoundaryRigidity3D.conformal_volume_rigidity_box_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conformal_volume_rigidity_box_3D

/--
info: 'MathlibExt.Analysis.Scattering.BoundaryRigidity3D.abs_sqrt_one_add_sub_lin_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_sqrt_one_add_sub_lin_le

/--
info: 'MathlibExt.Analysis.Scattering.BoundaryRigidity3D.nonlinear_chord_len_linearization_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonlinear_chord_len_linearization_3D

/--
info: 'MathlibExt.Analysis.Scattering.BoundaryRigidity3D.nonlinear_to_linear_rayTransform2_bridge_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonlinear_to_linear_rayTransform2_bridge_3D

/--
info: 'MathlibExt.Analysis.Scattering.BoundaryRigidity3D.boundary_rigidity_3D_capstone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms boundary_rigidity_3D_capstone
