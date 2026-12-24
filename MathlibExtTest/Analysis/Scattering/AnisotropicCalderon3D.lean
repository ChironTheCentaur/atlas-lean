/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.AnisotropicCalderon3D

/-!
# Tests and axiom guards for `AnisotropicCalderon3D` (AH25)

Verifies that every headline theorem in `AnisotropicCalderon3D` depends strictly on the standard
axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D

#check @anisotropic_calderon_3D_capstone

/--
info: 'MathlibExt.Analysis.Scattering.AnisotropicCalderon3D.divAnisoOpND_scalar_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms divAnisoOpND_scalar_eq

/--
info: 'MathlibExt.Analysis.Scattering.AnisotropicCalderon3D.box_aniso_greens_first_identity_ND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms box_aniso_greens_first_identity_ND

/--
info: 'MathlibExt.Analysis.Scattering.AnisotropicCalderon3D.box_aniso_alessandrini_identity_ND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms box_aniso_alessandrini_identity_ND

/--
info: 'MathlibExt.Analysis.Scattering.AnisotropicCalderon3D.tartar_pointwise_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tartar_pointwise_identity

/--
info: 'MathlibExt.Analysis.Scattering.AnisotropicCalderon3D.tartar_gauge_invariance_ND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tartar_gauge_invariance_ND

/--
info: 'MathlibExt.Analysis.Scattering.AnisotropicCalderon3D.tartar_explicit_nonuniqueness_witness_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tartar_explicit_nonuniqueness_witness_3D

/--
info: 'MathlibExt.Analysis.Scattering.AnisotropicCalderon3D.aniso_conformal_const_pullback_density' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms aniso_conformal_const_pullback_density

/--
info: 'MathlibExt.Analysis.Scattering.AnisotropicCalderon3D.aniso_conformal_const_uniqueness_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms aniso_conformal_const_uniqueness_3D

/--
info: 'MathlibExt.Analysis.Scattering.AnisotropicCalderon3D.aniso_conformal_const_log_stability_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms aniso_conformal_const_log_stability_3D

/--
info: 'MathlibExt.Analysis.Scattering.AnisotropicCalderon3D.dksu_product_liouville_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dksu_product_liouville_eq

/--
info: 'MathlibExt.Analysis.Scattering.AnisotropicCalderon3D.dksu_carleman_weight_cancel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dksu_carleman_weight_cancel

/--
info: 'MathlibExt.Analysis.Scattering.AnisotropicCalderon3D.dksu_product_conformal_uniqueness_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dksu_product_conformal_uniqueness_3D

/--
info: 'MathlibExt.Analysis.Scattering.AnisotropicCalderon3D.aniso_linearized_gauge_kernel_ND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms aniso_linearized_gauge_kernel_ND

/--
info: 'MathlibExt.Analysis.Scattering.AnisotropicCalderon3D.aniso_linearized_conformal_opt_log_stability_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms aniso_linearized_conformal_opt_log_stability_3D

/--
info: 'MathlibExt.Analysis.Scattering.AnisotropicCalderon3D.anisotropic_calderon_3D_capstone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms anisotropic_calderon_3D_capstone
