/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.VectorMaxwellInhomogeneous3D

/-!
# Tests and axiom guards for `VectorMaxwellInhomogeneous3D` (AH17)

Verifies that every headline theorem in `VectorMaxwellInhomogeneous3D` depends strictly on
the standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.VectorMaxwellInhomogeneous3D

/--
info: 'MathlibExt.Analysis.Scattering.VectorMaxwellInhomogeneous3D.div3_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms div3_smul

/--
info: 'MathlibExt.Analysis.Scattering.VectorMaxwellInhomogeneous3D.curl3_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms curl3_smul

/--
info: 'MathlibExt.Analysis.Scattering.VectorMaxwellInhomogeneous3D.div3_cross3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms div3_cross3

/--
info: 'MathlibExt.Analysis.Scattering.VectorMaxwellInhomogeneous3D.inhom_maxwell_div_E_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inhom_maxwell_div_E_eq

/--
info: 'MathlibExt.Analysis.Scattering.VectorMaxwellInhomogeneous3D.inhom_maxwell_vectorHelmholtz_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inhom_maxwell_vectorHelmholtz_3D

/--
info: 'MathlibExt.Analysis.Scattering.VectorMaxwellInhomogeneous3D.box_divergence_theorem_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms box_divergence_theorem_3D

/--
info: 'MathlibExt.Analysis.Scattering.VectorMaxwellInhomogeneous3D.maxwell_poynting_div_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms maxwell_poynting_div_identity

/--
info: 'MathlibExt.Analysis.Scattering.VectorMaxwellInhomogeneous3D.box_maxwell_alessandrini_identity_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms box_maxwell_alessandrini_identity_3D

/--
info: 'MathlibExt.Analysis.Scattering.VectorMaxwellInhomogeneous3D.box_maxwell_lorentz_reciprocity_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms box_maxwell_lorentz_reciprocity_3D

/--
info: 'MathlibExt.Analysis.Scattering.VectorMaxwellInhomogeneous3D.kerker_backscatter_vanishing_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kerker_backscatter_vanishing_3D

/--
info: 'MathlibExt.Analysis.Scattering.VectorMaxwellInhomogeneous3D.kerker_forward_vanishing_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kerker_forward_vanishing_3D

/--
info: 'MathlibExt.Analysis.Scattering.VectorMaxwellInhomogeneous3D.teSignal_bornMaxwellFarFieldE' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms teSignal_bornMaxwellFarFieldE

/--
info: 'MathlibExt.Analysis.Scattering.VectorMaxwellInhomogeneous3D.tmSignal_bornMaxwellFarFieldE' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tmSignal_bornMaxwellFarFieldE

/--
info: 'MathlibExt.Analysis.Scattering.VectorMaxwellInhomogeneous3D.extractEpsFourier_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms extractEpsFourier_exact

/--
info: 'MathlibExt.Analysis.Scattering.VectorMaxwellInhomogeneous3D.extractMuFourier_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms extractMuFourier_exact

/--
info: 'MathlibExt.Analysis.Scattering.VectorMaxwellInhomogeneous3D.norm_extractEpsFourier_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_extractEpsFourier_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.VectorMaxwellInhomogeneous3D.norm_extractMuFourier_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_extractMuFourier_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.VectorMaxwellInhomogeneous3D.joint_epsMu_orthCaps_born_stability_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms joint_epsMu_orthCaps_born_stability_3D

/--
info: 'MathlibExt.Analysis.Scattering.VectorMaxwellInhomogeneous3D.joint_epsMu_fullAperture_born_sobolev_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms joint_epsMu_fullAperture_born_sobolev_3D

/--
info: 'MathlibExt.Analysis.Scattering.VectorMaxwellInhomogeneous3D.vector_maxwell_inhomogeneous_3D_capstone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms vector_maxwell_inhomogeneous_3D_capstone
