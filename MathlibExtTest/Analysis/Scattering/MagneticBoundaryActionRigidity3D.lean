/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.MagneticBoundaryActionRigidity3D

/-!
# Axiom checks for `MathlibExt.Analysis.Scattering.MagneticBoundaryActionRigidity3D`
-/

/-- info: 'MathlibExt.Analysis.Scattering.MagneticBoundaryActionRigidity3D.magBoundaryAction_gauge_invariance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MagneticBoundaryActionRigidity3D.magBoundaryAction_gauge_invariance

/-- info: 'MathlibExt.Analysis.Scattering.MagneticBoundaryActionRigidity3D.magBoundaryAction_explicit_nonuniqueness_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MagneticBoundaryActionRigidity3D.magBoundaryAction_explicit_nonuniqueness_3D

/-- info: 'MathlibExt.Analysis.Scattering.MagneticBoundaryActionRigidity3D.magGeodesic2D_euler_lagrange_total_deriv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MagneticBoundaryActionRigidity3D.magGeodesic2D_euler_lagrange_total_deriv

/-- info: 'MathlibExt.Analysis.Scattering.MagneticBoundaryActionRigidity3D.magCurveAction2D_first_variation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MagneticBoundaryActionRigidity3D.magCurveAction2D_first_variation

/-- info: 'MathlibExt.Analysis.Scattering.MagneticBoundaryActionRigidity3D.magBoundaryAction_deformation_rigidity_2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MagneticBoundaryActionRigidity3D.magBoundaryAction_deformation_rigidity_2D

/-- info: 'MathlibExt.Analysis.Scattering.MagneticBoundaryActionRigidity3D.magBoundaryAction_deformation_rigidity_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MagneticBoundaryActionRigidity3D.magBoundaryAction_deformation_rigidity_3D

/-- info: 'MathlibExt.Analysis.Scattering.MagneticBoundaryActionRigidity3D.curvedMagPot_curl_eq_magDecayField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MagneticBoundaryActionRigidity3D.curvedMagPot_curl_eq_magDecayField

/-- info: 'MathlibExt.Analysis.Scattering.MagneticBoundaryActionRigidity3D.concrete_curved_mag_action_rigidity_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MagneticBoundaryActionRigidity3D.concrete_curved_mag_action_rigidity_witness
