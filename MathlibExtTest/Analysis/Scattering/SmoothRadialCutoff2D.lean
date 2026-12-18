/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.SmoothRadialCutoff2D

/-!
# Explicit `C^∞` radial shell cutoff in `ℝ²`: axiom checks
-/

/--
info: 'MathlibExt.Analysis.Scattering.SmoothRadialCutoff2D.abs_deriv_expNegInvGlue_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SmoothRadialCutoff2D.abs_deriv_expNegInvGlue_le

/--
info: 'MathlibExt.Analysis.Scattering.SmoothRadialCutoff2D.abs_deriv_deriv_expNegInvGlue_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SmoothRadialCutoff2D.abs_deriv_deriv_expNegInvGlue_le

/--
info: 'MathlibExt.Analysis.Scattering.SmoothRadialCutoff2D.abs_deriv_smoothTransition_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SmoothRadialCutoff2D.abs_deriv_smoothTransition_le

/--
info: 'MathlibExt.Analysis.Scattering.SmoothRadialCutoff2D.abs_deriv_deriv_smoothTransition_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SmoothRadialCutoff2D.abs_deriv_deriv_smoothTransition_le

/--
info: 'MathlibExt.Analysis.Scattering.SmoothRadialCutoff2D.contDiff_elemShellCutoff2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SmoothRadialCutoff2D.contDiff_elemShellCutoff2D

/--
info: 'MathlibExt.Analysis.Scattering.SmoothRadialCutoff2D.elemShellCutoff2D_eq_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SmoothRadialCutoff2D.elemShellCutoff2D_eq_one

/--
info: 'MathlibExt.Analysis.Scattering.SmoothRadialCutoff2D.elemShellCutoff2D_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SmoothRadialCutoff2D.elemShellCutoff2D_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.SmoothRadialCutoff2D.norm_elemShellCutoff2D_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SmoothRadialCutoff2D.norm_elemShellCutoff2D_le

/--
info: 'MathlibExt.Analysis.Scattering.SmoothRadialCutoff2D.hasCompactSupport_elemShellCutoff2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SmoothRadialCutoff2D.hasCompactSupport_elemShellCutoff2D

/--
info: 'MathlibExt.Analysis.Scattering.SmoothRadialCutoff2D.norm_fderiv_elemShellCutoff2D_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SmoothRadialCutoff2D.norm_fderiv_elemShellCutoff2D_le

/--
info: 'MathlibExt.Analysis.Scattering.SmoothRadialCutoff2D.laplacian_elemShellCutoff2D_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SmoothRadialCutoff2D.laplacian_elemShellCutoff2D_eq

/--
info: 'MathlibExt.Analysis.Scattering.SmoothRadialCutoff2D.norm_laplacian_elemShellCutoff2D_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SmoothRadialCutoff2D.norm_laplacian_elemShellCutoff2D_le
