/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.SmoothRadialCutoff3D

/-!
# Explicit `C^∞` radial shell cutoff in `ℝ³`: axiom checks
-/

/--
info: 'MathlibExt.Analysis.Scattering.SmoothRadialCutoff3D.radialDelta3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SmoothRadialCutoff3D.radialDelta3D

/--
info: 'MathlibExt.Analysis.Scattering.SmoothRadialCutoff3D.radialDelta3D_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SmoothRadialCutoff3D.radialDelta3D_pos

/--
info: 'MathlibExt.Analysis.Scattering.SmoothRadialCutoff3D.radialDelta3D_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SmoothRadialCutoff3D.radialDelta3D_eq

/--
info: 'MathlibExt.Analysis.Scattering.SmoothRadialCutoff3D.radialPoly3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SmoothRadialCutoff3D.radialPoly3D

/--
info: 'MathlibExt.Analysis.Scattering.SmoothRadialCutoff3D.norm_sq_eq_sum_coords3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SmoothRadialCutoff3D.norm_sq_eq_sum_coords3D

/--
info: 'MathlibExt.Analysis.Scattering.SmoothRadialCutoff3D.radialPoly3D_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SmoothRadialCutoff3D.radialPoly3D_eq

/--
info: 'MathlibExt.Analysis.Scattering.SmoothRadialCutoff3D.contDiff_radialPoly3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SmoothRadialCutoff3D.contDiff_radialPoly3D

/--
info: 'MathlibExt.Analysis.Scattering.SmoothRadialCutoff3D.one_le_radialPoly3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SmoothRadialCutoff3D.one_le_radialPoly3D

/--
info: 'MathlibExt.Analysis.Scattering.SmoothRadialCutoff3D.radialPoly3D_nonpos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SmoothRadialCutoff3D.radialPoly3D_nonpos

/--
info: 'MathlibExt.Analysis.Scattering.SmoothRadialCutoff3D.radialPoly3D_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SmoothRadialCutoff3D.radialPoly3D_neg

/--
info: 'MathlibExt.Analysis.Scattering.SmoothRadialCutoff3D.smoothRadialCutoff3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SmoothRadialCutoff3D.smoothRadialCutoff3D

/--
info: 'MathlibExt.Analysis.Scattering.SmoothRadialCutoff3D.smoothRadialCutoff3DC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SmoothRadialCutoff3D.smoothRadialCutoff3DC

/--
info: 'MathlibExt.Analysis.Scattering.SmoothRadialCutoff3D.elemShellM₁3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SmoothRadialCutoff3D.elemShellM₁3D

/--
info: 'MathlibExt.Analysis.Scattering.SmoothRadialCutoff3D.elemShellM₂3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SmoothRadialCutoff3D.elemShellM₂3D

/--
info: 'MathlibExt.Analysis.Scattering.SmoothRadialCutoff3D.elemShellM₁3D_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SmoothRadialCutoff3D.elemShellM₁3D_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.SmoothRadialCutoff3D.elemShellM₂3D_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SmoothRadialCutoff3D.elemShellM₂3D_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.SmoothRadialCutoff3D.contDiff_smoothRadialCutoff3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SmoothRadialCutoff3D.contDiff_smoothRadialCutoff3D

/--
info: 'MathlibExt.Analysis.Scattering.SmoothRadialCutoff3D.contDiff_smoothRadialCutoff3DC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SmoothRadialCutoff3D.contDiff_smoothRadialCutoff3DC

/--
info: 'MathlibExt.Analysis.Scattering.SmoothRadialCutoff3D.smoothRadialCutoff3D_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SmoothRadialCutoff3D.smoothRadialCutoff3D_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.SmoothRadialCutoff3D.smoothRadialCutoff3D_le_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SmoothRadialCutoff3D.smoothRadialCutoff3D_le_one

/--
info: 'MathlibExt.Analysis.Scattering.SmoothRadialCutoff3D.smoothRadialCutoff3D_one_of_mem_closedBall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SmoothRadialCutoff3D.smoothRadialCutoff3D_one_of_mem_closedBall

/--
info: 'MathlibExt.Analysis.Scattering.SmoothRadialCutoff3D.smoothRadialCutoff3D_zero_of_le_dist' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SmoothRadialCutoff3D.smoothRadialCutoff3D_zero_of_le_dist

/--
info: 'MathlibExt.Analysis.Scattering.SmoothRadialCutoff3D.norm_smoothRadialCutoff3DC_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SmoothRadialCutoff3D.norm_smoothRadialCutoff3DC_le

/--
info: 'MathlibExt.Analysis.Scattering.SmoothRadialCutoff3D.hasCompactSupport_smoothRadialCutoff3DC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SmoothRadialCutoff3D.hasCompactSupport_smoothRadialCutoff3DC

/--
info: 'MathlibExt.Analysis.Scattering.SmoothRadialCutoff3D.hasFDerivAt_radialPoly3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SmoothRadialCutoff3D.hasFDerivAt_radialPoly3D

/--
info: 'MathlibExt.Analysis.Scattering.SmoothRadialCutoff3D.fderiv_radialPoly3D_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SmoothRadialCutoff3D.fderiv_radialPoly3D_apply

/--
info: 'MathlibExt.Analysis.Scattering.SmoothRadialCutoff3D.norm_fderiv_radialPoly3D_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SmoothRadialCutoff3D.norm_fderiv_radialPoly3D_le

/--
info: 'MathlibExt.Analysis.Scattering.SmoothRadialCutoff3D.hasFDerivAt_smoothRadialCutoff3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SmoothRadialCutoff3D.hasFDerivAt_smoothRadialCutoff3D

/--
info: 'MathlibExt.Analysis.Scattering.SmoothRadialCutoff3D.fderiv_smoothRadialCutoff3DC_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SmoothRadialCutoff3D.fderiv_smoothRadialCutoff3DC_eq

/--
info: 'MathlibExt.Analysis.Scattering.SmoothRadialCutoff3D.norm_fderiv_smoothRadialCutoff3DC_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SmoothRadialCutoff3D.norm_fderiv_smoothRadialCutoff3DC_le

/--
info: 'MathlibExt.Analysis.Scattering.SmoothRadialCutoff3D.laplacian_smoothRadialCutoff3DC_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SmoothRadialCutoff3D.laplacian_smoothRadialCutoff3DC_eq

/--
info: 'MathlibExt.Analysis.Scattering.SmoothRadialCutoff3D.norm_laplacian_smoothRadialCutoff3DC_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SmoothRadialCutoff3D.norm_laplacian_smoothRadialCutoff3DC_le

/--
info: 'MathlibExt.Analysis.Scattering.SmoothRadialCutoff3D.RadialCutoff3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SmoothRadialCutoff3D.RadialCutoff3D

/--
info: 'MathlibExt.Analysis.Scattering.SmoothRadialCutoff3D.RadialCutoff3D.toFun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SmoothRadialCutoff3D.RadialCutoff3D.toFun

/--
info: 'MathlibExt.Analysis.Scattering.SmoothRadialCutoff3D.RadialCutoff3D.coe_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SmoothRadialCutoff3D.RadialCutoff3D.coe_eq

/--
info: 'MathlibExt.Analysis.Scattering.SmoothRadialCutoff3D.RadialCutoff3D.nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SmoothRadialCutoff3D.RadialCutoff3D.nonneg

/--
info: 'MathlibExt.Analysis.Scattering.SmoothRadialCutoff3D.RadialCutoff3D.le_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SmoothRadialCutoff3D.RadialCutoff3D.le_one

/--
info: 'MathlibExt.Analysis.Scattering.SmoothRadialCutoff3D.RadialCutoff3D.contDiff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SmoothRadialCutoff3D.RadialCutoff3D.contDiff

/--
info: 'MathlibExt.Analysis.Scattering.SmoothRadialCutoff3D.RadialCutoff3D.one_of_mem_closedBall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SmoothRadialCutoff3D.RadialCutoff3D.one_of_mem_closedBall

/--
info: 'MathlibExt.Analysis.Scattering.SmoothRadialCutoff3D.RadialCutoff3D.zero_of_le_dist' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SmoothRadialCutoff3D.RadialCutoff3D.zero_of_le_dist
