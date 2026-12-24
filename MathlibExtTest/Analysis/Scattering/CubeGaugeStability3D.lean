/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CubeGaugeStability3D

/-!
# Axiom Verification for `CubeGaugeStability3D` (AH79B rung 5)
-/

/-- info: 'MathlibExt.Analysis.Scattering.CubeGaugeStability3D.exists_smooth_shrink' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CubeGaugeStability3D.exists_smooth_shrink

/-- info: 'MathlibExt.Analysis.Scattering.CubeGaugeStability3D.le_rN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CubeGaugeStability3D.le_rN

/-- info: 'MathlibExt.Analysis.Scattering.CubeGaugeStability3D.eLpNorm_cast3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CubeGaugeStability3D.eLpNorm_cast3

/-- info: 'MathlibExt.Analysis.Scattering.CubeGaugeStability3D.eN_defect_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CubeGaugeStability3D.eN_defect_le

/-- info: 'MathlibExt.Analysis.Scattering.CubeGaugeStability3D.eLpNorm_str_le_phi' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CubeGaugeStability3D.eLpNorm_str_le_phi

/-- info: 'MathlibExt.Analysis.Scattering.CubeGaugeStability3D.eLpNorm_eq_restrict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CubeGaugeStability3D.eLpNorm_eq_restrict

/-- info: 'MathlibExt.Analysis.Scattering.CubeGaugeStability3D.fderiv_eq_zero_of_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CubeGaugeStability3D.fderiv_eq_zero_of_closed

/-- info: 'MathlibExt.Analysis.Scattering.CubeGaugeStability3D.exists_H1_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CubeGaugeStability3D.exists_H1_bound

/-- info: 'MathlibExt.Analysis.Scattering.CubeGaugeStability3D.not_mem_closedCube3_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CubeGaugeStability3D.not_mem_closedCube3_iff

/-- info: 'MathlibExt.Analysis.Scattering.CubeGaugeStability3D.exists_gauge_approx' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CubeGaugeStability3D.exists_gauge_approx
