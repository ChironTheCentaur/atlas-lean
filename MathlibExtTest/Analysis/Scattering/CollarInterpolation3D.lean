/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CollarInterpolation3D

/-!
# Axiom Verification for `CollarInterpolation3D`
-/

/-- info: 'MathlibExt.Analysis.Scattering.CollarInterpolation3D.collarW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.CollarInterpolation3D.collarW

/-- info: 'MathlibExt.Analysis.Scattering.CollarInterpolation3D.innerZ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.CollarInterpolation3D.innerZ

/-- info: 'MathlibExt.Analysis.Scattering.CollarInterpolation3D.supAbs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.CollarInterpolation3D.supAbs

/-- info: 'MathlibExt.Analysis.Scattering.CollarInterpolation3D.abs_le_supAbs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.CollarInterpolation3D.abs_le_supAbs

/-- info: 'MathlibExt.Analysis.Scattering.CollarInterpolation3D.exists_eq_supAbs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.CollarInterpolation3D.exists_eq_supAbs

/-- info: 'MathlibExt.Analysis.Scattering.CollarInterpolation3D.norm_le_of_abs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.CollarInterpolation3D.norm_le_of_abs_le

/-- info: 'MathlibExt.Analysis.Scattering.CollarInterpolation3D.sqrt_three_le_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.CollarInterpolation3D.sqrt_three_le_two

/-- info: 'MathlibExt.Analysis.Scattering.CollarInterpolation3D.exists_corner_cube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.CollarInterpolation3D.exists_corner_cube

/-- info: 'MathlibExt.Analysis.Scattering.CollarInterpolation3D.volume_real_box' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.CollarInterpolation3D.volume_real_box

/-- info: 'MathlibExt.Analysis.Scattering.CollarInterpolation3D.measurableSet_box' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.CollarInterpolation3D.measurableSet_box

/-- info: 'MathlibExt.Analysis.Scattering.CollarInterpolation3D.exists_box' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.CollarInterpolation3D.exists_box

/-- info: 'MathlibExt.Analysis.Scattering.CollarInterpolation3D.sup_le_of_sq_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.CollarInterpolation3D.sup_le_of_sq_integral

/-- info: 'MathlibExt.Analysis.Scattering.CollarInterpolation3D.isCompact_collarW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.CollarInterpolation3D.isCompact_collarW

/-- info: 'MathlibExt.Analysis.Scattering.CollarInterpolation3D.opNorm_le_sum_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.CollarInterpolation3D.opNorm_le_sum_single

/-- info: 'MathlibExt.Analysis.Scattering.CollarInterpolation3D.norm_fderiv_apply_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.CollarInterpolation3D.norm_fderiv_apply_le

/-- info: 'MathlibExt.Analysis.Scattering.CollarInterpolation3D.norm_iteratedFDeriv_succ_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.CollarInterpolation3D.norm_iteratedFDeriv_succ_le

/-- info: 'MathlibExt.Analysis.Scattering.CollarInterpolation3D.supD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.CollarInterpolation3D.supD

/-- info: 'MathlibExt.Analysis.Scattering.CollarInterpolation3D.bddAbove_supD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.CollarInterpolation3D.bddAbove_supD

/-- info: 'MathlibExt.Analysis.Scattering.CollarInterpolation3D.le_supD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.CollarInterpolation3D.le_supD

/-- info: 'MathlibExt.Analysis.Scattering.CollarInterpolation3D.supD_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.CollarInterpolation3D.supD_le

/-- info: 'MathlibExt.Analysis.Scattering.CollarInterpolation3D.scaled_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.CollarInterpolation3D.scaled_step

/-- info: 'MathlibExt.Analysis.Scattering.CollarInterpolation3D.norm_iteratedFDeriv_mul_pow_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.CollarInterpolation3D.norm_iteratedFDeriv_mul_pow_le

/-- info: 'MathlibExt.Analysis.Scattering.CollarInterpolation3D.norm_iteratedFDeriv_le_interp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.CollarInterpolation3D.norm_iteratedFDeriv_le_interp

/-- info: 'MathlibExt.Analysis.Scattering.CollarInterpolation3D.norm_iteratedFDeriv_le_taylor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.CollarInterpolation3D.norm_iteratedFDeriv_le_taylor

/-- info: 'MathlibExt.Analysis.Scattering.CollarInterpolation3D.ray_geometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.CollarInterpolation3D.ray_geometry

/-- info: 'MathlibExt.Analysis.Scattering.CollarInterpolation3D.norm_iteratedFDeriv_le_ray' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.CollarInterpolation3D.norm_iteratedFDeriv_le_ray
