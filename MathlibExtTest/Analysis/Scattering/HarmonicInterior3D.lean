/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HarmonicInterior3D

/-!
# Axiom Verification for `HarmonicInterior3D`
-/

/-- info: 'MathlibExt.Analysis.Scattering.HarmonicInterior3D.contDiff_gradVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.HarmonicInterior3D.contDiff_gradVec

/-- info: 'MathlibExt.Analysis.Scattering.HarmonicInterior3D.exists_smooth_rep0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.HarmonicInterior3D.exists_smooth_rep0

/-- info: 'MathlibExt.Analysis.Scattering.HarmonicInterior3D.gradVec_affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.HarmonicInterior3D.gradVec_affine

/-- info: 'MathlibExt.Analysis.Scattering.HarmonicInterior3D.harmonicInterior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.HarmonicInterior3D.harmonicInterior

/-- info: 'MathlibExt.Analysis.Scattering.HarmonicInterior3D.im_lap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.HarmonicInterior3D.im_lap

/-- info: 'MathlibExt.Analysis.Scattering.HarmonicInterior3D.integral_abs_le_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.HarmonicInterior3D.integral_abs_le_ball

/-- info: 'MathlibExt.Analysis.Scattering.HarmonicInterior3D.integral_mul_lapR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.HarmonicInterior3D.integral_mul_lapR

/-- info: 'MathlibExt.Analysis.Scattering.HarmonicInterior3D.integral_sq_scaled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.HarmonicInterior3D.integral_sq_scaled

/-- info: 'MathlibExt.Analysis.Scattering.HarmonicInterior3D.isWeakHarmonicOn_of_grad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.HarmonicInterior3D.isWeakHarmonicOn_of_grad

/-- info: 'MathlibExt.Analysis.Scattering.HarmonicInterior3D.re_lap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.HarmonicInterior3D.re_lap

/-- info: 'MathlibExt.Analysis.Scattering.HarmonicInterior3D.scaled_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.HarmonicInterior3D.scaled_weak

/-- info: 'MathlibExt.Analysis.Scattering.HarmonicInterior3D.tsupport_im_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.HarmonicInterior3D.tsupport_im_subset

/-- info: 'MathlibExt.Analysis.Scattering.HarmonicInterior3D.tsupport_re_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.HarmonicInterior3D.tsupport_re_subset

/-- info: 'MathlibExt.Analysis.Scattering.HarmonicInterior3D.unit_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.HarmonicInterior3D.unit_bound
