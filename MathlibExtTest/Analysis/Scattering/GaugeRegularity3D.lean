/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.GaugeRegularity3D

/-!
# Axiom Verification for `GaugeRegularity3D`
-/

/-- info: 'MathlibExt.Analysis.Scattering.GaugeRegularity3D.IsCubeCutoff.contDiff_grad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.GaugeRegularity3D.IsCubeCutoff.contDiff_grad

/-- info: 'MathlibExt.Analysis.Scattering.GaugeRegularity3D.IsCubeCutoff.contDiff_lap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.GaugeRegularity3D.IsCubeCutoff.contDiff_lap

/-- info: 'MathlibExt.Analysis.Scattering.GaugeRegularity3D.IsCubeCutoff.eventuallyEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.GaugeRegularity3D.IsCubeCutoff.eventuallyEq

/-- info: 'MathlibExt.Analysis.Scattering.GaugeRegularity3D.IsCubeCutoff.grad2_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.GaugeRegularity3D.IsCubeCutoff.grad2_eq_zero

/-- info: 'MathlibExt.Analysis.Scattering.GaugeRegularity3D.IsCubeCutoff.grad_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.GaugeRegularity3D.IsCubeCutoff.grad_eq_zero

/-- info: 'MathlibExt.Analysis.Scattering.GaugeRegularity3D.IsCubeCutoff.hasCompactSupport_of_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.GaugeRegularity3D.IsCubeCutoff.hasCompactSupport_of_zero

/-- info: 'MathlibExt.Analysis.Scattering.GaugeRegularity3D.IsCubeCutoff.lap_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.GaugeRegularity3D.IsCubeCutoff.lap_eq_zero

/-- info: 'MathlibExt.Analysis.Scattering.GaugeRegularity3D.IsCubeCutoff.le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.GaugeRegularity3D.IsCubeCutoff.le_one

/-- info: 'MathlibExt.Analysis.Scattering.GaugeRegularity3D.IsCubeCutoff.one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.GaugeRegularity3D.IsCubeCutoff.one

/-- info: 'MathlibExt.Analysis.Scattering.GaugeRegularity3D.IsCubeCutoff.smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.GaugeRegularity3D.IsCubeCutoff.smooth

/-- info: 'MathlibExt.Analysis.Scattering.GaugeRegularity3D.IsCubeCutoff.tsupport_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.GaugeRegularity3D.IsCubeCutoff.tsupport_subset

/-- info: 'MathlibExt.Analysis.Scattering.GaugeRegularity3D.IsCubeCutoff.tsupport_subset_band' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.GaugeRegularity3D.IsCubeCutoff.tsupport_subset_band

/-- info: 'MathlibExt.Analysis.Scattering.GaugeRegularity3D.IsCubeCutoff.zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.GaugeRegularity3D.IsCubeCutoff.zero

/-- info: 'MathlibExt.Analysis.Scattering.GaugeRegularity3D.band_subset_shell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.GaugeRegularity3D.band_subset_shell

/-- info: 'MathlibExt.Analysis.Scattering.GaugeRegularity3D.continuous_abs_coord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.GaugeRegularity3D.continuous_abs_coord

/-- info: 'MathlibExt.Analysis.Scattering.GaugeRegularity3D.exists_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.GaugeRegularity3D.exists_cutoff

/-- info: 'MathlibExt.Analysis.Scattering.GaugeRegularity3D.exists_lt_of_notMem_closedBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.GaugeRegularity3D.exists_lt_of_notMem_closedBall

/-- info: 'MathlibExt.Analysis.Scattering.GaugeRegularity3D.exists_small_near_cube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.GaugeRegularity3D.exists_small_near_cube

/-- info: 'MathlibExt.Analysis.Scattering.GaugeRegularity3D.gradVec2_eq_zero_of_eventuallyEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.GaugeRegularity3D.gradVec2_eq_zero_of_eventuallyEq

/-- info: 'MathlibExt.Analysis.Scattering.GaugeRegularity3D.gradVec2_eq_zero_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.GaugeRegularity3D.gradVec2_eq_zero_of_notMem

/-- info: 'MathlibExt.Analysis.Scattering.GaugeRegularity3D.gradVec_coord'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.GaugeRegularity3D.gradVec_coord'

/-- info: 'MathlibExt.Analysis.Scattering.GaugeRegularity3D.gradVec_eq_zero_of_eventuallyEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.GaugeRegularity3D.gradVec_eq_zero_of_eventuallyEq

/-- info: 'MathlibExt.Analysis.Scattering.GaugeRegularity3D.gradVec_eq_zero_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.GaugeRegularity3D.gradVec_eq_zero_of_notMem

/-- info: 'MathlibExt.Analysis.Scattering.GaugeRegularity3D.gradVec_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.GaugeRegularity3D.gradVec_mul

/-- info: 'MathlibExt.Analysis.Scattering.GaugeRegularity3D.integrable_L2_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.GaugeRegularity3D.integrable_L2_mul

/-- info: 'MathlibExt.Analysis.Scattering.GaugeRegularity3D.integral_gradVec_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.GaugeRegularity3D.integral_gradVec_eq_zero

/-- info: 'MathlibExt.Analysis.Scattering.GaugeRegularity3D.isClosed_band' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.GaugeRegularity3D.isClosed_band

/-- info: 'MathlibExt.Analysis.Scattering.GaugeRegularity3D.isCutoff_ofReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.GaugeRegularity3D.isCutoff_ofReal

/-- info: 'MathlibExt.Analysis.Scattering.GaugeRegularity3D.isOpen_all_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.GaugeRegularity3D.isOpen_all_lt

/-- info: 'MathlibExt.Analysis.Scattering.GaugeRegularity3D.isOpen_exists_gt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.GaugeRegularity3D.isOpen_exists_gt

/-- info: 'MathlibExt.Analysis.Scattering.GaugeRegularity3D.isOpen_openCube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.GaugeRegularity3D.isOpen_openCube

/-- info: 'MathlibExt.Analysis.Scattering.GaugeRegularity3D.isOpen_shell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.GaugeRegularity3D.isOpen_shell

/-- info: 'MathlibExt.Analysis.Scattering.GaugeRegularity3D.isWeakGrad_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.GaugeRegularity3D.isWeakGrad_cutoff

/-- info: 'MathlibExt.Analysis.Scattering.GaugeRegularity3D.isWeakHarmonicOn_of_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.GaugeRegularity3D.isWeakHarmonicOn_of_zero

/-- info: 'MathlibExt.Analysis.Scattering.GaugeRegularity3D.nice_add_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.GaugeRegularity3D.nice_add_smul

/-- info: 'MathlibExt.Analysis.Scattering.GaugeRegularity3D.nice_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.GaugeRegularity3D.nice_mono

/-- info: 'MathlibExt.Analysis.Scattering.GaugeRegularity3D.nice_of_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.GaugeRegularity3D.nice_of_small

/-- info: 'MathlibExt.Analysis.Scattering.GaugeRegularity3D.nice_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.GaugeRegularity3D.nice_zero

/-- info: 'MathlibExt.Analysis.Scattering.GaugeRegularity3D.openCube_subset_closedBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.GaugeRegularity3D.openCube_subset_closedBall

/-- info: 'MathlibExt.Analysis.Scattering.GaugeRegularity3D.or_of_notMem_band' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.GaugeRegularity3D.or_of_notMem_band

/-- info: 'MathlibExt.Analysis.Scattering.GaugeRegularity3D.weakGrad_cutoff_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.GaugeRegularity3D.weakGrad_cutoff_real

/-- info: 'MathlibExt.Analysis.Scattering.GaugeRegularity3D.weak_eq_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.GaugeRegularity3D.weak_eq_cutoff

/-- info: 'MathlibExt.Analysis.Scattering.GaugeRegularity3D.weak_eq_ofReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.GaugeRegularity3D.weak_eq_ofReal
