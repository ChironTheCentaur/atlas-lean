/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.SphericalIsakovLpCalderon3D

/--
info: 'MathlibExt.Analysis.Scattering.SphericalIsakovLpCalderon3D.IsSphTest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalIsakovLpCalderon3D.IsSphTest

/--
info: 'MathlibExt.Analysis.Scattering.SphericalIsakovLpCalderon3D.IsDomSol' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalIsakovLpCalderon3D.IsDomSol

/--
info: 'MathlibExt.Analysis.Scattering.SphericalIsakovLpCalderon3D.SameCauchyData' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalIsakovLpCalderon3D.SameCauchyData

/--
info: 'MathlibExt.Analysis.Scattering.SphericalIsakovLpCalderon3D.DomDataSubset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalIsakovLpCalderon3D.DomDataSubset

/--
info: 'MathlibExt.Analysis.Scattering.SphericalIsakovLpCalderon3D.domDataSubset_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalIsakovLpCalderon3D.domDataSubset_self

/--
info: 'MathlibExt.Analysis.Scattering.SphericalIsakovLpCalderon3D.IsBallSol' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalIsakovLpCalderon3D.IsBallSol

/--
info: 'MathlibExt.Analysis.Scattering.SphericalIsakovLpCalderon3D.BallDataSubset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalIsakovLpCalderon3D.BallDataSubset

/--
info: 'MathlibExt.Analysis.Scattering.SphericalIsakovLpCalderon3D.exists_cutoff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalIsakovLpCalderon3D.exists_cutoff

/--
info: 'MathlibExt.Analysis.Scattering.SphericalIsakovLpCalderon3D.isTest_cutoff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalIsakovLpCalderon3D.isTest_cutoff

/--
info: 'MathlibExt.Analysis.Scattering.SphericalIsakovLpCalderon3D.exists_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalIsakovLpCalderon3D.exists_frame

/--
info: 'MathlibExt.Analysis.Scattering.SphericalIsakovLpCalderon3D.chart' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalIsakovLpCalderon3D.chart

/--
info: 'MathlibExt.Analysis.Scattering.SphericalIsakovLpCalderon3D.chartInv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalIsakovLpCalderon3D.chartInv

/--
info: 'MathlibExt.Analysis.Scattering.SphericalIsakovLpCalderon3D.pull' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalIsakovLpCalderon3D.pull

/--
info: 'MathlibExt.Analysis.Scattering.SphericalIsakovLpCalderon3D.pullPot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalIsakovLpCalderon3D.pullPot

/--
info: 'MathlibExt.Analysis.Scattering.SphericalIsakovLpCalderon3D.push' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalIsakovLpCalderon3D.push

/--
info: 'MathlibExt.Analysis.Scattering.SphericalIsakovLpCalderon3D.chart_chartInv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalIsakovLpCalderon3D.chart_chartInv

/--
info: 'MathlibExt.Analysis.Scattering.SphericalIsakovLpCalderon3D.norm_rig_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalIsakovLpCalderon3D.norm_rig_sub

/--
info: 'MathlibExt.Analysis.Scattering.SphericalIsakovLpCalderon3D.norm_chart_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalIsakovLpCalderon3D.norm_chart_sub

/--
info: 'MathlibExt.Analysis.Scattering.SphericalIsakovLpCalderon3D.norm_chartInv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalIsakovLpCalderon3D.norm_chartInv

/--
info: 'MathlibExt.Analysis.Scattering.SphericalIsakovLpCalderon3D.rig_ne_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalIsakovLpCalderon3D.rig_ne_iff

/--
info: 'MathlibExt.Analysis.Scattering.SphericalIsakovLpCalderon3D.pull_push' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalIsakovLpCalderon3D.pull_push

/--
info: 'MathlibExt.Analysis.Scattering.SphericalIsakovLpCalderon3D.norm_chart_sub_center' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalIsakovLpCalderon3D.norm_chart_sub_center

/--
info: 'MathlibExt.Analysis.Scattering.SphericalIsakovLpCalderon3D.chart_mem_ball_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalIsakovLpCalderon3D.chart_mem_ball_iff

/--
info: 'MathlibExt.Analysis.Scattering.SphericalIsakovLpCalderon3D.chart_mem_sphere' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalIsakovLpCalderon3D.chart_mem_sphere

/--
info: 'MathlibExt.Analysis.Scattering.SphericalIsakovLpCalderon3D.sdist_chartInv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalIsakovLpCalderon3D.sdist_chartInv

/--
info: 'MathlibExt.Analysis.Scattering.SphericalIsakovLpCalderon3D.half_lt_norm_of_mem_H' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalIsakovLpCalderon3D.half_lt_norm_of_mem_H

/--
info: 'MathlibExt.Analysis.Scattering.SphericalIsakovLpCalderon3D.ne_zero_of_mem_H' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalIsakovLpCalderon3D.ne_zero_of_mem_H

/--
info: 'MathlibExt.Analysis.Scattering.SphericalIsakovLpCalderon3D.quasiMeasurePreserving_chart' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalIsakovLpCalderon3D.quasiMeasurePreserving_chart

/--
info: 'MathlibExt.Analysis.Scattering.SphericalIsakovLpCalderon3D.quasiMeasurePreserving_chartInv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalIsakovLpCalderon3D.quasiMeasurePreserving_chartInv

/--
info: 'MathlibExt.Analysis.Scattering.SphericalIsakovLpCalderon3D.memLp_pull' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalIsakovLpCalderon3D.memLp_pull

/--
info: 'MathlibExt.Analysis.Scattering.SphericalIsakovLpCalderon3D.memLp_push' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalIsakovLpCalderon3D.memLp_push

/--
info: 'MathlibExt.Analysis.Scattering.SphericalIsakovLpCalderon3D.memLp_pullPot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalIsakovLpCalderon3D.memLp_pullPot

/--
info: 'MathlibExt.Analysis.Scattering.SphericalIsakovLpCalderon3D.setIntegral_pull' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalIsakovLpCalderon3D.setIntegral_pull

/--
info: 'MathlibExt.Analysis.Scattering.SphericalIsakovLpCalderon3D.halfSol_of_ballSol' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalIsakovLpCalderon3D.halfSol_of_ballSol

/--
info: 'MathlibExt.Analysis.Scattering.SphericalIsakovLpCalderon3D.ballSol_of_halfSol' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalIsakovLpCalderon3D.ballSol_of_halfSol

/--
info: 'MathlibExt.Analysis.Scattering.SphericalIsakovLpCalderon3D.IsHalfSol.congr_pot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalIsakovLpCalderon3D.IsHalfSol.congr_pot

/--
info: 'MathlibExt.Analysis.Scattering.SphericalIsakovLpCalderon3D.ball_calderon_uniqueness_L32' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalIsakovLpCalderon3D.ball_calderon_uniqueness_L32

/--
info: 'MathlibExt.Analysis.Scattering.SphericalIsakovLpCalderon3D.laplacian_eq_zero_of_eventually' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalIsakovLpCalderon3D.laplacian_eq_zero_of_eventually

/--
info: 'MathlibExt.Analysis.Scattering.SphericalIsakovLpCalderon3D.integrableOn_ball' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalIsakovLpCalderon3D.integrableOn_ball

/--
info: 'MathlibExt.Analysis.Scattering.SphericalIsakovLpCalderon3D.ballDataSubset_of_domDataSubset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalIsakovLpCalderon3D.ballDataSubset_of_domDataSubset

/--
info: 'MathlibExt.Analysis.Scattering.SphericalIsakovLpCalderon3D.spherical_calderon_uniqueness_L32' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalIsakovLpCalderon3D.spherical_calderon_uniqueness_L32

/--
info: 'MathlibExt.Analysis.Scattering.SphericalIsakovLpCalderon3D.domCauchyData' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalIsakovLpCalderon3D.domCauchyData

/--
info: 'MathlibExt.Analysis.Scattering.SphericalIsakovLpCalderon3D.domDataSubset_of_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalIsakovLpCalderon3D.domDataSubset_of_subset

/--
info: 'MathlibExt.Analysis.Scattering.SphericalIsakovLpCalderon3D.spherical_calderon_uniqueness_L32_of_cauchyData_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SphericalIsakovLpCalderon3D.spherical_calderon_uniqueness_L32_of_cauchyData_eq
