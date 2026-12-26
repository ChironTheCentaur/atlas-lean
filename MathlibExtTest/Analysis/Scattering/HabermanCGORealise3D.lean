/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.HabermanCGORealise3D

open MathlibExt.Analysis.Scattering.HabermanCGORealise3D

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGORealise3D.norm_sq_le_habSym' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sq_le_habSym

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGORealise3D.fourier_lineDeriv_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_lineDeriv_apply

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGORealise3D.norm_fourier_lineDeriv_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_fourier_lineDeriv_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGORealise3D.lintegral_fourier_lineDeriv_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_fourier_lineDeriv_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGORealise3D.exists_habRealiseGrad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_habRealiseGrad

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGORealise3D.habGaussR' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habGaussR

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGORealise3D.habGaussR_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habGaussR_apply

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGORealise3D.habGauss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habGauss

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGORealise3D.habGauss_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habGauss_apply

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGORealise3D.habGauss_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habGauss_ne_zero

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGORealise3D.habMulL' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms habMulL

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGORealise3D.coeFn_habMulL' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms coeFn_habMulL

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGORealise3D.habPairL' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habPairL

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGORealise3D.habPairL_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habPairL_apply

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGORealise3D.integrable_mul_of_L2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_mul_of_L2

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGORealise3D.continuous_div_habGauss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_div_habGauss

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGORealise3D.hasCompactSupport_div_habGauss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasCompactSupport_div_habGauss

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGORealise3D.exists_habH1Realise' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_habH1Realise

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGORealise3D.hasTemperateGrowth_planeWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasTemperateGrowth_planeWave

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGORealise3D.planeMul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms planeMul

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGORealise3D.planeMul_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms planeMul_apply

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGORealise3D.planeWave_mul_planeWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms planeWave_mul_planeWave

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGORealise3D.fourier_planeMul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_planeMul

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGORealise3D.habTildeShift_habEmbedDot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habTildeShift_habEmbedDot
