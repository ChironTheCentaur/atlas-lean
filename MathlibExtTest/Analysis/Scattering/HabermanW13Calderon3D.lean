/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.HabermanW13Calderon3D

open MathlibExt.Analysis.Scattering.HabermanW13Calderon3D

/--
info: 'MathlibExt.Analysis.Scattering.HabermanW13Calderon3D.hasFDerivAt_planeWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasFDerivAt_planeWave

/--
info: 'MathlibExt.Analysis.Scattering.HabermanW13Calderon3D.fderiv_planeWave_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fderiv_planeWave_apply

/--
info: 'MathlibExt.Analysis.Scattering.HabermanW13Calderon3D.habPotForm_planeWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habPotForm_planeWave

/--
info: 'MathlibExt.Analysis.Scattering.HabermanW13Calderon3D.norm_planeWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_planeWave

/--
info: 'MathlibExt.Analysis.Scattering.HabermanW13Calderon3D.continuous_planeWave_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_planeWave_left

/--
info: 'MathlibExt.Analysis.Scattering.HabermanW13Calderon3D.continuous_habPotHat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_habPotHat

/--
info: 'MathlibExt.Analysis.Scattering.HabermanW13Calderon3D.habZeta_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habZeta_neg

/--
info: 'MathlibExt.Analysis.Scattering.HabermanW13Calderon3D.exists_habFrame_perp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_habFrame_perp

/--
info: 'MathlibExt.Analysis.Scattering.HabermanW13Calderon3D.exists_fixed_of_contraction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_fixed_of_contraction

/--
info: 'MathlibExt.Analysis.Scattering.HabermanW13Calderon3D.norm_le_of_cgo_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_le_of_cgo_identity

/--
info: 'MathlibExt.Analysis.Scattering.HabermanW13Calderon3D.norm_le_of_cgo_model' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_le_of_cgo_model

/--
info: 'MathlibExt.Analysis.Scattering.HabermanW13Calderon3D.eq_of_approx_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_of_approx_zero

/--
info: 'MathlibExt.Analysis.Scattering.HabermanW13Calderon3D.alessandrini_pointwise' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms alessandrini_pointwise

/--
info: 'MathlibExt.Analysis.Scattering.HabermanW13Calderon3D.ae_eq_of_alessandrini' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ae_eq_of_alessandrini

/--
info: 'MathlibExt.Analysis.Scattering.HabermanW13Calderon3D.habPotForm_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habPotForm_zero

/--
info: 'MathlibExt.Analysis.Scattering.HabermanW13Calderon3D.habermanGoodFrames_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habermanGoodFrames_zero

/--
info: 'MathlibExt.Analysis.Scattering.HabermanW13Calderon3D.habermanCGOModel_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habermanCGOModel_self

/--
info: 'MathlibExt.Analysis.Scattering.HabermanW13Calderon3D.haberman_fourier_eq_conditional' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms haberman_fourier_eq_conditional

/--
info: 'MathlibExt.Analysis.Scattering.HabermanW13Calderon3D.haberman_w13_calderon_3D_conditional' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms haberman_w13_calderon_3D_conditional

/-! Usage checks: the pieces are satisfiable. -/

example : HabermanGoodFrames 0 0 := habermanGoodFrames_zero

example (a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : HabermanCGOModel a a :=
  habermanCGOModel_self a

/--
info: 'MathlibExt.Analysis.Scattering.HabermanW13Calderon3D.haberman_w13_calderon_3D_of_weakGrad_conditional' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms haberman_w13_calderon_3D_of_weakGrad_conditional


/--
info: 'MathlibExt.Analysis.Scattering.HabermanW13Calderon3D.fourier_eq_planeWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_eq_planeWave

/--
info: 'MathlibExt.Analysis.Scattering.HabermanW13Calderon3D.integrable_fourierSMulRight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_fourierSMulRight

/--
info: 'MathlibExt.Analysis.Scattering.HabermanW13Calderon3D.fderiv_fourier_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fderiv_fourier_apply

/--
info: 'MathlibExt.Analysis.Scattering.HabermanW13Calderon3D.continuous_planeWave_uncurry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_planeWave_uncurry

/--
info: 'MathlibExt.Analysis.Scattering.HabermanW13Calderon3D.habPotForm_fourier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habPotForm_fourier

/--
info: 'MathlibExt.Analysis.Scattering.HabermanW13Calderon3D.habPotForm_fourier_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habPotForm_fourier_eq

/--
info: 'MathlibExt.Analysis.Scattering.HabermanW13Calderon3D.habPotForm_schwartz_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habPotForm_schwartz_eq

/--
info: 'MathlibExt.Analysis.Scattering.HabermanW13Calderon3D.habermanAlessandriniBridge_of_density' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habermanAlessandriniBridge_of_density

/--
info: 'MathlibExt.Analysis.Scattering.HabermanW13Calderon3D.haberman_w13_calderon_3D_of_density_conditional' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms haberman_w13_calderon_3D_of_density_conditional
