/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.HelmholtzLogStability3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.HelmholtzLogStability3D`

Axiom hygiene checks: every theorem depends only on the standard axioms.
-/

namespace MathlibExtTest.Analysis.Scattering.HelmholtzLogStability3D

open MathlibExt.Analysis.Scattering.HelmholtzLogStability3D

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzLogStability3D.norm_contrastL2_le_of_fourier_ball'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_contrastL2_le_of_fourier_ball'

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzLogStability3D.helmP0_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmP0_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzLogStability3D.helmCE_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmCE_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzLogStability3D.bandRadius_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bandRadius_pos

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzLogStability3D.remEps_le_of_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms remEps_le_of_ge

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzLogStability3D.gradMult_le_of_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gradMult_le_of_le

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzLogStability3D.cgoFrameH1Bound_le_band' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgoFrameH1Bound_le_band

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzLogStability3D.norm_fourier_le_of_dataDist_band' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_fourier_le_of_dataDist_band

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzLogStability3D.norm_contrastL2_le_of_dataDist_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_contrastL2_le_of_dataDist_free

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzLogStability3D.eightPiL_bandRadius_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eightPiL_bandRadius_le

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzLogStability3D.mul_exp_half_log_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mul_exp_half_log_inv

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzLogStability3D.helmholtz_log_stability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtz_log_stability

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzLogStability3D.helmholtz_increasing_stability_KU' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtz_increasing_stability_KU

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzLogStability3D.helmholtz_log_stability_hyps_consistent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtz_log_stability_hyps_consistent

end MathlibExtTest.Analysis.Scattering.HelmholtzLogStability3D
