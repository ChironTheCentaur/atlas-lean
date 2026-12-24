/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CTAGaussianBeamLaplaceLimit3D

set_option autoImplicit false

/-! # Tests for `CTAGaussianBeamLaplaceLimit3D`

Axiom guards for the main results.
-/

open MathlibExt.Analysis.Scattering.CTAGaussianBeamLaplaceLimit3D

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamLaplaceLimit3D.boxPoint_b3_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms boxPoint_b3_zero

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamLaplaceLimit3D.setIntegral_box3_eq_iterated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms setIntegral_box3_eq_iterated

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamLaplaceLimit3D.integral_fin_two_eq_prod' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_fin_two_eq_prod

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamLaplaceLimit3D.continuous_fourierQ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_fourierQ

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamLaplaceLimit3D.tendsto_beam_pair_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_beam_pair_integral

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamLaplaceLimit3D.contDiff_tubeChartR' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_tubeChartR

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamLaplaceLimit3D.abs_det_fderiv_tubeChartR_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_det_fderiv_tubeChartR_zero

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamLaplaceLimit3D.limitAmp_tubeChartR_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms limitAmp_tubeChartR_zero

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamLaplaceLimit3D.tendsto_tube_beam_pair_xray' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_tube_beam_pair_xray

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamLaplaceLimit3D.tendsto_tube_beam_pair_xray_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_tube_beam_pair_xray_neg
