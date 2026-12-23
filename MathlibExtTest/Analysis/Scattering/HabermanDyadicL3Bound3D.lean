/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.HabermanDyadicL3Bound3D

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.Lp_eq_of_inner_schwartz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Lp_eq_of_inner_schwartz

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.fourier_toLp_of_integrable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_toLp_of_integrable

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habConv_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habConv_apply

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.ae_comp_sub_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ae_comp_sub_left

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habConv_congr_ae' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habConv_congr_ae

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.memLp_comp_sub_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_comp_sub_left

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.integrable_conv_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_conv_two

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.integrable_conv_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_conv_top

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habConv_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habConv_add

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habConv_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habConv_sub

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.stronglyMeasurable_habConv_param' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms stronglyMeasurable_habConv_param

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.stronglyMeasurable_habConv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms stronglyMeasurable_habConv

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.eLpNorm_habConv_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eLpNorm_habConv_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.memLp_habConv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_habConv

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.enorm_fourier_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms enorm_fourier_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.eLpNorm_fourier_mul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eLpNorm_fourier_mul_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.memLp_fourier_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_fourier_mul

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.coeFn_habConvL2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms coeFn_habConvL2

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.fourier_habConvL2_schwartz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_habConvL2_schwartz

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.eLpNorm_one_ne_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eLpNorm_one_ne_top

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.lipschitz_habConvL2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lipschitz_habConvL2

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.lipschitz_habMulL2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lipschitz_habMulL2

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.fourier_habConvL2_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_habConvL2_eq

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.fourier_habConvL2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_habConvL2

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.enorm_sq_Lp_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms enorm_sq_Lp_eq

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.lintegral_fourier_sq_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_fourier_sq_eq

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.lintegral_habConv_sq_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_habConv_sq_eq

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.enorm_habConv_le_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms enorm_habConv_le_top

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.aestronglyMeasurable_habConv_param' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms aestronglyMeasurable_habConv_param

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.measurable_fourier_param' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurable_fourier_param

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.lintegral_habConv_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_habConv_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.lintegral_habConv_three_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_habConv_three_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.fourier_sub_of_integrable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_sub_of_integrable

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.memLp_two_dilate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_two_dilate

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.continuous_habLPKer0' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_habLPKer0

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.integrable_habLPKer0' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_habLPKer0

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.memLp_two_habLPKer0' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_two_habLPKer0

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.fourier_habLPKer0' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_habLPKer0

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.norm_fourier_habLPKer0_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_fourier_habLPKer0_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.fourier_habLPKer0_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_habLPKer0_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.fourier_habDyadicKer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_habDyadicKer

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.continuous_habDyadicKer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_habDyadicKer

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.integrable_habDyadicKer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_habDyadicKer

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.memLp_two_habDyadicKer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_two_habDyadicKer

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.eLpNorm_one_habDyadicKer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eLpNorm_one_habDyadicKer

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.tsum_le_two_of_window' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tsum_le_two_of_window

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.tsum_fourier_habDyadicKer_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tsum_fourier_habDyadicKer_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.lintegral_dyadic_three_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_dyadic_three_le
