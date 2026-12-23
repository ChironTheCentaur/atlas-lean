/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.HabermanPotentialAverage3D

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.fderiv_apply_eq_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fderiv_apply_eq_sum

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.fourier_fderiv_schwartz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_fderiv_schwartz

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.integral_ofReal_mul_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_ofReal_mul_eq

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.integral_ofReal_mul_fderiv_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_ofReal_mul_fderiv_eq

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.enorm_integral_conj_mul_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms enorm_integral_conj_mul_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.sq_add_eight_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sq_add_eight_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.exists_bound_schwartz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_bound_schwartz

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.integrable_ofReal_mul_schwartz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_ofReal_mul_schwartz

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.integrable_habCompR' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_habCompR

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.memLp_habCompR' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_habCompR

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habCompR_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habCompR_sub

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.continuous_habPotPsi' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_habPotPsi

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.integral_habCompR_mul_fderiv_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_habCompR_mul_fderiv_eq

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.integrable_habCompR_mul_fderiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_habCompR_mul_fderiv

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.integrable_sq_norm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_sq_norm

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habPotForm_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habPotForm_eq

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habPotForm_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habPotForm_split

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.two_inv_add_three_inv_add_six_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms two_inv_add_three_inv_add_six_inv

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.enorm_integral_sq_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms enorm_integral_sq_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.enorm_habPotForm_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms enorm_habPotForm_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habPotRatio_le_maj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habPotRatio_le_maj

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.measurable_habXdotHat_rot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurable_habXdotHat_rot

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.inv_mul_sq_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inv_mul_sq_eq

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.inv_sq_mul_sq_le_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inv_sq_mul_sq_le_one

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.enorm_habPotPsi_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms enorm_habPotPsi_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habXdotAvg_habPotPsi_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habXdotAvg_habPotPsi_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.measurable_habXdotHat_rot_U' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurable_habXdotHat_rot_U

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.measurable_habPotQ_rot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurable_habPotQ_rot

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.measurable_habPotQ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurable_habPotQ

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.avg_habPotQ_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms avg_habPotQ_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habXHat_neg_half_le_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habXHat_neg_half_le_inv

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habPotMaj_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habPotMaj_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habPotRatio_le_habPotQ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habPotRatio_le_habPotQ

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.lintegral_fourier_sq_ne_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_fourier_sq_ne_top

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.lintegral_habPotPsi_sq_ne_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_habPotPsi_sq_ne_top

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habKA_ne_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habKA_ne_top

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.exists_habApprox' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_habApprox

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.memLp_of_memLp_three_of_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_of_memLp_three_of_support

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.lintegral_fourier_habCompR_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_fourier_habCompR_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.eLpNorm_norm_add_norm_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eLpNorm_norm_add_norm_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habPot_avg_tendsto' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habPot_avg_tendsto

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habPot_dyadic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habPot_dyadic

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.HabFrame.map_neg_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms HabFrame.map_neg_eq

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habRatioSum_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habRatioSum_eq

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habPotSum_dyadic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habPotSum_dyadic
