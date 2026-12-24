/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.HabermanLemma42Split3D

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.measurableSet_habLow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurableSet_habLow

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.norm_le_of_mem_habLow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_le_of_mem_habLow

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habSym_ge_of_not_mem_habLow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habSym_ge_of_not_mem_habLow

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.norm_freq_sq_le_of_not_mem_habLow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_freq_sq_le_of_not_mem_habLow

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.fourier_lineDeriv_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_lineDeriv_apply

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.eLpNorm_habLowPart_six_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eLpNorm_habLowPart_six_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.eLpNorm_fourierInv_two_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eLpNorm_fourierInv_two_sq

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.lintegral_high_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_high_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.eLpNorm_habHighPart_two_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eLpNorm_habHighPart_two_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.eLpNorm_habHighPart_deriv_two_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eLpNorm_habHighPart_deriv_two_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.eLpNorm_habLowPart_deriv_six_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eLpNorm_habLowPart_deriv_six_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.lintegral_mul3_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_mul3_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.norm_habE' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_habE

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.fderiv_mul_apply_eq_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fderiv_mul_apply_eq_sum

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habLowPart_add_habHighPart' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habLowPart_add_habHighPart

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.continuous_habLowPart' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_habLowPart

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.continuous_habHighPart' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_habHighPart

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habLowConst_ne_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habLowConst_ne_top

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habKB_ne_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habKB_ne_top

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.eLpNorm_habBernKer_le_habKB' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eLpNorm_habBernKer_le_habKB

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.rpow_half_le_of_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rpow_half_le_of_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habPieces_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habPieces_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.ofReal_half_mul_ofReal_rpow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ofReal_half_mul_ofReal_rpow

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habLemma42_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habLemma42_split
