/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.W12StabFrameAvg3D

open MathlibExt.Analysis.Scattering.W12StabFrameAvg3D

/--
info: 'MathlibExt.Analysis.Scattering.W12StabFrameAvg3D.gammaW_qSrc_le_split_of' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gammaW_qSrc_le_split_of

/--
info: 'MathlibExt.Analysis.Scattering.W12StabFrameAvg3D.lintegral_wG_fourier_molV_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_wG_fourier_molV_le

/--
info: 'MathlibExt.Analysis.Scattering.W12StabFrameAvg3D.gamOmegaV_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gamOmegaV_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.W12StabFrameAvg3D.gammaW_qSrc_molV_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gammaW_qSrc_molV_le

/--
info: 'MathlibExt.Analysis.Scattering.W12StabFrameAvg3D.avg_srcHS_le_srcBndV' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms avg_srcHS_le_srcBndV

/--
info: 'MathlibExt.Analysis.Scattering.W12StabFrameAvg3D.srcOmegaV_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms srcOmegaV_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.W12StabFrameAvg3D.srcBndV_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms srcBndV_le

/--
info: 'MathlibExt.Analysis.Scattering.W12StabFrameAvg3D.measurable_srcSP' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurable_srcSP

/--
info: 'MathlibExt.Analysis.Scattering.W12StabFrameAvg3D.measurable_srcSM' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurable_srcSM

/--
info: 'MathlibExt.Analysis.Scattering.W12StabFrameAvg3D.measurable_dataErrD' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurable_dataErrD

/--
info: 'MathlibExt.Analysis.Scattering.W12StabFrameAvg3D.measurable_dataErrDd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurable_dataErrDd

/--
info: 'MathlibExt.Analysis.Scattering.W12StabFrameAvg3D.dataErrD_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dataErrD_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.W12StabFrameAvg3D.frameDataBound_dataErrDd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms frameDataBound_dataErrDd

/--
info: 'MathlibExt.Analysis.Scattering.W12StabFrameAvg3D.lowB_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms lowB_mono

/--
info: 'MathlibExt.Analysis.Scattering.W12StabFrameAvg3D.dataCoefA_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dataCoefA_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.W12StabFrameAvg3D.dataCoefB_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dataCoefB_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.W12StabFrameAvg3D.amgm_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms amgm_bound

/--
info: 'MathlibExt.Analysis.Scattering.W12StabFrameAvg3D.dataErrD_le_window' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dataErrD_le_window

/--
info: 'MathlibExt.Analysis.Scattering.W12StabFrameAvg3D.dataErrDd_le_of_ne_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dataErrDd_le_of_ne_top

/--
info: 'MathlibExt.Analysis.Scattering.W12StabFrameAvg3D.lintegral_Icc_eq_mul_avgT' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_Icc_eq_mul_avgT

/--
info: 'MathlibExt.Analysis.Scattering.W12StabFrameAvg3D.ae_ae_lt_top_of_avgT' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ae_ae_lt_top_of_avgT

/--
info: 'MathlibExt.Analysis.Scattering.W12StabFrameAvg3D.avg_dataErrDd_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms avg_dataErrDd_le

/--
info: 'MathlibExt.Analysis.Scattering.W12StabFrameAvg3D.integral_boxBump_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_boxBump_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.W12StabFrameAvg3D.dataOmega_mono_I' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dataOmega_mono_I

/--
info: 'MathlibExt.Analysis.Scattering.W12StabFrameAvg3D.avg_dataErrDd_le_box' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms avg_dataErrDd_le_box
