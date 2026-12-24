/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ShrinkSmoothFourierGauge3D

/-!
# Axiom Verification for `ShrinkSmoothFourierGauge3D` (AH79B rung 4c-2)
-/

set_option autoImplicit false

namespace MathlibExtTest.Analysis.Scattering.ShrinkSmoothFourierGauge3D

open MathlibExt.Analysis.Scattering.ShrinkSmoothFourierGauge3D

/-- info: 'MathlibExt.Analysis.Scattering.ShrinkSmoothFourierGauge3D.moll' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms moll

/-- info: 'MathlibExt.Analysis.Scattering.ShrinkSmoothFourierGauge3D.dil' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms dil

/-- info: 'MathlibExt.Analysis.Scattering.ShrinkSmoothFourierGauge3D.moll_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms moll_apply

/-- info: 'MathlibExt.Analysis.Scattering.ShrinkSmoothFourierGauge3D.normed_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms normed_nonneg

/-- info: 'MathlibExt.Analysis.Scattering.ShrinkSmoothFourierGauge3D.lintegral_eNorm_normed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms lintegral_eNorm_normed

/-- info: 'MathlibExt.Analysis.Scattering.ShrinkSmoothFourierGauge3D.sq_lintegral_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms sq_lintegral_le

/-- info: 'MathlibExt.Analysis.Scattering.ShrinkSmoothFourierGauge3D.eNorm_moll_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms eNorm_moll_le

/-- info: 'MathlibExt.Analysis.Scattering.ShrinkSmoothFourierGauge3D.lintegral_sq_moll_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms lintegral_sq_moll_le

/-- info: 'MathlibExt.Analysis.Scattering.ShrinkSmoothFourierGauge3D.eLpNorm_two_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms eLpNorm_two_eq

/-- info: 'MathlibExt.Analysis.Scattering.ShrinkSmoothFourierGauge3D.moll_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms moll_congr

/-- info: 'MathlibExt.Analysis.Scattering.ShrinkSmoothFourierGauge3D.eLpNorm_moll_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms eLpNorm_moll_le

/-- info: 'MathlibExt.Analysis.Scattering.ShrinkSmoothFourierGauge3D.eLpNorm_le_of_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms eLpNorm_le_of_bound

/-- info: 'MathlibExt.Analysis.Scattering.ShrinkSmoothFourierGauge3D.exists_bound_small' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms exists_bound_small

/-- info: 'MathlibExt.Analysis.Scattering.ShrinkSmoothFourierGauge3D.convolutionExistsAt_moll' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms convolutionExistsAt_moll

/-- info: 'MathlibExt.Analysis.Scattering.ShrinkSmoothFourierGauge3D.moll_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms moll_sub

/-- info: 'MathlibExt.Analysis.Scattering.ShrinkSmoothFourierGauge3D.moll_eq_zero_of_far' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms moll_eq_zero_of_far

/-- info: 'MathlibExt.Analysis.Scattering.ShrinkSmoothFourierGauge3D.exists_moll_close' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms exists_moll_close

/-- info: 'MathlibExt.Analysis.Scattering.ShrinkSmoothFourierGauge3D.lintegral_dil' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms lintegral_dil

/-- info: 'MathlibExt.Analysis.Scattering.ShrinkSmoothFourierGauge3D.dil_ae_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms dil_ae_congr

/-- info: 'MathlibExt.Analysis.Scattering.ShrinkSmoothFourierGauge3D.aestronglyMeasurable_dil' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms aestronglyMeasurable_dil

/-- info: 'MathlibExt.Analysis.Scattering.ShrinkSmoothFourierGauge3D.eLpNorm_dil_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms eLpNorm_dil_le

/-- info: 'MathlibExt.Analysis.Scattering.ShrinkSmoothFourierGauge3D.memLp_dil' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms memLp_dil

/-- info: 'MathlibExt.Analysis.Scattering.ShrinkSmoothFourierGauge3D.dil_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms dil_sub

/-- info: 'MathlibExt.Analysis.Scattering.ShrinkSmoothFourierGauge3D.exists_dil_close' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms exists_dil_close

/-- info: 'MathlibExt.Analysis.Scattering.ShrinkSmoothFourierGauge3D.fourier_moll' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms fourier_moll

/-- info: 'MathlibExt.Analysis.Scattering.ShrinkSmoothFourierGauge3D.fourier_dil' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms fourier_dil

/-- info: 'MathlibExt.Analysis.Scattering.ShrinkSmoothFourierGauge3D.FourierGaugeSym' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms FourierGaugeSym

/-- info: 'MathlibExt.Analysis.Scattering.ShrinkSmoothFourierGauge3D.FourierGaugeSym.dil' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms FourierGaugeSym.dil

/-- info: 'MathlibExt.Analysis.Scattering.ShrinkSmoothFourierGauge3D.FourierGaugeSym.moll' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms FourierGaugeSym.moll

/-- info: 'MathlibExt.Analysis.Scattering.ShrinkSmoothFourierGauge3D.closedCube3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms closedCube3

/-- info: 'MathlibExt.Analysis.Scattering.ShrinkSmoothFourierGauge3D.isCompact_closedCube3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms isCompact_closedCube3

/-- info: 'MathlibExt.Analysis.Scattering.ShrinkSmoothFourierGauge3D.integrable_of_memLp_closedCube3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms integrable_of_memLp_closedCube3

/-- info: 'MathlibExt.Analysis.Scattering.ShrinkSmoothFourierGauge3D.exists_smooth_shrink_approx' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms exists_smooth_shrink_approx

end MathlibExtTest.Analysis.Scattering.ShrinkSmoothFourierGauge3D
