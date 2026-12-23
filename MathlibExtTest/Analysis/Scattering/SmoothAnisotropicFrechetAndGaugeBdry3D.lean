/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.SmoothAnisotropicFrechetAndGaugeBdry3D

/-!
# Axiom Verification for `SmoothAnisotropicFrechetAndGaugeBdry3D` (`AH69`)
-/

set_option autoImplicit false

namespace MathlibExtTest.Analysis.Scattering.SmoothAnisotropicFrechetAndGaugeBdry3D

open MathlibExt.Analysis.Scattering.SmoothAnisotropicFrechetAndGaugeBdry3D

/-- info: 'MathlibExt.Analysis.Scattering.SmoothAnisotropicFrechetAndGaugeBdry3D.abs_dtnPairing_taylor_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms abs_dtnPairing_taylor_le

/-- info: 'MathlibExt.Analysis.Scattering.SmoothAnisotropicFrechetAndGaugeBdry3D.hasDerivAt_dtnPairing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms hasDerivAt_dtnPairing

/-- info: 'MathlibExt.Analysis.Scattering.SmoothAnisotropicFrechetAndGaugeBdry3D.hasDerivAt_dtnPairingC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms hasDerivAt_dtnPairingC

/-- info: 'MathlibExt.Analysis.Scattering.SmoothAnisotropicFrechetAndGaugeBdry3D.weakAnisoDirichletLiftMeasC_one_harmonic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms weakAnisoDirichletLiftMeasC_one_harmonic

/-- info: 'MathlibExt.Analysis.Scattering.SmoothAnisotropicFrechetAndGaugeBdry3D.h1AnisoBilinC_embH1C_eq_linCalderonPair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms h1AnisoBilinC_embH1C_eq_linCalderonPair

/-- info: 'MathlibExt.Analysis.Scattering.SmoothAnisotropicFrechetAndGaugeBdry3D.hasDerivAt_dtnPairingC_one_harmonic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms hasDerivAt_dtnPairingC_one_harmonic

/-- info: 'MathlibExt.Analysis.Scattering.SmoothAnisotropicFrechetAndGaugeBdry3D.linCalderonPair_eq_zero_of_firstOrder' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms linCalderonPair_eq_zero_of_firstOrder

/-- info: 'MathlibExt.Analysis.Scattering.SmoothAnisotropicFrechetAndGaugeBdry3D.nonlinear_aniso_dtn_first_order_eq_implies_gauge_3D_H1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms nonlinear_aniso_dtn_first_order_eq_implies_gauge_3D_H1

/-- info: 'MathlibExt.Analysis.Scattering.SmoothAnisotropicFrechetAndGaugeBdry3D.nonlinear_aniso_dtn_solenoidal_uniqueness_3D_H1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms nonlinear_aniso_dtn_solenoidal_uniqueness_3D_H1

/-- info: 'MathlibExt.Analysis.Scattering.SmoothAnisotropicFrechetAndGaugeBdry3D.nonlinear_aniso_dtn_solenoidal_recon_3D_H1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms nonlinear_aniso_dtn_solenoidal_recon_3D_H1

/-- info: 'MathlibExt.Analysis.Scattering.SmoothAnisotropicFrechetAndGaugeBdry3D.bdryCofactorMat_eq_iff_metric' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms bdryCofactorMat_eq_iff_metric

/-- info: 'MathlibExt.Analysis.Scattering.SmoothAnisotropicFrechetAndGaugeBdry3D.bdryCofactorMat_pushforwardMatAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms bdryCofactorMat_pushforwardMatAt

/-- info: 'MathlibExt.Analysis.Scattering.SmoothAnisotropicFrechetAndGaugeBdry3D.exists_isBdryShear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms exists_isBdryShear

/-- info: 'MathlibExt.Analysis.Scattering.SmoothAnisotropicFrechetAndGaugeBdry3D.exists_isAnisoElliptic_shearPush' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms exists_isAnisoElliptic_shearPush

/-- info: 'MathlibExt.Analysis.Scattering.SmoothAnisotropicFrechetAndGaugeBdry3D.isHolderAtOnBox_shearPush' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms isHolderAtOnBox_shearPush

/-- info: 'MathlibExt.Analysis.Scattering.SmoothAnisotropicFrechetAndGaugeBdry3D.hasEqualWeakH1AnisoDtN_shearPush' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms hasEqualWeakH1AnisoDtN_shearPush

/-- info: 'MathlibExt.Analysis.Scattering.SmoothAnisotropicFrechetAndGaugeBdry3D.gauge_free_aniso_bdry_cofactor_recon_3D_H1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms gauge_free_aniso_bdry_cofactor_recon_3D_H1

/-- info: 'MathlibExt.Analysis.Scattering.SmoothAnisotropicFrechetAndGaugeBdry3D.gauge_free_aniso_bdry_cofactor_determination_3D_H1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms gauge_free_aniso_bdry_cofactor_determination_3D_H1

/-- info: 'MathlibExt.Analysis.Scattering.SmoothAnisotropicFrechetAndGaugeBdry3D.gauge_free_aniso_bdry_metric_determination_3D_H1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms gauge_free_aniso_bdry_metric_determination_3D_H1

/-- info: 'MathlibExt.Analysis.Scattering.SmoothAnisotropicFrechetAndGaugeBdry3D.gauge_orbit_bdry_value_nonuniqueness_3D_H1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms gauge_orbit_bdry_value_nonuniqueness_3D_H1

/-- info: 'MathlibExt.Analysis.Scattering.SmoothAnisotropicFrechetAndGaugeBdry3D.tiltedMat_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms tiltedMat_witness

/-- info: 'MathlibExt.Analysis.Scattering.SmoothAnisotropicFrechetAndGaugeBdry3D.smooth_anisotropic_frechet_and_gauge_bdry_3D_capstone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms smooth_anisotropic_frechet_and_gauge_bdry_3D_capstone

end MathlibExtTest.Analysis.Scattering.SmoothAnisotropicFrechetAndGaugeBdry3D
