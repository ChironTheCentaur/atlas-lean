/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.SeriesFourierMajorant3D

/-!
# Axiom Verification for `SeriesFourierMajorant3D` (AH79B rung 5)
-/

/-- info: 'MathlibExt.Analysis.Scattering.SeriesFourierMajorant3D.IsSer.mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeriesFourierMajorant3D.IsSer.mono

/-- info: 'MathlibExt.Analysis.Scattering.SeriesFourierMajorant3D.IsSer.add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeriesFourierMajorant3D.IsSer.add

/-- info: 'MathlibExt.Analysis.Scattering.SeriesFourierMajorant3D.IsSer.const_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeriesFourierMajorant3D.IsSer.const_mul

/-- info: 'MathlibExt.Analysis.Scattering.SeriesFourierMajorant3D.isSer_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeriesFourierMajorant3D.isSer_one

/-- info: 'MathlibExt.Analysis.Scattering.SeriesFourierMajorant3D.continuous_fourier'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeriesFourierMajorant3D.continuous_fourier'

/-- info: 'MathlibExt.Analysis.Scattering.SeriesFourierMajorant3D.measurable_maj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeriesFourierMajorant3D.measurable_maj

/-- info: 'MathlibExt.Analysis.Scattering.SeriesFourierMajorant3D.integral_mul_ex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeriesFourierMajorant3D.integral_mul_ex

/-- info: 'MathlibExt.Analysis.Scattering.SeriesFourierMajorant3D.enorm_integral_mul_le_maj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeriesFourierMajorant3D.enorm_integral_mul_le_maj

/-- info: 'MathlibExt.Analysis.Scattering.SeriesFourierMajorant3D.sq_tsum_mul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeriesFourierMajorant3D.sq_tsum_mul_le

/-- info: 'MathlibExt.Analysis.Scattering.SeriesFourierMajorant3D.eLpNorm_maj_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeriesFourierMajorant3D.eLpNorm_maj_le
