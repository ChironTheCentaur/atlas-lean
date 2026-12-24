/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.IsotropicLowFrequency3D

/-!
# Axiom Verification for `IsotropicLowFrequency3D`
-/

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicLowFrequency3D.SmallNorm.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicLowFrequency3D.SmallNorm.mono

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicLowFrequency3D.integral_split_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicLowFrequency3D.integral_split_three

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicLowFrequency3D.exists_sq_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicLowFrequency3D.exists_sq_bounds

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicLowFrequency3D.entry_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicLowFrequency3D.entry_le

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicLowFrequency3D.low_frequencies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicLowFrequency3D.low_frequencies
