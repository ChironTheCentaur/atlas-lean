/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.IsotropicAmplitude3D

/-!
# Axiom Verification for `IsotropicAmplitude3D`
-/

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicAmplitude3D.Maj.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicAmplitude3D.Maj.mono

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicAmplitude3D.Maj.congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicAmplitude3D.Maj.congr

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicAmplitude3D.Maj.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicAmplitude3D.Maj.add

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicAmplitude3D.Maj.const_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicAmplitude3D.Maj.const_mul

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicAmplitude3D.Maj.nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicAmplitude3D.Maj.nonneg

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicAmplitude3D.cv_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicAmplitude3D.cv_nonneg

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicAmplitude3D.summable_cv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicAmplitude3D.summable_cv

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicAmplitude3D.Maj.mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicAmplitude3D.Maj.mul

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicAmplitude3D.exists_maj_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicAmplitude3D.exists_maj_smooth

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicAmplitude3D.ew_mul_ex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicAmplitude3D.ew_mul_ex

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicAmplitude3D.norm_integral_maj_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicAmplitude3D.norm_integral_maj_le

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicAmplitude3D.exists_amp_maj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicAmplitude3D.exists_amp_maj

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicAmplitude3D.maj_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicAmplitude3D.maj_product

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicAmplitude3D.exists_solutions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicAmplitude3D.exists_solutions

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicAmplitude3D.corrector_term_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicAmplitude3D.corrector_term_le

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicAmplitude3D.ez_mul_ez_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicAmplitude3D.ez_mul_ez_eq

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicAmplitude3D.norm_ew_mul_ew' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicAmplitude3D.norm_ew_mul_ew

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicAmplitude3D.exists_pairing_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicAmplitude3D.exists_pairing_bound
