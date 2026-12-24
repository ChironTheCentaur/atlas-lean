/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.IsotropicExponentials3D

/-!
# Axiom Verification for `IsotropicExponentials3D`
-/

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicExponentials3D.exists_majorant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicExponentials3D.exists_majorant

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicExponentials3D.exists_cgo_large_majorant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicExponentials3D.exists_cgo_large_majorant

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicExponentials3D.weak_of_classical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicExponentials3D.weak_of_classical

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicExponentials3D.ez_mul_ew' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicExponentials3D.ez_mul_ew

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicExponentials3D.isoGrad_mul_ew' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicExponentials3D.isoGrad_mul_ew

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicExponentials3D.exists_exponentials' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicExponentials3D.exists_exponentials

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicExponentials3D.ball_subset_boxSetND' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicExponentials3D.ball_subset_boxSetND

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicExponentials3D.exists_solution_estimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicExponentials3D.exists_solution_estimate
