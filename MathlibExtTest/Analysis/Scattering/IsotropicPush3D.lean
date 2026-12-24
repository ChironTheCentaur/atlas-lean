/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.IsotropicPush3D

/-!
# Axiom Verification for `IsotropicPush3D`
-/

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicPush3D.weak_div_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicPush3D.weak_div_ball

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicPush3D.isRealSol_of_pointwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicPush3D.isRealSol_of_pointwise

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicPush3D.gradVec_comp_F' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicPush3D.gradVec_comp_F

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicPush3D.integral_push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicPush3D.integral_push

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicPush3D.weak_eq_push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicPush3D.weak_eq_push

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicPush3D.inGauge_push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicPush3D.inGauge_push

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicPush3D.small_mul_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicPush3D.small_mul_one

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicPush3D.exists_normal_form_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicPush3D.exists_normal_form_inverse

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicPush3D.exists_normal_form' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicPush3D.exists_normal_form
