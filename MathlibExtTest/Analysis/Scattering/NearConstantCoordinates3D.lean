/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NearConstantCoordinates3D

/-!
# Axiom Verification for `NearConstantCoordinates3D`
-/

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantCoordinates3D.vecOf_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantCoordinates3D.vecOf_apply

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantCoordinates3D.contDiff_vecOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantCoordinates3D.contDiff_vecOf

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantCoordinates3D.norm_iteratedFDeriv_vecOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantCoordinates3D.norm_iteratedFDeriv_vecOf

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantCoordinates3D.mem_closedBox3_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantCoordinates3D.mem_closedBox3_iff

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantCoordinates3D.exists_cubeDiffeo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantCoordinates3D.exists_cubeDiffeo

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantCoordinates3D.small_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantCoordinates3D.small_deriv

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantCoordinates3D.jac_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantCoordinates3D.jac_eq

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantCoordinates3D.mSmall_push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantCoordinates3D.mSmall_push

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantCoordinates3D.weak_div_of_contDiff_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantCoordinates3D.weak_div_of_contDiff_one

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantCoordinates3D.divFree_push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantCoordinates3D.divFree_push

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantCoordinates3D.integral_ofReal_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantCoordinates3D.integral_ofReal_mul

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantCoordinates3D.isWeakDivFree_ofReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantCoordinates3D.isWeakDivFree_ofReal
