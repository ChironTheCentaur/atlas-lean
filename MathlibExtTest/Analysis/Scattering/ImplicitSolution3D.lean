/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ImplicitSolution3D

/-!
# Axiom Verification for `ImplicitSolution3D`
-/

/-- info: 'MathlibExt.Analysis.Scattering.ImplicitSolution3D.scale_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ImplicitSolution3D.scale_apply

/-- info: 'MathlibExt.Analysis.Scattering.ImplicitSolution3D.norm_scale_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ImplicitSolution3D.norm_scale_le

/-- info: 'MathlibExt.Analysis.Scattering.ImplicitSolution3D.exists_quadratic_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ImplicitSolution3D.exists_quadratic_bound

/-- info: 'MathlibExt.Analysis.Scattering.ImplicitSolution3D.exists_cutoff_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ImplicitSolution3D.exists_cutoff_bound

/-- info: 'MathlibExt.Analysis.Scattering.ImplicitSolution3D.exists_implicit_solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ImplicitSolution3D.exists_implicit_solution
