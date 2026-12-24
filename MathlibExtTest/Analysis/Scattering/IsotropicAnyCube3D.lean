/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.IsotropicAnyCube3D

/-!
# Axiom Verification for `IsotropicAnyCube3D`
-/

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicAnyCube3D.exists_pos_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicAnyCube3D.exists_pos_le

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicAnyCube3D.exists_one_le_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicAnyCube3D.exists_one_le_bound

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicAnyCube3D.abs_pd_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicAnyCube3D.abs_pd_le

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicAnyCube3D.flux_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicAnyCube3D.flux_lower

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicAnyCube3D.exists_weakPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicAnyCube3D.exists_weakPair

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicAnyCube3D.closedBox_subset_closedBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicAnyCube3D.closedBox_subset_closedBall

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicAnyCube3D.exists_push_eq_any_cube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicAnyCube3D.exists_push_eq_any_cube

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicAnyCube3D.local_uniqueness_any_cube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicAnyCube3D.local_uniqueness_any_cube
