/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LensStabilityPure3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.LensStabilityPure3D

/--
info: 'MathlibExt.Analysis.Scattering.LensStabilityPure3D.abs_le_of_two_sided' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms abs_le_of_two_sided

/--
info: 'MathlibExt.Analysis.Scattering.LensStabilityPure3D.abs_sub_le_of_upper_lower' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms abs_sub_le_of_upper_lower

/--
info: 'MathlibExt.Analysis.Scattering.LensStabilityPure3D.eq_deriv_of_le_of_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eq_deriv_of_le_of_eq

/--
info: 'MathlibExt.Analysis.Scattering.LensStabilityPure3D.norm_sub_le_of_tangential' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_sub_le_of_tangential
