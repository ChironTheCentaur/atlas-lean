/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LandauInterpolation3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.LandauInterpolation3D

/--
info: 'MathlibExt.Analysis.Scattering.LandauInterpolation3D.norm_sub_le_of_mem_segment'' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_sub_le_of_mem_segment'

/--
info: 'MathlibExt.Analysis.Scattering.LandauInterpolation3D.norm_sub_sub_fderiv_le_of_segment' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_sub_sub_fderiv_le_of_segment

/--
info: 'MathlibExt.Analysis.Scattering.LandauInterpolation3D.norm_fderiv_le_landau' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_fderiv_le_landau

/--
info: 'MathlibExt.Analysis.Scattering.LandauInterpolation3D.le_two_sqrt_add_of_forall_pos' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms le_two_sqrt_add_of_forall_pos

/--
info: 'MathlibExt.Analysis.Scattering.LandauInterpolation3D.le_two_sqrt_add_of_forall' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms le_two_sqrt_add_of_forall

/--
info: 'MathlibExt.Analysis.Scattering.LandauInterpolation3D.norm_fderiv_le_landau_sqrt' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_fderiv_le_landau_sqrt

/--
info: 'MathlibExt.Analysis.Scattering.LandauInterpolation3D.norm_fderiv_le_landau_sqrt_of_le' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_fderiv_le_landau_sqrt_of_le

/--
info: 'MathlibExt.Analysis.Scattering.LandauInterpolation3D.norm_fderiv_le_landau_annulus' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_fderiv_le_landau_annulus

/--
info: 'MathlibExt.Analysis.Scattering.LandauInterpolation3D.norm_fderiv_le_landau_eta' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_fderiv_le_landau_eta
