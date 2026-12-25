/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LensStabilityJoin3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.abs_inner_sub_le_of_sphere' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms abs_inner_sub_le_of_sphere

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.norm_sub_le_of_sphere' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_sub_le_of_sphere

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.norm_sub_le_of_lens_join' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_sub_le_of_lens_join

/--
info: 'MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D.norm_sub_le_above_exit' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_sub_le_above_exit
