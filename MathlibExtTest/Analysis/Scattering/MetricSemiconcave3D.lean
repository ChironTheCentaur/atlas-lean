/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.MetricSemiconcave3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.MetricSemiconcave3D

/--
info: 'MathlibExt.Analysis.Scattering.MetricSemiconcave3D.norm_planeRot' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_planeRot

/--
info: 'MathlibExt.Analysis.Scattering.MetricSemiconcave3D.planeRot_self' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms planeRot_self

/--
info: 'MathlibExt.Analysis.Scattering.MetricSemiconcave3D.hasDerivAt_planeRot_comp' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hasDerivAt_planeRot_comp

/--
info: 'MathlibExt.Analysis.Scattering.MetricSemiconcave3D.exists_rotSpeed_taylor' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_rotSpeed_taylor

/--
info: 'MathlibExt.Analysis.Scattering.MetricSemiconcave3D.exists_riemDist_upper_rotated' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_riemDist_upper_rotated

/--
info: 'MathlibExt.Analysis.Scattering.MetricSemiconcave3D.exists_riemDist_upper_sphere' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_riemDist_upper_sphere
