/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.DistanceDefectOuter3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.DistanceDefectOuter3D

/--
info: 'MathlibExt.Analysis.Scattering.DistanceDefectOuter3D.riemDist_outer_le_add' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms riemDist_outer_le_add

/--
info: 'MathlibExt.Analysis.Scattering.DistanceDefectOuter3D.riemDist_inner_le_riemCurveLen' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms riemDist_inner_le_riemCurveLen

/--
info: 'MathlibExt.Analysis.Scattering.DistanceDefectOuter3D.abs_riemDist_outer_sub_le_hyp' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms abs_riemDist_outer_sub_le_hyp

/--
info: 'MathlibExt.Analysis.Scattering.DistanceDefectOuter3D.distanceDefectHyp_hyp' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms distanceDefectHyp_hyp
