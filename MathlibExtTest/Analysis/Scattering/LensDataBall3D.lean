/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LensDataBall3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.LensDataBall3D

/--
info: 'MathlibExt.Analysis.Scattering.LensDataBall3D.norm_lt_of_touchFree' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_lt_of_touchFree

/--
info: 'MathlibExt.Analysis.Scattering.LensDataBall3D.riemDist_eq_of_lensDataLE' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms riemDist_eq_of_lensDataLE

/--
info: 'MathlibExt.Analysis.Scattering.LensDataBall3D.riemDist_eq_of_sameLensData' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms riemDist_eq_of_sameLensData

/--
info: 'MathlibExt.Analysis.Scattering.LensDataBall3D.inner_pos_of_exit' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inner_pos_of_exit

/--
info: 'MathlibExt.Analysis.Scattering.LensDataBall3D.inner_neg_of_entry' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inner_neg_of_entry

/--
info: 'MathlibExt.Analysis.Scattering.LensDataBall3D.lensDataLE_of_riemDist_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lensDataLE_of_riemDist_eq
