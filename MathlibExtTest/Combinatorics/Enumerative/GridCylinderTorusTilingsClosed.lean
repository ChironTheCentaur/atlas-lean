/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.GridCylinderTorusTilingsClosed

/-!
# Axiom checks for `GridCylinderTorusTilingsClosed`
-/

open MetaMathlibExt

/-- info: 'MetaMathlibExt.rectangularGrid_r2_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rectangularGrid_r2_even

/-- info: 'MetaMathlibExt.rectangularGrid_r2_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rectangularGrid_r2_odd

/-- info: 'MetaMathlibExt.cylinder_r2_m_odd_n_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cylinder_r2_m_odd_n_even

/-- info: 'MetaMathlibExt.cylinder_r2_odd_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cylinder_r2_odd_odd

/-- info: 'MetaMathlibExt.rectangularTorus_r2_even_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rectangularTorus_r2_even_even

/-- info: 'MetaMathlibExt.rectangularTorus_r2_odd_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rectangularTorus_r2_odd_odd

/-- info: 'MetaMathlibExt.rectangularTorus_r2_even_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rectangularTorus_r2_even_odd

/-- info: 'MetaMathlibExt.rectangularTorus_r2_odd_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rectangularTorus_r2_odd_even

/-- info: 'MetaMathlibExt.squareTorus_r2_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms squareTorus_r2_odd

/-- info: 'MetaMathlibExt.squareTorus_r2_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms squareTorus_r2_even

/-- info: 'MetaMathlibExt.squareGrid_r_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms squareGrid_r_even

/-- info: 'MetaMathlibExt.squareGrid_r_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms squareGrid_r_odd

/-- info: 'MetaMathlibExt.squareGrid_r3_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms squareGrid_r3_even

/-- info: 'MetaMathlibExt.squareGrid_r3_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms squareGrid_r3_odd

/-- info: 'MetaMathlibExt.squareTorus_r_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms squareTorus_r_odd

/-- info: 'MetaMathlibExt.squareTorus_r_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms squareTorus_r_even

/-- info: 'MetaMathlibExt.squareTorus_r3_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms squareTorus_r3_odd

/-- info: 'MetaMathlibExt.squareTorus_r3_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms squareTorus_r3_even

/-- info: 'MetaMathlibExt.rectangularTorus_f_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rectangularTorus_f_even

/-- info: 'MetaMathlibExt.rectangularTorus_f_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rectangularTorus_f_odd

/-- info: 'MetaMathlibExt.rectangularTorus_r2f_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rectangularTorus_r2f_even

/-- info: 'MetaMathlibExt.rectangularTorus_r2f_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rectangularTorus_r2f_odd

/-- info: 'MetaMathlibExt.cylinder_r2f_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cylinder_r2f_odd

/-- info: 'MetaMathlibExt.squareGrid_r2f_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms squareGrid_r2f_odd

/-- info: 'MetaMathlibExt.squareTorus_f_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms squareTorus_f_even

/-- info: 'MetaMathlibExt.squareTorus_f_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms squareTorus_f_odd

/-- info: 'MetaMathlibExt.squareTorus_r2f_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms squareTorus_r2f_even

/-- info: 'MetaMathlibExt.squareTorus_r2f_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms squareTorus_r2f_odd

/-- info: 'MetaMathlibExt.squareGrid_rf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms squareGrid_rf

/-- info: 'MetaMathlibExt.squareGrid_r3f' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms squareGrid_r3f

/-- info: 'MetaMathlibExt.squareTorus_rf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms squareTorus_rf

/-- info: 'MetaMathlibExt.squareTorus_r3f' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms squareTorus_r3f

/-- info: 'MetaMathlibExt.fixedTilingCount_eq_orbit_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fixedTilingCount_eq_orbit_product

/-- info: 'MetaMathlibExt.cylinder_distinctTilings_burnside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cylinder_distinctTilings_burnside

/-- info: 'MetaMathlibExt.rectTorus_distinctTilings_burnside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rectTorus_distinctTilings_burnside

/-- info: 'MetaMathlibExt.squareTorus_distinctTilings_burnside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms squareTorus_distinctTilings_burnside
