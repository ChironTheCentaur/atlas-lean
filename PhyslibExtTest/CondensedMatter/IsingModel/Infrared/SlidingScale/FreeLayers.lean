/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Infrared.SlidingScale.FreeLayers
public import Mathlib

/-!
# Tests for `Infrared.SlidingScale.FreeLayers`

Axiom audit (standard axioms only) and a use of the statements.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Infrared.SlidingScale.FreeLayers

/--
info: 'StatMech.Ising.Infrared.SlidingScale.integral_spin_mul_spin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Infrared.SlidingScale.integral_spin_mul_spin

/--
info: 'StatMech.Ising.Infrared.SlidingScale.layerRP_site' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Infrared.SlidingScale.layerRP_site

/--
info: 'StatMech.Ising.Infrared.SlidingScale.layerRP_bond' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Infrared.SlidingScale.layerRP_bond

/--
info: 'StatMech.Ising.Infrared.SlidingScale.layerRP_diag' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Infrared.SlidingScale.layerRP_diag

open StatMech.Ising.Infrared.SlidingScale in
/-- The layers over `x_0 = v_0` pass through the diagonal. -/
example : layerPt (fun v : Fin 2 → ℤ => v 0) 0 ![3, 5] = ![3, 3, 5] := by
  funext i; fin_cases i <;> rfl

end PhyslibExtTest.CondensedMatter.IsingModel.Infrared.SlidingScale.FreeLayers
