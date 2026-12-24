/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Infrared.SlidingScale.Plancherel
public import Mathlib

/-!
# Tests for `Infrared.SlidingScale.Plancherel`

Axiom audit (standard axioms only) and a use of the statements.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Infrared.SlidingScale.Plancherel

/--
info: 'StatMech.Ising.Infrared.SlidingScale.integral_re_trig' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Infrared.SlidingScale.integral_re_trig

/--
info: 'StatMech.Ising.Infrared.SlidingScale.trig_latLap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Infrared.SlidingScale.trig_latLap

/--
info: 'StatMech.Ising.Infrared.SlidingScale.pairing_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Infrared.SlidingScale.pairing_sq_le

/--
info: 'StatMech.Ising.Infrared.SlidingScale.quadForm_eq_integral' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Infrared.SlidingScale.quadForm_eq_integral

open StatMech.Ising.Infrared.SlidingScale in
/-- The Laplacian of `x²` on `ℤ` is `2`. -/
example (x : Fin 1 → ℤ) : latLap (fun x : Fin 1 → ℤ => (x 0 : ℝ) ^ 2) x = 2 := by
  simp only [latLap, Fin.sum_univ_one, Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
  push_cast; ring

end PhyslibExtTest.CondensedMatter.IsingModel.Infrared.SlidingScale.Plancherel
