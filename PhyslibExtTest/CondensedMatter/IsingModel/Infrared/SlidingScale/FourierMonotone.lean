/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Infrared.SlidingScale.FourierMonotone
public import Mathlib

/-!
# Tests for `Infrared.SlidingScale.FourierMonotone`

Axiom audit (standard axioms only) and a use of the statements.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Infrared.SlidingScale.FourierMonotone

/--
info: 'StatMech.Ising.Infrared.SlidingScale.shat_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Infrared.SlidingScale.shat_nonneg

/--
info: 'StatMech.Ising.Infrared.SlidingScale.shat_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Infrared.SlidingScale.shat_mono

/--
info: 'StatMech.Ising.Infrared.SlidingScale.shat_mul_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Infrared.SlidingScale.shat_mul_mono

/--
info: 'StatMech.Ising.Infrared.SlidingScale.shat_half' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Infrared.SlidingScale.shat_half

/--
info: 'StatMech.Ising.Infrared.SlidingScale.shat_axis_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Infrared.SlidingScale.shat_axis_le

open StatMech.Ising.Infrared.SlidingScale StatMech.Ising.Triviality in
/-- The transform is largest at zero momentum. -/
example {β : ℝ} (hβ : 0 ≤ β) (hS : Summable (freePhysTwoPoint 3 β)) (q : Fin 3 → ℝ) :
    shat 3 β q ≤ shat 3 β 0 :=
  shat_mono hβ hS fun i => by simpa using Real.cos_le_one (q i)

end PhyslibExtTest.CondensedMatter.IsingModel.Infrared.SlidingScale.FourierMonotone
