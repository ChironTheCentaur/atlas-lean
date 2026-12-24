/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Infrared.SlidingScale.LayerSums
public import Mathlib

/-!
# Tests for `Infrared.SlidingScale.LayerSums`

Axiom audit (standard axioms only) and a use of the statements.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Infrared.SlidingScale.LayerSums

/--
info: 'StatMech.Ising.Infrared.SlidingScale.hankel_layerSum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Infrared.SlidingScale.hankel_layerSum

/--
info: 'StatMech.Ising.Infrared.SlidingScale.tsum_layers' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Infrared.SlidingScale.tsum_layers

open StatMech.Ising.Infrared.SlidingScale in
/-- At zero momentum the layer sum is the plain sum over the layer. -/
example (Φ : ℕ → (Fin 2 → ℤ) → ℝ) (n : ℕ) : layerSum Φ 0 0 n = ∑' v, Φ n v := by
  simp [layerSum, dotZ]

end PhyslibExtTest.CondensedMatter.IsingModel.Infrared.SlidingScale.LayerSums
