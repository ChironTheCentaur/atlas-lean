/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.ContinuumOSRotation

/-! Tests for `ContinuumOSRotation` (rung M4c, parts b2-inst and b3): chart rotations for the two
mirrors, the rotated test tower, the Gram form, and the axiom audit of the headlines. -/

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.ContinuumOSRotation

open StatMech.Ising.Scaling.Transfer

/-- Both chart rotations exist in dimension 3 (mirrors `x₀ = 0` and `x₀ = x₁`). -/
noncomputable example : ChartRot (coordReal (0 : Fin 3)) := coordRot (j := 1) (by decide)
noncomputable example : ChartRot (diagReal (show (0 : Fin 3) ≠ 1 by decide)) := diagRot _

/-- `planeRot` is a genuine rotation: a quarter turn of the `(0, 1)` plane sends `e₀` to `e₁`. -/
example : planeRot (0 : Fin 3) 1 (Real.pi / 2) (Pi.single 0 1) = Pi.single 1 1 := by
  funext l
  fin_cases l <;> simp [planeRot, Real.cos_pi_div_two, Real.sin_pi_div_two]

/-- Non-vacuity of the rotation hypothesis: the order-`0` case (empty outer groups, `m = 0`, the
base of Qiu's induction) holds for every moment functional. -/
example {d : ℕ} (M : (k : ℕ) → (Fin k → ℕ) → (Fin k → (Fin d → ℝ) → ℝ) → ℝ)
    (rot : ℝ → (Fin d → ℝ) → (Fin d → ℝ)) : RotInvariantSep M rot 0 := by
  intro N h θ _ _ _ _ _
  congr 1
  funext i; exact i.elim0

/--
info: 'StatMech.Ising.Scaling.Transfer.inner_rotTower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms inner_rotTower

/--
info: 'StatMech.Ising.Scaling.Transfer.stripData_rotTower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms stripData_rotTower

/--
info: 'StatMech.Ising.Scaling.Transfer.towerVec_rotTower_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms towerVec_rotTower_zero

/--
info: 'StatMech.Ising.Scaling.Transfer.rotTower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms rotTower

/--
info: 'StatMech.Ising.Scaling.Transfer.coordRot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms coordRot

/--
info: 'StatMech.Ising.Scaling.Transfer.diagRot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms diagRot

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.ContinuumOSRotation
