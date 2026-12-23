/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.CriticalTwoPointTightness
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Scaling.CriticalTwoPointTightness`

* The block bound, doubling bound and local mass bound in `d = 3`.
* Axiom audit of every headline.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.CriticalTwoPointTightness

open StatMech.Ising.Scaling

/-- The local mass bound for the critical 3D two-point measures: `μ_R([-1, 1]^3) ≤ 6^3`. -/
example {R : ℕ} (hR : 2 ≤ R) :
    boxSum (critG 3) (1 * R) / boxSum (critG 3) R ≤ (6 : ℝ) ^ 3 := by
  simpa using critical_boxMass_le (d := 3) (by norm_num) hR 1

/-- The block bound for the critical 3D two-point function. -/
example (b : Fin 3 → ℤ) :
    ∑ z ∈ symBox 3 1, critG 3 (b + z) ≤ 2 ^ 3 * boxSum (critG 3) 2 := by
  simpa using critical_block_sum_le (d := 3) (by norm_num) le_rfl b

/-- The critical 3D box sum diverges. -/
example : Filter.Tendsto (fun R : ℕ => boxSum (critG 3) R) Filter.atTop Filter.atTop :=
  critical_boxSum_tendsto_atTop (by norm_num)

/-! ## Axiom audit -/

/--
info: 'StatMech.Ising.Scaling.criticalTwoPoint_isPosDefKernel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms criticalTwoPoint_isPosDefKernel

/--
info: 'StatMech.Ising.Scaling.critical_boxMass_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms critical_boxMass_le

/--
info: 'StatMech.Ising.Scaling.critical_originMass_tendsto_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms critical_originMass_tendsto_zero

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.CriticalTwoPointTightness
