/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LimitField
public import Mathlib

/-!
# Tests for `Scaling.LimitField`

Axiom audit (standard axioms only) and a use of the statements.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LimitField

/--
info: 'StatMech.Ising.Scaling.Field.eq_of_expSum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Field.eq_of_expSum

/--
info: 'StatMech.Ising.Scaling.Field.IsFieldLimit.unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Field.IsFieldLimit.unique

/--
info: 'StatMech.Ising.Scaling.Field.exists_isFieldLimit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Field.exists_isFieldLimit

open MeasureTheory Filter StatMech.Ising.Scaling.Field in
/-- Two limit fields along the same scales are equal, also when one is taken along a subsequence. -/
example {φ θ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) (hθ : Tendsto θ atTop atTop)
    {μ ν : ProbabilityMeasure (Test 3 → ℝ)} (hμ : IsFieldLimit φ μ)
    (hν : IsFieldLimit (φ ∘ θ) ν) : μ = ν :=
  IsFieldLimit.unique (hφ.comp hθ) (fun k f G => (hμ k f G).comp hθ) hν

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LimitField
