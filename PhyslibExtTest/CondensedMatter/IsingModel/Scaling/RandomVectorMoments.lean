/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.RandomVectorMoments
public import Mathlib

/-!
# Tests for `Scaling.RandomVectorMoments`

Axiom audit (standard axioms only) and a use of the statements.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.RandomVectorMoments

/--
info: 'StatMech.RandomFunctional.exists_moment_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.RandomFunctional.exists_moment_le

/--
info: 'StatMech.RandomFunctional.stronglyMeasurable_of_inner' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.RandomFunctional.stronglyMeasurable_of_inner

open MeasureTheory StatMech.RandomFunctional

/-- One square: the bound is the moment bound of the single variable. -/
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → ℝ}
    (hi : Integrable (fun ω => Y ω ^ (2 * 2)) μ) (hb : ∫ ω, Y ω ^ (2 * 2) ∂μ ≤ 3 * 1 ^ 2) :
    ∫⁻ ω, ENNReal.ofReal ((Y ω ^ 2) ^ 2) ∂μ ≤ ENNReal.ofReal 3 := by
  simpa using integral_sum_sq_pow_le (μ := μ) (Finset.univ : Finset (Fin 1)) (Y := fun _ => Y)
    (q := fun _ => 1) (fun _ => one_pos) (c := 3) (by norm_num) (m := 2) (fun _ => hi) fun _ => hb

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.RandomVectorMoments
