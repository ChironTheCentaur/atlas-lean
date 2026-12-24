/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LimitFieldTempered
public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LimitFieldMixing
public import Mathlib

/-!
# Tests for `Scaling.LimitFieldTempered`

Axiom audit (standard axioms only) and a use of the statements.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LimitFieldTempered

/--
info: 'StatMech.Ising.Scaling.Field.denseRange_testL2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Field.denseRange_testL2

/--
info: 'StatMech.Ising.Scaling.Field.norm_dampedField_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Field.norm_dampedField_le

/--
info: 'StatMech.Ising.Scaling.Field.GlobalSecondMoment.exists_vector' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Field.GlobalSecondMoment.exists_vector

/--
info: 'StatMech.Ising.Scaling.Field.GlobalSecondMoment.exists_tempered' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StatMech.Ising.Scaling.Field.GlobalSecondMoment.exists_tempered

open MeasureTheory Filter Topology StatMech.Ising.Scaling.Field

/-- The hypotheses hold for every limit field in three dimensions, with one constant. -/
example : ∃ K : ℝ, 0 < K ∧ ∀ {φ : ℕ → ℕ} {μ : ProbabilityMeasure (Test 3 → ℝ)},
    IsFieldLimit φ μ → Tendsto φ atTop atTop →
      GlobalSecondMoment K (μ : Measure (Test 3 → ℝ)) := by
  obtain ⟨K, hK, hb⟩ := exists_second_moment_le
  exact ⟨K, hK, fun h hφ =>
    { linear := h.ae_linear hφ
      memLp := fun f => by simpa using h.memLp_prod hφ (k := 1) fun _ => f
      bound := hb h hφ }⟩

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LimitFieldTempered
