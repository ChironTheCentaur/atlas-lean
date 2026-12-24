/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawSlab
public import Mathlib

/-!
# Tests for `Scaling.LawSlab`

Necessity control (backs the FALSE plant "drop the half-space hypothesis `hP`" of the gate):
reflection positivity is not automatic for functions that are not localized in a half-space. On the
two-point space with the swap `Θ` and `h = ±1`, `∫ h(Θx) h(x) = -2 < 0`.

Axiom audit of the headlines.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawSlab

open MeasureTheory StatMech.Ising.Scaling.LawSlab

/-- Control: without localization the reflection form can be negative. -/
example : ∫ x, (fun b : Bool => if b then (1 : ℝ) else -1) (!x) *
    (fun b : Bool => if b then (1 : ℝ) else -1) x ∂(Measure.dirac true + Measure.dirac false) < 0 := by
  rw [integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
    integral_dirac, integral_dirac]
  norm_num

/--
info: 'StatMech.Ising.Scaling.LawSlab.hadj_of_measurePreserving' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms hadj_of_measurePreserving

/--
info: 'StatMech.Ising.Scaling.LawSlab.lawRefl_nonneg_real' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms lawRefl_nonneg_real

/--
info: 'StatMech.Ising.Scaling.LawSlab.fact_halfV' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms fact_halfV

/--
info: 'StatMech.Ising.Scaling.LawSlab.insertion_mem_halfV' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms insertion_mem_halfV

/--
info: 'StatMech.Ising.Scaling.LawSlab.hadj_law' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms hadj_law

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawSlab
