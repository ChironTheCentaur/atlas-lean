/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.SmearedCorrelation

/-! Tests for `SmearedCorrelation` (Qiu `sec:raw` piece 3e-3b): the one-point smeared spin at a
single offset, the empty split, and an axiom audit of the headlines. -/

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.SmearedCorrelation

open StatMech.Ising.Scaling.SmearedCorrelation StatMech.Lattice StatMech.Ising
open MeasureTheory

variable {d : ℕ}

/-- A single-offset coefficient `Finsupp.single 0 1` gives the plain spin at the centre. -/
example (Y : Site d) (ω : StatMech.ConfigSpace (Site d)) :
    smAt Y (Finsupp.single 0 1) ω = ((spin ω Y : ℝ) : ℂ) := by
  rw [smAt_apply]; simp

/--
info: 'StatMech.Ising.Scaling.SmearedCorrelation.integral_prod_smAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.SmearedCorrelation.integral_prod_smAt

/--
info: 'StatMech.Ising.Scaling.SmearedCorrelation.integral_prod_smAt_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.SmearedCorrelation.integral_prod_smAt_shift

/--
info: 'StatMech.Ising.Scaling.SmearedCorrelation.iterate_U'_refl_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.SmearedCorrelation.iterate_U'_refl_mem

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.SmearedCorrelation
