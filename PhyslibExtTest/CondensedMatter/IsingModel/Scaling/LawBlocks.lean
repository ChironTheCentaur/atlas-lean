/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawBlocks
public import Mathlib

/-!
# Tests for `Scaling.LawBlocks`

Necessity controls (each backs a FALSE plant of the gate):
* the slab width must not exceed the shift, `w ≤ h`: with `h = 1`, `w = 3/2` the slabs of
  factors `1` (`(h, h+w)`) and `2` (`(3h-w, 3h)`) share the point `2`;
* the slab must be open at the mirror: closed slabs `[0, h]`, `[h, 2h]` share `L = h`;
* the reflected block carries `-i`: `conj (a + i b) = a - i b ≠ a + i b` for `b ≠ 0`.

Non-vacuity: `slabBlockData_coord` (a nonzero tent block for every coordinate mirror), and its
`ContBlocks` with the shift identity `hrel`.

Axiom audit of twenty declarations.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawBlocks

open StatMech.Ising.Scaling.Law StatMech.Ising.Scaling.Transfer

/-- Control: `w > h` makes the slabs of factors `1` and `2` overlap. -/
example : ∃ t : ℝ, (1 < t ∧ t < 1 + 3 / 2) ∧ (3 * 1 - 3 / 2 < t ∧ t < 3 * 1) :=
  ⟨2, by norm_num, by norm_num⟩

/-- Control: closed slabs touch at the shifted mirror. -/
example : ∃ t : ℝ, (0 ≤ t ∧ t ≤ 1) ∧ (1 ≤ t ∧ t ≤ 2) := ⟨1, by norm_num, by norm_num⟩

/-- Control: conjugation flips the imaginary part. -/
example : (starRingEnd ℂ) (1 + Complex.I * 1) ≠ 1 + Complex.I * 1 := by
  intro h
  have := congrArg Complex.im h
  norm_num at this

/-- Non-vacuity: the tent is a nonzero slab test. -/
example {d : ℕ} (i : Fin d) : (slabTent i).f (tentCentre i) ≠ 0 := slabTent_ne_zero i

/-- Non-vacuity: slab block data exist for every coordinate mirror, with a `ContBlocks`. -/
example {d : ℕ} [StatMech.Ising.Scaling.MomentScales d] [Fact (2 < d)] (i : Fin d) (j : ℕ) :
    ((slabBlockData_coord i).toContBlocks).π (0, 0)
        ((suppRefl (Polar.sumBase (fun _ : Unit => slabTent i)) (ChartMirror.coord i)).θ
          (((slabBlockData_coord i).toContBlocks).σ (0, 0) j)) =
      (suppRefl (Polar.sumBase (fun _ : Unit => slabTent i)) (ChartMirror.coord i)).θ j :=
  ((slabBlockData_coord i).toContBlocks).hrel (0, 0) j

/--
info: 'StatMech.Ising.Scaling.Transfer.ChartMirror.L_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Transfer.ChartMirror.L_add

/--
info: 'StatMech.Ising.Scaling.Transfer.ChartMirror.L_tau' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Transfer.ChartMirror.L_tau

/--
info: 'StatMech.Ising.Scaling.Transfer.ChartMirror.tau_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Transfer.ChartMirror.tau_add

/--
info: 'StatMech.Ising.Scaling.Law.L_chainG_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.L_chainG_mem

/--
info: 'StatMech.Ising.Scaling.Law.norm_chainG_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.norm_chainG_zero

/--
info: 'StatMech.Ising.Scaling.Law.suppFamily_A_σ_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.suppFamily_A_σ_le

/--
info: 'StatMech.Ising.Scaling.Law.SlabBlockData.supp_chainIdx' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SlabBlockData.supp_chainIdx

/--
info: 'StatMech.Ising.Scaling.Law.SlabBlockData.disjoint_of_slabs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SlabBlockData.disjoint_of_slabs

/--
info: 'StatMech.Ising.Scaling.Law.SlabBlockData.σB_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SlabBlockData.σB_mem

/--
info: 'StatMech.Ising.Scaling.Law.SlabBlockData.πB_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SlabBlockData.πB_mem

/--
info: 'StatMech.Ising.Scaling.Law.SlabBlockData.chainIdx_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SlabBlockData.chainIdx_mem

/--
info: 'StatMech.Ising.Scaling.Law.SlabBlockData.hrel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SlabBlockData.hrel

/--
info: 'StatMech.Ising.Scaling.Law.SlabBlockData.toContBlocks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SlabBlockData.toContBlocks

/--
info: 'StatMech.Ising.Scaling.Law.SlabBlockData.chainFactor_slabBlocks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SlabBlockData.chainFactor_slabBlocks

/--
info: 'StatMech.Ising.Scaling.Law.SlabBlockData.chainIdx_A_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SlabBlockData.chainIdx_A_le

/--
info: 'StatMech.Ising.Scaling.Law.SlabBlockData.hsum_slabBlocks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SlabBlockData.hsum_slabBlocks

/--
info: 'StatMech.Ising.Scaling.Law.SlabBlockData.polar_slabBlocks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SlabBlockData.polar_slabBlocks

/--
info: 'StatMech.Ising.Scaling.Law.slabTent_slab' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.slabTent_slab

/--
info: 'StatMech.Ising.Scaling.Law.slabTent_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.slabTent_ne_zero

/--
info: 'StatMech.Ising.Scaling.Law.slabBlockData_coord' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.slabBlockData_coord

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawBlocks
