/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawEqTwo
public import Mathlib

/-!
# Tests for `Scaling.LawEqTwo`

Controls:
* the truncation is not the identity (`truncC 1 2 ≠ 2`), so `toTruncBlocks.hV` really needs the
  bounded continuous cylinder function `truncBCF`, not the raw block;
* `qiuμ = 6/5 < 2` and `1 ≤ qiuμ`: the rate `4 qiuμ = 24/5 < 8` of #1202's `eqTwo` is reachable
  from `eq_two_law_contour` at `μ' = qiuμ`;

Axiom audit of 9 declarations.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawEqTwo

open Filter StatMech.Ising.Scaling.Law StatMech.Ising.Scaling.SlabInsertion
open StatMech.Ising.Scaling.AngularInduction

/-- Control: the truncation at level `1` moves `2`. -/
example : truncC 1 (2 : ℂ) ≠ 2 := by
  have hn : ‖(2 : ℂ)‖ = 2 := by simp
  rw [truncC, hn, max_eq_right (by norm_num)]
  norm_num

/-- Control: the rate of #1202's `eqTwo` is `4 qiuμ < 8`, with `1 ≤ qiuμ`. -/
example : 4 * qiuμ < 8 ∧ 1 ≤ qiuμ := ⟨by norm_num [qiuμ], one_le_qiuμ⟩

/--
info: 'StatMech.Ising.Scaling.Law.ContBlocks.coeFn_truncLp_lawBlk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.ContBlocks.coeFn_truncLp_lawBlk

/--
info: 'StatMech.Ising.Scaling.Law.ContBlocks.coeFn_truncLp_lawBlk'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.ContBlocks.coeFn_truncLp_lawBlk'

/--
info: 'StatMech.Ising.Scaling.Law.ContBlocks.toTruncBlocks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.ContBlocks.toTruncBlocks

/--
info: 'StatMech.Ising.Scaling.Law.norm_lawPairRS_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.norm_lawPairRS_le

/--
info: 'StatMech.Ising.Scaling.Law.SlabBlockData.lawPolarData' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SlabBlockData.lawPolarData

/--
info: 'StatMech.Ising.Scaling.Law.SlabBlockData.eLpNorm_B_le_four' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SlabBlockData.eLpNorm_B_le_four

/--
info: 'StatMech.Ising.Scaling.Law.eq_two_law' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.eq_two_law

/--
info: 'StatMech.Ising.Scaling.Law.eq_two_law_contour' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.eq_two_law_contour

/--
info: 'StatMech.Ising.Scaling.Law.one_le_qiuμ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.one_le_qiuμ

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawEqTwo
