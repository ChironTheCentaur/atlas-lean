/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawSmearedField
public import Mathlib

/-!
# Tests for `Scaling.LawSmearedField`

Axiom audit of the headlines (standard axioms only).
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawSmearedField

open StatMech.Ising.Scaling.LawL4

/--
info: 'StatMech.Ising.Scaling.LawL4.latticeField_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms latticeField_sum

/--
info: 'StatMech.Ising.Scaling.LawL4.latticeField_moment_le_cube' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms latticeField_moment_le_cube

/--
info: 'StatMech.Ising.Scaling.LawL4.lintegral_abs_combo_rpow_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms lintegral_abs_combo_rpow_le

/--
info: 'StatMech.Ising.Scaling.LawL4.eLpNorm_combo_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms eLpNorm_combo_le

/--
info: 'StatMech.Ising.Scaling.LawL4.eLpNorm_sub_eval_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms eLpNorm_sub_eval_le

/--
info: 'StatMech.Ising.Scaling.LawL4.memLp_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms memLp_eval

/--
info: 'StatMech.Ising.Scaling.LawL4.tendsto_smeared' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms tendsto_smeared

/--
info: 'StatMech.Ising.Scaling.LawL4.eLpNorm_sub_smeared_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms eLpNorm_sub_smeared_le

/--
info: 'StatMech.Ising.Scaling.LawL4.memLp_smeared' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms memLp_smeared

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawSmearedField
