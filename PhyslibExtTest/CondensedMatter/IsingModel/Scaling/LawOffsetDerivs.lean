/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawOffsetDerivs
public import Mathlib

/-!
# Tests for `Scaling.LawOffsetDerivs`

Axiom audit of the headlines (standard axioms only).
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawOffsetDerivs

open StatMech.Ising.Scaling.LawL4

/--
info: 'StatMech.Ising.Scaling.LawL4.abs_iterD_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms abs_iterD_le

/--
info: 'StatMech.Ising.Scaling.LawL4.exists_diffQuot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms exists_diffQuot

/--
info: 'StatMech.Ising.Scaling.LawL4.hasDerivAtAllLp_offProd_snd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms hasDerivAtAllLp_offProd_snd

/--
info: 'StatMech.Ising.Scaling.LawL4.hasDerivAtAllLp_offProd_fst' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms hasDerivAtAllLp_offProd_fst

/--
info: 'StatMech.Ising.Scaling.LawL4.eLpNorm_prod_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms eLpNorm_prod_le

/--
info: 'StatMech.Ising.Scaling.LawL4.continuous_offDer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms continuous_offDer

/--
info: 'StatMech.Ising.Scaling.LawL4.norm_offDer_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms norm_offDer_le

/--
info: 'StatMech.Ising.Scaling.LawL4.offsetDerivs_cutoff_box' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms offsetDerivs_cutoff_box

/--
info: 'StatMech.Ising.Scaling.LawL4.offsetDerivs_offU' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms offsetDerivs_offU

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawOffsetDerivs
