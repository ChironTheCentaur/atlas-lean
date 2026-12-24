/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawTwoSep
public import Mathlib

/-!
# Tests for `Scaling.LawTwoSep`

Axiom audit of the headlines (standard axioms only).
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawTwoSep

open StatMech.Ising.Scaling.Law.TwoSep

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.torusChar_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms torusChar_mul

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.torusChar_append' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms torusChar_append

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.torusChar_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms torusChar_split

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.hasSum_torusCoeff_triProd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms hasSum_torusCoeff_triProd

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.hasSum_torusCoeff_pairFn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms hasSum_torusCoeff_pairFn

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.tsum_term_eq_diag' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms tsum_term_eq_diag

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.setIntegral_diag_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms setIntegral_diag_eq

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.hasSum_dyadic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms hasSum_dyadic

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.qiuKernelU_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms qiuKernelU_eq

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.blockFn_eq_integral' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms blockFn_eq_integral

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.twoSepIdentity_of_blocks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms twoSepIdentity_of_blocks

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawTwoSep
