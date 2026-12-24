/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawTwoSepEdge
public import Mathlib

/-!
# Tests for `Scaling.LawTwoSepEdge`

Axiom audit of the headlines (standard axioms only).
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawTwoSepEdge

open StatMech.Ising.Scaling.Law.TwoSep

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.coeFn_ins4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms coeFn_ins4

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.norm_sub_truncC_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms norm_sub_truncC_le

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.tendsto_insertion_trunc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms tendsto_insertion_trunc

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.ins4_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms ins4_mem

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.Dlim_coe_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms Dlim_coe_eq

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.EdgeData.smul_Dlim_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms EdgeData.smul_Dlim_eq

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.EdgeData.val_coeffE_g' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms EdgeData.val_coeffE_g

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.EdgeData.torusCoeff_edgeFn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms EdgeData.torusCoeff_edgeFn

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.EdgeData.edgeLim_eq_torusCoeff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms EdgeData.edgeLim_eq_torusCoeff

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.EdgeData.continuous_edgeFn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms EdgeData.continuous_edgeFn

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.EdgeData.support_edgeFn_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms EdgeData.support_edgeFn_subset

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.EdgeData.summable_norm_torusCoeff_edgeFn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms EdgeData.summable_norm_torusCoeff_edgeFn

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.blockFn_eq_integral_of_edgeData' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms blockFn_eq_integral_of_edgeData

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawTwoSepEdge
