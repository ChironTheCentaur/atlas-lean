/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawSmearedModel
public import Mathlib

/-!
# Tests for `Scaling.LawSmearedModel`

Axiom audit of the identification of model vectors with products of smeared fields (R4).
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawSmearedModel

open StatMech.Ising.Scaling.Law

/--
info: 'StatMech.Ising.Scaling.Law.exists_famSeq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms exists_famSeq

/--
info: 'StatMech.Ising.Scaling.Law.famSeq_isSupp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms famSeq_isSupp

/--
info: 'StatMech.Ising.Scaling.Law.tendsto_isingVec_famSeq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms tendsto_isingVec_famSeq

/--
info: 'StatMech.Ising.Scaling.Law.tendsto_monoL2_famSeq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms tendsto_monoL2_famSeq

/--
info: 'StatMech.Ising.Scaling.Law.mem_halfV_smearedProdL4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms mem_halfV_smearedProdL4

/--
info: 'StatMech.Ising.Scaling.Law.toLawSuppₗᵢ_eq_smeared' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms toLawSuppₗᵢ_eq_smeared

/--
info: 'StatMech.Ising.Scaling.Law.toLawSuppₗᵢ_eq_smeared_boxes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms toLawSuppₗᵢ_eq_smeared_boxes

/--
info: 'StatMech.Ising.Scaling.Law.chartToLawEₗᵢ_hvec_smeared' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms chartToLawEₗᵢ_hvec_smeared

/--
info: 'StatMech.Ising.Scaling.Law.chartToLawEₗᵢ_hvec_smeared'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms chartToLawEₗᵢ_hvec_smeared'

/--
info: 'StatMech.Ising.Scaling.Law.goodTests_offTest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms goodTests_offTest

/--
info: 'StatMech.Ising.Scaling.Law.offW' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms offW

/--
info: 'StatMech.Ising.Scaling.Law.mem_halfV_offU' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms mem_halfV_offU

/--
info: 'StatMech.Ising.Scaling.Law.offW_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms offW_eq

/--
info: 'StatMech.Ising.Scaling.Law.offW_eq_translate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms offW_eq_translate

/--
info: 'StatMech.Ising.Scaling.Law.isSuppDense_qiuTower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms isSuppDense_qiuTower

/--
info: 'StatMech.Ising.Scaling.Law.offW_qiuTower_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms offW_qiuTower_eq

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawSmearedModel
