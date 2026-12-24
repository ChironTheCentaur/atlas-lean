/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawTwoSepPair
public import Mathlib

/-!
# Tests for `Scaling.LawTwoSepPair`

Axiom audit of every declaration (standard axioms only).
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawTwoSepPair

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.PlanarDensity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.PlanarDensity

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.exists_planarDensity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.exists_planarDensity

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.OffsetCut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.OffsetCut

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.exists_offsetCut' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.exists_offsetCut

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.OffsetCut.ker' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.OffsetCut.ker

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.OffsetCut.contDiff_ker' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.OffsetCut.contDiff_ker

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.OffsetCut.support_ker' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.OffsetCut.support_ker

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.MirrorFrame.side' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.MirrorFrame.side

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.MirrorFrame.left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.MirrorFrame.left

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.MirrorFrame.right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.MirrorFrame.right

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.IsQiuBlock' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.IsQiuBlock

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.exists_isQiuPair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.exists_isQiuPair

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.exists_offsetBox_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.exists_offsetBox_pair

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.twoSepIdentity_evenQ_of_offW' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.twoSepIdentity_evenQ_of_offW

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.mirrorCoord' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.mirrorCoord

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.mirrorDiag' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.mirrorDiag

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.mirrorCoord_α' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.mirrorCoord_α

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.mirrorDiag_α' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.mirrorDiag_α

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.MirrorFrame.realVec_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.MirrorFrame.realVec_shift

/--
info: 'StatMech.Ising.Scaling.Law.TwoSep.isQiuBlock_qiuFamData' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.TwoSep.isQiuBlock_qiuFamData

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawTwoSepPair

namespace StatMech.Ising.Scaling.Law.TwoSep

open scoped Real

/-! The two frames asked by `twoSepIdentity_evenQ_qiu`, and the scales of their blocks. -/

example {i j : Fin 3} (hij : i ≠ j) :
    (mirrorCoord hij).α = 0 ∧ (mirrorCoord hij).κ = 1 := ⟨rfl, rfl⟩

example {i j : Fin 3} (hij : i ≠ j) :
    (mirrorDiag hij).α = -(π / 4) ∧ (mirrorDiag hij).κ = √2 := ⟨rfl, rfl⟩

/-- Densities and cutoffs exist for every radius `0 < r < 1`: the hypotheses are not vacuous. -/
example {r : ℝ} (h0 : 0 < r) (h1 : r < 1) : Nonempty (PlanarDensity r × OffsetCut r) :=
  let ⟨P⟩ := exists_planarDensity h0
  let ⟨X⟩ := exists_offsetCut h0 h1
  ⟨(P, X)⟩

end StatMech.Ising.Scaling.Law.TwoSep
