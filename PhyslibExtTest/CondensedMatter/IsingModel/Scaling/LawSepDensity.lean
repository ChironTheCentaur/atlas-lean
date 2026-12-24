/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawSepDensity
public import Mathlib

/-!
# Tests for `Scaling.LawSepDensity`

Axiom audit of the headlines (standard axioms only), and a non-vacuity check of `PlanarFrame`.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawSepDensity

open StatMech.Ising.Scaling.Law.SepBlock

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.exists_isSepDensity_of_separatedDensity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms exists_isSepDensity_of_separatedDensity

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.eq_zero_of_integral_tents' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms eq_zero_of_integral_tents

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.sepTests_tent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms sepTests_tent

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.IsSepDensity.comp_isometry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms IsSepDensity.comp_isometry

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.IsSepDensity.translate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms IsSepDensity.translate

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.lineMoment' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms lineMoment

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.lineQ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms lineQ

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.PlanarFrame.perp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms PlanarFrame.perp

/-- The coordinate frame of `ℝ³` is a `PlanarFrame` (non-vacuity). -/
noncomputable example : PlanarFrame 3 where
  L := LinearMap.proj 0
  Y := LinearMap.proj 1
  e := Pi.single 0 1
  u := Pi.single 1 1
  L_e := by simp
  L_u := by simp
  Y_e := by simp
  Y_u := by simp

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawSepDensity
