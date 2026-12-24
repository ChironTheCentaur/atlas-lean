/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.AngularMirrorData
public import Mathlib

/-!
# Tests for `Scaling.AngularMirrorData`

Axiom audit of the headlines (standard axioms only), and the `mirror` field of
`AngularFinal.PinnedOpen` filled by `mirror_ising`.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.AngularMirrorData

open StatMech.Ising.Scaling.AngularInduction StatMech.Ising.Scaling.Transfer

/--
info: 'StatMech.Ising.Scaling.AngularInduction.isingMoment_perm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.AngularInduction.isingMoment_perm

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.IsSepDensity.perm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.IsSepDensity.perm

/--
info: 'StatMech.Ising.Scaling.AngularInduction.rot_eq_of_generic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.AngularInduction.rot_eq_of_generic

/--
info: 'StatMech.Ising.Scaling.AngularInduction.rot_eq_density' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.AngularInduction.rot_eq_density

/--
info: 'StatMech.Ising.Scaling.AngularInduction.eq_zero_of_band_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.AngularInduction.eq_zero_of_band_const

/--
info: 'StatMech.Ising.Scaling.AngularInduction.twoMirrorWitness_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.AngularInduction.twoMirrorWitness_zero

/--
info: 'StatMech.Ising.Scaling.AngularInduction.mirrorData_of_band' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.AngularInduction.mirrorData_of_band

/--
info: 'StatMech.Ising.Scaling.AngularInduction.mirror_ising' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.AngularInduction.mirror_ising

/-- The `mirror` field of `PinnedOpen`, with exactly the pinned type. -/
example [StatMech.Ising.Scaling.MomentScales 3] {i j : Fin 3} (hij : i ≠ j) :
    ∀ m : ℕ, BandSep (isingMoment two_lt_three) (coordRot hij) (2 * m + 2) →
      MirrorData (isingMoment two_lt_three) (coordRot hij) (2 * m + 2) :=
  mirror_ising hij

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.AngularMirrorData
