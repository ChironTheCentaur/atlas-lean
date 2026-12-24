/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.AngularMirrorWitness
public import Mathlib

/-!
# Tests for `Scaling.AngularMirrorWitness`

Axiom audit of the headlines (standard axioms only).
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.AngularMirrorWitness

open StatMech.Ising.Scaling.AngularInduction

/--
info: 'StatMech.Ising.Scaling.AngularInduction.contDiff_planeRot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms contDiff_planeRot

/--
info: 'StatMech.Ising.Scaling.AngularInduction.contDiff_rotPair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms contDiff_rotPair

/--
info: 'StatMech.Ising.Scaling.AngularInduction.contDiffOn_mirrorG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms contDiffOn_mirrorG

/--
info: 'StatMech.Ising.Scaling.AngularInduction.twoMirrorWitness_of_band' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms twoMirrorWitness_of_band

/--
info: 'StatMech.Ising.Scaling.AngularInduction.fourthHarmonics_eq_zero_of_band' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms fourthHarmonics_eq_zero_of_band

/--
info: 'StatMech.Ising.Scaling.AngularInduction.contDiffOn_isingSepDensity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms contDiffOn_isingSepDensity

/--
info: 'StatMech.Ising.Scaling.AngularInduction.twoMirrorWitness_ising' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms twoMirrorWitness_ising

/--
info: 'StatMech.Ising.Scaling.AngularInduction.fourthHarmonics_eq_zero_ising' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms fourthHarmonics_eq_zero_ising

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.AngularMirrorWitness
