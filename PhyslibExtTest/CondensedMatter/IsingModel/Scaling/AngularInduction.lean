/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.AngularInduction
public import Mathlib

/-!
# Tests for `Scaling.AngularInduction`

Axiom audit of the headlines (standard axioms only).
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.AngularInduction

open StatMech.Ising.Scaling.AngularInduction

/--
info: 'StatMech.Ising.Scaling.AngularInduction.lineCoeff_eq_zero_of_contour' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms lineCoeff_eq_zero_of_contour

/--
info: 'StatMech.Ising.Scaling.AngularInduction.eq_trigPoly_of_lineCoeff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms eq_trigPoly_of_lineCoeff

/--
info: 'StatMech.Ising.Scaling.AngularInduction.periodic_of_real' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms periodic_of_real

/--
info: 'StatMech.Ising.Scaling.AngularInduction.eq_const_of_contour' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms eq_const_of_contour

/--
info: 'StatMech.Ising.Scaling.AngularInduction.eq_band_of_contour' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms eq_band_of_contour

/--
info: 'StatMech.Ising.Scaling.AngularInduction.TwoMirrorWitness.eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms TwoMirrorWitness.eq_zero

/--
info: 'StatMech.Ising.Scaling.AngularInduction.rotInvariantSep_of_band' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms rotInvariantSep_of_band

/--
info: 'StatMech.Ising.Scaling.AngularInduction.rotInvariantSep_all' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms rotInvariantSep_all

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.AngularInduction
