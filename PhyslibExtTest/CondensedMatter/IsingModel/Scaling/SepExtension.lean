/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.SepExtension
public import Mathlib

/-!
# Tests for `Scaling.SepExtension`

Axiom audit of the headlines (standard axioms only).
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.SepExtension

open StatMech.Ising.Scaling.SepExtension

/--
info: 'StatMech.Ising.Scaling.SepExtension.isPreconnected_sepSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms isPreconnected_sepSet

/--
info: 'StatMech.Ising.Scaling.SepExtension.eqOn_sepSet_of_analytic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms eqOn_sepSet_of_analytic

/--
info: 'StatMech.Ising.Scaling.SepExtension.rotInv_of_analytic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms rotInv_of_analytic

/--
info: 'StatMech.Ising.Scaling.SepExtension.bandShift_of_analytic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms bandShift_of_analytic

/--
info: 'StatMech.Ising.Scaling.SepExtension.eq_trigPoly_of_coeff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms eq_trigPoly_of_coeff

/--
info: 'StatMech.Ising.Scaling.SepExtension.band_of_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms band_of_shift

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.SepExtension
