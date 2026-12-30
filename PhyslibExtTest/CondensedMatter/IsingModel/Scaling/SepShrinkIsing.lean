/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.SepShrinkIsing
public import Mathlib

/-!
# Tests for `Scaling.SepShrinkIsing`

Axiom audit of the unconditional 3D Ising wiring (standard axioms only).
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.SepShrinkIsing

open StatMech.Ising.Scaling.SepExtension

/--
info: 'StatMech.Ising.Scaling.SepExtension.isSepDensity_isingS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms isSepDensity_isingS

/--
info: 'StatMech.Ising.Scaling.SepExtension.extConst_ising' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms extConst_ising

/--
info: 'StatMech.Ising.Scaling.SepExtension.extBand_ising' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms extBand_ising

open StatMech.Ising.Scaling.AngularInduction in
/-- For the 3D Ising density the fields need nothing but `EvenQBounded`. -/
example [StatMech.Ising.Scaling.MomentScales 3]
    {i j : Fin 3} (hij : i ≠ j) (hB : EvenQBounded hij isingS)
    (A : PinnedInputs (by norm_num : 2 < 3) isingS hij) :
    PinnedInputs (by norm_num : 2 < 3) isingS hij :=
  { A with extConst := extConst_ising hij, extBand := extBand_ising hij hB }

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.SepShrinkIsing
