/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.LawSepOdd
public import Mathlib

/-!
# Tests for `Scaling.LawSepOdd`

Axiom audit of 39 declarations (standard axioms only).
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawSepOdd

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.exists_sepProdTest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.exists_sepProdTest

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.planeRotHomeo' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.planeRotHomeo

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.mem_tsupport_rotTests' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.mem_tsupport_rotTests

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.hasCompactSupport_rotTests' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.hasCompactSupport_rotTests

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.contDiff_rotTests' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.contDiff_rotTests

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.disjoint_rotTests' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.disjoint_rotTests

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.planeRot_height_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.planeRot_height_pos

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.oddL' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.oddL

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.oddR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.oddR

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.coord_tau_i' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.coord_tau_i

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.abs_coord_tau' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.abs_coord_tau

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.contDiff_coord_tau' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.contDiff_coord_tau

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.tauHomeo' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.tauHomeo

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.oddL_tau' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.oddL_tau

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.hasCompactSupport_oddL' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.hasCompactSupport_oddL

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.hasCompactSupport_oddR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.hasCompactSupport_oddR

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.contDiff_oddL' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.contDiff_oddL

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.contDiff_oddR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.contDiff_oddR

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.mem_tsupport_oddL' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.mem_tsupport_oddL

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.exists_margin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.exists_margin

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.exists_oddMargin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.exists_oddMargin

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.exists_oddCube' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.exists_oddCube

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.offsetPt_coord_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.offsetPt_coord_bounds

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.exists_oddBox' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.exists_oddBox

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.oddConfig_ρ_supp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.oddConfig_ρ_supp

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.oddProfile' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.oddProfile

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.oddQ_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.oddQ_eq

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.oddProfileAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.oddProfileAt

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.ratE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.ratE

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.coordNormal_rat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.coordNormal_rat

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.oddProfileAt_h' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.oddProfileAt_h

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.oddBase' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.oddBase

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.oddF' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.oddF

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.OddOSVec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.OddOSVec

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.OddStripInputs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.OddStripInputs

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.exists_hdata_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.exists_hdata_odd

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.eq_one_oddQ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.eq_one_oddQ

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.oddAngle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.oddAngle

/--
info: 'StatMech.Ising.Scaling.Law.SepBlock.eqOne_of_stripInputs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms StatMech.Ising.Scaling.Law.SepBlock.eqOne_of_stripInputs

end PhyslibExtTest.CondensedMatter.IsingModel.Scaling.LawSepOdd
