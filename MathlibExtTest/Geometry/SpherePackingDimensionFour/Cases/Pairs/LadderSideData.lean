/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.LadderSideData

/-!
# Side conditions of the ladder and step certificates: statements and axiom pins

The four fields `cases.ladder21`, `cases.ladder22`, `cases.c22` and `cases.steps23` reduce to
`MarkedCertF` certificates for the systems with the deposit files' mark bounds; the side
conditions those certificates need are proved from the files' data with the standard axioms.
-/

@[expose] public section

open D4Packing.CasePairs D4Packing.CasePairsData D4Packing.CasePairs.LadderSide

example : StepSide (f2 2 2.115) (f2 2.11525 2.64) (f2 0.04577 0.05688) hC22_0 bC22_0 wC22_0 :=
  sideC22_0

/--
info: 'D4Packing.CasePairs.LadderSide.certLadder21F_of' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms certLadder21F_of

/--
info: 'D4Packing.CasePairs.LadderSide.certLadder22F_of' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms certLadder22F_of

/--
info: 'D4Packing.CasePairs.LadderSide.cert22F_of' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cert22F_of

/--
info: 'D4Packing.CasePairs.LadderSide.cert23Steps_of' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cert23Steps_of

/--
info: 'D4Packing.CasePairs.LadderSide.capGen_le_lin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms capGen_le_lin
