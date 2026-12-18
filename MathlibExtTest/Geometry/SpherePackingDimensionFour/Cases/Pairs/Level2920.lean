/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Level2920

/-!
# Proposition E.5 for the pair (29,20): statement and axiom pins

`levelCert2920` proves the field `LevelCert2920` (`cases.level`) exactly as the port states it; the
generic readers it rests on (`rowPo_nonpos`, `rowDo_nonpos`) use only the standard axioms.
-/

@[expose] public section

open D4Packing.CasePairs

example : LevelCert2920 := Level2920.levelCert2920

/--
info: 'D4Packing.CasePairs.Level2920.levelCert2920' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Level2920.levelCert2920

/--
info: 'D4Packing.CasePairs.RadInt.rowPo_nonpos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RadInt.rowPo_nonpos

/--
info: 'D4Packing.CasePairs.RadInt.rowDo_nonpos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RadInt.rowDo_nonpos
