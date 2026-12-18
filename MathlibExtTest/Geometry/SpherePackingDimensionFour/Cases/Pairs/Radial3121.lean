/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Radial3121

/-!
# Proposition E.4 for the pair (31,21): statement and axiom pins

`radCert3121` proves the field `RadCert3121` (`cases.radial`) exactly as the port states it; the
generic readers it rests on (`rowP_nonpos`, `rowD_nonpos`) use only the standard axioms.
-/

@[expose] public section

open D4Packing.CasePairs

example : RadCert3121 := Radial3121.radCert3121

/--
info: 'D4Packing.CasePairs.Radial3121.radCert3121' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Radial3121.radCert3121

/--
info: 'D4Packing.CasePairs.RadInt.rowP_nonpos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RadInt.rowP_nonpos

/--
info: 'D4Packing.CasePairs.RadInt.rowD_nonpos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RadInt.rowD_nonpos
