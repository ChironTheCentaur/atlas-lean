/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.Capture.ClassATestE

open SpherePackingDimensionFour.Capture

-- Packed dominance data plus the assembly equality give `TestE`.
example (P : RowPQ) (D : RowDataQ) (d : KPack.DDData) (e : Ix ≃ Fin d.n)
    (hA : symM (RM Bst P D) = d.Am.submatrix e e) (hg : d.globOK = true)
    (hc : ∀ k < d.n, d.colOK k = true) (hr : ∀ i < d.n, d.rowOK i = true) : TestE P D :=
  testE_of_dd P D d e hA hg hc hr

/--
info: 'SpherePackingDimensionFour.Capture.ixToNat_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SpherePackingDimensionFour.Capture.ixToNat_lt

/--
info: 'SpherePackingDimensionFour.Capture.ixOfFin_ixToFin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SpherePackingDimensionFour.Capture.ixOfFin_ixToFin

/--
info: 'SpherePackingDimensionFour.Capture.ixToFin_ixOfFin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SpherePackingDimensionFour.Capture.ixToFin_ixOfFin

/--
info: 'SpherePackingDimensionFour.Capture.offAbs_submatrix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SpherePackingDimensionFour.Capture.offAbs_submatrix

/--
info: 'SpherePackingDimensionFour.Capture.testE_of_dd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SpherePackingDimensionFour.Capture.testE_of_dd
