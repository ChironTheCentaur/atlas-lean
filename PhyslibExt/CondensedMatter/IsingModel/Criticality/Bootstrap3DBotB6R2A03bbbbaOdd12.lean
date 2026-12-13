/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R2A03bbbbaCore

/-!
# Mixed Odd Chunk 12 for `[0.517613,0.517656]x[1.398375,1.3985]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [13..16]` for `b6r2a_03bbbba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r2a_03bbbba_od13_0 :
    b6r2a_03bbbba_odBoxOk 13
      ⟨112, 113, 8, 34, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od13_1 :
    b6r2a_03bbbba_odBoxOk 13
      ⟨113, 114, 8, 34, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od13_2 :
    b6r2a_03bbbba_odBoxOk 13
      ⟨114, 115, 8, 34, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od13_3 :
    b6r2a_03bbbba_odBoxOk 13
      ⟨115, 116, 8, 34, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od13_4 :
    b6r2a_03bbbba_odBoxOk 13
      ⟨116, 117, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od13_5 :
    b6r2a_03bbbba_odBoxOk 13
      ⟨117, 118, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od13_6 :
    b6r2a_03bbbba_odBoxOk 13
      ⟨118, 119, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od13_7 :
    b6r2a_03bbbba_odBoxOk 13
      ⟨119, 120, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od13_8 :
    b6r2a_03bbbba_odBoxOk 13
      ⟨120, 121, 8, 33, 10, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od13_9 :
    b6r2a_03bbbba_odBoxOk 13
      ⟨121, 123, 8, 33, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od13_10 :
    b6r2a_03bbbba_odBoxOk 13
      ⟨123, 125, 8, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od13_11 :
    b6r2a_03bbbba_odBoxOk 13
      ⟨125, 127, 8, 33, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od13_12 :
    b6r2a_03bbbba_odBoxOk 13
      ⟨127, 129, 8, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od13_13 :
    b6r2a_03bbbba_odBoxOk 13
      ⟨129, 131, 8, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od13_14 :
    b6r2a_03bbbba_odBoxOk 13
      ⟨131, 133, 8, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od13_15 :
    b6r2a_03bbbba_odBoxOk 13
      ⟨133, 135, 8, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od13_16 :
    b6r2a_03bbbba_odBoxOk 13
      ⟨135, 137, 8, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od13_17 :
    b6r2a_03bbbba_odBoxOk 13
      ⟨137, 139, 8, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od13_18 :
    b6r2a_03bbbba_odBoxOk 13
      ⟨139, 141, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od13_19 :
    b6r2a_03bbbba_odBoxOk 13
      ⟨141, 145, 8, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od13_20 :
    b6r2a_03bbbba_odBoxOk 13
      ⟨145, 149, 8, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od13_21 :
    b6r2a_03bbbba_odBoxOk 13
      ⟨149, 153, 8, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od13_22 :
    b6r2a_03bbbba_odBoxOk 13
      ⟨153, 157, 8, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od13_23 :
    b6r2a_03bbbba_odBoxOk 13
      ⟨157, 161, 8, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od13_24 :
    b6r2a_03bbbba_odBoxOk 13
      ⟨161, 165, 8, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od13_25 :
    b6r2a_03bbbba_odBoxOk 13
      ⟨165, 169, 8, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od13_26 :
    b6r2a_03bbbba_odBoxOk 13
      ⟨169, 173, 8, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od13_27 :
    b6r2a_03bbbba_odBoxOk 13
      ⟨173, 177, 8, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od13_28 :
    b6r2a_03bbbba_odBoxOk 13
      ⟨177, 181, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od13_29 :
    b6r2a_03bbbba_odBoxOk 13
      ⟨181, 185, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od13_30 :
    b6r2a_03bbbba_odBoxOk 13
      ⟨185, 189, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od13_31 :
    b6r2a_03bbbba_odBoxOk 13
      ⟨189, 193, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od13_32 :
    b6r2a_03bbbba_odBoxOk 13
      ⟨193, 197, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od13_33 :
    b6r2a_03bbbba_odBoxOk 13
      ⟨197, 201, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od13_34 :
    b6r2a_03bbbba_odBoxOk 13
      ⟨201, 205, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od13_35 :
    b6r2a_03bbbba_odBoxOk 13
      ⟨205, 209, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od13_36 :
    b6r2a_03bbbba_odBoxOk 13
      ⟨209, 213, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od13_37 :
    b6r2a_03bbbba_odBoxOk 13
      ⟨213, 217, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od13_38 :
    b6r2a_03bbbba_odBoxOk 13
      ⟨217, 221, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od13_39 :
    b6r2a_03bbbba_odBoxOk 13
      ⟨221, 225, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od13_40 :
    b6r2a_03bbbba_odBoxOk 13
      ⟨225, 229, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od13_41 :
    b6r2a_03bbbba_odBoxOk 13
      ⟨229, 233, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od13_42 :
    b6r2a_03bbbba_odBoxOk 13
      ⟨233, 241, 8, 19, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od13_43 :
    b6r2a_03bbbba_odBoxOk 13
      ⟨241, 249, 8, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od13_44 :
    b6r2a_03bbbba_odBoxOk 13
      ⟨249, 257, 8, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od13_45 :
    b6r2a_03bbbba_odBoxOk 13
      ⟨257, 265, 8, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od13_46 :
    b6r2a_03bbbba_odBoxOk 13
      ⟨265, 273, 8, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od13_47 :
    b6r2a_03bbbba_odBoxOk 13
      ⟨273, 281, 8, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od13_48 :
    b6r2a_03bbbba_odBoxOk 13
      ⟨281, 289, 8, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od13_49 :
    b6r2a_03bbbba_odBoxOk 13
      ⟨289, 297, 8, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od13_50 :
    b6r2a_03bbbba_odBoxOk 13
      ⟨297, 305, 8, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od13_51 :
    b6r2a_03bbbba_odBoxOk 13
      ⟨305, 313, 8, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od13_52 :
    b6r2a_03bbbba_odBoxOk 13
      ⟨313, 321, 8, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od13_53 :
    b6r2a_03bbbba_odBoxOk 13
      ⟨321, 329, 8, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od13_54 :
    b6r2a_03bbbba_odBoxOk 13
      ⟨329, 337, 8, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od13_55 :
    b6r2a_03bbbba_odBoxOk 13
      ⟨337, 345, 8, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od13_56 :
    b6r2a_03bbbba_odBoxOk 13
      ⟨345, 353, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od13_57 :
    b6r2a_03bbbba_odBoxOk 13
      ⟨353, 361, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od13_58 :
    b6r2a_03bbbba_odBoxOk 13
      ⟨361, 369, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od13_59 :
    b6r2a_03bbbba_odBoxOk 13
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6r2a_03bbbba_od13_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_03bbbba_pPos b6r2a_03bbbba_pNeg b6r2a_03bbbba_pPosCol b6r2a_03bbbba_pNegCol
      82818 82825 223740 223760 160000 13
      48 1 14 1 b6r2a_03bbbba_od13_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od13_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od13_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od13_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od13_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od13_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od13_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od13_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od13_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od13_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od13_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od13_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od13_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od13_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od13_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od13_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od13_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od13_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od13_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od13_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od13_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od13_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od13_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od13_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od13_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od13_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od13_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od13_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od13_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od13_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od13_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od13_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od13_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od13_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od13_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od13_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od13_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od13_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od13_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od13_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od13_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od13_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od13_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od13_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od13_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od13_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od13_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od13_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od13_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od13_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od13_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od13_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od13_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od13_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od13_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od13_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od13_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od13_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od13_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od13_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od13_59 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r2a_03bbbba_od14_0 :
    b6r2a_03bbbba_odBoxOk 14
      ⟨60, 61, 4, 33, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od14_1 :
    b6r2a_03bbbba_odBoxOk 14
      ⟨61, 62, 4, 33, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od14_2 :
    b6r2a_03bbbba_odBoxOk 14
      ⟨124, 125, 8, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od14_3 :
    b6r2a_03bbbba_odBoxOk 14
      ⟨125, 127, 8, 33, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od14_4 :
    b6r2a_03bbbba_odBoxOk 14
      ⟨127, 129, 8, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od14_5 :
    b6r2a_03bbbba_odBoxOk 14
      ⟨129, 131, 8, 32, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od14_6 :
    b6r2a_03bbbba_odBoxOk 14
      ⟨131, 133, 8, 32, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od14_7 :
    b6r2a_03bbbba_odBoxOk 14
      ⟨133, 135, 8, 32, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od14_8 :
    b6r2a_03bbbba_odBoxOk 14
      ⟨135, 137, 8, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od14_9 :
    b6r2a_03bbbba_odBoxOk 14
      ⟨137, 139, 8, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od14_10 :
    b6r2a_03bbbba_odBoxOk 14
      ⟨139, 141, 8, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od14_11 :
    b6r2a_03bbbba_odBoxOk 14
      ⟨141, 143, 8, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od14_12 :
    b6r2a_03bbbba_odBoxOk 14
      ⟨143, 145, 8, 31, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od14_13 :
    b6r2a_03bbbba_odBoxOk 14
      ⟨145, 147, 8, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od14_14 :
    b6r2a_03bbbba_odBoxOk 14
      ⟨147, 149, 8, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od14_15 :
    b6r2a_03bbbba_odBoxOk 14
      ⟨149, 151, 8, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od14_16 :
    b6r2a_03bbbba_odBoxOk 14
      ⟨151, 153, 8, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od14_17 :
    b6r2a_03bbbba_odBoxOk 14
      ⟨153, 155, 8, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od14_18 :
    b6r2a_03bbbba_odBoxOk 14
      ⟨155, 157, 8, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od14_19 :
    b6r2a_03bbbba_odBoxOk 14
      ⟨157, 159, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od14_20 :
    b6r2a_03bbbba_odBoxOk 14
      ⟨159, 161, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od14_21 :
    b6r2a_03bbbba_odBoxOk 14
      ⟨161, 163, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od14_22 :
    b6r2a_03bbbba_odBoxOk 14
      ⟨163, 165, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od14_23 :
    b6r2a_03bbbba_odBoxOk 14
      ⟨165, 167, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od14_24 :
    b6r2a_03bbbba_odBoxOk 14
      ⟨167, 171, 8, 28, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od14_25 :
    b6r2a_03bbbba_odBoxOk 14
      ⟨171, 175, 8, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od14_26 :
    b6r2a_03bbbba_odBoxOk 14
      ⟨175, 179, 8, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od14_27 :
    b6r2a_03bbbba_odBoxOk 14
      ⟨179, 183, 8, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od14_28 :
    b6r2a_03bbbba_odBoxOk 14
      ⟨183, 187, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od14_29 :
    b6r2a_03bbbba_odBoxOk 14
      ⟨187, 191, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od14_30 :
    b6r2a_03bbbba_odBoxOk 14
      ⟨191, 195, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od14_31 :
    b6r2a_03bbbba_odBoxOk 14
      ⟨195, 199, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od14_32 :
    b6r2a_03bbbba_odBoxOk 14
      ⟨199, 203, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od14_33 :
    b6r2a_03bbbba_odBoxOk 14
      ⟨203, 207, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od14_34 :
    b6r2a_03bbbba_odBoxOk 14
      ⟨207, 211, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od14_35 :
    b6r2a_03bbbba_odBoxOk 14
      ⟨211, 215, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od14_36 :
    b6r2a_03bbbba_odBoxOk 14
      ⟨215, 219, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od14_37 :
    b6r2a_03bbbba_odBoxOk 14
      ⟨219, 223, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od14_38 :
    b6r2a_03bbbba_odBoxOk 14
      ⟨223, 231, 8, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od14_39 :
    b6r2a_03bbbba_odBoxOk 14
      ⟨231, 239, 8, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od14_40 :
    b6r2a_03bbbba_odBoxOk 14
      ⟨239, 247, 8, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od14_41 :
    b6r2a_03bbbba_odBoxOk 14
      ⟨247, 255, 8, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od14_42 :
    b6r2a_03bbbba_odBoxOk 14
      ⟨255, 263, 8, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od14_43 :
    b6r2a_03bbbba_odBoxOk 14
      ⟨263, 271, 8, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od14_44 :
    b6r2a_03bbbba_odBoxOk 14
      ⟨271, 279, 8, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od14_45 :
    b6r2a_03bbbba_odBoxOk 14
      ⟨279, 287, 8, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od14_46 :
    b6r2a_03bbbba_odBoxOk 14
      ⟨287, 295, 8, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od14_47 :
    b6r2a_03bbbba_odBoxOk 14
      ⟨295, 303, 8, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od14_48 :
    b6r2a_03bbbba_odBoxOk 14
      ⟨303, 311, 8, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od14_49 :
    b6r2a_03bbbba_odBoxOk 14
      ⟨311, 319, 8, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od14_50 :
    b6r2a_03bbbba_odBoxOk 14
      ⟨319, 327, 8, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od14_51 :
    b6r2a_03bbbba_odBoxOk 14
      ⟨327, 335, 8, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od14_52 :
    b6r2a_03bbbba_odBoxOk 14
      ⟨335, 343, 8, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od14_53 :
    b6r2a_03bbbba_odBoxOk 14
      ⟨343, 351, 8, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od14_54 :
    b6r2a_03bbbba_odBoxOk 14
      ⟨351, 367, 8, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od14_55 :
    b6r2a_03bbbba_odBoxOk 14
      ⟨367, 384, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem b6r2a_03bbbba_od14_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_03bbbba_pPos b6r2a_03bbbba_pNeg b6r2a_03bbbba_pPosCol b6r2a_03bbbba_pNegCol
      82818 82825 223740 223760 160000 14
      48 1 15 1 b6r2a_03bbbba_od14_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od14_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od14_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od14_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od14_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od14_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od14_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od14_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od14_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od14_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od14_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od14_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od14_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od14_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od14_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od14_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od14_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od14_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od14_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od14_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od14_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od14_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od14_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od14_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od14_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od14_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od14_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od14_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od14_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od14_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od14_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od14_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od14_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od14_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od14_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od14_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od14_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od14_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od14_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od14_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od14_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od14_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od14_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od14_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od14_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od14_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od14_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od14_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od14_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od14_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od14_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od14_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od14_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od14_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od14_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od14_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od14_55 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r2a_03bbbba_od15_0 :
    b6r2a_03bbbba_odBoxOk 15
      ⟨64, 65, 4, 32, 9, 4, true⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od15_1 :
    b6r2a_03bbbba_odBoxOk 15
      ⟨130, 131, 8, 32, 8, 0, true⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od15_2 :
    b6r2a_03bbbba_odBoxOk 15
      ⟨131, 132, 8, 32, 7, 0, true⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od15_3 :
    b6r2a_03bbbba_odBoxOk 15
      ⟨132, 133, 8, 32, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od15_4 :
    b6r2a_03bbbba_odBoxOk 15
      ⟨133, 135, 8, 32, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od15_5 :
    b6r2a_03bbbba_odBoxOk 15
      ⟨135, 137, 8, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od15_6 :
    b6r2a_03bbbba_odBoxOk 15
      ⟨137, 139, 8, 31, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od15_7 :
    b6r2a_03bbbba_odBoxOk 15
      ⟨139, 141, 8, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od15_8 :
    b6r2a_03bbbba_odBoxOk 15
      ⟨141, 143, 8, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od15_9 :
    b6r2a_03bbbba_odBoxOk 15
      ⟨143, 145, 8, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od15_10 :
    b6r2a_03bbbba_odBoxOk 15
      ⟨145, 147, 8, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od15_11 :
    b6r2a_03bbbba_odBoxOk 15
      ⟨147, 149, 8, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od15_12 :
    b6r2a_03bbbba_odBoxOk 15
      ⟨149, 151, 8, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od15_13 :
    b6r2a_03bbbba_odBoxOk 15
      ⟨151, 153, 8, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od15_14 :
    b6r2a_03bbbba_odBoxOk 15
      ⟨153, 157, 8, 29, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od15_15 :
    b6r2a_03bbbba_odBoxOk 15
      ⟨157, 161, 8, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od15_16 :
    b6r2a_03bbbba_odBoxOk 15
      ⟨161, 165, 8, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od15_17 :
    b6r2a_03bbbba_odBoxOk 15
      ⟨165, 169, 8, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od15_18 :
    b6r2a_03bbbba_odBoxOk 15
      ⟨169, 173, 8, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od15_19 :
    b6r2a_03bbbba_odBoxOk 15
      ⟨173, 177, 8, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od15_20 :
    b6r2a_03bbbba_odBoxOk 15
      ⟨177, 181, 8, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od15_21 :
    b6r2a_03bbbba_odBoxOk 15
      ⟨181, 185, 8, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od15_22 :
    b6r2a_03bbbba_odBoxOk 15
      ⟨185, 189, 8, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od15_23 :
    b6r2a_03bbbba_odBoxOk 15
      ⟨189, 193, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od15_24 :
    b6r2a_03bbbba_odBoxOk 15
      ⟨193, 197, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od15_25 :
    b6r2a_03bbbba_odBoxOk 15
      ⟨197, 201, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od15_26 :
    b6r2a_03bbbba_odBoxOk 15
      ⟨201, 205, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od15_27 :
    b6r2a_03bbbba_odBoxOk 15
      ⟨205, 209, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od15_28 :
    b6r2a_03bbbba_odBoxOk 15
      ⟨209, 213, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od15_29 :
    b6r2a_03bbbba_odBoxOk 15
      ⟨213, 217, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od15_30 :
    b6r2a_03bbbba_odBoxOk 15
      ⟨217, 221, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od15_31 :
    b6r2a_03bbbba_odBoxOk 15
      ⟨221, 225, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od15_32 :
    b6r2a_03bbbba_odBoxOk 15
      ⟨225, 229, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od15_33 :
    b6r2a_03bbbba_odBoxOk 15
      ⟨229, 233, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od15_34 :
    b6r2a_03bbbba_odBoxOk 15
      ⟨233, 237, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od15_35 :
    b6r2a_03bbbba_odBoxOk 15
      ⟨237, 241, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od15_36 :
    b6r2a_03bbbba_odBoxOk 15
      ⟨241, 249, 8, 18, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od15_37 :
    b6r2a_03bbbba_odBoxOk 15
      ⟨249, 257, 8, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od15_38 :
    b6r2a_03bbbba_odBoxOk 15
      ⟨257, 265, 8, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od15_39 :
    b6r2a_03bbbba_odBoxOk 15
      ⟨265, 273, 8, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od15_40 :
    b6r2a_03bbbba_odBoxOk 15
      ⟨273, 281, 8, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od15_41 :
    b6r2a_03bbbba_odBoxOk 15
      ⟨281, 289, 8, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od15_42 :
    b6r2a_03bbbba_odBoxOk 15
      ⟨289, 297, 8, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od15_43 :
    b6r2a_03bbbba_odBoxOk 15
      ⟨297, 305, 8, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od15_44 :
    b6r2a_03bbbba_odBoxOk 15
      ⟨305, 313, 8, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od15_45 :
    b6r2a_03bbbba_odBoxOk 15
      ⟨313, 321, 8, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od15_46 :
    b6r2a_03bbbba_odBoxOk 15
      ⟨321, 329, 8, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od15_47 :
    b6r2a_03bbbba_odBoxOk 15
      ⟨329, 337, 8, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od15_48 :
    b6r2a_03bbbba_odBoxOk 15
      ⟨337, 345, 8, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od15_49 :
    b6r2a_03bbbba_odBoxOk 15
      ⟨345, 353, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od15_50 :
    b6r2a_03bbbba_odBoxOk 15
      ⟨353, 361, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od15_51 :
    b6r2a_03bbbba_odBoxOk 15
      ⟨361, 369, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od15_52 :
    b6r2a_03bbbba_odBoxOk 15
      ⟨738, 753, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od15_53 :
    b6r2a_03bbbba_odBoxOk 15
      ⟨753, 768, 16, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem b6r2a_03bbbba_od15_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_03bbbba_pPos b6r2a_03bbbba_pNeg b6r2a_03bbbba_pPosCol b6r2a_03bbbba_pNegCol
      82818 82825 223740 223760 160000 15
      48 1 16 1 b6r2a_03bbbba_od15_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od15_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od15_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od15_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od15_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od15_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od15_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od15_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od15_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od15_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od15_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od15_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od15_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od15_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od15_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od15_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od15_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od15_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od15_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od15_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od15_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od15_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od15_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od15_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od15_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od15_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od15_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od15_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od15_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od15_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od15_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od15_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od15_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od15_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od15_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od15_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od15_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od15_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od15_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od15_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od15_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od15_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od15_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od15_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od15_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od15_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od15_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od15_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od15_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od15_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od15_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od15_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od15_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od15_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od15_53 <|
  checkOddSpinBoxesFast_nil (by decide)

private theorem b6r2a_03bbbba_od16_0 :
    b6r2a_03bbbba_odBoxOk 16
      ⟨68, 69, 4, 31, 8, 0, true⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od16_1 :
    b6r2a_03bbbba_odBoxOk 16
      ⟨69, 70, 4, 31, 8, 0, true⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od16_2 :
    b6r2a_03bbbba_odBoxOk 16
      ⟨70, 71, 4, 31, 12, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od16_3 :
    b6r2a_03bbbba_odBoxOk 16
      ⟨71, 72, 4, 31, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od16_4 :
    b6r2a_03bbbba_odBoxOk 16
      ⟨72, 73, 4, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od16_5 :
    b6r2a_03bbbba_odBoxOk 16
      ⟨73, 74, 4, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od16_6 :
    b6r2a_03bbbba_odBoxOk 16
      ⟨74, 75, 4, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od16_7 :
    b6r2a_03bbbba_odBoxOk 16
      ⟨75, 76, 4, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od16_8 :
    b6r2a_03bbbba_odBoxOk 16
      ⟨76, 77, 4, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od16_9 :
    b6r2a_03bbbba_odBoxOk 16
      ⟨77, 78, 4, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od16_10 :
    b6r2a_03bbbba_odBoxOk 16
      ⟨78, 79, 4, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od16_11 :
    b6r2a_03bbbba_odBoxOk 16
      ⟨79, 80, 4, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od16_12 :
    b6r2a_03bbbba_odBoxOk 16
      ⟨80, 81, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od16_13 :
    b6r2a_03bbbba_odBoxOk 16
      ⟨81, 82, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od16_14 :
    b6r2a_03bbbba_odBoxOk 16
      ⟨82, 83, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od16_15 :
    b6r2a_03bbbba_odBoxOk 16
      ⟨83, 84, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od16_16 :
    b6r2a_03bbbba_odBoxOk 16
      ⟨84, 85, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od16_17 :
    b6r2a_03bbbba_odBoxOk 16
      ⟨85, 86, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od16_18 :
    b6r2a_03bbbba_odBoxOk 16
      ⟨86, 87, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od16_19 :
    b6r2a_03bbbba_odBoxOk 16
      ⟨87, 88, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od16_20 :
    b6r2a_03bbbba_odBoxOk 16
      ⟨44, 45, 2, 26, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od16_21 :
    b6r2a_03bbbba_odBoxOk 16
      ⟨45, 46, 2, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od16_22 :
    b6r2a_03bbbba_odBoxOk 16
      ⟨46, 47, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od16_23 :
    b6r2a_03bbbba_odBoxOk 16
      ⟨47, 48, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od16_24 :
    b6r2a_03bbbba_odBoxOk 16
      ⟨48, 49, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od16_25 :
    b6r2a_03bbbba_odBoxOk 16
      ⟨49, 50, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od16_26 :
    b6r2a_03bbbba_odBoxOk 16
      ⟨50, 51, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od16_27 :
    b6r2a_03bbbba_odBoxOk 16
      ⟨51, 52, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od16_28 :
    b6r2a_03bbbba_odBoxOk 16
      ⟨52, 53, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od16_29 :
    b6r2a_03bbbba_odBoxOk 16
      ⟨53, 54, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od16_30 :
    b6r2a_03bbbba_odBoxOk 16
      ⟨54, 55, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od16_31 :
    b6r2a_03bbbba_odBoxOk 16
      ⟨55, 56, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od16_32 :
    b6r2a_03bbbba_odBoxOk 16
      ⟨56, 57, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od16_33 :
    b6r2a_03bbbba_odBoxOk 16
      ⟨57, 59, 2, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od16_34 :
    b6r2a_03bbbba_odBoxOk 16
      ⟨59, 61, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od16_35 :
    b6r2a_03bbbba_odBoxOk 16
      ⟨61, 63, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od16_36 :
    b6r2a_03bbbba_odBoxOk 16
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od16_37 :
    b6r2a_03bbbba_odBoxOk 16
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od16_38 :
    b6r2a_03bbbba_odBoxOk 16
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od16_39 :
    b6r2a_03bbbba_odBoxOk 16
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od16_40 :
    b6r2a_03bbbba_odBoxOk 16
      ⟨71, 73, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od16_41 :
    b6r2a_03bbbba_odBoxOk 16
      ⟨73, 75, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od16_42 :
    b6r2a_03bbbba_odBoxOk 16
      ⟨75, 77, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od16_43 :
    b6r2a_03bbbba_odBoxOk 16
      ⟨77, 79, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od16_44 :
    b6r2a_03bbbba_odBoxOk 16
      ⟨79, 81, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od16_45 :
    b6r2a_03bbbba_odBoxOk 16
      ⟨81, 83, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od16_46 :
    b6r2a_03bbbba_odBoxOk 16
      ⟨83, 85, 2, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od16_47 :
    b6r2a_03bbbba_odBoxOk 16
      ⟨85, 87, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od16_48 :
    b6r2a_03bbbba_odBoxOk 16
      ⟨87, 91, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od16_49 :
    b6r2a_03bbbba_odBoxOk 16
      ⟨182, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r2a_03bbbba_od16_50 :
    b6r2a_03bbbba_odBoxOk 16
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6r2a_03bbbba_od16_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r2a_03bbbba_pPos b6r2a_03bbbba_pNeg b6r2a_03bbbba_pPosCol b6r2a_03bbbba_pNegCol
      82818 82825 223740 223760 160000 16
      48 1 17 1 b6r2a_03bbbba_od16_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od16_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od16_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od16_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od16_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od16_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od16_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od16_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od16_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od16_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od16_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od16_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od16_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od16_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od16_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od16_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od16_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od16_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od16_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od16_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od16_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od16_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od16_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od16_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od16_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od16_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od16_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od16_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od16_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od16_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od16_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od16_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od16_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od16_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od16_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od16_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od16_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od16_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od16_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od16_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od16_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od16_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od16_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od16_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od16_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od16_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od16_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od16_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od16_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od16_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od16_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r2a_03bbbba_od16_50 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
