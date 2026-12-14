/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R3A07baCore

/-!
# Mixed Odd Chunk 11 for `[0.517525,0.517613]x[1.39875,1.399]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [11..11]` for `b6r3a_07ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r3a_07ba_od11_0 :
    b6r3a_07ba_odBoxOk 11
      ⟨96, 97, 8, 36, 10, 4, true⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od11_1 :
    b6r3a_07ba_odBoxOk 11
      ⟨97, 98, 8, 36, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od11_2 :
    b6r3a_07ba_odBoxOk 11
      ⟨196, 197, 16, 36, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od11_3 :
    b6r3a_07ba_odBoxOk 11
      ⟨197, 198, 16, 36, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od11_4 :
    b6r3a_07ba_odBoxOk 11
      ⟨198, 199, 16, 36, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od11_5 :
    b6r3a_07ba_odBoxOk 11
      ⟨199, 200, 16, 36, 7, 1, true⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od11_6 :
    b6r3a_07ba_odBoxOk 11
      ⟨200, 201, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od11_7 :
    b6r3a_07ba_odBoxOk 11
      ⟨201, 202, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od11_8 :
    b6r3a_07ba_odBoxOk 11
      ⟨202, 203, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od11_9 :
    b6r3a_07ba_odBoxOk 11
      ⟨203, 204, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od11_10 :
    b6r3a_07ba_odBoxOk 11
      ⟨102, 103, 8, 36, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od11_11 :
    b6r3a_07ba_odBoxOk 11
      ⟨103, 104, 8, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od11_12 :
    b6r3a_07ba_odBoxOk 11
      ⟨104, 105, 8, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od11_13 :
    b6r3a_07ba_odBoxOk 11
      ⟨105, 106, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od11_14 :
    b6r3a_07ba_odBoxOk 11
      ⟨106, 107, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od11_15 :
    b6r3a_07ba_odBoxOk 11
      ⟨107, 108, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od11_16 :
    b6r3a_07ba_odBoxOk 11
      ⟨108, 109, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od11_17 :
    b6r3a_07ba_odBoxOk 11
      ⟨109, 110, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od11_18 :
    b6r3a_07ba_odBoxOk 11
      ⟨110, 111, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od11_19 :
    b6r3a_07ba_odBoxOk 11
      ⟨111, 113, 8, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od11_20 :
    b6r3a_07ba_odBoxOk 11
      ⟨113, 115, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od11_21 :
    b6r3a_07ba_odBoxOk 11
      ⟨115, 117, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od11_22 :
    b6r3a_07ba_odBoxOk 11
      ⟨117, 119, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od11_23 :
    b6r3a_07ba_odBoxOk 11
      ⟨119, 121, 8, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od11_24 :
    b6r3a_07ba_odBoxOk 11
      ⟨121, 123, 8, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od11_25 :
    b6r3a_07ba_odBoxOk 11
      ⟨123, 125, 8, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od11_26 :
    b6r3a_07ba_odBoxOk 11
      ⟨125, 127, 8, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od11_27 :
    b6r3a_07ba_odBoxOk 11
      ⟨127, 129, 8, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od11_28 :
    b6r3a_07ba_odBoxOk 11
      ⟨129, 131, 8, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od11_29 :
    b6r3a_07ba_odBoxOk 11
      ⟨131, 133, 8, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od11_30 :
    b6r3a_07ba_odBoxOk 11
      ⟨133, 135, 8, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od11_31 :
    b6r3a_07ba_odBoxOk 11
      ⟨135, 137, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od11_32 :
    b6r3a_07ba_odBoxOk 11
      ⟨137, 139, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od11_33 :
    b6r3a_07ba_odBoxOk 11
      ⟨139, 141, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od11_34 :
    b6r3a_07ba_odBoxOk 11
      ⟨141, 143, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od11_35 :
    b6r3a_07ba_odBoxOk 11
      ⟨143, 145, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od11_36 :
    b6r3a_07ba_odBoxOk 11
      ⟨145, 147, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od11_37 :
    b6r3a_07ba_odBoxOk 11
      ⟨147, 149, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od11_38 :
    b6r3a_07ba_odBoxOk 11
      ⟨149, 151, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od11_39 :
    b6r3a_07ba_odBoxOk 11
      ⟨151, 153, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od11_40 :
    b6r3a_07ba_odBoxOk 11
      ⟨153, 157, 8, 29, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od11_41 :
    b6r3a_07ba_odBoxOk 11
      ⟨157, 161, 8, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od11_42 :
    b6r3a_07ba_odBoxOk 11
      ⟨161, 165, 8, 28, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od11_43 :
    b6r3a_07ba_odBoxOk 11
      ⟨165, 169, 8, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od11_44 :
    b6r3a_07ba_odBoxOk 11
      ⟨169, 173, 8, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od11_45 :
    b6r3a_07ba_odBoxOk 11
      ⟨173, 177, 8, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od11_46 :
    b6r3a_07ba_odBoxOk 11
      ⟨177, 181, 8, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od11_47 :
    b6r3a_07ba_odBoxOk 11
      ⟨181, 185, 8, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od11_48 :
    b6r3a_07ba_odBoxOk 11
      ⟨185, 189, 8, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od11_49 :
    b6r3a_07ba_odBoxOk 11
      ⟨189, 193, 8, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od11_50 :
    b6r3a_07ba_odBoxOk 11
      ⟨193, 197, 8, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od11_51 :
    b6r3a_07ba_odBoxOk 11
      ⟨197, 201, 8, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od11_52 :
    b6r3a_07ba_odBoxOk 11
      ⟨201, 205, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od11_53 :
    b6r3a_07ba_odBoxOk 11
      ⟨205, 209, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od11_54 :
    b6r3a_07ba_odBoxOk 11
      ⟨209, 213, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od11_55 :
    b6r3a_07ba_odBoxOk 11
      ⟨213, 217, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od11_56 :
    b6r3a_07ba_odBoxOk 11
      ⟨217, 221, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od11_57 :
    b6r3a_07ba_odBoxOk 11
      ⟨221, 225, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od11_58 :
    b6r3a_07ba_odBoxOk 11
      ⟨225, 229, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od11_59 :
    b6r3a_07ba_odBoxOk 11
      ⟨229, 233, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od11_60 :
    b6r3a_07ba_odBoxOk 11
      ⟨233, 237, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od11_61 :
    b6r3a_07ba_odBoxOk 11
      ⟨237, 241, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od11_62 :
    b6r3a_07ba_odBoxOk 11
      ⟨241, 245, 8, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od11_63 :
    b6r3a_07ba_odBoxOk 11
      ⟨245, 249, 8, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od11_64 :
    b6r3a_07ba_odBoxOk 11
      ⟨249, 253, 8, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od11_65 :
    b6r3a_07ba_odBoxOk 11
      ⟨253, 261, 8, 17, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od11_66 :
    b6r3a_07ba_odBoxOk 11
      ⟨261, 269, 8, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od11_67 :
    b6r3a_07ba_odBoxOk 11
      ⟨269, 277, 8, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od11_68 :
    b6r3a_07ba_odBoxOk 11
      ⟨277, 285, 8, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od11_69 :
    b6r3a_07ba_odBoxOk 11
      ⟨285, 293, 8, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od11_70 :
    b6r3a_07ba_odBoxOk 11
      ⟨293, 301, 8, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od11_71 :
    b6r3a_07ba_odBoxOk 11
      ⟨301, 309, 8, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od11_72 :
    b6r3a_07ba_odBoxOk 11
      ⟨309, 317, 8, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od11_73 :
    b6r3a_07ba_odBoxOk 11
      ⟨317, 325, 8, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od11_74 :
    b6r3a_07ba_odBoxOk 11
      ⟨325, 333, 8, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od11_75 :
    b6r3a_07ba_odBoxOk 11
      ⟨333, 341, 8, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od11_76 :
    b6r3a_07ba_odBoxOk 11
      ⟨341, 349, 8, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od11_77 :
    b6r3a_07ba_odBoxOk 11
      ⟨349, 357, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od11_78 :
    b6r3a_07ba_odBoxOk 11
      ⟨357, 365, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od11_79 :
    b6r3a_07ba_odBoxOk 11
      ⟨365, 373, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od11_80 :
    b6r3a_07ba_odBoxOk 11
      ⟨373, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r3a_07ba_od11_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_07ba_pPos b6r3a_07ba_pNeg b6r3a_07ba_pPosCol b6r3a_07ba_pNegCol
      41402 41409 111900 111920 80000 11
      48 1
      233 8 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_07ba_pPos b6r3a_07ba_pNeg b6r3a_07ba_pPosCol b6r3a_07ba_pNegCol
      41402 41409 111900 111920 80000 11
      48 1
      12 1 (b6r3a_07ba_od11_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od11_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od11_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od11_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od11_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od11_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od11_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od11_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od11_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od11_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od11_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od11_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od11_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od11_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od11_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od11_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od11_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od11_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od11_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od11_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od11_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od11_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od11_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od11_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od11_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od11_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od11_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od11_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od11_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od11_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od11_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od11_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od11_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od11_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od11_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od11_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od11_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od11_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od11_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od11_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od11_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od11_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od11_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od11_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od11_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od11_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od11_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od11_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od11_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od11_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od11_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od11_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od11_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od11_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od11_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od11_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od11_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od11_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od11_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od11_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od11_59 <|
  hr
private theorem b6r3a_07ba_od11_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_07ba_pPos b6r3a_07ba_pNeg b6r3a_07ba_pPosCol b6r3a_07ba_pNegCol
      41402 41409 111900 111920 80000 11
      48 1
      233 8 b6r3a_07ba_od11_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od11_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od11_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od11_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od11_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od11_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od11_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od11_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od11_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od11_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od11_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od11_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od11_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od11_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od11_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od11_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od11_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od11_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od11_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od11_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od11_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r3a_07ba_od11_80 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r3a_07ba_od11_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r3a_07ba_pPos b6r3a_07ba_pNeg b6r3a_07ba_pPosCol b6r3a_07ba_pNegCol
      41402 41409 111900 111920 80000 11
      48 1
      12 1 b6r3a_07ba_od11_boxes = true :=
  b6r3a_07ba_od11_ok_s0 <|
  b6r3a_07ba_od11_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
