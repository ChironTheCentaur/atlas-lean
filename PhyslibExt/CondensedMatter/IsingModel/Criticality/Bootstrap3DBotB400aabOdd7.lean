/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB400aabCore

/-!
# Mixed Odd Chunk 7 for `[0.517,0.5177]x[1.32125,1.3225]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `b4_00aab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b4_00aab_od7_0 :
    b4_00aab_odBoxOk 7
      ⟨128, 129, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00aab_od7_1 :
    b4_00aab_odBoxOk 7
      ⟨129, 130, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00aab_od7_2 :
    b4_00aab_odBoxOk 7
      ⟨130, 131, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00aab_od7_3 :
    b4_00aab_odBoxOk 7
      ⟨131, 132, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00aab_od7_4 :
    b4_00aab_odBoxOk 7
      ⟨264, 265, 32, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00aab_od7_5 :
    b4_00aab_odBoxOk 7
      ⟨265, 266, 32, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00aab_od7_6 :
    b4_00aab_odBoxOk 7
      ⟨266, 267, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00aab_od7_7 :
    b4_00aab_odBoxOk 7
      ⟨267, 268, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00aab_od7_8 :
    b4_00aab_odBoxOk 7
      ⟨268, 269, 32, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00aab_od7_9 :
    b4_00aab_odBoxOk 7
      ⟨269, 270, 32, 40, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00aab_od7_10 :
    b4_00aab_odBoxOk 7
      ⟨540, 541, 64, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00aab_od7_11 :
    b4_00aab_odBoxOk 7
      ⟨541, 542, 64, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00aab_od7_12 :
    b4_00aab_odBoxOk 7
      ⟨542, 543, 64, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00aab_od7_13 :
    b4_00aab_odBoxOk 7
      ⟨543, 544, 64, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_00aab_od7_14 :
    b4_00aab_odBoxOk 7
      ⟨544, 545, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aab_od7_15 :
    b4_00aab_odBoxOk 7
      ⟨545, 546, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aab_od7_16 :
    b4_00aab_odBoxOk 7
      ⟨546, 547, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aab_od7_17 :
    b4_00aab_odBoxOk 7
      ⟨547, 548, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aab_od7_18 :
    b4_00aab_odBoxOk 7
      ⟨548, 549, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aab_od7_19 :
    b4_00aab_odBoxOk 7
      ⟨549, 550, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aab_od7_20 :
    b4_00aab_odBoxOk 7
      ⟨275, 276, 32, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aab_od7_21 :
    b4_00aab_odBoxOk 7
      ⟨276, 277, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aab_od7_22 :
    b4_00aab_odBoxOk 7
      ⟨277, 278, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aab_od7_23 :
    b4_00aab_odBoxOk 7
      ⟨278, 279, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aab_od7_24 :
    b4_00aab_odBoxOk 7
      ⟨279, 280, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aab_od7_25 :
    b4_00aab_odBoxOk 7
      ⟨280, 281, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aab_od7_26 :
    b4_00aab_odBoxOk 7
      ⟨281, 282, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aab_od7_27 :
    b4_00aab_odBoxOk 7
      ⟨141, 142, 16, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aab_od7_28 :
    b4_00aab_odBoxOk 7
      ⟨142, 143, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aab_od7_29 :
    b4_00aab_odBoxOk 7
      ⟨143, 144, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aab_od7_30 :
    b4_00aab_odBoxOk 7
      ⟨144, 145, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aab_od7_31 :
    b4_00aab_odBoxOk 7
      ⟨145, 146, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aab_od7_32 :
    b4_00aab_odBoxOk 7
      ⟨146, 147, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aab_od7_33 :
    b4_00aab_odBoxOk 7
      ⟨147, 148, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aab_od7_34 :
    b4_00aab_odBoxOk 7
      ⟨148, 149, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aab_od7_35 :
    b4_00aab_odBoxOk 7
      ⟨149, 150, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aab_od7_36 :
    b4_00aab_odBoxOk 7
      ⟨150, 151, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aab_od7_37 :
    b4_00aab_odBoxOk 7
      ⟨151, 152, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aab_od7_38 :
    b4_00aab_odBoxOk 7
      ⟨76, 77, 8, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aab_od7_39 :
    b4_00aab_odBoxOk 7
      ⟨77, 78, 8, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aab_od7_40 :
    b4_00aab_odBoxOk 7
      ⟨78, 79, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aab_od7_41 :
    b4_00aab_odBoxOk 7
      ⟨79, 80, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aab_od7_42 :
    b4_00aab_odBoxOk 7
      ⟨80, 81, 8, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aab_od7_43 :
    b4_00aab_odBoxOk 7
      ⟨81, 82, 8, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aab_od7_44 :
    b4_00aab_odBoxOk 7
      ⟨82, 83, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aab_od7_45 :
    b4_00aab_odBoxOk 7
      ⟨83, 84, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aab_od7_46 :
    b4_00aab_odBoxOk 7
      ⟨84, 85, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aab_od7_47 :
    b4_00aab_odBoxOk 7
      ⟨85, 86, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aab_od7_48 :
    b4_00aab_odBoxOk 7
      ⟨86, 87, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aab_od7_49 :
    b4_00aab_odBoxOk 7
      ⟨87, 88, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aab_od7_50 :
    b4_00aab_odBoxOk 7
      ⟨88, 89, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aab_od7_51 :
    b4_00aab_odBoxOk 7
      ⟨89, 90, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aab_od7_52 :
    b4_00aab_odBoxOk 7
      ⟨45, 46, 4, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aab_od7_53 :
    b4_00aab_odBoxOk 7
      ⟨46, 47, 4, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aab_od7_54 :
    b4_00aab_odBoxOk 7
      ⟨47, 48, 4, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aab_od7_55 :
    b4_00aab_odBoxOk 7
      ⟨48, 49, 4, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aab_od7_56 :
    b4_00aab_odBoxOk 7
      ⟨49, 50, 4, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aab_od7_57 :
    b4_00aab_odBoxOk 7
      ⟨50, 51, 4, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aab_od7_58 :
    b4_00aab_odBoxOk 7
      ⟨51, 52, 4, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aab_od7_59 :
    b4_00aab_odBoxOk 7
      ⟨52, 53, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aab_od7_60 :
    b4_00aab_odBoxOk 7
      ⟨53, 54, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aab_od7_61 :
    b4_00aab_odBoxOk 7
      ⟨54, 55, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aab_od7_62 :
    b4_00aab_odBoxOk 7
      ⟨55, 56, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aab_od7_63 :
    b4_00aab_odBoxOk 7
      ⟨56, 57, 4, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aab_od7_64 :
    b4_00aab_odBoxOk 7
      ⟨57, 59, 4, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aab_od7_65 :
    b4_00aab_odBoxOk 7
      ⟨59, 61, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aab_od7_66 :
    b4_00aab_odBoxOk 7
      ⟨61, 63, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aab_od7_67 :
    b4_00aab_odBoxOk 7
      ⟨63, 65, 4, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00aab_od7_68 :
    b4_00aab_odBoxOk 7
      ⟨65, 67, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00aab_od7_69 :
    b4_00aab_odBoxOk 7
      ⟨67, 69, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00aab_od7_70 :
    b4_00aab_odBoxOk 7
      ⟨69, 71, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00aab_od7_71 :
    b4_00aab_odBoxOk 7
      ⟨71, 73, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00aab_od7_72 :
    b4_00aab_odBoxOk 7
      ⟨73, 75, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00aab_od7_73 :
    b4_00aab_odBoxOk 7
      ⟨75, 77, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00aab_od7_74 :
    b4_00aab_odBoxOk 7
      ⟨77, 81, 4, 29, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_00aab_od7_75 :
    b4_00aab_odBoxOk 7
      ⟨81, 85, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00aab_od7_76 :
    b4_00aab_odBoxOk 7
      ⟨85, 89, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00aab_od7_77 :
    b4_00aab_odBoxOk 7
      ⟨89, 93, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00aab_od7_78 :
    b4_00aab_odBoxOk 7
      ⟨93, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00aab_od7_79 :
    b4_00aab_odBoxOk 7
      ⟨97, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00aab_od7_80 :
    b4_00aab_odBoxOk 7
      ⟨101, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00aab_od7_81 :
    b4_00aab_odBoxOk 7
      ⟨105, 109, 4, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00aab_od7_82 :
    b4_00aab_odBoxOk 7
      ⟨109, 113, 4, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00aab_od7_83 :
    b4_00aab_odBoxOk 7
      ⟨113, 121, 4, 20, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00aab_od7_84 :
    b4_00aab_odBoxOk 7
      ⟨121, 129, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00aab_od7_85 :
    b4_00aab_odBoxOk 7
      ⟨129, 137, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00aab_od7_86 :
    b4_00aab_odBoxOk 7
      ⟨137, 145, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00aab_od7_87 :
    b4_00aab_odBoxOk 7
      ⟨145, 153, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00aab_od7_88 :
    b4_00aab_odBoxOk 7
      ⟨153, 161, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00aab_od7_89 :
    b4_00aab_odBoxOk 7
      ⟨161, 169, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00aab_od7_90 :
    b4_00aab_odBoxOk 7
      ⟨169, 177, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00aab_od7_91 :
    b4_00aab_odBoxOk 7
      ⟨177, 192, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_00aab_od7_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00aab_pPos b4_00aab_pNeg b4_00aab_pPosCol b4_00aab_pNegCol
      10340 10354 26425 26450 20000 7
      48 1
      53 4 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00aab_pPos b4_00aab_pNeg b4_00aab_pPosCol b4_00aab_pNegCol
      10340 10354 26425 26450 20000 7
      48 1
      8 1 (b4_00aab_od7_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aab_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aab_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aab_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aab_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aab_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aab_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aab_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aab_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aab_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aab_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aab_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aab_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aab_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aab_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aab_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aab_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aab_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aab_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aab_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aab_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aab_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aab_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aab_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aab_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aab_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aab_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aab_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aab_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aab_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aab_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aab_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aab_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aab_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aab_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aab_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aab_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aab_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aab_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aab_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aab_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aab_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aab_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aab_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aab_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aab_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aab_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aab_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aab_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aab_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aab_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aab_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aab_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aab_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aab_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aab_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aab_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aab_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aab_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aab_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aab_od7_59 <|
  hr
private theorem b4_00aab_od7_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00aab_pPos b4_00aab_pNeg b4_00aab_pPosCol b4_00aab_pNegCol
      10340 10354 26425 26450 20000 7
      48 1
      53 4 b4_00aab_od7_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aab_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aab_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aab_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aab_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aab_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aab_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aab_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aab_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aab_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aab_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aab_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aab_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aab_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aab_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aab_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aab_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aab_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aab_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aab_od7_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aab_od7_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aab_od7_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aab_od7_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aab_od7_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aab_od7_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aab_od7_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aab_od7_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aab_od7_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aab_od7_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aab_od7_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aab_od7_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aab_od7_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_00aab_od7_91 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b4_00aab_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_00aab_pPos b4_00aab_pNeg b4_00aab_pPosCol b4_00aab_pNegCol
      10340 10354 26425 26450 20000 7
      48 1
      8 1 b4_00aab_od7_boxes = true :=
  b4_00aab_od7_ok_s0 <|
  b4_00aab_od7_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
