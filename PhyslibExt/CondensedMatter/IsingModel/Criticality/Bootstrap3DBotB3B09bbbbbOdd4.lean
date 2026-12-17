/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B09bbbbbCore

/-!
# Mixed Odd Chunk 4 for `[0.51805,0.5184]x[1.31925,1.32]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `b3b_09bbbbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b3b_09bbbbb_od4_0 :
    b3b_09bbbbb_odBoxOk 4
      ⟨80, 81, 16, 43, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_1 :
    b3b_09bbbbb_odBoxOk 4
      ⟨81, 82, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_2 :
    b3b_09bbbbb_odBoxOk 4
      ⟨82, 83, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_3 :
    b3b_09bbbbb_odBoxOk 4
      ⟨83, 85, 16, 43, 12, 4, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_4 :
    b3b_09bbbbb_odBoxOk 4
      ⟨85, 87, 16, 43, 12, 4, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_5 :
    b3b_09bbbbb_odBoxOk 4
      ⟨87, 88, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_6 :
    b3b_09bbbbb_odBoxOk 4
      ⟨88, 89, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_7 :
    b3b_09bbbbb_odBoxOk 4
      ⟨89, 90, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_8 :
    b3b_09bbbbb_odBoxOk 4
      ⟨90, 91, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_9 :
    b3b_09bbbbb_odBoxOk 4
      ⟨91, 92, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_10 :
    b3b_09bbbbb_odBoxOk 4
      ⟨184, 185, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_11 :
    b3b_09bbbbb_odBoxOk 4
      ⟨185, 186, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_12 :
    b3b_09bbbbb_odBoxOk 4
      ⟨186, 187, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_13 :
    b3b_09bbbbb_odBoxOk 4
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_14 :
    b3b_09bbbbb_odBoxOk 4
      ⟨188, 189, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_15 :
    b3b_09bbbbb_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_16 :
    b3b_09bbbbb_odBoxOk 4
      ⟨190, 191, 32, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_17 :
    b3b_09bbbbb_odBoxOk 4
      ⟨382, 383, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_18 :
    b3b_09bbbbb_odBoxOk 4
      ⟨383, 384, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_19 :
    b3b_09bbbbb_odBoxOk 4
      ⟨384, 385, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_20 :
    b3b_09bbbbb_odBoxOk 4
      ⟨770, 771, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_21 :
    b3b_09bbbbb_odBoxOk 4
      ⟨771, 772, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_22 :
    b3b_09bbbbb_odBoxOk 4
      ⟨772, 773, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_23 :
    b3b_09bbbbb_odBoxOk 4
      ⟨773, 774, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_24 :
    b3b_09bbbbb_odBoxOk 4
      ⟨774, 775, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_25 :
    b3b_09bbbbb_odBoxOk 4
      ⟨775, 776, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_26 :
    b3b_09bbbbb_odBoxOk 4
      ⟨388, 389, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_27 :
    b3b_09bbbbb_odBoxOk 4
      ⟨389, 390, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_28 :
    b3b_09bbbbb_odBoxOk 4
      ⟨390, 391, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_29 :
    b3b_09bbbbb_odBoxOk 4
      ⟨391, 392, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_30 :
    b3b_09bbbbb_odBoxOk 4
      ⟨196, 197, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_31 :
    b3b_09bbbbb_odBoxOk 4
      ⟨197, 198, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_32 :
    b3b_09bbbbb_odBoxOk 4
      ⟨198, 199, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_33 :
    b3b_09bbbbb_odBoxOk 4
      ⟨199, 200, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_34 :
    b3b_09bbbbb_odBoxOk 4
      ⟨100, 101, 16, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_35 :
    b3b_09bbbbb_odBoxOk 4
      ⟨101, 102, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_36 :
    b3b_09bbbbb_odBoxOk 4
      ⟨102, 103, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_37 :
    b3b_09bbbbb_odBoxOk 4
      ⟨103, 104, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_38 :
    b3b_09bbbbb_odBoxOk 4
      ⟨104, 105, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_39 :
    b3b_09bbbbb_odBoxOk 4
      ⟨105, 106, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_40 :
    b3b_09bbbbb_odBoxOk 4
      ⟨53, 54, 8, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_41 :
    b3b_09bbbbb_odBoxOk 4
      ⟨54, 55, 8, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_42 :
    b3b_09bbbbb_odBoxOk 4
      ⟨55, 56, 8, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_43 :
    b3b_09bbbbb_odBoxOk 4
      ⟨56, 57, 8, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_44 :
    b3b_09bbbbb_odBoxOk 4
      ⟨57, 58, 8, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_45 :
    b3b_09bbbbb_odBoxOk 4
      ⟨58, 59, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_46 :
    b3b_09bbbbb_odBoxOk 4
      ⟨59, 60, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_47 :
    b3b_09bbbbb_odBoxOk 4
      ⟨60, 61, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_48 :
    b3b_09bbbbb_odBoxOk 4
      ⟨61, 62, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_49 :
    b3b_09bbbbb_odBoxOk 4
      ⟨62, 63, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_50 :
    b3b_09bbbbb_odBoxOk 4
      ⟨63, 65, 8, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_51 :
    b3b_09bbbbb_odBoxOk 4
      ⟨65, 67, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_52 :
    b3b_09bbbbb_odBoxOk 4
      ⟨67, 69, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_53 :
    b3b_09bbbbb_odBoxOk 4
      ⟨69, 71, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_54 :
    b3b_09bbbbb_odBoxOk 4
      ⟨71, 73, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_55 :
    b3b_09bbbbb_odBoxOk 4
      ⟨73, 75, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_56 :
    b3b_09bbbbb_odBoxOk 4
      ⟨75, 77, 8, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_57 :
    b3b_09bbbbb_odBoxOk 4
      ⟨77, 79, 8, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_58 :
    b3b_09bbbbb_odBoxOk 4
      ⟨79, 81, 8, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_59 :
    b3b_09bbbbb_odBoxOk 4
      ⟨81, 83, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_60 :
    b3b_09bbbbb_odBoxOk 4
      ⟨83, 85, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_61 :
    b3b_09bbbbb_odBoxOk 4
      ⟨85, 87, 8, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_62 :
    b3b_09bbbbb_odBoxOk 4
      ⟨87, 89, 8, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_63 :
    b3b_09bbbbb_odBoxOk 4
      ⟨89, 93, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_64 :
    b3b_09bbbbb_odBoxOk 4
      ⟨93, 97, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_65 :
    b3b_09bbbbb_odBoxOk 4
      ⟨97, 101, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_66 :
    b3b_09bbbbb_odBoxOk 4
      ⟨101, 105, 8, 36, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_67 :
    b3b_09bbbbb_odBoxOk 4
      ⟨105, 109, 8, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_68 :
    b3b_09bbbbb_odBoxOk 4
      ⟨109, 113, 8, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_69 :
    b3b_09bbbbb_odBoxOk 4
      ⟨113, 117, 8, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_70 :
    b3b_09bbbbb_odBoxOk 4
      ⟨117, 121, 8, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_71 :
    b3b_09bbbbb_odBoxOk 4
      ⟨121, 125, 8, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_72 :
    b3b_09bbbbb_odBoxOk 4
      ⟨125, 129, 8, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_73 :
    b3b_09bbbbb_odBoxOk 4
      ⟨129, 137, 8, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_74 :
    b3b_09bbbbb_odBoxOk 4
      ⟨137, 145, 8, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_75 :
    b3b_09bbbbb_odBoxOk 4
      ⟨145, 153, 8, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_76 :
    b3b_09bbbbb_odBoxOk 4
      ⟨153, 161, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_77 :
    b3b_09bbbbb_odBoxOk 4
      ⟨161, 169, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_78 :
    b3b_09bbbbb_odBoxOk 4
      ⟨169, 177, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_79 :
    b3b_09bbbbb_odBoxOk 4
      ⟨177, 185, 8, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_80 :
    b3b_09bbbbb_odBoxOk 4
      ⟨185, 193, 8, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_81 :
    b3b_09bbbbb_odBoxOk 4
      ⟨193, 209, 8, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_82 :
    b3b_09bbbbb_odBoxOk 4
      ⟨209, 225, 8, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_83 :
    b3b_09bbbbb_odBoxOk 4
      ⟨225, 241, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_84 :
    b3b_09bbbbb_odBoxOk 4
      ⟨241, 257, 8, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_85 :
    b3b_09bbbbb_odBoxOk 4
      ⟨257, 273, 8, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_86 :
    b3b_09bbbbb_odBoxOk 4
      ⟨273, 289, 8, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_87 :
    b3b_09bbbbb_odBoxOk 4
      ⟨289, 305, 8, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_88 :
    b3b_09bbbbb_odBoxOk 4
      ⟨305, 321, 8, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_89 :
    b3b_09bbbbb_odBoxOk 4
      ⟨321, 353, 8, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_90 :
    b3b_09bbbbb_odBoxOk 4
      ⟨353, 384, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_09bbbbb_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_09bbbbb_pPos b3b_09bbbbb_pNeg b3b_09bbbbb_pPosCol b3b_09bbbbb_pNegCol
      10361 10368 26385 26400 20000 4
      48 1
      83 8 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_09bbbbb_pPos b3b_09bbbbb_pNeg b3b_09bbbbb_pPosCol b3b_09bbbbb_pNegCol
      10361 10368 26385 26400 20000 4
      48 1
      5 1 (b3b_09bbbbb_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od4_59 <|
  hr
private theorem b3b_09bbbbb_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_09bbbbb_pPos b3b_09bbbbb_pNeg b3b_09bbbbb_pPosCol b3b_09bbbbb_pNegCol
      10361 10368 26385 26400 20000 4
      48 1
      83 8 b3b_09bbbbb_od4_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_09bbbbb_od4_90 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b3b_09bbbbb_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_09bbbbb_pPos b3b_09bbbbb_pNeg b3b_09bbbbb_pPosCol b3b_09bbbbb_pNegCol
      10361 10368 26385 26400 20000 4
      48 1
      5 1 b3b_09bbbbb_od4_boxes = true :=
  b3b_09bbbbb_od4_ok_s0 <|
  b3b_09bbbbb_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
