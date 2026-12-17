/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5AR00abbCore

/-!
# Mixed Odd Chunk 1 for `[0.51805,0.5184]x[1.375354,1.375708]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [1..1]` for `b5ar_00abb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5ar_00abb_od1_0 :
    b5ar_00abb_odBoxOk 1
      ⟨64, 65, 32, 46, 14, 4, true⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od1_1 :
    b5ar_00abb_odBoxOk 1
      ⟨65, 67, 32, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od1_2 :
    b5ar_00abb_odBoxOk 1
      ⟨67, 71, 32, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od1_3 :
    b5ar_00abb_odBoxOk 1
      ⟨71, 75, 32, 46, 9, 3, true⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od1_4 :
    b5ar_00abb_odBoxOk 1
      ⟨75, 79, 32, 46, 10, 0, true⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od1_5 :
    b5ar_00abb_odBoxOk 1
      ⟨79, 83, 32, 46, 9, 0, true⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od1_6 :
    b5ar_00abb_odBoxOk 1
      ⟨83, 87, 32, 46, 10, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od1_7 :
    b5ar_00abb_odBoxOk 1
      ⟨87, 91, 32, 46, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od1_8 :
    b5ar_00abb_odBoxOk 1
      ⟨91, 95, 32, 46, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od1_9 :
    b5ar_00abb_odBoxOk 1
      ⟨95, 99, 32, 46, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od1_10 :
    b5ar_00abb_odBoxOk 1
      ⟨99, 103, 32, 45, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od1_11 :
    b5ar_00abb_odBoxOk 1
      ⟨103, 107, 32, 45, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od1_12 :
    b5ar_00abb_odBoxOk 1
      ⟨107, 111, 32, 45, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od1_13 :
    b5ar_00abb_odBoxOk 1
      ⟨111, 115, 32, 45, 10, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od1_14 :
    b5ar_00abb_odBoxOk 1
      ⟨115, 119, 32, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od1_15 :
    b5ar_00abb_odBoxOk 1
      ⟨119, 123, 32, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od1_16 :
    b5ar_00abb_odBoxOk 1
      ⟨123, 127, 32, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od1_17 :
    b5ar_00abb_odBoxOk 1
      ⟨127, 131, 32, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od1_18 :
    b5ar_00abb_odBoxOk 1
      ⟨131, 135, 32, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od1_19 :
    b5ar_00abb_odBoxOk 1
      ⟨135, 139, 32, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od1_20 :
    b5ar_00abb_odBoxOk 1
      ⟨139, 143, 32, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od1_21 :
    b5ar_00abb_odBoxOk 1
      ⟨143, 147, 32, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od1_22 :
    b5ar_00abb_odBoxOk 1
      ⟨147, 151, 32, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od1_23 :
    b5ar_00abb_odBoxOk 1
      ⟨151, 155, 32, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od1_24 :
    b5ar_00abb_odBoxOk 1
      ⟨155, 159, 32, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od1_25 :
    b5ar_00abb_odBoxOk 1
      ⟨159, 163, 32, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od1_26 :
    b5ar_00abb_odBoxOk 1
      ⟨163, 167, 32, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od1_27 :
    b5ar_00abb_odBoxOk 1
      ⟨167, 171, 32, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od1_28 :
    b5ar_00abb_odBoxOk 1
      ⟨171, 175, 32, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od1_29 :
    b5ar_00abb_odBoxOk 1
      ⟨175, 179, 32, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od1_30 :
    b5ar_00abb_odBoxOk 1
      ⟨179, 183, 32, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od1_31 :
    b5ar_00abb_odBoxOk 1
      ⟨183, 191, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od1_32 :
    b5ar_00abb_odBoxOk 1
      ⟨191, 199, 32, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od1_33 :
    b5ar_00abb_odBoxOk 1
      ⟨199, 207, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od1_34 :
    b5ar_00abb_odBoxOk 1
      ⟨207, 215, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od1_35 :
    b5ar_00abb_odBoxOk 1
      ⟨215, 223, 32, 42, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od1_36 :
    b5ar_00abb_odBoxOk 1
      ⟨223, 231, 32, 42, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od1_37 :
    b5ar_00abb_odBoxOk 1
      ⟨231, 239, 32, 41, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od1_38 :
    b5ar_00abb_odBoxOk 1
      ⟨239, 247, 32, 41, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od1_39 :
    b5ar_00abb_odBoxOk 1
      ⟨247, 255, 32, 41, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od1_40 :
    b5ar_00abb_odBoxOk 1
      ⟨255, 263, 32, 41, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od1_41 :
    b5ar_00abb_odBoxOk 1
      ⟨263, 271, 32, 40, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od1_42 :
    b5ar_00abb_odBoxOk 1
      ⟨271, 279, 32, 40, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od1_43 :
    b5ar_00abb_odBoxOk 1
      ⟨279, 287, 32, 40, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od1_44 :
    b5ar_00abb_odBoxOk 1
      ⟨287, 295, 32, 40, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od1_45 :
    b5ar_00abb_odBoxOk 1
      ⟨295, 303, 32, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od1_46 :
    b5ar_00abb_odBoxOk 1
      ⟨303, 311, 32, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od1_47 :
    b5ar_00abb_odBoxOk 1
      ⟨311, 319, 32, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od1_48 :
    b5ar_00abb_odBoxOk 1
      ⟨319, 327, 32, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od1_49 :
    b5ar_00abb_odBoxOk 1
      ⟨327, 335, 32, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od1_50 :
    b5ar_00abb_odBoxOk 1
      ⟨335, 343, 32, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od1_51 :
    b5ar_00abb_odBoxOk 1
      ⟨343, 351, 32, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od1_52 :
    b5ar_00abb_odBoxOk 1
      ⟨351, 359, 32, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od1_53 :
    b5ar_00abb_odBoxOk 1
      ⟨359, 367, 32, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od1_54 :
    b5ar_00abb_odBoxOk 1
      ⟨367, 375, 32, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od1_55 :
    b5ar_00abb_odBoxOk 1
      ⟨375, 383, 32, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od1_56 :
    b5ar_00abb_odBoxOk 1
      ⟨383, 391, 32, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od1_57 :
    b5ar_00abb_odBoxOk 1
      ⟨391, 399, 32, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od1_58 :
    b5ar_00abb_odBoxOk 1
      ⟨399, 407, 32, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od1_59 :
    b5ar_00abb_odBoxOk 1
      ⟨407, 415, 32, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od1_60 :
    b5ar_00abb_odBoxOk 1
      ⟨415, 423, 32, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od1_61 :
    b5ar_00abb_odBoxOk 1
      ⟨423, 431, 32, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od1_62 :
    b5ar_00abb_odBoxOk 1
      ⟨431, 447, 32, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od1_63 :
    b5ar_00abb_odBoxOk 1
      ⟨447, 463, 32, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od1_64 :
    b5ar_00abb_odBoxOk 1
      ⟨463, 479, 32, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od1_65 :
    b5ar_00abb_odBoxOk 1
      ⟨479, 495, 32, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od1_66 :
    b5ar_00abb_odBoxOk 1
      ⟨495, 511, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od1_67 :
    b5ar_00abb_odBoxOk 1
      ⟨511, 527, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od1_68 :
    b5ar_00abb_odBoxOk 1
      ⟨527, 543, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od1_69 :
    b5ar_00abb_odBoxOk 1
      ⟨543, 559, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od1_70 :
    b5ar_00abb_odBoxOk 1
      ⟨559, 575, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od1_71 :
    b5ar_00abb_odBoxOk 1
      ⟨575, 607, 32, 31, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od1_72 :
    b5ar_00abb_odBoxOk 1
      ⟨607, 639, 32, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od1_73 :
    b5ar_00abb_odBoxOk 1
      ⟨639, 671, 32, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od1_74 :
    b5ar_00abb_odBoxOk 1
      ⟨671, 703, 32, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od1_75 :
    b5ar_00abb_odBoxOk 1
      ⟨703, 735, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od1_76 :
    b5ar_00abb_odBoxOk 1
      ⟨735, 767, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od1_77 :
    b5ar_00abb_odBoxOk 1
      ⟨767, 799, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od1_78 :
    b5ar_00abb_odBoxOk 1
      ⟨799, 863, 32, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od1_79 :
    b5ar_00abb_odBoxOk 1
      ⟨863, 927, 32, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od1_80 :
    b5ar_00abb_odBoxOk 1
      ⟨927, 991, 32, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od1_81 :
    b5ar_00abb_odBoxOk 1
      ⟨991, 1055, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od1_82 :
    b5ar_00abb_odBoxOk 1
      ⟨1055, 1119, 32, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od1_83 :
    b5ar_00abb_odBoxOk 1
      ⟨1119, 1183, 32, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od1_84 :
    b5ar_00abb_odBoxOk 1
      ⟨1183, 1247, 32, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od1_85 :
    b5ar_00abb_odBoxOk 1
      ⟨1247, 1375, 32, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od1_86 :
    b5ar_00abb_odBoxOk 1
      ⟨1375, 1503, 32, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od1_87 :
    b5ar_00abb_odBoxOk 1
      ⟨1503, 1536, 32, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_00abb_pPos b5ar_00abb_pNeg b5ar_00abb_pPosCol b5ar_00abb_pNegCol
      124332 124416 330085 330170 240000 1
      48 1
      415 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_00abb_pPos b5ar_00abb_pNeg b5ar_00abb_pPosCol b5ar_00abb_pNegCol
      124332 124416 330085 330170 240000 1
      48 1
      2 1 (b5ar_00abb_od1_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od1_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od1_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od1_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od1_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od1_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od1_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od1_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od1_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od1_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od1_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od1_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od1_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od1_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od1_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od1_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od1_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od1_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od1_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od1_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od1_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od1_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od1_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od1_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od1_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od1_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od1_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od1_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od1_59 <|
  hr
private theorem b5ar_00abb_od1_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_00abb_pPos b5ar_00abb_pNeg b5ar_00abb_pPosCol b5ar_00abb_pNegCol
      124332 124416 330085 330170 240000 1
      48 1
      415 32 b5ar_00abb_od1_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od1_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od1_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od1_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od1_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od1_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od1_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od1_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od1_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od1_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od1_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od1_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od1_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od1_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od1_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od1_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od1_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od1_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od1_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od1_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od1_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od1_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od1_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od1_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od1_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od1_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od1_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od1_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od1_87 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b5ar_00abb_od1_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_00abb_pPos b5ar_00abb_pNeg b5ar_00abb_pPosCol b5ar_00abb_pNegCol
      124332 124416 330085 330170 240000 1
      48 1
      2 1 b5ar_00abb_od1_boxes = true :=
  b5ar_00abb_od1_ok_s0 <|
  b5ar_00abb_od1_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
