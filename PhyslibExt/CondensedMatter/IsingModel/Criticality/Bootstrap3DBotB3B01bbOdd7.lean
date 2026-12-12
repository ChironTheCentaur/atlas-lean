/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B01bbCore

/-!
# Mixed Odd Chunk 7 for `[0.517,0.5184]x[1.2705,1.272]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `b3b_01bb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b3b_01bb_od7_0 :
    b3b_01bb_odBoxOk 7
      ⟨64, 65, 8, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_01bb_od7_1 :
    b3b_01bb_odBoxOk 7
      ⟨130, 131, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_01bb_od7_2 :
    b3b_01bb_odBoxOk 7
      ⟨131, 132, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_01bb_od7_3 :
    b3b_01bb_odBoxOk 7
      ⟨132, 133, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_01bb_od7_4 :
    b3b_01bb_odBoxOk 7
      ⟨266, 267, 32, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_01bb_od7_5 :
    b3b_01bb_odBoxOk 7
      ⟨267, 268, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_01bb_od7_6 :
    b3b_01bb_odBoxOk 7
      ⟨268, 269, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_01bb_od7_7 :
    b3b_01bb_odBoxOk 7
      ⟨269, 270, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_01bb_od7_8 :
    b3b_01bb_odBoxOk 7
      ⟨270, 271, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_01bb_od7_9 :
    b3b_01bb_odBoxOk 7
      ⟨271, 272, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_01bb_od7_10 :
    b3b_01bb_odBoxOk 7
      ⟨272, 273, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_01bb_od7_11 :
    b3b_01bb_odBoxOk 7
      ⟨273, 274, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_01bb_od7_12 :
    b3b_01bb_odBoxOk 7
      ⟨274, 275, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_01bb_od7_13 :
    b3b_01bb_odBoxOk 7
      ⟨275, 276, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_01bb_od7_14 :
    b3b_01bb_odBoxOk 7
      ⟨276, 277, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_01bb_od7_15 :
    b3b_01bb_odBoxOk 7
      ⟨277, 278, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_01bb_od7_16 :
    b3b_01bb_odBoxOk 7
      ⟨139, 140, 16, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_01bb_od7_17 :
    b3b_01bb_odBoxOk 7
      ⟨140, 141, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_01bb_od7_18 :
    b3b_01bb_odBoxOk 7
      ⟨141, 142, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_01bb_od7_19 :
    b3b_01bb_odBoxOk 7
      ⟨142, 143, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_01bb_od7_20 :
    b3b_01bb_odBoxOk 7
      ⟨143, 144, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_01bb_od7_21 :
    b3b_01bb_odBoxOk 7
      ⟨144, 145, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_01bb_od7_22 :
    b3b_01bb_odBoxOk 7
      ⟨145, 146, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_01bb_od7_23 :
    b3b_01bb_odBoxOk 7
      ⟨146, 147, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_01bb_od7_24 :
    b3b_01bb_odBoxOk 7
      ⟨147, 148, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_01bb_od7_25 :
    b3b_01bb_odBoxOk 7
      ⟨148, 149, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_01bb_od7_26 :
    b3b_01bb_odBoxOk 7
      ⟨149, 150, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_01bb_od7_27 :
    b3b_01bb_odBoxOk 7
      ⟨150, 151, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_01bb_od7_28 :
    b3b_01bb_odBoxOk 7
      ⟨151, 153, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_01bb_od7_29 :
    b3b_01bb_odBoxOk 7
      ⟨153, 155, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_01bb_od7_30 :
    b3b_01bb_odBoxOk 7
      ⟨155, 157, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_01bb_od7_31 :
    b3b_01bb_odBoxOk 7
      ⟨157, 159, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_01bb_od7_32 :
    b3b_01bb_odBoxOk 7
      ⟨159, 161, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_01bb_od7_33 :
    b3b_01bb_odBoxOk 7
      ⟨161, 163, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_01bb_od7_34 :
    b3b_01bb_odBoxOk 7
      ⟨163, 165, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_01bb_od7_35 :
    b3b_01bb_odBoxOk 7
      ⟨165, 167, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_01bb_od7_36 :
    b3b_01bb_odBoxOk 7
      ⟨167, 169, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_01bb_od7_37 :
    b3b_01bb_odBoxOk 7
      ⟨169, 171, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_01bb_od7_38 :
    b3b_01bb_odBoxOk 7
      ⟨171, 173, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_01bb_od7_39 :
    b3b_01bb_odBoxOk 7
      ⟨173, 175, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_01bb_od7_40 :
    b3b_01bb_odBoxOk 7
      ⟨175, 177, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_01bb_od7_41 :
    b3b_01bb_odBoxOk 7
      ⟨177, 179, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_01bb_od7_42 :
    b3b_01bb_odBoxOk 7
      ⟨179, 183, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_01bb_od7_43 :
    b3b_01bb_odBoxOk 7
      ⟨183, 187, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_01bb_od7_44 :
    b3b_01bb_odBoxOk 7
      ⟨187, 191, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_01bb_od7_45 :
    b3b_01bb_odBoxOk 7
      ⟨191, 195, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_01bb_od7_46 :
    b3b_01bb_odBoxOk 7
      ⟨195, 199, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_01bb_od7_47 :
    b3b_01bb_odBoxOk 7
      ⟨199, 203, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_01bb_od7_48 :
    b3b_01bb_odBoxOk 7
      ⟨203, 207, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_01bb_od7_49 :
    b3b_01bb_odBoxOk 7
      ⟨207, 211, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_01bb_od7_50 :
    b3b_01bb_odBoxOk 7
      ⟨211, 215, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_01bb_od7_51 :
    b3b_01bb_odBoxOk 7
      ⟨215, 219, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_01bb_od7_52 :
    b3b_01bb_odBoxOk 7
      ⟨219, 223, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_01bb_od7_53 :
    b3b_01bb_odBoxOk 7
      ⟨223, 227, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_01bb_od7_54 :
    b3b_01bb_odBoxOk 7
      ⟨227, 231, 16, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_01bb_od7_55 :
    b3b_01bb_odBoxOk 7
      ⟨231, 239, 16, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_01bb_od7_56 :
    b3b_01bb_odBoxOk 7
      ⟨239, 247, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_01bb_od7_57 :
    b3b_01bb_odBoxOk 7
      ⟨247, 255, 16, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_01bb_od7_58 :
    b3b_01bb_odBoxOk 7
      ⟨255, 263, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_01bb_od7_59 :
    b3b_01bb_odBoxOk 7
      ⟨263, 271, 16, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_01bb_od7_60 :
    b3b_01bb_odBoxOk 7
      ⟨271, 279, 16, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_01bb_od7_61 :
    b3b_01bb_odBoxOk 7
      ⟨279, 287, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_01bb_od7_62 :
    b3b_01bb_odBoxOk 7
      ⟨287, 295, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_01bb_od7_63 :
    b3b_01bb_odBoxOk 7
      ⟨295, 303, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_01bb_od7_64 :
    b3b_01bb_odBoxOk 7
      ⟨303, 311, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_01bb_od7_65 :
    b3b_01bb_odBoxOk 7
      ⟨311, 319, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_01bb_od7_66 :
    b3b_01bb_odBoxOk 7
      ⟨319, 327, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_01bb_od7_67 :
    b3b_01bb_odBoxOk 7
      ⟨327, 335, 16, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_01bb_od7_68 :
    b3b_01bb_odBoxOk 7
      ⟨335, 351, 16, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_01bb_od7_69 :
    b3b_01bb_odBoxOk 7
      ⟨351, 367, 16, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_01bb_od7_70 :
    b3b_01bb_odBoxOk 7
      ⟨367, 383, 16, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_01bb_od7_71 :
    b3b_01bb_odBoxOk 7
      ⟨383, 399, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_01bb_od7_72 :
    b3b_01bb_odBoxOk 7
      ⟨399, 415, 16, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_01bb_od7_73 :
    b3b_01bb_odBoxOk 7
      ⟨415, 431, 16, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_01bb_od7_74 :
    b3b_01bb_odBoxOk 7
      ⟨431, 447, 16, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_01bb_od7_75 :
    b3b_01bb_odBoxOk 7
      ⟨447, 463, 16, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_01bb_od7_76 :
    b3b_01bb_odBoxOk 7
      ⟨463, 479, 16, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_01bb_od7_77 :
    b3b_01bb_odBoxOk 7
      ⟨479, 495, 16, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_01bb_od7_78 :
    b3b_01bb_odBoxOk 7
      ⟨495, 511, 16, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_01bb_od7_79 :
    b3b_01bb_odBoxOk 7
      ⟨511, 527, 16, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_01bb_od7_80 :
    b3b_01bb_odBoxOk 7
      ⟨527, 543, 16, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_01bb_od7_81 :
    b3b_01bb_odBoxOk 7
      ⟨543, 575, 16, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_01bb_od7_82 :
    b3b_01bb_odBoxOk 7
      ⟨575, 607, 16, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_01bb_od7_83 :
    b3b_01bb_odBoxOk 7
      ⟨607, 639, 16, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_01bb_od7_84 :
    b3b_01bb_odBoxOk 7
      ⟨639, 671, 16, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_01bb_od7_85 :
    b3b_01bb_odBoxOk 7
      ⟨671, 703, 16, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_01bb_od7_86 :
    b3b_01bb_odBoxOk 7
      ⟨703, 735, 16, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_01bb_od7_87 :
    b3b_01bb_odBoxOk 7
      ⟨735, 768, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_01bb_od7_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_01bb_pPos b3b_01bb_pNeg b3b_01bb_pPosCol b3b_01bb_pNegCol
      5170 5184 12705 12720 10000 7
      48 1
      271 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_01bb_pPos b3b_01bb_pNeg b3b_01bb_pPosCol b3b_01bb_pNegCol
      5170 5184 12705 12720 10000 7
      48 1
      8 1 (b3b_01bb_od7_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_01bb_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_01bb_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_01bb_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_01bb_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_01bb_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_01bb_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_01bb_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_01bb_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_01bb_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_01bb_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_01bb_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_01bb_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_01bb_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_01bb_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_01bb_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_01bb_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_01bb_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_01bb_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_01bb_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_01bb_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_01bb_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_01bb_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_01bb_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_01bb_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_01bb_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_01bb_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_01bb_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_01bb_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_01bb_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_01bb_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_01bb_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_01bb_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_01bb_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_01bb_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_01bb_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_01bb_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_01bb_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_01bb_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_01bb_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_01bb_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_01bb_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_01bb_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_01bb_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_01bb_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_01bb_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_01bb_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_01bb_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_01bb_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_01bb_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_01bb_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_01bb_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_01bb_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_01bb_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_01bb_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_01bb_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_01bb_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_01bb_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_01bb_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_01bb_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_01bb_od7_59 <|
  hr
private theorem b3b_01bb_od7_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_01bb_pPos b3b_01bb_pNeg b3b_01bb_pPosCol b3b_01bb_pNegCol
      5170 5184 12705 12720 10000 7
      48 1
      271 16 b3b_01bb_od7_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_01bb_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_01bb_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_01bb_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_01bb_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_01bb_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_01bb_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_01bb_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_01bb_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_01bb_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_01bb_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_01bb_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_01bb_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_01bb_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_01bb_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_01bb_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_01bb_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_01bb_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_01bb_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_01bb_od7_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_01bb_od7_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_01bb_od7_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_01bb_od7_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_01bb_od7_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_01bb_od7_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_01bb_od7_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_01bb_od7_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_01bb_od7_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_01bb_od7_87 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b3b_01bb_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_01bb_pPos b3b_01bb_pNeg b3b_01bb_pPosCol b3b_01bb_pNegCol
      5170 5184 12705 12720 10000 7
      48 1
      8 1 b3b_01bb_od7_boxes = true :=
  b3b_01bb_od7_ok_s0 <|
  b3b_01bb_od7_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
