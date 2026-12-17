/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B18abaCore

/-!
# Mixed Odd Chunk 7 for `[0.51125,0.512]x[1.24,1.24125]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `m5b_18aba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5b_18aba_od7_0 :
    m5b_18aba_odBoxOk 7
      ⟨64, 65, 8, 40, 12, 4, true⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od7_1 :
    m5b_18aba_odBoxOk 7
      ⟨130, 131, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od7_2 :
    m5b_18aba_odBoxOk 7
      ⟨131, 132, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od7_3 :
    m5b_18aba_odBoxOk 7
      ⟨264, 265, 32, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od7_4 :
    m5b_18aba_odBoxOk 7
      ⟨265, 266, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od7_5 :
    m5b_18aba_odBoxOk 7
      ⟨266, 267, 32, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od7_6 :
    m5b_18aba_odBoxOk 7
      ⟨534, 535, 64, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od7_7 :
    m5b_18aba_odBoxOk 7
      ⟨535, 536, 64, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od7_8 :
    m5b_18aba_odBoxOk 7
      ⟨536, 537, 64, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od7_9 :
    m5b_18aba_odBoxOk 7
      ⟨537, 538, 64, 40, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od7_10 :
    m5b_18aba_odBoxOk 7
      ⟨538, 539, 64, 40, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od7_11 :
    m5b_18aba_odBoxOk 7
      ⟨539, 540, 64, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od7_12 :
    m5b_18aba_odBoxOk 7
      ⟨540, 541, 64, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od7_13 :
    m5b_18aba_odBoxOk 7
      ⟨541, 542, 64, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od7_14 :
    m5b_18aba_odBoxOk 7
      ⟨271, 272, 32, 40, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od7_15 :
    m5b_18aba_odBoxOk 7
      ⟨272, 273, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od7_16 :
    m5b_18aba_odBoxOk 7
      ⟨273, 274, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od7_17 :
    m5b_18aba_odBoxOk 7
      ⟨274, 275, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od7_18 :
    m5b_18aba_odBoxOk 7
      ⟨275, 276, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od7_19 :
    m5b_18aba_odBoxOk 7
      ⟨276, 277, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od7_20 :
    m5b_18aba_odBoxOk 7
      ⟨277, 279, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od7_21 :
    m5b_18aba_odBoxOk 7
      ⟨279, 281, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od7_22 :
    m5b_18aba_odBoxOk 7
      ⟨281, 283, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od7_23 :
    m5b_18aba_odBoxOk 7
      ⟨283, 285, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od7_24 :
    m5b_18aba_odBoxOk 7
      ⟨285, 287, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od7_25 :
    m5b_18aba_odBoxOk 7
      ⟨287, 289, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od7_26 :
    m5b_18aba_odBoxOk 7
      ⟨289, 291, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od7_27 :
    m5b_18aba_odBoxOk 7
      ⟨291, 293, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od7_28 :
    m5b_18aba_odBoxOk 7
      ⟨293, 297, 32, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od7_29 :
    m5b_18aba_odBoxOk 7
      ⟨297, 301, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od7_30 :
    m5b_18aba_odBoxOk 7
      ⟨301, 305, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od7_31 :
    m5b_18aba_odBoxOk 7
      ⟨305, 309, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od7_32 :
    m5b_18aba_odBoxOk 7
      ⟨309, 313, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od7_33 :
    m5b_18aba_odBoxOk 7
      ⟨313, 317, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od7_34 :
    m5b_18aba_odBoxOk 7
      ⟨317, 321, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od7_35 :
    m5b_18aba_odBoxOk 7
      ⟨321, 325, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od7_36 :
    m5b_18aba_odBoxOk 7
      ⟨325, 329, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od7_37 :
    m5b_18aba_odBoxOk 7
      ⟨329, 333, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od7_38 :
    m5b_18aba_odBoxOk 7
      ⟨333, 337, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od7_39 :
    m5b_18aba_odBoxOk 7
      ⟨337, 345, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od7_40 :
    m5b_18aba_odBoxOk 7
      ⟨345, 353, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od7_41 :
    m5b_18aba_odBoxOk 7
      ⟨353, 361, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od7_42 :
    m5b_18aba_odBoxOk 7
      ⟨361, 369, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od7_43 :
    m5b_18aba_odBoxOk 7
      ⟨369, 377, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od7_44 :
    m5b_18aba_odBoxOk 7
      ⟨377, 385, 32, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od7_45 :
    m5b_18aba_odBoxOk 7
      ⟨385, 393, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od7_46 :
    m5b_18aba_odBoxOk 7
      ⟨393, 401, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od7_47 :
    m5b_18aba_odBoxOk 7
      ⟨401, 409, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od7_48 :
    m5b_18aba_odBoxOk 7
      ⟨409, 417, 32, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od7_49 :
    m5b_18aba_odBoxOk 7
      ⟨417, 433, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od7_50 :
    m5b_18aba_odBoxOk 7
      ⟨433, 449, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od7_51 :
    m5b_18aba_odBoxOk 7
      ⟨449, 465, 32, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od7_52 :
    m5b_18aba_odBoxOk 7
      ⟨465, 481, 32, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od7_53 :
    m5b_18aba_odBoxOk 7
      ⟨481, 497, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od7_54 :
    m5b_18aba_odBoxOk 7
      ⟨497, 513, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od7_55 :
    m5b_18aba_odBoxOk 7
      ⟨513, 529, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od7_56 :
    m5b_18aba_odBoxOk 7
      ⟨529, 545, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od7_57 :
    m5b_18aba_odBoxOk 7
      ⟨545, 561, 32, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od7_58 :
    m5b_18aba_odBoxOk 7
      ⟨561, 577, 32, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od7_59 :
    m5b_18aba_odBoxOk 7
      ⟨577, 609, 32, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od7_60 :
    m5b_18aba_odBoxOk 7
      ⟨609, 641, 32, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od7_61 :
    m5b_18aba_odBoxOk 7
      ⟨641, 673, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od7_62 :
    m5b_18aba_odBoxOk 7
      ⟨673, 705, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od7_63 :
    m5b_18aba_odBoxOk 7
      ⟨705, 737, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od7_64 :
    m5b_18aba_odBoxOk 7
      ⟨737, 769, 32, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od7_65 :
    m5b_18aba_odBoxOk 7
      ⟨769, 801, 32, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od7_66 :
    m5b_18aba_odBoxOk 7
      ⟨801, 833, 32, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od7_67 :
    m5b_18aba_odBoxOk 7
      ⟨833, 865, 32, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od7_68 :
    m5b_18aba_odBoxOk 7
      ⟨865, 897, 32, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od7_69 :
    m5b_18aba_odBoxOk 7
      ⟨897, 929, 32, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od7_70 :
    m5b_18aba_odBoxOk 7
      ⟨929, 993, 32, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od7_71 :
    m5b_18aba_odBoxOk 7
      ⟨993, 1057, 32, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od7_72 :
    m5b_18aba_odBoxOk 7
      ⟨1057, 1121, 32, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od7_73 :
    m5b_18aba_odBoxOk 7
      ⟨1121, 1185, 32, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od7_74 :
    m5b_18aba_odBoxOk 7
      ⟨1185, 1249, 32, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od7_75 :
    m5b_18aba_odBoxOk 7
      ⟨1249, 1313, 32, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od7_76 :
    m5b_18aba_odBoxOk 7
      ⟨1313, 1377, 32, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od7_77 :
    m5b_18aba_odBoxOk 7
      ⟨1377, 1441, 32, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18aba_od7_78 :
    m5b_18aba_odBoxOk 7
      ⟨1441, 1536, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m5b_18aba_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_18aba_pPos m5b_18aba_pNeg m5b_18aba_pPosCol m5b_18aba_pNegCol
      2045 2048 4960 4965 4000 7
      48 1 8 1 m5b_18aba_od7_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od7_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18aba_od7_78 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
