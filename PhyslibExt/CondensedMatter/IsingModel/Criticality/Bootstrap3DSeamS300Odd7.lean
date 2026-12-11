/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS300Core

/-!
# Mixed Odd Chunk 7 for `[0.515,0.5155]x[1.364688,1.36625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `sms3_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem sms3_00_od7_0 :
    sms3_00_odBoxOk 7
      ⟨128, 129, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od7_1 :
    sms3_00_odBoxOk 7
      ⟨129, 130, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od7_2 :
    sms3_00_odBoxOk 7
      ⟨130, 131, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od7_3 :
    sms3_00_odBoxOk 7
      ⟨131, 132, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od7_4 :
    sms3_00_odBoxOk 7
      ⟨132, 133, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od7_5 :
    sms3_00_odBoxOk 7
      ⟨133, 134, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od7_6 :
    sms3_00_odBoxOk 7
      ⟨134, 135, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od7_7 :
    sms3_00_odBoxOk 7
      ⟨135, 136, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem sms3_00_od7_8 :
    sms3_00_odBoxOk 7
      ⟨272, 273, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od7_9 :
    sms3_00_odBoxOk 7
      ⟨273, 274, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od7_10 :
    sms3_00_odBoxOk 7
      ⟨274, 275, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od7_11 :
    sms3_00_odBoxOk 7
      ⟨275, 276, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od7_12 :
    sms3_00_odBoxOk 7
      ⟨276, 277, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od7_13 :
    sms3_00_odBoxOk 7
      ⟨277, 278, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od7_14 :
    sms3_00_odBoxOk 7
      ⟨278, 279, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od7_15 :
    sms3_00_odBoxOk 7
      ⟨279, 280, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od7_16 :
    sms3_00_odBoxOk 7
      ⟨280, 281, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od7_17 :
    sms3_00_odBoxOk 7
      ⟨562, 563, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od7_18 :
    sms3_00_odBoxOk 7
      ⟨563, 564, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od7_19 :
    sms3_00_odBoxOk 7
      ⟨564, 565, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od7_20 :
    sms3_00_odBoxOk 7
      ⟨565, 566, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od7_21 :
    sms3_00_odBoxOk 7
      ⟨566, 567, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od7_22 :
    sms3_00_odBoxOk 7
      ⟨567, 568, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od7_23 :
    sms3_00_odBoxOk 7
      ⟨568, 569, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od7_24 :
    sms3_00_odBoxOk 7
      ⟨569, 571, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od7_25 :
    sms3_00_odBoxOk 7
      ⟨571, 573, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od7_26 :
    sms3_00_odBoxOk 7
      ⟨573, 575, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od7_27 :
    sms3_00_odBoxOk 7
      ⟨575, 577, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od7_28 :
    sms3_00_odBoxOk 7
      ⟨577, 579, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od7_29 :
    sms3_00_odBoxOk 7
      ⟨579, 581, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od7_30 :
    sms3_00_odBoxOk 7
      ⟨581, 585, 64, 39, 12, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od7_31 :
    sms3_00_odBoxOk 7
      ⟨585, 589, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od7_32 :
    sms3_00_odBoxOk 7
      ⟨589, 593, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od7_33 :
    sms3_00_odBoxOk 7
      ⟨593, 597, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od7_34 :
    sms3_00_odBoxOk 7
      ⟨597, 601, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od7_35 :
    sms3_00_odBoxOk 7
      ⟨601, 605, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od7_36 :
    sms3_00_odBoxOk 7
      ⟨605, 609, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od7_37 :
    sms3_00_odBoxOk 7
      ⟨609, 617, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od7_38 :
    sms3_00_odBoxOk 7
      ⟨617, 625, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od7_39 :
    sms3_00_odBoxOk 7
      ⟨625, 633, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od7_40 :
    sms3_00_odBoxOk 7
      ⟨633, 641, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od7_41 :
    sms3_00_odBoxOk 7
      ⟨641, 649, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od7_42 :
    sms3_00_odBoxOk 7
      ⟨649, 657, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od7_43 :
    sms3_00_odBoxOk 7
      ⟨657, 665, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od7_44 :
    sms3_00_odBoxOk 7
      ⟨665, 673, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od7_45 :
    sms3_00_odBoxOk 7
      ⟨673, 689, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od7_46 :
    sms3_00_odBoxOk 7
      ⟨689, 705, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od7_47 :
    sms3_00_odBoxOk 7
      ⟨705, 721, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od7_48 :
    sms3_00_odBoxOk 7
      ⟨721, 737, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od7_49 :
    sms3_00_odBoxOk 7
      ⟨737, 753, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od7_50 :
    sms3_00_odBoxOk 7
      ⟨753, 769, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od7_51 :
    sms3_00_odBoxOk 7
      ⟨769, 785, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od7_52 :
    sms3_00_odBoxOk 7
      ⟨785, 801, 64, 36, 9, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od7_53 :
    sms3_00_odBoxOk 7
      ⟨801, 817, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od7_54 :
    sms3_00_odBoxOk 7
      ⟨817, 833, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od7_55 :
    sms3_00_odBoxOk 7
      ⟨833, 865, 64, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od7_56 :
    sms3_00_odBoxOk 7
      ⟨865, 897, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od7_57 :
    sms3_00_odBoxOk 7
      ⟨897, 929, 64, 34, 8, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od7_58 :
    sms3_00_odBoxOk 7
      ⟨929, 961, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od7_59 :
    sms3_00_odBoxOk 7
      ⟨961, 993, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od7_60 :
    sms3_00_odBoxOk 7
      ⟨993, 1025, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od7_61 :
    sms3_00_odBoxOk 7
      ⟨1025, 1057, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od7_62 :
    sms3_00_odBoxOk 7
      ⟨1057, 1089, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od7_63 :
    sms3_00_odBoxOk 7
      ⟨1089, 1121, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od7_64 :
    sms3_00_odBoxOk 7
      ⟨1121, 1153, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od7_65 :
    sms3_00_odBoxOk 7
      ⟨1153, 1185, 64, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od7_66 :
    sms3_00_odBoxOk 7
      ⟨1185, 1217, 64, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od7_67 :
    sms3_00_odBoxOk 7
      ⟨1217, 1249, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od7_68 :
    sms3_00_odBoxOk 7
      ⟨1249, 1313, 64, 29, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od7_69 :
    sms3_00_odBoxOk 7
      ⟨1313, 1377, 64, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od7_70 :
    sms3_00_odBoxOk 7
      ⟨1377, 1441, 64, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od7_71 :
    sms3_00_odBoxOk 7
      ⟨1441, 1505, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od7_72 :
    sms3_00_odBoxOk 7
      ⟨1505, 1569, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od7_73 :
    sms3_00_odBoxOk 7
      ⟨1569, 1633, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od7_74 :
    sms3_00_odBoxOk 7
      ⟨1633, 1697, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od7_75 :
    sms3_00_odBoxOk 7
      ⟨1697, 1761, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od7_76 :
    sms3_00_odBoxOk 7
      ⟨1761, 1825, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od7_77 :
    sms3_00_odBoxOk 7
      ⟨1825, 1889, 64, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od7_78 :
    sms3_00_odBoxOk 7
      ⟨1889, 1953, 64, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od7_79 :
    sms3_00_odBoxOk 7
      ⟨1953, 2017, 64, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od7_80 :
    sms3_00_odBoxOk 7
      ⟨2017, 2081, 64, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od7_81 :
    sms3_00_odBoxOk 7
      ⟨2081, 2209, 64, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od7_82 :
    sms3_00_odBoxOk 7
      ⟨2209, 2337, 64, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od7_83 :
    sms3_00_odBoxOk 7
      ⟨2337, 2465, 64, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od7_84 :
    sms3_00_odBoxOk 7
      ⟨2465, 2593, 64, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od7_85 :
    sms3_00_odBoxOk 7
      ⟨2593, 2721, 64, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od7_86 :
    sms3_00_odBoxOk 7
      ⟨2721, 2849, 64, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od7_87 :
    sms3_00_odBoxOk 7
      ⟨5698, 5921, 128, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od7_88 :
    sms3_00_odBoxOk 7
      ⟨5921, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem sms3_00_od7_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_pPos sms3_00_pNeg sms3_00_pPosCol sms3_00_pNegCol
      8240 8248 21835 21860 16000 7
      48 1
      993 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_pPos sms3_00_pNeg sms3_00_pPosCol sms3_00_pNegCol
      8240 8248 21835 21860 16000 7
      48 1
      8 1 (sms3_00_od7_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od7_59 <|
  hr
private theorem sms3_00_od7_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_pPos sms3_00_pNeg sms3_00_pPosCol sms3_00_pNegCol
      8240 8248 21835 21860 16000 7
      48 1
      993 64 sms3_00_od7_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od7_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od7_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od7_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od7_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od7_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od7_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od7_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od7_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od7_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od7_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms3_00_od7_88 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem sms3_00_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_pPos sms3_00_pNeg sms3_00_pPosCol sms3_00_pNegCol
      8240 8248 21835 21860 16000 7
      48 1
      8 1 sms3_00_od7_boxes = true :=
  sms3_00_od7_ok_s0 <|
  sms3_00_od7_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
