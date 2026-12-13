/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS200Core

/-!
# Mixed Odd Chunk 9 for `[0.5145,0.515]x[1.3695,1.37075]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..9]` for `sms2_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem sms2_00_od9_0 :
    sms2_00_odBoxOk 9
      ⟨160, 161, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem sms2_00_od9_1 :
    sms2_00_odBoxOk 9
      ⟨161, 162, 16, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem sms2_00_od9_2 :
    sms2_00_odBoxOk 9
      ⟨162, 163, 16, 38, 12, 1, true⟩ = true := by
  decide +kernel
private theorem sms2_00_od9_3 :
    sms2_00_odBoxOk 9
      ⟨326, 327, 32, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem sms2_00_od9_4 :
    sms2_00_odBoxOk 9
      ⟨327, 328, 32, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem sms2_00_od9_5 :
    sms2_00_odBoxOk 9
      ⟨328, 329, 32, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem sms2_00_od9_6 :
    sms2_00_odBoxOk 9
      ⟨329, 330, 32, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem sms2_00_od9_7 :
    sms2_00_odBoxOk 9
      ⟨330, 331, 32, 38, 11, 1, true⟩ = true := by
  decide +kernel
private theorem sms2_00_od9_8 :
    sms2_00_odBoxOk 9
      ⟨331, 332, 32, 38, 11, 1, true⟩ = true := by
  decide +kernel
private theorem sms2_00_od9_9 :
    sms2_00_odBoxOk 9
      ⟨332, 333, 32, 38, 12, 1, true⟩ = true := by
  decide +kernel
private theorem sms2_00_od9_10 :
    sms2_00_odBoxOk 9
      ⟨333, 334, 32, 38, 12, 1, true⟩ = true := by
  decide +kernel
private theorem sms2_00_od9_11 :
    sms2_00_odBoxOk 9
      ⟨334, 335, 32, 38, 11, 1, true⟩ = true := by
  decide +kernel
private theorem sms2_00_od9_12 :
    sms2_00_odBoxOk 9
      ⟨335, 336, 32, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem sms2_00_od9_13 :
    sms2_00_odBoxOk 9
      ⟨336, 337, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od9_14 :
    sms2_00_odBoxOk 9
      ⟨337, 338, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od9_15 :
    sms2_00_odBoxOk 9
      ⟨338, 339, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od9_16 :
    sms2_00_odBoxOk 9
      ⟨339, 340, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od9_17 :
    sms2_00_odBoxOk 9
      ⟨340, 341, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od9_18 :
    sms2_00_odBoxOk 9
      ⟨341, 343, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od9_19 :
    sms2_00_odBoxOk 9
      ⟨343, 345, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od9_20 :
    sms2_00_odBoxOk 9
      ⟨345, 347, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od9_21 :
    sms2_00_odBoxOk 9
      ⟨347, 349, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od9_22 :
    sms2_00_odBoxOk 9
      ⟨349, 351, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od9_23 :
    sms2_00_odBoxOk 9
      ⟨351, 353, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od9_24 :
    sms2_00_odBoxOk 9
      ⟨353, 355, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od9_25 :
    sms2_00_odBoxOk 9
      ⟨355, 359, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od9_26 :
    sms2_00_odBoxOk 9
      ⟨359, 363, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od9_27 :
    sms2_00_odBoxOk 9
      ⟨363, 367, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od9_28 :
    sms2_00_odBoxOk 9
      ⟨367, 371, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od9_29 :
    sms2_00_odBoxOk 9
      ⟨371, 375, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od9_30 :
    sms2_00_odBoxOk 9
      ⟨375, 379, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od9_31 :
    sms2_00_odBoxOk 9
      ⟨379, 383, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od9_32 :
    sms2_00_odBoxOk 9
      ⟨383, 387, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od9_33 :
    sms2_00_odBoxOk 9
      ⟨387, 395, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od9_34 :
    sms2_00_odBoxOk 9
      ⟨395, 403, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od9_35 :
    sms2_00_odBoxOk 9
      ⟨403, 411, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od9_36 :
    sms2_00_odBoxOk 9
      ⟨411, 419, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od9_37 :
    sms2_00_odBoxOk 9
      ⟨419, 427, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od9_38 :
    sms2_00_odBoxOk 9
      ⟨427, 435, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od9_39 :
    sms2_00_odBoxOk 9
      ⟨435, 443, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od9_40 :
    sms2_00_odBoxOk 9
      ⟨443, 451, 32, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od9_41 :
    sms2_00_odBoxOk 9
      ⟨451, 459, 32, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od9_42 :
    sms2_00_odBoxOk 9
      ⟨459, 467, 32, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od9_43 :
    sms2_00_odBoxOk 9
      ⟨467, 483, 32, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od9_44 :
    sms2_00_odBoxOk 9
      ⟨483, 499, 32, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od9_45 :
    sms2_00_odBoxOk 9
      ⟨499, 515, 32, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od9_46 :
    sms2_00_odBoxOk 9
      ⟨515, 531, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od9_47 :
    sms2_00_odBoxOk 9
      ⟨531, 547, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od9_48 :
    sms2_00_odBoxOk 9
      ⟨547, 563, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od9_49 :
    sms2_00_odBoxOk 9
      ⟨563, 579, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od9_50 :
    sms2_00_odBoxOk 9
      ⟨579, 595, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od9_51 :
    sms2_00_odBoxOk 9
      ⟨595, 611, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od9_52 :
    sms2_00_odBoxOk 9
      ⟨611, 627, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od9_53 :
    sms2_00_odBoxOk 9
      ⟨627, 643, 32, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od9_54 :
    sms2_00_odBoxOk 9
      ⟨643, 659, 32, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od9_55 :
    sms2_00_odBoxOk 9
      ⟨659, 675, 32, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od9_56 :
    sms2_00_odBoxOk 9
      ⟨675, 707, 32, 27, 8, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od9_57 :
    sms2_00_odBoxOk 9
      ⟨707, 739, 32, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od9_58 :
    sms2_00_odBoxOk 9
      ⟨739, 771, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od9_59 :
    sms2_00_odBoxOk 9
      ⟨771, 803, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od9_60 :
    sms2_00_odBoxOk 9
      ⟨803, 835, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od9_61 :
    sms2_00_odBoxOk 9
      ⟨835, 867, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od9_62 :
    sms2_00_odBoxOk 9
      ⟨867, 899, 32, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od9_63 :
    sms2_00_odBoxOk 9
      ⟨899, 931, 32, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od9_64 :
    sms2_00_odBoxOk 9
      ⟨931, 963, 32, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od9_65 :
    sms2_00_odBoxOk 9
      ⟨963, 995, 32, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od9_66 :
    sms2_00_odBoxOk 9
      ⟨995, 1027, 32, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od9_67 :
    sms2_00_odBoxOk 9
      ⟨1027, 1059, 32, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od9_68 :
    sms2_00_odBoxOk 9
      ⟨1059, 1123, 32, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od9_69 :
    sms2_00_odBoxOk 9
      ⟨1123, 1187, 32, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od9_70 :
    sms2_00_odBoxOk 9
      ⟨1187, 1251, 32, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od9_71 :
    sms2_00_odBoxOk 9
      ⟨1251, 1315, 32, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od9_72 :
    sms2_00_odBoxOk 9
      ⟨1315, 1379, 32, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od9_73 :
    sms2_00_odBoxOk 9
      ⟨1379, 1443, 32, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od9_74 :
    sms2_00_odBoxOk 9
      ⟨1443, 1536, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem sms2_00_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_pPos sms2_00_pNeg sms2_00_pPosCol sms2_00_pNegCol
      2058 2060 5478 5483 4000 9
      48 1 10 1 sms2_00_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od9_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od9_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od9_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od9_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od9_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od9_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od9_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od9_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od9_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od9_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od9_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od9_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od9_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od9_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od9_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od9_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od9_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od9_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od9_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od9_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od9_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od9_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od9_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od9_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od9_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od9_74 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
