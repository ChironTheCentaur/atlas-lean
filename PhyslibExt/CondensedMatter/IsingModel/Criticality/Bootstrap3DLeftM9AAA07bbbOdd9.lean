/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9AAA07bbbCore

/-!
# Mixed Odd Chunk 9 for `[0.51675,0.517]x[1.365469,1.36625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..9]` for `m9aaa_07bbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9aaa_07bbb_od9_0 :
    m9aaa_07bbb_odBoxOk 9
      ⟨160, 161, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od9_1 :
    m9aaa_07bbb_odBoxOk 9
      ⟨161, 162, 16, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od9_2 :
    m9aaa_07bbb_odBoxOk 9
      ⟨324, 325, 32, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od9_3 :
    m9aaa_07bbb_odBoxOk 9
      ⟨325, 326, 32, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od9_4 :
    m9aaa_07bbb_odBoxOk 9
      ⟨326, 327, 32, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od9_5 :
    m9aaa_07bbb_odBoxOk 9
      ⟨327, 328, 32, 38, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od9_6 :
    m9aaa_07bbb_odBoxOk 9
      ⟨328, 329, 32, 38, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od9_7 :
    m9aaa_07bbb_odBoxOk 9
      ⟨329, 330, 32, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od9_8 :
    m9aaa_07bbb_odBoxOk 9
      ⟨330, 331, 32, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od9_9 :
    m9aaa_07bbb_odBoxOk 9
      ⟨331, 332, 32, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od9_10 :
    m9aaa_07bbb_odBoxOk 9
      ⟨332, 333, 32, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od9_11 :
    m9aaa_07bbb_odBoxOk 9
      ⟨333, 335, 32, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od9_12 :
    m9aaa_07bbb_odBoxOk 9
      ⟨335, 337, 32, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od9_13 :
    m9aaa_07bbb_odBoxOk 9
      ⟨337, 339, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od9_14 :
    m9aaa_07bbb_odBoxOk 9
      ⟨339, 341, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od9_15 :
    m9aaa_07bbb_odBoxOk 9
      ⟨341, 343, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od9_16 :
    m9aaa_07bbb_odBoxOk 9
      ⟨343, 345, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od9_17 :
    m9aaa_07bbb_odBoxOk 9
      ⟨345, 349, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od9_18 :
    m9aaa_07bbb_odBoxOk 9
      ⟨349, 353, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od9_19 :
    m9aaa_07bbb_odBoxOk 9
      ⟨353, 357, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od9_20 :
    m9aaa_07bbb_odBoxOk 9
      ⟨357, 361, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od9_21 :
    m9aaa_07bbb_odBoxOk 9
      ⟨361, 365, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od9_22 :
    m9aaa_07bbb_odBoxOk 9
      ⟨365, 369, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od9_23 :
    m9aaa_07bbb_odBoxOk 9
      ⟨369, 373, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od9_24 :
    m9aaa_07bbb_odBoxOk 9
      ⟨373, 377, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od9_25 :
    m9aaa_07bbb_odBoxOk 9
      ⟨377, 385, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od9_26 :
    m9aaa_07bbb_odBoxOk 9
      ⟨385, 393, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od9_27 :
    m9aaa_07bbb_odBoxOk 9
      ⟨393, 401, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od9_28 :
    m9aaa_07bbb_odBoxOk 9
      ⟨401, 409, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od9_29 :
    m9aaa_07bbb_odBoxOk 9
      ⟨409, 417, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od9_30 :
    m9aaa_07bbb_odBoxOk 9
      ⟨417, 425, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od9_31 :
    m9aaa_07bbb_odBoxOk 9
      ⟨425, 433, 32, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od9_32 :
    m9aaa_07bbb_odBoxOk 9
      ⟨433, 441, 32, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od9_33 :
    m9aaa_07bbb_odBoxOk 9
      ⟨441, 449, 32, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od9_34 :
    m9aaa_07bbb_odBoxOk 9
      ⟨449, 465, 32, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od9_35 :
    m9aaa_07bbb_odBoxOk 9
      ⟨465, 481, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od9_36 :
    m9aaa_07bbb_odBoxOk 9
      ⟨481, 497, 32, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od9_37 :
    m9aaa_07bbb_odBoxOk 9
      ⟨497, 513, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od9_38 :
    m9aaa_07bbb_odBoxOk 9
      ⟨513, 529, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od9_39 :
    m9aaa_07bbb_odBoxOk 9
      ⟨529, 545, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od9_40 :
    m9aaa_07bbb_odBoxOk 9
      ⟨545, 561, 32, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od9_41 :
    m9aaa_07bbb_odBoxOk 9
      ⟨561, 577, 32, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od9_42 :
    m9aaa_07bbb_odBoxOk 9
      ⟨577, 593, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od9_43 :
    m9aaa_07bbb_odBoxOk 9
      ⟨593, 609, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od9_44 :
    m9aaa_07bbb_odBoxOk 9
      ⟨609, 641, 32, 29, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od9_45 :
    m9aaa_07bbb_odBoxOk 9
      ⟨641, 673, 32, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od9_46 :
    m9aaa_07bbb_odBoxOk 9
      ⟨673, 705, 32, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od9_47 :
    m9aaa_07bbb_odBoxOk 9
      ⟨705, 737, 32, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od9_48 :
    m9aaa_07bbb_odBoxOk 9
      ⟨737, 769, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od9_49 :
    m9aaa_07bbb_odBoxOk 9
      ⟨769, 801, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od9_50 :
    m9aaa_07bbb_odBoxOk 9
      ⟨801, 833, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od9_51 :
    m9aaa_07bbb_odBoxOk 9
      ⟨833, 865, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od9_52 :
    m9aaa_07bbb_odBoxOk 9
      ⟨865, 929, 32, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od9_53 :
    m9aaa_07bbb_odBoxOk 9
      ⟨929, 993, 32, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od9_54 :
    m9aaa_07bbb_odBoxOk 9
      ⟨993, 1057, 32, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od9_55 :
    m9aaa_07bbb_odBoxOk 9
      ⟨1057, 1121, 32, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od9_56 :
    m9aaa_07bbb_odBoxOk 9
      ⟨1121, 1185, 32, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od9_57 :
    m9aaa_07bbb_odBoxOk 9
      ⟨1185, 1249, 32, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od9_58 :
    m9aaa_07bbb_odBoxOk 9
      ⟨1249, 1313, 32, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od9_59 :
    m9aaa_07bbb_odBoxOk 9
      ⟨1313, 1441, 32, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bbb_od9_60 :
    m9aaa_07bbb_odBoxOk 9
      ⟨1441, 1536, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9aaa_07bbb_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_07bbb_pPos m9aaa_07bbb_pNeg m9aaa_07bbb_pPosCol m9aaa_07bbb_pNegCol
      16536 16544 43695 43720 32000 9
      48 1 10 1 m9aaa_07bbb_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od9_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od9_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od9_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od9_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od9_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od9_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od9_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od9_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od9_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od9_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od9_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bbb_od9_60 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
