/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1304bbabbCore

/-!
# Mixed Odd Chunk 8 for `[0.516875,0.517]x[1.408125,1.40825]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `m9t13_04bbabb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t13_04bbabb_od8_0 :
    m9t13_04bbabb_odBoxOk 8
      ⟨72, 73, 8, 39, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od8_1 :
    m9t13_04bbabb_odBoxOk 8
      ⟨73, 74, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od8_2 :
    m9t13_04bbabb_odBoxOk 8
      ⟨74, 75, 8, 39, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od8_3 :
    m9t13_04bbabb_odBoxOk 8
      ⟨150, 151, 16, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od8_4 :
    m9t13_04bbabb_odBoxOk 8
      ⟨151, 152, 16, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od8_5 :
    m9t13_04bbabb_odBoxOk 8
      ⟨152, 153, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od8_6 :
    m9t13_04bbabb_odBoxOk 8
      ⟨153, 154, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od8_7 :
    m9t13_04bbabb_odBoxOk 8
      ⟨154, 155, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od8_8 :
    m9t13_04bbabb_odBoxOk 8
      ⟨155, 156, 16, 39, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od8_9 :
    m9t13_04bbabb_odBoxOk 8
      ⟨312, 313, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od8_10 :
    m9t13_04bbabb_odBoxOk 8
      ⟨313, 314, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od8_11 :
    m9t13_04bbabb_odBoxOk 8
      ⟨314, 315, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od8_12 :
    m9t13_04bbabb_odBoxOk 8
      ⟨315, 316, 32, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od8_13 :
    m9t13_04bbabb_odBoxOk 8
      ⟨316, 317, 32, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od8_14 :
    m9t13_04bbabb_odBoxOk 8
      ⟨317, 318, 32, 39, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od8_15 :
    m9t13_04bbabb_odBoxOk 8
      ⟨318, 319, 32, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od8_16 :
    m9t13_04bbabb_odBoxOk 8
      ⟨319, 320, 32, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od8_17 :
    m9t13_04bbabb_odBoxOk 8
      ⟨320, 321, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od8_18 :
    m9t13_04bbabb_odBoxOk 8
      ⟨321, 322, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od8_19 :
    m9t13_04bbabb_odBoxOk 8
      ⟨322, 323, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od8_20 :
    m9t13_04bbabb_odBoxOk 8
      ⟨323, 325, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od8_21 :
    m9t13_04bbabb_odBoxOk 8
      ⟨325, 327, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od8_22 :
    m9t13_04bbabb_odBoxOk 8
      ⟨327, 329, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od8_23 :
    m9t13_04bbabb_odBoxOk 8
      ⟨329, 331, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od8_24 :
    m9t13_04bbabb_odBoxOk 8
      ⟨331, 333, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od8_25 :
    m9t13_04bbabb_odBoxOk 8
      ⟨333, 337, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od8_26 :
    m9t13_04bbabb_odBoxOk 8
      ⟨337, 341, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od8_27 :
    m9t13_04bbabb_odBoxOk 8
      ⟨341, 345, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od8_28 :
    m9t13_04bbabb_odBoxOk 8
      ⟨345, 349, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od8_29 :
    m9t13_04bbabb_odBoxOk 8
      ⟨349, 353, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od8_30 :
    m9t13_04bbabb_odBoxOk 8
      ⟨353, 357, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od8_31 :
    m9t13_04bbabb_odBoxOk 8
      ⟨357, 361, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od8_32 :
    m9t13_04bbabb_odBoxOk 8
      ⟨361, 369, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od8_33 :
    m9t13_04bbabb_odBoxOk 8
      ⟨369, 377, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od8_34 :
    m9t13_04bbabb_odBoxOk 8
      ⟨377, 385, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od8_35 :
    m9t13_04bbabb_odBoxOk 8
      ⟨385, 393, 32, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od8_36 :
    m9t13_04bbabb_odBoxOk 8
      ⟨393, 401, 32, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od8_37 :
    m9t13_04bbabb_odBoxOk 8
      ⟨401, 409, 32, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od8_38 :
    m9t13_04bbabb_odBoxOk 8
      ⟨409, 417, 32, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od8_39 :
    m9t13_04bbabb_odBoxOk 8
      ⟨417, 425, 32, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od8_40 :
    m9t13_04bbabb_odBoxOk 8
      ⟨425, 433, 32, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od8_41 :
    m9t13_04bbabb_odBoxOk 8
      ⟨433, 449, 32, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od8_42 :
    m9t13_04bbabb_odBoxOk 8
      ⟨449, 465, 32, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od8_43 :
    m9t13_04bbabb_odBoxOk 8
      ⟨465, 481, 32, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od8_44 :
    m9t13_04bbabb_odBoxOk 8
      ⟨481, 497, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od8_45 :
    m9t13_04bbabb_odBoxOk 8
      ⟨497, 513, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od8_46 :
    m9t13_04bbabb_odBoxOk 8
      ⟨513, 529, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od8_47 :
    m9t13_04bbabb_odBoxOk 8
      ⟨529, 545, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od8_48 :
    m9t13_04bbabb_odBoxOk 8
      ⟨545, 561, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od8_49 :
    m9t13_04bbabb_odBoxOk 8
      ⟨561, 577, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od8_50 :
    m9t13_04bbabb_odBoxOk 8
      ⟨577, 609, 32, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od8_51 :
    m9t13_04bbabb_odBoxOk 8
      ⟨609, 641, 32, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od8_52 :
    m9t13_04bbabb_odBoxOk 8
      ⟨641, 673, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od8_53 :
    m9t13_04bbabb_odBoxOk 8
      ⟨673, 705, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od8_54 :
    m9t13_04bbabb_odBoxOk 8
      ⟨705, 737, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od8_55 :
    m9t13_04bbabb_odBoxOk 8
      ⟨737, 769, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od8_56 :
    m9t13_04bbabb_odBoxOk 8
      ⟨769, 801, 32, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od8_57 :
    m9t13_04bbabb_odBoxOk 8
      ⟨801, 833, 32, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od8_58 :
    m9t13_04bbabb_odBoxOk 8
      ⟨833, 865, 32, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od8_59 :
    m9t13_04bbabb_odBoxOk 8
      ⟨865, 929, 32, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od8_60 :
    m9t13_04bbabb_odBoxOk 8
      ⟨929, 993, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od8_61 :
    m9t13_04bbabb_odBoxOk 8
      ⟨993, 1057, 32, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od8_62 :
    m9t13_04bbabb_odBoxOk 8
      ⟨1057, 1121, 32, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od8_63 :
    m9t13_04bbabb_odBoxOk 8
      ⟨1121, 1185, 32, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od8_64 :
    m9t13_04bbabb_odBoxOk 8
      ⟨1185, 1249, 32, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od8_65 :
    m9t13_04bbabb_odBoxOk 8
      ⟨1249, 1313, 32, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od8_66 :
    m9t13_04bbabb_odBoxOk 8
      ⟨1313, 1377, 32, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od8_67 :
    m9t13_04bbabb_odBoxOk 8
      ⟨1377, 1505, 32, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_04bbabb_od8_68 :
    m9t13_04bbabb_odBoxOk 8
      ⟨1505, 1536, 32, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem m9t13_04bbabb_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t13_04bbabb_pPos m9t13_04bbabb_pNeg m9t13_04bbabb_pPosCol m9t13_04bbabb_pNegCol
      4135 4136 11265 11266 8000 8
      48 1 9 1 m9t13_04bbabb_od8_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od8_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od8_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od8_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od8_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od8_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od8_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od8_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od8_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od8_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od8_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od8_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od8_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od8_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od8_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od8_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od8_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od8_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od8_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od8_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_04bbabb_od8_68 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
