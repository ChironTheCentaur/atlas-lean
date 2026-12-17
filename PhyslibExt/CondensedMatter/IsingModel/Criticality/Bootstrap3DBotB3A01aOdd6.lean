/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A01aCore

/-!
# Mixed Odd Chunk 6 for `[0.517,0.5184]x[1.206,1.209]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `b3a_01a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b3a_01a_od6_0 :
    b3a_01a_odBoxOk 6
      ⟨112, 113, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_01a_od6_1 :
    b3a_01a_odBoxOk 6
      ⟨113, 114, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_01a_od6_2 :
    b3a_01a_odBoxOk 6
      ⟨228, 229, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_01a_od6_3 :
    b3a_01a_odBoxOk 6
      ⟨229, 230, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_01a_od6_4 :
    b3a_01a_odBoxOk 6
      ⟨230, 231, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_01a_od6_5 :
    b3a_01a_odBoxOk 6
      ⟨231, 232, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_01a_od6_6 :
    b3a_01a_odBoxOk 6
      ⟨232, 233, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_01a_od6_7 :
    b3a_01a_odBoxOk 6
      ⟨233, 234, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_01a_od6_8 :
    b3a_01a_odBoxOk 6
      ⟨234, 235, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_01a_od6_9 :
    b3a_01a_odBoxOk 6
      ⟨235, 237, 32, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_01a_od6_10 :
    b3a_01a_odBoxOk 6
      ⟨237, 239, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_01a_od6_11 :
    b3a_01a_odBoxOk 6
      ⟨239, 241, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_01a_od6_12 :
    b3a_01a_odBoxOk 6
      ⟨241, 243, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od6_13 :
    b3a_01a_odBoxOk 6
      ⟨243, 245, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od6_14 :
    b3a_01a_odBoxOk 6
      ⟨245, 247, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od6_15 :
    b3a_01a_odBoxOk 6
      ⟨247, 249, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od6_16 :
    b3a_01a_odBoxOk 6
      ⟨249, 253, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od6_17 :
    b3a_01a_odBoxOk 6
      ⟨253, 257, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od6_18 :
    b3a_01a_odBoxOk 6
      ⟨257, 261, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od6_19 :
    b3a_01a_odBoxOk 6
      ⟨261, 265, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od6_20 :
    b3a_01a_odBoxOk 6
      ⟨265, 269, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od6_21 :
    b3a_01a_odBoxOk 6
      ⟨269, 273, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od6_22 :
    b3a_01a_odBoxOk 6
      ⟨273, 277, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od6_23 :
    b3a_01a_odBoxOk 6
      ⟨277, 281, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od6_24 :
    b3a_01a_odBoxOk 6
      ⟨281, 285, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od6_25 :
    b3a_01a_odBoxOk 6
      ⟨285, 289, 32, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od6_26 :
    b3a_01a_odBoxOk 6
      ⟨289, 297, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od6_27 :
    b3a_01a_odBoxOk 6
      ⟨297, 305, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od6_28 :
    b3a_01a_odBoxOk 6
      ⟨305, 313, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od6_29 :
    b3a_01a_odBoxOk 6
      ⟨313, 321, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od6_30 :
    b3a_01a_odBoxOk 6
      ⟨321, 329, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od6_31 :
    b3a_01a_odBoxOk 6
      ⟨329, 337, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od6_32 :
    b3a_01a_odBoxOk 6
      ⟨337, 345, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od6_33 :
    b3a_01a_odBoxOk 6
      ⟨345, 353, 32, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od6_34 :
    b3a_01a_odBoxOk 6
      ⟨353, 361, 32, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od6_35 :
    b3a_01a_odBoxOk 6
      ⟨361, 369, 32, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od6_36 :
    b3a_01a_odBoxOk 6
      ⟨369, 385, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od6_37 :
    b3a_01a_odBoxOk 6
      ⟨385, 401, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od6_38 :
    b3a_01a_odBoxOk 6
      ⟨401, 417, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od6_39 :
    b3a_01a_odBoxOk 6
      ⟨417, 433, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od6_40 :
    b3a_01a_odBoxOk 6
      ⟨433, 449, 32, 35, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od6_41 :
    b3a_01a_odBoxOk 6
      ⟨449, 465, 32, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od6_42 :
    b3a_01a_odBoxOk 6
      ⟨465, 481, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od6_43 :
    b3a_01a_odBoxOk 6
      ⟨481, 497, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od6_44 :
    b3a_01a_odBoxOk 6
      ⟨497, 513, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od6_45 :
    b3a_01a_odBoxOk 6
      ⟨513, 545, 32, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od6_46 :
    b3a_01a_odBoxOk 6
      ⟨545, 577, 32, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od6_47 :
    b3a_01a_odBoxOk 6
      ⟨577, 609, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od6_48 :
    b3a_01a_odBoxOk 6
      ⟨609, 641, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od6_49 :
    b3a_01a_odBoxOk 6
      ⟨641, 673, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od6_50 :
    b3a_01a_odBoxOk 6
      ⟨673, 705, 32, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od6_51 :
    b3a_01a_odBoxOk 6
      ⟨705, 737, 32, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od6_52 :
    b3a_01a_odBoxOk 6
      ⟨737, 769, 32, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od6_53 :
    b3a_01a_odBoxOk 6
      ⟨769, 801, 32, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od6_54 :
    b3a_01a_odBoxOk 6
      ⟨801, 865, 32, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od6_55 :
    b3a_01a_odBoxOk 6
      ⟨865, 929, 32, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od6_56 :
    b3a_01a_odBoxOk 6
      ⟨929, 993, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od6_57 :
    b3a_01a_odBoxOk 6
      ⟨993, 1057, 32, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od6_58 :
    b3a_01a_odBoxOk 6
      ⟨1057, 1121, 32, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od6_59 :
    b3a_01a_odBoxOk 6
      ⟨1121, 1185, 32, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od6_60 :
    b3a_01a_odBoxOk 6
      ⟨1185, 1249, 32, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od6_61 :
    b3a_01a_odBoxOk 6
      ⟨1249, 1313, 32, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od6_62 :
    b3a_01a_odBoxOk 6
      ⟨1313, 1377, 32, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od6_63 :
    b3a_01a_odBoxOk 6
      ⟨1377, 1505, 32, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_01a_od6_64 :
    b3a_01a_odBoxOk 6
      ⟨1505, 1536, 32, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem b3a_01a_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_01a_pPos b3a_01a_pNeg b3a_01a_pPosCol b3a_01a_pNegCol
      2585 2592 6030 6045 5000 6
      48 1 7 1 b3a_01a_od6_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od6_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_01a_od6_64 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
