/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8A12bCore

/-!
# Mixed Odd Chunk 6 for `[0.515,0.516]x[1.2625,1.265]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `m8a_12b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8a_12b_od6_0 :
    m8a_12b_odBoxOk 6
      ⟨112, 113, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_12b_od6_1 :
    m8a_12b_odBoxOk 6
      ⟨113, 114, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_12b_od6_2 :
    m8a_12b_odBoxOk 6
      ⟨114, 115, 16, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_12b_od6_3 :
    m8a_12b_odBoxOk 6
      ⟨230, 231, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_12b_od6_4 :
    m8a_12b_odBoxOk 6
      ⟨231, 232, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_12b_od6_5 :
    m8a_12b_odBoxOk 6
      ⟨232, 233, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_12b_od6_6 :
    m8a_12b_odBoxOk 6
      ⟨233, 234, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_12b_od6_7 :
    m8a_12b_odBoxOk 6
      ⟨234, 235, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_12b_od6_8 :
    m8a_12b_odBoxOk 6
      ⟨235, 236, 32, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_12b_od6_9 :
    m8a_12b_odBoxOk 6
      ⟨236, 237, 32, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_12b_od6_10 :
    m8a_12b_odBoxOk 6
      ⟨237, 238, 32, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_12b_od6_11 :
    m8a_12b_odBoxOk 6
      ⟨238, 239, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_12b_od6_12 :
    m8a_12b_odBoxOk 6
      ⟨239, 240, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_12b_od6_13 :
    m8a_12b_odBoxOk 6
      ⟨240, 241, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_12b_od6_14 :
    m8a_12b_odBoxOk 6
      ⟨241, 242, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_12b_od6_15 :
    m8a_12b_odBoxOk 6
      ⟨242, 243, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_12b_od6_16 :
    m8a_12b_odBoxOk 6
      ⟨243, 244, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_12b_od6_17 :
    m8a_12b_odBoxOk 6
      ⟨244, 245, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_12b_od6_18 :
    m8a_12b_odBoxOk 6
      ⟨245, 247, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_12b_od6_19 :
    m8a_12b_odBoxOk 6
      ⟨247, 249, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_12b_od6_20 :
    m8a_12b_odBoxOk 6
      ⟨249, 251, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_12b_od6_21 :
    m8a_12b_odBoxOk 6
      ⟨251, 253, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_12b_od6_22 :
    m8a_12b_odBoxOk 6
      ⟨253, 255, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_12b_od6_23 :
    m8a_12b_odBoxOk 6
      ⟨255, 257, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_12b_od6_24 :
    m8a_12b_odBoxOk 6
      ⟨257, 259, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_12b_od6_25 :
    m8a_12b_odBoxOk 6
      ⟨259, 263, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_12b_od6_26 :
    m8a_12b_odBoxOk 6
      ⟨263, 267, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_12b_od6_27 :
    m8a_12b_odBoxOk 6
      ⟨267, 271, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_12b_od6_28 :
    m8a_12b_odBoxOk 6
      ⟨271, 275, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_12b_od6_29 :
    m8a_12b_odBoxOk 6
      ⟨275, 279, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_12b_od6_30 :
    m8a_12b_odBoxOk 6
      ⟨279, 283, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_12b_od6_31 :
    m8a_12b_odBoxOk 6
      ⟨283, 287, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_12b_od6_32 :
    m8a_12b_odBoxOk 6
      ⟨287, 295, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_12b_od6_33 :
    m8a_12b_odBoxOk 6
      ⟨295, 303, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_12b_od6_34 :
    m8a_12b_odBoxOk 6
      ⟨303, 311, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_12b_od6_35 :
    m8a_12b_odBoxOk 6
      ⟨311, 319, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_12b_od6_36 :
    m8a_12b_odBoxOk 6
      ⟨319, 327, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_12b_od6_37 :
    m8a_12b_odBoxOk 6
      ⟨327, 335, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_12b_od6_38 :
    m8a_12b_odBoxOk 6
      ⟨335, 343, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_12b_od6_39 :
    m8a_12b_odBoxOk 6
      ⟨343, 351, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_12b_od6_40 :
    m8a_12b_odBoxOk 6
      ⟨351, 367, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_12b_od6_41 :
    m8a_12b_odBoxOk 6
      ⟨367, 383, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_12b_od6_42 :
    m8a_12b_odBoxOk 6
      ⟨383, 399, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_12b_od6_43 :
    m8a_12b_odBoxOk 6
      ⟨399, 415, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_12b_od6_44 :
    m8a_12b_odBoxOk 6
      ⟨415, 431, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_12b_od6_45 :
    m8a_12b_odBoxOk 6
      ⟨431, 447, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_12b_od6_46 :
    m8a_12b_odBoxOk 6
      ⟨447, 463, 32, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_12b_od6_47 :
    m8a_12b_odBoxOk 6
      ⟨463, 495, 32, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_12b_od6_48 :
    m8a_12b_odBoxOk 6
      ⟨495, 527, 32, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_12b_od6_49 :
    m8a_12b_odBoxOk 6
      ⟨527, 559, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_12b_od6_50 :
    m8a_12b_odBoxOk 6
      ⟨559, 591, 32, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_12b_od6_51 :
    m8a_12b_odBoxOk 6
      ⟨591, 623, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_12b_od6_52 :
    m8a_12b_odBoxOk 6
      ⟨623, 655, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_12b_od6_53 :
    m8a_12b_odBoxOk 6
      ⟨655, 687, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_12b_od6_54 :
    m8a_12b_odBoxOk 6
      ⟨687, 751, 32, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_12b_od6_55 :
    m8a_12b_odBoxOk 6
      ⟨751, 815, 32, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_12b_od6_56 :
    m8a_12b_odBoxOk 6
      ⟨815, 879, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_12b_od6_57 :
    m8a_12b_odBoxOk 6
      ⟨879, 943, 32, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_12b_od6_58 :
    m8a_12b_odBoxOk 6
      ⟨943, 1007, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_12b_od6_59 :
    m8a_12b_odBoxOk 6
      ⟨1007, 1071, 32, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_12b_od6_60 :
    m8a_12b_odBoxOk 6
      ⟨1071, 1135, 32, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_12b_od6_61 :
    m8a_12b_odBoxOk 6
      ⟨1135, 1263, 32, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_12b_od6_62 :
    m8a_12b_odBoxOk 6
      ⟨1263, 1391, 32, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_12b_od6_63 :
    m8a_12b_odBoxOk 6
      ⟨1391, 1519, 32, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_12b_od6_64 :
    m8a_12b_odBoxOk 6
      ⟨1519, 1536, 32, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem m8a_12b_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_12b_pPos m8a_12b_pNeg m8a_12b_pPosCol m8a_12b_pNegCol
      1030 1032 2525 2530 2000 6
      48 1 7 1 m8a_12b_od6_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_12b_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_12b_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_12b_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_12b_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_12b_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_12b_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_12b_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_12b_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_12b_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_12b_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_12b_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_12b_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_12b_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_12b_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_12b_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_12b_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_12b_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_12b_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_12b_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_12b_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_12b_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_12b_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_12b_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_12b_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_12b_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_12b_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_12b_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_12b_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_12b_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_12b_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_12b_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_12b_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_12b_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_12b_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_12b_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_12b_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_12b_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_12b_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_12b_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_12b_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_12b_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_12b_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_12b_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_12b_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_12b_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_12b_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_12b_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_12b_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_12b_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_12b_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_12b_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_12b_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_12b_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_12b_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_12b_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_12b_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_12b_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_12b_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_12b_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_12b_od6_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_12b_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_12b_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_12b_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_12b_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_12b_od6_64 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
