/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM4Lo08Core

/-!
# Mixed Odd Chunk 1 for `[0.506,0.507]x[1.21,1.2175]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `m4lo_08` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m4lo_08_od2_0 :
    m4lo_08_odBoxOk 2
      ⟨24, 25, 8, 37, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m4lo_08_od2_1 :
    m4lo_08_odBoxOk 2
      ⟨25, 26, 8, 37, 10, 4, true⟩ = true := by
  decide +kernel
private theorem m4lo_08_od2_2 :
    m4lo_08_odBoxOk 2
      ⟨52, 53, 16, 37, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m4lo_08_od2_3 :
    m4lo_08_odBoxOk 2
      ⟨53, 54, 16, 37, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m4lo_08_od2_4 :
    m4lo_08_odBoxOk 2
      ⟨54, 55, 16, 37, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m4lo_08_od2_5 :
    m4lo_08_odBoxOk 2
      ⟨55, 56, 16, 37, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m4lo_08_od2_6 :
    m4lo_08_odBoxOk 2
      ⟨56, 57, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_08_od2_7 :
    m4lo_08_odBoxOk 2
      ⟨57, 58, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_08_od2_8 :
    m4lo_08_odBoxOk 2
      ⟨58, 59, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_08_od2_9 :
    m4lo_08_odBoxOk 2
      ⟨59, 60, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_08_od2_10 :
    m4lo_08_odBoxOk 2
      ⟨60, 61, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_08_od2_11 :
    m4lo_08_odBoxOk 2
      ⟨61, 62, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_08_od2_12 :
    m4lo_08_odBoxOk 2
      ⟨62, 63, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_08_od2_13 :
    m4lo_08_odBoxOk 2
      ⟨63, 64, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_08_od2_14 :
    m4lo_08_odBoxOk 2
      ⟨64, 65, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_08_od2_15 :
    m4lo_08_odBoxOk 2
      ⟨65, 66, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_08_od2_16 :
    m4lo_08_odBoxOk 2
      ⟨66, 67, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_08_od2_17 :
    m4lo_08_odBoxOk 2
      ⟨67, 68, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_08_od2_18 :
    m4lo_08_odBoxOk 2
      ⟨68, 69, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_08_od2_19 :
    m4lo_08_odBoxOk 2
      ⟨69, 70, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_08_od2_20 :
    m4lo_08_odBoxOk 2
      ⟨70, 71, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_08_od2_21 :
    m4lo_08_odBoxOk 2
      ⟨71, 72, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_08_od2_22 :
    m4lo_08_odBoxOk 2
      ⟨72, 73, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_08_od2_23 :
    m4lo_08_odBoxOk 2
      ⟨73, 74, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_08_od2_24 :
    m4lo_08_odBoxOk 2
      ⟨74, 75, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_08_od2_25 :
    m4lo_08_odBoxOk 2
      ⟨75, 76, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_08_od2_26 :
    m4lo_08_odBoxOk 2
      ⟨76, 77, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_08_od2_27 :
    m4lo_08_odBoxOk 2
      ⟨77, 78, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_08_od2_28 :
    m4lo_08_odBoxOk 2
      ⟨78, 79, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_08_od2_29 :
    m4lo_08_odBoxOk 2
      ⟨79, 81, 16, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_08_od2_30 :
    m4lo_08_odBoxOk 2
      ⟨81, 83, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_08_od2_31 :
    m4lo_08_odBoxOk 2
      ⟨83, 85, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_08_od2_32 :
    m4lo_08_odBoxOk 2
      ⟨85, 87, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_08_od2_33 :
    m4lo_08_odBoxOk 2
      ⟨87, 89, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_08_od2_34 :
    m4lo_08_odBoxOk 2
      ⟨89, 91, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_08_od2_35 :
    m4lo_08_odBoxOk 2
      ⟨91, 93, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_08_od2_36 :
    m4lo_08_odBoxOk 2
      ⟨93, 95, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_08_od2_37 :
    m4lo_08_odBoxOk 2
      ⟨95, 99, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_08_od2_38 :
    m4lo_08_odBoxOk 2
      ⟨99, 103, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_08_od2_39 :
    m4lo_08_odBoxOk 2
      ⟨103, 107, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_08_od2_40 :
    m4lo_08_odBoxOk 2
      ⟨107, 111, 16, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_08_od2_41 :
    m4lo_08_odBoxOk 2
      ⟨111, 115, 16, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_08_od2_42 :
    m4lo_08_odBoxOk 2
      ⟨115, 119, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_08_od2_43 :
    m4lo_08_odBoxOk 2
      ⟨119, 123, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_08_od2_44 :
    m4lo_08_odBoxOk 2
      ⟨123, 127, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_08_od2_45 :
    m4lo_08_odBoxOk 2
      ⟨127, 131, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_08_od2_46 :
    m4lo_08_odBoxOk 2
      ⟨131, 139, 16, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_08_od2_47 :
    m4lo_08_odBoxOk 2
      ⟨139, 147, 16, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_08_od2_48 :
    m4lo_08_odBoxOk 2
      ⟨147, 155, 16, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_08_od2_49 :
    m4lo_08_odBoxOk 2
      ⟨155, 163, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_08_od2_50 :
    m4lo_08_odBoxOk 2
      ⟨163, 171, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_08_od2_51 :
    m4lo_08_odBoxOk 2
      ⟨171, 179, 16, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_08_od2_52 :
    m4lo_08_odBoxOk 2
      ⟨179, 187, 16, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_08_od2_53 :
    m4lo_08_odBoxOk 2
      ⟨187, 195, 16, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_08_od2_54 :
    m4lo_08_odBoxOk 2
      ⟨195, 203, 16, 28, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_08_od2_55 :
    m4lo_08_odBoxOk 2
      ⟨203, 219, 16, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_08_od2_56 :
    m4lo_08_odBoxOk 2
      ⟨219, 235, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_08_od2_57 :
    m4lo_08_odBoxOk 2
      ⟨235, 251, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_08_od2_58 :
    m4lo_08_odBoxOk 2
      ⟨251, 267, 16, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_08_od2_59 :
    m4lo_08_odBoxOk 2
      ⟨267, 283, 16, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_08_od2_60 :
    m4lo_08_odBoxOk 2
      ⟨283, 299, 16, 23, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_08_od2_61 :
    m4lo_08_odBoxOk 2
      ⟨299, 315, 16, 22, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_08_od2_62 :
    m4lo_08_odBoxOk 2
      ⟨315, 331, 16, 21, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_08_od2_63 :
    m4lo_08_odBoxOk 2
      ⟨331, 363, 16, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_08_od2_64 :
    m4lo_08_odBoxOk 2
      ⟨363, 395, 16, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_08_od2_65 :
    m4lo_08_odBoxOk 2
      ⟨395, 427, 16, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_08_od2_66 :
    m4lo_08_odBoxOk 2
      ⟨427, 459, 16, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_08_od2_67 :
    m4lo_08_odBoxOk 2
      ⟨459, 491, 16, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_08_od2_68 :
    m4lo_08_odBoxOk 2
      ⟨491, 523, 16, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_08_od2_69 :
    m4lo_08_odBoxOk 2
      ⟨523, 555, 16, 8, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_08_od2_70 :
    m4lo_08_odBoxOk 2
      ⟨555, 587, 16, 6, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_08_od2_71 :
    m4lo_08_odBoxOk 2
      ⟨587, 640, 16, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem m4lo_08_od2_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4lo_08_pPos m4lo_08_pNeg m4lo_08_pPosCol m4lo_08_pNegCol
      1012 1014 2420 2435 2000 2
      40 1 3 1 m4lo_08_od2_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_08_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_08_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_08_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_08_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_08_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_08_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_08_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_08_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_08_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_08_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_08_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_08_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_08_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_08_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_08_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_08_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_08_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_08_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_08_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_08_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_08_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_08_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_08_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_08_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_08_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_08_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_08_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_08_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_08_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_08_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_08_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_08_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_08_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_08_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_08_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_08_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_08_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_08_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_08_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_08_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_08_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_08_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_08_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_08_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_08_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_08_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_08_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_08_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_08_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_08_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_08_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_08_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_08_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_08_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_08_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_08_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_08_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_08_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_08_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_08_od2_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_08_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_08_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_08_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_08_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_08_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_08_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_08_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_08_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_08_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_08_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_08_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_08_od2_71 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
