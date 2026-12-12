/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B32bCore

/-!
# Mixed Odd Chunk 9 for `[0.5105,0.512]x[1.3125,1.315]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..9]` for `m5b_32b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5b_32b_od9_0 :
    m5b_32b_odBoxOk 9
      ⟨160, 161, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_32b_od9_1 :
    m5b_32b_odBoxOk 9
      ⟨161, 162, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_32b_od9_2 :
    m5b_32b_odBoxOk 9
      ⟨162, 163, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_32b_od9_3 :
    m5b_32b_odBoxOk 9
      ⟨163, 164, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_32b_od9_4 :
    m5b_32b_odBoxOk 9
      ⟨164, 165, 16, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_32b_od9_5 :
    m5b_32b_odBoxOk 9
      ⟨165, 166, 16, 38, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_32b_od9_6 :
    m5b_32b_odBoxOk 9
      ⟨332, 333, 32, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_32b_od9_7 :
    m5b_32b_odBoxOk 9
      ⟨333, 334, 32, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_32b_od9_8 :
    m5b_32b_odBoxOk 9
      ⟨334, 335, 32, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_32b_od9_9 :
    m5b_32b_odBoxOk 9
      ⟨335, 336, 32, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_32b_od9_10 :
    m5b_32b_odBoxOk 9
      ⟨336, 337, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od9_11 :
    m5b_32b_odBoxOk 9
      ⟨337, 338, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od9_12 :
    m5b_32b_odBoxOk 9
      ⟨338, 339, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od9_13 :
    m5b_32b_odBoxOk 9
      ⟨339, 340, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od9_14 :
    m5b_32b_odBoxOk 9
      ⟨340, 341, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od9_15 :
    m5b_32b_odBoxOk 9
      ⟨341, 342, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od9_16 :
    m5b_32b_odBoxOk 9
      ⟨171, 172, 16, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od9_17 :
    m5b_32b_odBoxOk 9
      ⟨172, 173, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od9_18 :
    m5b_32b_odBoxOk 9
      ⟨173, 174, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od9_19 :
    m5b_32b_odBoxOk 9
      ⟨174, 175, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od9_20 :
    m5b_32b_odBoxOk 9
      ⟨175, 176, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od9_21 :
    m5b_32b_odBoxOk 9
      ⟨176, 177, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od9_22 :
    m5b_32b_odBoxOk 9
      ⟨177, 178, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od9_23 :
    m5b_32b_odBoxOk 9
      ⟨178, 179, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od9_24 :
    m5b_32b_odBoxOk 9
      ⟨179, 181, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od9_25 :
    m5b_32b_odBoxOk 9
      ⟨181, 183, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od9_26 :
    m5b_32b_odBoxOk 9
      ⟨183, 185, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od9_27 :
    m5b_32b_odBoxOk 9
      ⟨185, 187, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od9_28 :
    m5b_32b_odBoxOk 9
      ⟨187, 189, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od9_29 :
    m5b_32b_odBoxOk 9
      ⟨189, 191, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od9_30 :
    m5b_32b_odBoxOk 9
      ⟨191, 193, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od9_31 :
    m5b_32b_odBoxOk 9
      ⟨193, 195, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od9_32 :
    m5b_32b_odBoxOk 9
      ⟨195, 199, 16, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od9_33 :
    m5b_32b_odBoxOk 9
      ⟨199, 203, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od9_34 :
    m5b_32b_odBoxOk 9
      ⟨203, 207, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od9_35 :
    m5b_32b_odBoxOk 9
      ⟨207, 211, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od9_36 :
    m5b_32b_odBoxOk 9
      ⟨211, 215, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od9_37 :
    m5b_32b_odBoxOk 9
      ⟨215, 219, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od9_38 :
    m5b_32b_odBoxOk 9
      ⟨219, 223, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od9_39 :
    m5b_32b_odBoxOk 9
      ⟨223, 227, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od9_40 :
    m5b_32b_odBoxOk 9
      ⟨227, 231, 16, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od9_41 :
    m5b_32b_odBoxOk 9
      ⟨231, 239, 16, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od9_42 :
    m5b_32b_odBoxOk 9
      ⟨239, 247, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od9_43 :
    m5b_32b_odBoxOk 9
      ⟨247, 255, 16, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od9_44 :
    m5b_32b_odBoxOk 9
      ⟨255, 263, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od9_45 :
    m5b_32b_odBoxOk 9
      ⟨263, 271, 16, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od9_46 :
    m5b_32b_odBoxOk 9
      ⟨271, 279, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od9_47 :
    m5b_32b_odBoxOk 9
      ⟨279, 287, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od9_48 :
    m5b_32b_odBoxOk 9
      ⟨287, 295, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od9_49 :
    m5b_32b_odBoxOk 9
      ⟨295, 303, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od9_50 :
    m5b_32b_odBoxOk 9
      ⟨303, 311, 16, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od9_51 :
    m5b_32b_odBoxOk 9
      ⟨311, 327, 16, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od9_52 :
    m5b_32b_odBoxOk 9
      ⟨327, 343, 16, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od9_53 :
    m5b_32b_odBoxOk 9
      ⟨343, 359, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od9_54 :
    m5b_32b_odBoxOk 9
      ⟨359, 375, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od9_55 :
    m5b_32b_odBoxOk 9
      ⟨375, 391, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od9_56 :
    m5b_32b_odBoxOk 9
      ⟨391, 407, 16, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od9_57 :
    m5b_32b_odBoxOk 9
      ⟨407, 423, 16, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od9_58 :
    m5b_32b_odBoxOk 9
      ⟨423, 439, 16, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od9_59 :
    m5b_32b_odBoxOk 9
      ⟨439, 455, 16, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od9_60 :
    m5b_32b_odBoxOk 9
      ⟨455, 471, 16, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od9_61 :
    m5b_32b_odBoxOk 9
      ⟨471, 503, 16, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od9_62 :
    m5b_32b_odBoxOk 9
      ⟨503, 535, 16, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od9_63 :
    m5b_32b_odBoxOk 9
      ⟨535, 567, 16, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od9_64 :
    m5b_32b_odBoxOk 9
      ⟨567, 599, 16, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od9_65 :
    m5b_32b_odBoxOk 9
      ⟨599, 631, 16, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od9_66 :
    m5b_32b_odBoxOk 9
      ⟨631, 663, 16, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od9_67 :
    m5b_32b_odBoxOk 9
      ⟨663, 695, 16, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od9_68 :
    m5b_32b_odBoxOk 9
      ⟨695, 727, 16, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_32b_od9_69 :
    m5b_32b_odBoxOk 9
      ⟨727, 768, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m5b_32b_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_32b_pPos m5b_32b_pNeg m5b_32b_pPosCol m5b_32b_pNegCol
      1021 1024 2625 2630 2000 9
      48 1 10 1 m5b_32b_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od9_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od9_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od9_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od9_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od9_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od9_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od9_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od9_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od9_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od9_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od9_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od9_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od9_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od9_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od9_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od9_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od9_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od9_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od9_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od9_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_32b_od9_69 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
