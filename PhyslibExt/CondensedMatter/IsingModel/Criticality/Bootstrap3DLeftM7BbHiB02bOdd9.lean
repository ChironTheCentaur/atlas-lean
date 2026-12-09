/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiB02bCore

/-!
# Mixed Odd Chunk 9 for `[0.512,0.5135]x[1.378125,1.38]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..9]` for `m7bbhb_02b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bbhb_02b_od9_0 :
    m7bbhb_02b_odBoxOk 9
      ⟨160, 161, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od9_1 :
    m7bbhb_02b_odBoxOk 9
      ⟨161, 162, 16, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od9_2 :
    m7bbhb_02b_odBoxOk 9
      ⟨162, 163, 16, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od9_3 :
    m7bbhb_02b_odBoxOk 9
      ⟨163, 164, 16, 38, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od9_4 :
    m7bbhb_02b_odBoxOk 9
      ⟨328, 329, 32, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od9_5 :
    m7bbhb_02b_odBoxOk 9
      ⟨329, 330, 32, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od9_6 :
    m7bbhb_02b_odBoxOk 9
      ⟨330, 331, 32, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od9_7 :
    m7bbhb_02b_odBoxOk 9
      ⟨331, 332, 32, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od9_8 :
    m7bbhb_02b_odBoxOk 9
      ⟨332, 333, 32, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od9_9 :
    m7bbhb_02b_odBoxOk 9
      ⟨333, 334, 32, 38, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od9_10 :
    m7bbhb_02b_odBoxOk 9
      ⟨334, 335, 32, 38, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od9_11 :
    m7bbhb_02b_odBoxOk 9
      ⟨335, 336, 32, 38, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od9_12 :
    m7bbhb_02b_odBoxOk 9
      ⟨336, 337, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od9_13 :
    m7bbhb_02b_odBoxOk 9
      ⟨337, 338, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od9_14 :
    m7bbhb_02b_odBoxOk 9
      ⟨338, 339, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od9_15 :
    m7bbhb_02b_odBoxOk 9
      ⟨339, 340, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od9_16 :
    m7bbhb_02b_odBoxOk 9
      ⟨340, 341, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od9_17 :
    m7bbhb_02b_odBoxOk 9
      ⟨341, 342, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od9_18 :
    m7bbhb_02b_odBoxOk 9
      ⟨171, 172, 16, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od9_19 :
    m7bbhb_02b_odBoxOk 9
      ⟨172, 173, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od9_20 :
    m7bbhb_02b_odBoxOk 9
      ⟨173, 174, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od9_21 :
    m7bbhb_02b_odBoxOk 9
      ⟨174, 175, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od9_22 :
    m7bbhb_02b_odBoxOk 9
      ⟨175, 176, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od9_23 :
    m7bbhb_02b_odBoxOk 9
      ⟨176, 177, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od9_24 :
    m7bbhb_02b_odBoxOk 9
      ⟨177, 179, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od9_25 :
    m7bbhb_02b_odBoxOk 9
      ⟨179, 181, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od9_26 :
    m7bbhb_02b_odBoxOk 9
      ⟨181, 183, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od9_27 :
    m7bbhb_02b_odBoxOk 9
      ⟨183, 185, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od9_28 :
    m7bbhb_02b_odBoxOk 9
      ⟨185, 187, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od9_29 :
    m7bbhb_02b_odBoxOk 9
      ⟨187, 189, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od9_30 :
    m7bbhb_02b_odBoxOk 9
      ⟨189, 191, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od9_31 :
    m7bbhb_02b_odBoxOk 9
      ⟨191, 195, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od9_32 :
    m7bbhb_02b_odBoxOk 9
      ⟨195, 199, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od9_33 :
    m7bbhb_02b_odBoxOk 9
      ⟨199, 203, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od9_34 :
    m7bbhb_02b_odBoxOk 9
      ⟨203, 207, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od9_35 :
    m7bbhb_02b_odBoxOk 9
      ⟨207, 211, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od9_36 :
    m7bbhb_02b_odBoxOk 9
      ⟨211, 215, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od9_37 :
    m7bbhb_02b_odBoxOk 9
      ⟨215, 219, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od9_38 :
    m7bbhb_02b_odBoxOk 9
      ⟨219, 223, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od9_39 :
    m7bbhb_02b_odBoxOk 9
      ⟨223, 227, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od9_40 :
    m7bbhb_02b_odBoxOk 9
      ⟨227, 235, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od9_41 :
    m7bbhb_02b_odBoxOk 9
      ⟨235, 243, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od9_42 :
    m7bbhb_02b_odBoxOk 9
      ⟨243, 251, 16, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od9_43 :
    m7bbhb_02b_odBoxOk 9
      ⟨251, 259, 16, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od9_44 :
    m7bbhb_02b_odBoxOk 9
      ⟨259, 267, 16, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od9_45 :
    m7bbhb_02b_odBoxOk 9
      ⟨267, 275, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od9_46 :
    m7bbhb_02b_odBoxOk 9
      ⟨275, 283, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od9_47 :
    m7bbhb_02b_odBoxOk 9
      ⟨283, 291, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od9_48 :
    m7bbhb_02b_odBoxOk 9
      ⟨291, 299, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od9_49 :
    m7bbhb_02b_odBoxOk 9
      ⟨299, 307, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od9_50 :
    m7bbhb_02b_odBoxOk 9
      ⟨307, 315, 16, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od9_51 :
    m7bbhb_02b_odBoxOk 9
      ⟨315, 331, 16, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od9_52 :
    m7bbhb_02b_odBoxOk 9
      ⟨331, 347, 16, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od9_53 :
    m7bbhb_02b_odBoxOk 9
      ⟨347, 363, 16, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od9_54 :
    m7bbhb_02b_odBoxOk 9
      ⟨363, 379, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od9_55 :
    m7bbhb_02b_odBoxOk 9
      ⟨379, 395, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od9_56 :
    m7bbhb_02b_odBoxOk 9
      ⟨395, 411, 16, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od9_57 :
    m7bbhb_02b_odBoxOk 9
      ⟨411, 427, 16, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od9_58 :
    m7bbhb_02b_odBoxOk 9
      ⟨427, 443, 16, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od9_59 :
    m7bbhb_02b_odBoxOk 9
      ⟨443, 459, 16, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od9_60 :
    m7bbhb_02b_odBoxOk 9
      ⟨459, 475, 16, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od9_61 :
    m7bbhb_02b_odBoxOk 9
      ⟨475, 491, 16, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od9_62 :
    m7bbhb_02b_odBoxOk 9
      ⟨491, 523, 16, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od9_63 :
    m7bbhb_02b_odBoxOk 9
      ⟨523, 555, 16, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od9_64 :
    m7bbhb_02b_odBoxOk 9
      ⟨555, 587, 16, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od9_65 :
    m7bbhb_02b_odBoxOk 9
      ⟨587, 619, 16, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od9_66 :
    m7bbhb_02b_odBoxOk 9
      ⟨619, 651, 16, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od9_67 :
    m7bbhb_02b_odBoxOk 9
      ⟨651, 683, 16, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od9_68 :
    m7bbhb_02b_odBoxOk 9
      ⟨683, 715, 16, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od9_69 :
    m7bbhb_02b_odBoxOk 9
      ⟨715, 768, 16, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem m7bbhb_02b_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhb_02b_pPos m7bbhb_02b_pNeg m7bbhb_02b_pPosCol m7bbhb_02b_pNegCol
      4096 4108 11025 11040 8000 9
      48 1 10 1 m7bbhb_02b_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od9_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od9_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od9_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od9_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od9_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od9_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od9_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od9_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od9_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od9_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od9_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od9_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od9_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od9_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od9_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od9_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od9_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od9_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od9_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od9_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od9_69 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
