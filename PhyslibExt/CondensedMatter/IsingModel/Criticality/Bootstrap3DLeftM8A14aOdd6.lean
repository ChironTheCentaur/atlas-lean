/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8A14aCore

/-!
# Mixed Odd Chunk 6 for `[0.515,0.516]x[1.27,1.2725]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `m8a_14a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8a_14a_od6_0 :
    m8a_14a_odBoxOk 6
      ⟨112, 113, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_14a_od6_1 :
    m8a_14a_odBoxOk 6
      ⟨113, 114, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_14a_od6_2 :
    m8a_14a_odBoxOk 6
      ⟨114, 115, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_14a_od6_3 :
    m8a_14a_odBoxOk 6
      ⟨230, 231, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_14a_od6_4 :
    m8a_14a_odBoxOk 6
      ⟨231, 232, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_14a_od6_5 :
    m8a_14a_odBoxOk 6
      ⟨232, 233, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_14a_od6_6 :
    m8a_14a_odBoxOk 6
      ⟨233, 234, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_14a_od6_7 :
    m8a_14a_odBoxOk 6
      ⟨234, 235, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_14a_od6_8 :
    m8a_14a_odBoxOk 6
      ⟨235, 236, 32, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_14a_od6_9 :
    m8a_14a_odBoxOk 6
      ⟨236, 237, 32, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_14a_od6_10 :
    m8a_14a_odBoxOk 6
      ⟨237, 238, 32, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_14a_od6_11 :
    m8a_14a_odBoxOk 6
      ⟨238, 239, 32, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_14a_od6_12 :
    m8a_14a_odBoxOk 6
      ⟨239, 240, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_14a_od6_13 :
    m8a_14a_odBoxOk 6
      ⟨240, 241, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_14a_od6_14 :
    m8a_14a_odBoxOk 6
      ⟨241, 242, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_14a_od6_15 :
    m8a_14a_odBoxOk 6
      ⟨242, 243, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_14a_od6_16 :
    m8a_14a_odBoxOk 6
      ⟨243, 244, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_14a_od6_17 :
    m8a_14a_odBoxOk 6
      ⟨244, 245, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_14a_od6_18 :
    m8a_14a_odBoxOk 6
      ⟨245, 247, 32, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_14a_od6_19 :
    m8a_14a_odBoxOk 6
      ⟨247, 249, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_14a_od6_20 :
    m8a_14a_odBoxOk 6
      ⟨249, 251, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_14a_od6_21 :
    m8a_14a_odBoxOk 6
      ⟨251, 253, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_14a_od6_22 :
    m8a_14a_odBoxOk 6
      ⟨253, 255, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_14a_od6_23 :
    m8a_14a_odBoxOk 6
      ⟨255, 257, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_14a_od6_24 :
    m8a_14a_odBoxOk 6
      ⟨257, 259, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_14a_od6_25 :
    m8a_14a_odBoxOk 6
      ⟨259, 263, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_14a_od6_26 :
    m8a_14a_odBoxOk 6
      ⟨263, 267, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_14a_od6_27 :
    m8a_14a_odBoxOk 6
      ⟨267, 271, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_14a_od6_28 :
    m8a_14a_odBoxOk 6
      ⟨271, 275, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_14a_od6_29 :
    m8a_14a_odBoxOk 6
      ⟨275, 279, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_14a_od6_30 :
    m8a_14a_odBoxOk 6
      ⟨279, 283, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_14a_od6_31 :
    m8a_14a_odBoxOk 6
      ⟨283, 287, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_14a_od6_32 :
    m8a_14a_odBoxOk 6
      ⟨287, 291, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_14a_od6_33 :
    m8a_14a_odBoxOk 6
      ⟨291, 299, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_14a_od6_34 :
    m8a_14a_odBoxOk 6
      ⟨299, 307, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_14a_od6_35 :
    m8a_14a_odBoxOk 6
      ⟨307, 315, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_14a_od6_36 :
    m8a_14a_odBoxOk 6
      ⟨315, 323, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_14a_od6_37 :
    m8a_14a_odBoxOk 6
      ⟨323, 331, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_14a_od6_38 :
    m8a_14a_odBoxOk 6
      ⟨331, 339, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_14a_od6_39 :
    m8a_14a_odBoxOk 6
      ⟨339, 347, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_14a_od6_40 :
    m8a_14a_odBoxOk 6
      ⟨347, 363, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_14a_od6_41 :
    m8a_14a_odBoxOk 6
      ⟨363, 379, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_14a_od6_42 :
    m8a_14a_odBoxOk 6
      ⟨379, 395, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_14a_od6_43 :
    m8a_14a_odBoxOk 6
      ⟨395, 411, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_14a_od6_44 :
    m8a_14a_odBoxOk 6
      ⟨411, 427, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_14a_od6_45 :
    m8a_14a_odBoxOk 6
      ⟨427, 443, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_14a_od6_46 :
    m8a_14a_odBoxOk 6
      ⟨443, 459, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_14a_od6_47 :
    m8a_14a_odBoxOk 6
      ⟨459, 491, 32, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_14a_od6_48 :
    m8a_14a_odBoxOk 6
      ⟨491, 523, 32, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_14a_od6_49 :
    m8a_14a_odBoxOk 6
      ⟨523, 555, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_14a_od6_50 :
    m8a_14a_odBoxOk 6
      ⟨555, 587, 32, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_14a_od6_51 :
    m8a_14a_odBoxOk 6
      ⟨587, 619, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_14a_od6_52 :
    m8a_14a_odBoxOk 6
      ⟨619, 651, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_14a_od6_53 :
    m8a_14a_odBoxOk 6
      ⟨651, 683, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_14a_od6_54 :
    m8a_14a_odBoxOk 6
      ⟨683, 747, 32, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_14a_od6_55 :
    m8a_14a_odBoxOk 6
      ⟨747, 811, 32, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_14a_od6_56 :
    m8a_14a_odBoxOk 6
      ⟨811, 875, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_14a_od6_57 :
    m8a_14a_odBoxOk 6
      ⟨875, 939, 32, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_14a_od6_58 :
    m8a_14a_odBoxOk 6
      ⟨939, 1003, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_14a_od6_59 :
    m8a_14a_odBoxOk 6
      ⟨1003, 1067, 32, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_14a_od6_60 :
    m8a_14a_odBoxOk 6
      ⟨1067, 1131, 32, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_14a_od6_61 :
    m8a_14a_odBoxOk 6
      ⟨1131, 1259, 32, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_14a_od6_62 :
    m8a_14a_odBoxOk 6
      ⟨1259, 1387, 32, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_14a_od6_63 :
    m8a_14a_odBoxOk 6
      ⟨1387, 1515, 32, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_14a_od6_64 :
    m8a_14a_odBoxOk 6
      ⟨1515, 1536, 32, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem m8a_14a_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_14a_pPos m8a_14a_pNeg m8a_14a_pPosCol m8a_14a_pNegCol
      1030 1032 2540 2545 2000 6
      48 1 7 1 m8a_14a_od6_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14a_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14a_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14a_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14a_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14a_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14a_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14a_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14a_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14a_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14a_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14a_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14a_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14a_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14a_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14a_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14a_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14a_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14a_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14a_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14a_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14a_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14a_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14a_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14a_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14a_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14a_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14a_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14a_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14a_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14a_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14a_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14a_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14a_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14a_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14a_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14a_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14a_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14a_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14a_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14a_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14a_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14a_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14a_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14a_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14a_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14a_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14a_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14a_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14a_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14a_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14a_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14a_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14a_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14a_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14a_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14a_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14a_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14a_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14a_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14a_od6_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14a_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14a_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14a_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14a_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_14a_od6_64 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
