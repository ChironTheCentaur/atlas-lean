/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5A13aCore

/-!
# Mixed Odd Chunk 1 for `[0.5105,0.512]x[1.19,1.195]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `m5a_13a` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5a_13a_od2_0 :
    m5a_13a_odBoxOk 2
      ⟨24, 25, 8, 37, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_13a_od2_1 :
    m5a_13a_odBoxOk 2
      ⟨50, 51, 16, 37, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_13a_od2_2 :
    m5a_13a_odBoxOk 2
      ⟨51, 52, 16, 37, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_13a_od2_3 :
    m5a_13a_odBoxOk 2
      ⟨52, 53, 16, 37, 11, 4, true⟩ = true := by
  decide +kernel
private theorem m5a_13a_od2_4 :
    m5a_13a_odBoxOk 2
      ⟨106, 107, 32, 37, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_13a_od2_5 :
    m5a_13a_odBoxOk 2
      ⟨107, 108, 32, 37, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_13a_od2_6 :
    m5a_13a_odBoxOk 2
      ⟨216, 217, 64, 37, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_13a_od2_7 :
    m5a_13a_odBoxOk 2
      ⟨217, 218, 64, 37, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_13a_od2_8 :
    m5a_13a_odBoxOk 2
      ⟨218, 219, 64, 37, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_13a_od2_9 :
    m5a_13a_odBoxOk 2
      ⟨219, 221, 64, 37, 13, 4, true⟩ = true := by
  decide +kernel
private theorem m5a_13a_od2_10 :
    m5a_13a_odBoxOk 2
      ⟨221, 223, 64, 37, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_13a_od2_11 :
    m5a_13a_odBoxOk 2
      ⟨223, 225, 64, 37, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_13a_od2_12 :
    m5a_13a_odBoxOk 2
      ⟨225, 227, 64, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13a_od2_13 :
    m5a_13a_odBoxOk 2
      ⟨227, 229, 64, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13a_od2_14 :
    m5a_13a_odBoxOk 2
      ⟨229, 231, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13a_od2_15 :
    m5a_13a_odBoxOk 2
      ⟨231, 235, 64, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13a_od2_16 :
    m5a_13a_odBoxOk 2
      ⟨235, 239, 64, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13a_od2_17 :
    m5a_13a_odBoxOk 2
      ⟨239, 243, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13a_od2_18 :
    m5a_13a_odBoxOk 2
      ⟨243, 247, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13a_od2_19 :
    m5a_13a_odBoxOk 2
      ⟨247, 251, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13a_od2_20 :
    m5a_13a_odBoxOk 2
      ⟨251, 255, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13a_od2_21 :
    m5a_13a_odBoxOk 2
      ⟨255, 259, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13a_od2_22 :
    m5a_13a_odBoxOk 2
      ⟨259, 263, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13a_od2_23 :
    m5a_13a_odBoxOk 2
      ⟨263, 267, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13a_od2_24 :
    m5a_13a_odBoxOk 2
      ⟨267, 271, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13a_od2_25 :
    m5a_13a_odBoxOk 2
      ⟨271, 275, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13a_od2_26 :
    m5a_13a_odBoxOk 2
      ⟨275, 279, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13a_od2_27 :
    m5a_13a_odBoxOk 2
      ⟨279, 283, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13a_od2_28 :
    m5a_13a_odBoxOk 2
      ⟨283, 287, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13a_od2_29 :
    m5a_13a_odBoxOk 2
      ⟨287, 291, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13a_od2_30 :
    m5a_13a_odBoxOk 2
      ⟨291, 295, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13a_od2_31 :
    m5a_13a_odBoxOk 2
      ⟨295, 299, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13a_od2_32 :
    m5a_13a_odBoxOk 2
      ⟨299, 303, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13a_od2_33 :
    m5a_13a_odBoxOk 2
      ⟨303, 307, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13a_od2_34 :
    m5a_13a_odBoxOk 2
      ⟨307, 311, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13a_od2_35 :
    m5a_13a_odBoxOk 2
      ⟨311, 315, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13a_od2_36 :
    m5a_13a_odBoxOk 2
      ⟨315, 319, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13a_od2_37 :
    m5a_13a_odBoxOk 2
      ⟨319, 323, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13a_od2_38 :
    m5a_13a_odBoxOk 2
      ⟨323, 331, 64, 35, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13a_od2_39 :
    m5a_13a_odBoxOk 2
      ⟨331, 339, 64, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13a_od2_40 :
    m5a_13a_odBoxOk 2
      ⟨339, 347, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13a_od2_41 :
    m5a_13a_odBoxOk 2
      ⟨347, 355, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13a_od2_42 :
    m5a_13a_odBoxOk 2
      ⟨355, 363, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13a_od2_43 :
    m5a_13a_odBoxOk 2
      ⟨363, 371, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13a_od2_44 :
    m5a_13a_odBoxOk 2
      ⟨371, 387, 64, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13a_od2_45 :
    m5a_13a_odBoxOk 2
      ⟨387, 403, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13a_od2_46 :
    m5a_13a_odBoxOk 2
      ⟨403, 419, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13a_od2_47 :
    m5a_13a_odBoxOk 2
      ⟨419, 435, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13a_od2_48 :
    m5a_13a_odBoxOk 2
      ⟨435, 451, 64, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13a_od2_49 :
    m5a_13a_odBoxOk 2
      ⟨451, 467, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13a_od2_50 :
    m5a_13a_odBoxOk 2
      ⟨467, 483, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13a_od2_51 :
    m5a_13a_odBoxOk 2
      ⟨483, 515, 64, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_13a_od2_52 :
    m5a_13a_odBoxOk 2
      ⟨515, 547, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13a_od2_53 :
    m5a_13a_odBoxOk 2
      ⟨547, 579, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13a_od2_54 :
    m5a_13a_odBoxOk 2
      ⟨579, 611, 64, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13a_od2_55 :
    m5a_13a_odBoxOk 2
      ⟨611, 643, 64, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13a_od2_56 :
    m5a_13a_odBoxOk 2
      ⟨643, 675, 64, 30, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13a_od2_57 :
    m5a_13a_odBoxOk 2
      ⟨675, 707, 64, 30, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13a_od2_58 :
    m5a_13a_odBoxOk 2
      ⟨707, 739, 64, 29, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13a_od2_59 :
    m5a_13a_odBoxOk 2
      ⟨739, 803, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13a_od2_60 :
    m5a_13a_odBoxOk 2
      ⟨803, 867, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13a_od2_61 :
    m5a_13a_odBoxOk 2
      ⟨867, 931, 64, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13a_od2_62 :
    m5a_13a_odBoxOk 2
      ⟨931, 995, 64, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13a_od2_63 :
    m5a_13a_odBoxOk 2
      ⟨995, 1059, 64, 25, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13a_od2_64 :
    m5a_13a_odBoxOk 2
      ⟨1059, 1123, 64, 24, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13a_od2_65 :
    m5a_13a_odBoxOk 2
      ⟨1123, 1187, 64, 23, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13a_od2_66 :
    m5a_13a_odBoxOk 2
      ⟨1187, 1251, 64, 22, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13a_od2_67 :
    m5a_13a_odBoxOk 2
      ⟨1251, 1379, 64, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13a_od2_68 :
    m5a_13a_odBoxOk 2
      ⟨1379, 1507, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13a_od2_69 :
    m5a_13a_odBoxOk 2
      ⟨1507, 1635, 64, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13a_od2_70 :
    m5a_13a_odBoxOk 2
      ⟨1635, 1763, 64, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13a_od2_71 :
    m5a_13a_odBoxOk 2
      ⟨1763, 1891, 64, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13a_od2_72 :
    m5a_13a_odBoxOk 2
      ⟨1891, 2019, 64, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13a_od2_73 :
    m5a_13a_odBoxOk 2
      ⟨2019, 2147, 64, 9, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13a_od2_74 :
    m5a_13a_odBoxOk 2
      ⟨2147, 2275, 64, 7, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13a_od2_75 :
    m5a_13a_odBoxOk 2
      ⟨2275, 2403, 64, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_13a_od2_76 :
    m5a_13a_odBoxOk 2
      ⟨2403, 2560, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m5a_13a_od2_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_13a_pPos m5a_13a_pNeg m5a_13a_pPosCol m5a_13a_pNegCol
      1021 1024 2380 2390 2000 2
      40 1 3 1 m5a_13a_od2_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13a_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13a_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13a_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13a_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13a_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13a_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13a_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13a_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13a_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13a_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13a_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13a_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13a_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13a_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13a_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13a_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13a_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13a_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13a_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13a_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13a_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13a_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13a_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13a_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13a_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13a_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13a_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13a_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13a_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13a_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13a_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13a_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13a_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13a_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13a_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13a_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13a_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13a_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13a_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13a_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13a_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13a_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13a_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13a_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13a_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13a_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13a_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13a_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13a_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13a_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13a_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13a_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13a_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13a_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13a_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13a_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13a_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13a_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13a_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13a_od2_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13a_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13a_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13a_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13a_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13a_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13a_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13a_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13a_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13a_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13a_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13a_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13a_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13a_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13a_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13a_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13a_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_13a_od2_76 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
