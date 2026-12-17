/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5A14aCore

/-!
# Mixed Odd Chunk 1 for `[0.5105,0.512]x[1.2,1.205]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `m5a_14a` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5a_14a_od2_0 :
    m5a_14a_odBoxOk 2
      ⟨24, 25, 8, 37, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_14a_od2_1 :
    m5a_14a_odBoxOk 2
      ⟨50, 51, 16, 37, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_14a_od2_2 :
    m5a_14a_odBoxOk 2
      ⟨51, 52, 16, 37, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_14a_od2_3 :
    m5a_14a_odBoxOk 2
      ⟨52, 53, 16, 37, 11, 4, true⟩ = true := by
  decide +kernel
private theorem m5a_14a_od2_4 :
    m5a_14a_odBoxOk 2
      ⟨106, 107, 32, 37, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_14a_od2_5 :
    m5a_14a_odBoxOk 2
      ⟨107, 108, 32, 37, 17, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_14a_od2_6 :
    m5a_14a_odBoxOk 2
      ⟨216, 217, 64, 37, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_14a_od2_7 :
    m5a_14a_odBoxOk 2
      ⟨217, 218, 64, 37, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_14a_od2_8 :
    m5a_14a_odBoxOk 2
      ⟨218, 219, 64, 37, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_14a_od2_9 :
    m5a_14a_odBoxOk 2
      ⟨219, 221, 64, 37, 13, 4, true⟩ = true := by
  decide +kernel
private theorem m5a_14a_od2_10 :
    m5a_14a_odBoxOk 2
      ⟨221, 223, 64, 37, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_14a_od2_11 :
    m5a_14a_odBoxOk 2
      ⟨223, 225, 64, 37, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_14a_od2_12 :
    m5a_14a_odBoxOk 2
      ⟨225, 227, 64, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od2_13 :
    m5a_14a_odBoxOk 2
      ⟨227, 229, 64, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od2_14 :
    m5a_14a_odBoxOk 2
      ⟨229, 231, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od2_15 :
    m5a_14a_odBoxOk 2
      ⟨231, 235, 64, 37, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od2_16 :
    m5a_14a_odBoxOk 2
      ⟨235, 239, 64, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od2_17 :
    m5a_14a_odBoxOk 2
      ⟨239, 243, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od2_18 :
    m5a_14a_odBoxOk 2
      ⟨243, 247, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od2_19 :
    m5a_14a_odBoxOk 2
      ⟨247, 251, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od2_20 :
    m5a_14a_odBoxOk 2
      ⟨251, 255, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od2_21 :
    m5a_14a_odBoxOk 2
      ⟨255, 259, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od2_22 :
    m5a_14a_odBoxOk 2
      ⟨259, 263, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od2_23 :
    m5a_14a_odBoxOk 2
      ⟨263, 267, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od2_24 :
    m5a_14a_odBoxOk 2
      ⟨267, 271, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od2_25 :
    m5a_14a_odBoxOk 2
      ⟨271, 275, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od2_26 :
    m5a_14a_odBoxOk 2
      ⟨275, 279, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od2_27 :
    m5a_14a_odBoxOk 2
      ⟨279, 283, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od2_28 :
    m5a_14a_odBoxOk 2
      ⟨283, 287, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od2_29 :
    m5a_14a_odBoxOk 2
      ⟨287, 291, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od2_30 :
    m5a_14a_odBoxOk 2
      ⟨291, 295, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od2_31 :
    m5a_14a_odBoxOk 2
      ⟨295, 299, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od2_32 :
    m5a_14a_odBoxOk 2
      ⟨299, 303, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od2_33 :
    m5a_14a_odBoxOk 2
      ⟨303, 307, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od2_34 :
    m5a_14a_odBoxOk 2
      ⟨307, 311, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od2_35 :
    m5a_14a_odBoxOk 2
      ⟨311, 315, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od2_36 :
    m5a_14a_odBoxOk 2
      ⟨315, 319, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od2_37 :
    m5a_14a_odBoxOk 2
      ⟨319, 323, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od2_38 :
    m5a_14a_odBoxOk 2
      ⟨323, 327, 64, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od2_39 :
    m5a_14a_odBoxOk 2
      ⟨327, 335, 64, 35, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od2_40 :
    m5a_14a_odBoxOk 2
      ⟨335, 343, 64, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od2_41 :
    m5a_14a_odBoxOk 2
      ⟨343, 351, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od2_42 :
    m5a_14a_odBoxOk 2
      ⟨351, 359, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od2_43 :
    m5a_14a_odBoxOk 2
      ⟨359, 367, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od2_44 :
    m5a_14a_odBoxOk 2
      ⟨367, 375, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od2_45 :
    m5a_14a_odBoxOk 2
      ⟨375, 391, 64, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od2_46 :
    m5a_14a_odBoxOk 2
      ⟨391, 407, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od2_47 :
    m5a_14a_odBoxOk 2
      ⟨407, 423, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od2_48 :
    m5a_14a_odBoxOk 2
      ⟨423, 439, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od2_49 :
    m5a_14a_odBoxOk 2
      ⟨439, 455, 64, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od2_50 :
    m5a_14a_odBoxOk 2
      ⟨455, 471, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od2_51 :
    m5a_14a_odBoxOk 2
      ⟨471, 503, 64, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od2_52 :
    m5a_14a_odBoxOk 2
      ⟨503, 535, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od2_53 :
    m5a_14a_odBoxOk 2
      ⟨535, 567, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od2_54 :
    m5a_14a_odBoxOk 2
      ⟨567, 599, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od2_55 :
    m5a_14a_odBoxOk 2
      ⟨599, 631, 64, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od2_56 :
    m5a_14a_odBoxOk 2
      ⟨631, 663, 64, 31, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od2_57 :
    m5a_14a_odBoxOk 2
      ⟨663, 695, 64, 30, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od2_58 :
    m5a_14a_odBoxOk 2
      ⟨695, 727, 64, 30, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od2_59 :
    m5a_14a_odBoxOk 2
      ⟨727, 791, 64, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od2_60 :
    m5a_14a_odBoxOk 2
      ⟨791, 855, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od2_61 :
    m5a_14a_odBoxOk 2
      ⟨855, 919, 64, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od2_62 :
    m5a_14a_odBoxOk 2
      ⟨919, 983, 64, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od2_63 :
    m5a_14a_odBoxOk 2
      ⟨983, 1047, 64, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od2_64 :
    m5a_14a_odBoxOk 2
      ⟨1047, 1111, 64, 24, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od2_65 :
    m5a_14a_odBoxOk 2
      ⟨1111, 1175, 64, 23, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od2_66 :
    m5a_14a_odBoxOk 2
      ⟨1175, 1239, 64, 22, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od2_67 :
    m5a_14a_odBoxOk 2
      ⟨1239, 1303, 64, 21, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od2_68 :
    m5a_14a_odBoxOk 2
      ⟨1303, 1431, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od2_69 :
    m5a_14a_odBoxOk 2
      ⟨1431, 1559, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od2_70 :
    m5a_14a_odBoxOk 2
      ⟨1559, 1687, 64, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od2_71 :
    m5a_14a_odBoxOk 2
      ⟨1687, 1815, 64, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od2_72 :
    m5a_14a_odBoxOk 2
      ⟨1815, 1943, 64, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od2_73 :
    m5a_14a_odBoxOk 2
      ⟨1943, 2071, 64, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od2_74 :
    m5a_14a_odBoxOk 2
      ⟨2071, 2199, 64, 8, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od2_75 :
    m5a_14a_odBoxOk 2
      ⟨2199, 2327, 64, 6, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_14a_od2_76 :
    m5a_14a_odBoxOk 2
      ⟨2327, 2560, 64, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem m5a_14a_od2_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_14a_pPos m5a_14a_pNeg m5a_14a_pPosCol m5a_14a_pNegCol
      1021 1024 2400 2410 2000 2
      40 1 3 1 m5a_14a_od2_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od2_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_14a_od2_76 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
