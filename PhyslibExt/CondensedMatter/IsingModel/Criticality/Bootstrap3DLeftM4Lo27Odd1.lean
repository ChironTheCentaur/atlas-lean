/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM4Lo27Core

/-!
# Mixed Odd Chunk 1 for `[0.507,0.508]x[1.2475,1.255]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `m4lo_27` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m4lo_27_od2_0 :
    m4lo_27_odBoxOk 2
      ⟨24, 25, 8, 37, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m4lo_27_od2_1 :
    m4lo_27_odBoxOk 2
      ⟨50, 51, 16, 37, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m4lo_27_od2_2 :
    m4lo_27_odBoxOk 2
      ⟨51, 52, 16, 37, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m4lo_27_od2_3 :
    m4lo_27_odBoxOk 2
      ⟨52, 53, 16, 37, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m4lo_27_od2_4 :
    m4lo_27_odBoxOk 2
      ⟨53, 54, 16, 37, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m4lo_27_od2_5 :
    m4lo_27_odBoxOk 2
      ⟨54, 55, 16, 37, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m4lo_27_od2_6 :
    m4lo_27_odBoxOk 2
      ⟨55, 56, 16, 37, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m4lo_27_od2_7 :
    m4lo_27_odBoxOk 2
      ⟨112, 113, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_27_od2_8 :
    m4lo_27_odBoxOk 2
      ⟨113, 114, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_27_od2_9 :
    m4lo_27_odBoxOk 2
      ⟨57, 58, 16, 37, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_27_od2_10 :
    m4lo_27_odBoxOk 2
      ⟨58, 59, 16, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_27_od2_11 :
    m4lo_27_odBoxOk 2
      ⟨59, 60, 16, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_27_od2_12 :
    m4lo_27_odBoxOk 2
      ⟨60, 61, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_27_od2_13 :
    m4lo_27_odBoxOk 2
      ⟨61, 62, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_27_od2_14 :
    m4lo_27_odBoxOk 2
      ⟨62, 63, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_27_od2_15 :
    m4lo_27_odBoxOk 2
      ⟨63, 64, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_27_od2_16 :
    m4lo_27_odBoxOk 2
      ⟨64, 65, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_27_od2_17 :
    m4lo_27_odBoxOk 2
      ⟨65, 66, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_27_od2_18 :
    m4lo_27_odBoxOk 2
      ⟨66, 67, 16, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_27_od2_19 :
    m4lo_27_odBoxOk 2
      ⟨67, 68, 16, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_27_od2_20 :
    m4lo_27_odBoxOk 2
      ⟨68, 69, 16, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_27_od2_21 :
    m4lo_27_odBoxOk 2
      ⟨69, 70, 16, 36, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_27_od2_22 :
    m4lo_27_odBoxOk 2
      ⟨140, 141, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_27_od2_23 :
    m4lo_27_odBoxOk 2
      ⟨141, 142, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_27_od2_24 :
    m4lo_27_odBoxOk 2
      ⟨142, 143, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_27_od2_25 :
    m4lo_27_odBoxOk 2
      ⟨143, 144, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_27_od2_26 :
    m4lo_27_odBoxOk 2
      ⟨144, 145, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_27_od2_27 :
    m4lo_27_odBoxOk 2
      ⟨145, 146, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_27_od2_28 :
    m4lo_27_odBoxOk 2
      ⟨146, 147, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_27_od2_29 :
    m4lo_27_odBoxOk 2
      ⟨147, 149, 32, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_27_od2_30 :
    m4lo_27_odBoxOk 2
      ⟨149, 151, 32, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_27_od2_31 :
    m4lo_27_odBoxOk 2
      ⟨151, 153, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_27_od2_32 :
    m4lo_27_odBoxOk 2
      ⟨153, 155, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_27_od2_33 :
    m4lo_27_odBoxOk 2
      ⟨155, 157, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_27_od2_34 :
    m4lo_27_odBoxOk 2
      ⟨157, 159, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_27_od2_35 :
    m4lo_27_odBoxOk 2
      ⟨159, 161, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_27_od2_36 :
    m4lo_27_odBoxOk 2
      ⟨161, 163, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_27_od2_37 :
    m4lo_27_odBoxOk 2
      ⟨163, 167, 32, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_27_od2_38 :
    m4lo_27_odBoxOk 2
      ⟨167, 171, 32, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_27_od2_39 :
    m4lo_27_odBoxOk 2
      ⟨171, 175, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_27_od2_40 :
    m4lo_27_odBoxOk 2
      ⟨175, 179, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_27_od2_41 :
    m4lo_27_odBoxOk 2
      ⟨179, 183, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_27_od2_42 :
    m4lo_27_odBoxOk 2
      ⟨183, 187, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_27_od2_43 :
    m4lo_27_odBoxOk 2
      ⟨187, 191, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_27_od2_44 :
    m4lo_27_odBoxOk 2
      ⟨191, 195, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_27_od2_45 :
    m4lo_27_odBoxOk 2
      ⟨195, 203, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_27_od2_46 :
    m4lo_27_odBoxOk 2
      ⟨203, 211, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_27_od2_47 :
    m4lo_27_odBoxOk 2
      ⟨211, 219, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_27_od2_48 :
    m4lo_27_odBoxOk 2
      ⟨219, 227, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_27_od2_49 :
    m4lo_27_odBoxOk 2
      ⟨227, 235, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_27_od2_50 :
    m4lo_27_odBoxOk 2
      ⟨235, 243, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_27_od2_51 :
    m4lo_27_odBoxOk 2
      ⟨243, 251, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_27_od2_52 :
    m4lo_27_odBoxOk 2
      ⟨251, 259, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_27_od2_53 :
    m4lo_27_odBoxOk 2
      ⟨259, 275, 32, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_27_od2_54 :
    m4lo_27_odBoxOk 2
      ⟨275, 291, 32, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_27_od2_55 :
    m4lo_27_odBoxOk 2
      ⟨291, 307, 32, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4lo_27_od2_56 :
    m4lo_27_odBoxOk 2
      ⟨307, 323, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_27_od2_57 :
    m4lo_27_odBoxOk 2
      ⟨323, 339, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_27_od2_58 :
    m4lo_27_odBoxOk 2
      ⟨339, 355, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_27_od2_59 :
    m4lo_27_odBoxOk 2
      ⟨355, 371, 32, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_27_od2_60 :
    m4lo_27_odBoxOk 2
      ⟨371, 387, 32, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_27_od2_61 :
    m4lo_27_odBoxOk 2
      ⟨387, 403, 32, 28, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_27_od2_62 :
    m4lo_27_odBoxOk 2
      ⟨403, 435, 32, 28, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_27_od2_63 :
    m4lo_27_odBoxOk 2
      ⟨435, 467, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_27_od2_64 :
    m4lo_27_odBoxOk 2
      ⟨467, 499, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_27_od2_65 :
    m4lo_27_odBoxOk 2
      ⟨499, 531, 32, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_27_od2_66 :
    m4lo_27_odBoxOk 2
      ⟨531, 563, 32, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_27_od2_67 :
    m4lo_27_odBoxOk 2
      ⟨563, 595, 32, 23, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_27_od2_68 :
    m4lo_27_odBoxOk 2
      ⟨595, 627, 32, 22, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_27_od2_69 :
    m4lo_27_odBoxOk 2
      ⟨627, 659, 32, 21, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_27_od2_70 :
    m4lo_27_odBoxOk 2
      ⟨659, 723, 32, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_27_od2_71 :
    m4lo_27_odBoxOk 2
      ⟨723, 787, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_27_od2_72 :
    m4lo_27_odBoxOk 2
      ⟨787, 851, 32, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_27_od2_73 :
    m4lo_27_odBoxOk 2
      ⟨851, 915, 32, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_27_od2_74 :
    m4lo_27_odBoxOk 2
      ⟨915, 979, 32, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_27_od2_75 :
    m4lo_27_odBoxOk 2
      ⟨979, 1043, 32, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_27_od2_76 :
    m4lo_27_odBoxOk 2
      ⟨1043, 1107, 32, 8, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_27_od2_77 :
    m4lo_27_odBoxOk 2
      ⟨1107, 1171, 32, 6, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4lo_27_od2_78 :
    m4lo_27_odBoxOk 2
      ⟨1171, 1280, 32, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem m4lo_27_od2_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4lo_27_pPos m4lo_27_pNeg m4lo_27_pPosCol m4lo_27_pNegCol
      1014 1016 2495 2510 2000 2
      40 1 3 1 m4lo_27_od2_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_27_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_27_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_27_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_27_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_27_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_27_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_27_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_27_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_27_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_27_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_27_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_27_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_27_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_27_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_27_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_27_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_27_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_27_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_27_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_27_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_27_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_27_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_27_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_27_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_27_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_27_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_27_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_27_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_27_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_27_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_27_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_27_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_27_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_27_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_27_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_27_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_27_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_27_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_27_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_27_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_27_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_27_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_27_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_27_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_27_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_27_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_27_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_27_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_27_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_27_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_27_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_27_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_27_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_27_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_27_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_27_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_27_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_27_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_27_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_27_od2_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_27_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_27_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_27_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_27_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_27_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_27_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_27_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_27_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_27_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_27_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_27_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_27_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_27_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_27_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_27_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_27_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_27_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_27_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4lo_27_od2_78 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
