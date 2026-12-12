/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8A18abCore

/-!
# Mixed Odd Chunk 7 for `[0.516,0.517]x[1.21125,1.2125]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `m8a_18ab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8a_18ab_od7_0 :
    m8a_18ab_odBoxOk 7
      ⟨64, 65, 8, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od7_1 :
    m8a_18ab_odBoxOk 7
      ⟨65, 66, 8, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od7_2 :
    m8a_18ab_odBoxOk 7
      ⟨66, 67, 8, 40, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od7_3 :
    m8a_18ab_odBoxOk 7
      ⟨134, 135, 16, 40, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od7_4 :
    m8a_18ab_odBoxOk 7
      ⟨135, 136, 16, 40, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od7_5 :
    m8a_18ab_odBoxOk 7
      ⟨136, 137, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od7_6 :
    m8a_18ab_odBoxOk 7
      ⟨137, 138, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od7_7 :
    m8a_18ab_odBoxOk 7
      ⟨138, 139, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od7_8 :
    m8a_18ab_odBoxOk 7
      ⟨139, 140, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od7_9 :
    m8a_18ab_odBoxOk 7
      ⟨140, 141, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od7_10 :
    m8a_18ab_odBoxOk 7
      ⟨141, 143, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od7_11 :
    m8a_18ab_odBoxOk 7
      ⟨143, 145, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od7_12 :
    m8a_18ab_odBoxOk 7
      ⟨145, 147, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od7_13 :
    m8a_18ab_odBoxOk 7
      ⟨147, 149, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od7_14 :
    m8a_18ab_odBoxOk 7
      ⟨149, 151, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od7_15 :
    m8a_18ab_odBoxOk 7
      ⟨151, 153, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od7_16 :
    m8a_18ab_odBoxOk 7
      ⟨153, 155, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od7_17 :
    m8a_18ab_odBoxOk 7
      ⟨155, 157, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od7_18 :
    m8a_18ab_odBoxOk 7
      ⟨157, 159, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od7_19 :
    m8a_18ab_odBoxOk 7
      ⟨159, 161, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od7_20 :
    m8a_18ab_odBoxOk 7
      ⟨161, 163, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od7_21 :
    m8a_18ab_odBoxOk 7
      ⟨163, 165, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od7_22 :
    m8a_18ab_odBoxOk 7
      ⟨165, 167, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od7_23 :
    m8a_18ab_odBoxOk 7
      ⟨167, 169, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od7_24 :
    m8a_18ab_odBoxOk 7
      ⟨169, 171, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od7_25 :
    m8a_18ab_odBoxOk 7
      ⟨171, 173, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od7_26 :
    m8a_18ab_odBoxOk 7
      ⟨173, 175, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od7_27 :
    m8a_18ab_odBoxOk 7
      ⟨175, 177, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od7_28 :
    m8a_18ab_odBoxOk 7
      ⟨177, 179, 16, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od7_29 :
    m8a_18ab_odBoxOk 7
      ⟨179, 183, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od7_30 :
    m8a_18ab_odBoxOk 7
      ⟨183, 187, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od7_31 :
    m8a_18ab_odBoxOk 7
      ⟨187, 191, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od7_32 :
    m8a_18ab_odBoxOk 7
      ⟨191, 195, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od7_33 :
    m8a_18ab_odBoxOk 7
      ⟨195, 199, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od7_34 :
    m8a_18ab_odBoxOk 7
      ⟨199, 203, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od7_35 :
    m8a_18ab_odBoxOk 7
      ⟨203, 207, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od7_36 :
    m8a_18ab_odBoxOk 7
      ⟨207, 211, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od7_37 :
    m8a_18ab_odBoxOk 7
      ⟨211, 215, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od7_38 :
    m8a_18ab_odBoxOk 7
      ⟨215, 219, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od7_39 :
    m8a_18ab_odBoxOk 7
      ⟨219, 223, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od7_40 :
    m8a_18ab_odBoxOk 7
      ⟨223, 227, 16, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od7_41 :
    m8a_18ab_odBoxOk 7
      ⟨227, 231, 16, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od7_42 :
    m8a_18ab_odBoxOk 7
      ⟨231, 235, 16, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od7_43 :
    m8a_18ab_odBoxOk 7
      ⟨235, 243, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od7_44 :
    m8a_18ab_odBoxOk 7
      ⟨243, 251, 16, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od7_45 :
    m8a_18ab_odBoxOk 7
      ⟨251, 259, 16, 33, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od7_46 :
    m8a_18ab_odBoxOk 7
      ⟨259, 267, 16, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od7_47 :
    m8a_18ab_odBoxOk 7
      ⟨267, 275, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od7_48 :
    m8a_18ab_odBoxOk 7
      ⟨275, 283, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od7_49 :
    m8a_18ab_odBoxOk 7
      ⟨283, 291, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od7_50 :
    m8a_18ab_odBoxOk 7
      ⟨291, 299, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od7_51 :
    m8a_18ab_odBoxOk 7
      ⟨299, 307, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od7_52 :
    m8a_18ab_odBoxOk 7
      ⟨307, 315, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od7_53 :
    m8a_18ab_odBoxOk 7
      ⟨315, 323, 16, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od7_54 :
    m8a_18ab_odBoxOk 7
      ⟨323, 331, 16, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od7_55 :
    m8a_18ab_odBoxOk 7
      ⟨331, 339, 16, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od7_56 :
    m8a_18ab_odBoxOk 7
      ⟨339, 355, 16, 27, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od7_57 :
    m8a_18ab_odBoxOk 7
      ⟨355, 371, 16, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od7_58 :
    m8a_18ab_odBoxOk 7
      ⟨371, 387, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od7_59 :
    m8a_18ab_odBoxOk 7
      ⟨387, 403, 16, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od7_60 :
    m8a_18ab_odBoxOk 7
      ⟨403, 419, 16, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od7_61 :
    m8a_18ab_odBoxOk 7
      ⟨419, 435, 16, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od7_62 :
    m8a_18ab_odBoxOk 7
      ⟨435, 451, 16, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od7_63 :
    m8a_18ab_odBoxOk 7
      ⟨451, 467, 16, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od7_64 :
    m8a_18ab_odBoxOk 7
      ⟨467, 483, 16, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od7_65 :
    m8a_18ab_odBoxOk 7
      ⟨483, 499, 16, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od7_66 :
    m8a_18ab_odBoxOk 7
      ⟨499, 515, 16, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od7_67 :
    m8a_18ab_odBoxOk 7
      ⟨515, 531, 16, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od7_68 :
    m8a_18ab_odBoxOk 7
      ⟨531, 547, 16, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od7_69 :
    m8a_18ab_odBoxOk 7
      ⟨547, 563, 16, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od7_70 :
    m8a_18ab_odBoxOk 7
      ⟨563, 595, 16, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od7_71 :
    m8a_18ab_odBoxOk 7
      ⟨595, 627, 16, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od7_72 :
    m8a_18ab_odBoxOk 7
      ⟨627, 659, 16, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od7_73 :
    m8a_18ab_odBoxOk 7
      ⟨659, 691, 16, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od7_74 :
    m8a_18ab_odBoxOk 7
      ⟨691, 723, 16, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od7_75 :
    m8a_18ab_odBoxOk 7
      ⟨1446, 1491, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8a_18ab_od7_76 :
    m8a_18ab_odBoxOk 7
      ⟨1491, 1536, 32, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m8a_18ab_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_18ab_pPos m8a_18ab_pNeg m8a_18ab_pPosCol m8a_18ab_pNegCol
      2064 2068 4845 4850 4000 7
      48 1 8 1 m8a_18ab_od7_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od7_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8a_18ab_od7_76 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
