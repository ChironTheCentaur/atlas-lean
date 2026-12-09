/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiB02bCore

/-!
# Mixed Odd Chunk 7 for `[0.512,0.5135]x[1.378125,1.38]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `m7bbhb_02b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bbhb_02b_od7_0 :
    m7bbhb_02b_odBoxOk 7
      ⟨64, 65, 8, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od7_1 :
    m7bbhb_02b_odBoxOk 7
      ⟨130, 131, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od7_2 :
    m7bbhb_02b_odBoxOk 7
      ⟨131, 132, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od7_3 :
    m7bbhb_02b_odBoxOk 7
      ⟨132, 133, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od7_4 :
    m7bbhb_02b_odBoxOk 7
      ⟨133, 134, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od7_5 :
    m7bbhb_02b_odBoxOk 7
      ⟨134, 135, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od7_6 :
    m7bbhb_02b_odBoxOk 7
      ⟨135, 136, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od7_7 :
    m7bbhb_02b_odBoxOk 7
      ⟨272, 273, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od7_8 :
    m7bbhb_02b_odBoxOk 7
      ⟨273, 274, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od7_9 :
    m7bbhb_02b_odBoxOk 7
      ⟨274, 275, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od7_10 :
    m7bbhb_02b_odBoxOk 7
      ⟨275, 276, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od7_11 :
    m7bbhb_02b_odBoxOk 7
      ⟨276, 277, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od7_12 :
    m7bbhb_02b_odBoxOk 7
      ⟨277, 278, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od7_13 :
    m7bbhb_02b_odBoxOk 7
      ⟨278, 279, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od7_14 :
    m7bbhb_02b_odBoxOk 7
      ⟨279, 280, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od7_15 :
    m7bbhb_02b_odBoxOk 7
      ⟨280, 281, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od7_16 :
    m7bbhb_02b_odBoxOk 7
      ⟨281, 282, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od7_17 :
    m7bbhb_02b_odBoxOk 7
      ⟨282, 283, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od7_18 :
    m7bbhb_02b_odBoxOk 7
      ⟨283, 284, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od7_19 :
    m7bbhb_02b_odBoxOk 7
      ⟨284, 285, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od7_20 :
    m7bbhb_02b_odBoxOk 7
      ⟨285, 286, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od7_21 :
    m7bbhb_02b_odBoxOk 7
      ⟨286, 287, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od7_22 :
    m7bbhb_02b_odBoxOk 7
      ⟨287, 288, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od7_23 :
    m7bbhb_02b_odBoxOk 7
      ⟨288, 289, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od7_24 :
    m7bbhb_02b_odBoxOk 7
      ⟨289, 290, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od7_25 :
    m7bbhb_02b_odBoxOk 7
      ⟨290, 291, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od7_26 :
    m7bbhb_02b_odBoxOk 7
      ⟨291, 293, 32, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od7_27 :
    m7bbhb_02b_odBoxOk 7
      ⟨293, 295, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od7_28 :
    m7bbhb_02b_odBoxOk 7
      ⟨295, 297, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od7_29 :
    m7bbhb_02b_odBoxOk 7
      ⟨297, 299, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od7_30 :
    m7bbhb_02b_odBoxOk 7
      ⟨299, 301, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od7_31 :
    m7bbhb_02b_odBoxOk 7
      ⟨301, 303, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od7_32 :
    m7bbhb_02b_odBoxOk 7
      ⟨303, 307, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od7_33 :
    m7bbhb_02b_odBoxOk 7
      ⟨307, 311, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od7_34 :
    m7bbhb_02b_odBoxOk 7
      ⟨311, 315, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od7_35 :
    m7bbhb_02b_odBoxOk 7
      ⟨315, 319, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od7_36 :
    m7bbhb_02b_odBoxOk 7
      ⟨319, 323, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od7_37 :
    m7bbhb_02b_odBoxOk 7
      ⟨323, 327, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od7_38 :
    m7bbhb_02b_odBoxOk 7
      ⟨327, 331, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od7_39 :
    m7bbhb_02b_odBoxOk 7
      ⟨331, 339, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od7_40 :
    m7bbhb_02b_odBoxOk 7
      ⟨339, 347, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od7_41 :
    m7bbhb_02b_odBoxOk 7
      ⟨347, 355, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od7_42 :
    m7bbhb_02b_odBoxOk 7
      ⟨355, 363, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od7_43 :
    m7bbhb_02b_odBoxOk 7
      ⟨363, 371, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od7_44 :
    m7bbhb_02b_odBoxOk 7
      ⟨371, 379, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od7_45 :
    m7bbhb_02b_odBoxOk 7
      ⟨379, 387, 32, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od7_46 :
    m7bbhb_02b_odBoxOk 7
      ⟨387, 395, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od7_47 :
    m7bbhb_02b_odBoxOk 7
      ⟨395, 403, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od7_48 :
    m7bbhb_02b_odBoxOk 7
      ⟨403, 419, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od7_49 :
    m7bbhb_02b_odBoxOk 7
      ⟨419, 435, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od7_50 :
    m7bbhb_02b_odBoxOk 7
      ⟨435, 451, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od7_51 :
    m7bbhb_02b_odBoxOk 7
      ⟨451, 467, 32, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od7_52 :
    m7bbhb_02b_odBoxOk 7
      ⟨467, 483, 32, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od7_53 :
    m7bbhb_02b_odBoxOk 7
      ⟨483, 499, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od7_54 :
    m7bbhb_02b_odBoxOk 7
      ⟨499, 515, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od7_55 :
    m7bbhb_02b_odBoxOk 7
      ⟨515, 531, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od7_56 :
    m7bbhb_02b_odBoxOk 7
      ⟨531, 547, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od7_57 :
    m7bbhb_02b_odBoxOk 7
      ⟨547, 563, 32, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od7_58 :
    m7bbhb_02b_odBoxOk 7
      ⟨563, 579, 32, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od7_59 :
    m7bbhb_02b_odBoxOk 7
      ⟨579, 611, 32, 30, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od7_60 :
    m7bbhb_02b_odBoxOk 7
      ⟨611, 643, 32, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od7_61 :
    m7bbhb_02b_odBoxOk 7
      ⟨643, 675, 32, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od7_62 :
    m7bbhb_02b_odBoxOk 7
      ⟨675, 707, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od7_63 :
    m7bbhb_02b_odBoxOk 7
      ⟨707, 739, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od7_64 :
    m7bbhb_02b_odBoxOk 7
      ⟨739, 771, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od7_65 :
    m7bbhb_02b_odBoxOk 7
      ⟨771, 803, 32, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od7_66 :
    m7bbhb_02b_odBoxOk 7
      ⟨803, 835, 32, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od7_67 :
    m7bbhb_02b_odBoxOk 7
      ⟨835, 867, 32, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od7_68 :
    m7bbhb_02b_odBoxOk 7
      ⟨867, 899, 32, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od7_69 :
    m7bbhb_02b_odBoxOk 7
      ⟨899, 931, 32, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od7_70 :
    m7bbhb_02b_odBoxOk 7
      ⟨931, 995, 32, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od7_71 :
    m7bbhb_02b_odBoxOk 7
      ⟨995, 1059, 32, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od7_72 :
    m7bbhb_02b_odBoxOk 7
      ⟨1059, 1123, 32, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od7_73 :
    m7bbhb_02b_odBoxOk 7
      ⟨1123, 1187, 32, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od7_74 :
    m7bbhb_02b_odBoxOk 7
      ⟨1187, 1251, 32, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od7_75 :
    m7bbhb_02b_odBoxOk 7
      ⟨1251, 1315, 32, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od7_76 :
    m7bbhb_02b_odBoxOk 7
      ⟨1315, 1379, 32, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od7_77 :
    m7bbhb_02b_odBoxOk 7
      ⟨1379, 1443, 32, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_od7_78 :
    m7bbhb_02b_odBoxOk 7
      ⟨1443, 1536, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m7bbhb_02b_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhb_02b_pPos m7bbhb_02b_pNeg m7bbhb_02b_pPosCol m7bbhb_02b_pNegCol
      4096 4108 11025 11040 8000 7
      48 1 8 1 m7bbhb_02b_od7_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od7_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_od7_78 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
