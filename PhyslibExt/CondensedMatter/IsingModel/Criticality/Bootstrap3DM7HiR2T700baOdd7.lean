/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DM7HiR2T700baCore

/-!
# Mixed Odd Chunk 7 for `[0.514625,0.515]x[1.37325,1.373875]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `m7hr2t7_00ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7hr2t7_00ba_od7_0 :
    m7hr2t7_00ba_odBoxOk 7
      ⟨64, 65, 8, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od7_1 :
    m7hr2t7_00ba_odBoxOk 7
      ⟨130, 131, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od7_2 :
    m7hr2t7_00ba_odBoxOk 7
      ⟨131, 132, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od7_3 :
    m7hr2t7_00ba_odBoxOk 7
      ⟨132, 133, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od7_4 :
    m7hr2t7_00ba_odBoxOk 7
      ⟨133, 134, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od7_5 :
    m7hr2t7_00ba_odBoxOk 7
      ⟨134, 135, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od7_6 :
    m7hr2t7_00ba_odBoxOk 7
      ⟨135, 136, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od7_7 :
    m7hr2t7_00ba_odBoxOk 7
      ⟨136, 137, 16, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od7_8 :
    m7hr2t7_00ba_odBoxOk 7
      ⟨274, 275, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od7_9 :
    m7hr2t7_00ba_odBoxOk 7
      ⟨275, 276, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od7_10 :
    m7hr2t7_00ba_odBoxOk 7
      ⟨276, 277, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od7_11 :
    m7hr2t7_00ba_odBoxOk 7
      ⟨277, 278, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od7_12 :
    m7hr2t7_00ba_odBoxOk 7
      ⟨278, 279, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od7_13 :
    m7hr2t7_00ba_odBoxOk 7
      ⟨279, 280, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od7_14 :
    m7hr2t7_00ba_odBoxOk 7
      ⟨280, 281, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od7_15 :
    m7hr2t7_00ba_odBoxOk 7
      ⟨562, 563, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od7_16 :
    m7hr2t7_00ba_odBoxOk 7
      ⟨563, 564, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od7_17 :
    m7hr2t7_00ba_odBoxOk 7
      ⟨564, 565, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od7_18 :
    m7hr2t7_00ba_odBoxOk 7
      ⟨565, 566, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od7_19 :
    m7hr2t7_00ba_odBoxOk 7
      ⟨566, 567, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od7_20 :
    m7hr2t7_00ba_odBoxOk 7
      ⟨567, 568, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od7_21 :
    m7hr2t7_00ba_odBoxOk 7
      ⟨568, 569, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od7_22 :
    m7hr2t7_00ba_odBoxOk 7
      ⟨569, 570, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od7_23 :
    m7hr2t7_00ba_odBoxOk 7
      ⟨570, 571, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od7_24 :
    m7hr2t7_00ba_odBoxOk 7
      ⟨571, 572, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od7_25 :
    m7hr2t7_00ba_odBoxOk 7
      ⟨286, 287, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od7_26 :
    m7hr2t7_00ba_odBoxOk 7
      ⟨287, 288, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od7_27 :
    m7hr2t7_00ba_odBoxOk 7
      ⟨288, 289, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od7_28 :
    m7hr2t7_00ba_odBoxOk 7
      ⟨289, 290, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od7_29 :
    m7hr2t7_00ba_odBoxOk 7
      ⟨145, 146, 16, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od7_30 :
    m7hr2t7_00ba_odBoxOk 7
      ⟨146, 147, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od7_31 :
    m7hr2t7_00ba_odBoxOk 7
      ⟨147, 148, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od7_32 :
    m7hr2t7_00ba_odBoxOk 7
      ⟨148, 149, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od7_33 :
    m7hr2t7_00ba_odBoxOk 7
      ⟨149, 150, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od7_34 :
    m7hr2t7_00ba_odBoxOk 7
      ⟨75, 76, 8, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od7_35 :
    m7hr2t7_00ba_odBoxOk 7
      ⟨76, 77, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od7_36 :
    m7hr2t7_00ba_odBoxOk 7
      ⟨77, 78, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od7_37 :
    m7hr2t7_00ba_odBoxOk 7
      ⟨78, 79, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od7_38 :
    m7hr2t7_00ba_odBoxOk 7
      ⟨79, 80, 8, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od7_39 :
    m7hr2t7_00ba_odBoxOk 7
      ⟨80, 81, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od7_40 :
    m7hr2t7_00ba_odBoxOk 7
      ⟨81, 83, 8, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od7_41 :
    m7hr2t7_00ba_odBoxOk 7
      ⟨83, 85, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od7_42 :
    m7hr2t7_00ba_odBoxOk 7
      ⟨85, 87, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od7_43 :
    m7hr2t7_00ba_odBoxOk 7
      ⟨87, 89, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od7_44 :
    m7hr2t7_00ba_odBoxOk 7
      ⟨89, 91, 8, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od7_45 :
    m7hr2t7_00ba_odBoxOk 7
      ⟨91, 93, 8, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od7_46 :
    m7hr2t7_00ba_odBoxOk 7
      ⟨93, 95, 8, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od7_47 :
    m7hr2t7_00ba_odBoxOk 7
      ⟨95, 99, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od7_48 :
    m7hr2t7_00ba_odBoxOk 7
      ⟨99, 103, 8, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od7_49 :
    m7hr2t7_00ba_odBoxOk 7
      ⟨103, 107, 8, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od7_50 :
    m7hr2t7_00ba_odBoxOk 7
      ⟨107, 111, 8, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od7_51 :
    m7hr2t7_00ba_odBoxOk 7
      ⟨111, 115, 8, 35, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od7_52 :
    m7hr2t7_00ba_odBoxOk 7
      ⟨115, 119, 8, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od7_53 :
    m7hr2t7_00ba_odBoxOk 7
      ⟨119, 123, 8, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od7_54 :
    m7hr2t7_00ba_odBoxOk 7
      ⟨123, 127, 8, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od7_55 :
    m7hr2t7_00ba_odBoxOk 7
      ⟨127, 131, 8, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od7_56 :
    m7hr2t7_00ba_odBoxOk 7
      ⟨131, 139, 8, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od7_57 :
    m7hr2t7_00ba_odBoxOk 7
      ⟨139, 147, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od7_58 :
    m7hr2t7_00ba_odBoxOk 7
      ⟨147, 155, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od7_59 :
    m7hr2t7_00ba_odBoxOk 7
      ⟨155, 163, 8, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od7_60 :
    m7hr2t7_00ba_odBoxOk 7
      ⟨163, 171, 8, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od7_61 :
    m7hr2t7_00ba_odBoxOk 7
      ⟨171, 179, 8, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od7_62 :
    m7hr2t7_00ba_odBoxOk 7
      ⟨179, 187, 8, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od7_63 :
    m7hr2t7_00ba_odBoxOk 7
      ⟨187, 195, 8, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od7_64 :
    m7hr2t7_00ba_odBoxOk 7
      ⟨195, 203, 8, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od7_65 :
    m7hr2t7_00ba_odBoxOk 7
      ⟨203, 211, 8, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od7_66 :
    m7hr2t7_00ba_odBoxOk 7
      ⟨211, 227, 8, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od7_67 :
    m7hr2t7_00ba_odBoxOk 7
      ⟨227, 243, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od7_68 :
    m7hr2t7_00ba_odBoxOk 7
      ⟨243, 259, 8, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od7_69 :
    m7hr2t7_00ba_odBoxOk 7
      ⟨259, 275, 8, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od7_70 :
    m7hr2t7_00ba_odBoxOk 7
      ⟨275, 291, 8, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od7_71 :
    m7hr2t7_00ba_odBoxOk 7
      ⟨291, 307, 8, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od7_72 :
    m7hr2t7_00ba_odBoxOk 7
      ⟨307, 323, 8, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od7_73 :
    m7hr2t7_00ba_odBoxOk 7
      ⟨323, 339, 8, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od7_74 :
    m7hr2t7_00ba_odBoxOk 7
      ⟨339, 355, 8, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t7_00ba_od7_75 :
    m7hr2t7_00ba_odBoxOk 7
      ⟨355, 384, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem m7hr2t7_00ba_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr2t7_00ba_pPos m7hr2t7_00ba_pNeg m7hr2t7_00ba_pPosCol m7hr2t7_00ba_pNegCol
      4117 4120 10986 10991 8000 7
      48 1 8 1 m7hr2t7_00ba_od7_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od7_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t7_00ba_od7_75 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
