/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiAb00baaCore

/-!
# Mixed Odd Chunk 7 for `[0.512,0.51275]x[1.366875,1.367813]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `m7bbhab_00baa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bbhab_00baa_od7_0 :
    m7bbhab_00baa_odBoxOk 7
      ⟨64, 65, 8, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od7_1 :
    m7bbhab_00baa_odBoxOk 7
      ⟨130, 131, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od7_2 :
    m7bbhab_00baa_odBoxOk 7
      ⟨131, 132, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od7_3 :
    m7bbhab_00baa_odBoxOk 7
      ⟨132, 133, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od7_4 :
    m7bbhab_00baa_odBoxOk 7
      ⟨133, 134, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od7_5 :
    m7bbhab_00baa_odBoxOk 7
      ⟨134, 135, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od7_6 :
    m7bbhab_00baa_odBoxOk 7
      ⟨135, 136, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od7_7 :
    m7bbhab_00baa_odBoxOk 7
      ⟨136, 137, 16, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od7_8 :
    m7bbhab_00baa_odBoxOk 7
      ⟨274, 275, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od7_9 :
    m7bbhab_00baa_odBoxOk 7
      ⟨275, 276, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od7_10 :
    m7bbhab_00baa_odBoxOk 7
      ⟨276, 277, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od7_11 :
    m7bbhab_00baa_odBoxOk 7
      ⟨277, 278, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od7_12 :
    m7bbhab_00baa_odBoxOk 7
      ⟨278, 279, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od7_13 :
    m7bbhab_00baa_odBoxOk 7
      ⟨279, 280, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od7_14 :
    m7bbhab_00baa_odBoxOk 7
      ⟨280, 281, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od7_15 :
    m7bbhab_00baa_odBoxOk 7
      ⟨281, 282, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od7_16 :
    m7bbhab_00baa_odBoxOk 7
      ⟨282, 283, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od7_17 :
    m7bbhab_00baa_odBoxOk 7
      ⟨283, 284, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od7_18 :
    m7bbhab_00baa_odBoxOk 7
      ⟨284, 285, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od7_19 :
    m7bbhab_00baa_odBoxOk 7
      ⟨285, 286, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od7_20 :
    m7bbhab_00baa_odBoxOk 7
      ⟨286, 287, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od7_21 :
    m7bbhab_00baa_odBoxOk 7
      ⟨287, 288, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od7_22 :
    m7bbhab_00baa_odBoxOk 7
      ⟨144, 145, 16, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od7_23 :
    m7bbhab_00baa_odBoxOk 7
      ⟨145, 146, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od7_24 :
    m7bbhab_00baa_odBoxOk 7
      ⟨146, 147, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od7_25 :
    m7bbhab_00baa_odBoxOk 7
      ⟨147, 148, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od7_26 :
    m7bbhab_00baa_odBoxOk 7
      ⟨148, 149, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od7_27 :
    m7bbhab_00baa_odBoxOk 7
      ⟨149, 150, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od7_28 :
    m7bbhab_00baa_odBoxOk 7
      ⟨75, 76, 8, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od7_29 :
    m7bbhab_00baa_odBoxOk 7
      ⟨76, 77, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od7_30 :
    m7bbhab_00baa_odBoxOk 7
      ⟨77, 78, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od7_31 :
    m7bbhab_00baa_odBoxOk 7
      ⟨78, 79, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od7_32 :
    m7bbhab_00baa_odBoxOk 7
      ⟨79, 80, 8, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od7_33 :
    m7bbhab_00baa_odBoxOk 7
      ⟨80, 81, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od7_34 :
    m7bbhab_00baa_odBoxOk 7
      ⟨81, 83, 8, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od7_35 :
    m7bbhab_00baa_odBoxOk 7
      ⟨83, 85, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od7_36 :
    m7bbhab_00baa_odBoxOk 7
      ⟨85, 87, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od7_37 :
    m7bbhab_00baa_odBoxOk 7
      ⟨87, 89, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od7_38 :
    m7bbhab_00baa_odBoxOk 7
      ⟨89, 91, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od7_39 :
    m7bbhab_00baa_odBoxOk 7
      ⟨91, 93, 8, 37, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od7_40 :
    m7bbhab_00baa_odBoxOk 7
      ⟨93, 95, 8, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od7_41 :
    m7bbhab_00baa_odBoxOk 7
      ⟨95, 99, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od7_42 :
    m7bbhab_00baa_odBoxOk 7
      ⟨99, 103, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od7_43 :
    m7bbhab_00baa_odBoxOk 7
      ⟨103, 107, 8, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od7_44 :
    m7bbhab_00baa_odBoxOk 7
      ⟨107, 111, 8, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od7_45 :
    m7bbhab_00baa_odBoxOk 7
      ⟨111, 115, 8, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od7_46 :
    m7bbhab_00baa_odBoxOk 7
      ⟨115, 119, 8, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od7_47 :
    m7bbhab_00baa_odBoxOk 7
      ⟨119, 123, 8, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od7_48 :
    m7bbhab_00baa_odBoxOk 7
      ⟨123, 127, 8, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od7_49 :
    m7bbhab_00baa_odBoxOk 7
      ⟨127, 131, 8, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od7_50 :
    m7bbhab_00baa_odBoxOk 7
      ⟨131, 139, 8, 32, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od7_51 :
    m7bbhab_00baa_odBoxOk 7
      ⟨139, 147, 8, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od7_52 :
    m7bbhab_00baa_odBoxOk 7
      ⟨147, 155, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od7_53 :
    m7bbhab_00baa_odBoxOk 7
      ⟨155, 163, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od7_54 :
    m7bbhab_00baa_odBoxOk 7
      ⟨163, 171, 8, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od7_55 :
    m7bbhab_00baa_odBoxOk 7
      ⟨171, 179, 8, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od7_56 :
    m7bbhab_00baa_odBoxOk 7
      ⟨179, 187, 8, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od7_57 :
    m7bbhab_00baa_odBoxOk 7
      ⟨187, 195, 8, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od7_58 :
    m7bbhab_00baa_odBoxOk 7
      ⟨195, 203, 8, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od7_59 :
    m7bbhab_00baa_odBoxOk 7
      ⟨203, 211, 8, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od7_60 :
    m7bbhab_00baa_odBoxOk 7
      ⟨211, 227, 8, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od7_61 :
    m7bbhab_00baa_odBoxOk 7
      ⟨227, 243, 8, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od7_62 :
    m7bbhab_00baa_odBoxOk 7
      ⟨243, 259, 8, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od7_63 :
    m7bbhab_00baa_odBoxOk 7
      ⟨259, 275, 8, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od7_64 :
    m7bbhab_00baa_odBoxOk 7
      ⟨275, 291, 8, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od7_65 :
    m7bbhab_00baa_odBoxOk 7
      ⟨291, 307, 8, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od7_66 :
    m7bbhab_00baa_odBoxOk 7
      ⟨307, 323, 8, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od7_67 :
    m7bbhab_00baa_odBoxOk 7
      ⟨323, 339, 8, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od7_68 :
    m7bbhab_00baa_odBoxOk 7
      ⟨339, 355, 8, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od7_69 :
    m7bbhab_00baa_odBoxOk 7
      ⟨355, 384, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem m7bbhab_00baa_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhab_00baa_pPos m7bbhab_00baa_pNeg m7bbhab_00baa_pPosCol m7bbhab_00baa_pNegCol
      8192 8204 21870 21885 16000 7
      48 1 8 1 m7bbhab_00baa_od7_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od7_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od7_69 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
