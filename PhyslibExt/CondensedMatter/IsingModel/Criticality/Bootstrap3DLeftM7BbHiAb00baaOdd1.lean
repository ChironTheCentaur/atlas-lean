/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiAb00baaCore

/-!
# Mixed Odd Chunk 1 for `[0.512,0.51275]x[1.366875,1.367813]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [1..1]` for `m7bbhab_00baa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bbhab_00baa_od1_0 :
    m7bbhab_00baa_odBoxOk 1
      ⟨32, 33, 16, 46, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od1_1 :
    m7bbhab_00baa_odBoxOk 1
      ⟨33, 35, 16, 46, 13, 4, true⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od1_2 :
    m7bbhab_00baa_odBoxOk 1
      ⟨35, 37, 16, 46, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od1_3 :
    m7bbhab_00baa_odBoxOk 1
      ⟨37, 39, 16, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od1_4 :
    m7bbhab_00baa_odBoxOk 1
      ⟨39, 41, 16, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od1_5 :
    m7bbhab_00baa_odBoxOk 1
      ⟨41, 42, 16, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od1_6 :
    m7bbhab_00baa_odBoxOk 1
      ⟨42, 43, 16, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od1_7 :
    m7bbhab_00baa_odBoxOk 1
      ⟨43, 44, 16, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od1_8 :
    m7bbhab_00baa_odBoxOk 1
      ⟨22, 23, 8, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od1_9 :
    m7bbhab_00baa_odBoxOk 1
      ⟨23, 24, 8, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od1_10 :
    m7bbhab_00baa_odBoxOk 1
      ⟨24, 25, 8, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od1_11 :
    m7bbhab_00baa_odBoxOk 1
      ⟨25, 26, 8, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od1_12 :
    m7bbhab_00baa_odBoxOk 1
      ⟨26, 27, 8, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od1_13 :
    m7bbhab_00baa_odBoxOk 1
      ⟨27, 28, 8, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od1_14 :
    m7bbhab_00baa_odBoxOk 1
      ⟨28, 29, 8, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od1_15 :
    m7bbhab_00baa_odBoxOk 1
      ⟨29, 30, 8, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od1_16 :
    m7bbhab_00baa_odBoxOk 1
      ⟨30, 31, 8, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od1_17 :
    m7bbhab_00baa_odBoxOk 1
      ⟨31, 32, 8, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od1_18 :
    m7bbhab_00baa_odBoxOk 1
      ⟨32, 33, 8, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od1_19 :
    m7bbhab_00baa_odBoxOk 1
      ⟨33, 34, 8, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od1_20 :
    m7bbhab_00baa_odBoxOk 1
      ⟨34, 35, 8, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od1_21 :
    m7bbhab_00baa_odBoxOk 1
      ⟨35, 36, 8, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od1_22 :
    m7bbhab_00baa_odBoxOk 1
      ⟨36, 37, 8, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od1_23 :
    m7bbhab_00baa_odBoxOk 1
      ⟨37, 38, 8, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od1_24 :
    m7bbhab_00baa_odBoxOk 1
      ⟨38, 39, 8, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od1_25 :
    m7bbhab_00baa_odBoxOk 1
      ⟨39, 40, 8, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od1_26 :
    m7bbhab_00baa_odBoxOk 1
      ⟨40, 41, 8, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od1_27 :
    m7bbhab_00baa_odBoxOk 1
      ⟨41, 42, 8, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od1_28 :
    m7bbhab_00baa_odBoxOk 1
      ⟨42, 43, 8, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od1_29 :
    m7bbhab_00baa_odBoxOk 1
      ⟨43, 44, 8, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od1_30 :
    m7bbhab_00baa_odBoxOk 1
      ⟨44, 45, 8, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od1_31 :
    m7bbhab_00baa_odBoxOk 1
      ⟨45, 46, 8, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od1_32 :
    m7bbhab_00baa_odBoxOk 1
      ⟨46, 47, 8, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od1_33 :
    m7bbhab_00baa_odBoxOk 1
      ⟨47, 49, 8, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od1_34 :
    m7bbhab_00baa_odBoxOk 1
      ⟨49, 51, 8, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od1_35 :
    m7bbhab_00baa_odBoxOk 1
      ⟨51, 53, 8, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od1_36 :
    m7bbhab_00baa_odBoxOk 1
      ⟨53, 55, 8, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od1_37 :
    m7bbhab_00baa_odBoxOk 1
      ⟨55, 57, 8, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od1_38 :
    m7bbhab_00baa_odBoxOk 1
      ⟨57, 59, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od1_39 :
    m7bbhab_00baa_odBoxOk 1
      ⟨59, 61, 8, 41, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od1_40 :
    m7bbhab_00baa_odBoxOk 1
      ⟨61, 63, 8, 41, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od1_41 :
    m7bbhab_00baa_odBoxOk 1
      ⟨63, 65, 8, 41, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od1_42 :
    m7bbhab_00baa_odBoxOk 1
      ⟨65, 67, 8, 40, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od1_43 :
    m7bbhab_00baa_odBoxOk 1
      ⟨67, 69, 8, 40, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od1_44 :
    m7bbhab_00baa_odBoxOk 1
      ⟨69, 71, 8, 40, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od1_45 :
    m7bbhab_00baa_odBoxOk 1
      ⟨71, 75, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od1_46 :
    m7bbhab_00baa_odBoxOk 1
      ⟨75, 79, 8, 39, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od1_47 :
    m7bbhab_00baa_odBoxOk 1
      ⟨79, 83, 8, 39, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od1_48 :
    m7bbhab_00baa_odBoxOk 1
      ⟨83, 87, 8, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od1_49 :
    m7bbhab_00baa_odBoxOk 1
      ⟨87, 91, 8, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od1_50 :
    m7bbhab_00baa_odBoxOk 1
      ⟨91, 95, 8, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od1_51 :
    m7bbhab_00baa_odBoxOk 1
      ⟨95, 99, 8, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od1_52 :
    m7bbhab_00baa_odBoxOk 1
      ⟨99, 103, 8, 36, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od1_53 :
    m7bbhab_00baa_odBoxOk 1
      ⟨103, 107, 8, 36, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od1_54 :
    m7bbhab_00baa_odBoxOk 1
      ⟨107, 111, 8, 35, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od1_55 :
    m7bbhab_00baa_odBoxOk 1
      ⟨111, 115, 8, 35, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od1_56 :
    m7bbhab_00baa_odBoxOk 1
      ⟨115, 123, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od1_57 :
    m7bbhab_00baa_odBoxOk 1
      ⟨123, 131, 8, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od1_58 :
    m7bbhab_00baa_odBoxOk 1
      ⟨131, 139, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od1_59 :
    m7bbhab_00baa_odBoxOk 1
      ⟨139, 147, 8, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od1_60 :
    m7bbhab_00baa_odBoxOk 1
      ⟨147, 155, 8, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od1_61 :
    m7bbhab_00baa_odBoxOk 1
      ⟨155, 163, 8, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od1_62 :
    m7bbhab_00baa_odBoxOk 1
      ⟨163, 171, 8, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od1_63 :
    m7bbhab_00baa_odBoxOk 1
      ⟨171, 179, 8, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od1_64 :
    m7bbhab_00baa_odBoxOk 1
      ⟨179, 187, 8, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od1_65 :
    m7bbhab_00baa_odBoxOk 1
      ⟨187, 195, 8, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od1_66 :
    m7bbhab_00baa_odBoxOk 1
      ⟨195, 203, 8, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od1_67 :
    m7bbhab_00baa_odBoxOk 1
      ⟨203, 219, 8, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od1_68 :
    m7bbhab_00baa_odBoxOk 1
      ⟨219, 235, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od1_69 :
    m7bbhab_00baa_odBoxOk 1
      ⟨235, 251, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od1_70 :
    m7bbhab_00baa_odBoxOk 1
      ⟨251, 267, 8, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od1_71 :
    m7bbhab_00baa_odBoxOk 1
      ⟨267, 283, 8, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od1_72 :
    m7bbhab_00baa_odBoxOk 1
      ⟨283, 299, 8, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od1_73 :
    m7bbhab_00baa_odBoxOk 1
      ⟨299, 315, 8, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od1_74 :
    m7bbhab_00baa_odBoxOk 1
      ⟨315, 331, 8, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od1_75 :
    m7bbhab_00baa_odBoxOk 1
      ⟨331, 347, 8, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od1_76 :
    m7bbhab_00baa_odBoxOk 1
      ⟨347, 363, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od1_77 :
    m7bbhab_00baa_odBoxOk 1
      ⟨363, 384, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m7bbhab_00baa_od1_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhab_00baa_pPos m7bbhab_00baa_pNeg m7bbhab_00baa_pPosCol m7bbhab_00baa_pNegCol
      8192 8204 21870 21885 16000 1
      48 1 2 1 m7bbhab_00baa_od1_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od1_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od1_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od1_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od1_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od1_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od1_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od1_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od1_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od1_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od1_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od1_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od1_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od1_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od1_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od1_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od1_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od1_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od1_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od1_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od1_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od1_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od1_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od1_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od1_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od1_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od1_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od1_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od1_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od1_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od1_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od1_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od1_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od1_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od1_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od1_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od1_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od1_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od1_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od1_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od1_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od1_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od1_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od1_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od1_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od1_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od1_77 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
