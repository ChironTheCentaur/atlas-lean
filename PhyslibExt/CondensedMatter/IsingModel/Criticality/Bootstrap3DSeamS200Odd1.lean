/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS200Core

/-!
# Mixed Odd Chunk 1 for `[0.5145,0.515]x[1.3695,1.37075]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [1..1]` for `sms2_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem sms2_00_od1_0 :
    sms2_00_odBoxOk 1
      ⟨16, 17, 8, 46, 12, 4, true⟩ = true := by
  decide +kernel
private theorem sms2_00_od1_1 :
    sms2_00_odBoxOk 1
      ⟨17, 18, 8, 46, 11, 1, true⟩ = true := by
  decide +kernel
private theorem sms2_00_od1_2 :
    sms2_00_odBoxOk 1
      ⟨18, 19, 8, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem sms2_00_od1_3 :
    sms2_00_odBoxOk 1
      ⟨19, 20, 8, 46, 9, 1, true⟩ = true := by
  decide +kernel
private theorem sms2_00_od1_4 :
    sms2_00_odBoxOk 1
      ⟨40, 41, 16, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od1_5 :
    sms2_00_odBoxOk 1
      ⟨41, 42, 16, 46, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od1_6 :
    sms2_00_odBoxOk 1
      ⟨21, 22, 8, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od1_7 :
    sms2_00_odBoxOk 1
      ⟨22, 23, 8, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od1_8 :
    sms2_00_odBoxOk 1
      ⟨23, 24, 8, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od1_9 :
    sms2_00_odBoxOk 1
      ⟨24, 25, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od1_10 :
    sms2_00_odBoxOk 1
      ⟨25, 26, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od1_11 :
    sms2_00_odBoxOk 1
      ⟨26, 27, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od1_12 :
    sms2_00_odBoxOk 1
      ⟨27, 28, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od1_13 :
    sms2_00_odBoxOk 1
      ⟨28, 29, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od1_14 :
    sms2_00_odBoxOk 1
      ⟨29, 30, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od1_15 :
    sms2_00_odBoxOk 1
      ⟨30, 31, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od1_16 :
    sms2_00_odBoxOk 1
      ⟨31, 32, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od1_17 :
    sms2_00_odBoxOk 1
      ⟨32, 33, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od1_18 :
    sms2_00_odBoxOk 1
      ⟨33, 34, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od1_19 :
    sms2_00_odBoxOk 1
      ⟨34, 35, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od1_20 :
    sms2_00_odBoxOk 1
      ⟨35, 36, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od1_21 :
    sms2_00_odBoxOk 1
      ⟨36, 37, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od1_22 :
    sms2_00_odBoxOk 1
      ⟨37, 38, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od1_23 :
    sms2_00_odBoxOk 1
      ⟨38, 39, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od1_24 :
    sms2_00_odBoxOk 1
      ⟨39, 40, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od1_25 :
    sms2_00_odBoxOk 1
      ⟨40, 41, 8, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od1_26 :
    sms2_00_odBoxOk 1
      ⟨41, 42, 8, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od1_27 :
    sms2_00_odBoxOk 1
      ⟨42, 43, 8, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od1_28 :
    sms2_00_odBoxOk 1
      ⟨43, 44, 8, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od1_29 :
    sms2_00_odBoxOk 1
      ⟨44, 45, 8, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od1_30 :
    sms2_00_odBoxOk 1
      ⟨45, 46, 8, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od1_31 :
    sms2_00_odBoxOk 1
      ⟨23, 24, 4, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od1_32 :
    sms2_00_odBoxOk 1
      ⟨24, 25, 4, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od1_33 :
    sms2_00_odBoxOk 1
      ⟨25, 26, 4, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od1_34 :
    sms2_00_odBoxOk 1
      ⟨26, 27, 4, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od1_35 :
    sms2_00_odBoxOk 1
      ⟨27, 28, 4, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od1_36 :
    sms2_00_odBoxOk 1
      ⟨28, 29, 4, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od1_37 :
    sms2_00_odBoxOk 1
      ⟨29, 30, 4, 41, 6, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od1_38 :
    sms2_00_odBoxOk 1
      ⟨30, 31, 4, 41, 8, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od1_39 :
    sms2_00_odBoxOk 1
      ⟨31, 32, 4, 41, 7, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od1_40 :
    sms2_00_odBoxOk 1
      ⟨32, 33, 4, 40, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od1_41 :
    sms2_00_odBoxOk 1
      ⟨33, 34, 4, 40, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od1_42 :
    sms2_00_odBoxOk 1
      ⟨34, 35, 4, 40, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od1_43 :
    sms2_00_odBoxOk 1
      ⟨35, 36, 4, 40, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od1_44 :
    sms2_00_odBoxOk 1
      ⟨36, 37, 4, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od1_45 :
    sms2_00_odBoxOk 1
      ⟨37, 38, 4, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od1_46 :
    sms2_00_odBoxOk 1
      ⟨38, 39, 4, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od1_47 :
    sms2_00_odBoxOk 1
      ⟨39, 41, 4, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od1_48 :
    sms2_00_odBoxOk 1
      ⟨41, 43, 4, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od1_49 :
    sms2_00_odBoxOk 1
      ⟨43, 45, 4, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od1_50 :
    sms2_00_odBoxOk 1
      ⟨45, 47, 4, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od1_51 :
    sms2_00_odBoxOk 1
      ⟨47, 49, 4, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od1_52 :
    sms2_00_odBoxOk 1
      ⟨49, 51, 4, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od1_53 :
    sms2_00_odBoxOk 1
      ⟨51, 53, 4, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od1_54 :
    sms2_00_odBoxOk 1
      ⟨53, 55, 4, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od1_55 :
    sms2_00_odBoxOk 1
      ⟨55, 57, 4, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od1_56 :
    sms2_00_odBoxOk 1
      ⟨57, 59, 4, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od1_57 :
    sms2_00_odBoxOk 1
      ⟨59, 61, 4, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od1_58 :
    sms2_00_odBoxOk 1
      ⟨61, 63, 4, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od1_59 :
    sms2_00_odBoxOk 1
      ⟨63, 65, 4, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od1_60 :
    sms2_00_odBoxOk 1
      ⟨65, 67, 4, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od1_61 :
    sms2_00_odBoxOk 1
      ⟨67, 69, 4, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od1_62 :
    sms2_00_odBoxOk 1
      ⟨69, 71, 4, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od1_63 :
    sms2_00_odBoxOk 1
      ⟨71, 75, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od1_64 :
    sms2_00_odBoxOk 1
      ⟨75, 79, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od1_65 :
    sms2_00_odBoxOk 1
      ⟨79, 83, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od1_66 :
    sms2_00_odBoxOk 1
      ⟨83, 87, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od1_67 :
    sms2_00_odBoxOk 1
      ⟨87, 91, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od1_68 :
    sms2_00_odBoxOk 1
      ⟨91, 95, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od1_69 :
    sms2_00_odBoxOk 1
      ⟨95, 99, 4, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od1_70 :
    sms2_00_odBoxOk 1
      ⟨99, 103, 4, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od1_71 :
    sms2_00_odBoxOk 1
      ⟨103, 107, 4, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od1_72 :
    sms2_00_odBoxOk 1
      ⟨107, 111, 4, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od1_73 :
    sms2_00_odBoxOk 1
      ⟨111, 115, 4, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od1_74 :
    sms2_00_odBoxOk 1
      ⟨115, 119, 4, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od1_75 :
    sms2_00_odBoxOk 1
      ⟨119, 123, 4, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od1_76 :
    sms2_00_odBoxOk 1
      ⟨123, 131, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od1_77 :
    sms2_00_odBoxOk 1
      ⟨131, 139, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od1_78 :
    sms2_00_odBoxOk 1
      ⟨139, 147, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od1_79 :
    sms2_00_odBoxOk 1
      ⟨147, 155, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od1_80 :
    sms2_00_odBoxOk 1
      ⟨155, 163, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od1_81 :
    sms2_00_odBoxOk 1
      ⟨163, 171, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od1_82 :
    sms2_00_odBoxOk 1
      ⟨171, 179, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od1_83 :
    sms2_00_odBoxOk 1
      ⟨358, 371, 8, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od1_84 :
    sms2_00_odBoxOk 1
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem sms2_00_od1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_pPos sms2_00_pNeg sms2_00_pPosCol sms2_00_pNegCol
      2058 2060 5478 5483 4000 1
      48 1
      65 4 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_pPos sms2_00_pNeg sms2_00_pPosCol sms2_00_pNegCol
      2058 2060 5478 5483 4000 1
      48 1
      2 1 (sms2_00_od1_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od1_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od1_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od1_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od1_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od1_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od1_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od1_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od1_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od1_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od1_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od1_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od1_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od1_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od1_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od1_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od1_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od1_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od1_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od1_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od1_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od1_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od1_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od1_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od1_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od1_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od1_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od1_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od1_59 <|
  hr
private theorem sms2_00_od1_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_pPos sms2_00_pNeg sms2_00_pPosCol sms2_00_pNegCol
      2058 2060 5478 5483 4000 1
      48 1
      65 4 sms2_00_od1_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od1_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od1_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od1_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od1_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od1_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od1_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od1_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od1_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od1_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od1_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od1_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od1_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od1_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od1_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od1_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od1_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od1_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od1_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od1_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od1_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od1_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od1_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od1_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od1_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) sms2_00_od1_84 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem sms2_00_od1_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_pPos sms2_00_pNeg sms2_00_pPosCol sms2_00_pNegCol
      2058 2060 5478 5483 4000 1
      48 1
      2 1 sms2_00_od1_boxes = true :=
  sms2_00_od1_ok_s0 <|
  sms2_00_od1_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
