/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9AAB05babCore

/-!
# Mixed Odd Chunk 9 for `[0.51675,0.517]x[1.367813,1.368594]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..9]` for `m9aab_05bab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9aab_05bab_od9_0 :
    m9aab_05bab_odBoxOk 9
      ⟨160, 161, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od9_1 :
    m9aab_05bab_odBoxOk 9
      ⟨161, 162, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od9_2 :
    m9aab_05bab_odBoxOk 9
      ⟨162, 163, 16, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od9_3 :
    m9aab_05bab_odBoxOk 9
      ⟨326, 327, 32, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od9_4 :
    m9aab_05bab_odBoxOk 9
      ⟨327, 328, 32, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od9_5 :
    m9aab_05bab_odBoxOk 9
      ⟨328, 329, 32, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od9_6 :
    m9aab_05bab_odBoxOk 9
      ⟨329, 330, 32, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od9_7 :
    m9aab_05bab_odBoxOk 9
      ⟨330, 331, 32, 38, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od9_8 :
    m9aab_05bab_odBoxOk 9
      ⟨662, 663, 64, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od9_9 :
    m9aab_05bab_odBoxOk 9
      ⟨663, 664, 64, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od9_10 :
    m9aab_05bab_odBoxOk 9
      ⟨664, 665, 64, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od9_11 :
    m9aab_05bab_odBoxOk 9
      ⟨665, 666, 64, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od9_12 :
    m9aab_05bab_odBoxOk 9
      ⟨666, 667, 64, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od9_13 :
    m9aab_05bab_odBoxOk 9
      ⟨667, 668, 64, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od9_14 :
    m9aab_05bab_odBoxOk 9
      ⟨668, 669, 64, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od9_15 :
    m9aab_05bab_odBoxOk 9
      ⟨669, 670, 64, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od9_16 :
    m9aab_05bab_odBoxOk 9
      ⟨335, 336, 32, 38, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od9_17 :
    m9aab_05bab_odBoxOk 9
      ⟨336, 337, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od9_18 :
    m9aab_05bab_odBoxOk 9
      ⟨337, 338, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od9_19 :
    m9aab_05bab_odBoxOk 9
      ⟨338, 339, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od9_20 :
    m9aab_05bab_odBoxOk 9
      ⟨339, 340, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od9_21 :
    m9aab_05bab_odBoxOk 9
      ⟨170, 171, 16, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od9_22 :
    m9aab_05bab_odBoxOk 9
      ⟨171, 172, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od9_23 :
    m9aab_05bab_odBoxOk 9
      ⟨172, 173, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od9_24 :
    m9aab_05bab_odBoxOk 9
      ⟨173, 174, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od9_25 :
    m9aab_05bab_odBoxOk 9
      ⟨174, 175, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od9_26 :
    m9aab_05bab_odBoxOk 9
      ⟨175, 176, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od9_27 :
    m9aab_05bab_odBoxOk 9
      ⟨88, 89, 8, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od9_28 :
    m9aab_05bab_odBoxOk 9
      ⟨89, 90, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od9_29 :
    m9aab_05bab_odBoxOk 9
      ⟨90, 91, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od9_30 :
    m9aab_05bab_odBoxOk 9
      ⟨91, 92, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od9_31 :
    m9aab_05bab_odBoxOk 9
      ⟨92, 93, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od9_32 :
    m9aab_05bab_odBoxOk 9
      ⟨93, 94, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od9_33 :
    m9aab_05bab_odBoxOk 9
      ⟨94, 95, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od9_34 :
    m9aab_05bab_odBoxOk 9
      ⟨95, 96, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od9_35 :
    m9aab_05bab_odBoxOk 9
      ⟨48, 49, 4, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od9_36 :
    m9aab_05bab_odBoxOk 9
      ⟨49, 50, 4, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od9_37 :
    m9aab_05bab_odBoxOk 9
      ⟨50, 51, 4, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od9_38 :
    m9aab_05bab_odBoxOk 9
      ⟨51, 52, 4, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od9_39 :
    m9aab_05bab_odBoxOk 9
      ⟨52, 53, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od9_40 :
    m9aab_05bab_odBoxOk 9
      ⟨53, 54, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od9_41 :
    m9aab_05bab_odBoxOk 9
      ⟨54, 55, 4, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od9_42 :
    m9aab_05bab_odBoxOk 9
      ⟨55, 56, 4, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od9_43 :
    m9aab_05bab_odBoxOk 9
      ⟨56, 57, 4, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od9_44 :
    m9aab_05bab_odBoxOk 9
      ⟨57, 58, 4, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od9_45 :
    m9aab_05bab_odBoxOk 9
      ⟨58, 59, 4, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od9_46 :
    m9aab_05bab_odBoxOk 9
      ⟨59, 61, 4, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od9_47 :
    m9aab_05bab_odBoxOk 9
      ⟨61, 63, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od9_48 :
    m9aab_05bab_odBoxOk 9
      ⟨63, 65, 4, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od9_49 :
    m9aab_05bab_odBoxOk 9
      ⟨65, 67, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od9_50 :
    m9aab_05bab_odBoxOk 9
      ⟨67, 69, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od9_51 :
    m9aab_05bab_odBoxOk 9
      ⟨69, 71, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od9_52 :
    m9aab_05bab_odBoxOk 9
      ⟨71, 73, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od9_53 :
    m9aab_05bab_odBoxOk 9
      ⟨73, 75, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od9_54 :
    m9aab_05bab_odBoxOk 9
      ⟨75, 77, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od9_55 :
    m9aab_05bab_odBoxOk 9
      ⟨77, 79, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od9_56 :
    m9aab_05bab_odBoxOk 9
      ⟨79, 81, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od9_57 :
    m9aab_05bab_odBoxOk 9
      ⟨81, 83, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od9_58 :
    m9aab_05bab_odBoxOk 9
      ⟨83, 85, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od9_59 :
    m9aab_05bab_odBoxOk 9
      ⟨85, 87, 4, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od9_60 :
    m9aab_05bab_odBoxOk 9
      ⟨87, 91, 4, 27, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od9_61 :
    m9aab_05bab_odBoxOk 9
      ⟨91, 95, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od9_62 :
    m9aab_05bab_odBoxOk 9
      ⟨95, 99, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od9_63 :
    m9aab_05bab_odBoxOk 9
      ⟨99, 103, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od9_64 :
    m9aab_05bab_odBoxOk 9
      ⟨103, 107, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od9_65 :
    m9aab_05bab_odBoxOk 9
      ⟨107, 111, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od9_66 :
    m9aab_05bab_odBoxOk 9
      ⟨111, 115, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od9_67 :
    m9aab_05bab_odBoxOk 9
      ⟨115, 119, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od9_68 :
    m9aab_05bab_odBoxOk 9
      ⟨119, 123, 4, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od9_69 :
    m9aab_05bab_odBoxOk 9
      ⟨123, 127, 4, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od9_70 :
    m9aab_05bab_odBoxOk 9
      ⟨127, 131, 4, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od9_71 :
    m9aab_05bab_odBoxOk 9
      ⟨131, 139, 4, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od9_72 :
    m9aab_05bab_odBoxOk 9
      ⟨139, 147, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od9_73 :
    m9aab_05bab_odBoxOk 9
      ⟨147, 155, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od9_74 :
    m9aab_05bab_odBoxOk 9
      ⟨155, 163, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od9_75 :
    m9aab_05bab_odBoxOk 9
      ⟨163, 171, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od9_76 :
    m9aab_05bab_odBoxOk 9
      ⟨171, 179, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aab_05bab_od9_77 :
    m9aab_05bab_odBoxOk 9
      ⟨179, 192, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem m9aab_05bab_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aab_05bab_pPos m9aab_05bab_pNeg m9aab_05bab_pPosCol m9aab_05bab_pNegCol
      16536 16544 43770 43795 32000 9
      48 1 10 1 m9aab_05bab_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od9_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od9_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od9_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od9_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od9_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od9_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od9_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od9_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od9_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od9_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od9_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od9_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od9_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od9_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od9_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od9_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od9_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od9_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od9_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od9_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od9_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od9_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od9_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od9_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od9_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od9_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od9_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od9_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aab_05bab_od9_77 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
