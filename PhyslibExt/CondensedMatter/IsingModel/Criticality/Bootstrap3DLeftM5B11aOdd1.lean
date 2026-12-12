/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B11aCore

/-!
# Mixed Odd Chunk 1 for `[0.509,0.5105]x[1.295,1.2975]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [1..1]` for `m5b_11a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5b_11a_od1_0 :
    m5b_11a_odBoxOk 1
      ⟨16, 17, 8, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_11a_od1_1 :
    m5b_11a_odBoxOk 1
      ⟨17, 18, 8, 46, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_11a_od1_2 :
    m5b_11a_odBoxOk 1
      ⟨18, 19, 8, 46, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_11a_od1_3 :
    m5b_11a_odBoxOk 1
      ⟨19, 20, 8, 46, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_11a_od1_4 :
    m5b_11a_odBoxOk 1
      ⟨20, 21, 8, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od1_5 :
    m5b_11a_odBoxOk 1
      ⟨21, 22, 8, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od1_6 :
    m5b_11a_odBoxOk 1
      ⟨22, 23, 8, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od1_7 :
    m5b_11a_odBoxOk 1
      ⟨23, 24, 8, 46, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od1_8 :
    m5b_11a_odBoxOk 1
      ⟨24, 25, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od1_9 :
    m5b_11a_odBoxOk 1
      ⟨25, 26, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od1_10 :
    m5b_11a_odBoxOk 1
      ⟨26, 27, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od1_11 :
    m5b_11a_odBoxOk 1
      ⟨27, 28, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od1_12 :
    m5b_11a_odBoxOk 1
      ⟨28, 29, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od1_13 :
    m5b_11a_odBoxOk 1
      ⟨29, 30, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od1_14 :
    m5b_11a_odBoxOk 1
      ⟨30, 31, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od1_15 :
    m5b_11a_odBoxOk 1
      ⟨31, 32, 8, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od1_16 :
    m5b_11a_odBoxOk 1
      ⟨32, 33, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od1_17 :
    m5b_11a_odBoxOk 1
      ⟨33, 34, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od1_18 :
    m5b_11a_odBoxOk 1
      ⟨34, 35, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od1_19 :
    m5b_11a_odBoxOk 1
      ⟨35, 36, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od1_20 :
    m5b_11a_odBoxOk 1
      ⟨36, 37, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od1_21 :
    m5b_11a_odBoxOk 1
      ⟨37, 38, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od1_22 :
    m5b_11a_odBoxOk 1
      ⟨38, 39, 8, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od1_23 :
    m5b_11a_odBoxOk 1
      ⟨39, 40, 8, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od1_24 :
    m5b_11a_odBoxOk 1
      ⟨40, 41, 8, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od1_25 :
    m5b_11a_odBoxOk 1
      ⟨41, 42, 8, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od1_26 :
    m5b_11a_odBoxOk 1
      ⟨42, 43, 8, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od1_27 :
    m5b_11a_odBoxOk 1
      ⟨43, 44, 8, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od1_28 :
    m5b_11a_odBoxOk 1
      ⟨44, 45, 8, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od1_29 :
    m5b_11a_odBoxOk 1
      ⟨45, 47, 8, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od1_30 :
    m5b_11a_odBoxOk 1
      ⟨47, 49, 8, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od1_31 :
    m5b_11a_odBoxOk 1
      ⟨49, 51, 8, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od1_32 :
    m5b_11a_odBoxOk 1
      ⟨51, 53, 8, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od1_33 :
    m5b_11a_odBoxOk 1
      ⟨53, 55, 8, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od1_34 :
    m5b_11a_odBoxOk 1
      ⟨55, 57, 8, 42, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od1_35 :
    m5b_11a_odBoxOk 1
      ⟨57, 59, 8, 41, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od1_36 :
    m5b_11a_odBoxOk 1
      ⟨59, 61, 8, 41, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od1_37 :
    m5b_11a_odBoxOk 1
      ⟨61, 63, 8, 41, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od1_38 :
    m5b_11a_odBoxOk 1
      ⟨63, 65, 8, 41, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od1_39 :
    m5b_11a_odBoxOk 1
      ⟨65, 67, 8, 40, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od1_40 :
    m5b_11a_odBoxOk 1
      ⟨67, 69, 8, 40, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od1_41 :
    m5b_11a_odBoxOk 1
      ⟨69, 71, 8, 40, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od1_42 :
    m5b_11a_odBoxOk 1
      ⟨71, 75, 8, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od1_43 :
    m5b_11a_odBoxOk 1
      ⟨75, 79, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od1_44 :
    m5b_11a_odBoxOk 1
      ⟨79, 83, 8, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od1_45 :
    m5b_11a_odBoxOk 1
      ⟨83, 87, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od1_46 :
    m5b_11a_odBoxOk 1
      ⟨87, 91, 8, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od1_47 :
    m5b_11a_odBoxOk 1
      ⟨91, 95, 8, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od1_48 :
    m5b_11a_odBoxOk 1
      ⟨95, 99, 8, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od1_49 :
    m5b_11a_odBoxOk 1
      ⟨99, 103, 8, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od1_50 :
    m5b_11a_odBoxOk 1
      ⟨103, 107, 8, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od1_51 :
    m5b_11a_odBoxOk 1
      ⟨107, 111, 8, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od1_52 :
    m5b_11a_odBoxOk 1
      ⟨111, 115, 8, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od1_53 :
    m5b_11a_odBoxOk 1
      ⟨115, 119, 8, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od1_54 :
    m5b_11a_odBoxOk 1
      ⟨119, 123, 8, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od1_55 :
    m5b_11a_odBoxOk 1
      ⟨123, 127, 8, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od1_56 :
    m5b_11a_odBoxOk 1
      ⟨127, 135, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od1_57 :
    m5b_11a_odBoxOk 1
      ⟨135, 143, 8, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od1_58 :
    m5b_11a_odBoxOk 1
      ⟨143, 151, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od1_59 :
    m5b_11a_odBoxOk 1
      ⟨151, 159, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od1_60 :
    m5b_11a_odBoxOk 1
      ⟨159, 167, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od1_61 :
    m5b_11a_odBoxOk 1
      ⟨167, 175, 8, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od1_62 :
    m5b_11a_odBoxOk 1
      ⟨175, 183, 8, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od1_63 :
    m5b_11a_odBoxOk 1
      ⟨183, 191, 8, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od1_64 :
    m5b_11a_odBoxOk 1
      ⟨191, 199, 8, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od1_65 :
    m5b_11a_odBoxOk 1
      ⟨199, 207, 8, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od1_66 :
    m5b_11a_odBoxOk 1
      ⟨207, 215, 8, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od1_67 :
    m5b_11a_odBoxOk 1
      ⟨215, 223, 8, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od1_68 :
    m5b_11a_odBoxOk 1
      ⟨223, 239, 8, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od1_69 :
    m5b_11a_odBoxOk 1
      ⟨239, 255, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od1_70 :
    m5b_11a_odBoxOk 1
      ⟨255, 271, 8, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od1_71 :
    m5b_11a_odBoxOk 1
      ⟨271, 287, 8, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od1_72 :
    m5b_11a_odBoxOk 1
      ⟨287, 303, 8, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od1_73 :
    m5b_11a_odBoxOk 1
      ⟨303, 319, 8, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od1_74 :
    m5b_11a_odBoxOk 1
      ⟨319, 335, 8, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od1_75 :
    m5b_11a_odBoxOk 1
      ⟨335, 351, 8, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od1_76 :
    m5b_11a_odBoxOk 1
      ⟨351, 367, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_11a_od1_77 :
    m5b_11a_odBoxOk 1
      ⟨367, 384, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m5b_11a_od1_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_11a_pPos m5b_11a_pNeg m5b_11a_pPosCol m5b_11a_pNegCol
      1018 1021 2590 2595 2000 1
      48 1 2 1 m5b_11a_od1_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od1_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od1_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od1_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od1_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od1_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od1_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od1_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od1_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od1_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od1_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od1_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od1_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od1_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od1_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od1_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od1_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od1_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od1_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od1_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od1_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od1_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od1_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od1_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od1_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od1_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od1_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od1_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od1_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od1_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od1_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od1_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od1_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od1_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od1_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od1_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od1_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od1_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od1_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od1_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od1_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od1_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od1_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od1_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od1_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od1_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_11a_od1_77 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
