/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A23bbaaCore

/-!
# Mixed Odd Chunk 4 for `[0.51425,0.514625]x[1.2275,1.22875]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `m7a_23bbaa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7a_23bbaa_od4_0 :
    m7a_23bbaa_odBoxOk 4
      ⟨80, 81, 16, 43, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od4_1 :
    m7a_23bbaa_odBoxOk 4
      ⟨81, 82, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od4_2 :
    m7a_23bbaa_odBoxOk 4
      ⟨82, 83, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od4_3 :
    m7a_23bbaa_odBoxOk 4
      ⟨83, 85, 16, 43, 12, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od4_4 :
    m7a_23bbaa_odBoxOk 4
      ⟨85, 86, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od4_5 :
    m7a_23bbaa_odBoxOk 4
      ⟨86, 87, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od4_6 :
    m7a_23bbaa_odBoxOk 4
      ⟨87, 88, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od4_7 :
    m7a_23bbaa_odBoxOk 4
      ⟨88, 89, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od4_8 :
    m7a_23bbaa_odBoxOk 4
      ⟨89, 90, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od4_9 :
    m7a_23bbaa_odBoxOk 4
      ⟨90, 91, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od4_10 :
    m7a_23bbaa_odBoxOk 4
      ⟨91, 92, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od4_11 :
    m7a_23bbaa_odBoxOk 4
      ⟨92, 93, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od4_12 :
    m7a_23bbaa_odBoxOk 4
      ⟨93, 94, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od4_13 :
    m7a_23bbaa_odBoxOk 4
      ⟨94, 95, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od4_14 :
    m7a_23bbaa_odBoxOk 4
      ⟨95, 96, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od4_15 :
    m7a_23bbaa_odBoxOk 4
      ⟨96, 97, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od4_16 :
    m7a_23bbaa_odBoxOk 4
      ⟨97, 98, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od4_17 :
    m7a_23bbaa_odBoxOk 4
      ⟨98, 99, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od4_18 :
    m7a_23bbaa_odBoxOk 4
      ⟨99, 100, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od4_19 :
    m7a_23bbaa_odBoxOk 4
      ⟨100, 101, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od4_20 :
    m7a_23bbaa_odBoxOk 4
      ⟨101, 102, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od4_21 :
    m7a_23bbaa_odBoxOk 4
      ⟨51, 52, 8, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od4_22 :
    m7a_23bbaa_odBoxOk 4
      ⟨52, 53, 8, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od4_23 :
    m7a_23bbaa_odBoxOk 4
      ⟨53, 54, 8, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od4_24 :
    m7a_23bbaa_odBoxOk 4
      ⟨54, 55, 8, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od4_25 :
    m7a_23bbaa_odBoxOk 4
      ⟨55, 56, 8, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od4_26 :
    m7a_23bbaa_odBoxOk 4
      ⟨56, 57, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od4_27 :
    m7a_23bbaa_odBoxOk 4
      ⟨57, 58, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od4_28 :
    m7a_23bbaa_odBoxOk 4
      ⟨58, 59, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od4_29 :
    m7a_23bbaa_odBoxOk 4
      ⟨59, 60, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od4_30 :
    m7a_23bbaa_odBoxOk 4
      ⟨30, 31, 4, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od4_31 :
    m7a_23bbaa_odBoxOk 4
      ⟨31, 32, 4, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od4_32 :
    m7a_23bbaa_odBoxOk 4
      ⟨32, 33, 4, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od4_33 :
    m7a_23bbaa_odBoxOk 4
      ⟨33, 34, 4, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od4_34 :
    m7a_23bbaa_odBoxOk 4
      ⟨34, 35, 4, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od4_35 :
    m7a_23bbaa_odBoxOk 4
      ⟨35, 36, 4, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od4_36 :
    m7a_23bbaa_odBoxOk 4
      ⟨36, 37, 4, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od4_37 :
    m7a_23bbaa_odBoxOk 4
      ⟨37, 38, 4, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od4_38 :
    m7a_23bbaa_odBoxOk 4
      ⟨38, 39, 4, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od4_39 :
    m7a_23bbaa_odBoxOk 4
      ⟨39, 40, 4, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od4_40 :
    m7a_23bbaa_odBoxOk 4
      ⟨40, 41, 4, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od4_41 :
    m7a_23bbaa_odBoxOk 4
      ⟨41, 42, 4, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od4_42 :
    m7a_23bbaa_odBoxOk 4
      ⟨42, 43, 4, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od4_43 :
    m7a_23bbaa_odBoxOk 4
      ⟨43, 44, 4, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od4_44 :
    m7a_23bbaa_odBoxOk 4
      ⟨22, 23, 2, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od4_45 :
    m7a_23bbaa_odBoxOk 4
      ⟨23, 24, 2, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od4_46 :
    m7a_23bbaa_odBoxOk 4
      ⟨24, 25, 2, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od4_47 :
    m7a_23bbaa_odBoxOk 4
      ⟨25, 26, 2, 36, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od4_48 :
    m7a_23bbaa_odBoxOk 4
      ⟨26, 27, 2, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od4_49 :
    m7a_23bbaa_odBoxOk 4
      ⟨27, 28, 2, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od4_50 :
    m7a_23bbaa_odBoxOk 4
      ⟨28, 29, 2, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od4_51 :
    m7a_23bbaa_odBoxOk 4
      ⟨29, 30, 2, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od4_52 :
    m7a_23bbaa_odBoxOk 4
      ⟨30, 31, 2, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od4_53 :
    m7a_23bbaa_odBoxOk 4
      ⟨31, 32, 2, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od4_54 :
    m7a_23bbaa_odBoxOk 4
      ⟨32, 33, 2, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od4_55 :
    m7a_23bbaa_odBoxOk 4
      ⟨33, 34, 2, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od4_56 :
    m7a_23bbaa_odBoxOk 4
      ⟨17, 18, 1, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od4_57 :
    m7a_23bbaa_odBoxOk 4
      ⟨18, 19, 1, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od4_58 :
    m7a_23bbaa_odBoxOk 4
      ⟨19, 20, 1, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od4_59 :
    m7a_23bbaa_odBoxOk 4
      ⟨20, 21, 1, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od4_60 :
    m7a_23bbaa_odBoxOk 4
      ⟨21, 22, 1, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od4_61 :
    m7a_23bbaa_odBoxOk 4
      ⟨22, 23, 1, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od4_62 :
    m7a_23bbaa_odBoxOk 4
      ⟨23, 24, 1, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od4_63 :
    m7a_23bbaa_odBoxOk 4
      ⟨24, 25, 1, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od4_64 :
    m7a_23bbaa_odBoxOk 4
      ⟨25, 26, 1, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od4_65 :
    m7a_23bbaa_odBoxOk 4
      ⟨26, 27, 1, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od4_66 :
    m7a_23bbaa_odBoxOk 4
      ⟨27, 28, 1, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od4_67 :
    m7a_23bbaa_odBoxOk 4
      ⟨28, 30, 1, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od4_68 :
    m7a_23bbaa_odBoxOk 4
      ⟨30, 32, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od4_69 :
    m7a_23bbaa_odBoxOk 4
      ⟨32, 34, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od4_70 :
    m7a_23bbaa_odBoxOk 4
      ⟨34, 36, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od4_71 :
    m7a_23bbaa_odBoxOk 4
      ⟨36, 38, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od4_72 :
    m7a_23bbaa_odBoxOk 4
      ⟨38, 40, 1, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od4_73 :
    m7a_23bbaa_odBoxOk 4
      ⟨40, 42, 1, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od4_74 :
    m7a_23bbaa_odBoxOk 4
      ⟨42, 44, 1, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od4_75 :
    m7a_23bbaa_odBoxOk 4
      ⟨44, 46, 1, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_23bbaa_od4_76 :
    m7a_23bbaa_odBoxOk 4
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7a_23bbaa_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_23bbaa_pPos m7a_23bbaa_pNeg m7a_23bbaa_pPosCol m7a_23bbaa_pNegCol
      4114 4117 9820 9830 8000 4
      48 1 5 1 m7a_23bbaa_od4_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_23bbaa_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_23bbaa_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_23bbaa_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_23bbaa_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_23bbaa_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_23bbaa_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_23bbaa_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_23bbaa_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_23bbaa_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_23bbaa_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_23bbaa_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_23bbaa_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_23bbaa_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_23bbaa_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_23bbaa_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_23bbaa_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_23bbaa_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_23bbaa_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_23bbaa_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_23bbaa_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_23bbaa_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_23bbaa_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_23bbaa_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_23bbaa_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_23bbaa_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_23bbaa_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_23bbaa_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_23bbaa_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_23bbaa_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_23bbaa_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_23bbaa_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_23bbaa_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_23bbaa_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_23bbaa_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_23bbaa_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_23bbaa_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_23bbaa_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_23bbaa_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_23bbaa_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_23bbaa_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_23bbaa_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_23bbaa_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_23bbaa_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_23bbaa_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_23bbaa_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_23bbaa_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_23bbaa_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_23bbaa_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_23bbaa_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_23bbaa_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_23bbaa_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_23bbaa_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_23bbaa_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_23bbaa_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_23bbaa_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_23bbaa_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_23bbaa_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_23bbaa_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_23bbaa_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_23bbaa_od4_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_23bbaa_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_23bbaa_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_23bbaa_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_23bbaa_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_23bbaa_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_23bbaa_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_23bbaa_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_23bbaa_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_23bbaa_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_23bbaa_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_23bbaa_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_23bbaa_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_23bbaa_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_23bbaa_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_23bbaa_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_23bbaa_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_23bbaa_od4_76 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
