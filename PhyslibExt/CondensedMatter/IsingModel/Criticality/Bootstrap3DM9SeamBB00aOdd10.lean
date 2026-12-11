/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DM9SeamBB00aCore

/-!
# Mixed Odd Chunk 10 for `[0.516,0.5165]x[1.3725,1.3735]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [10..10]` for `m9sbb_00a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9sbb_00a_od10_0 :
    m9sbb_00a_odBoxOk 10
      ⟨88, 89, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od10_1 :
    m9sbb_00a_odBoxOk 10
      ⟨89, 90, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od10_2 :
    m9sbb_00a_odBoxOk 10
      ⟨90, 91, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od10_3 :
    m9sbb_00a_odBoxOk 10
      ⟨91, 92, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od10_4 :
    m9sbb_00a_odBoxOk 10
      ⟨92, 93, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od10_5 :
    m9sbb_00a_odBoxOk 10
      ⟨93, 94, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od10_6 :
    m9sbb_00a_odBoxOk 10
      ⟨94, 95, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od10_7 :
    m9sbb_00a_odBoxOk 10
      ⟨95, 96, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od10_8 :
    m9sbb_00a_odBoxOk 10
      ⟨96, 97, 8, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od10_9 :
    m9sbb_00a_odBoxOk 10
      ⟨97, 98, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od10_10 :
    m9sbb_00a_odBoxOk 10
      ⟨98, 99, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od10_11 :
    m9sbb_00a_odBoxOk 10
      ⟨99, 100, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od10_12 :
    m9sbb_00a_odBoxOk 10
      ⟨100, 101, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od10_13 :
    m9sbb_00a_odBoxOk 10
      ⟨101, 102, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od10_14 :
    m9sbb_00a_odBoxOk 10
      ⟨102, 103, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od10_15 :
    m9sbb_00a_odBoxOk 10
      ⟨103, 104, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od10_16 :
    m9sbb_00a_odBoxOk 10
      ⟨104, 105, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od10_17 :
    m9sbb_00a_odBoxOk 10
      ⟨105, 106, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od10_18 :
    m9sbb_00a_odBoxOk 10
      ⟨106, 107, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od10_19 :
    m9sbb_00a_odBoxOk 10
      ⟨107, 108, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od10_20 :
    m9sbb_00a_odBoxOk 10
      ⟨54, 55, 4, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od10_21 :
    m9sbb_00a_odBoxOk 10
      ⟨55, 56, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od10_22 :
    m9sbb_00a_odBoxOk 10
      ⟨56, 57, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od10_23 :
    m9sbb_00a_odBoxOk 10
      ⟨57, 58, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od10_24 :
    m9sbb_00a_odBoxOk 10
      ⟨58, 59, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od10_25 :
    m9sbb_00a_odBoxOk 10
      ⟨59, 60, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od10_26 :
    m9sbb_00a_odBoxOk 10
      ⟨60, 61, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od10_27 :
    m9sbb_00a_odBoxOk 10
      ⟨61, 62, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od10_28 :
    m9sbb_00a_odBoxOk 10
      ⟨62, 63, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od10_29 :
    m9sbb_00a_odBoxOk 10
      ⟨63, 64, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od10_30 :
    m9sbb_00a_odBoxOk 10
      ⟨64, 65, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od10_31 :
    m9sbb_00a_odBoxOk 10
      ⟨65, 66, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od10_32 :
    m9sbb_00a_odBoxOk 10
      ⟨66, 67, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od10_33 :
    m9sbb_00a_odBoxOk 10
      ⟨67, 68, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od10_34 :
    m9sbb_00a_odBoxOk 10
      ⟨68, 69, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od10_35 :
    m9sbb_00a_odBoxOk 10
      ⟨69, 70, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od10_36 :
    m9sbb_00a_odBoxOk 10
      ⟨35, 36, 2, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od10_37 :
    m9sbb_00a_odBoxOk 10
      ⟨36, 37, 2, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od10_38 :
    m9sbb_00a_odBoxOk 10
      ⟨37, 38, 2, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od10_39 :
    m9sbb_00a_odBoxOk 10
      ⟨38, 39, 2, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od10_40 :
    m9sbb_00a_odBoxOk 10
      ⟨39, 40, 2, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od10_41 :
    m9sbb_00a_odBoxOk 10
      ⟨40, 41, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od10_42 :
    m9sbb_00a_odBoxOk 10
      ⟨41, 42, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od10_43 :
    m9sbb_00a_odBoxOk 10
      ⟨42, 43, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od10_44 :
    m9sbb_00a_odBoxOk 10
      ⟨43, 44, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od10_45 :
    m9sbb_00a_odBoxOk 10
      ⟨44, 45, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od10_46 :
    m9sbb_00a_odBoxOk 10
      ⟨45, 46, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od10_47 :
    m9sbb_00a_odBoxOk 10
      ⟨46, 47, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od10_48 :
    m9sbb_00a_odBoxOk 10
      ⟨47, 48, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od10_49 :
    m9sbb_00a_odBoxOk 10
      ⟨48, 49, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od10_50 :
    m9sbb_00a_odBoxOk 10
      ⟨49, 50, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od10_51 :
    m9sbb_00a_odBoxOk 10
      ⟨50, 51, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od10_52 :
    m9sbb_00a_odBoxOk 10
      ⟨51, 52, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od10_53 :
    m9sbb_00a_odBoxOk 10
      ⟨52, 53, 2, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od10_54 :
    m9sbb_00a_odBoxOk 10
      ⟨53, 54, 2, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od10_55 :
    m9sbb_00a_odBoxOk 10
      ⟨27, 28, 1, 21, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od10_56 :
    m9sbb_00a_odBoxOk 10
      ⟨28, 29, 1, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od10_57 :
    m9sbb_00a_odBoxOk 10
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od10_58 :
    m9sbb_00a_odBoxOk 10
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od10_59 :
    m9sbb_00a_odBoxOk 10
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od10_60 :
    m9sbb_00a_odBoxOk 10
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od10_61 :
    m9sbb_00a_odBoxOk 10
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od10_62 :
    m9sbb_00a_odBoxOk 10
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od10_63 :
    m9sbb_00a_odBoxOk 10
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od10_64 :
    m9sbb_00a_odBoxOk 10
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od10_65 :
    m9sbb_00a_odBoxOk 10
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od10_66 :
    m9sbb_00a_odBoxOk 10
      ⟨38, 39, 1, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od10_67 :
    m9sbb_00a_odBoxOk 10
      ⟨39, 40, 1, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od10_68 :
    m9sbb_00a_odBoxOk 10
      ⟨40, 41, 1, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od10_69 :
    m9sbb_00a_odBoxOk 10
      ⟨41, 42, 1, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od10_70 :
    m9sbb_00a_odBoxOk 10
      ⟨42, 43, 1, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od10_71 :
    m9sbb_00a_odBoxOk 10
      ⟨43, 44, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od10_72 :
    m9sbb_00a_odBoxOk 10
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9sbb_00a_od10_73 :
    m9sbb_00a_odBoxOk 10
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9sbb_00a_od10_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sbb_00a_pPos m9sbb_00a_pNeg m9sbb_00a_pPosCol m9sbb_00a_pNegCol
      1032 1033 2745 2747 2000 10
      48 1 11 1 m9sbb_00a_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od10_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od10_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od10_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od10_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od10_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od10_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od10_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od10_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od10_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od10_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od10_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od10_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od10_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od10_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od10_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od10_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od10_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od10_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od10_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od10_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od10_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od10_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od10_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od10_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od10_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od10_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od10_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od10_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od10_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od10_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od10_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od10_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od10_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od10_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od10_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od10_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od10_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od10_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od10_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od10_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od10_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od10_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od10_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od10_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od10_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od10_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od10_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od10_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od10_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od10_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od10_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od10_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od10_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od10_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od10_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od10_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od10_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od10_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od10_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od10_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od10_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od10_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od10_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od10_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od10_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od10_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od10_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od10_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od10_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od10_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od10_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od10_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9sbb_00a_od10_73 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
