/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B15bbabaCore

/-!
# Mixed Odd Chunk 10 for `[0.515,0.51525]x[1.359375,1.36]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [10..10]` for `m8b_15bbaba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8b_15bbaba_od10_0 :
    m8b_15bbaba_odBoxOk 10
      ⟨88, 89, 8, 37, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od10_1 :
    m8b_15bbaba_odBoxOk 10
      ⟨89, 90, 8, 37, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od10_2 :
    m8b_15bbaba_odBoxOk 10
      ⟨90, 91, 8, 37, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od10_3 :
    m8b_15bbaba_odBoxOk 10
      ⟨91, 92, 8, 37, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od10_4 :
    m8b_15bbaba_odBoxOk 10
      ⟨92, 93, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od10_5 :
    m8b_15bbaba_odBoxOk 10
      ⟨93, 94, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od10_6 :
    m8b_15bbaba_odBoxOk 10
      ⟨94, 95, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od10_7 :
    m8b_15bbaba_odBoxOk 10
      ⟨95, 96, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od10_8 :
    m8b_15bbaba_odBoxOk 10
      ⟨96, 97, 8, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od10_9 :
    m8b_15bbaba_odBoxOk 10
      ⟨97, 98, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od10_10 :
    m8b_15bbaba_odBoxOk 10
      ⟨98, 99, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od10_11 :
    m8b_15bbaba_odBoxOk 10
      ⟨99, 100, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od10_12 :
    m8b_15bbaba_odBoxOk 10
      ⟨100, 101, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od10_13 :
    m8b_15bbaba_odBoxOk 10
      ⟨101, 102, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od10_14 :
    m8b_15bbaba_odBoxOk 10
      ⟨102, 103, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od10_15 :
    m8b_15bbaba_odBoxOk 10
      ⟨103, 104, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od10_16 :
    m8b_15bbaba_odBoxOk 10
      ⟨104, 105, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od10_17 :
    m8b_15bbaba_odBoxOk 10
      ⟨105, 106, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od10_18 :
    m8b_15bbaba_odBoxOk 10
      ⟨106, 107, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od10_19 :
    m8b_15bbaba_odBoxOk 10
      ⟨107, 108, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od10_20 :
    m8b_15bbaba_odBoxOk 10
      ⟨108, 109, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od10_21 :
    m8b_15bbaba_odBoxOk 10
      ⟨109, 110, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od10_22 :
    m8b_15bbaba_odBoxOk 10
      ⟨55, 56, 4, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od10_23 :
    m8b_15bbaba_odBoxOk 10
      ⟨56, 57, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od10_24 :
    m8b_15bbaba_odBoxOk 10
      ⟨57, 58, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od10_25 :
    m8b_15bbaba_odBoxOk 10
      ⟨58, 59, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od10_26 :
    m8b_15bbaba_odBoxOk 10
      ⟨59, 60, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od10_27 :
    m8b_15bbaba_odBoxOk 10
      ⟨60, 61, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od10_28 :
    m8b_15bbaba_odBoxOk 10
      ⟨61, 62, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od10_29 :
    m8b_15bbaba_odBoxOk 10
      ⟨62, 63, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od10_30 :
    m8b_15bbaba_odBoxOk 10
      ⟨63, 64, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od10_31 :
    m8b_15bbaba_odBoxOk 10
      ⟨64, 65, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od10_32 :
    m8b_15bbaba_odBoxOk 10
      ⟨65, 66, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od10_33 :
    m8b_15bbaba_odBoxOk 10
      ⟨66, 67, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od10_34 :
    m8b_15bbaba_odBoxOk 10
      ⟨67, 68, 4, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od10_35 :
    m8b_15bbaba_odBoxOk 10
      ⟨68, 69, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od10_36 :
    m8b_15bbaba_odBoxOk 10
      ⟨69, 70, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od10_37 :
    m8b_15bbaba_odBoxOk 10
      ⟨70, 71, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od10_38 :
    m8b_15bbaba_odBoxOk 10
      ⟨71, 72, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od10_39 :
    m8b_15bbaba_odBoxOk 10
      ⟨72, 73, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od10_40 :
    m8b_15bbaba_odBoxOk 10
      ⟨73, 74, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od10_41 :
    m8b_15bbaba_odBoxOk 10
      ⟨74, 75, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od10_42 :
    m8b_15bbaba_odBoxOk 10
      ⟨75, 76, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od10_43 :
    m8b_15bbaba_odBoxOk 10
      ⟨76, 77, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od10_44 :
    m8b_15bbaba_odBoxOk 10
      ⟨77, 78, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od10_45 :
    m8b_15bbaba_odBoxOk 10
      ⟨78, 79, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od10_46 :
    m8b_15bbaba_odBoxOk 10
      ⟨79, 80, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od10_47 :
    m8b_15bbaba_odBoxOk 10
      ⟨40, 41, 2, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od10_48 :
    m8b_15bbaba_odBoxOk 10
      ⟨41, 42, 2, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od10_49 :
    m8b_15bbaba_odBoxOk 10
      ⟨42, 43, 2, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od10_50 :
    m8b_15bbaba_odBoxOk 10
      ⟨43, 44, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od10_51 :
    m8b_15bbaba_odBoxOk 10
      ⟨44, 45, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od10_52 :
    m8b_15bbaba_odBoxOk 10
      ⟨45, 46, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od10_53 :
    m8b_15bbaba_odBoxOk 10
      ⟨46, 47, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od10_54 :
    m8b_15bbaba_odBoxOk 10
      ⟨47, 48, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od10_55 :
    m8b_15bbaba_odBoxOk 10
      ⟨48, 49, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od10_56 :
    m8b_15bbaba_odBoxOk 10
      ⟨49, 50, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od10_57 :
    m8b_15bbaba_odBoxOk 10
      ⟨50, 51, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od10_58 :
    m8b_15bbaba_odBoxOk 10
      ⟨51, 52, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od10_59 :
    m8b_15bbaba_odBoxOk 10
      ⟨52, 53, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od10_60 :
    m8b_15bbaba_odBoxOk 10
      ⟨53, 54, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od10_61 :
    m8b_15bbaba_odBoxOk 10
      ⟨54, 55, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od10_62 :
    m8b_15bbaba_odBoxOk 10
      ⟨55, 56, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od10_63 :
    m8b_15bbaba_odBoxOk 10
      ⟨56, 57, 2, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od10_64 :
    m8b_15bbaba_odBoxOk 10
      ⟨57, 59, 2, 20, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od10_65 :
    m8b_15bbaba_odBoxOk 10
      ⟨59, 61, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od10_66 :
    m8b_15bbaba_odBoxOk 10
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od10_67 :
    m8b_15bbaba_odBoxOk 10
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od10_68 :
    m8b_15bbaba_odBoxOk 10
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od10_69 :
    m8b_15bbaba_odBoxOk 10
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od10_70 :
    m8b_15bbaba_odBoxOk 10
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od10_71 :
    m8b_15bbaba_odBoxOk 10
      ⟨71, 73, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od10_72 :
    m8b_15bbaba_odBoxOk 10
      ⟨73, 75, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od10_73 :
    m8b_15bbaba_odBoxOk 10
      ⟨75, 77, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od10_74 :
    m8b_15bbaba_odBoxOk 10
      ⟨77, 79, 2, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od10_75 :
    m8b_15bbaba_odBoxOk 10
      ⟨79, 81, 2, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od10_76 :
    m8b_15bbaba_odBoxOk 10
      ⟨81, 83, 2, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od10_77 :
    m8b_15bbaba_odBoxOk 10
      ⟨83, 85, 2, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od10_78 :
    m8b_15bbaba_odBoxOk 10
      ⟨85, 87, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od10_79 :
    m8b_15bbaba_odBoxOk 10
      ⟨87, 91, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od10_80 :
    m8b_15bbaba_odBoxOk 10
      ⟨182, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od10_81 :
    m8b_15bbaba_odBoxOk 10
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od10_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_15bbaba_pPos m8b_15bbaba_pNeg m8b_15bbaba_pPosCol m8b_15bbaba_pNegCol
      4120 4122 10875 10880 8000 10
      48 1
      53 2 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_15bbaba_pPos m8b_15bbaba_pNeg m8b_15bbaba_pPosCol m8b_15bbaba_pNegCol
      4120 4122 10875 10880 8000 10
      48 1
      11 1 (m8b_15bbaba_od10_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od10_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od10_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od10_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od10_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od10_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od10_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od10_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od10_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od10_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od10_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od10_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od10_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od10_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od10_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od10_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od10_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od10_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od10_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od10_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od10_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od10_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od10_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od10_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od10_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od10_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od10_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od10_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od10_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od10_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od10_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od10_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od10_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od10_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od10_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od10_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od10_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od10_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od10_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od10_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od10_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od10_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od10_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od10_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od10_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od10_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od10_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od10_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od10_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od10_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od10_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od10_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od10_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od10_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od10_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od10_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od10_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od10_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od10_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od10_59 <|
  hr
private theorem m8b_15bbaba_od10_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_15bbaba_pPos m8b_15bbaba_pNeg m8b_15bbaba_pPosCol m8b_15bbaba_pNegCol
      4120 4122 10875 10880 8000 10
      48 1
      53 2 m8b_15bbaba_od10_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od10_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od10_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od10_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od10_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od10_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od10_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od10_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od10_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od10_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od10_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od10_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od10_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od10_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od10_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od10_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od10_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od10_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od10_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od10_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od10_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od10_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od10_81 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m8b_15bbaba_od10_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_15bbaba_pPos m8b_15bbaba_pNeg m8b_15bbaba_pPosCol m8b_15bbaba_pNegCol
      4120 4122 10875 10880 8000 10
      48 1
      11 1 m8b_15bbaba_od10_boxes = true :=
  m8b_15bbaba_od10_ok_s0 <|
  m8b_15bbaba_od10_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
