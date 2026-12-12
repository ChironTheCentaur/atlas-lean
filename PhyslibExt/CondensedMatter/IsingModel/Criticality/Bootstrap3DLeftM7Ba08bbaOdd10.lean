/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba08bbaCore

/-!
# Mixed Odd Chunk 10 for `[0.51275,0.5135]x[1.3325,1.33375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [10..10]` for `m7ba_08bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7ba_08bba_od10_0 :
    m7ba_08bba_odBoxOk 10
      ⟨88, 89, 8, 37, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od10_1 :
    m7ba_08bba_odBoxOk 10
      ⟨89, 90, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od10_2 :
    m7ba_08bba_odBoxOk 10
      ⟨90, 91, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od10_3 :
    m7ba_08bba_odBoxOk 10
      ⟨91, 92, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od10_4 :
    m7ba_08bba_odBoxOk 10
      ⟨92, 93, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od10_5 :
    m7ba_08bba_odBoxOk 10
      ⟨93, 94, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od10_6 :
    m7ba_08bba_odBoxOk 10
      ⟨94, 95, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od10_7 :
    m7ba_08bba_odBoxOk 10
      ⟨95, 96, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od10_8 :
    m7ba_08bba_odBoxOk 10
      ⟨96, 97, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od10_9 :
    m7ba_08bba_odBoxOk 10
      ⟨97, 98, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od10_10 :
    m7ba_08bba_odBoxOk 10
      ⟨98, 99, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od10_11 :
    m7ba_08bba_odBoxOk 10
      ⟨99, 100, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od10_12 :
    m7ba_08bba_odBoxOk 10
      ⟨100, 101, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od10_13 :
    m7ba_08bba_odBoxOk 10
      ⟨101, 102, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od10_14 :
    m7ba_08bba_odBoxOk 10
      ⟨102, 103, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od10_15 :
    m7ba_08bba_odBoxOk 10
      ⟨103, 104, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od10_16 :
    m7ba_08bba_odBoxOk 10
      ⟨104, 105, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od10_17 :
    m7ba_08bba_odBoxOk 10
      ⟨105, 106, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od10_18 :
    m7ba_08bba_odBoxOk 10
      ⟨53, 54, 4, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od10_19 :
    m7ba_08bba_odBoxOk 10
      ⟨54, 55, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od10_20 :
    m7ba_08bba_odBoxOk 10
      ⟨55, 56, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od10_21 :
    m7ba_08bba_odBoxOk 10
      ⟨56, 57, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od10_22 :
    m7ba_08bba_odBoxOk 10
      ⟨57, 58, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od10_23 :
    m7ba_08bba_odBoxOk 10
      ⟨58, 59, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od10_24 :
    m7ba_08bba_odBoxOk 10
      ⟨59, 60, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od10_25 :
    m7ba_08bba_odBoxOk 10
      ⟨60, 61, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od10_26 :
    m7ba_08bba_odBoxOk 10
      ⟨61, 62, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od10_27 :
    m7ba_08bba_odBoxOk 10
      ⟨62, 63, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od10_28 :
    m7ba_08bba_odBoxOk 10
      ⟨63, 64, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od10_29 :
    m7ba_08bba_odBoxOk 10
      ⟨64, 65, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od10_30 :
    m7ba_08bba_odBoxOk 10
      ⟨65, 66, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od10_31 :
    m7ba_08bba_odBoxOk 10
      ⟨66, 67, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od10_32 :
    m7ba_08bba_odBoxOk 10
      ⟨67, 68, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od10_33 :
    m7ba_08bba_odBoxOk 10
      ⟨68, 69, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od10_34 :
    m7ba_08bba_odBoxOk 10
      ⟨69, 70, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od10_35 :
    m7ba_08bba_odBoxOk 10
      ⟨70, 71, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od10_36 :
    m7ba_08bba_odBoxOk 10
      ⟨71, 72, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od10_37 :
    m7ba_08bba_odBoxOk 10
      ⟨72, 73, 4, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od10_38 :
    m7ba_08bba_odBoxOk 10
      ⟨73, 74, 4, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od10_39 :
    m7ba_08bba_odBoxOk 10
      ⟨37, 38, 2, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od10_40 :
    m7ba_08bba_odBoxOk 10
      ⟨38, 39, 2, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od10_41 :
    m7ba_08bba_odBoxOk 10
      ⟨39, 40, 2, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od10_42 :
    m7ba_08bba_odBoxOk 10
      ⟨40, 41, 2, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od10_43 :
    m7ba_08bba_odBoxOk 10
      ⟨41, 42, 2, 28, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od10_44 :
    m7ba_08bba_odBoxOk 10
      ⟨42, 43, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od10_45 :
    m7ba_08bba_odBoxOk 10
      ⟨43, 44, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od10_46 :
    m7ba_08bba_odBoxOk 10
      ⟨44, 45, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od10_47 :
    m7ba_08bba_odBoxOk 10
      ⟨45, 46, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od10_48 :
    m7ba_08bba_odBoxOk 10
      ⟨46, 47, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od10_49 :
    m7ba_08bba_odBoxOk 10
      ⟨47, 48, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od10_50 :
    m7ba_08bba_odBoxOk 10
      ⟨48, 49, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od10_51 :
    m7ba_08bba_odBoxOk 10
      ⟨49, 50, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od10_52 :
    m7ba_08bba_odBoxOk 10
      ⟨25, 26, 1, 23, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od10_53 :
    m7ba_08bba_odBoxOk 10
      ⟨26, 27, 1, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od10_54 :
    m7ba_08bba_odBoxOk 10
      ⟨27, 28, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od10_55 :
    m7ba_08bba_odBoxOk 10
      ⟨28, 29, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od10_56 :
    m7ba_08bba_odBoxOk 10
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od10_57 :
    m7ba_08bba_odBoxOk 10
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od10_58 :
    m7ba_08bba_odBoxOk 10
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od10_59 :
    m7ba_08bba_odBoxOk 10
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od10_60 :
    m7ba_08bba_odBoxOk 10
      ⟨33, 34, 1, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od10_61 :
    m7ba_08bba_odBoxOk 10
      ⟨34, 35, 1, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od10_62 :
    m7ba_08bba_odBoxOk 10
      ⟨35, 36, 1, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od10_63 :
    m7ba_08bba_odBoxOk 10
      ⟨36, 37, 1, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od10_64 :
    m7ba_08bba_odBoxOk 10
      ⟨37, 39, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od10_65 :
    m7ba_08bba_odBoxOk 10
      ⟨39, 41, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od10_66 :
    m7ba_08bba_odBoxOk 10
      ⟨41, 43, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od10_67 :
    m7ba_08bba_odBoxOk 10
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od10_68 :
    m7ba_08bba_odBoxOk 10
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_08bba_od10_69 :
    m7ba_08bba_odBoxOk 10
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7ba_08bba_od10_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_08bba_pPos m7ba_08bba_pNeg m7ba_08bba_pPosCol m7ba_08bba_pNegCol
      2051 2054 5330 5335 4000 10
      48 1 11 1 m7ba_08bba_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od10_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od10_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od10_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od10_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od10_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od10_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od10_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od10_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od10_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od10_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od10_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od10_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od10_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od10_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od10_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od10_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od10_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od10_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od10_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od10_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od10_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od10_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od10_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od10_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od10_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od10_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od10_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od10_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od10_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od10_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od10_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od10_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od10_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od10_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od10_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od10_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od10_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od10_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od10_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od10_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od10_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od10_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od10_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od10_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od10_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od10_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od10_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od10_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od10_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od10_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od10_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od10_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od10_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od10_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od10_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od10_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od10_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od10_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od10_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od10_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od10_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od10_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od10_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od10_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od10_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od10_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od10_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od10_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_08bba_od10_69 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
