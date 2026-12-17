/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6SL01aabaCore

/-!
# Mixed Odd Chunk 9 for `[0.5177,0.517744]x[1.396875,1.397]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..9]` for `b6sl_01aaba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6sl_01aaba_od9_0 :
    b6sl_01aaba_odBoxOk 9
      ⟨160, 161, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od9_1 :
    b6sl_01aaba_odBoxOk 9
      ⟨161, 162, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od9_2 :
    b6sl_01aaba_odBoxOk 9
      ⟨162, 163, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od9_3 :
    b6sl_01aaba_odBoxOk 9
      ⟨163, 164, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od9_4 :
    b6sl_01aaba_odBoxOk 9
      ⟨164, 165, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od9_5 :
    b6sl_01aaba_odBoxOk 9
      ⟨165, 166, 16, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od9_6 :
    b6sl_01aaba_odBoxOk 9
      ⟨332, 333, 32, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od9_7 :
    b6sl_01aaba_odBoxOk 9
      ⟨333, 334, 32, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od9_8 :
    b6sl_01aaba_odBoxOk 9
      ⟨334, 335, 32, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od9_9 :
    b6sl_01aaba_odBoxOk 9
      ⟨335, 336, 32, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od9_10 :
    b6sl_01aaba_odBoxOk 9
      ⟨672, 673, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od9_11 :
    b6sl_01aaba_odBoxOk 9
      ⟨673, 674, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od9_12 :
    b6sl_01aaba_odBoxOk 9
      ⟨674, 675, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od9_13 :
    b6sl_01aaba_odBoxOk 9
      ⟨675, 676, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od9_14 :
    b6sl_01aaba_odBoxOk 9
      ⟨338, 339, 32, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od9_15 :
    b6sl_01aaba_odBoxOk 9
      ⟨339, 340, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od9_16 :
    b6sl_01aaba_odBoxOk 9
      ⟨340, 341, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od9_17 :
    b6sl_01aaba_odBoxOk 9
      ⟨341, 342, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od9_18 :
    b6sl_01aaba_odBoxOk 9
      ⟨171, 172, 16, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od9_19 :
    b6sl_01aaba_odBoxOk 9
      ⟨172, 173, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od9_20 :
    b6sl_01aaba_odBoxOk 9
      ⟨173, 174, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od9_21 :
    b6sl_01aaba_odBoxOk 9
      ⟨174, 175, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od9_22 :
    b6sl_01aaba_odBoxOk 9
      ⟨175, 176, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od9_23 :
    b6sl_01aaba_odBoxOk 9
      ⟨88, 89, 8, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od9_24 :
    b6sl_01aaba_odBoxOk 9
      ⟨89, 90, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od9_25 :
    b6sl_01aaba_odBoxOk 9
      ⟨90, 91, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od9_26 :
    b6sl_01aaba_odBoxOk 9
      ⟨91, 92, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od9_27 :
    b6sl_01aaba_odBoxOk 9
      ⟨92, 93, 8, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od9_28 :
    b6sl_01aaba_odBoxOk 9
      ⟨93, 94, 8, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od9_29 :
    b6sl_01aaba_odBoxOk 9
      ⟨47, 48, 4, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od9_30 :
    b6sl_01aaba_odBoxOk 9
      ⟨48, 49, 4, 36, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od9_31 :
    b6sl_01aaba_odBoxOk 9
      ⟨49, 50, 4, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od9_32 :
    b6sl_01aaba_odBoxOk 9
      ⟨50, 51, 4, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od9_33 :
    b6sl_01aaba_odBoxOk 9
      ⟨51, 52, 4, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od9_34 :
    b6sl_01aaba_odBoxOk 9
      ⟨52, 53, 4, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od9_35 :
    b6sl_01aaba_odBoxOk 9
      ⟨53, 54, 4, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od9_36 :
    b6sl_01aaba_odBoxOk 9
      ⟨54, 55, 4, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od9_37 :
    b6sl_01aaba_odBoxOk 9
      ⟨55, 56, 4, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od9_38 :
    b6sl_01aaba_odBoxOk 9
      ⟨28, 29, 2, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od9_39 :
    b6sl_01aaba_odBoxOk 9
      ⟨29, 30, 2, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od9_40 :
    b6sl_01aaba_odBoxOk 9
      ⟨30, 31, 2, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od9_41 :
    b6sl_01aaba_odBoxOk 9
      ⟨31, 32, 2, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od9_42 :
    b6sl_01aaba_odBoxOk 9
      ⟨32, 33, 2, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od9_43 :
    b6sl_01aaba_odBoxOk 9
      ⟨33, 34, 2, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od9_44 :
    b6sl_01aaba_odBoxOk 9
      ⟨34, 35, 2, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od9_45 :
    b6sl_01aaba_odBoxOk 9
      ⟨35, 36, 2, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od9_46 :
    b6sl_01aaba_odBoxOk 9
      ⟨36, 37, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od9_47 :
    b6sl_01aaba_odBoxOk 9
      ⟨37, 38, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od9_48 :
    b6sl_01aaba_odBoxOk 9
      ⟨38, 39, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od9_49 :
    b6sl_01aaba_odBoxOk 9
      ⟨39, 40, 2, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od9_50 :
    b6sl_01aaba_odBoxOk 9
      ⟨40, 41, 2, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od9_51 :
    b6sl_01aaba_odBoxOk 9
      ⟨41, 42, 2, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od9_52 :
    b6sl_01aaba_odBoxOk 9
      ⟨42, 43, 2, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od9_53 :
    b6sl_01aaba_odBoxOk 9
      ⟨43, 45, 2, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od9_54 :
    b6sl_01aaba_odBoxOk 9
      ⟨45, 47, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od9_55 :
    b6sl_01aaba_odBoxOk 9
      ⟨47, 49, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od9_56 :
    b6sl_01aaba_odBoxOk 9
      ⟨49, 51, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od9_57 :
    b6sl_01aaba_odBoxOk 9
      ⟨51, 53, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od9_58 :
    b6sl_01aaba_odBoxOk 9
      ⟨53, 55, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od9_59 :
    b6sl_01aaba_odBoxOk 9
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od9_60 :
    b6sl_01aaba_odBoxOk 9
      ⟨57, 59, 2, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od9_61 :
    b6sl_01aaba_odBoxOk 9
      ⟨59, 61, 2, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od9_62 :
    b6sl_01aaba_odBoxOk 9
      ⟨61, 63, 2, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od9_63 :
    b6sl_01aaba_odBoxOk 9
      ⟨63, 65, 2, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od9_64 :
    b6sl_01aaba_odBoxOk 9
      ⟨65, 67, 2, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od9_65 :
    b6sl_01aaba_odBoxOk 9
      ⟨67, 71, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od9_66 :
    b6sl_01aaba_odBoxOk 9
      ⟨71, 75, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od9_67 :
    b6sl_01aaba_odBoxOk 9
      ⟨75, 79, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od9_68 :
    b6sl_01aaba_odBoxOk 9
      ⟨79, 83, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od9_69 :
    b6sl_01aaba_odBoxOk 9
      ⟨83, 87, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od9_70 :
    b6sl_01aaba_odBoxOk 9
      ⟨87, 91, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6sl_01aaba_od9_71 :
    b6sl_01aaba_odBoxOk 9
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem b6sl_01aaba_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6sl_01aaba_pPos b6sl_01aaba_pNeg b6sl_01aaba_pPosCol b6sl_01aaba_pNegCol
      82832 82839 223500 223520 160000 9
      48 1 10 1 b6sl_01aaba_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od9_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od9_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od9_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od9_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od9_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od9_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od9_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od9_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od9_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od9_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od9_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od9_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od9_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od9_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od9_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od9_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od9_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od9_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od9_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od9_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od9_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od9_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6sl_01aaba_od9_71 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
